module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2306_16502.Defs
public import Papers.arxiv_2306_16502.MarkovChainDefs
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalExpectation

/-!
# Markov Representation, Algebraic Prerequisites, and SGDA Finite-Time Convergence

Time-homogeneous Markov-chain representations of SGDA and SEG, algebraic and `L^2` conditional
expectation prerequisites (`fact:norm`, `wqsm_mu_le_linearGrowth`), and finite-time convergence
and Lyapunov energy quasi-descent bounds for constant step-size SGDA (`lem:exponentialSGDA`,
`cor:energy`), formalized under standard Lean axioms.

## Main declarations

- **Markov representation**: `sgdaKernel_apply_set_affine`,
  `isTimeHomogeneousMarkovChain_markovChainLaw_sgda`,
  `isTimeHomogeneousMarkovChain_markovChainLaw_seg`,
  `isTimeHomogeneousMarkovChain_of_sgda_prefixLaw`,
  `isTimeHomogeneousMarkovChain_of_seg_prefixLaw`.
- **Algebraic prerequisites**: `fact_norm_add_three_sq`, `wqsm_mu_le_linearGrowth`,
  `sgda_contraction_factor_mem_Ioo`, `seg_contraction_factor_mem_Ioo`.
- **SGDA convergence & Lyapunov drift**: `sgda_condExp_one_step`, `lem_exponentialSGDA`,
  `lem_exponentialSGDA_const`, `condExp_energy_quasi_descent_change_center`, `cor_energy_sgda`,
  `sgdaKernel_energy_quasi_descent`.

## Source correspondence & notes

Anchored to `arXiv:2306.16502v1`:
- `Body/Prelims.tex`: `\label{sec:algorithms}`, `\label{cor:energy}`.
- `Appendix/App-convergence.tex`: Markov-chain representation
  (`Appendix/App-convergence.tex:4-46`), `\label{cor:energy_app}`.

Notes on the formalization:
1. In `\label{eq:SGDA_one_step}` (`Appendix/App-convergence.tex:96`), expanding the linear-growth
   term `(1 + ‖x*‖ + ‖x - x*‖)^2 ≤ 2((1 + ‖x*‖)^2 + ‖x - x*‖^2)` yields `(1 + ‖x*‖)^2` in place
   of `1 + R^2` (without affecting the qualitative bounded-bias conclusion).
2. In `cor_energy_sgda`, the filtered Lyapunov energy quasi-descent
   inequality is shifted via `condExp_energy_quasi_descent_change_center` so that it holds
   simultaneously for all `x₁ ∈ viSolutions V` with constants `(c₁, c₂)` independent of `x₁`,
   the probability space, the filtration, and the iterate process.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology Pointwise

/-! ### 1. Time-Homogeneous Markov-Chain Representation -/

section MarkovRepresentation

variable {d : ℕ}

/-- Affine-preimage representation of the SGDA transition probability
`sgdaKernel V gamma νU x B = (νU x) {u | u ∈ (gamma⁻¹ • x - V x) +ᵥ ((-gamma⁻¹) • B)}`. -/
theorem sgdaKernel_apply_set_affine
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV : Measurable V)
    {gamma : ℝ} (hgamma : gamma ≠ 0)
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsSFiniteKernel νU]
    (x : EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    sgdaKernel V gamma νU x B =
      (νU x) {u | u ∈ (gamma⁻¹ • x - V x) +ᵥ ((-gamma⁻¹) • B)} := by
  rw [sgdaKernel_apply_set hV gamma νU x hB]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, sgdaStep_apply, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, Set.mem_smul_set_iff_inv_smul_mem₀ (neg_ne_zero.mpr (inv_ne_zero hgamma))]
  rw [inv_neg, inv_inv, neg_smul]
  have heq : x - gamma • (V x + u) = -(gamma • (-(gamma⁻¹ • x - V x) + u)) := by
    simp only [neg_sub, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hgamma, one_smul]
    abel
  rw [heq]

/-- Canonical coordinate process of `markovChainLaw μ₀ (sgdaKernel V gamma νU)` is a
time-homogeneous Markov chain. -/
theorem isTimeHomogeneousMarkovChain_markovChainLaw_sgda
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hV : Measurable V) (gamma : ℝ)
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel νU] :
    IsTimeHomogeneousMarkovChain (markovChainLaw μ₀ (sgdaKernel V gamma νU))
      (fun t ω ↦ ω t) μ₀ (sgdaKernel V gamma νU) := by
  have : IsMarkovKernel ((Kernel.id ×ₖ νU).map (fun p ↦ sgdaStep V gamma p.1 p.2)) :=
    Kernel.IsMarkovKernel.map _ (measurable_uncurry_sgdaStep hV gamma)
  simpa only [sgdaKernel_eq_of_measurable hV gamma νU] using
    isTimeHomogeneousMarkovChain_markovChainLaw μ₀
      ((Kernel.id ×ₖ νU).map (fun p ↦ sgdaStep V gamma p.1 p.2))

/-- Canonical coordinate process of `markovChainLaw μ₀ (segKernel V alpha gamma νU)` is a
time-homogeneous Markov chain. -/
theorem isTimeHomogeneousMarkovChain_markovChainLaw_seg
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hV : Measurable V)
    (alpha gamma : ℝ)
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel νU] :
    IsTimeHomogeneousMarkovChain (markovChainLaw μ₀ (segKernel V alpha gamma νU))
      (fun t ω ↦ ω t) μ₀ (segKernel V alpha gamma νU) := by
  have : IsMarkovKernel
      (((Kernel.id ×ₖ νU.comap
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            segHalfStep V gamma p.1 p.2)
          (measurable_uncurry_segHalfStep hV gamma)).map
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d) ↦
          segStep V alpha gamma q.1.1 q.1.2 q.2)) ∘ₖ (Kernel.id ×ₖ νU)) := by
    have : IsMarkovKernel
        ((Kernel.id ×ₖ νU.comap
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              segHalfStep V gamma p.1 p.2)
            (measurable_uncurry_segHalfStep hV gamma)).map
          (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
              EuclideanSpace ℝ (Fin d) ↦
            segStep V alpha gamma q.1.1 q.1.2 q.2)) :=
      Kernel.IsMarkovKernel.map _ (measurable_segStep_triple hV alpha gamma)
    infer_instance
  simpa only [segKernel_eq_of_measurable hV alpha gamma νU] using
    isTimeHomogeneousMarkovChain_markovChainLaw μ₀
      (((Kernel.id ×ₖ νU.comap
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            segHalfStep V gamma p.1 p.2)
          (measurable_uncurry_segHalfStep hV gamma)).map
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d) ↦
          segStep V alpha gamma q.1.1 q.1.2 q.2)) ∘ₖ (Kernel.id ×ₖ νU))

private lemma isTimeHomogeneousMarkovChain_of_prefixLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    (hx_meas : ∀ t, Measurable (x t)) (hx₀ : P.map (x 0) = μ₀)
    (hstep : ∀ n, P.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ x i ω), x (n + 1) ω)) =
      prefixLaw P x (n + 1) ⊗ₘ
        κ.comap (fun w : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) :
    IsTimeHomogeneousMarkovChain P x μ₀ κ :=
  HasLaw.isTimeHomogeneousMarkovChain hx_meas
    ((hasLaw_markovChainLaw_iff μ₀ κ (fun t ↦ (hx_meas t).aemeasurable)).mpr ⟨hx₀, hstep⟩)

/-- Any process with initial law `μ₀` whose prefix transition laws match `sgdaKernel V gamma νU`
is a time-homogeneous Markov chain with kernel `sgdaKernel V gamma νU`. -/
theorem isTimeHomogeneousMarkovChain_of_sgda_prefixLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV : Measurable V) {gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel νU]
    (hx_meas : ∀ t, Measurable (x t)) (hx₀ : P.map (x 0) = μ₀)
    (hstep : ∀ n, P.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ x i ω), x (n + 1) ω)) =
      prefixLaw P x (n + 1) ⊗ₘ
        (sgdaKernel V gamma νU).comap
          (fun w : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) :
    IsTimeHomogeneousMarkovChain P x μ₀ (sgdaKernel V gamma νU) := by
  rw [sgdaKernel_eq_of_measurable hV gamma νU] at hstep ⊢
  have : IsMarkovKernel
      ((Kernel.id ×ₖ νU).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          sgdaStep V gamma p.1 p.2)) :=
    Kernel.IsMarkovKernel.map _ (measurable_uncurry_sgdaStep hV gamma)
  exact isTimeHomogeneousMarkovChain_of_prefixLaw hx_meas hx₀ hstep

/-- Any process with initial law `μ₀` whose prefix transition laws match
`segKernel V alpha gamma νU` is a time-homogeneous Markov chain with kernel
`segKernel V alpha gamma νU`. -/
theorem isTimeHomogeneousMarkovChain_of_seg_prefixLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV : Measurable V)
    {alpha gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel νU]
    (hx_meas : ∀ t, Measurable (x t)) (hx₀ : P.map (x 0) = μ₀)
    (hstep : ∀ n, P.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ x i ω), x (n + 1) ω)) =
      prefixLaw P x (n + 1) ⊗ₘ
        (segKernel V alpha gamma νU).comap
          (fun w : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) :
    IsTimeHomogeneousMarkovChain P x μ₀ (segKernel V alpha gamma νU) := by
  rw [segKernel_eq_of_measurable hV alpha gamma νU] at hstep ⊢
  have : IsMarkovKernel
      ((Kernel.id ×ₖ νU.comap
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            segHalfStep V gamma p.1 p.2)
          (measurable_uncurry_segHalfStep hV gamma)).map
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d) ↦
          segStep V alpha gamma q.1.1 q.1.2 q.2)) :=
    Kernel.IsMarkovKernel.map _ (measurable_segStep_triple hV alpha gamma)
  exact isTimeHomogeneousMarkovChain_of_prefixLaw hx_meas hx₀ hstep

end MarkovRepresentation

/-! ### 2. Algebraic Prerequisites and L² Conditional Expectation Helpers -/

section Prerequisites

variable {d : ℕ}

/-- Norm-squared bound `‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2)` (`fact:norm`). -/
theorem fact_norm_add_three_sq {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le (a + b) c).trans (by
    linarith [norm_add_le a b])
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

/-- On nontrivial Euclidean spaces (`0 < d`), the WQSM modulus `mu` cannot exceed the linear-growth
constant `L`. -/
theorem wqsm_mu_le_linearGrowth (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L : ℝ}
    (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L) :
    mu ≤ L := by
  by_contra! hlt
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let t : ℝ := max 1 ((L * (1 + ‖xStar‖) + lam + 1) / (mu - L))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hbound := hwqsm.bound (xStar + t • e)
  have hnorm_diff : ‖(xStar + t • e) - xStar‖ = t := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, he, mul_one]
  have hV : ‖V (xStar + t • e)‖ ≤ L * (1 + ‖xStar‖ + t) := by
    refine (hlg.bound (xStar + t • e)).trans ?_
    have hnorm_add : ‖xStar + t • e‖ ≤ ‖xStar‖ + t := by
      calc ‖xStar + t • e‖ ≤ ‖xStar‖ + ‖t • e‖ := norm_add_le _ _
        _ = ‖xStar‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, he, mul_one]
    exact mul_le_mul_of_nonneg_left (by linarith) hlg.pos.le
  have hcs : inner ℝ (V (xStar + t • e)) ((xStar + t • e) - xStar) ≤
      ‖V (xStar + t • e)‖ * t := by
    calc inner ℝ (V (xStar + t • e)) ((xStar + t • e) - xStar)
        ≤ ‖V (xStar + t • e)‖ * ‖(xStar + t • e) - xStar‖ := real_inner_le_norm _ _
      _ = ‖V (xStar + t • e)‖ * t := by rw [hnorm_diff]
  rw [hnorm_diff] at hbound
  have hquad : mu * t ^ 2 - lam ≤ L * (1 + ‖xStar‖ + t) * t :=
    hbound.trans (hcs.trans (mul_le_mul_of_nonneg_right hV ht0.le))
  have hdiv : (mu - L) * t ^ 2 ≤ L * (1 + ‖xStar‖) * t + lam := by linarith
  have hlam : lam ≤ lam * t := le_mul_of_one_le_right hwqsm.lam_nonneg ht1
  have hlin : (mu - L) * t ≤ L * (1 + ‖xStar‖) + lam := by
    nlinarith [sq_nonneg t]
  have hbig : L * (1 + ‖xStar‖) + lam + 1 ≤ (mu - L) * t := by
    have hmul : (L * (1 + ‖xStar‖) + lam + 1) / (mu - L) ≤ t := le_max_right _ _
    exact (div_le_iff₀' (sub_pos.mpr hlt)).mp hmul
  linarith

/-- Under `0 < d`, `IsWQSM V xStar mu lam`, `HasLinearGrowth V L`, and `0 < gamma < mu / L ^ 2`,
the SGDA contraction factor `1 - 2 * mu * gamma + 2 * gamma ^ 2 * L ^ 2` lies strictly in
`(0, 1)`. -/
theorem sgda_contraction_factor_mem_Ioo (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L gamma : ℝ}
    (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < mu / L ^ 2) :
    0 < 2 * L ^ 2 - mu ^ 2 ∧
      (1 - 2 * mu * gamma + 2 * gamma ^ 2 * L ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmu := hwqsm.mu_pos
  have hL := hlg.pos
  have hmuL : mu ≤ L := wqsm_mu_le_linearGrowth hd hwqsm hlg
  have hdisc : 0 < 2 * L ^ 2 - mu ^ 2 := by nlinarith
  have hlt1 : 1 - 2 * mu * gamma + 2 * gamma ^ 2 * L ^ 2 < 1 := by
    have h1 : gamma * L ^ 2 < mu := (lt_div_iff₀ (sq_pos_of_pos hL)).mp hgamma_lt
    nlinarith
  have hpos : 0 < 1 - 2 * mu * gamma + 2 * gamma ^ 2 * L ^ 2 := by
    have hsq : 0 ≤ 2 * (gamma * L) ^ 2 - 2 * gamma * mu + mu ^ 2 / (2 * L ^ 2) := by
      have hquad : 2 * (gamma * L) ^ 2 - 2 * gamma * mu + mu ^ 2 / (2 * L ^ 2) =
          (2 * gamma * L - mu / L) ^ 2 / 2 := by
        have hL0 : L ≠ 0 := hL.ne'
        field_simp
        ring
      rw [hquad]
      positivity
    have hhalf : mu ^ 2 / (2 * L ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    nlinarith [sq_nonneg gamma, sq_nonneg L]
  exact ⟨hdisc, hpos, hlt1⟩

/-- For `0 < alpha < 1`, `0 < mu`, `0 < ell`, and `0 < gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell)`,
the SEG contraction rate `alpha * (1 - alpha) * gamma * mu` and step factor
`1 - alpha * (1 - alpha) * gamma * mu` both lie strictly in `(0, 1)`. -/
theorem seg_contraction_factor_mem_Ioo {mu ell alpha gamma : ℝ}
    (hmu : 0 < mu) (hell : 0 < ell) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell)) :
    (alpha * (1 - alpha) * gamma * mu) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - alpha * (1 - alpha) * gamma * mu) ∈ Set.Ioo (0 : ℝ) 1 := by
  have ha : 0 < alpha * (1 - alpha) := mul_pos halpha0 (sub_pos.mpr halpha1)
  have ha1 : alpha * (1 - alpha) < 1 := by nlinarith
  have hden : 0 < 2 * mu + Real.sqrt 3 * ell := by positivity
  have hgm : gamma * mu < 1 := by
    have h1 : gamma * (2 * mu + Real.sqrt 3 * ell) ≤ 1 := (le_div_iff₀ hden).mp hgamma_le
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hc0 : 0 < alpha * (1 - alpha) * gamma * mu := by
    rw [mul_assoc]
    exact mul_pos ha (mul_pos hgamma_pos hmu)
  have hc1 : alpha * (1 - alpha) * gamma * mu < 1 := by
    have hle : alpha * (1 - alpha) * (gamma * mu) < 1 * 1 :=
      mul_lt_mul' ha1.le hgm (mul_pos hgamma_pos hmu).le zero_lt_one
    linarith
  exact ⟨⟨hc0, hc1⟩, ⟨sub_pos.mpr hc1, sub_lt_self 1 hc0⟩⟩

/-- `MemLp` preservation under pointwise affine-linear norm growth. -/
lemma memLp_two_linear_bound {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Ω → E} {g : Ω → F} (hf : MemLp f 2 P) (hg : AEStronglyMeasurable g P)
    {A B : ℝ} (hbound : ∀ ω, ‖g ω‖ ≤ A + B * ‖f ω‖) :
    MemLp g 2 P := by
  have hconst : MemLp (fun _ : Ω ↦ A) 2 P := memLp_const A
  have hlin : MemLp (fun ω ↦ A + B * ‖f ω‖) 2 P :=
    hconst.add (hf.norm.const_smul B)
  exact hlin.mono' hg (Filter.Eventually.of_forall hbound)

/-- Integrability of the pointwise inner product of two `L^2` random vectors. -/
lemma integrable_inner_of_memLp {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : Ω → E}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) P := by
  have hsq : Integrable (fun ω ↦ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).add
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  refine hsq.mono' (AEStronglyMeasurable.inner hf.aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hcs : ‖inner ℝ (f ω) (g ω)‖ ≤ ‖f ω‖ * ‖g ω‖ := norm_inner_le_norm _ _
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

/-- Conditional expectation of `inner ℝ (f ω) (ξ ω)` vanishes when `f` is `m`-measurable and
`P[ξ | m] =ᵐ[P] 0`. -/
lemma condExp_inner_zero_of_condExp_zero {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f ξ : Ω → E} (hf_sm : StronglyMeasurable[m] f) (hf_L2 : MemLp f 2 P)
    (hξ_L2 : MemLp ξ 2 P) (hξ_zero : P[ξ | m] =ᵐ[P] 0) :
    P[fun ω ↦ inner ℝ (f ω) (ξ ω) | m] =ᵐ[P] 0 := by
  have hint : Integrable (fun ω ↦ inner ℝ (f ω) (ξ ω)) P := integrable_inner_of_memLp hf_L2 hξ_L2
  have hξ_int : Integrable ξ P := hξ_L2.integrable one_le_two
  have hpull : P[fun ω ↦ inner ℝ (f ω) (ξ ω) | m] =ᵐ[P] fun ω ↦ inner ℝ (f ω) (P[ξ | m] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hf_sm hint hξ_int
  filter_upwards [hpull, hξ_zero] with ω hp hz
  rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]

/-- Symmetric form of `condExp_inner_zero_of_condExp_zero` with the noise factor on the left. -/
lemma condExp_inner_right_zero_of_condExp_zero {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f ξ : Ω → E} (hf_sm : StronglyMeasurable[m] f) (hf_L2 : MemLp f 2 P)
    (hξ_L2 : MemLp ξ 2 P) (hξ_zero : P[ξ | m] =ᵐ[P] 0) :
    P[fun ω ↦ inner ℝ (ξ ω) (f ω) | m] =ᵐ[P] 0 := by
  have hcomm : (fun ω ↦ inner ℝ (ξ ω) (f ω)) = fun ω ↦ inner ℝ (f ω) (ξ ω) :=
    funext fun ω ↦ real_inner_comm (f ω) (ξ ω)
  rw [hcomm]
  exact condExp_inner_zero_of_condExp_zero hf_sm hf_L2 hξ_L2 hξ_zero

/-- Unrolling lemma for the scalar recurrence `a (t + 1) ≤ (1 - c) * a t + b`. -/
lemma geometric_recurrence_bound {a : ℕ → ℝ} (ha0 : 0 ≤ a 0) {c b : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b)
    (hstep : ∀ t, a (t + 1) ≤ (1 - c) * a t + b) (t : ℕ) :
    a (t + 1) ≤ (1 - c) ^ t * a 0 + b / c := by
  have h1mc : 0 ≤ 1 - c := sub_nonneg.mpr hc1.le
  have hbc : b = c * (b / c) := by field_simp [hc0.ne']
  have haux : ∀ n : ℕ, a n ≤ (1 - c) ^ n * a 0 + b / c := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      linarith [div_pos hb hc0]
    | succ n ih =>
      calc a (n + 1) ≤ (1 - c) * a n + b := hstep n
        _ ≤ (1 - c) * ((1 - c) ^ n * a 0 + b / c) + c * (b / c) := by
            nlinarith [h1mc]
        _ = (1 - c) ^ (n + 1) * a 0 + b / c := by
            rw [pow_succ']
            ring
  have hle : (1 - c) ^ (t + 1) * a 0 ≤ (1 - c) ^ t * a 0 := by
    rw [pow_succ']
    have hpow : 0 ≤ (1 - c) ^ t * a 0 := mul_nonneg (pow_nonneg h1mc t) ha0
    nlinarith [hc0]
  linarith [haux (t + 1)]

/-- Integrability of `‖f ·‖ ^ 2` for an `L^2` function. -/
lemma memLp_sq_int {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

/-- Integrability of `‖f · - c‖ ^ 2` for an `L^2` function on a probability space. -/
lemma memLp_sub_const_sq_int {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E} (c : E) (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω - c‖ ^ 2) P :=
  memLp_sq_int (hf.sub (memLp_const c))

/-- Linearity of conditional expectation for `f₁ - f₂ + f₃`. -/
lemma condExp_sub_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (m : MeasurableSpace Ω) {f₁ f₂ f₃ : Ω → ℝ}
    (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P) (hf₃ : Integrable f₃ P) :
    P[fun ω ↦ f₁ ω - f₂ ω + f₃ ω | m] =ᵐ[P]
      fun ω ↦ P[f₁ | m] ω - P[f₂ | m] ω + P[f₃ | m] ω :=
  (condExp_add (hf₁.sub hf₂) hf₃ m).trans ((condExp_sub hf₁ hf₂ m).add EventuallyEq.rfl)

end Prerequisites

/-! ### 3. SGDA Convergence and Quasi-Descent (`lem:exponentialSGDA`, `cor:energy`) -/

section SGDAConvergence

variable {d : ℕ}

private lemma sgdaStep_norm_sub_sq_le
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L gamma : ℝ}
    (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hgamma : 0 < gamma) (x u : EuclideanSpace ℝ (Fin d)) :
    ‖sgdaStep V gamma x u - xStar‖ ^ 2 ≤
      (1 - 2 * mu * gamma + 2 * gamma ^ 2 * L ^ 2) * ‖x - xStar‖ ^ 2 +
        (2 * lam * gamma + 2 * gamma ^ 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2) -
        2 * gamma * inner ℝ (x - xStar - gamma • V x) u + gamma ^ 2 * ‖u‖ ^ 2 := by
  let a : EuclideanSpace ℝ (Fin d) := x - xStar - gamma • V x
  have hsplit : sgdaStep V gamma x u - xStar = a - gamma • u := by
    simp only [sgdaStep_apply, a, smul_add]
    abel
  have ha_sq : ‖a‖ ^ 2 = ‖x - xStar‖ ^ 2 - 2 * gamma * inner ℝ (V x) (x - xStar) +
      gamma ^ 2 * ‖V x‖ ^ 2 := by
    have h := norm_sub_sq_real (x - xStar) (gamma • V x)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hgamma.le, mul_pow] at h
    calc ‖a‖ ^ 2 = ‖x - xStar‖ ^ 2 - 2 * (gamma * inner ℝ (x - xStar) (V x)) +
          gamma ^ 2 * ‖V x‖ ^ 2 := h
      _ = ‖x - xStar‖ ^ 2 - 2 * gamma * inner ℝ (V x) (x - xStar) + gamma ^ 2 * ‖V x‖ ^ 2 := by
          rw [real_inner_comm]
          ring
  have hfull : ‖a - gamma • u‖ ^ 2 =
      ‖a‖ ^ 2 - 2 * gamma * inner ℝ a u + gamma ^ 2 * ‖u‖ ^ 2 := by
    have h := norm_sub_sq_real a (gamma • u)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hgamma.le, mul_pow] at h
    linarith
  have hwqsm_b : -2 * gamma * inner ℝ (V x) (x - xStar) ≤
      -2 * mu * gamma * ‖x - xStar‖ ^ 2 + 2 * lam * gamma := by
    nlinarith [hwqsm.bound x, hgamma]
  have hV_norm : ‖V x‖ ≤ L * (1 + ‖xStar‖ + ‖x - xStar‖) := by
    have hx : ‖x‖ ≤ ‖xStar‖ + ‖x - xStar‖ := by
      calc ‖x‖ = ‖xStar + (x - xStar)‖ := by abel_nf
        _ ≤ ‖xStar‖ + ‖x - xStar‖ := norm_add_le _ _
    exact (hlg.bound x).trans (mul_le_mul_of_nonneg_left (by linarith) hlg.pos.le)
  have hV_sq : ‖V x‖ ^ 2 ≤ 2 * L ^ 2 * ((1 + ‖xStar‖) ^ 2 + ‖x - xStar‖ ^ 2) := by
    have h1 : ‖V x‖ ^ 2 ≤ (L * ((1 + ‖xStar‖) + ‖x - xStar‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have h2 : ((1 + ‖xStar‖) + ‖x - xStar‖) ^ 2 ≤ 2 * ((1 + ‖xStar‖) ^ 2 + ‖x - xStar‖ ^ 2) := by
      nlinarith [sq_nonneg ((1 + ‖xStar‖) - ‖x - xStar‖)]
    nlinarith [sq_nonneg L]
  rw [hsplit, hfull, ha_sq]
  nlinarith [sq_nonneg gamma]

/-- One-step conditional expectation descent inequality for SGDA (`eq:SGDA_one_step`), together
with `L^2` integrability of every iterate `x t`. -/
theorem sgda_condExp_one_step {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    {x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hora : IsFilteredSGDAOracle P ℱ x ξ sigma)
    (hstep : ∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω))
    (hx0 : MemLp (x 0) 2 P) (hgamma_pos : 0 < gamma) (_hgamma_lt : gamma < mu / L ^ 2) :
    (∀ t, MemLp (x t) 2 P) ∧
      ∀ t, P[fun ω ↦ ‖x (t + 1) ω - xStar‖ ^ 2 | ℱ t] ≤ᵐ[P]
        fun ω ↦ (1 - 2 * mu * gamma + 2 * gamma ^ 2 * L ^ 2) * ‖x t ω - xStar‖ ^ 2 +
          (2 * lam * gamma + 2 * gamma ^ 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2 +
            gamma ^ 2 * sigma ^ 2) := by
  obtain ⟨hP, hsigma, hx_sm, _, hξ_L2, hξ_mean, hξ_var⟩ := isFilteredSGDAOracle_iff.mp hora
  have hx_L2 : ∀ t, MemLp (x t) 2 P := by
    intro t
    induction t with
    | zero => exact hx0
    | succ t ih =>
      have hV_L2 : MemLp (fun ω ↦ V (x t ω)) 2 P :=
        memLp_two_linear_bound ih
          (hV.comp ((hx_sm t).mono (ℱ.le t)).measurable).aestronglyMeasurable
          fun ω ↦ by simpa [mul_add, mul_one] using hlg.bound (x t ω)
      have hupd : x (t + 1) = fun ω ↦ x t ω - gamma • (V (x t ω) + ξ t ω) :=
        funext fun ω ↦ by simpa only [sgdaStep_apply] using hstep t ω
      rw [hupd]
      exact ih.sub ((hV_L2.add (hξ_L2 t)).const_smul gamma)
  refine ⟨hx_L2, fun t ↦ ?_⟩
  let a : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ x t ω - xStar - gamma • V (x t ω)
  have hVx_sm : StronglyMeasurable[ℱ t] (fun ω ↦ V (x t ω)) :=
    (hV.comp (hx_sm t).measurable).stronglyMeasurable
  have ha_sm : StronglyMeasurable[ℱ t] a :=
    ((hx_sm t).sub stronglyMeasurable_const).sub (hVx_sm.const_smul gamma)
  have hVx_L2 : MemLp (fun ω ↦ V (x t ω)) 2 P :=
    memLp_two_linear_bound (hx_L2 t) (hVx_sm.mono (ℱ.le t)).aestronglyMeasurable
      fun ω ↦ by simpa [mul_add, mul_one] using hlg.bound (x t ω)
  have ha_L2 : MemLp a 2 P := ((hx_L2 t).sub (memLp_const xStar)).sub (hVx_L2.const_smul gamma)
  have hlhs_int := memLp_sub_const_sq_int xStar (hx_L2 (t + 1))
  have hxt_sq_int := memLp_sub_const_sq_int xStar (hx_L2 t)
  have hξ_sq_int := memLp_sq_int (hξ_L2 t)
  have hinn_int := integrable_inner_of_memLp ha_L2 (hξ_L2 t)
  let c₁ : ℝ := 1 - 2 * mu * gamma + 2 * gamma ^ 2 * L ^ 2
  let b₀ : ℝ := 2 * lam * gamma + 2 * gamma ^ 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2
  let rhs : Ω → ℝ := fun ω ↦ c₁ * ‖x t ω - xStar‖ ^ 2 + b₀ -
    2 * gamma * inner ℝ (a ω) (ξ t ω) + gamma ^ 2 * ‖ξ t ω‖ ^ 2
  have hint_term : Integrable (fun ω ↦ c₁ * ‖x t ω - xStar‖ ^ 2 + b₀) P :=
    (hxt_sq_int.const_mul c₁).add (integrable_const b₀)
  have hrhs_int : Integrable rhs P :=
    (hint_term.sub (hinn_int.const_mul (2 * gamma))).add (hξ_sq_int.const_mul (gamma ^ 2))
  have hmono : P[fun ω ↦ ‖x (t + 1) ω - xStar‖ ^ 2 | ℱ t] ≤ᵐ[P] P[rhs | ℱ t] :=
    condExp_mono hlhs_int hrhs_int (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [rhs]; rw [hstep t ω]
      exact sgdaStep_norm_sub_sq_le hwqsm hlg hgamma_pos (x t ω) (ξ t ω))
  have hce₁ : P[fun ω ↦ c₁ * ‖x t ω - xStar‖ ^ 2 + b₀ | ℱ t] =
      fun ω ↦ c₁ * ‖x t ω - xStar‖ ^ 2 + b₀ :=
    condExp_of_stronglyMeasurable (ℱ.le t)
      (((((hx_sm t).sub stronglyMeasurable_const).norm.pow 2).const_mul c₁).add
        stronglyMeasurable_const) hint_term
  have hce₂ : P[fun ω ↦ 2 * gamma * inner ℝ (a ω) (ξ t ω) | ℱ t] =ᵐ[P] 0 := by
    have heq : P[fun ω ↦ 2 * gamma * inner ℝ (a ω) (ξ t ω) | ℱ t] =ᵐ[P]
        fun ω ↦ 2 * gamma * P[fun ω' ↦ inner ℝ (a ω') (ξ t ω') | ℱ t] ω :=
      condExp_smul (2 * gamma) (fun ω ↦ inner ℝ (a ω) (ξ t ω)) (ℱ t)
    filter_upwards [heq, condExp_inner_zero_of_condExp_zero ha_sm ha_L2 (hξ_L2 t)
      (hξ_mean t)] with ω h1 h2
    simp [h1, h2]
  have hce₃ : P[fun ω ↦ gamma ^ 2 * ‖ξ t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ gamma ^ 2 * sigma ^ 2 := by
    have heq : P[fun ω ↦ gamma ^ 2 * ‖ξ t ω‖ ^ 2 | ℱ t] =ᵐ[P]
        fun ω ↦ gamma ^ 2 * P[fun ω' ↦ ‖ξ t ω'‖ ^ 2 | ℱ t] ω :=
      condExp_smul (gamma ^ 2) (fun ω ↦ ‖ξ t ω‖ ^ 2) (ℱ t)
    filter_upwards [heq, hξ_var t] with ω h1 h2
    rw [h1]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg gamma)
  have hsplit_ce := condExp_sub_add (ℱ t) hint_term (hinn_int.const_mul (2 * gamma))
    (hξ_sq_int.const_mul (gamma ^ 2))
  filter_upwards [hmono, hsplit_ce, hce₂, hce₃] with ω hm hs hz hv
  change P[rhs | ℱ t] ω = _ at hs
  rw [hce₁, hz, Pi.zero_apply] at hs; dsimp only [c₁, b₀] at *; linarith

/-- Unconditional geometric convergence of SGDA up to an asymptotic bias constant
(`lem:exponentialSGDA`). -/
theorem lem_exponentialSGDA.{u}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hsigma : 0 < sigma) (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < mu / L ^ 2) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ c' > 0,
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
        {x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        IsFilteredSGDAOracle P ℱ x ξ sigma →
        (∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω)) →
        MemLp (x 0) 2 P →
        ∀ t, ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂P ≤
          (1 - c) ^ t * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P) + c' := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, fun {_ _ _ _ x _} _ _ _ t ↦ ?_⟩
    have hzero : ∀ k ω, ‖x k ω - xStar‖ ^ 2 = 0 := fun k ω ↦ by
      rw [Subsingleton.elim (x k ω) xStar, sub_self, norm_zero, sq, mul_zero]
    simp only [hzero, integral_zero, mul_zero, zero_add]
    norm_num
  · obtain ⟨_, hmem⟩ := sgda_contraction_factor_mem_Ioo (Nat.pos_of_ne_zero hd) hwqsm hlg
      hgamma_pos hgamma_lt
    let c : ℝ := 2 * mu * gamma - 2 * gamma ^ 2 * L ^ 2
    let b : ℝ :=
      2 * lam * gamma + 2 * gamma ^ 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + gamma ^ 2 * sigma ^ 2
    have hc0 : 0 < c := by dsimp [c]; linarith [hmem.2]
    have hc1 : c < 1 := by dsimp [c]; linarith [hmem.1]
    have hb : 0 < b := by
      have : 0 ≤ 2 * lam * gamma :=
        mul_nonneg (mul_nonneg zero_le_two hwqsm.lam_nonneg) hgamma_pos.le
      have : 0 < gamma ^ 2 * sigma ^ 2 := mul_pos (sq_pos_of_pos hgamma_pos) (sq_pos_of_pos hsigma)
      have : 0 ≤ 2 * gamma ^ 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2 := by positivity
      dsimp [b]
      linarith
    refine ⟨c, ⟨hc0, hc1⟩, b / c, div_pos hb hc0, fun {_ _ P ℱ x _} hora hstep hx0 t ↦ ?_⟩
    have : IsProbabilityMeasure P := (isFilteredSGDAOracle_iff.mp hora).1
    obtain ⟨hx_L2, hone⟩ := sgda_condExp_one_step hV hwqsm hlg hora hstep hx0 hgamma_pos hgamma_lt
    have ha_rec : ∀ k, ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂P ≤
        (1 - c) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P) + b := fun k ↦ by
      have hxk_int := memLp_sub_const_sq_int xStar (hx_L2 k)
      have hrhs : Integrable (fun ω ↦ (1 - c) * ‖x k ω - xStar‖ ^ 2 + b) P :=
        (hxk_int.const_mul (1 - c)).add (integrable_const b)
      have hint_ce := integral_mono_ae integrable_condExp hrhs
        (by filter_upwards [hone k] with ω hω; dsimp [c, b]; linarith)
      rwa [integral_condExp (ℱ.le k), integral_add (hxk_int.const_mul (1 - c)) (integrable_const b),
        integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hint_ce
    exact geometric_recurrence_bound
      (a := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P) (integral_nonneg fun _ ↦ sq_nonneg _)
      hc0 hc1 hb ha_rec t

/-- Deterministic-initialization specialization of `lem_exponentialSGDA` (`x 0 = fun _ ↦ x₀`). -/
theorem lem_exponentialSGDA_const.{u}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hsigma : 0 < sigma) (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < mu / L ^ 2) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ c' > 0,
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
        {x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (x₀ : EuclideanSpace ℝ (Fin d)),
        IsFilteredSGDAOracle P ℱ x ξ sigma →
        (∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω)) →
        (∀ ω, x 0 ω = x₀) →
        ∀ t, ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂P ≤
          (1 - c) ^ t * ‖x₀ - xStar‖ ^ 2 + c' := by
  obtain ⟨c, hc, c', hc', hbound⟩ :=
    lem_exponentialSGDA.{u} hV hwqsm hlg hsigma hgamma_pos hgamma_lt
  refine ⟨c, hc, c', hc', fun {_ _ P _ x _} x₀ hora hstep hx0 t ↦ ?_⟩
  have : IsProbabilityMeasure P := (isFilteredSGDAOracle_iff.mp hora).1
  have hx0_eq : x 0 = fun _ ↦ x₀ := funext hx0
  simpa [hx0_eq, integral_const, probReal_univ] using
    hbound hora hstep (hx0_eq ▸ memLp_const x₀) t

private lemma norm_add_sq_le_eps {E : Type*} [NormedAddCommGroup E] (a b : E) {ε : ℝ}
    (hε : 0 < ε) : ‖a + b‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have hmul : 0 ≤ ε * ((1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2) := by
    rw [show ε * ((1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2) =
      (ε * ‖a‖ - ‖b‖) ^ 2 by field_simp [hε.ne']; ring]
    exact sq_nonneg _
  linarith [(mul_nonneg_iff_of_pos_left hε).mp hmul]

private lemma lyapunovEnergy_le_shift_eps (x₀ x₁ y : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hε : 0 < ε) :
    lyapunovEnergy x₁ y ≤ (1 + ε) * lyapunovEnergy x₀ y + (1 + ε⁻¹) * ‖x₁ - x₀‖ ^ 2 := by
  rw [lyapunovEnergy_apply, lyapunovEnergy_apply,
    show y - x₁ = (y - x₀) + (x₀ - x₁) by abel, norm_sub_rev x₁ x₀]
  nlinarith [norm_add_sq_le_eps (y - x₀) (x₀ - x₁) hε]

/-- Shifts a filtered conditional-expectation Lyapunov energy quasi-descent inequality from the
WQSM anchor `xStar` to an arbitrary solution `x₁ ∈ viSolutions V`, producing shifted constants
independent of `x₁`, the probability space, the filtration, and the iterate process. -/
theorem condExp_energy_quasi_descent_change_center.{u}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam c₁ c₂ : ℝ}
    (hwqsm : IsWQSM V xStar mu lam)
    (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : 0 < c₂) :
    ∃ c₁' ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂' > 0,
      ∀ {x₁ : EuclideanSpace ℝ (Fin d)}, x₁ ∈ viSolutions V →
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
          {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ},
          MemLp (x (t + 1)) 2 P →
          (P[fun ω ↦ lyapunovEnergy xStar (x (t + 1) ω) | ℱ t] ≤ᵐ[P]
            fun ω ↦ c₁ * lyapunovEnergy xStar (x t ω) + c₂) →
          P[fun ω ↦ lyapunovEnergy x₁ (x (t + 1) ω) | ℱ t] ≤ᵐ[P]
            fun ω ↦ c₁' * lyapunovEnergy x₁ (x t ω) + c₂' := by
  have hc1_pos : 0 < c₁ := hc₁.1
  have hs_gt : 1 < Real.sqrt c₁⁻¹ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_inv₀ hc1_pos).mpr hc₁.2)
  let ε : ℝ := (Real.sqrt c₁⁻¹ - 1) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hs_gt)
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hsq_lt : (1 + ε) ^ 2 < c₁⁻¹ :=
    (pow_lt_pow_left₀ (by dsimp [ε]; linarith) h1ε_pos.le (by norm_num)).trans_eq
      (Real.sq_sqrt (inv_pos.mpr hc1_pos).le)
  have hc₁' : (1 + ε) ^ 2 * c₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (pow_pos h1ε_pos 2) hc1_pos,
      (mul_lt_mul_of_pos_right hsq_lt hc1_pos).trans_eq (inv_mul_cancel₀ hc1_pos.ne')⟩
  have hlam_div : 0 ≤ lam / mu := div_nonneg hwqsm.lam_nonneg hwqsm.mu_pos.le
  let c₂' : ℝ := (1 + ε) * c₂ + ((1 + ε) * c₁ + 1) * (1 + ε⁻¹) * (lam / mu)
  have hc₂' : 0 < c₂' := add_pos_of_pos_of_nonneg (mul_pos h1ε_pos hc₂) (by positivity)
  refine ⟨(1 + ε) ^ 2 * c₁, hc₁', c₂', hc₂', fun {x₁} hx₁ {_ _ P _ ℱ x t} hx1_L2 hdrift ↦ ?_⟩
  have hdist : ‖x₁ - xStar‖ ^ 2 ≤ lam / mu := hwqsm.norm_sub_sq_le_of_mem_viSolutions hx₁
  have hx1_E1_int : Integrable (fun ω ↦ lyapunovEnergy x₁ (x (t + 1) ω)) P := by
    rw [show (fun ω ↦ lyapunovEnergy x₁ (x (t + 1) ω)) =
      (fun ω ↦ ‖x (t + 1) ω - x₁‖ ^ 2) + fun _ ↦ (1 : ℝ) from
      funext fun ω ↦ lyapunovEnergy_apply x₁ (x (t + 1) ω)]
    exact (memLp_sub_const_sq_int x₁ hx1_L2).add (integrable_const (1 : ℝ))
  have hx1_E0_int : Integrable (fun ω ↦ lyapunovEnergy xStar (x (t + 1) ω)) P := by
    rw [show (fun ω ↦ lyapunovEnergy xStar (x (t + 1) ω)) =
      (fun ω ↦ ‖x (t + 1) ω - xStar‖ ^ 2) + fun _ ↦ (1 : ℝ) from
      funext fun ω ↦ lyapunovEnergy_apply xStar (x (t + 1) ω)]
    exact (memLp_sub_const_sq_int xStar hx1_L2).add (integrable_const (1 : ℝ))
  have hdom_int : Integrable
      (fun ω ↦ (1 + ε) * lyapunovEnergy xStar (x (t + 1) ω) + (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2) P :=
    (hx1_E0_int.const_mul (1 + ε)).add (integrable_const _)
  have hmono : P[fun ω ↦ lyapunovEnergy x₁ (x (t + 1) ω) | ℱ t] ≤ᵐ[P]
      P[fun ω ↦ (1 + ε) * lyapunovEnergy xStar (x (t + 1) ω) +
        (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2 | ℱ t] :=
    condExp_mono hx1_E1_int hdom_int
      (Filter.Eventually.of_forall fun ω ↦ lyapunovEnergy_le_shift_eps xStar x₁ (x (t + 1) ω) hε)
  have hadd_ce := condExp_add (hx1_E0_int.const_mul (1 + ε))
    (integrable_const ((1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2)) (ℱ t)
  have hsmul_ce := condExp_smul (μ := P) (1 + ε)
    (fun ω ↦ lyapunovEnergy xStar (x (t + 1) ω)) (ℱ t)
  rw [condExp_const (ℱ.le t)] at hadd_ce
  filter_upwards [hmono, hadd_ce, hsmul_ce, hdrift] with ω hm ha hs hd
  change P[fun ω ↦ (1 + ε) * lyapunovEnergy xStar (x (t + 1) ω) +
      (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2 | ℱ t] ω =
    P[fun ω ↦ (1 + ε) * lyapunovEnergy xStar (x (t + 1) ω) | ℱ t] ω +
      (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2 at ha
  change P[fun ω ↦ (1 + ε) * lyapunovEnergy xStar (x (t + 1) ω) | ℱ t] ω =
    (1 + ε) * P[fun ω ↦ lyapunovEnergy xStar (x (t + 1) ω) | ℱ t] ω at hs
  have hx_shift : lyapunovEnergy xStar (x t ω) ≤
      (1 + ε) * lyapunovEnergy x₁ (x t ω) + (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2 := by
    simpa only [norm_sub_rev xStar x₁] using lyapunovEnergy_le_shift_eps x₁ xStar (x t ω) hε
  have hbound_dist : ((1 + ε) * c₁ + 1) * (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2 ≤
      ((1 + ε) * c₁ + 1) * (1 + ε⁻¹) * (lam / mu) :=
    mul_le_mul_of_nonneg_left hdist (by positivity)
  have h1 : P[fun ω ↦ lyapunovEnergy x₁ (x (t + 1) ω) | ℱ t] ω ≤
      (1 + ε) * (c₁ * lyapunovEnergy xStar (x t ω) + c₂) + (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2 := by
    have hmul : (1 + ε) * P[fun ω' ↦ lyapunovEnergy xStar (x (t + 1) ω') | ℱ t] ω ≤
        (1 + ε) * (c₁ * lyapunovEnergy xStar (x t ω) + c₂) :=
      mul_le_mul_of_nonneg_left hd h1ε_pos.le
    linarith
  have h2 : (1 + ε) * (c₁ * lyapunovEnergy xStar (x t ω)) ≤
      (1 + ε) * (c₁ * ((1 + ε) * lyapunovEnergy x₁ (x t ω) + (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_shift hc1_pos.le) h1ε_pos.le
  have hcomb : (1 + ε) * (c₁ * ((1 + ε) * lyapunovEnergy x₁ (x t ω) +
      (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2) + c₂) + (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2 =
      ((1 + ε) ^ 2 * c₁) * lyapunovEnergy x₁ (x t ω) +
        ((1 + ε) * c₂ + ((1 + ε) * c₁ + 1) * (1 + ε⁻¹) * ‖x₁ - xStar‖ ^ 2) := by
    ring
  dsimp only [c₂']
  linarith

/-- Filtered one-step Lyapunov energy quasi-descent inequality for SGDA centered at any solution
`x₁ ∈ viSolutions V` (`cor:energy`). -/
theorem cor_energy_sgda.{u}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hsigma : 0 < sigma) (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < mu / L ^ 2) :
    ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ > 0,
      ∀ {x₁ : EuclideanSpace ℝ (Fin d)}, x₁ ∈ viSolutions V →
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
          {x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
          IsFilteredSGDAOracle P ℱ x ξ sigma →
          (∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω)) →
          MemLp (x 0) 2 P →
          ∀ t, P[fun ω ↦ lyapunovEnergy x₁ (x (t + 1) ω) | ℱ t] ≤ᵐ[P]
            fun ω ↦ c₁ * lyapunovEnergy x₁ (x t ω) + c₂ := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos,
      fun {x₁} _ {_ _ P ℱ x _} hora _ _ t ↦ ?_⟩
    have : IsProbabilityMeasure P := (isFilteredSGDAOracle_iff.mp hora).1
    have hE : ∀ k ω, lyapunovEnergy x₁ (x k ω) = 1 := fun k ω ↦ by
      rw [lyapunovEnergy_apply, Subsingleton.elim (x k ω) x₁, sub_self, norm_zero, sq, mul_zero,
        zero_add]
    simp_rw [hE, condExp_const (ℱ.le t)]
    exact Filter.Eventually.of_forall fun _ ↦ by norm_num
  · obtain ⟨_, hmem⟩ := sgda_contraction_factor_mem_Ioo (Nat.pos_of_ne_zero hd) hwqsm hlg
      hgamma_pos hgamma_lt
    let c₁ : ℝ := 1 - 2 * mu * gamma + 2 * gamma ^ 2 * L ^ 2
    let b₀ : ℝ :=
      2 * lam * gamma + 2 * gamma ^ 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + gamma ^ 2 * sigma ^ 2
    let c₂ : ℝ := 1 - c₁ + b₀
    have hc₂ : 0 < c₂ := by
      have : 0 ≤ 2 * lam * gamma :=
        mul_nonneg (mul_nonneg zero_le_two hwqsm.lam_nonneg) hgamma_pos.le
      have : 0 < gamma ^ 2 * sigma ^ 2 := mul_pos (sq_pos_of_pos hgamma_pos) (sq_pos_of_pos hsigma)
      have : 0 ≤ 2 * gamma ^ 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2 := by positivity
      dsimp [c₂, b₀]
      linarith [hmem.2]
    obtain ⟨c₁', hc₁', c₂', hc₂', hshift⟩ :=
      condExp_energy_quasi_descent_change_center.{u} hwqsm hmem hc₂
    refine ⟨c₁', hc₁', c₂', hc₂', fun {x₁} hx₁ {_ _ P ℱ x _} hora hstep hx0 t ↦ ?_⟩
    have : IsProbabilityMeasure P := (isFilteredSGDAOracle_iff.mp hora).1
    obtain ⟨hx_L2, hone⟩ := sgda_condExp_one_step hV hwqsm hlg hora hstep hx0 hgamma_pos hgamma_lt
    have hadd : P[fun ω ↦ lyapunovEnergy xStar (x (t + 1) ω) | ℱ t] =ᵐ[P]
        fun ω ↦ P[fun ω' ↦ ‖x (t + 1) ω' - xStar‖ ^ 2 | ℱ t] ω + 1 := by
      have h := condExp_add (memLp_sub_const_sq_int xStar (hx_L2 (t + 1)))
        (integrable_const (1 : ℝ)) (ℱ t)
      rw [condExp_const (ℱ.le t)] at h
      rwa [show (fun ω ↦ lyapunovEnergy xStar (x (t + 1) ω)) =
        (fun ω ↦ ‖x (t + 1) ω - xStar‖ ^ 2) + fun _ ↦ (1 : ℝ) from
        funext fun ω ↦ lyapunovEnergy_apply xStar (x (t + 1) ω)]
    have h_xStar : P[fun ω ↦ lyapunovEnergy xStar (x (t + 1) ω) | ℱ t] ≤ᵐ[P]
        fun ω ↦ c₁ * lyapunovEnergy xStar (x t ω) + c₂ := by
      filter_upwards [hadd, hone t] with ω ha h1
      dsimp [c₁, c₂, b₀] at *
      rw [lyapunovEnergy_apply]
      linarith
    exact hshift hx₁ (hx_L2 (t + 1)) h_xStar

/-- Kernel-form Lyapunov energy quasi-descent inequality for `sgdaKernel V gamma νU`. -/
theorem sgdaKernel_energy_quasi_descent
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < mu / L ^ 2) :
    ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ > 0, ∀ x,
      Integrable (lyapunovEnergy xStar) (sgdaKernel V gamma νU x) ∧
        ∫ y, lyapunovEnergy xStar y ∂(sgdaKernel V gamma νU x) ≤
          c₁ * lyapunovEnergy xStar x + c₂ := by
  obtain ⟨hM, hsigma, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  by_cases hd : d = 0
  · subst hd; refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, fun x ↦ ?_⟩
    have hE : lyapunovEnergy xStar = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
      rw [lyapunovEnergy_apply, Subsingleton.elim y xStar, sub_self, norm_zero, sq, mul_zero,
        zero_add]
    rw [hE]; exact ⟨integrable_const 1, by simp [integral_const, probReal_univ]⟩
  · obtain ⟨_, hmem⟩ := sgda_contraction_factor_mem_Ioo (Nat.pos_of_ne_zero hd) hwqsm hlg
      hgamma_pos hgamma_lt
    let c₁ : ℝ := 1 - 2 * mu * gamma + 2 * gamma ^ 2 * L ^ 2
    let b₀ : ℝ :=
      2 * lam * gamma + 2 * gamma ^ 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + gamma ^ 2 * sigma ^ 2
    let c₂ : ℝ := 1 - c₁ + b₀
    have hc₂ : 0 < c₂ := by
      have : 0 ≤ 2 * lam * gamma :=
        mul_nonneg (mul_nonneg zero_le_two hwqsm.lam_nonneg) hgamma_pos.le
      have : 0 < gamma ^ 2 * sigma ^ 2 := mul_pos (sq_pos_of_pos hgamma_pos) (sq_pos_of_pos hsigma)
      have : 0 ≤ 2 * gamma ^ 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2 := by positivity
      dsimp [c₂, b₀]; linarith [hmem.2]
    refine ⟨c₁, hmem, c₂, hc₂, fun x ↦ ?_⟩
    have hm_step : Measurable (sgdaStep V gamma x) :=
      (measurable_uncurry_sgdaStep hV gamma).comp (measurable_const.prodMk measurable_id)
    let a : EuclideanSpace ℝ (Fin d) := x - xStar - gamma • V x
    have hcomp_eq : ∀ u, lyapunovEnergy xStar (sgdaStep V gamma x u) =
        ‖a - gamma • u‖ ^ 2 + 1 := fun u ↦ by
      rw [lyapunovEnergy_apply]; congr 2; simp only [sgdaStep_apply, a, smul_add]; abel
    have hint_u : Integrable (fun u ↦ lyapunovEnergy xStar (sgdaStep V gamma x u)) (νU x) := by
      have hdom : Integrable (fun u ↦ 2 * ‖a‖ ^ 2 + 2 * gamma ^ 2 * ‖u‖ ^ 2 + 1) (νU x) :=
        ((integrable_const _).add ((hvar x).1.const_mul _)).add (integrable_const 1)
      refine hdom.mono' ((continuous_lyapunovEnergy xStar).measurable.comp
        hm_step).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (lyapunovEnergy_pos xStar _).le, hcomp_eq u]
      have h1 : ‖a - gamma • u‖ ≤ ‖a‖ + gamma * ‖u‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hgamma_pos.le])
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖a‖ - gamma * ‖u‖)]
    have hint : Integrable (lyapunovEnergy xStar) (sgdaKernel V gamma νU x) := by
      rw [sgdaKernel_apply hV gamma νU x]
      exact (integrable_map_measure (continuous_lyapunovEnergy xStar).aestronglyMeasurable
        hm_step.aemeasurable).mpr hint_u
    refine ⟨hint, ?_⟩
    rw [sgdaKernel_apply hV gamma νU x,
      integral_map hm_step.aemeasurable (continuous_lyapunovEnergy xStar).aestronglyMeasurable]
    have hu_int : Integrable (fun u ↦ u) (νU x) := (hmean x).1
    have hinn_zero : ∫ u, inner ℝ a u ∂(νU x) = 0 := by
      rw [integral_inner hu_int a, (hmean x).2, inner_zero_right]
    let C₀ : ℝ := c₁ * ‖x - xStar‖ ^ 2 +
      (2 * lam * gamma + 2 * gamma ^ 2 * L ^ 2 * (1 + ‖xStar‖) ^ 2)
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ C₀) (νU x) := integrable_const C₀
    have h2 : Integrable (fun u ↦ 2 * gamma * inner ℝ a u) (νU x) :=
      (hu_int.const_inner a).const_mul _
    have h3 : Integrable (fun u ↦ gamma ^ 2 * ‖u‖ ^ 2) (νU x) := (hvar x).1.const_mul _
    have h4 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (νU x) := integrable_const 1
    have h12 : Integrable (fun u ↦ C₀ - 2 * gamma * inner ℝ a u) (νU x) := h1.sub h2
    have h123 : Integrable (fun u ↦ C₀ - 2 * gamma * inner ℝ a u + gamma ^ 2 * ‖u‖ ^ 2) (νU x) :=
      h12.add h3
    have h1234 : Integrable
        (fun u ↦ C₀ - 2 * gamma * inner ℝ a u + gamma ^ 2 * ‖u‖ ^ 2 + 1) (νU x) := h123.add h4
    have hle_int := integral_mono hint_u h1234 fun u ↦ by
      rw [lyapunovEnergy_apply]; linarith [sgdaStep_norm_sub_sq_le hwqsm hlg hgamma_pos x u]
    rw [integral_add h123 h4, integral_add h12 h3, integral_sub h1 h2, integral_const,
      integral_const, integral_const_mul, integral_const_mul, hinn_zero, mul_zero, sub_zero,
      probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul] at hle_int
    have := mul_le_mul_of_nonneg_left (hvar x).2 (sq_nonneg gamma)
    rw [lyapunovEnergy_apply]; dsimp [c₁, c₂, b₀, C₀] at *; linarith

end SGDAConvergence

end Papers.arxiv_2306_16502
