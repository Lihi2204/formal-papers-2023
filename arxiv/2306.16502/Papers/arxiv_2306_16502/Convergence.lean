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

public import Papers.arxiv_2306_16502.Defs
public import Papers.arxiv_2306_16502.MarkovChainDefs
public import Papers.arxiv_2306_16502.ConvergenceSGDA

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Independence.InfinitePi

/-!
# Finite-Time Convergence of SEG and Conditional-Expectation Note & Counterexample

Conditional auxiliary and drift bounds (`prop:auxiliary`, `prop:drift`), one-step and
unconditional exponential convergence of double step-size SEG (`lem:ratesSEG`), unified convergence
for SGDA and SEG (`thm:convergence` / `app:thm:convergence`), filtered and kernel-form Lyapunov
energy quasi-descent (`cor:energy`), and the 1D Gaussian counterexample to conditional
`lem:exponentialSGDA`, formalized under standard Lean axioms.

## Main declarations
`prop_auxiliary_seg`, `prop_drift_seg`, `seg_condExp_one_step`, `lem_ratesSEG`,
`lem_ratesSEG_const`, `thm_convergence`, `cor_energy_seg`, `cor_energy`,
`segKernel_energy_quasi_descent`, `erratum_lem_exponentialSGDA_condExp`.

## Source correspondence & notes
Anchored to `arXiv:2306.16502v1`: `Body/Prelims.tex` and `Appendix/App-convergence.tex`.

Notes on the formalization:
1. `\label{lem:exponentialSGDA}` and `\label{lem:ratesSEG}` (`Appendix/App-convergence.tex:62`,
   `230`) hold for unconditional `E[‖x_{t+1} - x*‖^2]`, whereas the conditional-expectation form
   fails for unbounded Gaussian noise (`erratum_lem_exponentialSGDA_condExp`).
2. In `cor_energy_seg` and `cor_energy` (`\label{cor:energy}` / `\label{cor:energy_app}`), the
   filtered Lyapunov energy quasi-descent inequality is shifted via
   `condExp_energy_quasi_descent_change_center` so that it holds simultaneously for all
   `x₁ ∈ viSolutions V` with constants `(c₁, c₂)` independent of `x₁`, the probability space,
   the filtration, and the iterate process.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

/-! ### 4. SEG Convergence and Quasi-Descent (`prop:auxiliary`, `prop:drift`, `lem:ratesSEG`) -/

section SEGConvergence

variable {d : ℕ}

private lemma memLp_lipschitz_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ell : ℝ} (hlip : IsLipschitzOp V ell) {f : Ω → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 P) : MemLp (fun ω ↦ V (f ω)) 2 P :=
  memLp_two_linear_bound hf (hlip.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (A := ‖V 0‖) (B := ell) fun ω ↦ by
      have h0 := hlip.bound 0 (f ω); rw [sub_zero] at h0
      linarith [norm_sub_norm_le (V (f ω)) (V 0)]

private lemma seg_g_minus_v_norm_sq_le
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ell gamma : ℝ}
    (hlip : IsLipschitzOp V ell) (hgamma : 0 < gamma) (x u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    ‖(V (segHalfStep V gamma x u₁) + u₂) - (V x + u₁)‖ ^ 2 ≤
      3 * (ell ^ 2 * gamma ^ 2 * ‖V x + u₁‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
  let xHalf := segHalfStep V gamma x u₁
  have hnx : ‖xHalf - x‖ = gamma * ‖V x + u₁‖ := by
    rw [show xHalf - x = -(gamma • (V x + u₁)) by simp only [xHalf, segHalfStep_apply]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hgamma.le]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((hlip.bound x xHalf).trans_eq (by rw [hnx])) 2
  have hlip_sq : ‖V xHalf - V x‖ ^ 2 ≤ ell ^ 2 * gamma ^ 2 * ‖V x + u₁‖ ^ 2 := by nlinarith
  rw [show (V xHalf + u₂) - (V x + u₁) = (V xHalf - V x) + (-u₁) + u₂ by abel]
  have h3 := fact_norm_add_three_sq (V xHalf - V x) (-u₁) u₂; rw [norm_neg] at h3; nlinarith

private lemma seg_inner_split {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (xStar x u₁ u₂ : EuclideanSpace ℝ (Fin d)) (gamma : ℝ) :
    let xHalf := segHalfStep V gamma x u₁
    inner ℝ (V xHalf + u₂) (x - xStar) = inner ℝ (V xHalf) (xHalf - xStar) +
      gamma * inner ℝ (V xHalf + u₂) (V x + u₁) + inner ℝ u₂ (xHalf - xStar) := by
  intro xHalf; rw [show x - xStar = (xHalf - xStar) + gamma • (V x + u₁) by
    simp only [xHalf, segHalfStep_apply]; abel, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_add_left]; ring

private lemma seg_auxiliary_pointwise {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell gamma : ℝ} (hwqsm : IsWQSM V xStar mu lam)
    (hlip : IsLipschitzOp V ell) (hgamma : 0 < gamma) (hgamma_sq : 3 * ell ^ 2 * gamma ^ 2 ≤ 1)
    (x u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    gamma ^ 2 * ‖V (segHalfStep V gamma x u₁) + u₂‖ ^ 2 ≤
      2 * gamma * inner ℝ (V (segHalfStep V gamma x u₁) + u₂) (x - xStar) + 2 * lam * gamma -
        2 * gamma * inner ℝ u₂ (segHalfStep V gamma x u₁ - xStar) +
        3 * gamma ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
  let v := V x + u₁; let xHalf := segHalfStep V gamma x u₁; let g := V xHalf + u₂
  have hinn := seg_inner_split (V := V) xStar x u₁ u₂ gamma; dsimp only at hinn
  have hsub_sq := norm_sub_sq_real g v
  have hwqsm_b : -2 * gamma * inner ℝ (V xHalf) (xHalf - xStar) ≤ 2 * lam * gamma := by
    nlinarith [hwqsm.bound xHalf, hgamma,
      mul_nonneg (mul_nonneg hwqsm.mu_pos.le hgamma.le) (sq_nonneg ‖xHalf - xStar‖)]
  have hcomb : gamma ^ 2 * ‖g‖ ^ 2 - 2 * gamma * inner ℝ g (x - xStar) =
      -2 * gamma * inner ℝ (V xHalf) (xHalf - xStar) - 2 * gamma * inner ℝ u₂ (xHalf - xStar) +
        gamma ^ 2 * (‖g - v‖ ^ 2 - ‖v‖ ^ 2) := by
    change gamma ^ 2 * ‖g‖ ^ 2 - 2 * gamma * inner ℝ (V xHalf + u₂) (x - xStar) = _
    rw [hinn]; linear_combination -gamma ^ 2 * hsub_sq
  change gamma ^ 2 * ‖g‖ ^ 2 ≤ _
  nlinarith [sq_nonneg gamma, seg_g_minus_v_norm_sq_le hlip hgamma x u₁ u₂,
    mul_nonneg (sq_nonneg gamma) (sq_nonneg ‖v‖)]

private lemma seg_step_condition_ineq {mu ell gamma : ℝ} (hmu : 0 < mu) (hell : 0 < ell)
    (hgamma : 0 < gamma) (hle : gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell)) :
    3 * ell ^ 2 * gamma ^ 2 ≤ 1 ∧ 0 ≤ 1 - 2 * mu * gamma - 3 * ell ^ 2 * gamma ^ 2 := by
  have hsum : (2 * mu + Real.sqrt 3 * ell) * gamma ≤ 1 := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hle
  have hu1 : Real.sqrt 3 * ell * gamma ≤ 1 := by nlinarith
  have hu_sq : (Real.sqrt 3 * ell * gamma) ^ 2 ≤ Real.sqrt 3 * ell * gamma := by
    nlinarith [show 0 ≤ Real.sqrt 3 * ell * gamma by positivity]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hu_sq; exact ⟨by linarith, by nlinarith⟩

private lemma seg_drift_pointwise {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell gamma : ℝ} (hwqsm : IsWQSM V xStar mu lam)
    (hlip : IsLipschitzOp V ell) (hgamma : 0 < gamma)
    (hle : gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell)) (x u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    -(gamma * inner ℝ (V (segHalfStep V gamma x u₁) + u₂) (x - xStar)) ≤
      -(mu * gamma / 2) * ‖x - xStar‖ ^ 2 + lam * gamma -
        gamma * inner ℝ u₂ (segHalfStep V gamma x u₁ - xStar) +
        (3 * gamma ^ 2 / 2) * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
  let v := V x + u₁; let xHalf := segHalfStep V gamma x u₁; let g := V xHalf + u₂
  have hinn := seg_inner_split (V := V) xStar x u₁ u₂ gamma; dsimp only at hinn
  have hsub_sq := norm_sub_sq_real g v
  have hhalf_lb : ‖x - xStar‖ ^ 2 / 2 - gamma ^ 2 * ‖v‖ ^ 2 ≤ ‖xHalf - xStar‖ ^ 2 := by
    have h1 := norm_sub_sq_real (x - xStar) (gamma • v)
    have h2 := norm_sub_sq_real (x - xStar) ((2 * gamma) • v)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * gamma),
      mul_pow] at h2
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hgamma.le, mul_pow] at h1
    rw [show xHalf - xStar = (x - xStar) - gamma • v by
      simp only [xHalf, segHalfStep_apply, v]; abel]
    linarith [sq_nonneg ‖(x - xStar) - (2 * gamma) • v‖]
  have hwqsm_b : -gamma * inner ℝ (V xHalf) (xHalf - xStar) ≤
      -(mu * gamma / 2) * ‖x - xStar‖ ^ 2 + mu * gamma ^ 3 * ‖v‖ ^ 2 + lam * gamma := by
    nlinarith [hwqsm.bound xHalf, hgamma, mul_nonneg hwqsm.mu_pos.le hgamma.le]
  obtain ⟨_, hcond⟩ := seg_step_condition_ineq hwqsm.mu_pos hlip.pos hgamma hle
  have hcomb : -(gamma * inner ℝ g (x - xStar)) =
      -gamma * inner ℝ (V xHalf) (xHalf - xStar) - gamma * inner ℝ u₂ (xHalf - xStar) -
        (gamma ^ 2 / 2) * (‖g‖ ^ 2 + ‖v‖ ^ 2 - ‖g - v‖ ^ 2) := by
    change -(gamma * inner ℝ (V xHalf + u₂) (x - xStar)) = _
    rw [hinn]; linear_combination -(gamma ^ 2 / 2) * hsub_sq
  change -(gamma * inner ℝ g (x - xStar)) ≤ _
  nlinarith [sq_nonneg gamma, sq_nonneg ‖g‖, seg_g_minus_v_norm_sq_le hlip hgamma x u₁ u₂,
    mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg gamma) zero_le_two) hcond) (sq_nonneg ‖v‖)]

private lemma segStep_norm_sub_sq_eq {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (xStar x u₁ u₂ : EuclideanSpace ℝ (Fin d)) {alpha gamma : ℝ} (ha : 0 < alpha) (hg : 0 < gamma) :
    ‖segStep V alpha gamma x u₁ u₂ - xStar‖ ^ 2 = ‖x - xStar‖ ^ 2 -
        2 * alpha * gamma * inner ℝ (V (segHalfStep V gamma x u₁) + u₂) (x - xStar) +
        alpha ^ 2 * gamma ^ 2 * ‖V (segHalfStep V gamma x u₁) + u₂‖ ^ 2 := by
  let g := V (segHalfStep V gamma x u₁) + u₂
  have h := norm_sub_sq_real (x - xStar) ((alpha * gamma) • g)
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (mul_pos ha hg).le, mul_pow] at h
  rw [show segStep V alpha gamma x u₁ u₂ - xStar = (x - xStar) - (alpha * gamma) • g by
    simp only [segStep_apply, g]; abel, h, real_inner_comm]; ring

private lemma segStep_norm_sub_sq_le {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell alpha gamma : ℝ} (hwqsm : IsWQSM V xStar mu lam)
    (hlip : IsLipschitzOp V ell) (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hgamma : 0 < gamma)
    (hle : gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell)) (x u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    ‖segStep V alpha gamma x u₁ u₂ - xStar‖ ^ 2 ≤
      (1 - alpha * (1 - alpha) * gamma * mu) * ‖x - xStar‖ ^ 2 + 2 * alpha * lam * gamma +
        3 * alpha * gamma ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) -
        2 * alpha * gamma * inner ℝ u₂ (segHalfStep V gamma x u₁ - xStar) := by
  obtain ⟨hsq3, _⟩ := seg_step_condition_ineq hwqsm.mu_pos hlip.pos hgamma hle
  rw [segStep_norm_sub_sq_eq xStar x u₁ u₂ halpha0 hgamma]
  linarith [mul_le_mul_of_nonneg_left (seg_auxiliary_pointwise hwqsm hlip hgamma hsq3 x u₁ u₂)
      (sq_nonneg alpha),
    mul_le_mul_of_nonneg_left (seg_drift_pointwise hwqsm hlip hgamma hle x u₁ u₂)
      (mul_nonneg (mul_nonneg zero_le_two halpha0.le) (sub_nonneg.mpr halpha1.le))]

private lemma seg_oracle_noise_facts {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (xStar : EuclideanSpace ℝ (Fin d)) {ell sigma gamma : ℝ}
    {x ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hlip : IsLipschitzOp V ell) (hora : IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma)
    {t : ℕ} (hx_L2 : MemLp (x t) 2 P) :
    let xHalf : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ segHalfStep V gamma (x t ω) (ξ₁ t ω)
    MemLp (fun ω ↦ V (xHalf ω) + ξ₂ t ω) 2 P ∧
      Integrable (fun ω ↦ inner ℝ (ξ₂ t ω) (xHalf ω - xStar)) P ∧
      Integrable (fun ω ↦ ‖ξ₁ t ω‖ ^ 2 + ‖ξ₂ t ω‖ ^ 2) P ∧
      P[fun ω ↦ inner ℝ (ξ₂ t ω) (xHalf ω - xStar) | ℱ t] =ᵐ[P] 0 ∧
      P[fun ω ↦ ‖ξ₁ t ω‖ ^ 2 + ‖ξ₂ t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ 2 * sigma ^ 2 := by
  obtain ⟨hP, _, hFG, hx_sm, hξ₁_sm, _, hξ_L2, _, hξ₂_mean, hξ₁_var, hξ₂_var⟩ :=
    isFilteredSEGOracle_iff.mp hora
  have h𝒢_le : 𝒢 t ≤ mΩ := (hFG t).2.trans (ℱ.le (t + 1)); have hℱ𝒢 : ℱ t ≤ 𝒢 t := (hFG t).1
  let xHalf : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ segHalfStep V gamma (x t ω) (ξ₁ t ω)
  have hxHalf_eq : xHalf = fun ω ↦ x t ω - gamma • (V (x t ω) + ξ₁ t ω) :=
    funext fun ω ↦ segHalfStep_apply V gamma (x t ω) (ξ₁ t ω)
  have hxHalf_L2 : MemLp xHalf 2 P :=
    hxHalf_eq ▸ hx_L2.sub (((memLp_lipschitz_comp hlip hx_L2).add (hξ_L2 t).1).const_smul gamma)
  have hxHalf_sm : StronglyMeasurable[𝒢 t] xHalf := hxHalf_eq ▸ ((hx_sm t).mono hℱ𝒢).sub
    (((hlip.continuous.comp_stronglyMeasurable ((hx_sm t).mono hℱ𝒢)).add (hξ₁_sm t)).const_smul
      gamma)
  have hxHalf_diff_L2 : MemLp (fun ω ↦ xHalf ω - xStar) 2 P := hxHalf_L2.sub (memLp_const xStar)
  have hinn_zero_ℱ : P[fun ω ↦ inner ℝ (ξ₂ t ω) (xHalf ω - xStar) | ℱ t] =ᵐ[P] 0 := by
    have hz := condExp_congr_ae (condExp_inner_right_zero_of_condExp_zero
      (hxHalf_sm.sub stronglyMeasurable_const) hxHalf_diff_L2 (hξ_L2 t).2 (hξ₂_mean t)) (m := ℱ t)
    rw [condExp_zero] at hz
    exact (condExp_condExp_of_le (μ := P)
      (f := fun ω ↦ inner ℝ (ξ₂ t ω) (xHalf ω - xStar)) hℱ𝒢 h𝒢_le).symm.trans hz
  have hξ₁_sq := memLp_sq_int (hξ_L2 t).1; have hξ₂_sq := memLp_sq_int (hξ_L2 t).2
  have hsum_var : P[fun ω ↦ ‖ξ₁ t ω‖ ^ 2 + ‖ξ₂ t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ 2 * sigma ^ 2 := by
    have hmono := condExp_mono (m := ℱ t) (integrable_condExp (m := 𝒢 t))
      (integrable_const (sigma ^ 2)) (hξ₂_var t)
    rw [condExp_const (ℱ.le t)] at hmono
    filter_upwards [condExp_add hξ₁_sq hξ₂_sq (ℱ t), hξ₁_var t,
      (condExp_condExp_of_le (μ := P) (f := fun ω ↦ ‖ξ₂ t ω‖ ^ 2)
        hℱ𝒢 h𝒢_le).symm.trans_le hmono] with ω ha h1 h2
    change P[fun ω ↦ ‖ξ₁ t ω‖ ^ 2 + ‖ξ₂ t ω‖ ^ 2 | ℱ t] ω = _ at ha
    simp only [Pi.add_apply] at ha; linarith
  exact ⟨(memLp_lipschitz_comp hlip hxHalf_L2).add (hξ_L2 t).2, integrable_inner_of_memLp
    (hξ_L2 t).2 hxHalf_diff_L2, hξ₁_sq.add hξ₂_sq, hinn_zero_ℱ, hsum_var⟩

private lemma seg_condExp_four_term_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (xStar : EuclideanSpace ℝ (Fin d)) {ell sigma gamma : ℝ}
    {x ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hlip : IsLipschitzOp V ell) (hora : IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma)
    {t : ℕ} (hx_L2 : MemLp (x t) 2 P) {lhs A : Ω → ℝ} (B C D : ℝ) (hD : 0 ≤ D)
    (hlhs_int : Integrable lhs P) (hA_int : Integrable A P)
    (hpw : ∀ ω, lhs ω ≤ A ω + B -
      C * inner ℝ (ξ₂ t ω) (segHalfStep V gamma (x t ω) (ξ₁ t ω) - xStar) +
      D * (‖ξ₁ t ω‖ ^ 2 + ‖ξ₂ t ω‖ ^ 2)) :
    P[lhs | ℱ t] ≤ᵐ[P] fun ω ↦ P[A | ℱ t] ω + B + D * (2 * sigma ^ 2) := by
  obtain ⟨hP, _⟩ := isFilteredSEGOracle_iff.mp hora
  obtain ⟨_, hu₂_int, hsum_int, hinn_zero_ℱ, hsum_var⟩ :=
    seg_oracle_noise_facts (gamma := gamma) xStar hlip hora hx_L2
  let fC : Ω → ℝ := fun ω ↦ C * inner ℝ (ξ₂ t ω) (segHalfStep V gamma (x t ω) (ξ₁ t ω) - xStar)
  let fD : Ω → ℝ := fun ω ↦ D * (‖ξ₁ t ω‖ ^ 2 + ‖ξ₂ t ω‖ ^ 2)
  have hAB : Integrable (fun ω ↦ A ω + B) P := hA_int.add (integrable_const B)
  have hmono := condExp_mono (m := ℱ t) hlhs_int
    ((hAB.sub (hu₂_int.const_mul C)).add (hsum_int.const_mul D)) (Filter.Eventually.of_forall hpw)
  have hsC : P[fC | ℱ t] =ᵐ[P] 0 := by
    filter_upwards [condExp_smul (μ := P) C
      (fun ω ↦ inner ℝ (ξ₂ t ω) (segHalfStep V gamma (x t ω) (ξ₁ t ω) - xStar)) (ℱ t),
      hinn_zero_ℱ] with ω ha hz
    change P[fC | ℱ t] ω = _ at ha; rw [ha, Pi.smul_apply, smul_eq_mul, hz, Pi.zero_apply, mul_zero]
  have hsD : P[fD | ℱ t] ≤ᵐ[P] fun _ ↦ D * (2 * sigma ^ 2) := by
    filter_upwards [condExp_smul (μ := P) D (fun ω ↦ ‖ξ₁ t ω‖ ^ 2 + ‖ξ₂ t ω‖ ^ 2) (ℱ t),
      hsum_var] with ω ha hv
    change P[fD | ℱ t] ω = _ at ha; rw [ha, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hv hD
  have h123 : P[fun ω ↦ A ω + B - fC ω + fD ω | ℱ t] =ᵐ[P]
      fun ω ↦ P[A | ℱ t] ω + B - P[fC | ℱ t] ω + P[fD | ℱ t] ω := by
    filter_upwards [condExp_sub_add (ℱ t) hAB (hu₂_int.const_mul C) (hsum_int.const_mul D),
      condExp_add hA_int (integrable_const B) (ℱ t)] with ω h32 h1
    change P[fun ω ↦ A ω + B | ℱ t] ω = P[A | ℱ t] ω + P[fun _ : Ω ↦ B | ℱ t] ω at h1
    rw [condExp_const (ℱ.le t)] at h1; rw [h32, h1]
  filter_upwards [hmono, h123, hsC, hsD] with ω hm hω hCω hDω
  change P[lhs | ℱ t] ω ≤ P[fun ω ↦ A ω + B - fC ω + fD ω | ℱ t] ω at hm
  rw [Pi.zero_apply] at hCω; linarith

/-- Auxiliary SEG conditional second-moment inequality (`prop:auxiliary`). -/
theorem prop_auxiliary_seg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma gamma : ℝ}
    {x ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hora : IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma)
    (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ 1 / (Real.sqrt 3 * ell))
    {t : ℕ} (hx_L2 : MemLp (x t) 2 P) :
    (fun ω ↦ gamma ^ 2 *
        P[fun ω' ↦ ‖V (segHalfStep V gamma (x t ω') (ξ₁ t ω')) + ξ₂ t ω'‖ ^ 2 | ℱ t] ω) ≤ᵐ[P]
      fun ω ↦ 2 * gamma * P[fun ω' ↦ inner ℝ
        (V (segHalfStep V gamma (x t ω') (ξ₁ t ω')) + ξ₂ t ω') (x t ω' - xStar) | ℱ t] ω +
        2 * (lam * gamma + 3 * gamma ^ 2 * sigma ^ 2) := by
  obtain ⟨hP, _⟩ := isFilteredSEGOracle_iff.mp hora
  obtain ⟨hg_L2, _⟩ := seg_oracle_noise_facts (gamma := gamma) xStar hlip hora hx_L2
  have hell := hlip.pos
  have h3_le : 3 * ell ^ 2 * gamma ^ 2 ≤ 1 := by
    have h1 : Real.sqrt 3 * ell * gamma ≤ 1 := by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hgamma_le
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), one_pow] at h2
  let g : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ V (segHalfStep V gamma (x t ω) (ξ₁ t ω)) + ξ₂ t ω
  have hA_int : Integrable (fun ω ↦ 2 * gamma * inner ℝ (g ω) (x t ω - xStar)) P :=
    (integrable_inner_of_memLp hg_L2 (hx_L2.sub (memLp_const xStar))).const_mul _
  have hb := seg_condExp_four_term_bound (gamma := gamma) xStar hlip hora hx_L2
    (2 * lam * gamma) (2 * gamma) (3 * gamma ^ 2) (by positivity) ((memLp_sq_int hg_L2).const_mul _)
    hA_int (fun ω ↦ seg_auxiliary_pointwise hwqsm hlip hgamma_pos h3_le (x t ω) (ξ₁ t ω) (ξ₂ t ω))
  filter_upwards [hb, condExp_smul (μ := P) (gamma ^ 2) (fun ω ↦ ‖g ω‖ ^ 2) (ℱ t),
    condExp_smul (μ := P) (2 * gamma) (fun ω ↦ inner ℝ (g ω) (x t ω - xStar)) (ℱ t)] with
    ω hω hl h1
  change P[fun ω ↦ gamma ^ 2 * ‖g ω‖ ^ 2 | ℱ t] ω = _ at hl
  change P[fun ω ↦ 2 * gamma * inner ℝ (g ω) (x t ω - xStar) | ℱ t] ω = _ at h1
  rw [Pi.smul_apply, smul_eq_mul] at hl h1; dsimp only [g] at *; linarith

/-- SEG conditional drift inequality (`prop:drift`). Holds for all
`0 < gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell)`. -/
theorem prop_drift_seg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma gamma : ℝ}
    {x ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hora : IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma)
    (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell))
    {t : ℕ} (hx_L2 : MemLp (x t) 2 P) :
    (fun ω ↦ -(gamma * P[fun ω' ↦ inner ℝ
        (V (segHalfStep V gamma (x t ω') (ξ₁ t ω')) + ξ₂ t ω') (x t ω' - xStar) | ℱ t] ω)) ≤ᵐ[P]
      fun ω ↦ -(mu * gamma / 2) * ‖x t ω - xStar‖ ^ 2 +
        (lam * gamma + 3 * gamma ^ 2 * sigma ^ 2) := by
  obtain ⟨hP, _, _, hx_sm, _⟩ := isFilteredSEGOracle_iff.mp hora
  obtain ⟨hg_L2, _⟩ := seg_oracle_noise_facts (gamma := gamma) xStar hlip hora hx_L2
  let g : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ V (segHalfStep V gamma (x t ω) (ξ₁ t ω)) + ξ₂ t ω
  have hxt_sq_int := memLp_sub_const_sq_int xStar hx_L2
  have hneg : Integrable (fun ω ↦ -(gamma * inner ℝ (g ω) (x t ω - xStar))) P :=
    ((integrable_inner_of_memLp hg_L2 (hx_L2.sub (memLp_const xStar))).const_mul gamma).neg
  have hb := seg_condExp_four_term_bound (gamma := gamma) xStar hlip hora hx_L2
    (lam * gamma) gamma (3 * gamma ^ 2 / 2) (by positivity) hneg
    (hxt_sq_int.const_mul (-(mu * gamma / 2)))
    (fun ω ↦ seg_drift_pointwise hwqsm hlip hgamma_pos hgamma_le (x t ω) (ξ₁ t ω) (ξ₂ t ω))
  have hlhs : P[fun ω ↦ -(gamma * inner ℝ (g ω) (x t ω - xStar)) | ℱ t] =ᵐ[P]
      fun ω ↦ (-gamma) * P[fun ω' ↦ inner ℝ (g ω') (x t ω' - xStar) | ℱ t] ω := by
    rw [show (fun ω ↦ -(gamma * inner ℝ (g ω) (x t ω - xStar))) =
      (-gamma) • fun ω ↦ inner ℝ (g ω) (x t ω - xStar) from funext fun ω ↦ (neg_mul _ _).symm]
    exact condExp_smul (μ := P) (-gamma) (fun ω ↦ inner ℝ (g ω) (x t ω - xStar)) (ℱ t)
  have hce₁ : P[fun ω ↦ -(mu * gamma / 2) * ‖x t ω - xStar‖ ^ 2 | ℱ t] =
      fun ω ↦ -(mu * gamma / 2) * ‖x t ω - xStar‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le t)
      ((((hx_sm t).sub stronglyMeasurable_const).norm.pow 2).const_mul (-(mu * gamma / 2)))
      (hxt_sq_int.const_mul (-(mu * gamma / 2)))
  filter_upwards [hb, hlhs] with ω hω hl; rw [hce₁] at hω; dsimp only [g] at *; linarith

/-- One-step conditional expectation descent inequality for SEG (`eq:SEG_one_step`), together with
`L^2` integrability of every iterate `x t`. -/
theorem seg_condExp_one_step {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha gamma : ℝ}
    {x ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hora : IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma)
    (hstep : ∀ t ω, x (t + 1) ω = segStep V alpha gamma (x t ω) (ξ₁ t ω) (ξ₂ t ω))
    (hx0 : MemLp (x 0) 2 P) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell)) :
    (∀ t, MemLp (x t) 2 P) ∧
      ∀ t, P[fun ω ↦ ‖x (t + 1) ω - xStar‖ ^ 2 | ℱ t] ≤ᵐ[P]
        fun ω ↦ (1 - alpha * (1 - alpha) * gamma * mu) * ‖x t ω - xStar‖ ^ 2 +
          2 * alpha * (lam * gamma + 3 * gamma ^ 2 * sigma ^ 2) := by
  obtain ⟨hP, _, _, hx_sm, _⟩ := isFilteredSEGOracle_iff.mp hora
  have hx_L2 : ∀ t, MemLp (x t) 2 P := fun t ↦ by
    induction t with
    | zero => exact hx0
    | succ t ih =>
      obtain ⟨hg_L2, _⟩ := seg_oracle_noise_facts (gamma := gamma) xStar hlip hora ih
      rw [show x (t + 1) = fun ω ↦ x t ω - (alpha * gamma) •
        (V (segHalfStep V gamma (x t ω) (ξ₁ t ω)) + ξ₂ t ω) from
        funext fun ω ↦ by simpa only [segStep_apply] using hstep t ω]
      exact ih.sub (hg_L2.const_smul (alpha * gamma))
  refine ⟨hx_L2, fun t ↦ ?_⟩
  obtain ⟨hg_L2, _⟩ := seg_oracle_noise_facts (gamma := gamma) xStar hlip hora (hx_L2 t)
  let g : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ V (segHalfStep V gamma (x t ω) (ξ₁ t ω)) + ξ₂ t ω
  have hxt_diff_L2 : MemLp (fun ω ↦ x t ω - xStar) 2 P := (hx_L2 t).sub (memLp_const xStar)
  have hxt_sq_int := memLp_sq_int hxt_diff_L2
  have hsplit := condExp_sub_add (ℱ t) hxt_sq_int
    ((integrable_inner_of_memLp hg_L2 hxt_diff_L2).const_mul (2 * alpha * gamma))
    ((memLp_sq_int hg_L2).const_mul (alpha ^ 2 * gamma ^ 2))
  have hce₀ : P[fun ω ↦ ‖x t ω - xStar‖ ^ 2 | ℱ t] = fun ω ↦ ‖x t ω - xStar‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le t)
      (((hx_sm t).sub stronglyMeasurable_const).norm.pow 2) hxt_sq_int
  have haux := prop_auxiliary_seg hwqsm hlip hora hgamma_pos (hgamma_le.trans
    (one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hlip.pos)
      (by linarith [hwqsm.mu_pos]))) (hx_L2 t)
  have hdrift := prop_drift_seg hwqsm hlip hora hgamma_pos hgamma_le (hx_L2 t)
  rw [show (fun ω ↦ ‖x (t + 1) ω - xStar‖ ^ 2) = fun ω ↦ ‖x t ω - xStar‖ ^ 2 -
    2 * alpha * gamma * inner ℝ (g ω) (x t ω - xStar) + alpha ^ 2 * gamma ^ 2 * ‖g ω‖ ^ 2 from
    funext fun ω ↦ by rw [hstep t ω, segStep_norm_sub_sq_eq xStar _ _ _ halpha0 hgamma_pos]]
  filter_upwards [hsplit, condExp_smul (μ := P) (2 * alpha * gamma)
    (fun ω ↦ inner ℝ (g ω) (x t ω - xStar)) (ℱ t), condExp_smul (μ := P)
    (alpha ^ 2 * gamma ^ 2) (fun ω ↦ ‖g ω‖ ^ 2) (ℱ t), haux, hdrift] with ω hs h1 h2 ha hd
  change P[fun ω ↦ 2 * alpha * gamma * inner ℝ (g ω) (x t ω - xStar) | ℱ t] ω = _ at h1
  change P[fun ω ↦ alpha ^ 2 * gamma ^ 2 * ‖g ω‖ ^ 2 | ℱ t] ω = _ at h2
  dsimp only [g] at hs h1 h2; rw [hce₀] at hs; rw [Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [hs]; dsimp only [g]
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg alpha), mul_le_mul_of_nonneg_left hd
    (mul_nonneg (mul_nonneg zero_le_two halpha0.le) (sub_nonneg.mpr halpha1.le))]

/-- Unconditional geometric convergence of double step-size SEG up to an asymptotic bias constant
(`lem:ratesSEG`). -/
theorem lem_ratesSEG.{u}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha gamma : ℝ}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hsigma : 0 < sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ c' > 0,
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
        {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
        {x ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma →
        (∀ t ω, x (t + 1) ω = segStep V alpha gamma (x t ω) (ξ₁ t ω) (ξ₂ t ω)) →
        MemLp (x 0) 2 P →
        ∀ t, ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂P ≤
          (1 - c) ^ t * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P) + c' := by
  obtain ⟨hc, _⟩ := seg_contraction_factor_mem_Ioo hwqsm.mu_pos hlip.pos halpha0 halpha1
    hgamma_pos hgamma_le
  let c : ℝ := alpha * (1 - alpha) * gamma * mu
  let b : ℝ := 2 * alpha * (lam * gamma + 3 * gamma ^ 2 * sigma ^ 2)
  have hb : 0 < b := by
    have := mul_nonneg hwqsm.lam_nonneg hgamma_pos.le
    have : 0 < 3 * gamma ^ 2 * sigma ^ 2 := by positivity
    dsimp [b]; nlinarith
  refine ⟨c, hc, b / c, div_pos hb hc.1, fun {_ _ P ℱ _ x _ _} hora hstep hx0 t ↦ ?_⟩
  have : IsProbabilityMeasure P := (isFilteredSEGOracle_iff.mp hora).1
  obtain ⟨hx_L2, hone⟩ := seg_condExp_one_step hwqsm hlip hora hstep hx0 halpha0 halpha1
    hgamma_pos hgamma_le
  have ha_rec : ∀ k, ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂P ≤
      (1 - c) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P) + b := fun k ↦ by
    have hxt_int := memLp_sub_const_sq_int xStar (hx_L2 k)
    have hrhs : Integrable (fun ω ↦ (1 - c) * ‖x k ω - xStar‖ ^ 2 + b) P :=
      (hxt_int.const_mul (1 - c)).add (integrable_const b)
    have hint_ce := integral_mono_ae integrable_condExp hrhs (hone k)
    rwa [integral_condExp (ℱ.le k), integral_add (hxt_int.const_mul (1 - c)) (integrable_const b),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hint_ce
  exact geometric_recurrence_bound
    (a := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P) (integral_nonneg fun _ ↦ sq_nonneg _)
    hc.1 hc.2 hb ha_rec t

/-- Deterministic-initialization specialization of `lem_ratesSEG` (`x 0 = fun _ ↦ x₀`). -/
theorem lem_ratesSEG_const.{u}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha gamma : ℝ}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hsigma : 0 < sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ 1 / (2 * mu + Real.sqrt 3 * ell)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ c' > 0,
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
        {𝒢 : ℕ → MeasurableSpace Ω} {x ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
        (x₀ : EuclideanSpace ℝ (Fin d)),
        IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma →
        (∀ t ω, x (t + 1) ω = segStep V alpha gamma (x t ω) (ξ₁ t ω) (ξ₂ t ω)) →
        (∀ ω, x 0 ω = x₀) →
        ∀ t, ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂P ≤ (1 - c) ^ t * ‖x₀ - xStar‖ ^ 2 + c' := by
  obtain ⟨c, hc, c', hc', hbound⟩ :=
    lem_ratesSEG.{u} hwqsm hlip hsigma halpha0 halpha1 hgamma_pos hgamma_le
  refine ⟨c, hc, c', hc', fun {_ _ P _ _ x _ _} x₀ hora hstep hx0 t ↦ ?_⟩
  have : IsProbabilityMeasure P := (isFilteredSEGOracle_iff.mp hora).1
  have hx0_eq : x 0 = fun _ ↦ x₀ := funext hx0
  simpa [hx0_eq, integral_const, probReal_univ] using
    hbound hora hstep (hx0_eq ▸ memLp_const x₀) t

/-- Unified finite-time geometric convergence theorem for SGDA and SEG
(`thm:convergence` / `app:thm:convergence`). -/
theorem thm_convergence.{u}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam sigma : ℝ}
    (hwqsm : IsWQSM V xStar mu lam) (hsigma : 0 < sigma) :
    (∀ {L gamma : ℝ},
      Measurable V → HasLinearGrowth V L → 0 < gamma → gamma < mu / L ^ 2 →
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ c' > 0,
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
          {x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (x₀ : EuclideanSpace ℝ (Fin d)),
          IsFilteredSGDAOracle P ℱ x ξ sigma →
          (∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω)) →
          (∀ ω, x 0 ω = x₀) →
          ∀ t, ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂P ≤ (1 - c) ^ t * ‖x₀ - xStar‖ ^ 2 + c') ∧
    (∀ {ell alpha gamma : ℝ},
      IsLipschitzOp V ell → 0 < alpha → alpha < 1 → 0 < gamma →
      gamma < 1 / (2 * mu + Real.sqrt 3 * ell) →
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ c' > 0,
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
          {𝒢 : ℕ → MeasurableSpace Ω} {x ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
          (x₀ : EuclideanSpace ℝ (Fin d)),
          IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma →
          (∀ t ω, x (t + 1) ω = segStep V alpha gamma (x t ω) (ξ₁ t ω) (ξ₂ t ω)) →
          (∀ ω, x 0 ω = x₀) →
          ∀ t, ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂P ≤ (1 - c) ^ t * ‖x₀ - xStar‖ ^ 2 + c') :=
  ⟨fun hV hlg hgp hgl ↦ lem_exponentialSGDA_const.{u} hV hwqsm hlg hsigma hgp hgl,
   fun hlip ha0 ha1 hgp hgl ↦ lem_ratesSEG_const.{u} hwqsm hlip hsigma ha0 ha1 hgp hgl.le⟩

private lemma seg_c2_pos {mu lam alpha sigma gamma : ℝ} (hmu : 0 < mu) (hlam : 0 ≤ lam)
    (ha0 : 0 < alpha) (ha1 : alpha < 1) (hg : 0 < gamma) (hs : 0 < sigma) :
    0 < alpha * (6 * gamma ^ 2 * sigma ^ 2 + 2 * gamma * lam + (1 - alpha) * gamma * mu) := by
  have : 0 < 6 * gamma ^ 2 * sigma ^ 2 := by positivity
  have := mul_nonneg (mul_nonneg zero_le_two hg.le) hlam
  have := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le) hg.le) hmu.le
  exact mul_pos ha0 (by linarith)

/-- Filtered one-step Lyapunov energy quasi-descent inequality for SEG centered at any solution
`x₁ ∈ viSolutions V` (`cor:energy` / `cor:energy_app`). -/
theorem cor_energy_seg.{u}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha gamma : ℝ}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hsigma : 0 < sigma) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell)) :
    ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ > 0,
      ∀ {x₁ : EuclideanSpace ℝ (Fin d)}, x₁ ∈ viSolutions V →
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
          {𝒢 : ℕ → MeasurableSpace Ω} {x ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
          IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma →
          (∀ t ω, x (t + 1) ω = segStep V alpha gamma (x t ω) (ξ₁ t ω) (ξ₂ t ω)) →
          MemLp (x 0) 2 P →
          ∀ t, P[fun ω ↦ lyapunovEnergy x₁ (x (t + 1) ω) | ℱ t] ≤ᵐ[P]
            fun ω ↦ c₁ * lyapunovEnergy x₁ (x t ω) + c₂ := by
  obtain ⟨_, hc₁⟩ := seg_contraction_factor_mem_Ioo hwqsm.mu_pos hlip.pos halpha0 halpha1
    hgamma_pos hgamma_lt.le
  let c₁ : ℝ := 1 - alpha * (1 - alpha) * gamma * mu
  let c₂ : ℝ := alpha * (6 * gamma ^ 2 * sigma ^ 2 + 2 * gamma * lam + (1 - alpha) * gamma * mu)
  have hc₂ : 0 < c₂ :=
    seg_c2_pos hwqsm.mu_pos hwqsm.lam_nonneg halpha0 halpha1 hgamma_pos hsigma
  obtain ⟨c₁', hc₁', c₂', hc₂', hshift⟩ :=
    condExp_energy_quasi_descent_change_center.{u} hwqsm hc₁ hc₂
  refine ⟨c₁', hc₁', c₂', hc₂', fun {x₁} hx₁ {_ _ P ℱ _ x _ _} hora hstep hx0 t ↦ ?_⟩
  have : IsProbabilityMeasure P := (isFilteredSEGOracle_iff.mp hora).1
  obtain ⟨hx_L2, hone⟩ := seg_condExp_one_step hwqsm hlip hora hstep hx0 halpha0 halpha1
    hgamma_pos hgamma_lt.le
  have hadd : P[fun ω ↦ lyapunovEnergy xStar (x (t + 1) ω) | ℱ t] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ ‖x (t + 1) ω' - xStar‖ ^ 2 | ℱ t] ω + 1 := by
    have h := condExp_add (memLp_sub_const_sq_int xStar (hx_L2 (t + 1)))
      (integrable_const (1 : ℝ)) (ℱ t)
    rw [condExp_const (ℱ.le t)] at h
    rwa [show (fun ω ↦ lyapunovEnergy xStar (x (t + 1) ω)) = (fun ω ↦ ‖x (t + 1) ω - xStar‖ ^ 2) +
      fun _ ↦ (1 : ℝ) from funext fun ω ↦ lyapunovEnergy_apply xStar (x (t + 1) ω)]
  have h_xStar : P[fun ω ↦ lyapunovEnergy xStar (x (t + 1) ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ c₁ * lyapunovEnergy xStar (x t ω) + c₂ := by
    filter_upwards [hadd, hone t] with ω ha h1
    dsimp [c₁, c₂] at *
    rw [lyapunovEnergy_apply]
    linarith
  exact hshift hx₁ (hx_L2 (t + 1)) h_xStar

/-- Unified filtered one-step Lyapunov energy quasi-descent inequality for SGDA and SEG centered
at any solution `x₁ ∈ viSolutions V` (`cor:energy` / `cor:energy_app`). -/
theorem cor_energy.{u}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam sigma : ℝ}
    (hwqsm : IsWQSM V xStar mu lam) (hsigma : 0 < sigma) :
    (∀ {L gamma : ℝ},
      Measurable V → HasLinearGrowth V L → 0 < gamma → gamma < mu / L ^ 2 →
      ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ > 0,
        ∀ {x₁ : EuclideanSpace ℝ (Fin d)}, x₁ ∈ viSolutions V →
          ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
            {x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
            IsFilteredSGDAOracle P ℱ x ξ sigma →
            (∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω)) →
            MemLp (x 0) 2 P →
            ∀ t, P[fun ω ↦ lyapunovEnergy x₁ (x (t + 1) ω) | ℱ t] ≤ᵐ[P]
              fun ω ↦ c₁ * lyapunovEnergy x₁ (x t ω) + c₂) ∧
    (∀ {ell alpha gamma : ℝ},
      IsLipschitzOp V ell → 0 < alpha → alpha < 1 → 0 < gamma →
      gamma < 1 / (2 * mu + Real.sqrt 3 * ell) →
      ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ > 0,
        ∀ {x₁ : EuclideanSpace ℝ (Fin d)}, x₁ ∈ viSolutions V →
          ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
            {𝒢 : ℕ → MeasurableSpace Ω} {x ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
            IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma →
            (∀ t ω, x (t + 1) ω = segStep V alpha gamma (x t ω) (ξ₁ t ω) (ξ₂ t ω)) →
            MemLp (x 0) 2 P →
            ∀ t, P[fun ω ↦ lyapunovEnergy x₁ (x (t + 1) ω) | ℱ t] ≤ᵐ[P]
              fun ω ↦ c₁ * lyapunovEnergy x₁ (x t ω) + c₂) :=
  ⟨fun hV hlg hgp hgl ↦ cor_energy_sgda.{u} hV hwqsm hlg hsigma hgp hgl,
   fun hlip ha0 ha1 hgp hgl ↦ cor_energy_seg.{u} hwqsm hlip hsigma ha0 ha1 hgp hgl⟩

/-- Kernel-form Lyapunov energy quasi-descent inequality for `segKernel V alpha gamma νU`. -/
theorem segKernel_energy_quasi_descent
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell alpha sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell)) :
    ∃ c₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂ > 0, ∀ x,
      Integrable (lyapunovEnergy xStar) (segKernel V alpha gamma νU x) ∧
        ∫ y, lyapunovEnergy xStar y ∂(segKernel V alpha gamma νU x) ≤
          c₁ * lyapunovEnergy xStar x + c₂ := by
  obtain ⟨hM, hsigma, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  have hV : Measurable V := hlip.measurable
  obtain ⟨_, hc₁⟩ := seg_contraction_factor_mem_Ioo hwqsm.mu_pos hlip.pos halpha0 halpha1
    hgamma_pos hgamma_lt.le
  let c₁ : ℝ := 1 - alpha * (1 - alpha) * gamma * mu
  let c₂ : ℝ := alpha * (6 * gamma ^ 2 * sigma ^ 2 + 2 * gamma * lam + (1 - alpha) * gamma * mu)
  refine ⟨c₁, hc₁, c₂, seg_c2_pos hwqsm.mu_pos hwqsm.lam_nonneg halpha0 halpha1 hgamma_pos
    hsigma, fun x ↦ ?_⟩
  have htri := measurable_segStep_triple hV alpha gamma
  let κ₁ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    ((Kernel.id ×ₖ νU.comap (fun p ↦ segHalfStep V gamma p.1 p.2)
      (measurable_uncurry_segHalfStep hV gamma)).map
      (fun q ↦ segStep V alpha gamma q.1.1 q.1.2 q.2)).comap (Prod.mk x) measurable_prodMk_left
  have hκ₁_apply : ∀ u₁, κ₁ u₁ =
      (νU (segHalfStep V gamma x u₁)).map (segStep V alpha gamma x u₁) := fun u₁ ↦ by
    simp only [κ₁, Kernel.comap_apply, Kernel.map_apply _ htri, Kernel.prod_apply, Kernel.id_apply]
    rw [Measure.dirac_prod, Measure.map_map htri measurable_prodMk_left]; rfl
  have hseg_bind : segKernel V alpha gamma νU x = (νU x).bind κ₁ :=
    (segKernel_apply hV alpha gamma νU x).trans
      (Measure.bind_congr_right (Filter.Eventually.of_forall fun u₁ ↦ (hκ₁_apply u₁).symm))
  have hm₂ : ∀ u₁, Measurable (segStep V alpha gamma x u₁) := fun u₁ ↦
    htri.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  have hmap_int : ∀ u₁, Integrable (fun u₂ ↦ lyapunovEnergy xStar (segStep V alpha gamma x u₁ u₂))
      (νU (segHalfStep V gamma x u₁)) := fun u₁ ↦ by
    let xHalf := segHalfStep V gamma x u₁; let a := x - xStar - (alpha * gamma) • V xHalf
    have hdom : Integrable (fun u₂ ↦ 2 * ‖a‖ ^ 2 + 2 * (alpha * gamma) ^ 2 * ‖u₂‖ ^ 2 + 1)
        (νU xHalf) :=
      ((integrable_const _).add ((hvar xHalf).1.const_mul _)).add (integrable_const 1)
    refine hdom.mono' ((continuous_lyapunovEnergy xStar).measurable.comp
      (hm₂ u₁)).aestronglyMeasurable (Filter.Eventually.of_forall fun u₂ ↦ ?_)
    rw [Real.norm_of_nonneg (lyapunovEnergy_pos xStar _).le, lyapunovEnergy_apply,
      show segStep V alpha gamma x u₁ u₂ - xStar = a - (alpha * gamma) • u₂ by
        simp only [segStep_apply, a, xHalf, smul_add]; abel]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le a ((alpha * gamma) • u₂)).trans_eq
      (by rw [norm_smul, Real.norm_of_nonneg (mul_pos halpha0 hgamma_pos).le])) 2,
      sq_nonneg (‖a‖ - (alpha * gamma) * ‖u₂‖)]
  have hinner_bound : ∀ u₁, ∫ y, lyapunovEnergy xStar y ∂(κ₁ u₁) ≤
      c₁ * lyapunovEnergy xStar x + alpha * (1 - alpha) * gamma * mu +
        2 * alpha * lam * gamma + 3 * alpha * gamma ^ 2 * (‖u₁‖ ^ 2 + sigma ^ 2) := fun u₁ ↦ by
    rw [hκ₁_apply u₁, integral_map (hm₂ u₁).aemeasurable
      (continuous_lyapunovEnergy xStar).aestronglyMeasurable]
    let xHalf := segHalfStep V gamma x u₁
    have hu_int : Integrable (fun u₂ ↦ u₂) (νU xHalf) := (hmean xHalf).1
    have hinn_zero : ∫ u₂, inner ℝ u₂ (xHalf - xStar) ∂(νU xHalf) = 0 := by
      rw [show (fun u₂ ↦ inner ℝ u₂ (xHalf - xStar)) = fun u₂ ↦ inner ℝ (xHalf - xStar) u₂ from
        funext fun u₂ ↦ real_inner_comm _ _, integral_inner hu_int _, (hmean xHalf).2,
        inner_zero_right]
    let B₀ : ℝ := c₁ * ‖x - xStar‖ ^ 2 + 2 * alpha * lam * gamma +
      3 * alpha * gamma ^ 2 * ‖u₁‖ ^ 2 + 1
    have h12 : Integrable (fun u₂ ↦ B₀ + 3 * alpha * gamma ^ 2 * ‖u₂‖ ^ 2) (νU xHalf) :=
      (integrable_const B₀).add ((hvar xHalf).1.const_mul _)
    have h3 : Integrable (fun u₂ ↦ 2 * alpha * gamma * inner ℝ u₂ (xHalf - xStar)) (νU xHalf) :=
      (hu_int.inner_const (xHalf - xStar)).const_mul _
    have h123 : Integrable (fun u₂ ↦ B₀ + 3 * alpha * gamma ^ 2 * ‖u₂‖ ^ 2 -
        2 * alpha * gamma * inner ℝ u₂ (xHalf - xStar)) (νU xHalf) := h12.sub h3
    have hle := integral_mono (hmap_int u₁) h123 fun u₂ ↦ by
      rw [lyapunovEnergy_apply]; dsimp [B₀, c₁, xHalf]
      linarith [segStep_norm_sub_sq_le hwqsm hlip halpha0 halpha1 hgamma_pos hgamma_lt.le x u₁ u₂]
    rw [integral_sub h12 h3, integral_add (integrable_const B₀) ((hvar xHalf).1.const_mul _),
      integral_const, integral_const_mul, integral_const_mul, hinn_zero, mul_zero, sub_zero,
      probReal_univ, smul_eq_mul, one_mul] at hle
    have := mul_le_mul_of_nonneg_left (hvar xHalf).2 (by positivity : 0 ≤ 3 * alpha * gamma ^ 2)
    rw [lyapunovEnergy_apply]; dsimp [B₀, c₁] at *; linarith
  let D₀ : ℝ := c₁ * lyapunovEnergy xStar x + alpha * (1 - alpha) * gamma * mu +
    2 * alpha * lam * gamma + 3 * alpha * gamma ^ 2 * sigma ^ 2
  have hdom : Integrable (fun u₁ ↦ D₀ + 3 * alpha * gamma ^ 2 * ‖u₁‖ ^ 2) (νU x) :=
    (integrable_const D₀).add ((hvar x).1.const_mul _)
  have houter_int : Integrable (fun u₁ ↦ ∫ y, lyapunovEnergy xStar y ∂(κ₁ u₁)) (νU x) := by
    refine hdom.mono' ((continuous_lyapunovEnergy xStar).stronglyMeasurable.integral_kernel
      ).aestronglyMeasurable (Filter.Eventually.of_forall fun u₁ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ (lyapunovEnergy_pos xStar y).le)]
    have := hinner_bound u₁; dsimp [D₀]; linarith
  have hint_seg : Integrable (lyapunovEnergy xStar) (segKernel V alpha gamma νU x) :=
    hseg_bind ▸ (Measure.integrable_bind_iff κ₁.measurable
      (continuous_lyapunovEnergy xStar).aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun u₁ ↦ (hκ₁_apply u₁).symm ▸ (integrable_map_measure
        (continuous_lyapunovEnergy xStar).aestronglyMeasurable (hm₂ u₁).aemeasurable).mpr
        (hmap_int u₁),
       houter_int.congr (Filter.Eventually.of_forall fun u₁ ↦ integral_congr_ae
        (Filter.Eventually.of_forall fun y ↦ (Real.norm_of_nonneg (lyapunovEnergy_pos xStar y).le
          ).symm))⟩
  refine ⟨hint_seg, ?_⟩
  rw [hseg_bind, Measure.integral_bind κ₁.measurable.aemeasurable (hseg_bind ▸ hint_seg)]
  have hmono := integral_mono houter_int hdom fun u₁ ↦ by
    have := hinner_bound u₁; dsimp [D₀]; linarith
  rw [integral_add (integrable_const D₀) ((hvar x).1.const_mul _), integral_const,
    integral_const_mul, probReal_univ, smul_eq_mul, one_mul] at hmono
  have := mul_le_mul_of_nonneg_left (hvar x).2 (by positivity : 0 ≤ 3 * alpha * gamma ^ 2)
  dsimp [c₁, c₂, D₀] at *; linarith

end SEGConvergence

/-! ### 5. Erratum Counterexample for Conditional `lem:exponentialSGDA` -/

section ErratumCounterexample

private def erratumMeas : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
private local instance instErratumMeasProb : IsProbabilityMeasure erratumMeas := by
  dsimp [erratumMeas]; infer_instance

private def erratumEmbed : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 (fun _ ↦ r)
  map_add' _ _ := by ext i; fin_cases i; simp
  map_smul' _ _ := by ext i; fin_cases i; simp
  cont := (PiLp.continuous_toLp 2 fun _ ↦ ℝ).comp (continuous_pi fun _ ↦ continuous_id)

private lemma erratumEmbed_norm (r : ℝ) : ‖erratumEmbed r‖ = |r| := by
  simp [erratumEmbed, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private def erratumCoord (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k
private lemma erratumCoord_sm (k : ℕ) : StronglyMeasurable (erratumCoord k) :=
  (continuous_apply k).stronglyMeasurable

private def erratumFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq t := Nat.casesOn t ⊥ (Filtration.natural erratumCoord erratumCoord_sm)
  mono' i j hij := match i, j with
    | 0, _ => bot_le
    | _ + 1, 0 => by omega
    | _ + 1, _ + 1 => (Filtration.natural erratumCoord erratumCoord_sm).mono (by omega)
  le' t := match t with
    | 0 => bot_le
    | t' + 1 => (Filtration.natural erratumCoord erratumCoord_sm).le t'

private def erratumXi (t : ℕ) (ω : ℕ → ℝ) : EuclideanSpace ℝ (Fin 1) :=
  erratumEmbed (erratumCoord t ω)

private def erratumX : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1)
  | 0, _ => 0
  | t + 1, ω => sgdaStep id (1 / 2) (erratumX t ω) (erratumXi t ω)

private lemma erratum_map_coord (t : ℕ) : erratumMeas.map (erratumCoord t) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) t

private lemma erratum_xi_sm (t : ℕ) : StronglyMeasurable[erratumFiltration (t + 1)] (erratumXi t) :=
  erratumEmbed.continuous.comp_stronglyMeasurable
    (Filtration.stronglyAdapted_natural erratumCoord_sm t)

private lemma erratum_x_sm (t : ℕ) : StronglyMeasurable[erratumFiltration t] (erratumX t) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    have hx_up := ih.mono (erratumFiltration.mono (Nat.le_succ t))
    rw [show erratumX (t + 1) = fun ω ↦ erratumX t ω - (1 / 2 : ℝ) •
      (erratumX t ω + erratumXi t ω) from funext fun ω ↦ by
        simp only [erratumX, sgdaStep_apply, id_eq]]
    exact hx_up.sub ((hx_up.add (erratum_xi_sm t)).const_smul (1 / 2 : ℝ))

private lemma erratum_xi_L2 (t : ℕ) : MemLp (erratumXi t) 2 erratumMeas := by
  have hm : MemLp (id : ℝ → ℝ) 2 (erratumMeas.map (erratumCoord t)) :=
    (erratum_map_coord t).symm ▸ memLp_id_gaussianReal 2
  refine memLp_two_linear_bound ((memLp_map_measure_iff hm.aestronglyMeasurable
    (erratumCoord_sm t).measurable.aemeasurable).mp hm)
    (erratumEmbed.continuous.comp_stronglyMeasurable (erratumCoord_sm t)).aestronglyMeasurable
    (A := 0) (B := 1) fun ω ↦ by
      rw [zero_add, one_mul, Real.norm_eq_abs]; exact (erratumEmbed_norm _).le

private lemma erratum_condExp_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (t : ℕ) {f : ℝ → E} (hf : Continuous f) :
    erratumMeas[fun ω ↦ f (erratumCoord t ω) | erratumFiltration t] =ᵐ[erratumMeas]
      fun _ ↦ ∫ r : ℝ, f r ∂gaussianReal 0 1 := by
  have hind : Indep (MeasurableSpace.comap (erratumCoord t) inferInstance)
      (erratumFiltration t) erratumMeas := match t with
    | 0 => indep_bot_right _
    | k + 1 => (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
        ).indep_comap_natural_of_lt erratumCoord_sm (Nat.lt_succ_self k)
  have hm : ∫ ω, f (erratumCoord t ω) ∂erratumMeas = ∫ r : ℝ, f r ∂gaussianReal 0 1 := by
    rw [← erratum_map_coord t, integral_map (erratumCoord_sm t).measurable.aemeasurable
      hf.aestronglyMeasurable]
  exact (condExp_indep_eq (erratumCoord_sm t).measurable.comap_le (erratumFiltration.le t)
    (hf.comp_stronglyMeasurable (comap_measurable (erratumCoord t)).stronglyMeasurable)
    hind).trans (Filter.Eventually.of_forall fun _ ↦ hm)

private lemma erratum_xi_mean (t : ℕ) :
    erratumMeas[erratumXi t | erratumFiltration t] =ᵐ[erratumMeas] 0 := by
  have hz : ∫ r : ℝ, erratumEmbed r ∂gaussianReal 0 1 = 0 := by
    rw [show (fun r : ℝ ↦ erratumEmbed r) = fun r ↦ erratumEmbed (id r) from rfl,
      erratumEmbed.integral_comp_comm ((memLp_id_gaussianReal 1).integrable le_rfl)]
    dsimp only [id_eq]; rw [integral_id_gaussianReal, map_zero]
  filter_upwards [erratum_condExp_coord t erratumEmbed.continuous] with ω hω; exact hω.trans hz

private lemma erratum_xi_var_eq (t : ℕ) :
    erratumMeas[fun ω ↦ ‖erratumXi t ω‖ ^ 2 | erratumFiltration t] =ᵐ[erratumMeas]
      fun _ ↦ (1 : ℝ) := by
  rw [show (fun ω ↦ ‖erratumXi t ω‖ ^ 2) = fun ω ↦ (erratumCoord t ω) ^ 2 from funext fun ω ↦ by
    simp [erratumXi, erratumEmbed_norm]]
  have hv := variance_id_gaussianReal (μ := 0) (v := (1 : NNReal))
  rw [variance_eq_integral aemeasurable_id] at hv
  have h1 : ∫ r : ℝ, r ^ 2 ∂gaussianReal 0 1 = 1 := by simpa [integral_id_gaussianReal] using hv
  filter_upwards [erratum_condExp_coord t (continuous_pow 2)] with ω hω; exact hω.trans h1

private lemma erratum_oracle :
    IsFilteredSGDAOracle erratumMeas erratumFiltration erratumX erratumXi 1 :=
  isFilteredSGDAOracle_iff.mpr ⟨inferInstance, one_pos, erratum_x_sm, erratum_xi_sm,
    erratum_xi_L2, erratum_xi_mean, fun t ↦ by
      filter_upwards [erratum_xi_var_eq t] with ω hω; linarith⟩

/-- Counterexample witnessing that the conditional-expectation form of `\label{lem:exponentialSGDA}`
(`Appendix/App-convergence.tex:62`) fails for unbounded Gaussian noise even in 1D with `V = id`,
`mu = L = 1`, `lam = 0`, `gamma = 1 / 2`, and `x 0 = 0`: at `t = 1`,
`P[‖x 2‖ ^ 2 | ℱ 1] = (1 / 4) * ‖x 1‖ ^ 2 + 1 / 4`, which exceeds any constant `c'` on an event
of positive Gaussian measure. -/
theorem erratum_lem_exponentialSGDA_condExp :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      IsWQSM (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 0 1 0 ∧
        HasLinearGrowth (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 1 ∧
        Measurable (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) ∧
        IsFilteredSGDAOracle P ℱ x ξ 1 ∧
        (∀ t ω, x (t + 1) ω = sgdaStep id (1 / 2) (x t ω) (ξ t ω)) ∧
        (∀ ω, x 0 ω = 0) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 / 1 ^ 2 ∧
        ¬ ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ c' > 0, ∀ t,
          P[fun ω ↦ ‖x (t + 1) ω - 0‖ ^ 2 | ℱ t] ≤ᵐ[P]
            fun _ ↦ (1 - c) ^ t * ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2 + c' := by
  refine ⟨ℕ → ℝ, inferInstance, erratumMeas, erratumFiltration, erratumX, erratumXi,
    isWQSM_iff.mpr ⟨mem_viSolutions_iff.mpr rfl, one_pos, le_rfl, fun z ↦ by
      simp only [sub_zero, id_eq, real_inner_self_eq_norm_sq, one_mul, le_refl]⟩,
    hasLinearGrowth_iff.mpr ⟨one_pos, fun z ↦ by rw [one_mul, id_eq]; linarith [norm_nonneg z]⟩,
    measurable_id, erratum_oracle, fun _ _ ↦ rfl, fun _ ↦ rfl, by norm_num, by norm_num, ?_⟩
  rintro ⟨c, -, c', hc', hbound⟩
  have hx1_eq : erratumX 1 = fun ω ↦ -(1 / 2 : ℝ) • erratumXi 0 ω := funext fun ω ↦ by
    simp [erratumX, sgdaStep_apply, neg_smul]
  have hx1_L2 : MemLp (erratumX 1) 2 erratumMeas :=
    hx1_eq ▸ (erratum_xi_L2 0).const_smul (-(1 / 2 : ℝ))
  have hx1_sq_int := memLp_sq_int hx1_L2
  have hsplit := condExp_sub_add (erratumFiltration 1) (hx1_sq_int.const_mul (1 / 4 : ℝ))
    ((integrable_inner_of_memLp hx1_L2 (erratum_xi_L2 1)).const_mul (1 / 2 : ℝ))
    ((memLp_sq_int (erratum_xi_L2 1)).const_mul (1 / 4 : ℝ))
  have hx2_sq : (fun ω ↦ ‖erratumX 2 ω - 0‖ ^ 2) = fun ω ↦ (1 / 4 : ℝ) * ‖erratumX 1 ω‖ ^ 2 -
      (1 / 2 : ℝ) * inner ℝ (erratumX 1 ω) (erratumXi 1 ω) +
      (1 / 4 : ℝ) * ‖erratumXi 1 ω‖ ^ 2 := funext fun ω ↦ by
    have hsub : erratumX 2 ω - 0 = (1 / 2 : ℝ) • (erratumX 1 ω - erratumXi 1 ω) := by
      rw [sub_zero, show erratumX 2 ω = sgdaStep id (1 / 2) (erratumX 1 ω) (erratumXi 1 ω)
        from rfl, sgdaStep_apply, id_eq]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, norm_sub_sq_real]; ring
  have hce₁ : erratumMeas[fun ω ↦ (1 / 4 : ℝ) * ‖erratumX 1 ω‖ ^ 2 | erratumFiltration 1] =
      fun ω ↦ (1 / 4 : ℝ) * ‖erratumX 1 ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (erratumFiltration.le 1)
      (((erratum_x_sm 1).norm.pow 2).const_mul (1 / 4 : ℝ)) (hx1_sq_int.const_mul (1 / 4 : ℝ))
  have hae_coord : ∀ᵐ ω ∂erratumMeas, (1 / 16 : ℝ) * (erratumCoord 0 ω) ^ 2 + 1 / 4 ≤ c' := by
    rw [← hx2_sq] at hsplit
    filter_upwards [hbound 1, hsplit, condExp_smul (μ := erratumMeas) (1 / 2 : ℝ)
        (fun ω ↦ inner ℝ (erratumX 1 ω) (erratumXi 1 ω)) (erratumFiltration 1),
      condExp_inner_zero_of_condExp_zero (erratum_x_sm 1) hx1_L2 (erratum_xi_L2 1)
        (erratum_xi_mean 1), condExp_smul (μ := erratumMeas) (1 / 4 : ℝ)
        (fun ω ↦ ‖erratumXi 1 ω‖ ^ 2) (erratumFiltration 1), erratum_xi_var_eq 1] with
      ω hb hs ha2 hz ha3 hv
    change erratumMeas[fun ω ↦ (1 / 2 : ℝ) * inner ℝ (erratumX 1 ω) (erratumXi 1 ω) |
      erratumFiltration 1] ω = _ at ha2
    change erratumMeas[fun ω ↦ (1 / 4 : ℝ) * ‖erratumXi 1 ω‖ ^ 2 |
      erratumFiltration 1] ω = _ at ha3
    rw [ha2, Pi.smul_apply, smul_eq_mul, hz, Pi.zero_apply, mul_zero] at hs
    rw [ha3, Pi.smul_apply, smul_eq_mul, hv, mul_one, hce₁] at hs
    have hx1_sq : ‖erratumX 1 ω‖ ^ 2 = (1 / 4 : ℝ) * (erratumCoord 0 ω) ^ 2 := by
      rw [congr_fun hx1_eq ω, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num), mul_pow,
        show erratumXi 0 ω = erratumEmbed (erratumCoord 0 ω) from rfl, erratumEmbed_norm, sq_abs]
      norm_num
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hb
    change erratumMeas[fun ω ↦ ‖erratumX 2 ω - 0‖ ^ 2 | erratumFiltration 1] ω ≤ c' at hb
    rw [hs] at hb; dsimp only at hb; rw [hx1_sq] at hb; linarith
  let R : ℝ := Real.sqrt (16 * c') + 1
  have hvol_zero : volume (Set.Ioc R (R + 1)) = 0 := by
    refine gaussianReal_absolutelyContinuous' 0 one_ne_zero ?_
    rw [← erratum_map_coord 0, Measure.map_apply (erratumCoord_sm 0).measurable measurableSet_Ioc]
    refine measure_mono_null (fun ω (hω : erratumCoord 0 ω ∈ Set.Ioc R (R + 1)) ↦ ?_)
      (ae_iff.mp hae_coord)
    have hR : 0 < R := by positivity
    have h1 : Real.sqrt (16 * c') < R := by linarith
    have hsq_R : 16 * c' < R ^ 2 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 16 * c'), Real.sqrt_nonneg (16 * c')]
    have hsq_coord : R ^ 2 < (erratumCoord 0 ω) ^ 2 := by nlinarith [hω.1, hR]
    change ¬ ((1 / 16 : ℝ) * (erratumCoord 0 ω) ^ 2 + 1 / 4 ≤ c'); linarith
  rw [Real.volume_Ioc] at hvol_zero; simp at hvol_zero

end ErratumCounterexample

end Papers.arxiv_2306_16502
