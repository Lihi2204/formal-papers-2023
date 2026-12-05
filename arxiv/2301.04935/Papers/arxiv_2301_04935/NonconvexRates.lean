module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Robert M. Gower, Michael
   Ulbrich, "A Stochastic Proximal Polyak Step Size", arXiv:2301.04935 (v1),
   https://arxiv.org/abs/2301.04935v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04935.NonconvexBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2301_04935.Appendix

/-!
# Smooth Weakly Convex Nonconvex Convergence Rates for `ProxSPS`

Nonconvex convergence rate theorems and positivity counterexample for stochastic proximal Polyak
step-size iterations on weakly convex composite objectives `TauCeti.erealCompositeObj f φ`
(`TauCeti.compositeObj f φ`) over separable real Hilbert spaces:

* General repaired convergence theorems for all `lam ≥ 0` retaining the exact factor
  `1 + α_k * lam` on weighted-sum, minimum-iterate `O(log K / √K)`, and uniform-iterate
  `O(1 / √K)` Moreau-envelope stationarity bounds.
* Exact unscaled convergence theorems in the convex-regularizer regime `lam = 0`.
* Explicit one-dimensional counterexample (`lam = 10 > 0`) refuting all three unscaled `lam = 0`
  bounds simultaneously when `lam > 0`.

## Main declarations

* `Papers.arxiv_2301_04935.proxSPS_nonconvex_weighted_sum_le`,
  `Papers.arxiv_2301_04935.proxSPS_nonconvex_weighted_sum_le_sq`,
  `Papers.arxiv_2301_04935.proxSPS_nonconvex_min_iterate_le`,
  `Papers.arxiv_2301_04935.proxSPS_nonconvex_uniform_iterate_le`
* `Papers.arxiv_2301_04935.proxSPS_exact_nonconv_reg_weighted_sum`,
  `Papers.arxiv_2301_04935.proxSPS_exact_nonconv_reg_min_iterate`,
  `Papers.arxiv_2301_04935.proxSPS_exact_nonconv_reg_uniform_iterate`,
  `Papers.arxiv_2301_04935.proxSPS_exact_nonconv_reg_pos_lam_counterexample`

## Source correspondence

Fabian Schaipp, Robert M. Gower, and Michael Ulbrich, *"A Stochastic Proximal Polyak Step Size"*,
`arXiv:2301.04935v1`: Section 4.3.2 (`thm:exact-nonconv-reg`,
`eqn:moreau-env-recurse-reg`, min-iterate and uniform-iterate rates) and Appendix A.3 (proof of
`thm:exact-nonconv-reg`). Composite objectives reuse `TauCeti.erealCompositeObj` and
`TauCeti.compositeObj`.

## Formalization Notes

In `arXiv:2301.04935v1`, Appendix A.3 drops the `(1 + α_k * λ)` factor multiplying
`‖x^{k+1} - x̂^k‖²` when `λ > 0`, making all three literal `λ = 0`-form bounds of
`thm:exact-nonconv-reg` fail for `λ > 0` (`proxSPS_exact_nonconv_reg_pos_lam_counterexample`).
Both the exact `λ = 0` statements and repaired `λ ≥ 0` bounds with `1 + α_k * λ` retained are
proved here.

## Axioms

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_04935

noncomputable section


/-! ### Repaired nonconvex `ProxSPS` convergence rates (`lam ≥ 0`) -/

section RepairedNonconvexRates

/-- **Repaired weighted-sum nonconvex convergence rate (`lam ≥ 0`)**: retains the exact weight
`α k / (1 + α k * lam)` on the Moreau-envelope gradient norm squared, valid for all `lam ≥ 0`
satisfying `η * (ρ_bar - lam) < 1`. -/
theorem proxSPS_nonconvex_weighted_sum_le {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam L β θ : ℝ} {η : ℝ≥0} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ}
    {φ : E → EReal} {ρ : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ}
    {S : ℕ → Ω → 𝒮} (hφ : IsPhiAssum lam φ) (hC : HasLowerBound fLoss C)
    (hf_wc : ∀ s : 𝒮, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_nn : ∀ s : 𝒮, 0 ≤ ρ s) (hρ_int : Integrable ρ P)
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hnoise : HasGradNoise P gLoss gradF β)
    (hψ_bdd : BddBelow (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤}))
    (hθ : 1 < θ) (hη : 0 < η) (hη_cond : (η : ℝ) * (∫ s, ρ s ∂P - lam) < 1)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_ub : ∀ k : ℕ, α k ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹))
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss)) (hC_meas : Measurable C) (x₀ : E)
    (K : ℕ) :
    let ρ_bar := ∫ s, ρ s ∂P
    let psiInf := sInf (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤})
    let env := fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal
    let xSeq := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
    ∑ k ∈ Finset.range K, (α k / (1 + α k * lam)) * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ ≤
      2 * (env x₀ - psiInf) / (1 - (η : ℝ) * (ρ_bar - lam)) +
        (β * θ / ((η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) *
          ∑ k ∈ Finset.range K, α k ^ 2 / (1 + α k * lam) := by
  intro ρ_bar psiInf env xSeq
  obtain ⟨y₀, hy₀⟩ := hφ.isProper.exists_ne_top
  have hall := fun k ↦ integrable_proxSPSIter_and_moreauEnv hφ hC hf_wc hρ_nn hρ_int hfLoss_diff
    hfLoss_int hf_eq hf_smooth hnoise hψ_bdd hθ hη hη_cond hα_pos hα_ub hS_meas hS_law
    hS_indep hfLoss_meas hgLoss_meas hC_meas x₀ hy₀ k
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  have hden : 0 < 1 - (η : ℝ) * (ρ_bar - lam) := sub_pos.2 hη_cond
  have hfwc : NonsmoothOptimization.IsWeaklyConvex ρ_bar f := by
    rw [show f = fun z ↦ ∫ s, fLoss z s ∂P from funext hf_eq]
    exact isWeaklyConvex_integral_of_isWeaklyConvex P hf_wc hfLoss_int hρ_int
  have hsum_step : ∑ k ∈ Finset.range K,
      ((1 - (η : ℝ) * (ρ_bar - lam)) / 2 * (α k / (1 + α k * lam)) *
        ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ) ≤
      ∑ k ∈ Finset.range K, (∫ ω, env (xSeq k ω) ∂μ - ∫ ω, env (xSeq (k + 1) ω) ∂μ) +
        ∑ k ∈ Finset.range K, (β * θ / (2 * (η : ℝ))) * (α k ^ 2 / (1 + α k * lam)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := (hall k).2.2.2
    dsimp only [ρ_bar, env, xSeq] at hk ⊢
    linarith
  have htel : ∑ k ∈ Finset.range K,
      (∫ ω, env (xSeq k ω) ∂μ - ∫ ω, env (xSeq (k + 1) ω) ∂μ) =
      env x₀ - ∫ ω, env (xSeq K ω) ∂μ := by
    have hs := Finset.sum_range_sub' (fun m ↦ ∫ ω, env (xSeq m ω) ∂μ) K
    have h0 : ∫ ω, env (xSeq 0 ω) ∂μ = env x₀ := by simp [xSeq]
    rwa [h0] at hs
  have hK_lb : psiInf ≤ ∫ ω, env (xSeq K ω) ∂μ := by
    have hpt : ∀ ω : Ω, psiInf ≤ env (xSeq K ω) := fun ω ↦
      le_toReal_moreauYosida_compositeEReal hfwc hf_smooth.continuous hφ hη hη_cond
        (fun w hw ↦ csInf_le hψ_bdd ⟨w, hw, rfl⟩) (xSeq K ω)
    calc psiInf = ∫ _ : Ω, psiInf ∂μ := by simp
      _ ≤ ∫ ω, env (xSeq K ω) ∂μ := integral_mono (integrable_const _) (hall K).2.1 hpt
  rw [htel, ← Finset.mul_sum] at hsum_step
  have hlin : (1 - (η : ℝ) * (ρ_bar - lam)) / 2 *
      ∑ k ∈ Finset.range K, (α k / (1 + α k * lam)) * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ ≤
      (env x₀ - psiInf) + (β * θ / (2 * (η : ℝ))) *
        ∑ k ∈ Finset.range K, α k ^ 2 / (1 + α k * lam) := by
    have hmul_eq : ∑ k ∈ Finset.range K, (1 - (η : ℝ) * (ρ_bar - lam)) / 2 *
          ((α k / (1 + α k * lam)) * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ) =
        ∑ k ∈ Finset.range K, (1 - (η : ℝ) * (ρ_bar - lam)) / 2 *
          (α k / (1 + α k * lam)) * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← Finset.mul_sum] at hmul_eq
    linarith [hsum_step, hK_lb, hmul_eq]
  have hmult := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2 / (1 - (η : ℝ) * (ρ_bar - lam)) by
    positivity)
  have hlhs : 2 / (1 - (η : ℝ) * (ρ_bar - lam)) * ((1 - (η : ℝ) * (ρ_bar - lam)) / 2 *
      ∑ k ∈ Finset.range K, (α k / (1 + α k * lam)) * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ) =
      ∑ k ∈ Finset.range K, (α k / (1 + α k * lam)) * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ := by
    field_simp [hden.ne']
  have hrhs1 : 2 / (1 - (η : ℝ) * (ρ_bar - lam)) * (env x₀ - psiInf) =
      2 * (env x₀ - psiInf) / (1 - (η : ℝ) * (ρ_bar - lam)) := by ring
  have hrhs2 : 2 / (1 - (η : ℝ) * (ρ_bar - lam)) * ((β * θ / (2 * (η : ℝ))) *
      ∑ k ∈ Finset.range K, α k ^ 2 / (1 + α k * lam)) =
      (β * θ / ((η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) *
        ∑ k ∈ Finset.range K, α k ^ 2 / (1 + α k * lam) := by
    field_simp [hden.ne', hη_pos.ne']
  rw [hlhs, mul_add, hrhs1, hrhs2] at hmult
  exact hmult

/-- Corollarial looser bound replacing `∑ α_k^2 / (1 + α_k * lam)` by `∑ α_k^2` for `lam ≥ 0`. -/
theorem proxSPS_nonconvex_weighted_sum_le_sq {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam L β θ : ℝ} {η : ℝ≥0} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ}
    {φ : E → EReal} {ρ : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ}
    {S : ℕ → Ω → 𝒮} (hφ : IsPhiAssum lam φ) (hC : HasLowerBound fLoss C)
    (hf_wc : ∀ s : 𝒮, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_nn : ∀ s : 𝒮, 0 ≤ ρ s) (hρ_int : Integrable ρ P)
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hnoise : HasGradNoise P gLoss gradF β)
    (hψ_bdd : BddBelow (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤}))
    (hθ : 1 < θ) (hη : 0 < η) (hη_cond : (η : ℝ) * (∫ s, ρ s ∂P - lam) < 1)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_ub : ∀ k : ℕ, α k ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹))
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss)) (hC_meas : Measurable C) (x₀ : E)
    (K : ℕ) :
    let ρ_bar := ∫ s, ρ s ∂P
    let psiInf := sInf (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤})
    let env := fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal
    let xSeq := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
    ∑ k ∈ Finset.range K, (α k / (1 + α k * lam)) * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ ≤
      2 * (env x₀ - psiInf) / (1 - (η : ℝ) * (ρ_bar - lam)) +
        (β * θ / ((η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) *
          ∑ k ∈ Finset.range K, α k ^ 2 := by
  have hbase := proxSPS_nonconvex_weighted_sum_le hφ hC hf_wc hρ_nn hρ_int hfLoss_diff hfLoss_int
    hf_eq hf_smooth hnoise hψ_bdd hθ hη hη_cond hα_pos hα_ub hS_meas hS_law hS_indep hfLoss_meas
    hgLoss_meas hC_meas x₀ K
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  have hden : 0 < 1 - (η : ℝ) * (∫ s, ρ s ∂P - lam) := sub_pos.2 hη_cond
  have hβ := hnoise.1
  have hθ₀ := lt_trans zero_lt_one hθ
  have hcoeff : 0 ≤ β * θ / ((η : ℝ) * (1 - (η : ℝ) * (∫ s, ρ s ∂P - lam))) := by positivity
  have hsum_le : ∑ k ∈ Finset.range K, α k ^ 2 / (1 + α k * lam) ≤
      ∑ k ∈ Finset.range K, α k ^ 2 :=
    Finset.sum_le_sum fun k _ ↦
      div_le_self (sq_nonneg _) (by linarith [mul_nonneg (hα_pos k).le hφ.nonneg])
  exact hbase.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsum_le hcoeff) _)

/-- **Repaired min-iterate `O(log K / √K)` rate (`lam ≥ 0`)**: with `α k = α₀ / √(k + 1)` and
`1 ≤ K`, the corrected right-hand side acquires the factor `1 + α₀ * lam`. -/
theorem proxSPS_nonconvex_min_iterate_le {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam L β θ α₀ : ℝ} {η : ℝ≥0} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ}
    {φ : E → EReal} {ρ : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ}
    {S : ℕ → Ω → 𝒮} (hφ : IsPhiAssum lam φ) (hC : HasLowerBound fLoss C)
    (hf_wc : ∀ s : 𝒮, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_nn : ∀ s : 𝒮, 0 ≤ ρ s) (hρ_int : Integrable ρ P)
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hnoise : HasGradNoise P gLoss gradF β)
    (hψ_bdd : BddBelow (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤}))
    (hθ : 1 < θ) (hη : 0 < η) (hη_cond : (η : ℝ) * (∫ s, ρ s ∂P - lam) < 1)
    {K : ℕ} (hK : 1 ≤ K) (hα₀_pos : 0 < α₀)
    (hα₀_ub : α₀ ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹))
    (hα_eq : ∀ k : ℕ, α k = α₀ / Real.sqrt ((k : ℝ) + 1))
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss)) (hC_meas : Measurable C) (x₀ : E) :
    let ρ_bar := ∫ s, ρ s ∂P
    let psiInf := sInf (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤})
    let env := fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal
    let xSeq := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega))
        (fun k ↦ ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ) ≤
      (1 + α₀ * lam) *
        ((env x₀ - psiInf) / (α₀ * (1 - (η : ℝ) * (ρ_bar - lam)) * (Real.sqrt (K + 1) - 1)) +
          (β * θ / (2 * (η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) *
            (α₀ * (1 + Real.log K) / (Real.sqrt (K + 1) - 1))) := by
  intro ρ_bar psiInf env xSeq
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ by
    rw [hα_eq k]; exact div_pos hα₀_pos (Real.sqrt_pos.2 (by positivity))
  have hα_le_α₀ : ∀ k : ℕ, α k ≤ α₀ := fun k ↦ by
    rw [hα_eq k]
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact div_le_self hα₀_pos.le hsqrt1
  have hα_ub : ∀ k : ℕ, α k ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹) := fun k ↦
    (hα_le_α₀ k).trans hα₀_ub
  have hsum := proxSPS_nonconvex_weighted_sum_le_sq hφ hC hf_wc hρ_nn hρ_int hfLoss_diff
    hfLoss_int hf_eq hf_smooth hnoise hψ_bdd hθ hη hη_cond hα_pos hα_ub hS_meas hS_law hS_indep
    hfLoss_meas hgLoss_meas hC_meas x₀ K
  set m : ℝ := (Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega))
    (fun k ↦ ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ)
  have hm_nn : 0 ≤ m := Finset.le_inf' _ _ fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hm_sum : m * ∑ k ∈ Finset.range K, (α k / (1 + α₀ * lam)) ≤
      ∑ k ∈ Finset.range K, (α k / (1 + α k * lam)) * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hlam_k : 0 < 1 + α k * lam := by linarith [mul_nonneg (hα_pos k).le hφ.nonneg]
    have hle_den : 1 + α k * lam ≤ 1 + α₀ * lam := by
      linarith [mul_le_mul_of_nonneg_right (hα_le_α₀ k) hφ.nonneg]
    have hwt : α k / (1 + α₀ * lam) ≤ α k / (1 + α k * lam) :=
      div_le_div_of_nonneg_left (hα_pos k).le hlam_k hle_den
    calc m * (α k / (1 + α₀ * lam))
        ≤ (∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ) * (α k / (1 + α₀ * lam)) :=
          mul_le_mul_of_nonneg_right (Finset.inf'_le _ hk) (div_nonneg (hα_pos k).le (by linarith))
      _ ≤ (∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ) * (α k / (1 + α k * lam)) :=
          mul_le_mul_of_nonneg_left hwt (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = (α k / (1 + α k * lam)) * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ := mul_comm _ _
  have hK1 : (1 : ℝ) < Real.sqrt ((K : ℝ) + 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((K : ℝ) + 1) :=
        Real.sqrt_lt_sqrt zero_le_one (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK])
  have hsqrt_sub : 0 < Real.sqrt ((K : ℝ) + 1) - 1 := sub_pos.2 hK1
  have hsum_α_lb : 2 * α₀ * (Real.sqrt ((K : ℝ) + 1) - 1) ≤ ∑ k ∈ Finset.range K, α k := by
    have heq : ∑ k ∈ Finset.range K, α k =
        α₀ * ∑ k ∈ Finset.range K, 1 / Real.sqrt ((k : ℝ) + 1) := by
      simp only [hα_eq, div_eq_mul_inv, one_mul, Finset.mul_sum]
    rw [heq]
    nlinarith [two_mul_sqrt_add_one_sub_two_le_sum_inv_sqrt K]
  have hsum_α_sq : ∑ k ∈ Finset.range K, α k ^ 2 ≤ α₀ ^ 2 * (1 + Real.log (K : ℝ)) := by
    have heq : ∑ k ∈ Finset.range K, α k ^ 2 =
        α₀ ^ 2 * ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ := by
      have hterm (k : ℕ) : α k ^ 2 = α₀ ^ 2 * ((k : ℝ) + 1)⁻¹ := by
        rw [hα_eq k, div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
      simp_rw [hterm, ← Finset.mul_sum]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log hK) (sq_nonneg _)
  have h1α₀ : 0 < 1 + α₀ * lam := by linarith [mul_nonneg hα₀_pos.le hφ.nonneg]
  have hsum_wt_lb : 2 * α₀ * (Real.sqrt ((K : ℝ) + 1) - 1) / (1 + α₀ * lam) ≤
      ∑ k ∈ Finset.range K, (α k / (1 + α₀ * lam)) := by
    rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hsum_α_lb h1α₀.le
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  have hden : 0 < 1 - (η : ℝ) * (ρ_bar - lam) := sub_pos.2 hη_cond
  have hβ := hnoise.1
  have hθ₀ := lt_trans zero_lt_one hθ
  have hcoeff : 0 ≤ β * θ / ((η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam))) := by positivity
  have hcombined : m * (2 * α₀ * (Real.sqrt ((K : ℝ) + 1) - 1) / (1 + α₀ * lam)) ≤
      2 * (env x₀ - psiInf) / (1 - (η : ℝ) * (ρ_bar - lam)) +
        (β * θ / ((η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) *
          (α₀ ^ 2 * (1 + Real.log (K : ℝ))) :=
    ((mul_le_mul_of_nonneg_left hsum_wt_lb hm_nn).trans (hm_sum.trans hsum)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hsum_α_sq hcoeff) _)
  set D : ℝ := 2 * α₀ * (Real.sqrt ((K : ℝ) + 1) - 1) / (1 + α₀ * lam)
  have hD_pos : 0 < D := by positivity
  have hdiv := div_le_div_of_nonneg_right hcombined hD_pos.le
  rw [mul_div_cancel_right₀ _ hD_pos.ne'] at hdiv
  have hrhs_eq : (2 * (env x₀ - psiInf) / (1 - (η : ℝ) * (ρ_bar - lam)) +
        (β * θ / ((η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) *
          (α₀ ^ 2 * (1 + Real.log (K : ℝ)))) / D =
      (1 + α₀ * lam) *
        ((env x₀ - psiInf) / (α₀ * (1 - (η : ℝ) * (ρ_bar - lam)) * (Real.sqrt (K + 1) - 1)) +
          (β * θ / (2 * (η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) *
            (α₀ * (1 + Real.log K) / (Real.sqrt (K + 1) - 1))) := by
    dsimp only [D]
    field_simp [hα₀_pos.ne', hden.ne', hη_pos.ne', hsqrt_sub.ne', h1α₀.ne']
  rwa [hrhs_eq] at hdiv

/-- **Repaired uniform-iterate `O(1 / √K)` rate (`lam ≥ 0`)**: with constant stepsize
`α k = α₀ / √K` and `1 ≤ K`, the corrected right-hand side acquires the factor
`1 + (α₀ / √K) * lam`. -/
theorem proxSPS_nonconvex_uniform_iterate_le {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {lam L β θ α₀ : ℝ} {η : ℝ≥0} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ}
    {φ : E → EReal} {ρ : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ}
    {S : ℕ → Ω → 𝒮} (hφ : IsPhiAssum lam φ) (hC : HasLowerBound fLoss C)
    (hf_wc : ∀ s : 𝒮, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_nn : ∀ s : 𝒮, 0 ≤ ρ s) (hρ_int : Integrable ρ P)
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hnoise : HasGradNoise P gLoss gradF β)
    (hψ_bdd : BddBelow (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤}))
    (hθ : 1 < θ) (hη : 0 < η) (hη_cond : (η : ℝ) * (∫ s, ρ s ∂P - lam) < 1)
    {K : ℕ} (hK : 1 ≤ K) (hα₀_pos : 0 < α₀)
    (hα₀_ub : α₀ ≤ Real.sqrt K * (1 - θ⁻¹) / (L + (η : ℝ)⁻¹))
    (hα_eq : ∀ k : ℕ, α k = α₀ / Real.sqrt K)
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss)) (hC_meas : Measurable C) (x₀ : E) :
    let ρ_bar := ∫ s, ρ s ∂P
    let psiInf := sInf (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤})
    let env := fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal
    let xSeq := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
    ∫ p : Ω × Fin K, ‖gradient env (xSeq p.2.1 p.1)‖ ^ 2 ∂(uniformIterateMeasure μ K) ≤
      (1 + (α₀ / Real.sqrt K) * lam) *
        (2 * (env x₀ - psiInf) / (α₀ * (1 - (η : ℝ) * (ρ_bar - lam)) * Real.sqrt K) +
          (β * θ / ((η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) * (α₀ / Real.sqrt K)) := by
  intro ρ_bar psiInf env xSeq
  have hK_pos : (0 : ℝ) < K := by positivity
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.2 hK_pos
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ by rw [hα_eq k]; positivity
  have hα_ub : ∀ k : ℕ, α k ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹) := fun k ↦ by
    rw [hα_eq k, div_le_iff₀ hsqrtK_pos]
    calc α₀ ≤ Real.sqrt K * (1 - θ⁻¹) / (L + (η : ℝ)⁻¹) := hα₀_ub
      _ = (1 - θ⁻¹) / (L + (η : ℝ)⁻¹) * Real.sqrt K := by ring
  obtain ⟨y₀, hy₀⟩ := hφ.isProper.exists_ne_top
  have hInt : ∀ k ∈ Finset.range K,
      Integrable (fun ω ↦ ‖gradient env (xSeq k ω)‖ ^ 2) μ := fun k _ ↦
    (integrable_proxSPSIter_and_moreauEnv hφ hC hf_wc hρ_nn hρ_int hfLoss_diff hfLoss_int hf_eq
      hf_smooth hnoise hψ_bdd hθ hη hη_cond hα_pos hα_ub hS_meas hS_law hS_indep hfLoss_meas
      hgLoss_meas hC_meas x₀ hy₀ k).2.2.1
  have hunif := (integral_uniformIterate K xSeq (fun z ↦ ‖gradient env z‖ ^ 2) hInt).2
  have hsum := proxSPS_nonconvex_weighted_sum_le_sq hφ hC hf_wc hρ_nn hρ_int hfLoss_diff
    hfLoss_int hf_eq hf_smooth hnoise hψ_bdd hθ hη hη_cond hα_pos hα_ub hS_meas hS_law hS_indep
    hfLoss_meas hgLoss_meas hC_meas x₀ K
  set αc : ℝ := α₀ / Real.sqrt K
  have hαc_pos : 0 < αc := div_pos hα₀_pos hsqrtK_pos
  have h1αc_pos : 0 < 1 + αc * lam := by linarith [mul_nonneg hαc_pos.le hφ.nonneg]
  have hlhs_eq : ∑ k ∈ Finset.range K, (α k / (1 + α k * lam)) *
        ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ =
      (α₀ * Real.sqrt K / (1 + αc * lam)) *
        ∫ p : Ω × Fin K, ‖gradient env (xSeq p.2.1 p.1)‖ ^ 2 ∂(uniformIterateMeasure μ K) := by
    have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
    have hcoef : (α₀ / Real.sqrt K) / (1 + (α₀ / Real.sqrt K) * lam) =
        (α₀ * Real.sqrt K / (1 + αc * lam)) * (K : ℝ)⁻¹ := by
      dsimp only [αc]
      field_simp [hsqrtK_pos.ne', hK_pos.ne', h1αc_pos.ne']
      rw [hsq]
    simp_rw [hα_eq]
    rw [← Finset.mul_sum, hunif, ← mul_assoc, hcoef]
  have hrhs_eq : ∑ k ∈ Finset.range K, α k ^ 2 = α₀ ^ 2 := by
    have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hα_eq k], Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, div_pow, hsq]
    field_simp [hK_pos.ne']
  dsimp only at hsum
  rw [hlhs_eq, hrhs_eq] at hsum
  have hD_pos : 0 < α₀ * Real.sqrt K / (1 + αc * lam) := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum hD_pos.le
  rw [mul_div_cancel_left₀ _ hD_pos.ne'] at hdiv
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  have hden : 0 < 1 - (η : ℝ) * (ρ_bar - lam) := sub_pos.2 hη_cond
  have hsimp : (2 * (env x₀ - psiInf) / (1 - (η : ℝ) * (ρ_bar - lam)) +
        (β * θ / ((η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) * α₀ ^ 2) /
        (α₀ * Real.sqrt K / (1 + αc * lam)) =
      (1 + αc * lam) *
        (2 * (env x₀ - psiInf) / (α₀ * (1 - (η : ℝ) * (ρ_bar - lam)) * Real.sqrt K) +
          (β * θ / ((η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) * (α₀ / Real.sqrt K)) := by
    field_simp [hα₀_pos.ne', hsqrtK_pos.ne', h1αc_pos.ne', hden.ne', hη_pos.ne']
  rwa [hsimp] at hdiv

end RepairedNonconvexRates

/-! ### Exact unscaled nonconvex rates in the `lam = 0` regime -/

section ExactNonconvRegZeroLam

/-- Unscaled weighted-sum Moreau-envelope stationarity bound in the convex-regularizer regime
`IsPhiAssum 0 φ`: when `lam = 0`, `1 + α k * 0 = 1` and the unscaled weighted sum is bounded by
`2 * (env x₀ - psiInf) / (1 - η * ρ_bar) + (β * θ / (η * (1 - η * ρ_bar))) * ∑ k, α k ^ 2`. -/
theorem proxSPS_exact_nonconv_reg_weighted_sum {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L β θ : ℝ} {η : ℝ≥0} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ}
    {φ : E → EReal} {ρ : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ}
    {S : ℕ → Ω → 𝒮} (hφ : IsPhiAssum 0 φ) (hC : HasLowerBound fLoss C)
    (hf_wc : ∀ s : 𝒮, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_nn : ∀ s : 𝒮, 0 ≤ ρ s) (hρ_int : Integrable ρ P)
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hnoise : HasGradNoise P gLoss gradF β)
    (hψ_bdd : BddBelow (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤}))
    (hθ : 1 < θ) (hη : 0 < η) (hη_cond : (η : ℝ) * (∫ s, ρ s ∂P) < 1)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_ub : ∀ k : ℕ, α k ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹))
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss)) (hC_meas : Measurable C) (x₀ : E)
    (K : ℕ) :
    let ρ_bar := ∫ s, ρ s ∂P
    let psiInf := sInf (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤})
    let env := fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal
    let xSeq := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
    ∑ k ∈ Finset.range K, α k * ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ ≤
      2 * (env x₀ - psiInf) / (1 - (η : ℝ) * ρ_bar) +
        (β * θ / ((η : ℝ) * (1 - (η : ℝ) * ρ_bar))) * ∑ k ∈ Finset.range K, α k ^ 2 := by
  have h := proxSPS_nonconvex_weighted_sum_le_sq hφ hC hf_wc hρ_nn hρ_int hfLoss_diff hfLoss_int
    hf_eq hf_smooth hnoise hψ_bdd hθ hη (by simpa only [sub_zero] using hη_cond) hα_pos hα_ub
    hS_meas hS_law hS_indep hfLoss_meas hgLoss_meas hC_meas x₀ K
  simpa only [mul_zero, add_zero, div_one, sub_zero] using h

/-- Unscaled minimum-iterate `O(log K / √K)` Moreau-envelope stationarity bound in the
convex-regularizer regime `IsPhiAssum 0 φ` with `α k = α₀ / √(k + 1)` and `1 ≤ K`. -/
theorem proxSPS_exact_nonconv_reg_min_iterate {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L β θ α₀ : ℝ} {η : ℝ≥0} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ}
    {φ : E → EReal} {ρ : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ}
    {S : ℕ → Ω → 𝒮} (hφ : IsPhiAssum 0 φ) (hC : HasLowerBound fLoss C)
    (hf_wc : ∀ s : 𝒮, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_nn : ∀ s : 𝒮, 0 ≤ ρ s) (hρ_int : Integrable ρ P)
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hnoise : HasGradNoise P gLoss gradF β)
    (hψ_bdd : BddBelow (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤}))
    (hθ : 1 < θ) (hη : 0 < η) (hη_cond : (η : ℝ) * (∫ s, ρ s ∂P) < 1)
    {K : ℕ} (hK : 1 ≤ K) (hα₀_pos : 0 < α₀)
    (hα₀_ub : α₀ ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹))
    (hα_eq : ∀ k : ℕ, α k = α₀ / Real.sqrt ((k : ℝ) + 1))
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss)) (hC_meas : Measurable C) (x₀ : E) :
    let ρ_bar := ∫ s, ρ s ∂P
    let psiInf := sInf (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤})
    let env := fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal
    let xSeq := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega))
        (fun k ↦ ∫ ω, ‖gradient env (xSeq k ω)‖ ^ 2 ∂μ) ≤
      (env x₀ - psiInf) / (α₀ * (1 - (η : ℝ) * ρ_bar) * (Real.sqrt (K + 1) - 1)) +
        (β * θ / (2 * (η : ℝ) * (1 - (η : ℝ) * ρ_bar))) *
          (α₀ * (1 + Real.log K) / (Real.sqrt (K + 1) - 1)) := by
  have h := proxSPS_nonconvex_min_iterate_le hφ hC hf_wc hρ_nn hρ_int hfLoss_diff hfLoss_int hf_eq
    hf_smooth hnoise hψ_bdd hθ hη (by simpa only [sub_zero] using hη_cond) hK hα₀_pos hα₀_ub
    hα_eq hS_meas hS_law hS_indep hfLoss_meas hgLoss_meas hC_meas x₀
  simpa only [mul_zero, add_zero, one_mul, sub_zero] using h

/-- Unscaled uniform-iterate `O(1 / √K)` Moreau-envelope stationarity bound in the
convex-regularizer regime `IsPhiAssum 0 φ` with `α k = α₀ / √K` and `1 ≤ K`. -/
theorem proxSPS_exact_nonconv_reg_uniform_iterate {Ω E 𝒮 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {P : Measure 𝒮} [IsProbabilityMeasure P]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L β θ α₀ : ℝ} {η : ℝ≥0} {fLoss : E → 𝒮 → ℝ} {gLoss : E → 𝒮 → E} {C : 𝒮 → ℝ}
    {φ : E → EReal} {ρ : 𝒮 → ℝ} {f : E → ℝ} {gradF : E → E} {α : ℕ → ℝ}
    {S : ℕ → Ω → 𝒮} (hφ : IsPhiAssum 0 φ) (hC : HasLowerBound fLoss C)
    (hf_wc : ∀ s : 𝒮, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_nn : ∀ s : 𝒮, 0 ≤ ρ s) (hρ_int : Integrable ρ P)
    (hfLoss_diff : ∀ s : 𝒮, ∀ x : E, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x)
    (hfLoss_int : ∀ x : E, Integrable (fun s ↦ fLoss x s) P)
    (hf_eq : ∀ x : E, f x = ∫ s, fLoss x s ∂P)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hnoise : HasGradNoise P gLoss gradF β)
    (hψ_bdd : BddBelow (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤}))
    (hθ : 1 < θ) (hη : 0 < η) (hη_cond : (η : ℝ) * (∫ s, ρ s ∂P) < 1)
    {K : ℕ} (hK : 1 ≤ K) (hα₀_pos : 0 < α₀)
    (hα₀_ub : α₀ ≤ Real.sqrt K * (1 - θ⁻¹) / (L + (η : ℝ)⁻¹))
    (hα_eq : ∀ k : ℕ, α k = α₀ / Real.sqrt K)
    (hS_meas : ∀ k : ℕ, Measurable (S k))
    (hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ)
    (hS_indep : ProbabilityTheory.iIndepFun S μ)
    (hfLoss_meas : Measurable (Function.uncurry fLoss))
    (hgLoss_meas : Measurable (Function.uncurry gLoss)) (hC_meas : Measurable C) (x₀ : E) :
    let ρ_bar := ∫ s, ρ s ∂P
    let psiInf := sInf (TauCeti.compositeObj f φ '' {y : E | φ y ≠ ⊤})
    let env := fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal
    let xSeq := fun k ω ↦ proxSPSIter fLoss gLoss C φ α x₀ (fun i ↦ S i ω) k
    ∫ p : Ω × Fin K, ‖gradient env (xSeq p.2.1 p.1)‖ ^ 2 ∂(uniformIterateMeasure μ K) ≤
      2 * (env x₀ - psiInf) / (α₀ * (1 - (η : ℝ) * ρ_bar) * Real.sqrt K) +
        (β * θ / ((η : ℝ) * (1 - (η : ℝ) * ρ_bar))) * (α₀ / Real.sqrt K) := by
  have h := proxSPS_nonconvex_uniform_iterate_le hφ hC hf_wc hρ_nn hρ_int hfLoss_diff hfLoss_int
    hf_eq hf_smooth hnoise hψ_bdd hθ hη (by simpa only [sub_zero] using hη_cond) hK hα₀_pos
    hα₀_ub hα_eq hS_meas hS_law hS_indep hfLoss_meas hgLoss_meas hC_meas x₀
  simpa only [mul_zero, add_zero, one_mul, sub_zero] using h

end ExactNonconvRegZeroLam

/-! ### One-dimensional counterexample to unscaled rates when `lam > 0` -/

section CounterexamplePosLam

/-- Explicit one-dimensional instance (`E = ℝ`, `lam = 10`, `L = 1`, `η = 1`, `α₀ = 9 / 20`,
`K = 1`, `x₀ = 1`, `fLoss ≡ 0`, `φ x = 5 * x ^ 2`) satisfying all weakly convex smooth `ProxSPS`
hypotheses with `0 < lam`, on which all three unscaled `lam = 0`-form Moreau-envelope bounds
(weighted-sum, minimum-iterate, and uniform-iterate) fail simultaneously. -/
theorem proxSPS_exact_nonconv_reg_pos_lam_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let μ : Measure Unit := Measure.dirac ()
    let fLoss : ℝ → Unit → ℝ := fun _ _ ↦ 0
    let gLoss : ℝ → Unit → ℝ := fun _ _ ↦ 0
    let C : Unit → ℝ := fun _ ↦ 0
    let ρ : Unit → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 0
    let gradF : ℝ → ℝ := fun _ ↦ 0
    let lam : ℝ := 10
    let φ : ℝ → EReal := fun x ↦ ((5 * x ^ 2 : ℝ) : EReal)
    let L : ℝ := 1
    let β : ℝ := 0
    let θ : ℝ := 10
    let η : ℝ≥0 := 1
    let α₀ : ℝ := 9 / 20
    let K : ℕ := 1
    let α_min : ℕ → ℝ := fun k ↦ α₀ / Real.sqrt ((k : ℝ) + 1)
    let α_unif : ℕ → ℝ := fun _ ↦ α₀ / Real.sqrt K
    let x₀ : ℝ := 1
    let S : ℕ → Unit → Unit := fun _ _ ↦ ()
    let ρ_bar : ℝ := ∫ s, ρ s ∂P
    let psiInf : ℝ := sInf (TauCeti.compositeObj f φ '' {y : ℝ | φ y ≠ ⊤})
    let env : ℝ → ℝ := fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal
    let xSeqMin : ℕ → Unit → ℝ := fun k ω ↦ proxSPSIter fLoss gLoss C φ α_min x₀ (fun i ↦ S i ω) k
    let xSeqUnif : ℕ → Unit → ℝ :=
      fun k ω ↦ proxSPSIter fLoss gLoss C φ α_unif x₀ (fun i ↦ S i ω) k
    0 < lam ∧ IsPhiAssum lam φ ∧ HasLowerBound fLoss C ∧
    (∀ s : Unit, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s)) ∧
    (∀ s : Unit, 0 ≤ ρ s) ∧ Integrable ρ P ∧
    (∀ s : Unit, ∀ x : ℝ, HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gLoss x s)) x) ∧
    (∀ x : ℝ, Integrable (fun s ↦ fLoss x s) P) ∧ (∀ x : ℝ, f x = ∫ s, fLoss x s ∂P) ∧
    TauCeti.HasLipschitzGrad L f gradF ∧ HasGradNoise P gLoss gradF β ∧
    BddBelow (TauCeti.compositeObj f φ '' {y : ℝ | φ y ≠ ⊤}) ∧
    1 < θ ∧ 0 < η ∧ (η : ℝ) * (ρ_bar - lam) < 1 ∧ 1 ≤ K ∧ 0 < α₀ ∧
    α₀ ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹) ∧
    α₀ ≤ Real.sqrt K * (1 - θ⁻¹) / (L + (η : ℝ)⁻¹) ∧
    (∀ k : ℕ, 0 < α_min k ∧ α_min k ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹)) ∧
    (∀ k : ℕ, 0 < α_unif k ∧ α_unif k ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹)) ∧
    (∀ k : ℕ, Measurable (S k)) ∧ (∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ) ∧
    ProbabilityTheory.iIndepFun S μ ∧ Measurable (Function.uncurry fLoss) ∧
    Measurable (Function.uncurry gLoss) ∧ Measurable C ∧
    ¬ (∑ k ∈ Finset.range K, α_min k * ∫ ω, ‖gradient env (xSeqMin k ω)‖ ^ 2 ∂μ ≤
        2 * (env x₀ - psiInf) / (1 - (η : ℝ) * (ρ_bar - lam)) +
          (β * θ / ((η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) *
            ∑ k ∈ Finset.range K, α_min k ^ 2) ∧
    ¬ ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega))
          (fun k ↦ ∫ ω, ‖gradient env (xSeqMin k ω)‖ ^ 2 ∂μ) ≤
        (env x₀ - psiInf) / (α₀ * (1 - (η : ℝ) * (ρ_bar - lam)) * (Real.sqrt (K + 1) - 1)) +
          (β * θ / (2 * (η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) *
            (α₀ * (1 + Real.log K) / (Real.sqrt (K + 1) - 1))) ∧
    ¬ (∫ p : Unit × Fin K, ‖gradient env (xSeqUnif p.2.1 p.1)‖ ^ 2 ∂(uniformIterateMeasure μ K) ≤
        2 * (env x₀ - psiInf) / (α₀ * (1 - (η : ℝ) * (ρ_bar - lam)) * Real.sqrt K) +
          (β * θ / ((η : ℝ) * (1 - (η : ℝ) * (ρ_bar - lam)))) * (α₀ / Real.sqrt K)) := by
  intro P μ fLoss gLoss C ρ f gradF lam φ L β θ η α₀ K α_min α_unif x₀ S ρ_bar psiInf env
    xSeqMin xSeqUnif
  have hφ_prop : VariationalAnalysis.IsProperPotential φ :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp (continuous_const.mul (continuous_pow 2))).lowerSemicontinuous
  have hφ_sc : VariationalAnalysis.IsStronglyConvexWith lam φ := by
    have hsc := VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq (H := ℝ) lam
    have hfun : (fun z : ℝ ↦ (((lam / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) = φ := by
      ext z
      simp only [lam, φ, Real.norm_eq_abs, sq_abs]
      norm_num
    rwa [← hfun]
  have hφ_assum : IsPhiAssum lam φ := ⟨by norm_num, hφ_prop, hφ_lsc, hφ_sc⟩
  have hbdd : BddBelow (TauCeti.compositeObj f φ '' {y : ℝ | φ y ≠ ⊤}) := by
    refine ⟨0, fun r ⟨y, _, hy⟩ ↦ ?_⟩
    rw [← hy, TauCeti.compositeObj_def]
    simp only [f, φ, EReal.toReal_coe, zero_add]
    positivity
  have hpsiInf : psiInf = 0 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le hbdd ⟨0, EReal.coe_ne_top _, by simp [TauCeti.compositeObj_def, f, φ]⟩
    · refine le_csInf ⟨TauCeti.compositeObj f φ 0, 0, EReal.coe_ne_top _, rfl⟩ fun r ⟨y, _, hy⟩ ↦ ?_
      rw [← hy, TauCeti.compositeObj_def]
      simp only [f, φ, EReal.toReal_coe, zero_add]
      positivity
  have hcomp_eq : TauCeti.erealCompositeObj f φ = φ := by
    ext z
    simp [TauCeti.erealCompositeObj_def, f, φ]
  have hprox1 : VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η 1 = 1 / 11 := by
    rw [hcomp_eq]
    refine ((VariationalAnalysis.eq_proximalOp_iff_forall_toReal_add_le hφ_prop hφ_sc
      (by norm_num) hφ_lsc (by norm_num : (0 : ℝ≥0) < η) (x := 1) (p := 1 / 11)).2 ⟨?_, ?_⟩).symm
    · exact EReal.coe_ne_top _
    · intro y _
      simp only [φ, EReal.toReal_coe, η, NNReal.coe_one, inv_one, one_mul,
        RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (y - 1 / 11 : ℝ)]
  have hfwc : NonsmoothOptimization.IsWeaklyConvex (0 : ℝ) f := by
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    simpa [f] using (convexOn_const (0 : ℝ) convex_univ)
  have hsmooth : TauCeti.HasLipschitzGrad L f gradF := by
    refine ⟨by norm_num, fun x ↦ ?_, fun _ _ ↦ by
      simp only [gradF, sub_self, norm_zero]; positivity⟩
    simpa [gradF] using hasFDerivAt_const (0 : ℝ) x
  have henv1 : env 1 = 5 / 11 := by
    dsimp only [env]
    rw [toReal_moreauYosida_compositeEReal_eq hfwc hsmooth.continuous hφ_assum
      (by norm_num : (0 : ℝ≥0) < η) (by norm_num : (η : ℝ) * (0 - lam) < 1) 1,
      hprox1, TauCeti.compositeObj_def]
    simp only [f, φ, EReal.toReal_coe, zero_add, η, NNReal.coe_one, Real.norm_eq_abs]
    norm_num
  have hgrad1 : ‖gradient env 1‖ ^ 2 = 100 / 121 := by
    dsimp only [env]
    rw [gradient_toReal_moreauYosida_compositeEReal hfwc hsmooth.continuous hφ_assum
      (by norm_num : (0 : ℝ≥0) < η) (by norm_num : (η : ℝ) * (0 - lam) < 1) 1,
      hprox1]
    simp only [η, NNReal.coe_one, inv_one, one_smul, Real.norm_eq_abs]
    norm_num
  have hρ_bar : ρ_bar = 0 := by simp [ρ_bar, ρ]
  have hS_meas : ∀ k : ℕ, Measurable (S k) := fun _ ↦ measurable_const
  have hS_law : ∀ k : ℕ, ProbabilityTheory.HasLaw (S k) P μ := fun _ ↦
    ⟨measurable_const.aemeasurable, by simp [P, μ, S]⟩
  have hS_indep : ProbabilityTheory.iIndepFun S μ := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro t sets _
    by_cases hp : ∀ i ∈ t, () ∈ sets i
    · have huniv : (⋂ i ∈ t, S i ⁻¹' sets i) = Set.univ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true, S]
        exact fun i hi ↦ hp i hi
      have hterm : ∀ i ∈ t, μ (S i ⁻¹' sets i) = 1 := fun i hi ↦ by
        have hs : S i ⁻¹' sets i = Set.univ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true, S]; exact hp i hi
        rw [hs]; simp [μ]
      rw [huniv, Finset.prod_eq_one hterm]; simp [μ]
    · push Not at hp
      obtain ⟨i₀, hi₀, hnot⟩ := hp
      have hsub : S i₀ ⁻¹' sets i₀ = ∅ := by ext ω; simp [S, hnot]
      have hinter : (⋂ i ∈ t, S i ⁻¹' sets i) = ∅ := by
        refine Set.eq_empty_of_subset_empty ?_
        calc (⋂ i ∈ t, S i ⁻¹' sets i) ⊆ S i₀ ⁻¹' sets i₀ := Set.biInter_subset_of_mem hi₀
          _ = ∅ := hsub
      rw [hinter, measure_empty, Finset.prod_eq_zero hi₀ (by rw [hsub, measure_empty])]
  have hα_min_props : ∀ k : ℕ, 0 < α_min k ∧ α_min k ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹) := fun k ↦ by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine ⟨div_pos (by norm_num) (Real.sqrt_pos.2 (by positivity)), ?_⟩
    calc α_min k ≤ α₀ := div_le_self (by norm_num) hsq1
      _ ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹) := by norm_num [α₀, θ, L, η]
  have hα_unif_props : ∀ k : ℕ, 0 < α_unif k ∧ α_unif k ≤ (1 - θ⁻¹) / (L + (η : ℝ)⁻¹) :=
    fun _ ↦ by norm_num [α_unif, α₀, K, θ, L, η]
  refine ⟨by norm_num, hφ_assum, fun _ _ ↦ le_rfl, fun _ ↦ ?_, fun _ ↦ le_rfl,
    integrable_zero _ _ _, fun _ x ↦ ?_, fun _ ↦ integrable_zero _ _ _, fun _ ↦ by simp [f, fLoss],
    hsmooth, ⟨le_rfl, fun _ ↦ ⟨Integrable.of_finite, by simp [gLoss, gradF, β]⟩⟩, hbdd,
    by norm_num, by norm_num, by rw [hρ_bar]; norm_num, le_rfl, by norm_num,
    by norm_num [α₀, θ, L, η], by norm_num [α₀, K, θ, L, η], hα_min_props, hα_unif_props,
    hS_meas, hS_law, hS_indep, measurable_const, measurable_const, measurable_const, ?_, ?_, ?_⟩
  · rw [NonsmoothOptimization.isWeaklyConvex_iff]
    simpa [fLoss, ρ] using (convexOn_const (0 : ℝ) convex_univ)
  · simpa [gLoss] using hasFDerivAt_const (0 : ℝ) x
  · rw [hρ_bar, hpsiInf, henv1]
    simp only [K, Finset.range_one, Finset.sum_singleton, xSeqMin, proxSPSIter_zero, x₀,
      α_min, Nat.cast_zero, zero_add, Real.sqrt_one, div_one, hgrad1, integral_const]
    norm_num [α₀, lam, θ, β, η]
  · rw [hρ_bar, hpsiInf, henv1]
    simp only [K, Finset.range_one, Finset.inf'_singleton, xSeqMin, proxSPSIter_zero, x₀,
      hgrad1, integral_const, Nat.cast_one, Real.log_one]
    have hsqrt2 : (10 / 9 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    intro hle
    rw [one_add_one_eq_two] at hle
    norm_num [β, η, lam] at hle
    have hden : 0 < (99 / 20 : ℝ) * (Real.sqrt 2 - 1) := by linarith
    have hmul := (le_div_iff₀ hden).1 hle
    linarith
  · rw [hρ_bar, hpsiInf, henv1]
    have hInt : ∀ k ∈ Finset.range K,
        Integrable (fun ω ↦ ‖gradient env (xSeqUnif k ω)‖ ^ 2) μ := fun k _ ↦
      Integrable.of_finite
    have hunif := (integral_uniformIterate K xSeqUnif (fun z ↦ ‖gradient env z‖ ^ 2) hInt).2
    rw [hunif]
    simp only [K, Nat.cast_one, inv_one, one_mul, Finset.range_one, Finset.sum_singleton,
      xSeqUnif, proxSPSIter_zero, x₀, hgrad1, integral_const, Real.sqrt_one]
    norm_num [α₀, lam, θ, β, η]

end CounterexamplePosLam

end

end Papers.arxiv_2301_04935

end
