/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Lyle Kim, Mohammad Taha Toghani,
   César A. Uribe, Anastasios Kyrillidis, "Adaptive Federated Learning with Auto-Tuned Clients",
   arXiv:2306.11201 (v1), https://arxiv.org/abs/2306.11201. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11201.NonconvexDecomposition
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Probability.ConditionalExpectation

/-!
# Filtered Stochastic and Deterministic Nonconvex Convergence for DELTA-SGD

This module formalizes the filtered stochastic and deterministic local-smoothness nonconvex
convergence theorems for distributed locality-adaptive SGD ($\Delta$-SGD) from Kim, Toghani,
Uribe, and Kyrillidis, *"Adaptive Federated Learning with Auto-Tuned Clients"*
(`arXiv:2306.11201v1`), under standard Lean axioms.

## Main declarations

* `nonconvex_convergence_stochastic_on`, `nonconvex_convergence_stochastic`,
  `nonconvex_convergence_stochastic_rate`: filtered stochastic nonconvex convergence theorems
  under uniform client subset sampling, conditionally unbiased mini-batch gradients with batch
  size $b > 0$ and variance at most $\sigma^2 / b$, bounded gradient $G$, heterogeneity $\rho < 1$,
  and positive effective step floor $D_{\min}$, establishing the explicit
  $\mathcal{O}(\Psi_1 / \sqrt{T}) + \mathcal{O}(\tilde{L}^2 \Psi_2 / T) +
  \mathcal{O}(\tilde{L}^3 \Psi_2 / \sqrt{T^3})$ rate.
* `nonconvex_convergence_stochastic_deltaLocal`: stochastic convergence specialization instantiated
  directly on `deltaLocalPt` and `deltaLocalStepSize`, discharging local step-size nonnegativity,
  the $(\max(\theta_0, 2))^K c_1 \gamma$ upper bound via `deltaLocalStepSize_le`, and the
  unconditional $c_1 \gamma$ effective step-sum lower bound via `le_avgClientSteps_of_zero_le`.
* `detDeltaRoundSeq`, `nonconvex_convergence_deterministic`: deterministic full-participation
  round recurrence and unconditional local-smoothness convergence theorem under `LocallyLipschitz`
  client gradients, proving both existence of a local smoothness constant $\tilde{L} > 0$ on the
  convex hull of visited iterates (`exists_isLipschitzGradOn_convexHull`) and the explicit rate
  bound universally for every positive smoothness constant $\tilde{L}$ on that convex hull.

## Source correspondence

From `adaptive-FL-ICLR2024.tex` (`arXiv:2306.11201v1`):
* `\label{alg:dist-adap-gd}`, `\label{sec:proof-alg1}`
  (`\label{eq:nonconvex-17}`–`\label{eq:nonconvex-19}`):
  `nonconvex_convergence_stochastic_on`, `nonconvex_convergence_stochastic`,
  `nonconvex_convergence_stochastic_rate`, `nonconvex_convergence_stochastic_deltaLocal`,
  `detDeltaRoundSeq`, `nonconvex_convergence_deterministic`.

## Formalization Notes

Theorem `\label{thm:nonconvex}` states $\rho = \mathcal{O}(1)$, whereas `\label{eq:nonconvex-18}`
requires $\rho < 1$ (disproved for $\rho = 4$ in `ErrataCounterexamples.lean`), pulls the random
sum $D_t$ outside expectation, assumes a uniform $\Omega(K \gamma)$ lower bound on $D_t$ and a
uniform trajectory smoothness constant $\tilde{L}$ from second-moment variance alone, and absorbs
$\tilde{L}$ into $\mathcal{O}(\Psi_1 / \sqrt{T})$. The theorems here prove the sharp repaired
bounds under $\rho < 1$ both in the filtered stochastic setting and unconditionally under local
smoothness in the deterministic setting (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_11201

/-! ### Filtered stochastic nonconvex convergence -/

section StochasticConvergence

private lemma norm_add2_sq_le {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sum_sq_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 2))) (v := ![a, b])
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two] at h; simpa [mul_add] using h

private lemma aestronglyMeasurable_sub_sum {α Ω F : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (s : Finset α) {f : α → Ω → F}
    (hf : ∀ a ∈ s, AEStronglyMeasurable[m] (f a) μ) :
    AEStronglyMeasurable[m] (fun ω ↦ ∑ a ∈ s, f a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact aestronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_avgGrad {g : ι → E → E} (hg : ∀ i, Continuous (g i)) :
    Continuous (avgGrad g) := by
  rw [show avgGrad g = fun y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, g i y by ext y; simp [avgGrad_apply]]
  exact (continuous_finsetSum Finset.univ fun i _ ↦ hg i).const_smul _

private lemma norm_avgGrad_le_of_bounded [Nonempty ι] {g : ι → E → E} {G : ℝ}
    (hbdd : HasBoundedGrad G g) (y : E) : ‖avgGrad g y‖ ≤ G := by
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [avgGrad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (hasBoundedGrad_iff G g).mp hbdd i y)) (inv_nonneg.mpr hm.le)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hm.ne'])

variable [CompleteSpace E] {Ω : Type*}

private lemma integral_inner_avgGrad_smul_gStoc_eq {ℱ 𝒢 : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hℱ𝒢 : ℱ ≤ 𝒢) (h𝒢 : 𝒢 ≤ m0) {g : ι → E → E} (hg_cont : Continuous (avgGrad g)) {x : Ω → E}
    (hx_meas : AEStronglyMeasurable[ℱ] x μ) {xLoc : Ω → E} {η : Ω → ℝ}
    (hη_meas : AEStronglyMeasurable[𝒢] η μ) {gStoc : Ω → E} {gi : E → E}
    (hunbiased : μ[gStoc | 𝒢] =ᵐ[μ] fun ω ↦ gi (xLoc ω))
    (h1 : Integrable (fun ω ↦ ⟪avgGrad g (x ω), η ω • gStoc ω⟫) μ) (h2 : Integrable gStoc μ) :
    ∫ ω, ⟪avgGrad g (x ω), η ω • gStoc ω⟫ ∂μ = ∫ ω, ⟪avgGrad g (x ω), η ω • gi (xLoc ω)⟫ ∂μ := by
  let u : Ω → E := fun ω ↦ η ω • avgGrad g (x ω)
  have hu_meas : AEStronglyMeasurable[𝒢] u μ :=
    hη_meas.smul (hg_cont.comp_aestronglyMeasurable (hx_meas.mono hℱ𝒢))
  have heq : ∀ v : Ω → E, (fun ω ↦ ⟪avgGrad g (x ω), η ω • v ω⟫) =
      fun ω ↦ innerSL ℝ (u ω) (v ω) := fun v ↦ by
    ext ω; rw [innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right]
  have h1' : Integrable (fun ω ↦ innerSL ℝ (u ω) (gStoc ω)) μ := by rwa [← heq gStoc]
  rw [heq gStoc, heq (fun ω ↦ gi (xLoc ω)), ← integral_condExp h𝒢]
  exact integral_congr_ae
    ((condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hu_meas h1' h2).trans
      (hunbiased.mono fun ω hω ↦ by dsimp only; rw [hω]))

private lemma stochastic_round_descent_on [Nonempty ι] {ℱt ℱt1 ℋt : MeasurableSpace Ω}
    {𝒢t : ι → ℕ → MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ι → E → ℝ} {g : ι → E → E} {S : Set E} (hS : Convex ℝ S)
    {Ltilde G ρ σ Dmin ηmax : ℝ} {b s K : ℕ}
    (hsmooth : ∀ i, PaperLib.Optimization.IsLipschitzGradOn Ltilde (f i) (g i) S)
    (hg_cont : ∀ i, Continuous (g i)) (hbdd : HasBoundedGrad G g)
    (hhet : HasBoundedHeterogeneity ρ g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hs0 : 0 < s)
    (hsc : s ≤ Fintype.card ι) (hK : 0 < K) {xt xt1 : Ω → E} {actt : Ω → Finset ι}
    {xLoct gStoct : Ω → ι → ℕ → E} {ηt : Ω → ι → ℕ → ℝ} (hxt_mem : ∀ ω, xt ω ∈ S)
    (hxt1_mem : ∀ ω, xt1 ω ∈ S) (hxLoc_mem : ∀ ω i, ∀ k ∈ Finset.range K, xLoct ω i k ∈ S)
    (hxLoc_init : ∀ ω i, xLoct ω i 0 = xt ω)
    (hxLoc_step : ∀ ω i, ∀ k < K, xLoct ω i (k + 1) = xLoct ω i k - ηt ω i k • gStoct ω i k)
    (hx_step : ∀ ω, xt1 ω = ((actt ω).card : ℝ)⁻¹ • ∑ i ∈ actt ω, xLoct ω i K)
    (hact_mem : ∀ ω, actt ω ∈ (Finset.univ : Finset ι).powersetCard s)
    (hact_meas : ∀ U : Finset ι, MeasurableSet (actt ⁻¹' {U}))
    (hact_unif : ∀ U ∈ (Finset.univ : Finset ι).powersetCard s,
      μ.real (actt ⁻¹' {U}) = (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹)
    (hℱt1 : ℱt1 ≤ m0) (hℱ𝒢 : ∀ i, ∀ k < K, ℱt ≤ 𝒢t i k) (h𝒢ℋ : ∀ i, ∀ k < K, 𝒢t i k ≤ ℋt)
    (hℋ : ℋt ≤ m0)
    (hind : Indep (MeasurableSpace.comap actt (⊤ : MeasurableSpace (Finset ι))) ℋt μ)
    (hxt_meas : AEStronglyMeasurable[ℱt] xt μ) (hxt1_meas : AEStronglyMeasurable[ℱt1] xt1 μ)
    (hxLoc_meas : ∀ i, ∀ k < K, AEStronglyMeasurable[𝒢t i k] (fun ω ↦ xLoct ω i k) μ)
    (hη_meas : ∀ i, ∀ k < K, AEStronglyMeasurable[𝒢t i k] (fun ω ↦ ηt ω i k) μ)
    (hgStoc_meas : ∀ i, ∀ k < K, AEStronglyMeasurable[ℋt] (fun ω ↦ gStoct ω i k) μ)
    (hunbiased : ∀ i, ∀ k < K, μ[fun ω ↦ gStoct ω i k | 𝒢t i k] =ᵐ[μ] fun ω ↦ g i (xLoct ω i k))
    (hvar : ∀ i, ∀ k < K, ∫ ω, ‖gStoct ω i k - g i (xLoct ω i k)‖ ^ 2 ∂μ ≤ σ ^ 2 / (b : ℝ))
    (hxt_int : Integrable (fun ω ↦ avgObj f (xt ω)) μ)
    (hxt1_int : Integrable (fun ω ↦ avgObj f (xt1 ω)) μ)
    (hgStoc_sq_int : ∀ i, ∀ k < K, Integrable (fun ω ↦ ‖gStoct ω i k‖ ^ 2) μ)
    (hDmin_le : ∀ ω, Dmin ≤ avgClientSteps (ηt ω) K)
    (hη_nn : ∀ ω i, ∀ k ∈ Finset.range K, 0 ≤ ηt ω i k)
    (hη_le : ∀ ω i, ∀ k ∈ Finset.range K, ηt ω i k ≤ ηmax)
    (hsmall : 2 * Ltilde * (1 + ρ) * (K : ℝ) ^ 2 * ηmax ^ 2 ≤ Dmin * ((1 - Real.sqrt ρ) / 4)) :
    Dmin * ((1 - Real.sqrt ρ) / 4) * ∫ ω, ‖avgGrad g (xt ω)‖ ^ 2 ∂μ ≤
      ∫ ω, avgObj f (xt ω) ∂μ - ∫ ω, avgObj f (xt1 ω) ∂μ +
        (2 * Ltilde * (K : ℝ) ^ 2 * ηmax ^ 2 * (σ ^ 2 / (b : ℝ)) +
          (1 - Real.sqrt ρ)⁻¹ * Ltilde ^ 2 * (K : ℝ) ^ 3 * ηmax ^ 3 * (σ ^ 2 / (b : ℝ) + G ^ 2) +
          4 * Ltilde ^ 3 * (K : ℝ) ^ 4 * ηmax ^ 4 * (σ ^ 2 / (b : ℝ) + G ^ 2)) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hc : 0 < 1 - Real.sqrt ρ := sub_pos.mpr (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hρ0 hρ1)
  have hm_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hL_nn : 0 ≤ Ltilde := (hsmooth (Classical.arbitrary ι)).nonneg
  have hηmax_nn : 0 ≤ ηmax := (hη_nn ω₀ (Classical.arbitrary ι) 0 (Finset.mem_range.mpr hK)).trans
    (hη_le ω₀ (Classical.arbitrary ι) 0 (Finset.mem_range.mpr hK))
  have hG_nn : 0 ≤ G :=
    (norm_nonneg _).trans ((hasBoundedGrad_iff G g).mp hbdd (Classical.arbitrary ι) 0)
  have hℱℋ : ℱt ≤ ℋt :=
    (hℱ𝒢 (Classical.arbitrary ι) 0 hK).trans (h𝒢ℋ (Classical.arbitrary ι) 0 hK)
  have hℱt_le : ℱt ≤ m0 := hℱℋ.trans hℋ
  have havg_cont := continuous_avgGrad hg_cont; have havg_le := norm_avgGrad_le_of_bounded hbdd
  have hgStoc_int : ∀ i, ∀ k < K, Integrable (fun ω ↦ gStoct ω i k) μ := fun i k hk ↦
    Integrable.mono' ((integrable_const (1 : ℝ)).add (hgStoc_sq_int i k hk))
      ((hgStoc_meas i k hk).mono hℋ) (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖gStoct ω i k‖ - 1), norm_nonneg (gStoct ω i k)])
  have hdiff_sq_int : ∀ i, ∀ k < K,
      Integrable (fun ω ↦ ‖gStoct ω i k - g i (xLoct ω i k)‖ ^ 2) μ := fun i k hk ↦
    Integrable.mono' (((hgStoc_sq_int i k hk).const_mul 2).add (integrable_const (2 * G ^ 2)))
      ((Continuous.pow continuous_norm 2).comp_aestronglyMeasurable
        (((hgStoc_meas i k hk).mono hℋ).sub ((hg_cont i).comp_aestronglyMeasurable
          ((hxLoc_meas i k hk).mono ((h𝒢ℋ i k hk).trans hℋ)))))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        have hg2 := pow_le_pow_left₀ (norm_nonneg _)
          ((hasBoundedGrad_iff G g).mp hbdd i (xLoct ω i k)) 2
        have h2 := norm_add2_sq_le (gStoct ω i k) (-g i (xLoct ω i k))
        rw [← sub_eq_add_neg, norm_neg] at h2; linarith)
  have hdiff_G_int : ∀ i, ∀ k ∈ Finset.range K,
      Integrable (fun ω ↦ ‖gStoct ω i k - g i (xLoct ω i k)‖ ^ 2 + G ^ 2) μ := fun i k hk ↦
    (hdiff_sq_int i k (Finset.mem_range.mp hk)).add (integrable_const _)
  have hgrad_sq_int : Integrable (fun ω ↦ ‖avgGrad g (xt ω)‖ ^ 2) μ :=
    Integrable.mono' (integrable_const (G ^ 2))
      ((Continuous.pow continuous_norm 2).comp_aestronglyMeasurable
        (havg_cont.comp_aestronglyMeasurable (hxt_meas.mono hℱt_le)))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (havg_le _) 2)
  let w : Ω → ι → E := fun ω i ↦ ∑ k ∈ Finset.range K, ηt ω i k • gStoct ω i k
  have htel : ∀ ω i, xLoct ω i K - xt ω = -w ω i := fun ω i ↦ by
    suffices ∀ m ≤ K, xLoct ω i m - xt ω = -∑ k ∈ Finset.range m, ηt ω i k • gStoct ω i k from
      this K le_rfl
    intro m hm; induction m with
    | zero => simp [hxLoc_init ω i]
    | succ m ih =>
      have hmK := lt_of_lt_of_le (Nat.lt_succ_self m) hm
      rw [hxLoc_step ω i m hmK, Finset.sum_range_succ, sub_right_comm, ih (Nat.le_of_lt hmK)]
      abel
  have hdx : ∀ ω, xt1 ω - xt ω = -(((actt ω).card : ℝ)⁻¹ • ∑ i ∈ actt ω, w ω i) := fun ω ↦ by
    have hcard := (Finset.mem_powersetCard.mp (hact_mem ω)).2
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs0.ne'
    calc xt1 ω - xt ω = ((actt ω).card : ℝ)⁻¹ • ∑ i ∈ actt ω, (xLoct ω i K - xt ω) := by
            rw [hx_step ω, Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
              ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hcard, inv_mul_cancel₀ hs_ne, one_smul]
      _ = -(((actt ω).card : ℝ)⁻¹ • ∑ i ∈ actt ω, w ω i) := by
            simp_rw [htel, Finset.sum_neg_distrib, smul_neg]
  have hw_meas : ∀ i, AEStronglyMeasurable[ℋt] (fun ω ↦ w ω i) μ := fun i ↦
    aestronglyMeasurable_sub_sum (Finset.range K) fun k hk ↦
      ((hη_meas i k (Finset.mem_range.mp hk)).mono (h𝒢ℋ i k (Finset.mem_range.mp hk))).fun_smul
        (hgStoc_meas i k (Finset.mem_range.mp hk))
  have hw_sq_int : ∀ i, Integrable (fun ω ↦ ‖w ω i‖ ^ 2) μ := fun i ↦
    Integrable.mono' ((integrable_finsetSum (Finset.range K) fun k hk ↦
        hgStoc_sq_int i k (Finset.mem_range.mp hk)).const_mul ((K : ℝ) * ηmax ^ 2))
      ((Continuous.pow continuous_norm 2).comp_aestronglyMeasurable ((hw_meas i).mono hℋ))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_sum_range_smul_sq_le le_rfl (hη_nn ω i) (hη_le ω i))
  have hinner_int_ik : ∀ i, ∀ k < K,
      Integrable (fun ω ↦ ⟪avgGrad g (xt ω), ηt ω i k • gStoct ω i k⟫) μ := fun i k hk ↦
    Integrable.mono' ((hgStoc_int i k hk).norm.const_mul (G * ηmax))
      ((havg_cont.comp_aestronglyMeasurable (hxt_meas.mono hℱt_le)).inner
        (((hη_meas i k hk).mono ((h𝒢ℋ i k hk).trans hℋ)).fun_smul ((hgStoc_meas i k hk).mono hℋ)))
      (Filter.Eventually.of_forall fun ω ↦ by
        have hm := Finset.mem_range.mpr hk
        have h2 : ‖ηt ω i k • gStoct ω i k‖ ≤ ηmax * ‖gStoct ω i k‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hη_nn ω i k hm)]
          exact mul_le_mul_of_nonneg_right (hη_le ω i k hm) (norm_nonneg _)
        rw [Real.norm_eq_abs]
        exact ((abs_real_inner_le_norm (avgGrad g (xt ω)) (ηt ω i k • gStoct ω i k)).trans
          (mul_le_mul (havg_le _) h2 (norm_nonneg _) hG_nn)).trans_eq (by ring))
  have hinner_det_int_ik : ∀ i, ∀ k < K,
      Integrable (fun ω ↦ ⟪avgGrad g (xt ω), ηt ω i k • g i (xLoct ω i k)⟫) μ := fun i k hk ↦
    Integrable.mono' (integrable_const (G * ηmax * G))
      ((havg_cont.comp_aestronglyMeasurable (hxt_meas.mono hℱt_le)).inner
        (((hη_meas i k hk).mono ((h𝒢ℋ i k hk).trans hℋ)).fun_smul
          ((hg_cont i).comp_aestronglyMeasurable
            ((hxLoc_meas i k hk).mono ((h𝒢ℋ i k hk).trans hℋ)))))
      (Filter.Eventually.of_forall fun ω ↦ by
        have hm := Finset.mem_range.mpr hk
        have h2 : ‖ηt ω i k • g i (xLoct ω i k)‖ ≤ ηmax * G := by
          rw [norm_smul, Real.norm_of_nonneg (hη_nn ω i k hm)]
          exact mul_le_mul (hη_le ω i k hm) ((hasBoundedGrad_iff G g).mp hbdd i _)
            (norm_nonneg _) hηmax_nn
        rw [Real.norm_eq_abs]
        exact ((abs_real_inner_le_norm (avgGrad g (xt ω)) (ηt ω i k • g i (xLoct ω i k))).trans
          (mul_le_mul (havg_le _) h2 (norm_nonneg _) hG_nn)).trans_eq (by ring))
  have hact_inner_int : Integrable (fun ω ↦ ⟪avgGrad g (xt ω), xt1 ω - xt ω⟫) μ := by
    have hsum_int : Integrable (fun ω ↦ G * (s : ℝ)⁻¹ * ∑ i : ι, ‖w ω i‖) μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_finsetSum (Finset.range K) fun k hk ↦
          (hgStoc_int i k (Finset.mem_range.mp hk)).norm.const_mul ηmax).mono'
          (((hw_meas i).mono hℋ).norm)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hη_nn ω i k hk)]
            exact mul_le_mul_of_nonneg_right (hη_le ω i k hk) (norm_nonneg _)))).const_mul _
    refine Integrable.mono' hsum_int
      ((havg_cont.comp_aestronglyMeasurable (hxt_meas.mono hℱt_le)).inner
        ((hxt1_meas.mono hℱt1).sub (hxt_meas.mono hℱt_le)))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hxw : ‖xt1 ω - xt ω‖ ≤ (s : ℝ)⁻¹ * ∑ i : ι, ‖w ω i‖ := by
      rw [hdx ω, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        (Finset.mem_powersetCard.mp (hact_mem ω)).2]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _))
        (by positivity)
    rw [Real.norm_eq_abs]
    exact ((abs_real_inner_le_norm (avgGrad g (xt ω)) (xt1 ω - xt ω)).trans
      (mul_le_mul (havg_le _) hxw (norm_nonneg _) hG_nn)).trans_eq (by ring)
  have hact_norm_sq_int : Integrable (fun ω ↦ ‖xt1 ω - xt ω‖ ^ 2) μ :=
    Integrable.mono'
      ((integrable_finsetSum Finset.univ fun i _ ↦ hw_sq_int i).const_mul (s : ℝ)⁻¹)
      ((Continuous.pow continuous_norm 2).comp_aestronglyMeasurable
        ((hxt1_meas.mono hℱt1).sub (hxt_meas.mono hℱt_le)))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), hdx ω, norm_neg,
          (Finset.mem_powersetCard.mp (hact_mem ω)).2]
        have h1 := norm_avg_sq_le_avg_norm_sq (actt ω) (w ω)
        rw [(Finset.mem_powersetCard.mp (hact_mem ω)).2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _) (by positivity)))
  have hint_smooth : ∫ ω, avgObj f (xt1 ω) ∂μ ≤ ∫ ω, avgObj f (xt ω) ∂μ +
      ∫ ω, ⟪avgGrad g (xt ω), xt1 ω - xt ω⟫ ∂μ + (Ltilde / 2) * ∫ ω, ‖xt1 ω - xt ω‖ ^ 2 ∂μ := by
    have hr1 : Integrable (fun ω ↦ avgObj f (xt ω) + ⟪avgGrad g (xt ω), xt1 ω - xt ω⟫) μ :=
      hxt_int.add hact_inner_int
    have hr : Integrable (fun ω ↦ (avgObj f (xt ω) + ⟪avgGrad g (xt ω), xt1 ω - xt ω⟫) +
        (Ltilde / 2) * ‖xt1 ω - xt ω‖ ^ 2) μ := hr1.add (hact_norm_sq_int.const_mul (Ltilde / 2))
    have h1 := integral_mono hxt1_int hr fun ω ↦
      avg_local_smooth_descent hS hsmooth (fun _ ↦ le_rfl) (hxt_mem ω) (hxt1_mem ω)
    rwa [integral_add hr1 (hact_norm_sq_int.const_mul (Ltilde / 2)),
      integral_add hxt_int hact_inner_int, integral_const_mul] at h1
  have hvar_sum_i : ∀ i, ∑ l ∈ Finset.range K,
      ∫ ω, (‖gStoct ω i l - g i (xLoct ω i l)‖ ^ 2 + G ^ 2) ∂μ ≤
        (K : ℝ) * (σ ^ 2 / (b : ℝ) + G ^ 2) := fun i ↦
    (Finset.sum_le_sum fun l hl ↦ by
      rw [integral_add (hdiff_sq_int i l (Finset.mem_range.mp hl)) (integrable_const _)]
      simpa using add_le_add_left (hvar i l (Finset.mem_range.mp hl)) (G ^ 2) :
      ∑ l ∈ Finset.range K, ∫ ω, (‖gStoct ω i l - g i (xLoct ω i l)‖ ^ 2 + G ^ 2) ∂μ ≤
        ∑ _l ∈ Finset.range K, (σ ^ 2 / (b : ℝ) + G ^ 2)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hinner_eq : ∫ ω, ⟪avgGrad g (xt ω), xt1 ω - xt ω⟫ ∂μ =
      ∫ ω, -⟪avgGrad g (xt ω), (Fintype.card ι : ℝ)⁻¹ •
        ∑ i, ∑ k ∈ Finset.range K, ηt ω i k • g i (xLoct ω i k)⟫ ∂μ := by
    have heq1 : ∫ ω, ⟪avgGrad g (xt ω), xt1 ω - xt ω⟫ ∂μ =
        ∫ ω, ((actt ω).card : ℝ)⁻¹ • ∑ i ∈ actt ω, (-⟪avgGrad g (xt ω), w ω i⟫) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only; rw [hdx ω, inner_neg_right, inner_smul_right, inner_sum, smul_eq_mul,
          Finset.sum_neg_distrib, mul_neg])
    have hint_w : ∀ i, Integrable (fun ω ↦ -⟪avgGrad g (xt ω), w ω i⟫) μ := fun i ↦
      ((integrable_finsetSum (Finset.range K) fun k hk ↦
        hinner_int_ik i k (Finset.mem_range.mp hk)).congr
        (Filter.Eventually.of_forall fun ω ↦ by dsimp only [w]; rw [inner_sum])).neg
    have hint_det : ∀ i, Integrable (fun ω ↦
        -⟪avgGrad g (xt ω), ∑ k ∈ Finset.range K, ηt ω i k • g i (xLoct ω i k)⟫) μ := fun i ↦
      ((integrable_finsetSum (Finset.range K) fun k hk ↦
        hinner_det_int_ik i k (Finset.mem_range.mp hk)).congr
        (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [inner_sum])).neg
    have heq2 := integral_powersetCard_avg_eq hs0 hsc hact_mem hact_meas hact_unif hℋ hind
      (fun i ↦ ((havg_cont.comp_aestronglyMeasurable
        (hxt_meas.mono hℱℋ)).inner (hw_meas i)).fun_neg) hint_w
    have hinner_i : ∀ i, ∫ ω, -⟪avgGrad g (xt ω), w ω i⟫ ∂μ =
        ∫ ω, -⟪avgGrad g (xt ω), ∑ k ∈ Finset.range K, ηt ω i k • g i (xLoct ω i k)⟫ ∂μ :=
      fun i ↦ by
        have hl : (fun ω ↦ -⟪avgGrad g (xt ω), w ω i⟫) =
            fun ω ↦ ∑ k ∈ Finset.range K, -⟪avgGrad g (xt ω), ηt ω i k • gStoct ω i k⟫ := by
          ext ω; rw [inner_sum, Finset.sum_neg_distrib]
        have hr : (fun ω ↦
              -⟪avgGrad g (xt ω), ∑ k ∈ Finset.range K, ηt ω i k • g i (xLoct ω i k)⟫) =
            fun ω ↦ ∑ k ∈ Finset.range K, -⟪avgGrad g (xt ω), ηt ω i k • g i (xLoct ω i k)⟫ := by
          ext ω; rw [inner_sum, Finset.sum_neg_distrib]
        rw [hl, hr, integral_finsetSum _ fun k hk ↦
            show Integrable (fun ω ↦ -⟪avgGrad g (xt ω), ηt ω i k • gStoct ω i k⟫) μ from
              (hinner_int_ik i k (Finset.mem_range.mp hk)).neg,
          integral_finsetSum _ fun k hk ↦
            show Integrable (fun ω ↦ -⟪avgGrad g (xt ω), ηt ω i k • g i (xLoct ω i k)⟫) μ from
              (hinner_det_int_ik i k (Finset.mem_range.mp hk)).neg]
        refine Finset.sum_congr rfl fun k hk ↦ ?_; have hkK := Finset.mem_range.mp hk
        rw [integral_neg, integral_neg, integral_inner_avgGrad_smul_gStoc_eq (hℱ𝒢 i k hkK)
          ((h𝒢ℋ i k hkK).trans hℋ) havg_cont hxt_meas (hη_meas i k hkK) (hunbiased i k hkK)
          (hinner_int_ik i k hkK) (hgStoc_int i k hkK)]
    rw [heq1, heq2]; simp_rw [smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_w i,
      Finset.sum_congr rfl fun i _ ↦ hinner_i i,
      ← integral_finsetSum Finset.univ fun i _ ↦ hint_det i, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; simp_rw [inner_smul_right, inner_sum, Finset.sum_neg_distrib, mul_neg])
  have hinner_bnd : ∫ ω, ⟪avgGrad g (xt ω), xt1 ω - xt ω⟫ ∂μ ≤
      -Dmin * ((1 - Real.sqrt ρ) / 2) * ∫ ω, ‖avgGrad g (xt ω)‖ ^ 2 ∂μ +
        (1 - Real.sqrt ρ)⁻¹ * Ltilde ^ 2 * (K : ℝ) ^ 3 * ηmax ^ 3 *
          (σ ^ 2 / (b : ℝ) + G ^ 2) := by
    let fG : Ω → ℝ := fun ω ↦ -Dmin * ((1 - Real.sqrt ρ) / 2) * ‖avgGrad g (xt ω)‖ ^ 2
    let fD : Ω → ℝ := fun ω ↦ (1 - Real.sqrt ρ)⁻¹ * Ltilde ^ 2 * (K : ℝ) ^ 2 * ηmax ^ 3 *
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ l ∈ Finset.range K,
        (‖gStoct ω i l - g i (xLoct ω i l)‖ ^ 2 + G ^ 2)
    have hgt : Integrable fG μ := hgrad_sq_int.const_mul _
    have hdrift_int : Integrable fD μ := (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.range K) (hdiff_G_int i)).const_mul _
    have hdet_int : Integrable (fun ω ↦ -⟪avgGrad g (xt ω), (Fintype.card ι : ℝ)⁻¹ •
        ∑ i, ∑ k ∈ Finset.range K, ηt ω i k • g i (xLoct ω i k)⟫) μ :=
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum (Finset.range K) fun k hk ↦
          hinner_det_int_ik i k (Finset.mem_range.mp hk)).const_mul (Fintype.card ι : ℝ)⁻¹).congr
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only; rw [inner_smul_right, inner_sum]; simp_rw [inner_sum]) |>.neg
    have hrhs_b : Integrable (fun ω ↦ fG ω + fD ω) μ := hgt.add hdrift_int
    have hint_b := integral_mono hdet_int hrhs_b fun ω ↦ by
      dsimp only [fG, fD]
      have hd := inner_avgClientSteps_decomp hρ0 hρ1 hhet (xt ω) (xLoct ω) (ηt ω) K (hη_nn ω)
      have hr := sum_eta_mul_gradDiff_sq_le hρ0 hρ1 hsmooth hbdd (hxt_mem ω) (hxLoc_mem ω)
        (hxLoc_step ω) (hxLoc_init ω) (hη_nn ω) (hη_le ω)
      have hD := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hDmin_le ω) (by positivity : 0 ≤ (1 - Real.sqrt ρ) / 2))
        (sq_nonneg ‖avgGrad g (xt ω)‖)
      linarith
    rw [integral_add hgt hdrift_int] at hint_b
    dsimp only [fG, fD] at hint_b
    rw [integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.range K) (hdiff_G_int i)] at hint_b
    have hsum_step : (1 - Real.sqrt ρ)⁻¹ * Ltilde ^ 2 * (K : ℝ) ^ 2 * ηmax ^ 3 *
          (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∫ ω, ∑ l ∈ Finset.range K,
            (‖gStoct ω i l - g i (xLoct ω i l)‖ ^ 2 + G ^ 2) ∂μ ≤
        (1 - Real.sqrt ρ)⁻¹ * Ltilde ^ 2 * (K : ℝ) ^ 3 * ηmax ^ 3 *
          (σ ^ 2 / (b : ℝ) + G ^ 2) := by
      simp_rw [fun i ↦ integral_finsetSum (Finset.range K) (hdiff_G_int i)]
      exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ hvar_sum_i i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])) (by positivity)).trans_eq
        (by field_simp [hm_pos.ne'])
    rw [hinner_eq]; exact hint_b.trans (add_le_add le_rfl hsum_step)
  have hcurv_bnd : (Ltilde / 2) * ∫ ω, ‖xt1 ω - xt ω‖ ^ 2 ∂μ ≤
      2 * Ltilde * (K : ℝ) ^ 2 * ηmax ^ 2 * (σ ^ 2 / (b : ℝ)) +
        4 * Ltilde ^ 3 * (K : ℝ) ^ 4 * ηmax ^ 4 * (σ ^ 2 / (b : ℝ) + G ^ 2) +
        2 * Ltilde * (1 + ρ) * (K : ℝ) ^ 2 * ηmax ^ 2 * ∫ ω, ‖avgGrad g (xt ω)‖ ^ 2 ∂μ := by
    have h1 : ∫ ω, ‖xt1 ω - xt ω‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∫ ω, ‖w ω i‖ ^ 2 ∂μ := by
      rw [show (fun ω ↦ ‖xt1 ω - xt ω‖ ^ 2) =
          fun ω ↦ ‖((actt ω).card : ℝ)⁻¹ • ∑ i ∈ actt ω, w ω i‖ ^ 2 by
        ext ω; rw [hdx ω, norm_neg]]
      exact integral_powersetCard_norm_avg_sq_le hs0 hsc hact_mem hact_meas hact_unif hℋ hind
        hw_meas hw_sq_int
    have h2 : ∀ i, ∫ ω, ‖w ω i‖ ^ 2 ∂μ ≤ 4 * (K : ℝ) ^ 2 * ηmax ^ 2 * (σ ^ 2 / (b : ℝ)) +
        8 * Ltilde ^ 2 * (K : ℝ) ^ 4 * ηmax ^ 4 * (σ ^ 2 / (b : ℝ) + G ^ 2) +
        4 * (1 + ρ) * (K : ℝ) ^ 2 * ηmax ^ 2 * ∫ ω, ‖avgGrad g (xt ω)‖ ^ 2 ∂μ := fun i ↦ by
      let u1 : Ω → ℝ := fun ω ↦ 4 * (K : ℝ) * ηmax ^ 2 *
        ∑ k ∈ Finset.range K, ‖gStoct ω i k - g i (xLoct ω i k)‖ ^ 2
      let u2 : Ω → ℝ := fun ω ↦ 8 * Ltilde ^ 2 * (K : ℝ) ^ 3 * ηmax ^ 4 *
        ∑ l ∈ Finset.range K, (‖gStoct ω i l - g i (xLoct ω i l)‖ ^ 2 + G ^ 2)
      let u3 : Ω → ℝ := fun ω ↦ 4 * (1 + ρ) * (K : ℝ) ^ 2 * ηmax ^ 2 * ‖avgGrad g (xt ω)‖ ^ 2
      have hi1 : Integrable u1 μ := (integrable_finsetSum (Finset.range K) fun k hk ↦
        hdiff_sq_int i k (Finset.mem_range.mp hk)).const_mul _
      have hi2 : Integrable u2 μ :=
        (integrable_finsetSum (Finset.range K) (hdiff_G_int i)).const_mul _
      have hi3 : Integrable u3 μ := hgrad_sq_int.const_mul _
      have hi12 : Integrable (fun ω ↦ u1 ω + u2 ω) μ := hi1.add hi2
      have hi123 : Integrable (fun ω ↦ (u1 ω + u2 ω) + u3 ω) μ := hi12.add hi3
      have hmono := integral_mono (hw_sq_int i) hi123 fun ω ↦
        norm_clientUpdate_sq_le hsmooth hbdd hhet (hxt_mem ω) (hxLoc_mem ω) (hxLoc_step ω)
          (hxLoc_init ω) (hη_nn ω) (hη_le ω) i
      rw [integral_add hi12 hi3, integral_add hi1 hi2] at hmono
      dsimp only [u1, u2, u3] at hmono
      rw [integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum (Finset.range K) fun k hk ↦ hdiff_sq_int i k (Finset.mem_range.mp hk),
        integral_finsetSum (Finset.range K) (hdiff_G_int i)] at hmono
      have hs1 := (Finset.sum_le_sum fun k hk ↦ hvar i k (Finset.mem_range.mp hk)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] :
          ∑ _k ∈ Finset.range K, σ ^ 2 / (b : ℝ) = (K : ℝ) * (σ ^ 2 / (b : ℝ)))
      exact hmono.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity))
        (mul_le_mul_of_nonneg_left (hvar_sum_i i) (by positivity))) le_rfl).trans_eq (by ring))
    have h3 := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h2 i)
      (inv_nonneg.mpr hm_pos.le)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hm_pos.ne'])
    exact (mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)).trans_eq (by ring)
  have hcomb := hint_smooth.trans (add_le_add (add_le_add le_rfl hinner_bnd) hcurv_bnd)
  have hcoef : Dmin * ((1 - Real.sqrt ρ) / 4) * ∫ ω, ‖avgGrad g (xt ω)‖ ^ 2 ∂μ ≤
      (Dmin * ((1 - Real.sqrt ρ) / 2) - 2 * Ltilde * (1 + ρ) * (K : ℝ) ^ 2 * ηmax ^ 2) *
        ∫ ω, ‖avgGrad g (xt ω)‖ ^ 2 ∂μ :=
    mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ : Ω ↦ sq_nonneg _)
  linarith

variable [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Filtered nonconvex convergence bound on a convex set `S`: given local `Ltilde`-smoothness on
`S`, uniform client sampling, unbiased `σ^2/b`-variance inner stochastic gradients (`b > 0`),
`ρ < 1` heterogeneity, `Dmin ≤ avgClientSteps`, and sufficiently small `ηmax`, bounds the expected
average squared gradient norm over `T` rounds. -/
theorem nonconvex_convergence_stochastic_on [Nonempty ι] (ℱ : Filtration ℕ m0)
    (𝒢 : ℕ → ι → ℕ → MeasurableSpace Ω) (ℋ : ℕ → MeasurableSpace Ω) {f : ι → E → ℝ}
    {g : ι → E → E} {S : Set E} (hS : Convex ℝ S) {Ltilde G ρ fStar σ : ℝ} {b s T K : ℕ}
    (hsmooth : ∀ i, PaperLib.Optimization.IsLipschitzGradOn Ltilde (f i) (g i) S)
    (hg_cont : ∀ i, Continuous (g i)) (hbdd : HasBoundedGrad G g)
    (hhet : HasBoundedHeterogeneity ρ g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlow : ∀ y ∈ S, fStar ≤ avgObj f y) (hb : 0 < b) (hs0 : 0 < s) (hsc : s ≤ Fintype.card ι)
    (hT : 0 < T) (hK : 0 < K) {x : ℕ → Ω → E} {act : ℕ → Ω → Finset ι}
    {xLoc gStoc : ℕ → Ω → ι → ℕ → E} {η : ℕ → Ω → ι → ℕ → ℝ} {x₀ : E} (hx₀ : x 0 = fun _ ↦ x₀)
    (hx_mem : ∀ t ≤ T, ∀ ω, x t ω ∈ S)
    (hxLoc_mem : ∀ t < T, ∀ ω i, ∀ k ∈ Finset.range K, xLoc t ω i k ∈ S)
    (hxLoc_init : ∀ t < T, ∀ ω i, xLoc t ω i 0 = x t ω)
    (hxLoc_step : ∀ t < T, ∀ ω i, ∀ k < K,
      xLoc t ω i (k + 1) = xLoc t ω i k - η t ω i k • gStoc t ω i k)
    (hx_step : ∀ t < T, ∀ ω, x (t + 1) ω = ((act t ω).card : ℝ)⁻¹ • ∑ i ∈ act t ω, xLoc t ω i K)
    (hact_mem : ∀ t < T, ∀ ω, act t ω ∈ (Finset.univ : Finset ι).powersetCard s)
    (hact_meas : ∀ t < T, ∀ U : Finset ι, MeasurableSet (act t ⁻¹' {U}))
    (hact_unif : ∀ t < T, ∀ U ∈ (Finset.univ : Finset ι).powersetCard s,
      μ.real (act t ⁻¹' {U}) = (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹)
    (hℱ𝒢 : ∀ t < T, ∀ i, ∀ k < K, ℱ t ≤ 𝒢 t i k) (h𝒢ℋ : ∀ t < T, ∀ i, ∀ k < K, 𝒢 t i k ≤ ℋ t)
    (hℋ : ∀ t < T, ℋ t ≤ m0)
    (hind : ∀ t < T,
      Indep (MeasurableSpace.comap (act t) (⊤ : MeasurableSpace (Finset ι))) (ℋ t) μ)
    (hx_meas : ∀ t ≤ T, AEStronglyMeasurable[ℱ t] (x t) μ)
    (hxLoc_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[𝒢 t i k] (fun ω ↦ xLoc t ω i k) μ)
    (hη_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[𝒢 t i k] (fun ω ↦ η t ω i k) μ)
    (hgStoc_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[ℋ t] (fun ω ↦ gStoc t ω i k) μ)
    (hunbiased : ∀ t < T, ∀ i, ∀ k < K,
      μ[fun ω ↦ gStoc t ω i k | 𝒢 t i k] =ᵐ[μ] fun ω ↦ g i (xLoc t ω i k))
    (hvar : ∀ t < T, ∀ i, ∀ k < K,
      (b : ℝ) * ∫ ω, ‖gStoc t ω i k - g i (xLoc t ω i k)‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hx_int : ∀ t ≤ T, Integrable (fun ω ↦ avgObj f (x t ω)) μ)
    (hgStoc_sq_int : ∀ t < T, ∀ i, ∀ k < K, Integrable (fun ω ↦ ‖gStoc t ω i k‖ ^ 2) μ)
    {Dmin ηmax : ℝ} (hDmin_pos : 0 < Dmin)
    (hDmin_le : ∀ t < T, ∀ ω, Dmin ≤ avgClientSteps (η t ω) K)
    (hη_nn : ∀ t < T, ∀ ω i, ∀ k ∈ Finset.range K, 0 ≤ η t ω i k)
    (hη_le : ∀ t < T, ∀ ω i, ∀ k ∈ Finset.range K, η t ω i k ≤ ηmax)
    (hsmall : 2 * Ltilde * (1 + ρ) * (K : ℝ) ^ 2 * ηmax ^ 2 ≤ Dmin * ((1 - Real.sqrt ρ) / 4)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖avgGrad g (x t ω)‖ ^ 2 ∂μ ≤
      (4 / (1 - Real.sqrt ρ)) * ((avgObj f x₀ - fStar) / ((T : ℝ) * Dmin) +
        2 * Ltilde * (K : ℝ) ^ 2 * ηmax ^ 2 * (σ ^ 2 / (b : ℝ)) / Dmin +
        (1 - Real.sqrt ρ)⁻¹ * Ltilde ^ 2 * (K : ℝ) ^ 3 * ηmax ^ 3 *
          (σ ^ 2 / (b : ℝ) + G ^ 2) / Dmin +
        4 * Ltilde ^ 3 * (K : ℝ) ^ 4 * ηmax ^ 4 * (σ ^ 2 / (b : ℝ) + G ^ 2) / Dmin) := by
  have hc : 0 < 1 - Real.sqrt ρ := sub_pos.mpr (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hρ0 hρ1)
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsum := Finset.sum_le_sum (s := Finset.range T) fun t ht ↦ by
    have htT := Finset.mem_range.mp ht
    exact stochastic_round_descent_on hS hsmooth hg_cont hbdd hhet hρ0 hρ1 hs0 hsc hK
      (hx_mem t htT.le) (hx_mem (t + 1) (Nat.succ_le_of_lt htT)) (hxLoc_mem t htT)
      (hxLoc_init t htT) (hxLoc_step t htT) (hx_step t htT) (hact_mem t htT) (hact_meas t htT)
      (hact_unif t htT) (ℱ.le (t + 1)) (hℱ𝒢 t htT) (h𝒢ℋ t htT) (hℋ t htT) (hind t htT)
      (hx_meas t htT.le) (hx_meas (t + 1) (Nat.succ_le_of_lt htT)) (hxLoc_meas t htT)
      (hη_meas t htT) (hgStoc_meas t htT) (hunbiased t htT)
      (fun i k hk ↦ (le_div_iff₀' hbpos).mpr (hvar t htT i k hk)) (hx_int t htT.le)
      (hx_int (t + 1) (Nat.succ_le_of_lt htT)) (hgStoc_sq_int t htT) (hDmin_le t htT)
      (hη_nn t htT) (hη_le t htT) hsmall
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have htel :
      ∑ t ∈ Finset.range T, (∫ ω, avgObj f (x t ω) ∂μ - ∫ ω, avgObj f (x (t + 1) ω) ∂μ) =
        ∫ ω, avgObj f (x 0 ω) ∂μ - ∫ ω, avgObj f (x T ω) ∂μ := by
    simpa using Finset.sum_range_sub' (fun t ↦ ∫ ω, avgObj f (x t ω) ∂μ) T
  have h0 : ∫ ω, avgObj f (x 0 ω) ∂μ = avgObj f x₀ := by simp [hx₀]
  have hT_low : fStar ≤ ∫ ω, avgObj f (x T ω) ∂μ := by
    simpa using integral_mono (integrable_const fStar) (hx_int T le_rfl)
      fun ω ↦ hlow _ (hx_mem T le_rfl ω)
  have hsum_rounds :
      Dmin * ((1 - Real.sqrt ρ) / 4) * ∑ t ∈ Finset.range T, ∫ ω, ‖avgGrad g (x t ω)‖ ^ 2 ∂μ ≤
        (avgObj f x₀ - fStar) + (T : ℝ) *
          (2 * Ltilde * (K : ℝ) ^ 2 * ηmax ^ 2 * (σ ^ 2 / (b : ℝ)) +
            (1 - Real.sqrt ρ)⁻¹ * Ltilde ^ 2 * (K : ℝ) ^ 3 * ηmax ^ 3 *
              (σ ^ 2 / (b : ℝ) + G ^ 2) +
            4 * Ltilde ^ 3 * (K : ℝ) ^ 4 * ηmax ^ 4 * (σ ^ 2 / (b : ℝ) + G ^ 2)) := by linarith
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hT0 := hTpos.ne'
  have hinv_pos : 0 < (T : ℝ) * (Dmin * ((1 - Real.sqrt ρ) / 4)) := by positivity
  exact (by field_simp [hT0, hDmin_pos.ne', hc.ne'] :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖avgGrad g (x t ω)‖ ^ 2 ∂μ =
      ((T : ℝ) * (Dmin * ((1 - Real.sqrt ρ) / 4)))⁻¹ * (Dmin * ((1 - Real.sqrt ρ) / 4) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖avgGrad g (x t ω)‖ ^ 2 ∂μ)).trans_le
    ((mul_le_mul_of_nonneg_left hsum_rounds (inv_nonneg.mpr hinv_pos.le)).trans_eq
      (by field_simp [hT0, hDmin_pos.ne', hc.ne']; ring))

/-- Global-smoothness filtered stochastic nonconvex convergence theorem (`b > 0`). -/
theorem nonconvex_convergence_stochastic [Nonempty ι] (ℱ : Filtration ℕ m0)
    (𝒢 : ℕ → ι → ℕ → MeasurableSpace Ω) (ℋ : ℕ → MeasurableSpace Ω) {f : ι → E → ℝ}
    {g : ι → E → E} {Ltilde G ρ fStar σ : ℝ} {b s T K : ℕ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad Ltilde (f i) (g i)) (hbdd : HasBoundedGrad G g)
    (hhet : HasBoundedHeterogeneity ρ g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlow : ∀ y, fStar ≤ avgObj f y) (hb : 0 < b) (hs0 : 0 < s) (hsc : s ≤ Fintype.card ι)
    (hT : 0 < T) (hK : 0 < K) {x : ℕ → Ω → E} {act : ℕ → Ω → Finset ι}
    {xLoc gStoc : ℕ → Ω → ι → ℕ → E} {η : ℕ → Ω → ι → ℕ → ℝ} {x₀ : E} (hx₀ : x 0 = fun _ ↦ x₀)
    (hxLoc_init : ∀ t < T, ∀ ω i, xLoc t ω i 0 = x t ω)
    (hxLoc_step : ∀ t < T, ∀ ω i, ∀ k < K,
      xLoc t ω i (k + 1) = xLoc t ω i k - η t ω i k • gStoc t ω i k)
    (hx_step : ∀ t < T, ∀ ω, x (t + 1) ω = ((act t ω).card : ℝ)⁻¹ • ∑ i ∈ act t ω, xLoc t ω i K)
    (hact_mem : ∀ t < T, ∀ ω, act t ω ∈ (Finset.univ : Finset ι).powersetCard s)
    (hact_meas : ∀ t < T, ∀ U : Finset ι, MeasurableSet (act t ⁻¹' {U}))
    (hact_unif : ∀ t < T, ∀ U ∈ (Finset.univ : Finset ι).powersetCard s,
      μ.real (act t ⁻¹' {U}) = (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹)
    (hℱ𝒢 : ∀ t < T, ∀ i, ∀ k < K, ℱ t ≤ 𝒢 t i k) (h𝒢ℋ : ∀ t < T, ∀ i, ∀ k < K, 𝒢 t i k ≤ ℋ t)
    (hℋ : ∀ t < T, ℋ t ≤ m0)
    (hind : ∀ t < T,
      Indep (MeasurableSpace.comap (act t) (⊤ : MeasurableSpace (Finset ι))) (ℋ t) μ)
    (hx_meas : ∀ t ≤ T, AEStronglyMeasurable[ℱ t] (x t) μ)
    (hxLoc_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[𝒢 t i k] (fun ω ↦ xLoc t ω i k) μ)
    (hη_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[𝒢 t i k] (fun ω ↦ η t ω i k) μ)
    (hgStoc_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[ℋ t] (fun ω ↦ gStoc t ω i k) μ)
    (hunbiased : ∀ t < T, ∀ i, ∀ k < K,
      μ[fun ω ↦ gStoc t ω i k | 𝒢 t i k] =ᵐ[μ] fun ω ↦ g i (xLoc t ω i k))
    (hvar : ∀ t < T, ∀ i, ∀ k < K,
      (b : ℝ) * ∫ ω, ‖gStoc t ω i k - g i (xLoc t ω i k)‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hx_int : ∀ t ≤ T, Integrable (fun ω ↦ avgObj f (x t ω)) μ)
    (hgStoc_sq_int : ∀ t < T, ∀ i, ∀ k < K, Integrable (fun ω ↦ ‖gStoc t ω i k‖ ^ 2) μ)
    {Dmin ηmax : ℝ} (hDmin_pos : 0 < Dmin)
    (hDmin_le : ∀ t < T, ∀ ω, Dmin ≤ avgClientSteps (η t ω) K)
    (hη_nn : ∀ t < T, ∀ ω i, ∀ k ∈ Finset.range K, 0 ≤ η t ω i k)
    (hη_le : ∀ t < T, ∀ ω i, ∀ k ∈ Finset.range K, η t ω i k ≤ ηmax)
    (hsmall : 2 * Ltilde * (1 + ρ) * (K : ℝ) ^ 2 * ηmax ^ 2 ≤ Dmin * ((1 - Real.sqrt ρ) / 4)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖avgGrad g (x t ω)‖ ^ 2 ∂μ ≤
      (4 / (1 - Real.sqrt ρ)) * ((avgObj f x₀ - fStar) / ((T : ℝ) * Dmin) +
        2 * Ltilde * (K : ℝ) ^ 2 * ηmax ^ 2 * (σ ^ 2 / (b : ℝ)) / Dmin +
        (1 - Real.sqrt ρ)⁻¹ * Ltilde ^ 2 * (K : ℝ) ^ 3 * ηmax ^ 3 *
          (σ ^ 2 / (b : ℝ) + G ^ 2) / Dmin +
        4 * Ltilde ^ 3 * (K : ℝ) ^ 4 * ηmax ^ 4 * (σ ^ 2 / (b : ℝ) + G ^ 2) / Dmin) :=
  nonconvex_convergence_stochastic_on ℱ 𝒢 ℋ convex_univ
    (fun i ↦ PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.mpr (hsmooth i))
    (fun i ↦ (hsmooth i).continuous_grad) hbdd hhet hρ0 hρ1 (fun y _ ↦ hlow y) hb hs0 hsc hT hK hx₀
    (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ _ _ ↦ Set.mem_univ _) hxLoc_init hxLoc_step hx_step
    hact_mem hact_meas hact_unif hℱ𝒢 h𝒢ℋ hℋ hind hx_meas hxLoc_meas hη_meas hgStoc_meas hunbiased
    hvar hx_int hgStoc_sq_int hDmin_pos hDmin_le hη_nn hη_le hsmall

/-- Explicit convergence rate specialization of `nonconvex_convergence_stochastic` for
`γ = c₀ / (K * √T)` and `Dmin = c₂ * K * γ` when `T` is sufficiently large. -/
theorem nonconvex_convergence_stochastic_rate [Nonempty ι] (ℱ : Filtration ℕ m0)
    (𝒢 : ℕ → ι → ℕ → MeasurableSpace Ω) (ℋ : ℕ → MeasurableSpace Ω) {f : ι → E → ℝ}
    {g : ι → E → E} {Ltilde G ρ fStar σ c₀ c₂ c₃ : ℝ} {b s T K : ℕ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad Ltilde (f i) (g i)) (hbdd : HasBoundedGrad G g)
    (hhet : HasBoundedHeterogeneity ρ g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlow : ∀ y, fStar ≤ avgObj f y) (hb : 0 < b) (hs0 : 0 < s) (hsc : s ≤ Fintype.card ι)
    (hT : 0 < T) (hK : 0 < K) (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) {x : ℕ → Ω → E}
    {act : ℕ → Ω → Finset ι} {xLoc gStoc : ℕ → Ω → ι → ℕ → E} {η : ℕ → Ω → ι → ℕ → ℝ} {x₀ : E}
    (hx₀ : x 0 = fun _ ↦ x₀) (hxLoc_init : ∀ t < T, ∀ ω i, xLoc t ω i 0 = x t ω)
    (hxLoc_step : ∀ t < T, ∀ ω i, ∀ k < K,
      xLoc t ω i (k + 1) = xLoc t ω i k - η t ω i k • gStoc t ω i k)
    (hx_step : ∀ t < T, ∀ ω, x (t + 1) ω = ((act t ω).card : ℝ)⁻¹ • ∑ i ∈ act t ω, xLoc t ω i K)
    (hact_mem : ∀ t < T, ∀ ω, act t ω ∈ (Finset.univ : Finset ι).powersetCard s)
    (hact_meas : ∀ t < T, ∀ U : Finset ι, MeasurableSet (act t ⁻¹' {U}))
    (hact_unif : ∀ t < T, ∀ U ∈ (Finset.univ : Finset ι).powersetCard s,
      μ.real (act t ⁻¹' {U}) = (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹)
    (hℱ𝒢 : ∀ t < T, ∀ i, ∀ k < K, ℱ t ≤ 𝒢 t i k) (h𝒢ℋ : ∀ t < T, ∀ i, ∀ k < K, 𝒢 t i k ≤ ℋ t)
    (hℋ : ∀ t < T, ℋ t ≤ m0)
    (hind : ∀ t < T,
      Indep (MeasurableSpace.comap (act t) (⊤ : MeasurableSpace (Finset ι))) (ℋ t) μ)
    (hx_meas : ∀ t ≤ T, AEStronglyMeasurable[ℱ t] (x t) μ)
    (hxLoc_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[𝒢 t i k] (fun ω ↦ xLoc t ω i k) μ)
    (hη_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[𝒢 t i k] (fun ω ↦ η t ω i k) μ)
    (hgStoc_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[ℋ t] (fun ω ↦ gStoc t ω i k) μ)
    (hunbiased : ∀ t < T, ∀ i, ∀ k < K,
      μ[fun ω ↦ gStoc t ω i k | 𝒢 t i k] =ᵐ[μ] fun ω ↦ g i (xLoc t ω i k))
    (hvar : ∀ t < T, ∀ i, ∀ k < K,
      (b : ℝ) * ∫ ω, ‖gStoc t ω i k - g i (xLoc t ω i k)‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hx_int : ∀ t ≤ T, Integrable (fun ω ↦ avgObj f (x t ω)) μ)
    (hgStoc_sq_int : ∀ t < T, ∀ i, ∀ k < K, Integrable (fun ω ↦ ‖gStoc t ω i k‖ ^ 2) μ)
    (hDmin_le : ∀ t < T, ∀ ω,
      c₂ * (K : ℝ) * (c₀ / ((K : ℝ) * Real.sqrt T)) ≤ avgClientSteps (η t ω) K)
    (hη_nn : ∀ t < T, ∀ ω i, ∀ k ∈ Finset.range K, 0 ≤ η t ω i k)
    (hη_le : ∀ t < T, ∀ ω i, ∀ k ∈ Finset.range K,
      η t ω i k ≤ c₃ * (c₀ / ((K : ℝ) * Real.sqrt T)))
    (hT_large : 8 * Ltilde * (1 + ρ) * c₃ ^ 2 * c₀ ≤ c₂ * (1 - Real.sqrt ρ) * Real.sqrt T) :
    let Ψ₁ := max (σ ^ 2 / (b : ℝ)) (avgObj f x₀ - fStar); let Ψ₂ := σ ^ 2 / (b : ℝ) + G ^ 2
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖avgGrad g (x t ω)‖ ^ 2 ∂μ ≤
      (4 / (1 - Real.sqrt ρ) * ((c₂ * c₀)⁻¹ + 2 * Ltilde * c₃ ^ 2 * c₀ / c₂)) *
          (Ψ₁ / Real.sqrt T) +
        (4 * c₃ ^ 3 * c₀ ^ 2 / (c₂ * (1 - Real.sqrt ρ) ^ 2)) * (Ltilde ^ 2 * Ψ₂ / T) +
        (16 * c₃ ^ 4 * c₀ ^ 3 / (c₂ * (1 - Real.sqrt ρ))) *
          (Ltilde ^ 3 * Ψ₂ / Real.sqrt ((T : ℝ) ^ 3)) := by
  have hc : 0 < 1 - Real.sqrt ρ := sub_pos.mpr (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hρ0 hρ1)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsqrtT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hL_nn : 0 ≤ Ltilde := (hsmooth (Classical.arbitrary ι)).nonneg
  let γ := c₀ / ((K : ℝ) * Real.sqrt T); let Dmin := c₂ * (K : ℝ) * γ; let ηmax := c₃ * γ
  have hsmall :
      2 * Ltilde * (1 + ρ) * (K : ℝ) ^ 2 * ηmax ^ 2 ≤ Dmin * ((1 - Real.sqrt ρ) / 4) := by
    rw [show 2 * Ltilde * (1 + ρ) * (K : ℝ) ^ 2 * ηmax ^ 2 =
        (8 * Ltilde * (1 + ρ) * c₃ ^ 2 * c₀) * (c₀ / (4 * (T : ℝ))) by
        simp only [ηmax, γ]; field_simp [hKpos.ne', hsqrtT.ne']; rw [Real.sq_sqrt hTpos.le]; ring,
      show Dmin * ((1 - Real.sqrt ρ) / 4) =
        (c₂ * (1 - Real.sqrt ρ) * Real.sqrt T) * (c₀ / (4 * (T : ℝ))) by
        simp only [Dmin, γ]; field_simp [hKpos.ne', hsqrtT.ne']; rw [Real.sq_sqrt hTpos.le]]
    exact mul_le_mul_of_nonneg_right hT_large (by positivity)
  have hbase := nonconvex_convergence_stochastic ℱ 𝒢 ℋ hsmooth hbdd hhet hρ0 hρ1 hlow hb hs0 hsc
    hT hK hx₀ hxLoc_init hxLoc_step hx_step hact_mem hact_meas hact_unif hℱ𝒢 h𝒢ℋ hℋ hind hx_meas
    hxLoc_meas hη_meas hgStoc_meas hunbiased hvar hx_int hgStoc_sq_int (by positivity : 0 < Dmin)
    hDmin_le hη_nn hη_le hsmall
  have hT3 : Real.sqrt ((T : ℝ) ^ 3) = (T : ℝ) * Real.sqrt T := by
    rw [show (T : ℝ) ^ 3 = (T : ℝ) ^ 2 * T from by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hTpos.le]
  let Ψ₁ := max (σ ^ 2 / (b : ℝ)) (avgObj f x₀ - fStar); let Ψ₂ := σ ^ 2 / (b : ℝ) + G ^ 2
  have h1 : (avgObj f x₀ - fStar) / ((T : ℝ) * Dmin) ≤ (c₂ * c₀)⁻¹ * (Ψ₁ / Real.sqrt T) :=
    (by simp only [Dmin, γ]; field_simp [hKpos.ne', hsqrtT.ne', hc₂.ne', hc₀.ne']
        rw [Real.sq_sqrt hTpos.le] : (avgObj f x₀ - fStar) / ((T : ℝ) * Dmin) =
          (c₂ * c₀)⁻¹ * ((avgObj f x₀ - fStar) / Real.sqrt T)).trans_le
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_right _ _) hsqrtT.le)
        (by positivity))
  have h2 : 2 * Ltilde * (K : ℝ) ^ 2 * ηmax ^ 2 * (σ ^ 2 / (b : ℝ)) / Dmin ≤
      (2 * Ltilde * c₃ ^ 2 * c₀ / c₂) * (Ψ₁ / Real.sqrt T) :=
    (by simp only [Dmin, ηmax, γ]; field_simp [hKpos.ne', hsqrtT.ne', hc₂.ne', hc₀.ne'] :
      2 * Ltilde * (K : ℝ) ^ 2 * ηmax ^ 2 * (σ ^ 2 / (b : ℝ)) / Dmin =
        (2 * Ltilde * c₃ ^ 2 * c₀ / c₂) * ((σ ^ 2 / (b : ℝ)) / Real.sqrt T)).trans_le
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_left _ _) hsqrtT.le)
        (by positivity))
  have h3 : (1 - Real.sqrt ρ)⁻¹ * Ltilde ^ 2 * (K : ℝ) ^ 3 * ηmax ^ 3 * Ψ₂ / Dmin =
      (c₃ ^ 3 * c₀ ^ 2 / (c₂ * (1 - Real.sqrt ρ))) * (Ltilde ^ 2 * Ψ₂ / T) := by
    simp only [Dmin, ηmax, γ]; field_simp [hKpos.ne', hsqrtT.ne', hc₂.ne', hc₀.ne', hc.ne']
    rw [Real.sq_sqrt hTpos.le]; ring
  have h4 : 4 * Ltilde ^ 3 * (K : ℝ) ^ 4 * ηmax ^ 4 * Ψ₂ / Dmin =
      (4 * c₃ ^ 4 * c₀ ^ 3 / c₂) * (Ltilde ^ 3 * Ψ₂ / Real.sqrt ((T : ℝ) ^ 3)) := by
    rw [hT3]; simp only [Dmin, ηmax, γ]; field_simp [hKpos.ne', hsqrtT.ne', hc₂.ne', hc₀.ne']
    rw [pow_succ, Real.sq_sqrt hTpos.le]; ring
  exact hbase.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h1 h2)
    (le_of_eq h3)) (le_of_eq h4)) (by positivity)).trans_eq
      (by dsimp only [Ψ₁, Ψ₂]; field_simp [hc.ne']; ring))

private lemma measurable_deltaAdaptiveStepAux {α : Type*} [MeasurableSpace α] (γ : ℝ)
    {η' θ' ndx' ndg' : α → ℝ} (hηm : Measurable η') (hθm : Measurable θ')
    (hdxm : Measurable ndx') (hdgm : Measurable ndg') :
    Measurable (fun ω ↦ if ndg' ω = 0 then Real.sqrt (1 + θ' ω) * η' ω
      else min (γ * ndx' ω / (2 * ndg' ω)) (Real.sqrt (1 + θ' ω) * η' ω)) := by
  have hgrow : Measurable (fun ω ↦ Real.sqrt (1 + θ' ω) * η' ω) :=
    ((measurable_const.add hθm).sqrt).mul hηm
  exact Measurable.ite (hdgm (measurableSet_singleton 0)) hgrow
    (((measurable_const.mul hdxm).div (measurable_const.mul hdgm)).min hgrow)

private lemma measurable_deltaRatioAux {α : Type*} [MeasurableSpace α] {ηPrev ηNext : α → ℝ}
    (h1 : Measurable ηPrev) (h2 : Measurable ηNext) :
    Measurable (fun ω ↦ if ηPrev ω = 0 then (0 : ℝ) else ηNext ω / ηPrev ω) :=
  Measurable.ite (h1 (measurableSet_singleton 0)) measurable_const (h2.div h1)

private lemma aestronglyMeasurable_deltaAdaptiveStep {α F : Type*} [NormedAddCommGroup F]
    {m : MeasurableSpace α} [MeasurableSpace α] {μ : Measure α} (γ : ℝ)
    {ηPrev θPrev : α → ℝ} {dx dg : α → F} (hη : AEStronglyMeasurable[m] ηPrev μ)
    (hθ : AEStronglyMeasurable[m] θPrev μ) (hdx : AEStronglyMeasurable[m] dx μ)
    (hdg : AEStronglyMeasurable[m] dg μ) :
    AEStronglyMeasurable[m]
      (fun ω ↦ deltaAdaptiveStep γ (ηPrev ω) (θPrev ω) (dx ω) (dg ω)) μ := by
  have hdxn : AEStronglyMeasurable[m] (fun ω ↦ ‖dx ω‖) μ :=
    continuous_norm.comp_aestronglyMeasurable hdx
  have hdgn : AEStronglyMeasurable[m] (fun ω ↦ ‖dg ω‖) μ :=
    continuous_norm.comp_aestronglyMeasurable hdg
  refine (@measurable_deltaAdaptiveStepAux α m γ _ _ _ _
    hη.stronglyMeasurable_mk.measurable hθ.stronglyMeasurable_mk.measurable
    hdxn.stronglyMeasurable_mk.measurable
    hdgn.stronglyMeasurable_mk.measurable).stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [hη.ae_eq_mk, hθ.ae_eq_mk, hdxn.ae_eq_mk, hdgn.ae_eq_mk] with
    ω h1 h2 h3 h4
  simp only [deltaAdaptiveStep_def, ← h1, ← h2, ← h3, ← h4]

private lemma aestronglyMeasurable_deltaLocal_all {α F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {𝒢i : ℕ → MeasurableSpace α} [MeasurableSpace α] {μ : Measure α} {K : ℕ}
    (γ η₀ θ₀ : ℝ) {gUpd gEval : α → ℕ → F} {x₀ : α → F}
    (hmono : ∀ k, k + 1 < K → 𝒢i k ≤ 𝒢i (k + 1)) (hx₀ : AEStronglyMeasurable[𝒢i 0] x₀ μ)
    (hgUpd : ∀ k, k + 1 < K → AEStronglyMeasurable[𝒢i (k + 1)] (fun ω ↦ gUpd ω k) μ)
    (hgEval : ∀ k < K, AEStronglyMeasurable[𝒢i k] (fun ω ↦ gEval ω k) μ) :
    ∀ k < K,
      AEStronglyMeasurable[𝒢i k] (fun ω ↦ deltaLocalPt γ η₀ θ₀ (gUpd ω) (gEval ω) (x₀ ω) k) μ ∧
      AEStronglyMeasurable[𝒢i k]
        (fun ω ↦ deltaLocalStepSize γ η₀ θ₀ (gUpd ω) (gEval ω) (x₀ ω) k) μ ∧
      AEStronglyMeasurable[𝒢i k]
        (fun ω ↦ deltaLocalRatio γ η₀ θ₀ (gUpd ω) (gEval ω) (x₀ ω) k) μ
  | 0, _ => by
    simp only [deltaLocalPt_zero, deltaLocalStepSize_zero, deltaLocalRatio_zero]
    exact ⟨hx₀, aestronglyMeasurable_const, aestronglyMeasurable_const⟩
  | k + 1, hk1 => by
    have hk : k < K := Nat.lt_of_succ_lt hk1
    have hle := hmono k hk1
    obtain ⟨hxk, hηk, hθk⟩ :=
      aestronglyMeasurable_deltaLocal_all γ η₀ θ₀ hmono hx₀ hgUpd hgEval k hk
    have hxk' := hxk.mono hle; have hηk' := hηk.mono hle; have hθk' := hθk.mono hle
    have hxk1 : AEStronglyMeasurable[𝒢i (k + 1)]
        (fun ω ↦ deltaLocalPt γ η₀ θ₀ (gUpd ω) (gEval ω) (x₀ ω) (k + 1)) μ := by
      simp_rw [deltaLocalPt_succ]; exact hxk'.sub (hηk'.smul (hgUpd k hk1))
    have hηk1 : AEStronglyMeasurable[𝒢i (k + 1)]
        (fun ω ↦ deltaLocalStepSize γ η₀ θ₀ (gUpd ω) (gEval ω) (x₀ ω) (k + 1)) μ := by
      simp_rw [deltaLocalStepSize_succ]
      exact aestronglyMeasurable_deltaAdaptiveStep γ hηk' hθk' (hxk1.sub hxk')
        ((hgEval (k + 1) hk1).sub ((hgEval k hk).mono hle))
    have hθk1 : AEStronglyMeasurable[𝒢i (k + 1)]
        (fun ω ↦ deltaLocalRatio γ η₀ θ₀ (gUpd ω) (gEval ω) (x₀ ω) (k + 1)) μ := by
      simp_rw [deltaLocalRatio_succ]
      refine (@measurable_deltaRatioAux α (𝒢i (k + 1)) _ _ hηk'.stronglyMeasurable_mk.measurable
        hηk1.stronglyMeasurable_mk.measurable).stronglyMeasurable.aestronglyMeasurable.congr ?_
      filter_upwards [hηk'.ae_eq_mk, hηk1.ae_eq_mk] with ω h1 h2
      simp only [← h1, ← h2]
    exact ⟨hxk1, hηk1, hθk1⟩

/-- Stochastic convergence rate specialized directly to the locality-adaptive inner loop
`deltaLocalPt` and `deltaLocalStepSize` with `γ = c₀ / (K * √T)` and `η₀ = c₁ * γ`, automatically
discharging inner-iterate recurrences, step-size nonnegativity, the `(max θ₀ 2) ^ K * c₁ * γ`
upper bound (`deltaLocalStepSize_le`), the `c₁ * γ` step-sum lower bound
(`le_avgClientSteps_of_zero_le`), and inner-filtration measurability. -/
theorem nonconvex_convergence_stochastic_deltaLocal [Nonempty ι] (ℱ : Filtration ℕ m0)
    (𝒢 : ℕ → ι → ℕ → MeasurableSpace Ω) (ℋ : ℕ → MeasurableSpace Ω) {f : ι → E → ℝ}
    {g : ι → E → E} {Ltilde G ρ fStar σ c₀ c₁ θ₀ : ℝ} {b s T K : ℕ}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad Ltilde (f i) (g i)) (hbdd : HasBoundedGrad G g)
    (hhet : HasBoundedHeterogeneity ρ g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlow : ∀ y, fStar ≤ avgObj f y) (hb : 0 < b) (hs0 : 0 < s) (hsc : s ≤ Fintype.card ι)
    (hT : 0 < T) (hK : 0 < K) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hθ₀ : 0 ≤ θ₀)
    {x : ℕ → Ω → E} {act : ℕ → Ω → Finset ι} {gUpd gEval : ℕ → Ω → ι → ℕ → E} {x₀ : E}
    (hx₀ : x 0 = fun _ ↦ x₀)
    (hx_step : ∀ t < T, ∀ ω, x (t + 1) ω = ((act t ω).card : ℝ)⁻¹ • ∑ i ∈ act t ω,
      deltaLocalPt (c₀ / ((K : ℝ) * Real.sqrt T)) (c₁ * (c₀ / ((K : ℝ) * Real.sqrt T))) θ₀
        (gUpd t ω i) (gEval t ω i) (x t ω) K)
    (hact_mem : ∀ t < T, ∀ ω, act t ω ∈ (Finset.univ : Finset ι).powersetCard s)
    (hact_meas : ∀ t < T, ∀ U : Finset ι, MeasurableSet (act t ⁻¹' {U}))
    (hact_unif : ∀ t < T, ∀ U ∈ (Finset.univ : Finset ι).powersetCard s,
      μ.real (act t ⁻¹' {U}) = (((Finset.univ : Finset ι).powersetCard s).card : ℝ)⁻¹)
    (hℱ𝒢 : ∀ t < T, ∀ i, ∀ k < K, ℱ t ≤ 𝒢 t i k)
    (h𝒢_mono : ∀ t < T, ∀ i, ∀ k, k + 1 < K → 𝒢 t i k ≤ 𝒢 t i (k + 1))
    (h𝒢ℋ : ∀ t < T, ∀ i, ∀ k < K, 𝒢 t i k ≤ ℋ t) (hℋ : ∀ t < T, ℋ t ≤ m0)
    (hind : ∀ t < T,
      Indep (MeasurableSpace.comap (act t) (⊤ : MeasurableSpace (Finset ι))) (ℋ t) μ)
    (hx_meas : ∀ t ≤ T, AEStronglyMeasurable[ℱ t] (x t) μ)
    (hgUpd_step_meas : ∀ t < T, ∀ i, ∀ k, k + 1 < K →
      AEStronglyMeasurable[𝒢 t i (k + 1)] (fun ω ↦ gUpd t ω i k) μ)
    (hgEval_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[𝒢 t i k] (fun ω ↦ gEval t ω i k) μ)
    (hgUpd_meas : ∀ t < T, ∀ i, ∀ k < K, AEStronglyMeasurable[ℋ t] (fun ω ↦ gUpd t ω i k) μ)
    (hunbiased : ∀ t < T, ∀ i, ∀ k < K, μ[fun ω ↦ gUpd t ω i k | 𝒢 t i k] =ᵐ[μ] fun ω ↦
      g i (deltaLocalPt (c₀ / ((K : ℝ) * Real.sqrt T)) (c₁ * (c₀ / ((K : ℝ) * Real.sqrt T))) θ₀
        (gUpd t ω i) (gEval t ω i) (x t ω) k))
    (hvar : ∀ t < T, ∀ i, ∀ k < K, (b : ℝ) * ∫ ω,
      ‖gUpd t ω i k - g i (deltaLocalPt (c₀ / ((K : ℝ) * Real.sqrt T))
        (c₁ * (c₀ / ((K : ℝ) * Real.sqrt T))) θ₀ (gUpd t ω i) (gEval t ω i) (x t ω) k)‖ ^ 2 ∂μ ≤
        σ ^ 2)
    (hx_int : ∀ t ≤ T, Integrable (fun ω ↦ avgObj f (x t ω)) μ)
    (hgUpd_sq_int : ∀ t < T, ∀ i, ∀ k < K, Integrable (fun ω ↦ ‖gUpd t ω i k‖ ^ 2) μ)
    (hT_large : 8 * Ltilde * (1 + ρ) * ((max θ₀ 2) ^ K * c₁) ^ 2 * c₀ ≤
      (c₁ / (K : ℝ)) * (1 - Real.sqrt ρ) * Real.sqrt T) :
    let c₂ := c₁ / (K : ℝ); let c₃ := (max θ₀ 2) ^ K * c₁
    let Ψ₁ := max (σ ^ 2 / (b : ℝ)) (avgObj f x₀ - fStar); let Ψ₂ := σ ^ 2 / (b : ℝ) + G ^ 2
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖avgGrad g (x t ω)‖ ^ 2 ∂μ ≤
      (4 / (1 - Real.sqrt ρ) * ((c₂ * c₀)⁻¹ + 2 * Ltilde * c₃ ^ 2 * c₀ / c₂)) *
          (Ψ₁ / Real.sqrt T) +
        (4 * c₃ ^ 3 * c₀ ^ 2 / (c₂ * (1 - Real.sqrt ρ) ^ 2)) * (Ltilde ^ 2 * Ψ₂ / T) +
        (16 * c₃ ^ 4 * c₀ ^ 3 / (c₂ * (1 - Real.sqrt ρ))) *
          (Ltilde ^ 3 * Ψ₂ / Real.sqrt ((T : ℝ) ^ 3)) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let γ := c₀ / ((K : ℝ) * Real.sqrt T); let η₀ := c₁ * γ
  have hγ_nn : 0 ≤ γ := by positivity
  have hη₀_nn : 0 ≤ η₀ := by positivity
  have hmeas : ∀ t < T, ∀ i, ∀ k < K,
      AEStronglyMeasurable[𝒢 t i k]
        (fun ω ↦ deltaLocalPt γ η₀ θ₀ (gUpd t ω i) (gEval t ω i) (x t ω) k) μ ∧
      AEStronglyMeasurable[𝒢 t i k]
        (fun ω ↦ deltaLocalStepSize γ η₀ θ₀ (gUpd t ω i) (gEval t ω i) (x t ω) k) μ ∧
      AEStronglyMeasurable[𝒢 t i k]
        (fun ω ↦ deltaLocalRatio γ η₀ θ₀ (gUpd t ω i) (gEval t ω i) (x t ω) k) μ :=
    fun t ht i ↦ aestronglyMeasurable_deltaLocal_all γ η₀ θ₀ (h𝒢_mono t ht i)
      ((hx_meas t ht.le).mono (hℱ𝒢 t ht i 0 hK)) (hgUpd_step_meas t ht i) (hgEval_meas t ht i)
  exact nonconvex_convergence_stochastic_rate ℱ 𝒢 ℋ (c₃ := (max θ₀ 2) ^ K * c₁) hsmooth hbdd hhet
    hρ0 hρ1 hlow hb hs0 hsc hT hK hc₀ (div_pos hc₁ hKpos)
    (xLoc := fun t ω i k ↦ deltaLocalPt γ η₀ θ₀ (gUpd t ω i) (gEval t ω i) (x t ω) k)
    (gStoc := gUpd)
    (η := fun t ω i k ↦ deltaLocalStepSize γ η₀ θ₀ (gUpd t ω i) (gEval t ω i) (x t ω) k)
    hx₀ (fun _ _ _ _ ↦ deltaLocalPt_zero _ _ _ _ _ _)
    (fun _ _ _ _ _ _ ↦ deltaLocalPt_succ _ _ _ _ _ _ _) hx_step hact_mem hact_meas hact_unif hℱ𝒢
    h𝒢ℋ hℋ hind hx_meas (fun t ht i k hk ↦ (hmeas t ht i k hk).1)
    (fun t ht i k hk ↦ (hmeas t ht i k hk).2.1) hgUpd_meas hunbiased hvar hx_int hgUpd_sq_int
    (fun t _ ω ↦ (by dsimp only [η₀, γ]; field_simp [hKpos.ne'] :
        (c₁ / (K : ℝ)) * (K : ℝ) * (c₀ / ((K : ℝ) * Real.sqrt T)) = η₀).trans_le
      (le_avgClientSteps_of_zero_le hK (fun i ↦ by rw [deltaLocalStepSize_zero])
        fun i k _ ↦
          (deltaLocalStepSize_nonneg hγ_nn hη₀_nn hθ₀ (gUpd t ω i) (gEval t ω i) (x t ω) k).1))
    (fun t _ ω i k _ ↦
      (deltaLocalStepSize_nonneg hγ_nn hη₀_nn hθ₀ (gUpd t ω i) (gEval t ω i) (x t ω) k).1)
    (fun t _ ω i k hk ↦ (deltaLocalStepSize_le hγ_nn hη₀_nn hθ₀
        (gUpd t ω i) (gEval t ω i) (x t ω) k).trans
      ((mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_trans one_le_two (le_max_right θ₀ 2)) (Finset.mem_range.mp hk).le)
        hη₀_nn).trans_eq (by dsimp only [η₀, γ]; ring)))
    hT_large

end StochasticConvergence

/-! ### Deterministic local-smoothness nonconvex convergence -/

section DeterministicConvergence

/-- Deterministic full-participation outer round sequence using `detDeltaPt`. -/
def detDeltaRoundSeq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (γ η₀ θ₀ : ℝ) (g : ι → E → E) (x₀ : E) (K : ℕ) : ℕ → E
  | 0 => x₀
  | t + 1 => (Fintype.card ι : ℝ)⁻¹ •
      ∑ i : ι, detDeltaPt γ η₀ θ₀ (g i) (detDeltaRoundSeq γ η₀ θ₀ g x₀ K t) K

/-- Initial iterate of `detDeltaRoundSeq`. -/
@[simp]
theorem detDeltaRoundSeq_zero {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (γ η₀ θ₀ : ℝ) (g : ι → E → E) (x₀ : E) (K : ℕ) : detDeltaRoundSeq γ η₀ θ₀ g x₀ K 0 = x₀ := by
  simp only [detDeltaRoundSeq]

/-- Outer update step of `detDeltaRoundSeq`. -/
@[simp]
theorem detDeltaRoundSeq_succ {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (γ η₀ θ₀ : ℝ) (g : ι → E → E) (x₀ : E) (K t : ℕ) :
    detDeltaRoundSeq γ η₀ θ₀ g x₀ K (t + 1) = (Fintype.card ι : ℝ)⁻¹ •
      ∑ i : ι, detDeltaPt γ η₀ θ₀ (g i) (detDeltaRoundSeq γ η₀ θ₀ g x₀ K t) K := by
  simp only [detDeltaRoundSeq]

/-- Deterministic local-smoothness convergence theorem without global Lipschitz gradient
assumptions: proves both the existence of a uniform local smoothness constant `Ltilde > 0` on the
convex hull of all visited iterates (`exists_isLipschitzGradOn_convexHull`) and, universally for
every positive local smoothness constant `Ltilde` on that convex hull, the explicit
`O(Ψ₁ / √T) + O(Ltilde^2 Ψ₂ / T) + O(Ltilde^3 Ψ₂ / √(T^3))` stationarity bound. -/
theorem nonconvex_convergence_deterministic {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : ι → E → ℝ}
    {g : ι → E → E} {G ρ fStar c₀ c₁ θ₀ : ℝ} {T K : ℕ} (hlip : ∀ i, LocallyLipschitz (g i))
    (hfderiv : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (g i y)) y) (hbdd : HasBoundedGrad G g)
    (hhet : HasBoundedHeterogeneity ρ g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlow : ∀ y, fStar ≤ avgObj f y) (hT : 0 < T) (hK : 0 < K) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hθ₀ : 0 ≤ θ₀) (x₀ : E) :
    let γ := c₀ / ((K : ℝ) * Real.sqrt T); let η₀ := c₁ * γ
    let x := detDeltaRoundSeq γ η₀ θ₀ g x₀ K
    let visited : Set E := (x '' (Finset.range (T + 1) : Set ℕ)) ∪
      {y : E | ∃ t < T, ∃ i : ι, ∃ k ≤ K, y = detDeltaPt γ η₀ θ₀ (g i) (x t) k}
    (∃ Ltilde : ℝ, 0 < Ltilde ∧
      ∀ i, PaperLib.Optimization.IsLipschitzGradOn Ltilde (f i) (g i) (convexHull ℝ visited)) ∧
    (∀ {Ltilde : ℝ}, 0 < Ltilde →
      (∀ i, PaperLib.Optimization.IsLipschitzGradOn Ltilde (f i) (g i) (convexHull ℝ visited)) →
      let c_u := (max θ₀ 2) ^ K * c₁; let c_min := min c₁ (1 / (2 * Ltilde))
      let Ψ₁ := avgObj f x₀ - fStar; let Ψ₂ := G ^ 2
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖avgGrad g (x t)‖ ^ 2 ≤
        (4 / (c_min * c₀ * (1 - Real.sqrt ρ))) * (Ψ₁ / Real.sqrt T) +
          max (4 * c_u ^ 3 * c₀ ^ 2 / (c_min * (1 - Real.sqrt ρ) ^ 2))
            ((8 * (1 + ρ) * c_u ^ 2 * c₀ / (c_min * (1 - Real.sqrt ρ))) ^ 2) *
            (Ltilde ^ 2 * Ψ₂ / T) +
          (16 * c_u ^ 4 * c₀ ^ 3 / (c_min * (1 - Real.sqrt ρ))) *
            (Ltilde ^ 3 * Ψ₂ / Real.sqrt ((T : ℝ) ^ 3))) := by
  classical
  let γ := c₀ / ((K : ℝ) * Real.sqrt T); let η₀ := c₁ * γ
  let x := detDeltaRoundSeq γ η₀ θ₀ g x₀ K
  let visitedFin : Finset E := ((Finset.range (T + 1)).image x) ∪
    (((Finset.range T) ×ˢ (Finset.univ : Finset ι) ×ˢ (Finset.range (K + 1))).image
      fun q ↦ detDeltaPt γ η₀ θ₀ (g q.2.1) (x q.1) q.2.2)
  let visited : Set E := (x '' (Finset.range (T + 1) : Set ℕ)) ∪
    {y : E | ∃ t < T, ∃ i : ι, ∃ k ≤ K, y = detDeltaPt γ η₀ θ₀ (g i) (x t) k}
  have hvis_eq : visited = (visitedFin : Set E) := by
    ext y
    simp only [visited, visitedFin, Finset.coe_union, Finset.coe_image, Finset.coe_range,
      Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, true_and]
    exact ⟨by rintro (⟨t, ht, rfl⟩ | ⟨t, ht, i, k, hk, rfl⟩); · exact Or.inl ⟨t, ht, rfl⟩
              · exact Or.inr ⟨(t, i, k), ⟨ht, Nat.lt_succ_of_le hk⟩, rfl⟩,
      by rintro (⟨t, ht, rfl⟩ | ⟨⟨t, i, k⟩, ⟨ht, hk⟩, rfl⟩); · exact Or.inl ⟨t, ht, rfl⟩
         · exact Or.inr ⟨t, ht, i, k, Nat.lt_succ_iff.mp hk, rfl⟩⟩
  let S : Set E := convexHull ℝ visited; have hS : Convex ℝ S := convex_convexHull ℝ visited
  have hvis_fin : visited.Finite := by rw [hvis_eq]; exact visitedFin.finite_toSet
  choose L _ hLs using fun i ↦
    exists_isLipschitzGradOn_convexHull hvis_fin (hlip i) fun y _ ↦ hfderiv i y
  let Ltilde0 := max 1 (Finset.univ.sup' Finset.univ_nonempty L)
  have hLtilde0_pos : 0 < Ltilde0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSmooth0 : ∀ i, PaperLib.Optimization.IsLipschitzGradOn Ltilde0 (f i) (g i) S := fun i ↦
    (hLs i).mono (le_trans (Finset.le_sup' L (Finset.mem_univ i)) (le_max_right _ _))
  refine ⟨⟨Ltilde0, hLtilde0_pos, hSmooth0⟩, fun {Ltilde} hLtilde_pos hSmooth ↦ ?_⟩
  have hc : 0 < 1 - Real.sqrt ρ := sub_pos.mpr (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hρ0 hρ1)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsqrtT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hγ_pos : 0 < γ := by positivity
  have hη₀_pos : 0 < η₀ := by positivity
  let c_u := (max θ₀ 2) ^ K * c₁; let c_min := min c₁ (1 / (2 * Ltilde))
  have hc_min_pos : 0 < c_min := lt_min hc₁ (by positivity)
  have hx_mem : ∀ t ≤ T, x t ∈ S := fun t ht ↦ subset_convexHull ℝ visited
    (Set.mem_union_left _
      ⟨t, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)), rfl⟩)
  have hxLoc_mem : ∀ t < T, ∀ i, ∀ k ≤ K, detDeltaPt γ η₀ θ₀ (g i) (x t) k ∈ S :=
    fun t ht i k hk ↦ subset_convexHull ℝ visited (Set.mem_union_right _ ⟨t, ht, i, k, hk, rfl⟩)
  let Dmin := (K : ℝ) * min η₀ (γ / (2 * Ltilde)); let ηmax := (max θ₀ 2) ^ K * η₀
  have hDmin_eq : Dmin = (K : ℝ) * γ * c_min := by
    rw [show Dmin = (K : ℝ) * min η₀ (γ / (2 * Ltilde)) from rfl,
      show min η₀ (γ / (2 * Ltilde)) = c_min * γ by
        simp only [η₀, c_min, one_div]; rw [div_eq_inv_mul]
        exact (min_mul_of_nonneg _ _ hγ_pos.le).symm]; ring
  have hηmax_eq : ηmax = c_u * γ := by simp only [ηmax, η₀, c_u]; ring
  have hDmin_pos : 0 < Dmin := by rw [hDmin_eq]; positivity
  have hT3 : Real.sqrt ((T : ℝ) ^ 3) = (T : ℝ) * Real.sqrt T := by
    rw [show (T : ℝ) ^ 3 = (T : ℝ) ^ 2 * T from by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hTpos.le]
  have hG_nn : 0 ≤ G :=
    (norm_nonneg _).trans ((hasBoundedGrad_iff G g).mp hbdd (Classical.arbitrary ι) x₀)
  have hΨ₁_nn : 0 ≤ avgObj f x₀ - fStar := sub_nonneg.mpr (hlow x₀)
  by_cases hsmall : 2 * Ltilde * (1 + ρ) * (K : ℝ) ^ 2 * ηmax ^ 2 ≤ Dmin * ((1 - Real.sqrt ρ) / 4)
  · let mUnit : MeasurableSpace Unit := ⊤; let μUnit : Measure Unit := Measure.dirac ()
    let ℱUnit : Filtration ℕ mUnit :=
      { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
    have hstoc := nonconvex_convergence_stochastic_on (μ := μUnit) ℱUnit (fun _ _ _ ↦ ⊤)
      (fun _ ↦ ⊤) hS hSmooth (fun i ↦ (hlip i).continuous) hbdd hhet hρ0 hρ1 (fun y _ ↦ hlow y)
      (by decide : 0 < 1) Fintype.card_pos le_rfl hT hK (x := fun t _ ↦ x t)
      (act := fun _ _ ↦ Finset.univ) (xLoc := fun t _ i k ↦ detDeltaPt γ η₀ θ₀ (g i) (x t) k)
      (gStoc := fun t _ i k ↦ g i (detDeltaPt γ η₀ θ₀ (g i) (x t) k))
      (η := fun t _ i k ↦ detDeltaStep γ η₀ θ₀ (g i) (x t) k) (σ := 0) (x₀ := x₀)
      (by ext _; simp [x]) (fun t ht _ ↦ hx_mem t ht)
      (fun t ht _ i k hk ↦ hxLoc_mem t ht i k (Finset.mem_range.mp hk).le)
      (fun t _ _ i ↦ detDeltaPt_zero _ _ _ _ _) (fun t _ _ i k _ ↦ detDeltaPt_succ _ _ _ _ _ _)
      (fun t _ _ ↦ by simp [x])
      (fun _ _ _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_univ⟩)
      (fun _ _ _ ↦ trivial)
      (fun _ _ U hU ↦ by
        have hP : ((Finset.univ : Finset ι).powersetCard (Fintype.card ι)).card = 1 := by
          rw [Finset.card_powersetCard, Finset.card_univ, Nat.choose_self]
        rw [Finset.eq_univ_of_card U (Finset.mem_powersetCard.mp hU).2]; simp [hP, μUnit])
      (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ by rw [MeasurableSpace.comap_const]; exact indep_bot_left _)
      (fun _ _ ↦ stronglyMeasurable_const.aestronglyMeasurable)
      (fun _ _ _ _ _ ↦ stronglyMeasurable_const.aestronglyMeasurable)
      (fun _ _ _ _ _ ↦ stronglyMeasurable_const.aestronglyMeasurable)
      (fun _ _ _ _ _ ↦ stronglyMeasurable_const.aestronglyMeasurable)
      (fun _ _ _ _ _ ↦ Filter.EventuallyEq.of_eq (condExp_const le_rfl _))
      (fun _ _ _ _ _ ↦ by simp) (fun _ _ ↦ integrable_const _)
      (fun _ _ _ _ _ ↦ integrable_const _) hDmin_pos
      (fun t ht _ ↦ (by ring : Dmin = min η₀ (γ / (2 * Ltilde)) * (K : ℝ)).trans_le
        (mul_le_avgClientSteps fun i k hk ↦ min_div_le_detDeltaStep_of_lipschitz hγ_pos.le
          hη₀_pos.le hθ₀ hLtilde_pos (g i) (x t) fun j hj ↦ (hSmooth i).lipschitz
            (hxLoc_mem t ht i (j + 1)
              (Nat.succ_le_of_lt (Nat.lt_trans hj (Finset.mem_range.mp hk))))
            (hxLoc_mem t ht i j (Nat.lt_trans hj (Finset.mem_range.mp hk)).le)))
      (fun t _ _ i k _ ↦ (detDeltaStep_nonneg hγ_pos.le hη₀_pos.le hθ₀ (g i) (x t) k).1)
      (fun t _ _ i k hk ↦ (detDeltaStep_le hγ_pos.le hη₀_pos.le hθ₀ (g i) (x t) k).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_trans one_le_two (le_max_right θ₀ 2))
          (Finset.mem_range.mp hk).le) hη₀_pos.le)) hsmall
    simp only [μUnit, integral_dirac, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add,
      mul_zero, add_zero] at hstoc
    refine hstoc.trans ?_
    rw [mul_add, mul_add,
      show (4 / (1 - Real.sqrt ρ)) * ((avgObj f x₀ - fStar) / ((T : ℝ) * Dmin)) =
        (4 / (c_min * c₀ * (1 - Real.sqrt ρ))) * ((avgObj f x₀ - fStar) / Real.sqrt T) by
        rw [hDmin_eq]; simp only [γ]
        field_simp [hKpos.ne', hsqrtT.ne', hc_min_pos.ne', hc₀.ne', hc.ne']
        rw [Real.sq_sqrt hTpos.le],
      show (4 / (1 - Real.sqrt ρ)) *
          ((1 - Real.sqrt ρ)⁻¹ * Ltilde ^ 2 * (K : ℝ) ^ 3 * ηmax ^ 3 * G ^ 2 / Dmin) =
        (4 * c_u ^ 3 * c₀ ^ 2 / (c_min * (1 - Real.sqrt ρ) ^ 2)) * (Ltilde ^ 2 * G ^ 2 / T) by
        rw [hDmin_eq, hηmax_eq]; simp only [γ]
        field_simp [hKpos.ne', hsqrtT.ne', hc_min_pos.ne', hc₀.ne', hc.ne']
        rw [Real.sq_sqrt hTpos.le]; ring,
      show (4 / (1 - Real.sqrt ρ)) *
          (4 * Ltilde ^ 3 * (K : ℝ) ^ 4 * ηmax ^ 4 * G ^ 2 / Dmin) =
        (16 * c_u ^ 4 * c₀ ^ 3 / (c_min * (1 - Real.sqrt ρ))) *
          (Ltilde ^ 3 * G ^ 2 / Real.sqrt ((T : ℝ) ^ 3)) by
        rw [hDmin_eq, hηmax_eq, hT3]; simp only [γ]
        field_simp [hKpos.ne', hsqrtT.ne', hc_min_pos.ne', hc₀.ne', hc.ne']
        rw [pow_succ, Real.sq_sqrt hTpos.le]; ring]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity))) le_rfl
  · push Not at hsmall
    have havg_le_G2 : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖avgGrad g (x t)‖ ^ 2 ≤ G ^ 2 :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_avgGrad_le_of_bounded hbdd (x t)) 2) (inv_nonneg.mpr hTpos.le)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hTpos.ne'])
    have h2 : c_min * (1 - Real.sqrt ρ) * Real.sqrt T < 8 * Ltilde * (1 + ρ) * c_u ^ 2 * c₀ := by
      rw [hDmin_eq, hηmax_eq,
        show (K : ℝ) * γ * c_min * ((1 - Real.sqrt ρ) / 4) =
          (c_min * (1 - Real.sqrt ρ) * Real.sqrt T) * (c₀ / (4 * (T : ℝ))) by
          simp only [γ]; field_simp [hKpos.ne', hsqrtT.ne']; rw [Real.sq_sqrt hTpos.le],
        show 2 * Ltilde * (1 + ρ) * (K : ℝ) ^ 2 * (c_u * γ) ^ 2 =
          (8 * Ltilde * (1 + ρ) * c_u ^ 2 * c₀) * (c₀ / (4 * (T : ℝ))) by
          simp only [γ]; field_simp [hKpos.ne', hsqrtT.ne']; rw [Real.sq_sqrt hTpos.le]; ring]
        at hsmall
      exact lt_of_mul_lt_mul_right hsmall (by positivity)
    have hratio : 1 ≤ (8 * (1 + ρ) * c_u ^ 2 * c₀ / (c_min * (1 - Real.sqrt ρ))) *
        (Ltilde / Real.sqrt T) := ((one_lt_div (by positivity)).mpr h2).le.trans_eq
      (by field_simp [hc_min_pos.ne', hc.ne', hsqrtT.ne'])
    have hsq : 1 ≤ ((8 * (1 + ρ) * c_u ^ 2 * c₀ / (c_min * (1 - Real.sqrt ρ))) ^ 2) *
        (Ltilde ^ 2 / T) := (one_le_pow₀ hratio (n := 2)).trans_eq
      (by rw [mul_pow, div_pow Ltilde, Real.sq_sqrt hTpos.le])
    have hG2_le : G ^ 2 ≤ ((8 * (1 + ρ) * c_u ^ 2 * c₀ / (c_min * (1 - Real.sqrt ρ))) ^ 2) *
        (Ltilde ^ 2 * G ^ 2 / T) := (by ring : G ^ 2 = 1 * G ^ 2).trans_le
      ((mul_le_mul_of_nonneg_right hsq (sq_nonneg G)).trans_eq (by ring))
    have ht1_nn : 0 ≤ (4 / (c_min * c₀ * (1 - Real.sqrt ρ))) *
        ((avgObj f x₀ - fStar) / Real.sqrt T) := by positivity
    have ht3_nn : 0 ≤ (16 * c_u ^ 4 * c₀ ^ 3 / (c_min * (1 - Real.sqrt ρ))) *
        (Ltilde ^ 3 * G ^ 2 / Real.sqrt ((T : ℝ) ^ 3)) := by positivity
    have hmid := mul_le_mul_of_nonneg_right (le_max_right (4 * c_u ^ 3 * c₀ ^ 2 /
      (c_min * (1 - Real.sqrt ρ) ^ 2)) ((8 * (1 + ρ) * c_u ^ 2 * c₀ /
        (c_min * (1 - Real.sqrt ρ))) ^ 2)) (by positivity : 0 ≤ Ltilde ^ 2 * G ^ 2 / T)
    linarith

end DeterministicConvergence

end Papers.arxiv_2306_11201
