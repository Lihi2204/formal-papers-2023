module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Kereta, B. Jin, "On the Convergence of
   Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces", arXiv:2302.05197
   (v1), https://arxiv.org/abs/2302.05197. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05197.ExactConvergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Regularisation Property of Banach Space SGD Under Noisy Data

This module formalizes Section 4 and Appendix Section A.2 of Z. Kereta and B. Jin, *On the
Convergence of Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces*
(`arXiv:2302.05197v1`):
- Single-step clean norm recursion (`norm_sgdStep_rpow_le`) and uniform pointwise boundedness of
  the noiseless iterates `x_k` along `ℱ_k` (`lem:uniform_bounded_on_filtration`),
- Coupled noise stability `lim_{δ → 0^+} 𝔼[B_p(x_k^δ, x_k)] = 0`, `𝔼[‖x_k^δ - x_k‖] → 0`,
  and `𝔼[‖J_p^X(x_k^δ) - J_p^X(x_k)‖] → 0` (`lem:coupled_noise_convergence`),
- Regularising property `lim_{δ → 0^+} 𝔼[B_p(x_{k(δ)}^δ, x†)] = 0` under a priori stopping
  rules `k(δ) → ∞` and `δ^p ∑_{ℓ=1}^{k(δ)} μ_ℓ → 0` (`thm:regularisation_property`),
- Constant, polynomial (`1 / p^* < β < 1`), and harmonic (`β = 1`) stopping-rule conditions
  (`SGD.tex:1008-1011`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2302_05197

section NoiseStabilityAndRegularisation

variable {N : ℕ} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedSpace.IsSmoothNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma integral_rpow_ge_of_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (prob : Measure Ω)
    [IsProbabilityMeasure prob] {f : Ω → ℝ} {α : ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f prob) (hf_pow_int : Integrable (fun ω ↦ f ω ^ α) prob)
    (hα : 1 ≤ α) :
    (∫ ω, f ω ∂prob) ^ α ≤ ∫ ω, f ω ^ α ∂prob :=
  (convexOn_rpow hα).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)) isClosed_Ici
    (Eventually.of_forall fun ω ↦ hf_nonneg ω) hf_int hf_pow_int

private lemma add_rpow_le {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 1 ≤ s) :
    (a + b) ^ s ≤ 2 ^ (s - 1) * (a ^ s + b ^ s) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hs

/-- **Single-step norm recursion for clean SGD iterates** (`lem:uniform_bounded_on_filtration`,
`SGD.tex:1346-1355`): for any exact solution `A_i xHat = y_i`, the `p`-th power of the iterate
norm satisfies the explicit convex recursion with convexity factors `2^{p^* - 1}` on `X^*` and
`2^{p - 1}` on `X`. -/
theorem norm_sgdStep_rpow_le [NeZero N] [UniformConvexSpace X]
    [NormedSpace.IsSmoothNorm (StrongDual ℝ X)] {p : ℝ} (hp : 1 < p)
    {J : Y → StrongDual ℝ Y} (hJ : ∀ w : Y, J w ∈ NormedSpace.dualitySetP p w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (xHat : X) (μ_val : ℝ) (i : Fin N)
    (hx : A i xHat = y i) (x : X) :
    ‖sgdStep p J A y μ_val i x‖ ^ p ≤
      2 ^ (Real.conjExponent p - 1) * ‖x‖ ^ p +
        2 ^ (Real.conjExponent p + p - 2) * |μ_val| ^ Real.conjExponent p *
          maxBlockNorm A ^ Real.conjExponent p * ‖A i‖ ^ p * (‖x‖ ^ p + ‖xHat‖ ^ p) := by
  set qStar : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate qStar := Real.HolderConjugate.conjExponent hp
  have hq1 : 1 < qStar := hpq.symm.lt
  have hexp : (p - 1) * qStar = p := by
    have hp0 : p ≠ 0 := by linarith
    have hq0 : qStar ≠ 0 := by linarith
    have hc := hpq.inv_add_inv_eq_one
    field_simp [hp0, hq0] at hc
    linarith
  set xNext : X := sgdStep p J A y μ_val i x
  set g : StrongDual ℝ X := stochGrad J A y i x
  have hnorm_p : ∀ u : X, ‖u‖ ^ p = ‖NormedSpace.dualityMapP p u‖ ^ qStar := fun u ↦ by
    rw [NormedSpace.norm_dualityMapP hp, ← Real.rpow_mul (norm_nonneg _), hexp]
  have hJ_next : NormedSpace.dualityMapP p xNext = NormedSpace.dualityMapP p x - μ_val • g :=
    dualityMapP_dualInvMap hp _
  have hstep1 : ‖xNext‖ ^ p ≤
      2 ^ (qStar - 1) * (‖x‖ ^ p + (|μ_val| * ‖g‖) ^ qStar) := by
    rw [hnorm_p xNext, hJ_next, hnorm_p x]
    have htri : ‖NormedSpace.dualityMapP p x - μ_val • g‖ ≤
        ‖NormedSpace.dualityMapP p x‖ + |μ_val| * ‖g‖ :=
      (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    exact (Real.rpow_le_rpow (norm_nonneg _) htri (by linarith : 0 ≤ qStar)).trans
      (add_rpow_le (norm_nonneg _) (by positivity) hq1.le)
  have hg_le : (|μ_val| * ‖g‖) ^ qStar ≤
      |μ_val| ^ qStar * maxBlockNorm A ^ qStar * ‖A i x - y i‖ ^ p := by
    have h1 := mul_le_mul_of_nonneg_left (norm_stochGrad_le hp hJ A y i x) (abs_nonneg μ_val)
    have hpow := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ qStar)
    rwa [Real.mul_rpow (abs_nonneg _) (mul_nonneg (maxBlockNorm_nonneg A) (by positivity)),
      Real.mul_rpow (maxBlockNorm_nonneg A) (by positivity),
      ← Real.rpow_mul (norm_nonneg _), hexp, ← mul_assoc] at hpow
  have hres_le : ‖A i x - y i‖ ^ p ≤ ‖A i‖ ^ p * (2 ^ (p - 1) * (‖x‖ ^ p + ‖xHat‖ ^ p)) := by
    have h1 : ‖A i x - y i‖ ≤ ‖A i‖ * (‖x‖ + ‖xHat‖) := by
      rw [← hx, ← map_sub]
      exact (A i).le_opNorm (x - xHat) |>.trans
        (mul_le_mul_of_nonneg_left (norm_sub_le x xHat) (norm_nonneg _))
    have hpow := Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith : 0 ≤ p)
    rw [Real.mul_rpow (norm_nonneg _) (by positivity)] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left
      (add_rpow_le (norm_nonneg _) (norm_nonneg _) hp.le) (by positivity))
  have h2pow : (2 : ℝ) ^ (qStar - 1) * 2 ^ (p - 1) = 2 ^ (qStar + p - 2) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have hcomb : 2 ^ (qStar - 1) * (|μ_val| * ‖g‖) ^ qStar ≤
      2 ^ (qStar + p - 2) * |μ_val| ^ qStar * maxBlockNorm A ^ qStar *
        ‖A i‖ ^ p * (‖x‖ ^ p + ‖xHat‖ ^ p) := by
    have hcoef_nn : 0 ≤ |μ_val| ^ qStar * maxBlockNorm A ^ qStar :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (maxBlockNorm_nonneg A) _)
    have hmul := hg_le.trans (mul_le_mul_of_nonneg_left hres_le hcoef_nn)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 2 ^ (qStar - 1))
    refine hmul2.trans_eq ?_
    calc
      2 ^ (qStar - 1) * (|μ_val| ^ qStar * maxBlockNorm A ^ qStar *
          (‖A i‖ ^ p * (2 ^ (p - 1) * (‖x‖ ^ p + ‖xHat‖ ^ p))))
        = (2 ^ (qStar - 1) * 2 ^ (p - 1)) * |μ_val| ^ qStar * maxBlockNorm A ^ qStar *
            ‖A i‖ ^ p * (‖x‖ ^ p + ‖xHat‖ ^ p) := by ring
      _ = 2 ^ (qStar + p - 2) * |μ_val| ^ qStar * maxBlockNorm A ^ qStar *
            ‖A i‖ ^ p * (‖x‖ ^ p + ‖xHat‖ ^ p) := by rw [h2pow]
  linarith

/-- **Uniform pointwise boundedness of clean iterates at fixed step `k`**
(`lem:uniform_bounded_on_filtration`): for every fixed `k : ℕ`, there exists `C_k > 0` such that
`‖x_k(ω)‖ ≤ C_k` for all `ω : Ω`. -/
theorem uniform_bounded_on_filtration [NeZero N] [UniformConvexSpace X]
    [NormedSpace.IsSmoothNorm (StrongDual ℝ X)] (p : ℝ) (J : Y → StrongDual ℝ Y)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (μ : ℕ → ℝ) (x₀ : X)
    {Ω : Type*} (idx : ℕ → Ω → Fin N) (k : ℕ) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ ω : Ω, ‖sgdIterates p J A y μ x₀ idx k ω‖ ≤ C_k := by
  set stepFn : ℕ → Fin N → X → X := fun m i x ↦ sgdStep p J A y (μ (m + 1)) i x
  obtain ⟨C_k, _, hC_k⟩ :=
    exists_norm_bound_pathPrefix idx k (fun σ ↦ pathEval stepFn x₀ k σ)
  refine ⟨max C_k 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ω ↦ ?_⟩
  rw [sgdIterates_eq_pathEval]
  exact (hC_k ω).trans (le_max_left _ _)

private lemma integrable_comp_pathPrefix {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ} [NeZero N]
    (ℱ : Filtration ℕ mΩ) (prob : Measure Ω) [IsProbabilityMeasure prob]
    (idx : ℕ → Ω → Fin N) (h_adap : ∀ k, Measurable[ℱ k] (idx k)) (k : ℕ)
    (φ : (Fin k → Fin N) → ℝ) :
    Integrable (fun ω ↦ φ (pathPrefix idx k ω)) prob := by
  obtain ⟨B, hB⟩ := exists_bound_pathPrefix idx k (fun σ ↦ ‖φ σ‖)
  exact Integrable.of_bound
    ((stronglyMeasurable_comp_pathPrefix idx k
      (fun m hm ↦ (h_adap m).mono (ℱ.mono hm) le_rfl) φ).mono (ℱ.le k)).aestronglyMeasurable
    B (Eventually.of_forall hB)

private lemma integral_finset_pathPrefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : ℕ} (ℱ : Filtration ℕ mΩ) (prob : Measure Ω) [IsProbabilityMeasure prob]
    (idx : ℕ → Ω → Fin N) (h_adap : ∀ k, Measurable[ℱ k] (idx k)) (k : ℕ)
    (g : (Fin k → Fin N) → ℝ) :
    ∫ ω, g (pathPrefix idx k ω) ∂prob =
      ∑ σ : Fin k → Fin N, (prob (pathPrefix idx k ⁻¹' {σ})).toReal * g σ := by
  have hfun : (fun ω ↦ g (pathPrefix idx k ω)) =
      fun ω ↦ ∑ σ : Fin k → Fin N, (pathPrefix idx k ⁻¹' {σ}).indicator (fun _ ↦ g σ) ω := by
    ext ω
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
    rw [Finset.sum_eq_single (pathPrefix idx k ω)]
    · simp
    · intro σ _ hσ
      simp [Ne.symm hσ]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hmeas_pre : ∀ σ : Fin k → Fin N, MeasurableSet (pathPrefix idx k ⁻¹' {σ}) := fun σ ↦
    ((measurable_pathPrefix idx k fun m hm ↦
      (h_adap m).mono ((ℱ.le k).trans' (ℱ.mono hm)) le_rfl)
        (measurableSet_singleton σ))
  have hint_term : ∀ σ ∈ (Finset.univ : Finset (Fin k → Fin N)),
      Integrable (fun ω ↦ (pathPrefix idx k ⁻¹' {σ}).indicator (fun _ ↦ g σ) ω) prob :=
    fun σ _ ↦ (integrable_const (g σ)).indicator (hmeas_pre σ)
  rw [hfun, integral_finsetSum _ hint_term]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_indicator_const _ (hmeas_pre σ), smul_eq_mul, Measure.real]

private lemma pathEval_noisy_tendsto [UniformConvexSpace X]
    [NormedSpace.IsSmoothNorm (StrongDual ℝ X)] [NormedSpace.IsUniformlySmooth X]
    [NormedSpace.IsUniformlySmooth Y]
    {p C G : ℝ} (hp : 1 < p) (hC : NormedSpace.IsPConvexWith X p C)
    (hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G)
    {J : Y → StrongDual ℝ Y} (hJ : ∀ w : Y, J w ∈ NormedSpace.dualitySetP p w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y) (yNoisy : ℝ → Fin N → Y)
    (hnoise : ∀ δ : ℝ, 0 < δ → ∀ i : Fin N, ‖yNoisy δ i - y i‖ ≤ δ)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k) (x₀ : X) :
    ∀ m : ℕ, ∀ σ : Fin m → Fin N,
      Tendsto
        (fun δ : ℝ ↦ pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ m σ)
        (𝓝[>] 0)
        (𝓝 (pathEval (fun j i x ↦ sgdStep p J A y (μ (j + 1)) i x) x₀ m σ)) := by
  have hp_pos : 0 < p := by linarith
  have hC_pos : 0 < C := And.left (NormedSpace.isPConvexWith_iff.mp hC)
  have hG_pos : 0 < G := hG.1
  set qStar : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate qStar := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < qStar := hpq.symm.pos
  have hJ_eq : J = NormedSpace.dualityMapP p := eq_dualityMapP_of_selection hp hJ
  have h_breg_to_norm : ∀ (u v : X), ‖u - v‖ ≤ (p / C * bregman p u v) ^ ((1 : ℝ) / p) := by
    intro u v
    have hlow := bregman_lower_bound hp hC u v
    rw [norm_sub_rev] at hlow
    have hpow_le : ‖u - v‖ ^ p ≤ p / C * bregman p u v := by
      have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ p / C)
      have hsimp : p / C * (C / p * ‖u - v‖ ^ p) = ‖u - v‖ ^ p := by field_simp
      linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hpow_le
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / p)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
  have h_step_breg : ∀ (m : ℕ) (j : Fin N) (u v : X) (y₁ y₂ : Fin N → Y),
      bregman p (sgdStep p J A y₁ (μ (m + 1)) j u) (sgdStep p J A y₂ (μ (m + 1)) j v) ≤
        G / qStar * (‖NormedSpace.dualityMapP p u - NormedSpace.dualityMapP p v‖ +
          μ (m + 1) * ‖stochGrad J A y₁ j u - stochGrad J A y₂ j v‖) ^ qStar := by
    intro m j u v y₁ y₂
    set uNext : X := sgdStep p J A y₁ (μ (m + 1)) j u
    set vNext : X := sgdStep p J A y₂ (μ (m + 1)) j v
    rw [← bregman_strongDual hpq uNext vNext]
    have hdual :
        bregman qStar (NormedSpace.dualityMapP p vNext) (NormedSpace.dualityMapP p uNext) ≤
          G / qStar *
            ‖NormedSpace.dualityMapP p vNext - NormedSpace.dualityMapP p uNext‖ ^ qStar := by
      rw [bregman_eq_bregmanDist, norm_sub_rev]
      exact (NormedSpace.isQSmoothBregmanWith_iff.mp hG).2 _ _
    have hJ_u : NormedSpace.dualityMapP p uNext =
        NormedSpace.dualityMapP p u - μ (m + 1) • stochGrad J A y₁ j u :=
      dualityMapP_dualInvMap hp _
    have hJ_v : NormedSpace.dualityMapP p vNext =
        NormedSpace.dualityMapP p v - μ (m + 1) • stochGrad J A y₂ j v :=
      dualityMapP_dualInvMap hp _
    have hdiff_le :
        ‖NormedSpace.dualityMapP p vNext - NormedSpace.dualityMapP p uNext‖ ≤
          ‖NormedSpace.dualityMapP p u - NormedSpace.dualityMapP p v‖ +
            μ (m + 1) * ‖stochGrad J A y₁ j u - stochGrad J A y₂ j v‖ := by
      rw [norm_sub_rev, hJ_u, hJ_v]
      have hsub :
          (NormedSpace.dualityMapP p u - μ (m + 1) • stochGrad J A y₁ j u) -
              (NormedSpace.dualityMapP p v - μ (m + 1) • stochGrad J A y₂ j v) =
            (NormedSpace.dualityMapP p u - NormedSpace.dualityMapP p v) -
              μ (m + 1) • (stochGrad J A y₁ j u - stochGrad J A y₂ j v) := by
        module
      rw [hsub]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hμ_nonneg (m + 1))]
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hdiff_le hq_pos.le
    exact hdual.trans (mul_le_mul_of_nonneg_left hpow (div_nonneg hG_pos.le hq_pos.le))
  intro m
  induction m with
  | zero =>
    intro _
    exact tendsto_const_nhds
  | succ m ih =>
    intro σ
    set σ₀ : Fin m → Fin N := fun j ↦ σ (Fin.castSucc j)
    set j₀ : Fin N := σ ⟨m, Nat.lt_succ_self m⟩
    set xClean : X := pathEval (fun j i x ↦ sgdStep p J A y (μ (j + 1)) i x) x₀ m σ₀
    set xNoisy : ℝ → X := fun δ ↦
      pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ m σ₀
    have hx_lim : Tendsto xNoisy (𝓝[>] 0) (𝓝 xClean) := ih σ₀
    have hJ_cont_X : Continuous (NormedSpace.dualityMapP (E := X) p) :=
      continuous_dualityMapP (X := X) hp
    have hJ_cont_Y : Continuous (NormedSpace.dualityMapP (E := Y) p) :=
      continuous_dualityMapP (X := Y) hp
    have hJ_prev_lim :
        Tendsto (fun δ ↦ NormedSpace.dualityMapP p (xNoisy δ)) (𝓝[>] 0)
          (𝓝 (NormedSpace.dualityMapP p xClean)) :=
      (hJ_cont_X.tendsto xClean).comp hx_lim
    have hy_lim : Tendsto (fun δ ↦ yNoisy δ j₀) (𝓝[>] 0) (𝓝 (y j₀)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hnoise δ hδ j₀
    have harg_lim :
        Tendsto (fun δ ↦ A j₀ (xNoisy δ) - yNoisy δ j₀) (𝓝[>] 0)
          (𝓝 (A j₀ xClean - y j₀)) :=
      ((A j₀).continuous.tendsto xClean |>.comp hx_lim).sub hy_lim
    have hJY_lim :
        Tendsto (fun δ ↦ J (A j₀ (xNoisy δ) - yNoisy δ j₀)) (𝓝[>] 0)
          (𝓝 (J (A j₀ xClean - y j₀))) := by
      rw [hJ_eq]
      exact (hJ_cont_Y.tendsto _).comp harg_lim
    have hpre_cont : Continuous (ContinuousLinearMap.precomp ℝ (A j₀) :
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ X) := ContinuousLinearMap.continuous _
    have hg_lim :
        Tendsto (fun δ ↦ stochGrad J A (yNoisy δ) j₀ (xNoisy δ)) (𝓝[>] 0)
          (𝓝 (stochGrad J A y j₀ xClean)) :=
      (hpre_cont.tendsto _).comp hJY_lim
    have hdiff_dual_lim :
        Tendsto (fun δ ↦
          ‖NormedSpace.dualityMapP p (xNoisy δ) - NormedSpace.dualityMapP p xClean‖ +
            μ (m + 1) * ‖stochGrad J A (yNoisy δ) j₀ (xNoisy δ) -
              stochGrad J A y j₀ xClean‖)
          (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto
          (fun δ ↦ ‖NormedSpace.dualityMapP p (xNoisy δ) - NormedSpace.dualityMapP p xClean‖)
          (𝓝[>] 0) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hJ_prev_lim
      have h2 : Tendsto
          (fun δ ↦ ‖stochGrad J A (yNoisy δ) j₀ (xNoisy δ) - stochGrad J A y j₀ xClean‖)
          (𝓝[>] 0) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hg_lim
      simpa using h1.add (tendsto_const_nhds.mul h2)
    have hpow_lim :
        Tendsto (fun δ ↦
          G / qStar * (‖NormedSpace.dualityMapP p (xNoisy δ) -
            NormedSpace.dualityMapP p xClean‖ +
            μ (m + 1) * ‖stochGrad J A (yNoisy δ) j₀ (xNoisy δ) -
              stochGrad J A y j₀ xClean‖) ^ qStar)
          (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ G / qStar * t ^ qStar) (𝓝 0)
          (𝓝 (G / qStar * (0 : ℝ) ^ qStar)) :=
        tendsto_const_nhds.mul ((continuous_id.rpow_const (fun _ ↦ Or.inr hq_pos.le)).tendsto 0)
      rw [Real.zero_rpow hq_pos.ne', mul_zero] at hpow
      exact hpow.comp hdiff_dual_lim
    have hbreg_next_lim :
        Tendsto (fun δ ↦
          bregman p (sgdStep p J A (yNoisy δ) (μ (m + 1)) j₀ (xNoisy δ))
            (sgdStep p J A y (μ (m + 1)) j₀ xClean))
          (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero (fun δ ↦ bregman_nonneg hp _ _)
        (fun δ ↦ h_step_breg m j₀ (xNoisy δ) xClean (yNoisy δ) y) hpow_lim
    have hnorm_next_lim :
        Tendsto (fun δ ↦
          ‖sgdStep p J A (yNoisy δ) (μ (m + 1)) j₀ (xNoisy δ) -
            sgdStep p J A y (μ (m + 1)) j₀ xClean‖)
          (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ (p / C * t) ^ ((1 : ℝ) / p)) (𝓝 0)
          (𝓝 ((p / C * (0 : ℝ)) ^ ((1 : ℝ) / p))) :=
        ((tendsto_const_nhds.mul tendsto_id).rpow_const
          (Or.inr (by positivity : (0 : ℝ) ≤ (1 : ℝ) / p)))
      rw [mul_zero, Real.zero_rpow (by positivity)] at hpow
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun δ ↦ h_breg_to_norm _ _) (hpow.comp hbreg_next_lim)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_next_lim

/-- **Coupled noise stability of SGD iterates at fixed step `k`** (`lem:coupled_noise_convergence`):
under Assumption `ass:smooth-Y` (`X` is `p`-convex and uniformly smooth, `Y` is uniformly smooth),
for clean iterates `(x_k)` with data `y` and noisy iterates `(x_k^δ)` with data `y^δ` sharing the
same initialization `x_0` and random index sequence `idx`, whenever `‖y^δ - y‖_{ℓ^r} ≤ δ` (in
fact `‖y^δ_i - y_i‖ ≤ δ` for each `i`), we have for any fixed `k : ℕ`:
`lim_{δ → 0^+} 𝔼[B_p(x_k^δ, x_k)] = 0`,
`lim_{δ → 0^+} 𝔼[‖x_k^δ - x_k‖] = 0`, and
`lim_{δ → 0^+} 𝔼[‖J_p^X(x_k^δ) - J_p^X(x_k)‖] = 0`. -/
theorem coupled_noise_convergence [UniformConvexSpace X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    [NormedSpace.IsUniformlySmooth X] [NormedSpace.IsUniformlySmooth Y]
    {p : ℝ} (hp : 1 < p) (hX : NormedSpace.IsPConvex X p)
    {J : Y → StrongDual ℝ Y} (hJ : ∀ w : Y, J w ∈ NormedSpace.dualitySetP p w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (yNoisy : ℝ → Fin N → Y)
    (hnoise : ∀ δ : ℝ, 0 < δ → ∀ i : Fin N, ‖yNoisy δ i - y i‖ ≤ δ)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k) (x₀ : X)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (idx : ℕ → Ω → Fin N)
    (h_adap : ∀ k, Measurable[ℱ k] (idx k)) (k : ℕ) :
    Tendsto
      (fun δ : ℝ ↦ ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω)
        (sgdIterates p J A y μ x₀ idx k ω) ∂prob)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto
      (fun δ : ℝ ↦ ∫ ω, ‖sgdIterates p J A (yNoisy δ) μ x₀ idx k ω -
        sgdIterates p J A y μ x₀ idx k ω‖ ∂prob)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto
      (fun δ : ℝ ↦ ∫ ω, ‖NormedSpace.dualityMapP p
        (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) -
        NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx k ω)‖ ∂prob)
      (𝓝[>] 0) (𝓝 0) := by
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  obtain ⟨⟨C, _, hC⟩, hG_ex⟩ := hX.exists_dual_bregman_constants hp
  obtain ⟨G, _, hG_raw⟩ := hG_ex hpq
  have hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G := hG_raw
  have hlim_k := pathEval_noisy_tendsto hp hC hG hJ A y yNoisy hnoise μ hμ_nonneg x₀ k
  set stepClean : ℕ → Fin N → X → X := fun j i x ↦ sgdStep p J A y (μ (j + 1)) i x
  have hbreg_pt : ∀ σ : Fin k → Fin N,
      Tendsto (fun δ : ℝ ↦
        bregman p (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ k σ)
          (pathEval stepClean x₀ k σ))
        (𝓝[>] 0) (𝓝 0) := by
    intro σ
    have h1 : Tendsto (fun δ : ℝ ↦
        NormedSpace.bregmanDist p (pathEval stepClean x₀ k σ)
          (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ k σ))
        (𝓝[>] 0) (𝓝 (NormedSpace.bregmanDist p (pathEval stepClean x₀ k σ)
          (pathEval stepClean x₀ k σ))) :=
      ((NormedSpace.continuous_bregmanDist_right hp
        (pathEval stepClean x₀ k σ)).tendsto (pathEval stepClean x₀ k σ)).comp (hlim_k σ)
    simpa only [bregman_eq_bregmanDist, NormedSpace.bregmanDist_self] using h1
  have hnorm_pt : ∀ σ : Fin k → Fin N,
      Tendsto (fun δ : ℝ ↦
        ‖pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ k σ -
          pathEval stepClean x₀ k σ‖)
        (𝓝[>] 0) (𝓝 0) :=
    fun σ ↦ tendsto_iff_norm_sub_tendsto_zero.mp (hlim_k σ)
  have hJ_pt : ∀ σ : Fin k → Fin N,
      Tendsto (fun δ : ℝ ↦
        ‖NormedSpace.dualityMapP p
          (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ k σ) -
          NormedSpace.dualityMapP p (pathEval stepClean x₀ k σ)‖)
        (𝓝[>] 0) (𝓝 0) := fun σ ↦
    tendsto_iff_norm_sub_tendsto_zero.mp
      (((continuous_dualityMapP (X := X) hp).tendsto (pathEval stepClean x₀ k σ)).comp (hlim_k σ))
  have hf_breg_eq : ∀ δ : ℝ,
      ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω)
          (sgdIterates p J A y μ x₀ idx k ω) ∂prob =
        ∑ σ : Fin k → Fin N,
          (prob (pathPrefix idx k ⁻¹' {σ})).toReal *
            bregman p (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ k σ)
              (pathEval stepClean x₀ k σ) := fun δ ↦ by
    have hfun : (fun ω ↦ bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω)
        (sgdIterates p J A y μ x₀ idx k ω)) =
        fun ω ↦ bregman p (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x)
          x₀ k (pathPrefix idx k ω)) (pathEval stepClean x₀ k (pathPrefix idx k ω)) := by
      ext ω
      rw [sgdIterates_eq_pathEval, sgdIterates_eq_pathEval]
    rw [hfun]
    exact integral_finset_pathPrefix ℱ prob idx h_adap k fun σ ↦
      bregman p (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ k σ)
        (pathEval stepClean x₀ k σ)
  have hf_norm_eq : ∀ δ : ℝ,
      ∫ ω, ‖sgdIterates p J A (yNoisy δ) μ x₀ idx k ω -
          sgdIterates p J A y μ x₀ idx k ω‖ ∂prob =
        ∑ σ : Fin k → Fin N,
          (prob (pathPrefix idx k ⁻¹' {σ})).toReal *
            ‖pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ k σ -
              pathEval stepClean x₀ k σ‖ := fun δ ↦ by
    have hfun : (fun ω ↦ ‖sgdIterates p J A (yNoisy δ) μ x₀ idx k ω -
        sgdIterates p J A y μ x₀ idx k ω‖) =
        fun ω ↦ ‖pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x)
          x₀ k (pathPrefix idx k ω) - pathEval stepClean x₀ k (pathPrefix idx k ω)‖ := by
      ext ω
      rw [sgdIterates_eq_pathEval, sgdIterates_eq_pathEval]
    rw [hfun]
    exact integral_finset_pathPrefix ℱ prob idx h_adap k fun σ ↦
      ‖pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ k σ -
        pathEval stepClean x₀ k σ‖
  have hf_J_eq : ∀ δ : ℝ,
      ∫ ω, ‖NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) -
          NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx k ω)‖ ∂prob =
        ∑ σ : Fin k → Fin N,
          (prob (pathPrefix idx k ⁻¹' {σ})).toReal *
            ‖NormedSpace.dualityMapP p
              (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ k σ) -
              NormedSpace.dualityMapP p (pathEval stepClean x₀ k σ)‖ := fun δ ↦ by
    have hfun : (fun ω ↦ ‖NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) -
        NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx k ω)‖) =
        fun ω ↦ ‖NormedSpace.dualityMapP p (pathEval
          (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ k (pathPrefix idx k ω)) -
          NormedSpace.dualityMapP p (pathEval stepClean x₀ k (pathPrefix idx k ω))‖ := by
      ext ω
      rw [sgdIterates_eq_pathEval, sgdIterates_eq_pathEval]
    rw [hfun]
    exact integral_finset_pathPrefix ℱ prob idx h_adap k fun σ ↦
      ‖NormedSpace.dualityMapP p
        (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ k σ) -
        NormedSpace.dualityMapP p (pathEval stepClean x₀ k σ)‖
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hf_breg_eq]
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin N)) fun σ _ ↦ by
      simpa [mul_zero] using
        (tendsto_const_nhds (x := (prob (pathPrefix idx k ⁻¹' {σ})).toReal)).mul (hbreg_pt σ)
    simpa using hsum
  · simp_rw [hf_norm_eq]
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin N)) fun σ _ ↦ by
      simpa [mul_zero] using
        (tendsto_const_nhds (x := (prob (pathPrefix idx k ⁻¹' {σ})).toReal)).mul (hnorm_pt σ)
    simpa using hsum
  · simp_rw [hf_J_eq]
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin N)) fun σ _ ↦ by
      simpa [mul_zero] using
        (tendsto_const_nhds (x := (prob (pathPrefix idx k ⁻¹' {σ})).toReal)).mul (hJ_pt σ)
    simpa using hsum

/-- **Regularising property of Banach space SGD** (`thm:regularisation_property`):
under Assumption `ass:smooth-Y`, step-sizes `μ_k ≥ 0` satisfying `∑_{k=1}^∞ μ_k = ∞`,
`∑_{k=1}^∞ μ_k^{p^*} < ∞`, and `1 - L_max^{p^*} (G_{p^*} / p^*) μ_{k+1}^{p^* - 1} > C_step > 0`,
initial range-closure condition `J_p^X(x_0) ∈ closure (range A^*)`, and an a priori stopping rule
`k_stop : ℝ → ℕ` with `lim_{δ → 0^+} k_stop δ = ∞` and
`lim_{δ → 0^+} δ^p ∑_{ℓ=1}^{k_stop δ} μ_ℓ = 0`, the noisy iterates satisfy
`lim_{δ → 0^+} 𝔼[B_p(x_{k(δ)}^δ, x†)] = 0`. -/
theorem regularisation_property [NeZero N] [UniformConvexSpace X]
    [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    [NormedSpace.IsUniformlySmooth X] [NormedSpace.IsUniformlySmooth Y]
    (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {p G C_step : ℝ} (hp : 1 < p) (hX : NormedSpace.IsPConvex X p)
    (hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G)
    (hC_step : 0 < C_step)
    {J : Y → StrongDual ℝ Y} (hJ : ∀ w : Y, J w ∈ NormedSpace.dualitySetP p w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (xDagger : X) (hxDagger : IsMinNormSolution (kaczmarzOp r A) (WithLp.toLp r y) xDagger)
    (yNoisy : ℝ → Fin N → Y)
    (hnoise : ∀ δ : ℝ, 0 < δ → ∀ i : Fin N, ‖yNoisy δ i - y i‖ ≤ δ)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_div : ¬ Summable (fun k ↦ μ (k + 1)))
    (hμ_qStar : Summable (fun k ↦ μ (k + 1) ^ Real.conjExponent p))
    (hμ_step : ∀ k, C_step < 1 - maxBlockNorm A ^ Real.conjExponent p *
      (G / Real.conjExponent p) * μ (k + 1) ^ (Real.conjExponent p - 1))
    (x₀ : X)
    (hx₀ : NormedSpace.dualityMapP p x₀ ∈
      closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
        StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (idx : ℕ → Ω → Fin N)
    (h_adap : ∀ k, Measurable[ℱ k] (idx k))
    (h_indep : ∀ k,
      ProbabilityTheory.Indep
        (MeasurableSpace.comap (idx (k + 1)) inferInstance) (ℱ k) prob)
    (h_unif : ∀ k (j : Fin N), prob (idx (k + 1) ⁻¹' {j}) = (N : ℝ≥0∞)⁻¹)
    (k_stop : ℝ → ℕ)
    (hk_infty : Tendsto k_stop (𝓝[>] 0) atTop)
    (hk_sum : Tendsto (fun δ : ℝ ↦ δ ^ p * ∑ ℓ ∈ Finset.range (k_stop δ), μ (ℓ + 1))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun δ : ℝ ↦ ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx (k_stop δ) ω)
        xDagger ∂prob)
      (𝓝[>] 0) (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have hG_pos : 0 < G := hG.1
  set qStar : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate qStar := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < qStar := hpq.symm.pos
  have hq_gt_one : 1 < qStar := hpq.symm.lt
  have hp_ne : p ≠ 0 := by linarith
  have hq_ne : qStar ≠ 0 := by linarith
  have hJ_eq : J = NormedSpace.dualityMapP p := eq_dualityMapP_of_selection hp hJ
  have hxDagger_sol : ∀ i : Fin N, A i xDagger = y i := fun i ↦ by
    simpa using congrArg (fun z ↦ z i) hxDagger.1
  have hexp : (p - 1) * qStar = p := by
    have hconj := hpq.inv_add_inv_eq_one
    field_simp [hp_ne, hq_ne] at hconj
    linarith
  have hμ_bound : ∀ k, maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1) ≤ 1 := by
    intro k
    linarith [hμ_step k]
  obtain ⟨hL1_breg, hL1_norm, _⟩ := L1_convergence_kaczmarz r hp hX hG hJ A y xDagger hxDagger
    μ hμ_nonneg hμ_div hμ_qStar hμ_bound x₀ hx₀ ℱ prob idx h_adap h_indep h_unif
  have hL1_p : ∀ s : ℝ, 1 ≤ s → s ≤ p →
      Tendsto (fun k ↦ ∫ ω, ‖sgdIterates p J A y μ x₀ idx k ω - xDagger‖ ^ s ∂prob)
        atTop (𝓝 0) := hL1_norm
  have hL1_norm_p :
      Tendsto (fun k ↦ ∫ ω, ‖sgdIterates p J A y μ x₀ idx k ω - xDagger‖ ^ p ∂prob)
        atTop (𝓝 0) :=
    hL1_p p hp.le le_rfl
  set ω_young : ℝ := (qStar * p ^ (1 / p) * C_step) ^ (1 / qStar)
  have hω_pos : 0 < ω_young := by positivity
  have hω_pow : ω_young ^ qStar = qStar * p ^ (1 / p) * C_step := by
    dsimp only [ω_young]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  set stepClean : ℕ → Fin N → X → X := fun m i x ↦ sgdStep p J A y (μ (m + 1)) i x
  have h_one_step_exp : ∀ (δ : ℝ), 0 < δ → ∀ k : ℕ,
      ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx (k + 1) ω) xDagger ∂prob ≤
        ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) xDagger ∂prob +
          p ^ (-(1 / p)) * ω_young ^ (-p) * δ ^ p * μ (k + 1) := by
    intro δ hδ k
    set stepNoisy : ℕ → Fin N → X → X := fun m i x ↦ sgdStep p J A (yNoisy δ) (μ (m + 1)) i x
    let ΔD : ℕ → Ω → ℝ := fun m ω ↦
      bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx m ω) xDagger
    let ΨD : ℕ → Ω → ℝ := fun m ω ↦
      totalObj p A (yNoisy δ) (sgdIterates p J A (yNoisy δ) μ x₀ idx m ω)
    have hΔD_int : ∀ m, Integrable (ΔD m) prob := fun m ↦ by
      simpa only [ΔD, sgdIterates_eq_pathEval] using integrable_comp_pathPrefix ℱ prob idx h_adap m
        (fun σ ↦ bregman p (pathEval stepNoisy x₀ m σ) xDagger)
    have hΨD_int : Integrable (ΨD k) prob := by
      simpa only [ΨD, sgdIterates_eq_pathEval] using integrable_comp_pathPrefix ℱ prob idx h_adap k
        (fun σ ↦ totalObj p A (yNoisy δ) (pathEval stepNoisy x₀ k σ))
    have hres_int : ∀ i : Fin N,
        Integrable (fun ω ↦ ‖A i (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) -
          yNoisy δ i‖ ^ (p - 1)) prob := fun i ↦ by
      simpa only [sgdIterates_eq_pathEval] using integrable_comp_pathPrefix ℱ prob idx h_adap k
        (fun σ ↦ ‖A i (pathEval stepNoisy x₀ k σ) - yNoisy δ i‖ ^ (p - 1))
    have hblock_int : ∀ i : Fin N,
        Integrable (fun ω ↦ blockObj p A (yNoisy δ) i
          (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω)) prob := fun i ↦ by
      simpa only [sgdIterates_eq_pathEval] using integrable_comp_pathPrefix ℱ prob idx h_adap k
        (fun σ ↦ blockObj p A (yNoisy δ) i (pathEval stepNoisy x₀ k σ))
    let H : X → Fin N → ℝ := fun x j ↦
      bregman p x xDagger - μ (k + 1) * (stochGrad J A (yNoisy δ) j x) (x - xDagger) +
        G / qStar * μ (k + 1) ^ qStar * ‖stochGrad J A (yNoisy δ) j x‖ ^ qStar
    have hpwise : ∀ ω : Ω,
        ΔD (k + 1) ω ≤ H (pathEval stepNoisy x₀ k (pathPrefix idx k ω)) (idx (k + 1) ω) := by
      intro ω
      have hpath := congrFun (sgdIterates_eq_pathEval p J A (yNoisy δ) μ x₀ idx k) ω
      dsimp only [ΔD, H]
      rw [← hpath]
      have hdesc := bregman_sgdStep_le hp hG J A (yNoisy δ) (μ (k + 1)) (idx (k + 1) ω)
        (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) xDagger
      rwa [abs_of_nonneg (hμ_nonneg (k + 1))] at hdesc
    have hH_int :
        Integrable (fun ω ↦ H (pathEval stepNoisy x₀ k (pathPrefix idx k ω)) (idx (k + 1) ω))
          prob := by
      let H' : (Fin k → Fin N) × Fin N → ℝ := fun ⟨σ, j⟩ ↦ H (pathEval stepNoisy x₀ k σ) j
      obtain ⟨B, hB⟩ := exists_bound_pathPrefix idx (k + 1)
        (fun σ ↦
          ‖H (pathEval stepNoisy x₀ k fun m ↦ σ (Fin.castSucc m)) (σ ⟨k, Nat.lt_succ_self k⟩)‖)
      have hm1 : Measurable[ℱ (k + 1)] (pathPrefix idx k) :=
        measurable_pathPrefix idx k
          (fun m hm ↦ (h_adap m).mono (ℱ.mono (hm.trans (Nat.le_succ k))) le_rfl)
      have hm2 : Measurable[ℱ (k + 1)] (idx (k + 1)) := h_adap (k + 1)
      have hm_pair : Measurable (fun ω ↦ H' (pathPrefix idx k ω, idx (k + 1) ω)) :=
        (measurable_of_finite H').comp ((hm1.prodMk hm2).mono (ℱ.le (k + 1)) le_rfl)
      refine Integrable.of_bound hm_pair.stronglyMeasurable.aestronglyMeasurable B
        (Eventually.of_forall fun ω ↦ ?_)
      have hBω := hB ω
      have hsub_eq :
          (fun m : Fin k ↦ pathPrefix idx (k + 1) ω (Fin.castSucc m)) = pathPrefix idx k ω := rfl
      have hlast_eq : pathPrefix idx (k + 1) ω ⟨k, Nat.lt_succ_self k⟩ = idx (k + 1) ω := rfl
      rwa [hsub_eq, hlast_eq] at hBω
    have hmono := MeasureTheory.condExp_mono (m := ℱ k) (hΔD_int (k + 1)) hH_int
      (Eventually.of_forall hpwise)
    have hce := condExp_comp_pathPrefix ℱ prob idx h_adap h_indep h_unif k
      (fun σ j ↦ H (pathEval stepNoisy x₀ k σ) j)
    have hcond_le : prob[ΔD (k + 1) | ℱ k] ≤ᵐ[prob] fun ω ↦
        ΔD k ω -
          p * μ (k + 1) * (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
            ΨD k ω +
          δ * μ (k + 1) * (N : ℝ)⁻¹ * ∑ j : Fin N,
            ‖A j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) - yNoisy δ j‖ ^ (p - 1) := by
      filter_upwards [hmono, hce] with ω hω1 hω2
      refine hω1.trans (hω2.le.trans ?_)
      set xk : X := pathEval stepNoisy x₀ k (pathPrefix idx k ω)
      have hxk_eq : xk = sgdIterates p J A (yNoisy δ) μ x₀ idx k ω :=
        (congrFun (sgdIterates_eq_pathEval p J A (yNoisy δ) μ x₀ idx k) ω).symm
      have hΔxk : ΔD k ω = bregman p xk xDagger := by
        dsimp only [ΔD]
        rw [hxk_eq]
      have hΨxk : ΨD k ω = totalObj p A (yNoisy δ) xk := by
        dsimp only [ΨD]
        rw [hxk_eq]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      have hsum1 : (∑ j : Fin N, bregman p xk xDagger) = (N : ℝ) * bregman p xk xDagger := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsum2 : (∑ j : Fin N, -(μ (k + 1) * (stochGrad J A (yNoisy δ) j xk) (xk - xDagger))) ≤
          -(N : ℝ) * (p * μ (k + 1) * totalObj p A (yNoisy δ) xk) +
            δ * μ (k + 1) * ∑ j : Fin N, ‖A j xk - yNoisy δ j‖ ^ (p - 1) := by
        have hterm : ∀ j : Fin N,
            -(μ (k + 1) * (stochGrad J A (yNoisy δ) j xk) (xk - xDagger)) ≤
              -(p * μ (k + 1) * blockObj p A (yNoisy δ) j xk) +
                δ * μ (k + 1) * ‖A j xk - yNoisy δ j‖ ^ (p - 1) := fun j ↦ by
          have hid : (stochGrad J A (yNoisy δ) j xk) (xk - xDagger) =
              p * blockObj p A (yNoisy δ) j xk +
                NormedSpace.dualityMapP p (A j xk - yNoisy δ j) (yNoisy δ j - y j) := by
            rw [stochGrad_def, hJ_eq, blockObj_def, ContinuousLinearMap.precomp_apply,
              ContinuousLinearMap.coe_comp, Function.comp_apply, map_sub, hxDagger_sol j]
            have hdecomp : A j xk - y j = (A j xk - yNoisy δ j) + (yNoisy δ j - y j) := by abel
            rw [hdecomp, map_add, NormedSpace.dualityMapP_apply_self hp, mul_div_cancel₀ _ hp_ne]
          have hdual_le :
              -(NormedSpace.dualityMapP p (A j xk - yNoisy δ j) (yNoisy δ j - y j)) ≤
                δ * ‖A j xk - yNoisy δ j‖ ^ (p - 1) := by
            have h1 :
                ‖NormedSpace.dualityMapP p (A j xk - yNoisy δ j) (yNoisy δ j - y j)‖ ≤
                  ‖NormedSpace.dualityMapP p (A j xk - yNoisy δ j)‖ * ‖yNoisy δ j - y j‖ :=
              (NormedSpace.dualityMapP p _).le_opNorm _
            rw [NormedSpace.norm_dualityMapP hp] at h1
            have h2 :=
              neg_le_abs (NormedSpace.dualityMapP p (A j xk - yNoisy δ j) (yNoisy δ j - y j))
            rw [← Real.norm_eq_abs] at h2
            have h3 : ‖A j xk - yNoisy δ j‖ ^ (p - 1) * ‖yNoisy δ j - y j‖ ≤
                ‖A j xk - yNoisy δ j‖ ^ (p - 1) * δ :=
              mul_le_mul_of_nonneg_left (hnoise δ hδ j) (Real.rpow_nonneg (norm_nonneg _) _)
            linarith
          have hmul := mul_le_mul_of_nonneg_left hdual_le (hμ_nonneg (k + 1))
          rw [hid]
          linarith
        have hsum_le :
            (∑ j : Fin N, -(μ (k + 1) * (stochGrad J A (yNoisy δ) j xk) (xk - xDagger))) ≤
              ∑ j : Fin N, (-(p * μ (k + 1) * blockObj p A (yNoisy δ) j xk) +
                δ * μ (k + 1) * ‖A j xk - yNoisy δ j‖ ^ (p - 1)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
        have hneg_sum :
            (∑ j : Fin N, -(p * μ (k + 1) * blockObj p A (yNoisy δ) j xk)) =
              -(N : ℝ) * (p * μ (k + 1) * totalObj p A (yNoisy δ) xk) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum, totalObj_def]
          field_simp
        linarith
      have hsum3 :
          (∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar * ‖stochGrad J A (yNoisy δ) j xk‖ ^ qStar) ≤
            (N : ℝ) * (p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar *
              totalObj p A (yNoisy δ) xk) := by
        have hterm : ∀ j : Fin N, ‖stochGrad J A (yNoisy δ) j xk‖ ^ qStar ≤
            maxBlockNorm A ^ qStar * (p * blockObj p A (yNoisy δ) j xk) := fun j ↦ by
          have h1 := norm_stochGrad_le hp hJ A (yNoisy δ) j xk
          have hpow := Real.rpow_le_rpow (norm_nonneg _) h1 hq_pos.le
          rw [Real.mul_rpow (maxBlockNorm_nonneg A) (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), hexp] at hpow
          have hblock : p * blockObj p A (yNoisy δ) j xk = ‖A j xk - yNoisy δ j‖ ^ p := by
            rw [blockObj_def, mul_div_cancel₀ _ hp_pos.ne']
          rwa [hblock]
        have hle_sum :
            (∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar *
              ‖stochGrad J A (yNoisy δ) j xk‖ ^ qStar) ≤
              ∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar *
                (maxBlockNorm A ^ qStar * (p * blockObj p A (yNoisy δ) j xk)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j)
            (mul_nonneg (div_nonneg hG_pos.le hq_pos.le) (Real.rpow_nonneg (hμ_nonneg _) qStar))
        refine hle_sum.trans_eq ?_
        have hmul_sum :
            (∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar *
              (maxBlockNorm A ^ qStar * (p * blockObj p A (yNoisy δ) j xk))) =
              p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar *
                ∑ j : Fin N, blockObj p A (yNoisy δ) j xk := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have htot_eq : ∑ j : Fin N, blockObj p A (yNoisy δ) j xk =
            (N : ℝ) * totalObj p A (yNoisy δ) xk := by
          rw [totalObj_def]
          field_simp
        rw [hmul_sum, htot_eq]
        ring
      have hmu_pow : μ (k + 1) ^ qStar = μ (k + 1) * μ (k + 1) ^ (qStar - 1) := by
        rcases eq_or_lt_of_le (hμ_nonneg (k + 1)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hq_pos.ne', zero_mul]
        · rw [← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + (qStar - 1) ≠ 0),
            add_sub_cancel]
      have h3_rew :
          p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar *
              totalObj p A (yNoisy δ) xk =
            p * μ (k + 1) * (maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
              totalObj p A (yNoisy δ) xk := by
        rw [hmu_pow]
        ring
      have htot_sum : (∑ j : Fin N, H xk j) ≤
          (N : ℝ) * (bregman p xk xDagger -
            p * μ (k + 1) * (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
              totalObj p A (yNoisy δ) xk) +
            δ * μ (k + 1) * ∑ j : Fin N, ‖A j xk - yNoisy δ j‖ ^ (p - 1) := by
        dsimp only [H]
        have hsplit : (∑ j : Fin N,
            (bregman p xk xDagger - μ (k + 1) * (stochGrad J A (yNoisy δ) j xk) (xk - xDagger) +
              G / qStar * μ (k + 1) ^ qStar * ‖stochGrad J A (yNoisy δ) j xk‖ ^ qStar)) =
            (∑ j : Fin N, bregman p xk xDagger) +
              (∑ j : Fin N, -(μ (k + 1) * (stochGrad J A (yNoisy δ) j xk) (xk - xDagger))) +
              (∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar *
                ‖stochGrad J A (yNoisy δ) j xk‖ ^ qStar) := by
          simp only [sub_eq_add_neg, Finset.sum_add_distrib]
        rw [hsplit, hsum1]
        rw [h3_rew] at hsum3
        linarith
      have havg := mul_le_mul_of_nonneg_left htot_sum (inv_nonneg.mpr hN_pos.le)
      have hlhs1 : (N : ℝ)⁻¹ * ((N : ℝ) * (bregman p xk xDagger -
          p * μ (k + 1) * (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
            totalObj p A (yNoisy δ) xk)) =
          bregman p xk xDagger -
            p * μ (k + 1) * (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
              totalObj p A (yNoisy δ) xk := by
        rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      have hlhs2 : (N : ℝ)⁻¹ * (δ * μ (k + 1) * ∑ j : Fin N, ‖A j xk - yNoisy δ j‖ ^ (p - 1)) =
          δ * μ (k + 1) * (N : ℝ)⁻¹ * ∑ j : Fin N, ‖A j xk - yNoisy δ j‖ ^ (p - 1) := by
        ring
      rw [mul_add, hlhs1, hlhs2] at havg
      rw [hΔxk, hΨxk, ← hxk_eq]
      exact havg
    have hint_rhs : Integrable (fun ω ↦
        ΔD k ω -
          p * μ (k + 1) * (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
            ΨD k ω +
          δ * μ (k + 1) * (N : ℝ)⁻¹ * ∑ j : Fin N,
            ‖A j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) - yNoisy δ j‖ ^ (p - 1)) prob := by
      refine ((hΔD_int k).sub ((hΨD_int).const_mul _)).add ?_
      exact (integrable_finsetSum Finset.univ fun j _ ↦ hres_int j).const_mul _
    have hce_int := integral_mono_ae integrable_condExp hint_rhs hcond_le
    rw [integral_condExp (ℱ.le k)] at hce_int
    have hsub_int : Integrable (fun ω ↦
        ΔD k ω -
          p * μ (k + 1) * (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
            ΨD k ω) prob :=
      (hΔD_int k).sub ((hΨD_int).const_mul _)
    have hsum_res_int : Integrable (fun ω ↦
        δ * μ (k + 1) * (N : ℝ)⁻¹ * ∑ j : Fin N,
          ‖A j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) - yNoisy δ j‖ ^ (p - 1)) prob :=
      (integrable_finsetSum Finset.univ fun j _ ↦ hres_int j).const_mul _
    rw [integral_add hsub_int hsum_res_int, integral_sub (hΔD_int k) ((hΨD_int).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ hres_int j] at hce_int
    have hlyap : ∀ j : Fin N,
        (∫ ω, ‖A j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) -
            yNoisy δ j‖ ^ (p - 1) ∂prob) ≤
          p ^ (1 / qStar) * (∫ ω, blockObj p A (yNoisy δ) j
            (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) ∂prob) ^ (1 / qStar) := by
      intro j
      set f : Ω → ℝ := fun ω ↦ ‖A j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) - yNoisy δ j‖
      have hf_nn : ∀ ω, 0 ≤ f ω := fun _ ↦ norm_nonneg _
      have hfp_eq : (fun ω ↦ f ω ^ p) =
          fun ω ↦ p * blockObj p A (yNoisy δ) j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) := by
        ext ω
        dsimp only [f]
        rw [blockObj_def, mul_div_cancel₀ _ hp_ne]
      have h_pow_int : Integrable (fun ω ↦ f ω ^ (p - 1)) prob := hres_int j
      have h_fp_int : Integrable (fun ω ↦ f ω ^ p) prob := by
        rw [hfp_eq]
        exact (hblock_int j).const_mul p
      have hjen : (∫ ω, f ω ^ (p - 1) ∂prob) ^ qStar ≤
          ∫ ω, (f ω ^ (p - 1)) ^ qStar ∂prob := by
        have hg_int : Integrable (fun ω ↦ (f ω ^ (p - 1)) ^ qStar) prob := by
          refine h_fp_int.congr (Eventually.of_forall fun ω ↦ ?_)
          change f ω ^ p = (f ω ^ (p - 1)) ^ qStar
          rw [← Real.rpow_mul (hf_nn ω), hexp]
        exact integral_rpow_ge_of_one_le prob (fun ω ↦ Real.rpow_nonneg (hf_nn ω) _)
          h_pow_int hg_int hq_gt_one.le
      have hrhs_eq : ∫ ω, (f ω ^ (p - 1)) ^ qStar ∂prob =
          p * ∫ ω, blockObj p A (yNoisy δ) j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) ∂prob := by
        have hfun : (fun ω ↦ (f ω ^ (p - 1)) ^ qStar) =
            fun ω ↦ p * blockObj p A (yNoisy δ) j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) := by
          ext ω
          rw [← Real.rpow_mul (hf_nn ω), hexp]
          exact congrFun hfp_eq ω
        rw [hfun, integral_const_mul]
      rw [hrhs_eq] at hjen
      have hpow_back := Real.rpow_le_rpow
        (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nn ω) _) qStar)
        hjen (by positivity : 0 ≤ 1 / qStar)
      rw [← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nn ω) _),
        mul_one_div_cancel hq_ne, Real.rpow_one,
        Real.mul_rpow hp_pos.le (integral_nonneg fun ω ↦ blockObj_nonneg hp_pos.le _ _ _ _)]
        at hpow_back
      exact hpow_back
    have hyoung : ∀ j : Fin N,
        δ * (∫ ω, blockObj p A (yNoisy δ) j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) ∂prob) ^
            (1 / qStar) ≤
          δ ^ p / p * ω_young ^ (-p) +
            (∫ ω, blockObj p A (yNoisy δ) j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) ∂prob) *
              (ω_young ^ qStar / qStar) := by
      intro j
      set E_j : ℝ :=
        ∫ ω, blockObj p A (yNoisy δ) j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) ∂prob
      have hEj_nn : 0 ≤ E_j := integral_nonneg fun ω ↦ blockObj_nonneg hp_pos.le _ _ _ _
      have hy := Real.young_inequality (δ * ω_young⁻¹) (E_j ^ (1 / qStar) * ω_young) hpq
      rw [abs_of_nonneg (mul_nonneg hδ.le (inv_nonneg.mpr hω_pos.le)),
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hEj_nn _) hω_pos.le)] at hy
      have ha_eq : (δ * ω_young⁻¹) ^ p / p = δ ^ p / p * ω_young ^ (-p) := by
        rw [Real.mul_rpow hδ.le (inv_nonneg.mpr hω_pos.le), Real.inv_rpow hω_pos.le,
          ← Real.rpow_neg hω_pos.le]
        ring
      have hb_eq : (E_j ^ (1 / qStar) * ω_young) ^ qStar / qStar =
          E_j * (ω_young ^ qStar / qStar) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hEj_nn _) hω_pos.le,
          ← Real.rpow_mul hEj_nn, one_div_mul_cancel hq_ne, Real.rpow_one]
        ring
      have hleft_eq : (δ * ω_young⁻¹) * (E_j ^ (1 / qStar) * ω_young) = δ * E_j ^ (1 / qStar) := by
        field_simp [hω_pos.ne']
      rw [ha_eq, hb_eq, hleft_eq] at hy
      exact hy
    have hsum_y_le :
        δ * μ (k + 1) * (N : ℝ)⁻¹ * ∑ j : Fin N,
            (∫ ω, ‖A j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) -
              yNoisy δ j‖ ^ (p - 1) ∂prob) ≤
          p ^ (1 / qStar) * (ω_young ^ qStar / qStar) * μ (k + 1) * ∫ ω, ΨD k ω ∂prob +
            p ^ (-(1 / p)) * ω_young ^ (-p) * δ ^ p * μ (k + 1) := by
      have h1 :
          ∑ j : Fin N,
              (∫ ω, ‖A j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) -
                yNoisy δ j‖ ^ (p - 1) ∂prob) ≤
            ∑ j : Fin N, p ^ (1 / qStar) *
              (∫ ω, blockObj p A (yNoisy δ) j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) ∂prob) ^
                (1 / qStar) :=
        Finset.sum_le_sum fun j _ ↦ hlyap j
      have h2 :
          δ * ∑ j : Fin N, p ^ (1 / qStar) *
              (∫ ω, blockObj p A (yNoisy δ) j
                (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) ∂prob) ^ (1 / qStar) ≤
            p ^ (1 / qStar) * ((N : ℝ) * (δ ^ p / p * ω_young ^ (-p)) +
              (ω_young ^ qStar / qStar) * ∑ j : Fin N,
                ∫ ω, blockObj p A (yNoisy δ) j
                  (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) ∂prob) := by
        rw [Finset.mul_sum]
        have hterm : ∀ j : Fin N,
            δ * (p ^ (1 / qStar) *
                (∫ ω, blockObj p A (yNoisy δ) j
                  (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) ∂prob) ^ (1 / qStar)) ≤
              p ^ (1 / qStar) * (δ ^ p / p * ω_young ^ (-p) +
                (∫ ω, blockObj p A (yNoisy δ) j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) ∂prob) *
                  (ω_young ^ qStar / qStar)) := fun j ↦ by
          have := mul_le_mul_of_nonneg_left (hyoung j) (Real.rpow_nonneg hp_pos.le (1 / qStar))
          linarith
        refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul]
        ring
      have hΨ_eq :
          ∑ j : Fin N,
              ∫ ω, blockObj p A (yNoisy δ) j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) ∂prob =
            (N : ℝ) * ∫ ω, ΨD k ω ∂prob := by
        rw [← integral_finsetSum Finset.univ fun j _ ↦ hblock_int j]
        have hfun : (fun ω ↦ ∑ j : Fin N,
              blockObj p A (yNoisy δ) j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω)) =
            fun ω ↦ (N : ℝ) * ΨD k ω := by
          ext ω
          dsimp only [ΨD]
          rw [totalObj_def]
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
          field_simp
        rw [hfun, integral_const_mul]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      have hp_exp : p ^ (1 / qStar) * p⁻¹ = p ^ (-(1 / p)) := by
        have hinv : 1 / qStar - 1 = -(1 / p) := by
          have hconj := hpq.inv_add_inv_eq_one
          field_simp [hp_ne, hq_ne] at hconj ⊢
          linarith
        rw [← Real.rpow_neg_one p, ← Real.rpow_add hp_pos, ← hinv]
        congr 1
      have hmul_3 :
          δ * μ (k + 1) * (N : ℝ)⁻¹ * ∑ j : Fin N,
              (∫ ω, ‖A j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) -
                yNoisy δ j‖ ^ (p - 1) ∂prob) ≤
            μ (k + 1) * (N : ℝ)⁻¹ *
              (p ^ (1 / qStar) * ((N : ℝ) * (δ ^ p / p * ω_young ^ (-p)) +
                (ω_young ^ qStar / qStar) * ((N : ℝ) * ∫ ω, ΨD k ω ∂prob))) := by
        have ha : δ * ∑ j : Fin N,
              (∫ ω, ‖A j (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) -
                yNoisy δ j‖ ^ (p - 1) ∂prob) ≤
            p ^ (1 / qStar) * ((N : ℝ) * (δ ^ p / p * ω_young ^ (-p)) +
              (ω_young ^ qStar / qStar) * ((N : ℝ) * ∫ ω, ΨD k ω ∂prob)) := by
          rw [← hΨ_eq]
          exact (mul_le_mul_of_nonneg_left h1 hδ.le).trans h2
        have hmul := mul_le_mul_of_nonneg_left ha
          (mul_nonneg (hμ_nonneg (k + 1)) (inv_nonneg.mpr hN_pos.le))
        refine hmul.trans_eq' ?_
        ring
      refine hmul_3.trans_eq ?_
      calc
        μ (k + 1) * (N : ℝ)⁻¹ * (p ^ (1 / qStar) * ((N : ℝ) * (δ ^ p / p * ω_young ^ (-p)) +
            (ω_young ^ qStar / qStar) * ((N : ℝ) * ∫ ω, ΨD k ω ∂prob)))
          = p ^ (1 / qStar) * (ω_young ^ qStar / qStar) * μ (k + 1) * ∫ ω, ΨD k ω ∂prob +
              (p ^ (1 / qStar) * p⁻¹) * ω_young ^ (-p) * δ ^ p * μ (k + 1) := by
            field_simp [hN_pos.ne']
            ring
        _ = p ^ (1 / qStar) * (ω_young ^ qStar / qStar) * μ (k + 1) * ∫ ω, ΨD k ω ∂prob +
              p ^ (-(1 / p)) * ω_young ^ (-p) * δ ^ p * μ (k + 1) := by
            rw [hp_exp]
    have hcancel_coef : p ^ (1 / qStar) * (ω_young ^ qStar / qStar) ≤
        p * (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) := by
      have hp_exp : p ^ (1 / qStar) * p ^ (1 / p) = p := by
        have hconj := hpq.inv_add_inv_eq_one
        rw [← Real.rpow_add hp_pos, one_div, one_div, add_comm qStar⁻¹ p⁻¹, hconj, Real.rpow_one]
      have hlhs_eq : p ^ (1 / qStar) * (ω_young ^ qStar / qStar) = p * C_step := by
        rw [hω_pow]
        calc
          p ^ (1 / qStar) * (qStar * p ^ (1 / p) * C_step / qStar)
            = (p ^ (1 / qStar) * p ^ (1 / p)) * C_step := by field_simp [hq_ne]
          _ = p * C_step := by rw [hp_exp]
      rw [hlhs_eq]
      exact mul_le_mul_of_nonneg_left (hμ_step k).le hp_pos.le
    have hΨ_nn : 0 ≤ ∫ ω, ΨD k ω ∂prob :=
      integral_nonneg fun ω ↦ totalObj_nonneg hp_pos.le A (yNoisy δ) _
    have hkill :
        p ^ (1 / qStar) * (ω_young ^ qStar / qStar) * μ (k + 1) * ∫ ω, ΨD k ω ∂prob -
          p * μ (k + 1) * (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
            ∫ ω, ΨD k ω ∂prob ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcancel_coef
        (hμ_nonneg (k + 1))) hΨ_nn
      linarith
    dsimp only [ΔD] at hce_int
    linarith
  have h_tele_exp : ∀ (δ : ℝ), 0 < δ → ∀ k m : ℕ, k ≤ m →
      ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx m ω) xDagger ∂prob ≤
        ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) xDagger ∂prob +
          p ^ (-(1 / p)) * ω_young ^ (-p) * δ ^ p * ∑ ℓ ∈ Finset.range m, μ (ℓ + 1) := by
    intro δ hδ k m hkm
    have hdiff : ∀ s : ℕ, k ≤ s →
        ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx s ω) xDagger ∂prob ≤
          ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx k ω) xDagger ∂prob +
            p ^ (-(1 / p)) * ω_young ^ (-p) * δ ^ p *
              ∑ ℓ ∈ Finset.Ico k s, μ (ℓ + 1) := by
      intro s hks
      induction s, hks using Nat.le_induction with
      | base => simp
      | succ s hks ih =>
        rw [Finset.sum_Ico_succ_top hks, mul_add]
        linarith [h_one_step_exp δ hδ s]
    have hico_le : ∑ ℓ ∈ Finset.Ico k m, μ (ℓ + 1) ≤ ∑ ℓ ∈ Finset.range m, μ (ℓ + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun ℓ hℓ ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hℓ).2)
        (fun ℓ _ _ ↦ hμ_nonneg (ℓ + 1))
    have hc_nn : 0 ≤ p ^ (-(1 / p)) * ω_young ^ (-p) * δ ^ p := by positivity
    linarith [hdiff m hkm, mul_le_mul_of_nonneg_left hico_le hc_nn]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ε₀ : ℝ := min ε 4
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le4 : ε₀ / 4 ≤ 1 := by
    have : ε₀ ≤ 4 := min_le_right _ _
    linarith
  rw [Metric.tendsto_atTop] at hL1_breg hL1_norm_p
  obtain ⟨K₁, hK₁⟩ := hL1_breg (ε₀ / 4) (by positivity)
  obtain ⟨K₂, hK₂⟩ := hL1_norm_p ((ε₀ / 4) ^ p) (by positivity)
  set K : ℕ := max K₁ K₂
  have hK_breg : ∫ ω, bregman p (sgdIterates p J A y μ x₀ idx K ω) xDagger ∂prob < ε₀ / 4 := by
    have h := hK₁ K (le_max_left K₁ K₂)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun ω ↦ bregman_nonneg hp _ _)] at h
  have hK_norm_p :
      ∫ ω, ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖ ^ p ∂prob < (ε₀ / 4) ^ p := by
    have h := hK₂ K (le_max_right K₁ K₂)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p)] at h
  have h_coupled_lim_J :
      Tendsto
        (fun δ : ℝ ↦ ∫ ω, ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
          NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ ^ qStar ∂prob)
        (𝓝[>] 0) (𝓝 0) := by
    have hf_eq : ∀ δ : ℝ,
        ∫ ω, ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
            NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ ^ qStar ∂prob =
          ∑ σ : Fin K → Fin N,
            (prob (pathPrefix idx K ⁻¹' {σ})).toReal *
              ‖NormedSpace.dualityMapP p (pathEval stepClean x₀ K σ) -
                NormedSpace.dualityMapP p
                  (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ K σ)‖ ^
                qStar := fun δ ↦ by
      have hfun :
          (fun ω ↦ ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
              NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ ^ qStar) =
            fun ω ↦ ‖NormedSpace.dualityMapP p (pathEval stepClean x₀ K (pathPrefix idx K ω)) -
              NormedSpace.dualityMapP p
                (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x)
                  x₀ K (pathPrefix idx K ω))‖ ^ qStar := by
        ext ω
        rw [sgdIterates_eq_pathEval, sgdIterates_eq_pathEval]
      rw [hfun]
      exact integral_finset_pathPrefix ℱ prob idx h_adap K fun σ ↦
        ‖NormedSpace.dualityMapP p (pathEval stepClean x₀ K σ) -
          NormedSpace.dualityMapP p
            (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ K σ)‖ ^ qStar
    simp_rw [hf_eq]
    obtain ⟨⟨C, _, hC⟩, _⟩ := hX.exists_dual_bregman_constants hp
    have hlim_K := pathEval_noisy_tendsto hp hC hG hJ A y yNoisy hnoise μ hμ_nonneg x₀ K
    have hpt : ∀ σ : Fin K → Fin N,
        Tendsto (fun δ : ℝ ↦
          ‖NormedSpace.dualityMapP p (pathEval stepClean x₀ K σ) -
            NormedSpace.dualityMapP p
              (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ K σ)‖ ^
            qStar) (𝓝[>] 0) (𝓝 0) := by
      intro σ
      have hJ_lim : Tendsto (fun δ : ℝ ↦
          NormedSpace.dualityMapP p
            (pathEval (fun j i x ↦ sgdStep p J A (yNoisy δ) (μ (j + 1)) i x) x₀ K σ))
          (𝓝[>] 0) (𝓝 (NormedSpace.dualityMapP p (pathEval stepClean x₀ K σ))) :=
        ((continuous_dualityMapP (X := X) hp).tendsto _).comp (hlim_K σ)
      have hsub := tendsto_iff_norm_sub_tendsto_zero.mp
        ((tendsto_const_nhds (x := NormedSpace.dualityMapP p (pathEval stepClean x₀ K σ))).sub
          hJ_lim)
      have hpow : Tendsto (fun t : ℝ ↦ t ^ qStar) (𝓝 0) (𝓝 ((0 : ℝ) ^ qStar)) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hq_pos.le).tendsto 0
      rw [Real.zero_rpow hq_pos.ne'] at hpow
      refine hpow.comp (hsub.congr' (Eventually.of_forall fun δ ↦ ?_))
      simp [sub_self]
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin K → Fin N)) fun σ _ ↦ by
      simpa [mul_zero] using
        (tendsto_const_nhds (x := (prob (pathPrefix idx K ⁻¹' {σ})).toReal)).mul (hpt σ)
    simpa using hsum
  obtain ⟨hstab_breg, _, _⟩ := coupled_noise_convergence hp hX hJ A y yNoisy hnoise μ
    hμ_nonneg x₀ ℱ prob idx h_adap K
  rw [Metric.tendsto_nhdsWithin_nhds] at hstab_breg h_coupled_lim_J
  obtain ⟨η₁, hη₁, hstab₁⟩ := hstab_breg (ε₀ / 4) (by positivity)
  obtain ⟨η₂, hη₂, hstab₂⟩ := h_coupled_lim_J ((ε₀ / 4) ^ qStar) (by positivity)
  have hk_big' : ∃ η₃ > 0, ∀ δ : ℝ, 0 < δ → δ < η₃ → K ≤ k_stop δ := by
    have hev := eventually_nhdsWithin_iff.mp (tendsto_atTop.mp hk_infty K)
    obtain ⟨η, hη, hmem⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨η, hη, fun δ hδ0 hδη ↦ hmem (by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ0]) hδ0⟩
  obtain ⟨η₃, hη₃, hk_ge_K⟩ := hk_big'
  have hk_sum_ev : ∃ η₄ > 0, ∀ δ : ℝ, 0 < δ → δ < η₄ →
      p ^ (-(1 / p)) * ω_young ^ (-p) * (δ ^ p * ∑ ℓ ∈ Finset.range (k_stop δ), μ (ℓ + 1)) <
        ε₀ / 4 := by
    have hmul : Tendsto (fun δ : ℝ ↦
        p ^ (-(1 / p)) * ω_young ^ (-p) * (δ ^ p * ∑ ℓ ∈ Finset.range (k_stop δ), μ (ℓ + 1)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := p ^ (-(1 / p)) * ω_young ^ (-p))).mul hk_sum
    rw [Metric.tendsto_nhdsWithin_nhds] at hmul
    obtain ⟨η, hη, hmem⟩ := hmul (ε₀ / 4) (by positivity)
    refine ⟨η, hη, fun δ hδ0 hδη ↦ ?_⟩
    have hspec := hmem hδ0 (by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ0])
    have hnn : 0 ≤ p ^ (-(1 / p)) * ω_young ^ (-p) *
        (δ ^ p * ∑ ℓ ∈ Finset.range (k_stop δ), μ (ℓ + 1)) := by
      refine mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hδ0.le p) ?_)
      exact Finset.sum_nonneg (s := Finset.range (k_stop δ)) fun ℓ _ ↦ hμ_nonneg (ℓ + 1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hspec
  obtain ⟨η₄, hη₄, hk_sum_small⟩ := hk_sum_ev
  refine ⟨min (min η₁ η₂) (min η₃ η₄), lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄),
    fun δ hδ_pos hδ_lt ↦ ?_⟩
  have hδ_dist : dist δ 0 < min (min η₁ η₂) (min η₃ η₄) := hδ_lt
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_dist
  have h1 : dist δ 0 < η₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_lt_of_le hδ_dist ((min_le_left (min η₁ η₂) (min η₃ η₄)).trans (min_le_left η₁ η₂))
  have h2 : dist δ 0 < η₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_lt_of_le hδ_dist ((min_le_left (min η₁ η₂) (min η₃ η₄)).trans (min_le_right η₁ η₂))
  have h3 : δ < η₃ :=
    lt_of_lt_of_le hδ_dist ((min_le_right (min η₁ η₂) (min η₃ η₄)).trans (min_le_left η₃ η₄))
  have h4 : δ < η₄ :=
    lt_of_lt_of_le hδ_dist ((min_le_right (min η₁ η₂) (min η₃ η₄)).trans (min_le_right η₃ η₄))
  have h_breg_δK :
      ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)
          (sgdIterates p J A y μ x₀ idx K ω) ∂prob < ε₀ / 4 := by
    have h := hstab₁ hδ_pos h1
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun ω ↦ bregman_nonneg hp _ _)] at h
  have h_Jq_δK :
      ∫ ω, ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
          NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ ^ qStar ∂prob <
        (ε₀ / 4) ^ qStar := by
    have h := hstab₂ hδ_pos h2
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) qStar)] at h
  let stepNoisyK : ℕ → Fin N → X → X := fun m i x ↦ sgdStep p J A (yNoisy δ) (μ (m + 1)) i x
  have hmeas_breg_δK : Integrable (fun ω ↦
      bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)
        (sgdIterates p J A y μ x₀ idx K ω)) prob := by
    simpa only [sgdIterates_eq_pathEval] using integrable_comp_pathPrefix ℱ prob idx h_adap K
      (fun σ ↦ bregman p (pathEval stepNoisyK x₀ K σ) (pathEval stepClean x₀ K σ))
  have hmeas_breg_K : Integrable (fun ω ↦
      bregman p (sgdIterates p J A y μ x₀ idx K ω) xDagger) prob := by
    simpa only [sgdIterates_eq_pathEval] using integrable_comp_pathPrefix ℱ prob idx h_adap K
      (fun σ ↦ bregman p (pathEval stepClean x₀ K σ) xDagger)
  have hmeas_cross : Integrable (fun ω ↦
      ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
        NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ *
        ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖) prob := by
    simpa only [sgdIterates_eq_pathEval] using integrable_comp_pathPrefix ℱ prob idx h_adap K
      (fun σ ↦ ‖NormedSpace.dualityMapP p (pathEval stepClean x₀ K σ) -
        NormedSpace.dualityMapP p (pathEval stepNoisyK x₀ K σ)‖ *
        ‖pathEval stepClean x₀ K σ - xDagger‖)
  have hmeas_Jq : Integrable (fun ω ↦
      ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
        NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ ^ qStar) prob := by
    simpa only [sgdIterates_eq_pathEval] using integrable_comp_pathPrefix ℱ prob idx h_adap K
      (fun σ ↦ ‖NormedSpace.dualityMapP p (pathEval stepClean x₀ K σ) -
        NormedSpace.dualityMapP p (pathEval stepNoisyK x₀ K σ)‖ ^ qStar)
  have hmeas_xp : Integrable (fun ω ↦
      ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖ ^ p) prob := by
    simpa only [sgdIterates_eq_pathEval] using integrable_comp_pathPrefix ℱ prob idx h_adap K
      (fun σ ↦ ‖pathEval stepClean x₀ K σ - xDagger‖ ^ p)
  have h_cs :
      ∫ ω, ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
            NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ *
          ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖ ∂prob < ε₀ / 4 := by
    have hpwise_y : ∀ ω : Ω,
        ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
          NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ *
            ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖ ≤
          ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
            NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ ^ qStar /
              qStar +
            ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖ ^ p / p := fun ω ↦ by
      have hy := Real.young_inequality
        ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖
        ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
          NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ hpq
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hy
      linarith
    have hint_rhs : Integrable (fun ω ↦
        ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
          NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ ^ qStar /
            qStar +
          ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖ ^ p / p) prob :=
      (hmeas_Jq.div_const qStar).add (hmeas_xp.div_const p)
    have hle_int := integral_mono hmeas_cross hint_rhs hpwise_y
    rw [integral_add (hmeas_Jq.div_const qStar) (hmeas_xp.div_const p),
      integral_div, integral_div] at hle_int
    have h_sum_strict :
        (∫ ω, ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
            NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ ^ qStar ∂prob) /
            qStar +
          (∫ ω, ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖ ^ p ∂prob) / p <
          (ε₀ / 4) ^ qStar / qStar + (ε₀ / 4) ^ p / p :=
      add_lt_add (div_lt_div_of_pos_right h_Jq_δK hq_pos)
        (div_lt_div_of_pos_right hK_norm_p hp_pos)
    have hq_pow_le : (ε₀ / 4) ^ qStar ≤ ε₀ / 4 :=
      Real.rpow_le_self_of_le_one (by positivity) hε₀_le4 hpq.symm.lt.le
    have hp_pow_le : (ε₀ / 4) ^ p ≤ ε₀ / 4 :=
      Real.rpow_le_self_of_le_one (by positivity) hε₀_le4 hp.le
    have h_young_eps : (ε₀ / 4) ^ qStar / qStar + (ε₀ / 4) ^ p / p ≤ ε₀ / 4 := by
      have hconj := hpq.inv_add_inv_eq_one
      calc
        (ε₀ / 4) ^ qStar / qStar + (ε₀ / 4) ^ p / p
          ≤ (ε₀ / 4) / qStar + (ε₀ / 4) / p :=
            add_le_add (div_le_div_of_nonneg_right hq_pow_le hq_pos.le)
              (div_le_div_of_nonneg_right hp_pow_le hp_pos.le)
        _ = (ε₀ / 4) * (p⁻¹ + qStar⁻¹) := by ring
        _ = ε₀ / 4 := by rw [hconj, mul_one]
    exact hle_int.trans_lt (h_sum_strict.trans_le h_young_eps)
  have h3pt_int :
      ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω) xDagger ∂prob ≤
        ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)
          (sgdIterates p J A y μ x₀ idx K ω) ∂prob +
        ∫ ω, bregman p (sgdIterates p J A y μ x₀ idx K ω) xDagger ∂prob +
        ∫ ω, ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
          NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ *
          ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖ ∂prob := by
    have hpwise : ∀ ω : Ω,
        bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω) xDagger ≤
          bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)
            (sgdIterates p J A y μ x₀ idx K ω) +
          bregman p (sgdIterates p J A y μ x₀ idx K ω) xDagger +
          ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
            NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ *
            ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖ := fun ω ↦ by
      have h3 := bregman_three_point p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)
        (sgdIterates p J A y μ x₀ idx K ω) xDagger
      have hop := (NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
          NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)).le_opNorm
          (xDagger - sgdIterates p J A y μ x₀ idx K ω)
      rw [Real.norm_eq_abs, norm_sub_rev xDagger] at hop
      have habs :
          (NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
              NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω))
            (xDagger - sgdIterates p J A y μ x₀ idx K ω) ≤
            ‖NormedSpace.dualityMapP p (sgdIterates p J A y μ x₀ idx K ω) -
                NormedSpace.dualityMapP p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω)‖ *
              ‖sgdIterates p J A y μ x₀ idx K ω - xDagger‖ :=
        (le_abs_self _).trans hop
      linarith
    have hmeas_breg_δD : Integrable (fun ω ↦
        bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx K ω) xDagger) prob := by
      simpa only [sgdIterates_eq_pathEval] using integrable_comp_pathPrefix ℱ prob idx h_adap K
        (fun σ ↦ bregman p (pathEval stepNoisyK x₀ K σ) xDagger)
    have hle := integral_mono hmeas_breg_δD
      ((hmeas_breg_δK.add hmeas_breg_K).add hmeas_cross) hpwise
    have hadd1 := integral_add (hmeas_breg_δK.add hmeas_breg_K) hmeas_cross
    have hadd2 := integral_add hmeas_breg_δK hmeas_breg_K
    exact hle.trans_eq (hadd1.trans (congrArg (· + _) hadd2))
  have h_tele := h_tele_exp δ hδ_pos K (k_stop δ) (hk_ge_K δ hδ_pos h3)
  have h_sum_b := hk_sum_small δ hδ_pos h4
  have h_final :
      ∫ ω, bregman p (sgdIterates p J A (yNoisy δ) μ x₀ idx (k_stop δ) ω) xDagger ∂prob < ε := by
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω ↦ bregman_nonneg hp _ _)]
  exact h_final

/-- **Constant step-size stopping criterion** (`SGD.tex:1009-1011`): for constant step sizes
`μ_k = μ_0 > 0`, the regularisation condition `lim_{δ → 0^+} δ^p ∑_{ℓ=1}^{k(δ)} μ_ℓ = 0` holds
whenever `lim_{δ → 0^+} δ^p k(δ) = 0`. -/
theorem const_stepsize_stopping_rule {p μ₀ : ℝ} (k_stop : ℝ → ℕ)
    (hk_rate : Tendsto (fun δ : ℝ ↦ δ ^ p * (k_stop δ : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ : ℝ ↦ δ ^ p * ∑ _ℓ ∈ Finset.range (k_stop δ), μ₀) (𝓝[>] 0) (𝓝 0) := by
  have hfun : (fun δ : ℝ ↦ δ ^ p * ∑ _ℓ ∈ Finset.range (k_stop δ), μ₀) =
      fun δ : ℝ ↦ μ₀ * (δ ^ p * (k_stop δ : ℝ)) := by
    ext δ
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hfun]
  simpa using tendsto_const_nhds (x := μ₀) |>.mul hk_rate

/-- **Polynomial step-size stopping criterion** (`SGD.tex:1011`): for `μ_ℓ = c_0 ℓ^{-β}` with
`1 / p^* < β < 1` and `0 < c_0 < (p^* / (L_max^{p^*} G_{p^*}))^{1 / (p^* - 1)}`:
1. The uniform step-size margin condition `1 - L_max^{p^*} (G_{p^*} / p^*) μ_ℓ^{p^* - 1} > C_step`
   holds for all `ℓ ≥ 1`;
2. If `lim_{δ → 0^+} (k(δ) : ℝ) δ^{p / (1 - β)} = 0`, then
   `lim_{δ → 0^+} δ^p ∑_{ℓ=1}^{k(δ)} μ_ℓ = 0`. -/
theorem poly_stepsize_stopping_rule {p G Lmax c₀ β : ℝ} (hp : 1 < p) (hG : 0 < G)
    (hL : 0 ≤ Lmax) (hc₀_pos : 0 < c₀)
    (hc₀_lt : Lmax ^ Real.conjExponent p * (G / Real.conjExponent p) *
      c₀ ^ (Real.conjExponent p - 1) < 1)
    (hβ_low : 1 / Real.conjExponent p < β) (hβ_lt1 : β < 1) (k_stop : ℝ → ℕ)
    (hk_rate : Tendsto (fun δ : ℝ ↦ (k_stop δ : ℝ) * δ ^ (p / (1 - β))) (𝓝[>] 0) (𝓝 0)) :
    (¬ Summable (fun ℓ : ℕ ↦ c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-β)) ∧
      Summable (fun ℓ : ℕ ↦ (c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-β)) ^ Real.conjExponent p)) ∧
    (∃ C_step > 0, ∀ ℓ : ℕ, C_step < 1 - Lmax ^ Real.conjExponent p *
      (G / Real.conjExponent p) * (c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-β)) ^ (Real.conjExponent p - 1)) ∧
    Tendsto (fun δ : ℝ ↦ δ ^ p * ∑ ℓ ∈ Finset.range (k_stop δ), c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-β))
      (𝓝[>] 0) (𝓝 0) := by
  set qStar : ℝ := Real.conjExponent p
  have hq1 : 1 < qStar := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hq1_pos : 0 < qStar - 1 := sub_pos.mpr hq1
  have hβ_pos : 0 < β := lt_trans (one_div_pos.mpr (by linarith)) hβ_low
  refine ⟨summable_polyStepsize hc₀_pos hp hβ_low hβ_lt1.le,
    ⟨(1 - Lmax ^ qStar * (G / qStar) * c₀ ^ (qStar - 1)) / 2, by linarith, fun ℓ ↦ ?_⟩, ?_⟩
  · have hnat_ge : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hpow_le : (((ℓ + 1 : ℕ) : ℝ) ^ (-β)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnat_ge (by linarith)
    have hprod_le : c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-β) ≤ c₀ :=
      mul_le_of_le_one_right hc₀_pos.le hpow_le
    have hrpow_le : (c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-β)) ^ (qStar - 1) ≤ c₀ ^ (qStar - 1) :=
      Real.rpow_le_rpow (mul_nonneg hc₀_pos.le (Real.rpow_nonneg (by positivity) _)) hprod_le
        hq1_pos.le
    have hcoef_nn : 0 ≤ Lmax ^ qStar * (G / qStar) :=
      mul_nonneg (Real.rpow_nonneg hL _) (div_nonneg hG.le (by linarith))
    have hmul_le := mul_le_mul_of_nonneg_left hrpow_le hcoef_nn
    linarith
  · have h1mβ : 0 < 1 - β := sub_pos.mpr hβ_lt1
    have hsum_le : ∀ K : ℕ,
        ∑ ℓ ∈ Finset.range K, ((ℓ + 1 : ℕ) : ℝ) ^ (-β) ≤ (K : ℝ) ^ (1 - β) / (1 - β) := by
      intro K
      have hterm : ∀ ℓ : ℕ, ((ℓ + 1 : ℕ) : ℝ) ^ (-β) ≤
          (((ℓ + 1 : ℕ) : ℝ) ^ (1 - β) - (ℓ : ℝ) ^ (1 - β)) / (1 - β) := fun ℓ ↦ by
        have hderiv : ∀ t ∈ Ioo (ℓ : ℝ) ((ℓ + 1 : ℕ) : ℝ),
            HasDerivAt (fun x : ℝ ↦ x ^ (1 - β) / (1 - β)) (t ^ (-β)) t := by
          intro t ht
          have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg ℓ) ht.1
          have hd := Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl ht_pos.ne')
          have heq : (1 - β) - 1 = -β := by ring
          rw [heq] at hd
          exact (hd.div_const (1 - β)).congr_deriv (by field_simp [h1mβ.ne'])
        have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - β) / (1 - β))
            (Icc (ℓ : ℝ) ((ℓ + 1 : ℕ) : ℝ)) :=
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr h1mβ.le).div_const (1 - β)
        have hlt_cast : (ℓ : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by norm_cast; omega
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
          (fun x : ℝ ↦ x ^ (1 - β) / (1 - β)) (fun t ↦ t ^ (-β)) hlt_cast hcont hderiv
        have hsub_eq : ((ℓ + 1 : ℕ) : ℝ) - (ℓ : ℝ) = 1 := by push_cast; ring
        rw [hsub_eq, div_one] at hslope
        have hcle : c ≤ ((ℓ + 1 : ℕ) : ℝ) := hc.2.le
        have hcpos : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg ℓ) hc.1
        have hanti : ((ℓ + 1 : ℕ) : ℝ) ^ (-β) ≤ c ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos hcpos hcle (by linarith)
        have hslope' : c ^ (-β) = (((ℓ + 1 : ℕ) : ℝ) ^ (1 - β) - (ℓ : ℝ) ^ (1 - β)) / (1 - β) := by
          linarith [sub_div (((ℓ + 1 : ℕ) : ℝ) ^ (1 - β)) ((ℓ : ℝ) ^ (1 - β)) (1 - β)]
        exact hanti.trans_eq hslope'
      have htele : ∑ ℓ ∈ Finset.range K,
          ((((ℓ + 1 : ℕ) : ℝ) ^ (1 - β) - (ℓ : ℝ) ^ (1 - β)) / (1 - β)) =
          (K : ℝ) ^ (1 - β) / (1 - β) := by
        induction K with
        | zero => simp [Real.zero_rpow h1mβ.ne']
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      exact (Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ).trans_eq htele
    have h_up : ∀ δ : ℝ, 0 < δ →
        δ ^ p * ∑ ℓ ∈ Finset.range (k_stop δ), c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-β) ≤
          c₀ / (1 - β) * ((k_stop δ : ℝ) * δ ^ (p / (1 - β))) ^ (1 - β) := by
      intro δ hδ
      rw [← Finset.mul_sum]
      have h1 := hsum_le (k_stop δ)
      have h2 := mul_le_mul_of_nonneg_left h1 hc₀_pos.le
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hδ.le p)
      have hrhs_eq :
          δ ^ p * (c₀ * ((k_stop δ : ℝ) ^ (1 - β) / (1 - β))) =
            c₀ / (1 - β) * ((k_stop δ : ℝ) * δ ^ (p / (1 - β))) ^ (1 - β) := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hδ.le _),
          ← Real.rpow_mul hδ.le, div_mul_cancel₀ p h1mβ.ne']
        ring
      exact h3.trans_eq hrhs_eq
    have hpow_lim :
        Tendsto (fun δ : ℝ ↦ c₀ / (1 - β) * ((k_stop δ : ℝ) * δ ^ (p / (1 - β))) ^ (1 - β))
          (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ c₀ / (1 - β) * t ^ (1 - β)) (𝓝 0)
          (𝓝 (c₀ / (1 - β) * (0 : ℝ) ^ (1 - β))) :=
        tendsto_const_nhds.mul ((continuous_id.rpow_const fun _ ↦ Or.inr h1mβ.le).tendsto 0)
      rw [Real.zero_rpow h1mβ.ne', mul_zero] at hpow
      exact hpow.comp hk_rate
    refine squeeze_zero' ?_ ?_ hpow_lim
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_nonneg (Real.rpow_nonneg hδ.le _)
        (Finset.sum_nonneg (s := Finset.range (k_stop δ)) fun ℓ _ ↦
          mul_nonneg hc₀_pos.le (Real.rpow_nonneg (by positivity) _))
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact h_up δ hδ

/-- **Harmonic step-size stopping criterion (`β = 1`)** (`SGD.tex:1011`): for `μ_ℓ = c_0 (ℓ + 1)⁻¹`
with `0 < c_0 < (p^* / (L_max^{p^*} G_{p^*}))^{1 / (p^* - 1)}`:
1. `∑ μ_ℓ = ∞` and `∑ μ_ℓ^{p^*} < ∞`;
2. `1 - L_max^{p^*} (G_{p^*} / p^*) μ_ℓ^{p^* - 1} > C_step > 0` for all `ℓ ≥ 1`;
3. If `lim_{δ → 0^+} δ^p log k(δ) = 0`, then `lim_{δ → 0^+} δ^p ∑_{ℓ=1}^{k(δ)} μ_ℓ = 0`. -/
theorem harmonic_stepsize_stopping_rule {p G Lmax c₀ : ℝ} (hp : 1 < p) (hG : 0 < G)
    (hL : 0 ≤ Lmax) (hc₀_pos : 0 < c₀)
    (hc₀_lt : Lmax ^ Real.conjExponent p * (G / Real.conjExponent p) *
      c₀ ^ (Real.conjExponent p - 1) < 1)
    (k_stop : ℝ → ℕ)
    (hk_rate : Tendsto (fun δ : ℝ ↦ δ ^ p * Real.log (k_stop δ : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    (¬ Summable (fun ℓ : ℕ ↦ c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) ∧
      Summable (fun ℓ : ℕ ↦ (c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) ^ Real.conjExponent p)) ∧
    (∃ C_step > 0, ∀ ℓ : ℕ, C_step < 1 - Lmax ^ Real.conjExponent p *
      (G / Real.conjExponent p) *
        (c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) ^ (Real.conjExponent p - 1)) ∧
    Tendsto
      (fun δ : ℝ ↦ δ ^ p * ∑ ℓ ∈ Finset.range (k_stop δ), c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
  set qStar : ℝ := Real.conjExponent p
  have hq1 : 1 < qStar := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hq_pos : 0 < qStar := by linarith
  have hq1_pos : 0 < qStar - 1 := sub_pos.mpr hq1
  have h1q : 1 / qStar < 1 := (div_lt_iff₀ hq_pos).mpr (by linarith)
  refine ⟨summable_polyStepsize hc₀_pos hp h1q le_rfl,
    ⟨(1 - Lmax ^ qStar * (G / qStar) * c₀ ^ (qStar - 1)) / 2, by linarith, fun ℓ ↦ ?_⟩, ?_⟩
  · have hnat_ge : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hpow_le : ((ℓ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnat_ge (by norm_num)
    have hprod_le : c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤ c₀ :=
      mul_le_of_le_one_right hc₀_pos.le hpow_le
    have hrpow_le : (c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) ^ (qStar - 1) ≤ c₀ ^ (qStar - 1) :=
      Real.rpow_le_rpow (mul_nonneg hc₀_pos.le (Real.rpow_nonneg (by positivity) _)) hprod_le
        hq1_pos.le
    have hcoef_nn : 0 ≤ Lmax ^ qStar * (G / qStar) :=
      mul_nonneg (Real.rpow_nonneg hL _) (div_nonneg hG.le hq_pos.le)
    linarith [mul_le_mul_of_nonneg_left hrpow_le hcoef_nn]
  · have hsum_le : ∀ K : ℕ,
        ∑ ℓ ∈ Finset.range K, ((ℓ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
      intro K
      induction K with
      | zero => simp
      | succ m ih =>
        cases m with
        | zero => simp
        | succ n =>
          rw [Finset.sum_range_succ]
          set a : ℝ := ((n + 1 : ℕ) : ℝ)
          set b : ℝ := ((n + 2 : ℕ) : ℝ)
          have ha : 0 < a := by positivity
          have hb : 0 < b := by positivity
          have hexp_le := Real.add_one_le_exp (Real.log (a / b))
          rw [Real.exp_log (div_pos ha hb), Real.log_div ha.ne' hb.ne'] at hexp_le
          have hterm : b ^ (-(1 : ℝ)) = 1 - a / b := by
            rw [Real.rpow_neg_one]
            dsimp only [a, b]
            push_cast
            field_simp [hb.ne']
            ring
          change ∑ ℓ ∈ Finset.range (n + 1), ((ℓ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) + b ^ (-(1 : ℝ)) ≤
            1 + Real.log b
          linarith [ih, hexp_le, hterm]
    have hδp : Tendsto (fun δ : ℝ ↦ δ ^ p) (𝓝[>] 0) (𝓝 0) := by
      have hp_pos : 0 < p := by linarith
      simpa [Real.zero_rpow hp_pos.ne'] using
        (((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).tendsto 0).mono_left
          nhdsWithin_le_nhds)
    have hup_lim : Tendsto (fun δ : ℝ ↦ c₀ * δ ^ p + c₀ * (δ ^ p * Real.log (k_stop δ : ℝ)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hδp).add (tendsto_const_nhds.mul hk_rate)
    refine squeeze_zero' ?_ ?_ hup_lim
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_nonneg (Real.rpow_nonneg hδ.le _)
        (Finset.sum_nonneg (s := Finset.range (k_stop δ)) fun ℓ _ ↦
          mul_nonneg hc₀_pos.le (Real.rpow_nonneg (by positivity) _))
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hsum_le (k_stop δ)) hc₀_pos.le)
        (Real.rpow_nonneg hδ.le p)
      exact h1.trans_eq (by ring)

end NoiseStabilityAndRegularisation

end Papers.arxiv_2302_05197
