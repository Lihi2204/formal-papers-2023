module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu,
   Ming Zheng, Tengfei Liu, Tianyi Zhang, Weiqiang Wang, "Neural Frailty Machine: Beyond
   proportional hazard assumption in neural survival regressions", arXiv:2303.10358 (v1),
   https://arxiv.org/abs/2303.10358. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10358.SieveEntropy

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Basic.Real.Basic

/-!
# Main Convergence Rate Theorems for Neural Frailty Machines (Theorems 4.6 & 4.7)

Combines Steps 1–4 (`LikelihoodBounds`, `MetricEntropy`, `SieveEntropy`) with the Shen–Wong
logarithmic bracketing entropy sieve extremum theorem
(`ProbabilityTheory.isBigOInProbability_sieveMaximizer_of_log_bracketing`) to establish the
main Hellinger convergence rates for both Neural Frailty Machine (NFM) estimation schemes:

* `pfSieveMLE_isBigOInProbability` (**Theorem 4.6 (`thm: rate_pf`)**, `main.tex:311-313`):
  $$d_{\mathsf{PF}}(\widehat{\phi}_n, \phi_0)
    = O_{\mathbb{P}}\!\left(n^{-\frac{\beta}{2\beta + 2d}} \log^2(n + 2)\right)
    = \widetilde{O}_{\mathbb{P}}\!\left(n^{-\frac{\beta}{2\beta + 2d}}\right).$$
* `fnSieveMLE_isBigOInProbability` (**Theorem 4.7 (`thm: rate_fn`)**, `main.tex:314-316`):
  $$d_{\mathsf{FN}}(\widehat{\psi}_n, \psi_0)
    = O_{\mathbb{P}}\!\left(n^{-\frac{\beta}{2\beta + 2d + 2}} \log^2(n + 2)\right)
    = \widetilde{O}_{\mathbb{P}}\!\left(n^{-\frac{\beta}{2\beta + 2d + 2}}\right).$$
* `exists_nontrivial_pf_and_fn_sieve_witness`: unconditional joint-hypothesis non-vacuity witness
  verifying all hypotheses of Theorems 4.6 and 4.7 simultaneously on a concrete multivariate
  (`d = 2`) Gamma-frailty survival model with non-constant hazard functions and non-empty neural
  sieve spaces for every sample size `n ≥ 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_10358

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Indicator Congruences and Rate Rescaling Helpers -/

section Helpers

private lemma uniformBracketingNumber_image_indicator {α Θ : Type*} (Ω : Set α) (δ : ℝ)
    (f : Θ → α → ℝ) (S : Set Θ) :
    ProbabilityTheory.uniformBracketingNumber Ω δ ((fun θ ↦ Ω.indicator (f θ)) '' S) =
      ProbabilityTheory.uniformBracketingNumber Ω δ ((fun θ ↦ f θ) '' S) := by
  rw [ProbabilityTheory.uniformBracketingNumber_def,
    ProbabilityTheory.uniformBracketingNumber_def]
  have heq : {B | ProbabilityTheory.IsUniformBracketingCover Ω δ
      ((fun θ ↦ Ω.indicator (f θ)) '' S) B} =
      {B | ProbabilityTheory.IsUniformBracketingCover Ω δ ((fun θ ↦ f θ) '' S) B} := by
    ext B
    simp only [Set.mem_ofPred_eq, ProbabilityTheory.isUniformBracketingCover_def,
      Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨hbr, hcov⟩
      refine ⟨hbr, fun θ hθ ↦ ?_⟩
      obtain ⟨p, hpB, hp⟩ := hcov θ hθ
      exact ⟨p, hpB, fun x hx ↦ by simpa [Set.indicator_of_mem hx] using hp x hx⟩
    · rintro ⟨hbr, hcov⟩
      refine ⟨hbr, fun θ hθ ↦ ?_⟩
      obtain ⟨p, hpB, hp⟩ := hcov θ hθ
      exact ⟨p, hpB, fun x hx ↦ by simpa [Set.indicator_of_mem hx] using hp x hx⟩
  rw [heq]

private lemma isBigOInProbability_of_rate_le {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {X : ∀ k, Ω k → ℝ} {r₁ r₂ : ι → ℝ} (hr₁ : ∀ k, 0 < r₁ k) (hr₂ : ∀ k, 0 < r₂ k)
    {C : ℝ} (hC : 0 < C) (hle : ∀ k, r₁ k ≤ C * r₂ k)
    (hX : IsBigOInProbability μ X r₁) : IsBigOInProbability μ X r₂ := by
  refine isBigOInProbability_of_tail_le fun ε hε ↦ ?_
  obtain ⟨M, hM, htail⟩ :=
    (isBigOInProbability_iff_le (fun k ↦ (hr₁ k).ne')).mp hX ε hε
  refine ⟨C * M, mul_pos hC hM, fun k ↦ ?_⟩
  have hsub : {ω | (C * M) * |r₂ k| ≤ |X k ω|} ⊆ {ω | M * |r₁ k| ≤ |X k ω|} := fun ω hω ↦ by
    have h1 : M * |r₁ k| ≤ (C * M) * |r₂ k| := by
      rw [abs_of_pos (hr₁ k), abs_of_pos (hr₂ k)]
      calc M * r₁ k ≤ M * (C * r₂ k) := mul_le_mul_of_nonneg_left (hle k) hM.le
        _ = (C * M) * r₂ k := by ring
    exact h1.trans hω
  exact (measureReal_mono hsub).trans (htail k)

private lemma log_add_two_ge_two_thirds {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) / 3 ≤ Real.log ((n : ℝ) + 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact (by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)] :
    (2 : ℝ) / 3 ≤ Real.log 3).trans (Real.log_le_log (by norm_num) (by linarith))

private lemma one_le_log_add_two' {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have h2_le_3 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hexp : Real.exp 1 ≤ (n : ℝ) + 2 :=
    (Real.exp_one_lt_d9.le).trans (by linarith)
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)

private lemma rpow_neg_inv_add_two_le_sqrt_entropy {n : ℕ} (hn : 1 ≤ n) {V : ℝ} (hV : 1 ≤ V) :
    ((n : ℝ) + 2) ^ (-1 : ℝ) ≤ Real.sqrt (V * Real.log ((n : ℝ) + 2) / (n : ℝ)) := by
  let u : ℝ := (n : ℝ) + 2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hu3 : (3 : ℝ) ≤ u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hlog : (2 : ℝ) / 3 ≤ Real.log u := log_add_two_ge_two_thirds hn
  have hsq_le : (u⁻¹) ^ 2 ≤ V * Real.log u / (n : ℝ) := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (sq_pos_of_pos hu_pos) (by linarith)]
    have h1 : (2 : ℝ) / 3 * u ≤ (2 : ℝ) / 3 * (V * u) := by
      have : u ≤ V * u := (one_mul u).symm.trans_le (mul_le_mul_of_nonneg_right hV hu_pos.le)
      linarith
    have h2 : (n : ℝ) ≤ u := by dsimp [u]; linarith
    have h3 : (2 : ℝ) / 3 * (V * u) ≤ V * Real.log u * u := by
      have hVu_nn : 0 ≤ V * u := mul_nonneg (by linarith) hu_pos.le
      calc (2 : ℝ) / 3 * (V * u) = (V * u) * ((2 : ℝ) / 3) := by ring
        _ ≤ (V * u) * Real.log u := mul_le_mul_of_nonneg_left hlog hVu_nn
        _ = V * Real.log u * u := by ring
    have h4 : (2 : ℝ) / 3 * (V * u) * u ≤ V * Real.log u * u * u :=
      mul_le_mul_of_nonneg_right h3 hu_pos.le
    nlinarith
  rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
    Real.rpow_natCast, pow_one]
  exact (Real.sqrt_sq (inv_nonneg.mpr hu_pos.le)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)

private lemma rpow_neg_le_half_exponent {n : ℕ} (hn : 1 ≤ n) {β m : ℕ} :
    (n : ℝ) ^ (-((β : ℝ) / (m : ℝ))) ≤ (n : ℝ) ^ (-((β : ℝ) / (2 * (m : ℝ)))) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  refine Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg β) hm_pos (by linarith)

private lemma rpow_sub_one_eq_neg_div {n : ℕ} (hn : 1 ≤ n) {β d : ℕ} (hβ : 1 ≤ β) :
    (n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) / (n : ℝ) =
      (n : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos : 0 < β + d := by omega
  have hsum_ne' : ((β : ℝ) + (d : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.cast_ne_zero.mpr hpos.ne' : ((β + d : ℕ) : ℝ) ≠ 0)
  calc (n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) / (n : ℝ)
      = (n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ) - 1) :=
        (Real.rpow_sub hn_pos _ _).symm
    _ = (n : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ))) := by
        congr 1; push_cast; field_simp [hsum_ne']; ring

private lemma sqrt_rpow_neg_div_eq {n : ℕ} (hn : 1 ≤ n) {β m : ℕ} :
    Real.sqrt ((n : ℝ) ^ (-((β : ℝ) / (m : ℝ)))) =
      (n : ℝ) ^ (-((β : ℝ) / (2 * (m : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
  congr 1; ring

end Helpers

/-! ### 2. Main Convergence Rate Theorems (Theorems 4.1 & 4.2) -/

section MainTheorems

/-- **Theorem 4.6 (`thm: rate_pf`, `main.tex:311-313`) — Convergence Rate of the PF Scheme**:
Under Condition 4.1 (`CondParamPF`), Condition 4.3 (`CondSievePF`), Condition 4.5 (`CondG`),
and `τ * exp(M_h + M_m) ≤ B`, let `(h_hat k ω, m_hat k ω, θ_hat k ω)` be an approximate
sieve maximum likelihood estimator in `pfSieveSpace p d β (sieveGridSize (n k) (β + d)) τ M_h M_m Θ`
with optimization slack `τ_sq k ≤ C_τ * (n k) ^ (-β / (β + d))` on i.i.d. observations
`X k i ~ pfObsMeasure F C P_Z h₀ m₀ θ₀` supported in `obsSupport d τ`. Then
$$d_{\mathsf{PF}}(\widehat{\phi}_n, \phi_0)
  = O_{\mathbb{P}}\!\left(n^{-\frac{\beta}{2\beta + 2d}} \log^2(n + 2)\right)
  = \widetilde{O}_{\mathbb{P}}\!\left(n^{-\frac{\beta}{2\beta + 2d}}\right).$$
-/
theorem pfSieveMLE_isBigOInProbability {ι : Type*} {d β p : ℕ} (hd : 1 ≤ d)
    {τ B M M_h M_m : ℝ} {Θ : Set ℝ} {F : FrailtyFamily Θ}
    {h₀ : ℝ → ℝ} {m₀ : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    (hp : CondParamPF d τ Θ β M h₀ m₀ θ₀)
    (hs : CondSievePF d τ β M p M_h M_m)
    (hG : CondG F B)
    (hB_exp : τ * Real.exp (M_h + M_m) ≤ B)
    (C : CensoringKernel d τ)
    (P_Z : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_Z]
    (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d)
    {Ω_prob : ι → Type*} [∀ k, MeasurableSpace (Ω_prob k)]
    {μ : ∀ k, Measure (Ω_prob k)}
    {n : ι → ℕ} (hn : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω_prob k → (ℝ × Bool) × EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ k i, Measurable (X k i))
    (hX_supp : ∀ k i ω, X k i ω ∈ obsSupport d τ)
    (h_indep : ∀ k, iIndepFun (X k) (μ k))
    (h_law : ∀ k i, (μ k).map (X k i) = pfObsMeasure F C P_Z h₀ m₀ θ₀)
    {φ_hat : ∀ k, Ω_prob k → (ℝ → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) × ℝ}
    (hφ_mem : ∀ k ω,
      φ_hat k ω ∈ pfSieveSpace p d β (sieveGridSize (n k) (β + d)) τ M_h M_m Θ)
    {τ_sq : ι → ℝ} (hτ_sq : ∀ k, 0 ≤ τ_sq k) {C_τ : ℝ} (hC_τ : 0 ≤ C_τ)
    (hτ_rate : ∀ k, τ_sq k ≤ C_τ * (n k : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ))))
    (hφ_max : ∀ k ω,
      ∀ h_π ∈ pfTimeSieve p d β (sieveGridSize (n k) (β + d)) τ M_h,
      ∀ m_π ∈ pfCovSieve p d β (sieveGridSize (n k) (β + d)) M_m,
      ∀ θ_π ∈ Θ,
        empiricalExpectation (fun i ↦ X k i ω) (pfLogLik F h_π m_π θ_π) ≤
          empiricalExpectation (fun i ↦ X k i ω)
            (pfLogLik F (φ_hat k ω).1 (φ_hat k ω).2.1 (φ_hat k ω).2.2) + τ_sq k) :
    IsBigOInProbability μ
      (fun k ω ↦ pfHellingerDist F C P_Z
        (φ_hat k ω).1 (φ_hat k ω).2.1 (φ_hat k ω).2.2 h₀ m₀ θ₀)
      (fun k ↦ (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d : ℕ) : ℝ))) *
        (Real.log ((n k : ℝ) + 2)) ^ 2) := by
  have : ∀ k, IsFiniteMeasure (μ k) := fun k ↦
    have := (h_indep k).isProbabilityMeasure; inferInstance
  have hβ : 1 ≤ β := hp.beta_pos
  have hp2 : 2 ≤ p := by have := hs.p_ge; omega
  have hMh0 : 0 ≤ M_h := hs.M_h_nonneg hp.M_nonneg
  have hMm0 : 0 ≤ M_m := hs.M_m_nonneg hp.M_nonneg
  have hτ0 : 0 ≤ τ := hp.tau_pos.le
  have hB0 : τ * Real.exp (2 * M) ≤ B := by
    have hM_le_Mh : M ≤ M_h := by
      have hsb := NeuralNetwork.bsplineTaylorSieveBound_apply 1 β p
        (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ τ) M
      have h1 : (1 : ℝ) ≤ 1 + ((p : ℝ) + 2) ^ 1 * ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ 1 *
          (2 * ((1 : ℕ) : ℝ) * (p : ℝ)) ^ β := le_add_of_nonneg_right (by positivity)
      have h2 : (1 : ℝ) ≤ ((1 + ∑ i : Fin 1, |(fun _ : Fin 1 ↦ τ) i - (0 : ℝ)|⁻¹) *
          (1 + ∑ i : Fin 1, |(fun _ : Fin 1 ↦ τ) i - (0 : ℝ)|)) ^ β :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)))
      have hle1 : M ≤ NeuralNetwork.bsplineTaylorSieveBound 1 β p (fun _ ↦ 0) (fun _ ↦ τ) M := by
        rw [hsb]; exact le_mul_of_one_le_left hp.M_nonneg (one_le_mul_of_one_le_of_one_le h1 h2)
      exact hle1.trans hs.M_h_ge
    have hM_le_Mm : M ≤ M_m := by
      have hsb := NeuralNetwork.bsplineTaylorSieveBound_apply d β p
        (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ 1) M
      have h1 : (1 : ℝ) ≤ 1 + ((p : ℝ) + 2) ^ d * ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d *
          (2 * (d : ℝ) * (p : ℝ)) ^ β := le_add_of_nonneg_right (by positivity)
      have h2 : (1 : ℝ) ≤ ((1 + ∑ i : Fin d, |(1 : ℝ) - (-1 : ℝ)|⁻¹) *
          (1 + ∑ i : Fin d, |(1 : ℝ) - (-1 : ℝ)|)) ^ β :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)))
      have hle2 : M ≤ NeuralNetwork.bsplineTaylorSieveBound d β p (fun _ ↦ -1) (fun _ ↦ 1) M := by
        rw [hsb]; exact le_mul_of_one_le_left hp.M_nonneg (one_le_mul_of_one_le_of_one_le h1 h2)
      exact hle2.trans hs.M_m_ge
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hτ0).trans hB_exp
  let P := pfObsMeasure F C P_Z h₀ m₀ θ₀
  let Ω_supp := obsSupport d τ
  have h_supp : P Ω_suppᶜ = 0 := pfObsMeasure_compl_obsSupport_eq_zero F C P_Z h₀ m₀ θ₀ hz
  let Θ_n : ι → Set ((ℝ → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) × ℝ) :=
    fun k ↦ pfSieveSpace p d β (sieveGridSize (n k) (β + d)) τ M_h M_m Θ
  let distPF : ((ℝ → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) × ℝ) →
      ((ℝ → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) × ℝ) → ℝ :=
    fun φ₁ φ₂ ↦ pfHellingerDist F C P_Z φ₁.1 φ₁.2.1 φ₁.2.2 φ₂.1 φ₂.2.1 φ₂.2.2
  let φ₀ : (ℝ → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) × ℝ := (h₀, m₀, θ₀)
  let l : ι → ((ℝ → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) × ℝ) →
      (ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun _ φ ↦ Ω_supp.indicator (pfLogLik F φ.1 φ.2.1 φ.2.2)
  have hg₀ : ∀ z ∈ unitCovariateBox d,
      ContinuousOn (F.g θ₀) (Set.Icc 0 (Real.exp (m₀ z) * pfCumBaseHazard h₀ τ)) :=
    fun z hzm ↦ continuousOn_g_pfCumBaseHazard_of_condG hG hp.theta_mem hτ0
      (fun t ht ↦ (le_abs_self _).trans (hp.abs_h_le ht))
      (fun z' hz' ↦ (le_abs_self _).trans (hp.abs_m_le hz')) (by rwa [← two_mul]) hzm
  have hg_sieve : ∀ k, ∀ φ ∈ Θ_n k, ∀ z ∈ unitCovariateBox d,
      ContinuousOn (F.g φ.2.2) (Set.Icc 0 (Real.exp (φ.2.1 z) * pfCumBaseHazard φ.1 τ)) :=
    fun k φ hφ z hzm ↦ by
      dsimp [Θ_n] at hφ
      rw [pfSieveSpace_def] at hφ
      exact continuousOn_g_pfCumBaseHazard_of_condG hG hφ.2.2 hτ0
        (fun t ht ↦ (le_abs_self _).trans (pfTimeSieve_abs_le hp.tau_pos hp2 hφ.1 ht))
        (fun z' hz' ↦ (le_abs_self _).trans (pfCovSieve_abs_le hp2 hφ.2.1 hz')) hB_exp hzm
  have hl_meas₀ : ∀ k, Measurable (l k φ₀) := fun _ ↦
    measurable_indicator_obsSupport_pfLogLik F hp.theta_mem hτ0 hp.h_cont hp.m_cont hg₀
  have hl_meas : ∀ k, ∀ φ ∈ Θ_n k, Measurable (l k φ) := fun k φ hφ ↦ by
    have hφ' := hφ; dsimp [Θ_n] at hφ'; rw [pfSieveSpace_def] at hφ'
    exact measurable_indicator_obsSupport_pfLogLik F hφ'.2.2 hτ0
      (pfTimeSieve_continuousOn hp2 hφ'.1) (pfCovSieve_continuous hp2 hφ'.2.1).continuousOn
      (hg_sieve k φ hφ)
  let B_diff : ℝ := pfLogLikBound (condGBound hG) M M + pfLogLikBound (condGBound hG) M_h M_m + 1
  have hB_diff_pos : 0 < B_diff := by
    dsimp [B_diff]; rw [pfLogLikBound_def, pfLogLikBound_def]
    have := condGBound_nonneg hG; have := hp.M_nonneg; linarith
  have hl_bdd_raw : ∀ k, ∀ φ ∈ Θ_n k, ∀ obs ∈ Ω_supp,
      |pfLogLik F φ.1 φ.2.1 φ.2.2 obs - pfLogLik F h₀ m₀ θ₀ obs| ≤ B_diff :=
        fun k φ hφ obs hobs ↦ by
    have hφ' := hφ; dsimp [Θ_n] at hφ'; rw [pfSieveSpace_def] at hφ'
    have h1 := abs_pfLogLik_le hG hφ'.2.2 (fun t ht ↦ pfTimeSieve_abs_le hp.tau_pos hp2 hφ'.1 ht)
      (fun z hzm ↦ pfCovSieve_abs_le hp2 hφ'.2.1 hzm) hB_exp hobs
    have h2 := abs_pfLogLik_le_of_condParamPF hp hG hB0 hobs
    calc |pfLogLik F φ.1 φ.2.1 φ.2.2 obs - pfLogLik F h₀ m₀ θ₀ obs|
        ≤ |pfLogLik F φ.1 φ.2.1 φ.2.2 obs| + |pfLogLik F h₀ m₀ θ₀ obs| := abs_sub _ _
      _ ≤ pfLogLikBound (condGBound hG) M_h M_m + pfLogLikBound (condGBound hG) M M :=
          add_le_add h1 h2
      _ ≤ B_diff := by dsimp [B_diff]; linarith
  have hl_bdd : ∀ k, ∀ φ ∈ Θ_n k, ∀ obs ∈ Ω_supp, |l k φ obs - l k φ₀ obs| ≤ B_diff :=
    fun k φ hφ obs hobs ↦ by
      dsimp [l]; rw [Set.indicator_of_mem hobs, Set.indicator_of_mem hobs]
      exact hl_bdd_raw k φ hφ obs hobs
  have hl_ae : ∀ k, ∀ φ : (ℝ → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) × ℝ,
      l k φ =ᵐ[P] pfLogLik F φ.1 φ.2.1 φ.2.2 := fun _ φ ↦ by
    filter_upwards [ae_iff.mpr h_supp] with obs hobs
    exact Set.indicator_of_mem hobs _
  have h_sep : ∀ k, ∀ φ ∈ Θ_n k, 1 * (distPF φ φ₀) ^ 2 ≤ ∫ obs, (l k φ₀ obs - l k φ obs) ∂P :=
    fun k φ hφ ↦ by
      have hφ' := hφ; dsimp [Θ_n] at hφ'; rw [pfSieveSpace_def] at hφ'
      rw [one_mul, integral_congr_ae (show (fun obs ↦ l k φ₀ obs - l k φ obs) =ᵐ[P]
        fun obs ↦ pfLogLik F φ₀.1 φ₀.2.1 φ₀.2.2 obs - pfLogLik F φ.1 φ.2.1 φ.2.2 obs from
        (hl_ae k φ₀).sub (hl_ae k φ))]
      exact pfHellingerDist_sq_le_integral_sub F C P_Z hz hp.theta_mem hφ'.2.2 hτ0
        hp.h_cont (pfTimeSieve_continuousOn hp2 hφ'.1)
        hp.m_cont (pfCovSieve_continuous hp2 hφ'.2.1).continuousOn hg₀ (hg_sieve k φ hφ)
  have h_var : ∀ k, ∀ φ ∈ Θ_n k,
      ∫ obs, (l k φ₀ obs - l k φ obs) ^ 2 ∂P ≤ (4 * Real.exp B_diff) * (distPF φ φ₀) ^ 2 :=
    fun k φ hφ ↦ by
      have hφ' := hφ; dsimp [Θ_n] at hφ'; rw [pfSieveSpace_def] at hφ'
      rw [integral_congr_ae (show (fun obs ↦ (l k φ₀ obs - l k φ obs) ^ 2) =ᵐ[P]
        fun obs ↦ (pfLogLik F φ₀.1 φ₀.2.1 φ₀.2.2 obs - pfLogLik F φ.1 φ.2.1 φ.2.2 obs) ^ 2 from
        ((hl_ae k φ₀).sub (hl_ae k φ)).fun_comp fun y : ℝ ↦ y ^ 2)]
      exact integral_sq_sub_pfLogLik_le F C P_Z hz hp.theta_mem hφ'.2.2 hτ0
        hp.h_cont (pfTimeSieve_continuousOn hp2 hφ'.1)
        hp.m_cont (pfCovSieve_continuous hp2 hφ'.2.1).continuousOn hg₀ (hg_sieve k φ hφ)
        fun obs hobs ↦ by rw [abs_sub_comm]; exact hl_bdd_raw k φ hφ obs hobs
  have happrox : ∀ k, ∃ π_k ∈ Θ_n k,
      distPF π_k φ₀ ≤ pfApproxRateConst d β p τ M M_h M_m (condGBound hG) *
        (n k : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ))) := fun k ↦ by
    obtain ⟨h_s, m_s, hh_s, hm_s, hdist⟩ :=
      exists_pfSieve_approx_rate hd hp hs hG hB_exp C P_Z hz (hn k)
    exact ⟨(h_s, m_s, θ₀), by
      dsimp [Θ_n]; rw [pfSieveSpace_def]; exact ⟨hh_s, hm_s, hp.theta_mem⟩, hdist⟩
  choose π_n hπ_mem hπ_dist using happrox
  let C_app : ℝ := pfApproxRateConst d β p τ M M_h M_m (condGBound hG)
  have hC_app_pos : 0 < C_app :=
    pfApproxRateConst_pos d β p hτ0 hp.M_nonneg M_h M_m (condGBound hG) (condGBound_nonneg hG)
  let C_bias : ℝ := 2 * Real.exp (B_diff / 2) * C_app
  have hC_bias_pos : 0 < C_bias := by dsimp [C_bias]; positivity
  let η_d : ι → ℝ := fun k ↦ C_app * (n k : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ)))
  let η_sq : ι → ℝ := fun k ↦ C_bias * (n k : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ)))
  have hπ_bias : ∀ k, ∫ obs, (l k φ₀ obs - l k (π_n k) obs) ∂P ≤ η_sq k := fun k ↦ by
    have hπ' := hπ_mem k; dsimp [Θ_n] at hπ'; rw [pfSieveSpace_def] at hπ'
    rw [integral_congr_ae (show (fun obs ↦ l k φ₀ obs - l k (π_n k) obs) =ᵐ[P]
      fun obs ↦ pfLogLik F φ₀.1 φ₀.2.1 φ₀.2.2 obs -
        pfLogLik F (π_n k).1 (π_n k).2.1 (π_n k).2.2 obs from
      (hl_ae k φ₀).sub (hl_ae k (π_n k)))]
    have habs := abs_integral_sub_pfLogLik_le F C P_Z hz hp.theta_mem hπ'.2.2 hτ0
      hp.h_cont (pfTimeSieve_continuousOn hp2 hπ'.1)
      hp.m_cont (pfCovSieve_continuous hp2 hπ'.2.1).continuousOn hg₀ (hg_sieve k (π_n k) (hπ_mem k))
      fun obs hobs ↦ by rw [abs_sub_comm]; exact hl_bdd_raw k (π_n k) (hπ_mem k) obs hobs
    have h2exp : 0 ≤ 2 * Real.exp (B_diff / 2) := by positivity
    exact (le_abs_self _).trans (habs.trans (by
      dsimp [η_sq, C_bias]
      calc 2 * Real.exp (B_diff / 2) * pfHellingerDist F C P_Z (π_n k).1 (π_n k).2.1
            (π_n k).2.2 h₀ m₀ θ₀
          ≤ 2 * Real.exp (B_diff / 2) *
              (pfApproxRateConst d β p τ M M_h M_m (condGBound hG) *
                (n k : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hπ_dist k) h2exp
        _ = 2 * Real.exp (B_diff / 2) * C_app * (n k : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ))) :=
            by dsimp [C_app]; ring))
  have hθ_max : ∀ k ω, empiricalExpectation (fun i ↦ X k i ω) (l k (π_n k)) ≤
      empiricalExpectation (fun i ↦ X k i ω) (l k (φ_hat k ω)) + τ_sq k := fun k ω ↦ by
    have hπ' : π_n k ∈ pfSieveSpace p d β (sieveGridSize (n k) (β + d)) τ M_h M_m Θ := hπ_mem k
    rw [pfSieveSpace_def] at hπ'
    have heq1 : empiricalExpectation (fun i ↦ X k i ω) (l k (π_n k)) =
        empiricalExpectation (fun i ↦ X k i ω)
          (pfLogLik F (π_n k).1 (π_n k).2.1 (π_n k).2.2) := by
      simp only [empiricalExpectation_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (hX_supp k i ω) _
    have heq2 : empiricalExpectation (fun i ↦ X k i ω) (l k (φ_hat k ω)) =
        empiricalExpectation (fun i ↦ X k i ω)
          (pfLogLik F (φ_hat k ω).1 (φ_hat k ω).2.1 (φ_hat k ω).2.2) := by
      simp only [empiricalExpectation_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (hX_supp k i ω) _
    rw [heq1, heq2]; exact hφ_max k ω _ hπ'.1 _ hπ'.2.1 _ hπ'.2.2
  obtain ⟨C_V, C_ent, hC_V, hC_ent, hent_pf⟩ :=
    pf_log_uniformBracketingNumber_le hd hβ hp2 hG hp.tau_pos hMh0 hMm0 hB_exp
  let V : ι → ℝ := fun k ↦ pfBracketingEntropyDim C_V d β (n k)
  let r_sw : ι → ℝ := fun k ↦ max (Real.sqrt (η_sq k + τ_sq k))
    (max (η_d k) (Real.sqrt (V k * Real.log ((n k : ℝ) + 2) / (n k : ℝ))))
  have hrate_sw : IsBigOInProbability μ (fun k ω ↦ distPF (φ_hat k ω) φ₀) r_sw :=
    isBigOInProbability_sieveMaximizer_of_log_bracketing
      (fun k ↦ Nat.zero_lt_of_lt (hn k)) hX_meas h_indep h_law h_supp
      distPF φ₀ Θ_n (fun _ _ _ ↦ pfHellingerDist_nonneg _ _ _ _ _ _ _ _ _)
      hl_meas₀ hl_meas hB_diff_pos zero_lt_one (by positivity) hl_bdd h_sep h_var
      hπ_mem (fun k ↦ by dsimp [η_sq]; positivity) hτ_sq hπ_bias hπ_dist
      hφ_mem hθ_max (fun k ↦ one_le_pfBracketingEntropyDim hC_V d β (hn k))
      hC_ent zero_lt_one
      (fun k δ hδ ↦ by
        dsimp [l, Θ_n]
        rw [uniformBracketingNumber_image_indicator]
        exact (hent_pf (n k) (hn k) δ hδ).1)
      (fun k δ hδ ↦ by
        dsimp [l, Θ_n, V]
        rw [uniformBracketingNumber_image_indicator]
        exact (hent_pf (n k) (hn k) δ hδ).2)
      (fun k ↦ (rpow_neg_inv_add_two_le_sqrt_entropy (hn k)
        (one_le_pfBracketingEntropyDim hC_V d β (hn k))).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  let r_target : ι → ℝ := fun k ↦
    (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d : ℕ) : ℝ))) * (Real.log ((n k : ℝ) + 2)) ^ 2
  let C_rate : ℝ := max (Real.sqrt (C_bias + C_τ)) (max C_app (Real.sqrt C_V)) + 1
  have hC_rate_pos : 0 < C_rate := by dsimp [C_rate]; positivity
  refine isBigOInProbability_of_rate_le
    (fun k ↦ (rpow_pos_of_pos (by positivity) _).trans_le
      ((rpow_neg_inv_add_two_le_sqrt_entropy (hn k)
        (one_le_pfBracketingEntropyDim hC_V d β (hn k))).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    (fun k ↦ mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hn k)) _)
      (sq_pos_of_pos (by linarith [one_le_log_add_two' (hn k)])))
    hC_rate_pos (fun k ↦ ?_) hrate_sw
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hn k)
  have hlog1 : (1 : ℝ) ≤ Real.log ((n k : ℝ) + 2) := one_le_log_add_two' (hn k)
  have hlog2 : (1 : ℝ) ≤ (Real.log ((n k : ℝ) + 2)) ^ 2 := one_le_pow₀ hlog1
  have hrpow_pos : 0 < (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d : ℕ) : ℝ))) :=
    Real.rpow_pos_of_pos hn_pos _
  have h_one_le_log2 : (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d : ℕ) : ℝ))) ≤ r_target k := by
    dsimp [r_target]; nlinarith
  have hterm1 : Real.sqrt (η_sq k + τ_sq k) ≤ C_rate * r_target k := by
    have hsum : η_sq k + τ_sq k ≤
      (C_bias + C_τ) * (n k : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ))) := by
      dsimp [η_sq]; linarith [hτ_rate k]
    calc Real.sqrt (η_sq k + τ_sq k)
        ≤ Real.sqrt ((C_bias + C_τ) * (n k : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ)))) :=
          Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (C_bias + C_τ) * (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d : ℕ) : ℝ))) := by
          rw [Real.sqrt_mul (by positivity), sqrt_rpow_neg_div_eq (hn k)]
      _ ≤ C_rate * r_target k :=
          mul_le_mul (by
            change Real.sqrt (C_bias + C_τ) ≤
              max (Real.sqrt (C_bias + C_τ)) (max C_app (Real.sqrt C_V)) + 1
            linarith [le_max_left (Real.sqrt (C_bias + C_τ)) (max C_app (Real.sqrt C_V))])
            h_one_le_log2 hrpow_pos.le hC_rate_pos.le
  have hterm2 : η_d k ≤ C_rate * r_target k := by
    calc η_d k = C_app * (n k : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ))) := rfl
      _ ≤ C_app * (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_half_exponent (hn k)) hC_app_pos.le
      _ ≤ C_rate * r_target k :=
          mul_le_mul (by
            have h1 : C_app ≤ max C_app (Real.sqrt C_V) := le_max_left _ _
            have h2 := h1.trans (le_max_right (Real.sqrt (C_bias + C_τ)) _)
            dsimp [C_rate]; linarith) h_one_le_log2 hrpow_pos.le hC_rate_pos.le
  have hterm3 : Real.sqrt (V k * Real.log ((n k : ℝ) + 2) / (n k : ℝ)) ≤ C_rate * r_target k := by
    have hV_eq : V k * Real.log ((n k : ℝ) + 2) / (n k : ℝ) =
        C_V * (n k : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ))) *
          ((Real.log ((n k : ℝ) + 2)) ^ 2) ^ 2 := by
      dsimp [V]; rw [pfBracketingEntropyDim_def]
      calc C_V * (n k : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) *
            (Real.log ((n k : ℝ) + 2)) ^ 3 * Real.log ((n k : ℝ) + 2) / (n k : ℝ)
          = C_V * ((n k : ℝ) ^ ((d : ℝ) / ((β + d : ℕ) : ℝ)) / (n k : ℝ)) *
              ((Real.log ((n k : ℝ) + 2)) ^ 2) ^ 2 := by ring
        _ = C_V * (n k : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ))) *
              ((Real.log ((n k : ℝ) + 2)) ^ 2) ^ 2 := by rw [rpow_sub_one_eq_neg_div (hn k) hβ]
    rw [hV_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      sqrt_rpow_neg_div_eq (hn k), Real.sqrt_sq (sq_nonneg _)]
    have hle_V : Real.sqrt C_V ≤ C_rate := by
      have h1 : Real.sqrt C_V ≤ max C_app (Real.sqrt C_V) := le_max_right _ _
      have h2 := h1.trans (le_max_right (Real.sqrt (C_bias + C_τ)) _)
      dsimp [C_rate]; linarith
    dsimp [r_target]; nlinarith [mul_nonneg hrpow_pos.le (sq_nonneg (Real.log ((n k : ℝ) + 2)))]
  exact max_le hterm1 (max_le hterm2 hterm3)

/-- **Theorem 4.7 (`thm: rate_fn`, `main.tex:314-316`) — Convergence Rate of the FN Scheme**:
Under Condition 4.2 (`CondParamFN`), Condition 4.4 (`CondSieveFN`), Condition 4.5 (`CondG`),
and `τ * exp M_ν ≤ B`, let `(ν_hat k ω, θ_hat k ω)` be an approximate sieve maximum
likelihood estimator in `fnSieveSpace p d β (sieveGridSize (n k) (β + d + 1)) τ M_ν Θ`
with optimization slack `τ_sq k ≤ C_τ * (n k) ^ (-β / (β + d + 1))` on i.i.d. observations
`X k i ~ fnObsMeasure F C P_Z ν₀ θ₀` supported in `obsSupport d τ`. Then
$$d_{\mathsf{FN}}(\widehat{\psi}_n, \psi_0)
  = O_{\mathbb{P}}\!\left(n^{-\frac{\beta}{2\beta + 2d + 2}} \log^2(n + 2)\right)
  = \widetilde{O}_{\mathbb{P}}\!\left(n^{-\frac{\beta}{2\beta + 2d + 2}}\right).$$
-/
theorem fnSieveMLE_isBigOInProbability {ι : Type*} (d : ℕ) {β p : ℕ}
    {τ B M M_ν : ℝ} {Θ : Set ℝ} {F : FrailtyFamily Θ}
    {ν₀ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    (hp : CondParamFN d τ Θ β M ν₀ θ₀)
    (hs : CondSieveFN d τ β M p M_ν)
    (hG : CondG F B)
    (hB_exp : τ * Real.exp M_ν ≤ B)
    (C : CensoringKernel d τ)
    (P_Z : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_Z]
    (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d)
    {Ω_prob : ι → Type*} [∀ k, MeasurableSpace (Ω_prob k)]
    {μ : ∀ k, Measure (Ω_prob k)}
    {n : ι → ℕ} (hn : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω_prob k → (ℝ × Bool) × EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ k i, Measurable (X k i))
    (hX_supp : ∀ k i ω, X k i ω ∈ obsSupport d τ)
    (h_indep : ∀ k, iIndepFun (X k) (μ k))
    (h_law : ∀ k i, (μ k).map (X k i) = fnObsMeasure F C P_Z ν₀ θ₀)
    {ψ_hat : ∀ k, Ω_prob k → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × ℝ}
    (hψ_mem : ∀ k ω,
      ψ_hat k ω ∈ fnSieveSpace p d β (sieveGridSize (n k) (β + d + 1)) τ M_ν Θ)
    {τ_sq : ι → ℝ} (hτ_sq : ∀ k, 0 ≤ τ_sq k) {C_τ : ℝ} (hC_τ : 0 ≤ C_τ)
    (hτ_rate : ∀ k, τ_sq k ≤ C_τ * (n k : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ))))
    (hψ_max : ∀ k ω,
      ∀ ν_π ∈ fnSieve p d β (sieveGridSize (n k) (β + d + 1)) τ M_ν,
      ∀ θ_π ∈ Θ,
        empiricalExpectation (fun i ↦ X k i ω) (fnLogLik F ν_π θ_π) ≤
          empiricalExpectation (fun i ↦ X k i ω)
            (fnLogLik F (ψ_hat k ω).1 (ψ_hat k ω).2) + τ_sq k) :
    IsBigOInProbability μ
      (fun k ω ↦ fnHellingerDist F C P_Z (ψ_hat k ω).1 (ψ_hat k ω).2 ν₀ θ₀)
      (fun k ↦ (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d + 1 : ℕ) : ℝ))) *
        (Real.log ((n k : ℝ) + 2)) ^ 2) := by
  have : ∀ k, IsFiniteMeasure (μ k) := fun k ↦
    have := (h_indep k).isProbabilityMeasure; inferInstance
  have hβ : 1 ≤ β := hp.beta_pos
  have hp2 : 2 ≤ p := by have := hs.p_ge; omega
  have hMν0 : 0 ≤ M_ν := hs.M_nu_nonneg hp.M_nonneg
  have hτ0 : 0 ≤ τ := hp.tau_pos.le
  have hB0 : τ * Real.exp M ≤ B := by
    have hM_le_Mν : M ≤ M_ν := by
      have hsb := NeuralNetwork.bsplineTaylorSieveBound_apply (d + 1) β p
        (Fin.cons 0 (fun _ : Fin d ↦ -1)) (Fin.cons τ (fun _ : Fin d ↦ 1)) M
      have h1 : (1 : ℝ) ≤ 1 + ((p : ℝ) + 2) ^ (d + 1) *
          ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ (d + 1) *
          (2 * ((d + 1 : ℕ) : ℝ) * (p : ℝ)) ^ β := le_add_of_nonneg_right (by positivity)
      have h2 : (1 : ℝ) ≤ ((1 + ∑ i : Fin (d + 1),
          |(Fin.cons (α := fun _ ↦ ℝ) τ (fun _ : Fin d ↦ 1)) i -
            (Fin.cons (α := fun _ ↦ ℝ) 0 (fun _ : Fin d ↦ -1)) i|⁻¹) *
          (1 + ∑ i : Fin (d + 1),
          |(Fin.cons (α := fun _ ↦ ℝ) τ (fun _ : Fin d ↦ 1)) i -
            (Fin.cons (α := fun _ ↦ ℝ) 0 (fun _ : Fin d ↦ -1)) i|)) ^ β :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)))
      have hle : M ≤ NeuralNetwork.bsplineTaylorSieveBound (d + 1) β p
          (Fin.cons 0 (fun _ : Fin d ↦ -1)) (Fin.cons τ (fun _ : Fin d ↦ 1)) M := by
        rw [hsb]; exact le_mul_of_one_le_left hp.M_nonneg (one_le_mul_of_one_le_of_one_le h1 h2)
      exact hle.trans hs.M_nu_ge
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hM_le_Mν) hτ0).trans hB_exp
  let P := fnObsMeasure F C P_Z ν₀ θ₀
  let Ω_supp := obsSupport d τ
  have h_supp : P Ω_suppᶜ = 0 := fnObsMeasure_compl_obsSupport_eq_zero F C P_Z ν₀ θ₀ hz
  let Θ_n : ι → Set ((ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × ℝ) :=
    fun k ↦ fnSieveSpace p d β (sieveGridSize (n k) (β + d + 1)) τ M_ν Θ
  let distFN : ((ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × ℝ) →
      ((ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × ℝ) → ℝ :=
    fun ψ₁ ψ₂ ↦ fnHellingerDist F C P_Z ψ₁.1 ψ₁.2 ψ₂.1 ψ₂.2
  let ψ₀ : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × ℝ := (ν₀, θ₀)
  let l : ι → ((ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × ℝ) →
      (ℝ × Bool) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun _ ψ ↦ Ω_supp.indicator (fnLogLik F ψ.1 ψ.2)
  have hg₀ : ∀ z ∈ unitCovariateBox d,
      ContinuousOn (F.g θ₀) (Set.Icc 0 (fnCumHazard ν₀ τ z)) :=
    fun z hzm ↦ continuousOn_g_fnCumHazard_of_condG hG hp.theta_mem hτ0
      (fun q hq ↦ (le_abs_self _).trans (hp.abs_nu_le hq)) hB0 hzm
  have hg_sieve : ∀ k, ∀ ψ ∈ Θ_n k, ∀ z ∈ unitCovariateBox d,
      ContinuousOn (F.g ψ.2) (Set.Icc 0 (fnCumHazard ψ.1 τ z)) :=
    fun k ψ hψ z hzm ↦ by
      dsimp [Θ_n] at hψ
      rw [fnSieveSpace_def] at hψ
      exact continuousOn_g_fnCumHazard_of_condG hG hψ.2 hτ0
        (fun q hq ↦ (le_abs_self _).trans (fnSieve_abs_le hp.tau_pos hp2 hψ.1 hq)) hB_exp hzm
  have hl_meas₀ : ∀ k, Measurable (l k ψ₀) := fun _ ↦
    measurable_indicator_obsSupport_fnLogLik F hp.theta_mem hτ0 hp.nu_cont hg₀
  have hl_meas : ∀ k, ∀ ψ ∈ Θ_n k, Measurable (l k ψ) := fun k ψ hψ ↦ by
    have hψ' := hψ; dsimp [Θ_n] at hψ'; rw [fnSieveSpace_def] at hψ'
    exact measurable_indicator_obsSupport_fnLogLik F hψ'.2 hτ0
      (fnSieve_continuousOn hp2 hψ'.1) (hg_sieve k ψ hψ)
  let B_diff : ℝ := fnLogLikBound (condGBound hG) M + fnLogLikBound (condGBound hG) M_ν + 1
  have hB_diff_pos : 0 < B_diff := by
    dsimp [B_diff]; rw [fnLogLikBound_def, fnLogLikBound_def]
    have := condGBound_nonneg hG; have := hp.M_nonneg; linarith
  have hl_bdd_raw : ∀ k, ∀ ψ ∈ Θ_n k, ∀ obs ∈ Ω_supp,
      |fnLogLik F ψ.1 ψ.2 obs - fnLogLik F ν₀ θ₀ obs| ≤ B_diff := fun k ψ hψ obs hobs ↦ by
    have hψ' := hψ; dsimp [Θ_n] at hψ'; rw [fnSieveSpace_def] at hψ'
    have h1 := abs_fnLogLik_le hG hψ'.2 (fun q hq ↦ fnSieve_abs_le hp.tau_pos hp2 hψ'.1 hq)
      hB_exp hobs
    have h2 := abs_fnLogLik_le_of_condParamFN hp hG hB0 hobs
    calc |fnLogLik F ψ.1 ψ.2 obs - fnLogLik F ν₀ θ₀ obs|
        ≤ |fnLogLik F ψ.1 ψ.2 obs| + |fnLogLik F ν₀ θ₀ obs| := abs_sub _ _
      _ ≤ fnLogLikBound (condGBound hG) M_ν + fnLogLikBound (condGBound hG) M := add_le_add h1 h2
      _ ≤ B_diff := by dsimp [B_diff]; linarith
  have hl_bdd : ∀ k, ∀ ψ ∈ Θ_n k, ∀ obs ∈ Ω_supp, |l k ψ obs - l k ψ₀ obs| ≤ B_diff :=
    fun k ψ hψ obs hobs ↦ by
      dsimp [l]; rw [Set.indicator_of_mem hobs, Set.indicator_of_mem hobs]
      exact hl_bdd_raw k ψ hψ obs hobs
  have hl_ae : ∀ k, ∀ ψ : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) × ℝ,
      l k ψ =ᵐ[P] fnLogLik F ψ.1 ψ.2 := fun _ ψ ↦ by
    filter_upwards [ae_iff.mpr h_supp] with obs hobs
    exact Set.indicator_of_mem hobs _
  have h_sep : ∀ k, ∀ ψ ∈ Θ_n k, 1 * (distFN ψ ψ₀) ^ 2 ≤ ∫ obs, (l k ψ₀ obs - l k ψ obs) ∂P :=
    fun k ψ hψ ↦ by
      have hψ' := hψ; dsimp [Θ_n] at hψ'; rw [fnSieveSpace_def] at hψ'
      rw [one_mul, integral_congr_ae (show (fun obs ↦ l k ψ₀ obs - l k ψ obs) =ᵐ[P]
        fun obs ↦ fnLogLik F ψ₀.1 ψ₀.2 obs - fnLogLik F ψ.1 ψ.2 obs from
        (hl_ae k ψ₀).sub (hl_ae k ψ))]
      exact fnHellingerDist_sq_le_integral_sub F C P_Z hz hp.theta_mem hψ'.2 hτ0
        hp.nu_cont (fnSieve_continuousOn hp2 hψ'.1) hg₀ (hg_sieve k ψ hψ)
  have h_var : ∀ k, ∀ ψ ∈ Θ_n k,
      ∫ obs, (l k ψ₀ obs - l k ψ obs) ^ 2 ∂P ≤ (4 * Real.exp B_diff) * (distFN ψ ψ₀) ^ 2 :=
    fun k ψ hψ ↦ by
      have hψ' := hψ; dsimp [Θ_n] at hψ'; rw [fnSieveSpace_def] at hψ'
      rw [integral_congr_ae (show (fun obs ↦ (l k ψ₀ obs - l k ψ obs) ^ 2) =ᵐ[P]
        fun obs ↦ (fnLogLik F ψ₀.1 ψ₀.2 obs - fnLogLik F ψ.1 ψ.2 obs) ^ 2 from
        ((hl_ae k ψ₀).sub (hl_ae k ψ)).fun_comp fun y : ℝ ↦ y ^ 2)]
      exact integral_sq_sub_fnLogLik_le F C P_Z hz hp.theta_mem hψ'.2 hτ0
        hp.nu_cont (fnSieve_continuousOn hp2 hψ'.1) hg₀ (hg_sieve k ψ hψ)
        fun obs hobs ↦ by rw [abs_sub_comm]; exact hl_bdd_raw k ψ hψ obs hobs
  have happrox : ∀ k, ∃ π_k ∈ Θ_n k,
      distFN π_k ψ₀ ≤ fnApproxRateConst d β p τ M M_ν (condGBound hG) *
        (n k : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ))) := fun k ↦ by
    obtain ⟨ν_s, hν_s, hdist⟩ :=
      exists_fnSieve_approx_rate d hp hs hG hB_exp C P_Z hz (hn k)
    exact ⟨(ν_s, θ₀), by dsimp [Θ_n]; rw [fnSieveSpace_def]; exact ⟨hν_s, hp.theta_mem⟩, hdist⟩
  choose π_n hπ_mem hπ_dist using happrox
  let C_app : ℝ := fnApproxRateConst d β p τ M M_ν (condGBound hG)
  have hC_app_pos : 0 < C_app :=
    fnApproxRateConst_pos d β p hτ0 hp.M_nonneg M_ν (condGBound hG) (condGBound_nonneg hG)
  let C_bias : ℝ := 2 * Real.exp (B_diff / 2) * C_app
  have hC_bias_pos : 0 < C_bias := by dsimp [C_bias]; positivity
  let η_d : ι → ℝ := fun k ↦ C_app * (n k : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ)))
  let η_sq : ι → ℝ := fun k ↦ C_bias * (n k : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ)))
  have hπ_bias : ∀ k, ∫ obs, (l k ψ₀ obs - l k (π_n k) obs) ∂P ≤ η_sq k := fun k ↦ by
    have hπ' : π_n k ∈ fnSieveSpace p d β (sieveGridSize (n k) (β + d + 1)) τ M_ν Θ := hπ_mem k
    rw [fnSieveSpace_def] at hπ'
    rw [integral_congr_ae (show (fun obs ↦ l k ψ₀ obs - l k (π_n k) obs) =ᵐ[P]
      fun obs ↦ fnLogLik F ψ₀.1 ψ₀.2 obs - fnLogLik F (π_n k).1 (π_n k).2 obs from
      (hl_ae k ψ₀).sub (hl_ae k (π_n k)))]
    have habs := abs_integral_sub_fnLogLik_le F C P_Z hz hp.theta_mem hπ'.2 hτ0
      hp.nu_cont (fnSieve_continuousOn hp2 hπ'.1) hg₀ (hg_sieve k (π_n k) (hπ_mem k))
      fun obs hobs ↦ by rw [abs_sub_comm]; exact hl_bdd_raw k (π_n k) (hπ_mem k) obs hobs
    have h2exp : 0 ≤ 2 * Real.exp (B_diff / 2) := by positivity
    exact (le_abs_self _).trans (habs.trans (by
      dsimp [η_sq, C_bias]
      calc 2 * Real.exp (B_diff / 2) * fnHellingerDist F C P_Z (π_n k).1 (π_n k).2 ν₀ θ₀
          ≤ 2 * Real.exp (B_diff / 2) *
              (fnApproxRateConst d β p τ M M_ν (condGBound hG) *
                (n k : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hπ_dist k) h2exp
        _ = 2 * Real.exp (B_diff / 2) * C_app *
              (n k : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ))) := by dsimp [C_app]; ring))
  have hθ_max : ∀ k ω, empiricalExpectation (fun i ↦ X k i ω) (l k (π_n k)) ≤
      empiricalExpectation (fun i ↦ X k i ω) (l k (ψ_hat k ω)) + τ_sq k := fun k ω ↦ by
    have hπ' : π_n k ∈ fnSieveSpace p d β (sieveGridSize (n k) (β + d + 1)) τ M_ν Θ := hπ_mem k
    rw [fnSieveSpace_def] at hπ'
    have heq1 : empiricalExpectation (fun i ↦ X k i ω) (l k (π_n k)) =
        empiricalExpectation (fun i ↦ X k i ω) (fnLogLik F (π_n k).1 (π_n k).2) := by
      simp only [empiricalExpectation_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (hX_supp k i ω) _
    have heq2 : empiricalExpectation (fun i ↦ X k i ω) (l k (ψ_hat k ω)) =
        empiricalExpectation (fun i ↦ X k i ω) (fnLogLik F (ψ_hat k ω).1 (ψ_hat k ω).2) := by
      simp only [empiricalExpectation_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (hX_supp k i ω) _
    rw [heq1, heq2]; exact hψ_max k ω _ hπ'.1 _ hπ'.2
  obtain ⟨C_V, C_ent, hC_V, hC_ent, hent_fn⟩ :=
    fn_log_uniformBracketingNumber_le d hβ hp2 hG hp.tau_pos hMν0 hB_exp
  let V : ι → ℝ := fun k ↦ fnBracketingEntropyDim C_V d β (n k)
  let r_sw : ι → ℝ := fun k ↦ max (Real.sqrt (η_sq k + τ_sq k))
    (max (η_d k) (Real.sqrt (V k * Real.log ((n k : ℝ) + 2) / (n k : ℝ))))
  have hrate_sw : IsBigOInProbability μ (fun k ω ↦ distFN (ψ_hat k ω) ψ₀) r_sw :=
    isBigOInProbability_sieveMaximizer_of_log_bracketing
      (fun k ↦ Nat.zero_lt_of_lt (hn k)) hX_meas h_indep h_law h_supp
      distFN ψ₀ Θ_n (fun _ _ _ ↦ fnHellingerDist_nonneg _ _ _ _ _ _ _)
      hl_meas₀ hl_meas hB_diff_pos zero_lt_one (by positivity) hl_bdd h_sep h_var
      hπ_mem (fun k ↦ by dsimp [η_sq]; positivity) hτ_sq hπ_bias hπ_dist
      hψ_mem hθ_max (fun k ↦ one_le_fnBracketingEntropyDim hC_V d β (hn k))
      hC_ent zero_lt_one
      (fun k δ hδ ↦ by
        dsimp [l, Θ_n]
        rw [uniformBracketingNumber_image_indicator]
        exact (hent_fn (n k) (hn k) δ hδ).1)
      (fun k δ hδ ↦ by
        dsimp [l, Θ_n, V]
        rw [uniformBracketingNumber_image_indicator]
        exact (hent_fn (n k) (hn k) δ hδ).2)
      (fun k ↦ (rpow_neg_inv_add_two_le_sqrt_entropy (hn k)
        (one_le_fnBracketingEntropyDim hC_V d β (hn k))).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  let r_target : ι → ℝ := fun k ↦
    (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d + 1 : ℕ) : ℝ))) * (Real.log ((n k : ℝ) + 2)) ^ 2
  let C_rate : ℝ := max (Real.sqrt (C_bias + C_τ)) (max C_app (Real.sqrt C_V)) + 1
  have hC_rate_pos : 0 < C_rate := by dsimp [C_rate]; positivity
  refine isBigOInProbability_of_rate_le
    (fun k ↦ (rpow_pos_of_pos (by positivity) _).trans_le
      ((rpow_neg_inv_add_two_le_sqrt_entropy (hn k)
        (one_le_fnBracketingEntropyDim hC_V d β (hn k))).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    (fun k ↦ mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hn k)) _)
      (sq_pos_of_pos (by linarith [one_le_log_add_two' (hn k)])))
    hC_rate_pos (fun k ↦ ?_) hrate_sw
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hn k)
  have hlog1 : (1 : ℝ) ≤ Real.log ((n k : ℝ) + 2) := one_le_log_add_two' (hn k)
  have hrpow_pos : 0 < (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d + 1 : ℕ) : ℝ))) :=
    Real.rpow_pos_of_pos hn_pos _
  have h_one_le_log2 : (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d + 1 : ℕ) : ℝ))) ≤ r_target k := by
    have hlog2 : (1 : ℝ) ≤ (Real.log ((n k : ℝ) + 2)) ^ 2 := one_le_pow₀ hlog1
    dsimp [r_target]; nlinarith
  have hterm1 : Real.sqrt (η_sq k + τ_sq k) ≤ C_rate * r_target k := by
    have hsum : η_sq k + τ_sq k ≤
        (C_bias + C_τ) * (n k : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ))) := by
      dsimp [η_sq]; linarith [hτ_rate k]
    calc Real.sqrt (η_sq k + τ_sq k)
        ≤ Real.sqrt ((C_bias + C_τ) * (n k : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ)))) :=
          Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (C_bias + C_τ) * (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d + 1 : ℕ) : ℝ))) := by
          rw [Real.sqrt_mul (by positivity), sqrt_rpow_neg_div_eq (hn k)]
      _ ≤ C_rate * r_target k :=
          mul_le_mul (by
            change Real.sqrt (C_bias + C_τ) ≤
              max (Real.sqrt (C_bias + C_τ)) (max C_app (Real.sqrt C_V)) + 1
            linarith [le_max_left (Real.sqrt (C_bias + C_τ)) (max C_app (Real.sqrt C_V))])
            h_one_le_log2 hrpow_pos.le hC_rate_pos.le
  have hterm2 : η_d k ≤ C_rate * r_target k := by
    calc η_d k = C_app * (n k : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ))) := rfl
      _ ≤ C_app * (n k : ℝ) ^ (-((β : ℝ) / (2 * (β + d + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_half_exponent (hn k)) hC_app_pos.le
      _ ≤ C_rate * r_target k :=
          mul_le_mul (by
            have h1 : C_app ≤ max C_app (Real.sqrt C_V) := le_max_left _ _
            have h2 := h1.trans (le_max_right (Real.sqrt (C_bias + C_τ)) _)
            dsimp [C_rate]; linarith) h_one_le_log2 hrpow_pos.le hC_rate_pos.le
  have hterm3 : Real.sqrt (V k * Real.log ((n k : ℝ) + 2) / (n k : ℝ)) ≤ C_rate * r_target k := by
    have hV_eq : V k * Real.log ((n k : ℝ) + 2) / (n k : ℝ) =
        C_V * (n k : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ))) *
          ((Real.log ((n k : ℝ) + 2)) ^ 2) ^ 2 := by
      dsimp [V]; rw [fnBracketingEntropyDim_def, show β + d + 1 = β + (d + 1) by omega]
      calc C_V * (n k : ℝ) ^ (((d + 1 : ℕ) : ℝ) / ((β + (d + 1) : ℕ) : ℝ)) *
            (Real.log ((n k : ℝ) + 2)) ^ 3 * Real.log ((n k : ℝ) + 2) / (n k : ℝ)
          = C_V * ((n k : ℝ) ^ (((d + 1 : ℕ) : ℝ) / ((β + (d + 1) : ℕ) : ℝ)) / (n k : ℝ)) *
              ((Real.log ((n k : ℝ) + 2)) ^ 2) ^ 2 := by ring
        _ = C_V * (n k : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ))) *
              ((Real.log ((n k : ℝ) + 2)) ^ 2) ^ 2 := by
              rw [rpow_sub_one_eq_neg_div (hn k) hβ, add_assoc]
    rw [hV_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      sqrt_rpow_neg_div_eq (hn k), Real.sqrt_sq (sq_nonneg _)]
    have hle_V : Real.sqrt C_V ≤ C_rate := by
      have h1 : Real.sqrt C_V ≤ max C_app (Real.sqrt C_V) := le_max_right _ _
      have h2 := h1.trans (le_max_right (Real.sqrt (C_bias + C_τ)) _)
      dsimp [C_rate]; linarith
    dsimp [r_target]; nlinarith [mul_nonneg hrpow_pos.le (sq_nonneg (Real.log ((n k : ℝ) + 2)))]
  exact max_le hterm1 (max_le hterm2 hterm3)

end MainTheorems

/-! ### 3. Unconditional Joint-Hypothesis Non-Vacuity Witness -/

section NonVacuityWitness

private lemma memSobolevBall_one_of_linear {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X)
    (hL0 : ∀ x ∈ X, |L x| ≤ 1)
    (hL1 : ∀ i : Fin d, |L (EuclideanSpace.single i 1)| ≤ 1) :
    MeasureTheory.MemSobolevBall 1 1 X L := by
  refine MeasureTheory.memSobolevBall_of_contDiff zero_le_one hX L.contDiff fun x hx α hα ↦ ?_
  by_cases h0 : α = 0
  · subst h0; simpa using hL0 x hx
  · have hex : ∃ j, α j ≠ 0 := by
      by_contra hall; push Not at hall; exact h0 (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hj1 : α j = 1 := by
      have hle : α j ≤ ∑ i, α i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hother : ∀ i ≠ j, α i = 0 := fun i hij ↦ by
      have hsum2 : α i + α j ≤ ∑ k, α k :=
        Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hij
      omega
    have hα_eq : α = Pi.single j 1 := by
      ext i; by_cases hij : i = j
      · simp [hij, hj1]
      · simp [hij, hother i hij]
    subst hα_eq
    have hpeel := MeasureTheory.euclidMultiIndexDeriv_peel j (α := (Pi.single j 1 : Fin d → ℕ))
      (c := 0) (by simp) L.contDiff
    have hupd : Function.update (Pi.single j 1 : Fin d → ℕ) j 0 = 0 := by
      ext i; by_cases hij : i = j <;> simp [hij]
    rw [hpeel, hupd]
    have h0' : MeasureTheory.euclidMultiIndexDeriv (0 : Fin d → ℕ)
        (MeasureTheory.euclidCoordDeriv j L) x = MeasureTheory.euclidCoordDeriv j L x := by
      rw [MeasureTheory.euclidMultiIndexDeriv_zero]
    rw [h0', MeasureTheory.euclidCoordDeriv_apply, L.fderiv]
    exact hL1 j

/-- **Unconditional Joint-Hypothesis Non-Vacuity Witness**: on `d = 2` (`[-1, 1]^2`), `τ = 1`,
`β = 1`, `M = 1`, `Θ = [0, 1]`, Gamma frailty `gammaFrailtyOn 0 1`, uniform censoring on `[0, 1]`,
uniform covariate distribution `(1/4) • volume|_{[-1, 1]^2}`, and non-constant true functions
`h₀(t) = t`, `m₀(z) = (z₀ + z₁) / 2`, `ν₀(t, z) = (t + z₀ + z₁) / 3`, `θ₀ = 1/2`, all
standing hypotheses of both Theorem 4.6 (`CondParamPF`, `CondSievePF`, `CondG`, non-empty
sieve spaces for every `n ≥ 1`) and Theorem 4.7 (`CondParamFN`, `CondSieveFN`, `CondG`,
non-empty sieve spaces for every `n ≥ 1`) are simultaneously satisfied. -/
theorem exists_nontrivial_pf_and_fn_sieve_witness :
    let d : ℕ := 2
    let τ : ℝ := 1
    let β : ℕ := 1
    let M : ℝ := 1
    let Θ : Set ℝ := Set.Icc (0 : ℝ) 1
    let F : FrailtyFamily Θ := gammaFrailtyOn (by norm_num : (0 : ℝ) ≤ 0) 1
    let P_Z : Measure (EuclideanSpace ℝ (Fin d)) :=
      ((1 / 4 : ℝ≥0∞)) • volume.restrict (unitCovariateBox d)
    let h₀ : ℝ → ℝ := fun t ↦ t
    let m₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (z.ofLp 0 + z.ofLp 1) / 2
    let ν₀ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ (p.1 + p.2.ofLp 0 + p.2.ofLp 1) / 3
    let θ₀ : ℝ := 1 / 2
    IsProbabilityMeasure P_Z ∧
      (∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d) ∧
      CondParamPF d τ Θ β M h₀ m₀ θ₀ ∧
      CondParamFN d τ Θ β M ν₀ θ₀ ∧
      ∃ (C : CensoringKernel d τ) (p_pf : ℕ) (M_h M_m : ℝ) (p_fn : ℕ) (M_ν B : ℝ),
        CondSievePF d τ β M p_pf M_h M_m ∧
        CondSieveFN d τ β M p_fn M_ν ∧
        CondG F B ∧
        τ * Real.exp (M_h + M_m) ≤ B ∧
        τ * Real.exp M_ν ≤ B ∧
        (∀ n : ℕ, 1 ≤ n →
          (pfSieveSpace p_pf d β (sieveGridSize n (β + d)) τ M_h M_m Θ).Nonempty ∧
          (fnSieveSpace p_fn d β (sieveGridSize n (β + d + 1)) τ M_ν Θ).Nonempty) := by
  intro d τ β M Θ F P_Z h₀ m₀ ν₀ θ₀
  let C : CensoringKernel d τ := uniformCensoringKernel d zero_lt_one
  have hvol_box : volume (unitCovariateBox d) = 4 := by
    rw [unitCovariateBox_def, MeasureTheory.volume_euclidBox]
    simp only [d, Fin.prod_univ_two, sub_neg_eq_add, one_add_one_eq_two]
    norm_num
  have hPZ_prob : IsProbabilityMeasure P_Z := by
    refine ⟨?_⟩
    simp only [P_Z, smul_apply, Measure.restrict_apply_univ, hvol_box, smul_eq_mul, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hz_supp : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d := by
    rw [ae_iff, smul_apply, Measure.restrict_apply' (measurableSet_unitCovariateBox d)]
    have hemp : {a | a ∉ unitCovariateBox d} ∩ unitCovariateBox d = ∅ := by
      ext x; simp
    rw [hemp, measure_empty, smul_zero]
  let L_h : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hL_h_eq : timeLift h₀ = L_h := by ext x; simp [timeLift_apply, h₀, L_h]
  have hh_sob : MeasureTheory.MemSobolevBall 1 1 (timeInterval τ) (timeLift h₀) := by
    rw [timeInterval_def, hL_h_eq]
    refine memSobolevBall_one_of_linear L_h (MeasureTheory.measurableSet_euclidBox _ _)
      (fun x hx ↦ ?_) (fun i ↦ by fin_cases i; simp [L_h])
    have hx0 := MeasureTheory.mem_euclidBox.mp hx 0
    change |x.ofLp 0| ≤ 1; rw [abs_le]; exact ⟨by linarith [hx0.1], hx0.2⟩
  let L_m : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (EuclideanSpace.proj 0 + EuclideanSpace.proj 1)
  have hL_m_eq : m₀ = L_m := by ext z; simp [m₀, L_m]; ring
  have hm_sob : MeasureTheory.MemSobolevBall 1 1 (unitCovariateBox d) m₀ := by
    rw [unitCovariateBox_def, hL_m_eq]
    refine memSobolevBall_one_of_linear L_m (MeasureTheory.measurableSet_euclidBox _ _)
      (fun z hz ↦ ?_) (fun i ↦ by fin_cases i <;> simp [L_m] <;> norm_num)
    have hz0 := MeasureTheory.mem_euclidBox.mp hz 0
    have hz1 := MeasureTheory.mem_euclidBox.mp hz 1
    change |(1 / 2 : ℝ) * (z.ofLp 0 + z.ofLp 1)| ≤ 1
    rw [abs_le]; constructor <;> linarith [hz0.1, hz0.2, hz1.1, hz1.2]
  let L_ν : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
    (1 / 3 : ℝ) • (EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2)
  have hL_ν_eq : jointLift ν₀ = L_ν := by
    ext y; simp [jointLift_apply, ν₀, jointEquiv_symm_apply, Fin.tail, L_ν]; ring
  have hν_sob : MeasureTheory.MemSobolevBall 1 1 (jointBoxEuclid d τ) (jointLift ν₀) := by
    rw [jointBoxEuclid_def, hL_ν_eq]
    refine memSobolevBall_one_of_linear L_ν (MeasureTheory.measurableSet_euclidBox _ _)
      (fun y hy ↦ ?_) (fun i ↦ by
        dsimp only [d]; fin_cases i <;> simp [L_ν] <;> split_ifs <;> norm_num)
    have hy0 : y.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 := MeasureTheory.mem_euclidBox.mp hy 0
    have hy1 : y.ofLp 1 ∈ Set.Icc (-1 : ℝ) 1 := MeasureTheory.mem_euclidBox.mp hy 1
    have hy2 : y.ofLp 2 ∈ Set.Icc (-1 : ℝ) 1 := MeasureTheory.mem_euclidBox.mp hy 2
    change |(1 / 3 : ℝ) * (y.ofLp 0 + y.ofLp 1 + y.ofLp 2)| ≤ 1
    rw [abs_le]; constructor <;> linarith [hy0.1, hy0.2, hy1.1, hy1.2, hy2.1, hy2.2]
  have hθ₀_mem : θ₀ ∈ Θ := ⟨by norm_num, by norm_num⟩
  have hpf_param : CondParamPF d τ Θ β M h₀ m₀ θ₀ :=
    ⟨zero_lt_one, zero_lt_one, zero_le_one, hθ₀_mem, hh_sob, continuousOn_id, hm_sob, by
      rw [hL_m_eq]; exact L_m.continuous.continuousOn⟩
  have hfn_param : CondParamFN d τ Θ β M ν₀ θ₀ :=
    ⟨zero_lt_one, zero_lt_one, zero_le_one, hθ₀_mem, hν_sob, by
      have hc : Continuous ν₀ :=
        ((continuous_fst.add (EuclideanSpace.proj 0 |>.continuous.comp continuous_snd)).add
          (EuclideanSpace.proj 1 |>.continuous.comp continuous_snd)).div_const 3
      exact hc.continuousOn⟩
  obtain ⟨p_pf, M_h, M_m, hs_pf⟩ := exists_condSievePF d τ β M
  obtain ⟨p_fn, M_ν, hs_fn⟩ := exists_condSieveFN d τ β M
  let B : ℝ := max 1 (max (τ * Real.exp (M_h + M_m)) (τ * Real.exp M_ν))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hPZ_prob, hz_supp, hpf_param, hfn_param, C, p_pf, M_h, M_m, p_fn, M_ν, B,
    hs_pf, hs_fn, condG_gammaFrailty le_rfl zero_le_one hB_pos,
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), fun n hn ↦ ?_⟩
  have hB1 : τ * Real.exp (M_h + M_m) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB2 : τ * Real.exp M_ν ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨h_s, m_s, hh_s, hm_s, _⟩ :=
    exists_pfSieve_approx_rate (by norm_num : 1 ≤ d) hpf_param hs_pf
      (condG_gammaFrailty le_rfl zero_le_one hB_pos) hB1 C P_Z hz_supp hn
  obtain ⟨ν_s, hν_s, _⟩ :=
    exists_fnSieve_approx_rate d hfn_param hs_fn
      (condG_gammaFrailty le_rfl zero_le_one hB_pos) hB2 C P_Z hz_supp hn
  exact ⟨⟨(h_s, m_s, θ₀), by rw [pfSieveSpace_def]; exact ⟨hh_s, hm_s, hθ₀_mem⟩⟩,
    ⟨(ν_s, θ₀), by rw [fnSieveSpace_def]; exact ⟨hν_s, hθ₀_mem⟩⟩⟩

end NonVacuityWitness

end Papers.arxiv_2303_10358

end
