module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v1,
   https://arxiv.org/abs/2311.07411v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07411.SequenceSandwich
public import Papers.arxiv_2311_07411.SpectralSchedule

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Riemann-Sum Cumulant Limit, Outer Gaussian Tail Integrals, and Taylor Remainder Wrapper

This module formalizes the analytic limiting and tail estimates needed for Theorem 1 of
Jongeneel, Kuhn, and Li, *A Large Deviations Perspective on Policy Gradient Algorithms*
(`arXiv:2311.07411v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_07411.tendsto_riemannSum_condLMGF_eq_integral`: Bajovic et al. (2023)
  Lemma C.3 Riemann-sum to integral limit for
  $\frac{1}{t} \sum_{n=0}^{t-1} \Lambda(\eta_n \zeta_{n+1}; \theta^\star)$.
- `Papers.arxiv_2311_07411.outer_tail_lintegral_le_two_mul_exp_one`,
  `Papers.arxiv_2311_07411.integrableOn_exp_mul_of_gaussian_tail`,
  `Papers.arxiv_2311_07411.outer_tail_integral_le_two_mul_exp_one`: outer Gaussian tail integral
  bound via Tonelli's theorem.
- `Papers.arxiv_2311_07411.exists_taylor_residual_softmaxOptLogits_le_sq`,
  `Papers.arxiv_2311_07411.exists_taylor_residual_softmaxOptLogits_rowCenterLogits_le_sq`:
  local quadratic Taylor remainder bounds at `softmaxOptLogits`.

## Source correspondence

- `mainVDec9.tex`: Section 4, Theorem 1 (`\label{lem:cumulant:LMGF}`,
  Step 2 lines 510–517, Step 4 lines 556–565, Step 5 lines 580–585) citing Bajovic et al.
  (2023) Lemma C.3 (line 580).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

/-! ### 1. Bajovic et al. (2023) Lemma C.3 Riemann-Sum to Integral Limit -/

section RiemannSumLimit
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)

private lemma tendsto_ceil_mul_div_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℕ ↦ ((Nat.ceil (x * (t : ℝ)) : ℝ) / (t : ℝ))) atTop (𝓝 x) := by
  have h1 : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
  have h2 : Tendsto (fun t : ℕ ↦ x + (t : ℝ)⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add tendsto_inv_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [le_div_iff₀ ht0]
    exact Nat.le_ceil (x * (t : ℝ))
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [div_le_iff₀ ht0, add_mul, inv_mul_cancel₀ ht0.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hx.le ht0.le)).le

private lemma tendsto_rpow_ratio_atTop {x a b p : ℝ} (hx : 0 < x)
    (hf : Tendsto (fun t : ℕ ↦ ((Nat.ceil (x * (t : ℝ)) : ℝ) + a) / ((t : ℝ) + b))
      atTop (𝓝 x)) :
    Tendsto (fun t : ℕ ↦
        ((((Nat.ceil (x * (t : ℝ)) : ℝ) + a) / ((t : ℝ) + b)) ^ p)) atTop (𝓝 (x ^ p)) :=
  (Real.continuousAt_rpow_const x p (Or.inl hx.ne')).tendsto.comp hf

private lemma tendsto_inv_add_atTop_nhds_one (d : ℝ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) / ((t : ℝ) + d)) atTop (𝓝 1) := by
  have heq : ∀ᶠ t : ℕ in atTop, (t : ℝ) / ((t : ℝ) + d) = (1 + d * (t : ℝ)⁻¹)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
    field_simp [ht0]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hden : Tendsto (fun t : ℕ ↦ (1 : ℝ) + d * (t : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := d)).mul tendsto_inv_atTop_nhds_zero_nat)
  simpa using hden.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)

private lemma spgStepSize_eq_div_succ (η t₀ : ℝ) (k : ℕ) :
    spgStepSize η t₀ k = η / (((k + 1 : ℕ) : ℝ) + (t₀ + 1)) := by
  rw [spgStepSize_apply]; push_cast; ring

private lemma prod_Ico_spgStepSize_eq_Icc (η t₀ u : ℝ) (n t : ℕ) :
    ∏ k ∈ Finset.Ico n t, (1 - spgStepSize η t₀ k * u) =
      ∏ j ∈ Finset.Icc (n + 1) t, (1 - (η / ((j : ℝ) + (t₀ + 1))) * u) := by
  simp_rw [spgStepSize_eq_div_succ]
  have h1 : ∏ x ∈ Finset.Ico n t, (1 - η / ((↑(x + 1) : ℝ) + (t₀ + 1)) * u) =
      ∏ x ∈ Finset.Ico (n + 1) (t + 1), (1 - η / ((x : ℝ) + (t₀ + 1)) * u) :=
    Finset.prod_Ico_add' (fun j : ℕ ↦ 1 - (η / ((j : ℝ) + (t₀ + 1))) * u) n t 1
  rw [h1, Finset.Ico_add_one_right_eq_Icc]

private lemma spgStepSize_antitone {η t₀ : ℝ} (hη : 0 ≤ η) (ht₀ : 0 ≤ t₀)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    spgStepSize η t₀ k₂ ≤ spgStepSize η t₀ k₁ := by
  rw [spgStepSize_apply, spgStepSize_apply]
  exact div_le_div_of_nonneg_left hη (by positivity) (by gcongr)

private lemma one_sub_spgStepSize_mul_eigen_nonneg {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hL₁ : (0 : ℝ) < L₁)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 0 ≤ t₀) (hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹)
    (k : ℕ) (i : Fin (Module.finrank ℝ (rowCenterSubmodule S A))) :
    0 ≤ 1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i := by
  have hspg_le : spgStepSize η t₀ k ≤ (L₁ : ℝ)⁻¹ :=
    (spgStepSize_antitone hη.le ht₀ (Nat.zero_le k)).trans hη₀
  have heig_nn : 0 ≤ rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i :=
    rowCenterHessianEigenvalues_nonneg P c hγ₀ hγ₁ hτ ρ i
  have heig_le : rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i ≤ L₁ :=
    rowCenterHessianEigenvalues_le_lipschitz P c hγ₀ hγ₁ hτ ρ hL i
  have hmul : spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i ≤ 1 :=
    (mul_le_mul hspg_le heig_le heig_nn (inv_nonneg.mpr hL₁.le)).trans_eq
      (inv_mul_cancel₀ hL₁.ne')
  linarith

private lemma tendsto_spgProd_scaled_atTop {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hL₁ : (0 : ℝ) < L₁)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 0 ≤ t₀) (hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹)
    {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1)
    (i : Fin (Module.finrank ℝ (rowCenterSubmodule S A))) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * spgStepSize η t₀ (Nat.ceil (x * (t : ℝ)) - 1) *
        ∏ k ∈ Finset.Ico (Nat.ceil (x * (t : ℝ))) t,
          (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i))
      atTop (𝓝 (η * x ^ (η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i - 1))) := by
  let ρi : ℝ := rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i
  have hρi_nn : 0 ≤ ρi := rowCenterHessianEigenvalues_nonneg P c hγ₀ hγ₁ hτ ρ i
  have hceil_atTop : Tendsto (fun t : ℕ ↦ (Nat.ceil (x * (t : ℝ)) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.le_ceil _)
      (Tendsto.const_mul_atTop hx₀ tendsto_natCast_atTop_atTop)
  have hceil_div : Tendsto (fun t : ℕ ↦ (Nat.ceil (x * (t : ℝ)) : ℝ) / (t : ℝ)) atTop (𝓝 x) :=
    tendsto_ceil_mul_div_atTop hx₀
  have hratio_fn : ∀ (a b : ℝ),
      Tendsto (fun t : ℕ ↦ ((Nat.ceil (x * (t : ℝ)) : ℝ) + a) / ((t : ℝ) + b)) atTop (𝓝 x) := by
    intro a b
    have hnum : Tendsto (fun t : ℕ ↦ ((Nat.ceil (x * (t : ℝ)) : ℝ) + a) / (t : ℝ))
        atTop (𝓝 x) := by
      have hdiv : (fun t : ℕ ↦ ((Nat.ceil (x * (t : ℝ)) : ℝ) + a) / (t : ℝ)) =
          fun t : ℕ ↦ (Nat.ceil (x * (t : ℝ)) : ℝ) / (t : ℝ) + a * (t : ℝ)⁻¹ := by
        ext t; ring
      rw [hdiv]
      simpa using hceil_div.add
        ((tendsto_const_nhds (x := a)).mul tendsto_inv_atTop_nhds_zero_nat)
    have hden := tendsto_inv_add_atTop_nhds_one b
    have hmul : ∀ᶠ t : ℕ in atTop,
        ((Nat.ceil (x * (t : ℝ)) : ℝ) + a) / ((t : ℝ) + b) =
          (((Nat.ceil (x * (t : ℝ)) : ℝ) + a) / (t : ℝ)) * ((t : ℝ) / ((t : ℝ) + b)) := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
      field_simp [ht0]
    exact Tendsto.congr' (EventuallyEq.symm hmul) (by simpa using hnum.mul hden)
  have ht_sub_ev : ∀ᶠ t : ℕ in atTop,
      1 ≤ Nat.ceil (x * (t : ℝ)) ∧ Nat.ceil (x * (t : ℝ)) + 1 ≤ t ∧
        2 * η * ρi ≤ ((Nat.ceil (x * (t : ℝ)) + 1 : ℕ) : ℝ) + (t₀ + 1) := by
    have h1 : ∀ᶠ t : ℕ in atTop, (1 : ℝ) < x * (t : ℝ) :=
      (Tendsto.const_mul_atTop hx₀ tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
    have h2 : ∀ᶠ t : ℕ in atTop, (2 : ℝ) < (1 - x) * (t : ℝ) :=
      (Tendsto.const_mul_atTop (sub_pos.mpr hx₁) tendsto_natCast_atTop_atTop).eventually_gt_atTop 2
    have h3 : ∀ᶠ t : ℕ in atTop, 2 * η * ρi ≤ (Nat.ceil (x * (t : ℝ)) : ℝ) :=
      hceil_atTop.eventually_ge_atTop (2 * η * ρi)
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
    have hpos_m : 1 ≤ Nat.ceil (x * (t : ℝ)) := Nat.ceil_pos.mpr (by linarith)
    have hlt_t : Nat.ceil (x * (t : ℝ)) + 1 ≤ t := by
      have hceil_lt : (Nat.ceil (x * (t : ℝ)) : ℝ) < x * (t : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hreal : ((Nat.ceil (x * (t : ℝ)) + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
        push_cast; linarith
      exact Nat.cast_le.mp hreal
    refine ⟨hpos_m, hlt_t, ?_⟩
    push_cast; linarith
  let upper : ℕ → ℝ := fun t ↦
    η * ((t : ℝ) / ((t : ℝ) + (t₀ + 2))) *
      (((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 2)) / ((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 1))) *
      ((((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 2)) / ((t : ℝ) + (t₀ + 2))) ^ (η * ρi - 1))
  let lower : ℕ → ℝ := fun t ↦
    η * ((t : ℝ) / ((t : ℝ) + (t₀ + 1))) *
      ((((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1))) ^ (η * ρi - 1)) *
      Real.exp (-(η ^ 2 * ρi ^ 2 / ((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 1))))
  have hup_lim : Tendsto upper atTop (𝓝 (η * x ^ (η * ρi - 1))) := by
    have hA := tendsto_inv_add_atTop_nhds_one (t₀ + 2)
    have hB : Tendsto (fun t : ℕ ↦
        ((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 2)) /
          ((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 1))) atTop (𝓝 1) := by
      have heq : ∀ᶠ t : ℕ in atTop,
          ((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 2)) /
            ((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 1)) =
            1 + ((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 1))⁻¹ := by
        filter_upwards [hceil_atTop.eventually_ge_atTop 1] with t ht
        have hpos : (Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 1) ≠ 0 := by linarith
        field_simp [hpos]; ring
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((hceil_atTop.atTop_add (tendsto_const_nhds (x := t₀ + 1))).inv_tendsto_atTop)
    have hC := tendsto_rpow_ratio_atTop hx₀ (p := η * ρi - 1) (hratio_fn (t₀ + 2) (t₀ + 2))
    simpa [upper, mul_assoc] using
      (((tendsto_const_nhds (x := η)).mul hA).mul hB).mul hC
  have hlo_lim : Tendsto lower atTop (𝓝 (η * x ^ (η * ρi - 1))) := by
    have hA := tendsto_inv_add_atTop_nhds_one (t₀ + 1)
    have hB := tendsto_rpow_ratio_atTop hx₀ (p := η * ρi - 1) (hratio_fn (t₀ + 1) (t₀ + 1))
    have hC : Tendsto (fun t : ℕ ↦
        Real.exp (-(η ^ 2 * ρi ^ 2 / ((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 1)))))
        atTop (𝓝 1) := by
      have harg : Tendsto (fun t : ℕ ↦
          -(η ^ 2 * ρi ^ 2 * ((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 1))⁻¹)) atTop (𝓝 0) := by
        have hinv := (hceil_atTop.atTop_add (tendsto_const_nhds (x := t₀ + 1))).inv_tendsto_atTop
        simpa using ((tendsto_const_nhds (x := η ^ 2 * ρi ^ 2)).mul hinv).neg
      have hexp : Tendsto (fun t : ℕ ↦
          Real.exp (-(η ^ 2 * ρi ^ 2 * ((Nat.ceil (x * (t : ℝ)) : ℝ) + (t₀ + 1))⁻¹)))
          atTop (𝓝 1) := by
        simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp harg
      simpa [div_eq_mul_inv] using hexp
    simpa [lower, mul_assoc] using
      (((tendsto_const_nhds (x := η)).mul hA).mul hB).mul hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_lim ?_ ?_
  · filter_upwards [ht_sub_ev] with t ⟨hm1, hmt, hstep⟩
    let l : ℕ := Nat.ceil (x * (t : ℝ))
    have hl_eq : l - 1 + 1 = l := Nat.sub_add_cancel hm1
    have hspg : spgStepSize η t₀ (l - 1) = η / ((l : ℝ) + (t₀ + 1)) := by
      rw [spgStepSize_eq_div_succ, hl_eq]
    have hlo_prod :
        ((((l + 1 : ℕ) : ℝ) + (t₀ + 1) - 1) / ((t : ℝ) + (t₀ + 1))) ^ (η * ρi) *
            Real.exp (-(η ^ 2 * ρi ^ 2 / (((l + 1 : ℕ) : ℝ) + (t₀ + 1) - 1))) ≤
          ∏ k ∈ Finset.Ico l t, (1 - spgStepSize η t₀ k * ρi) := by
      rw [prod_Ico_spgStepSize_eq_Icc]
      have hlo := seq_prod_lower_bound (v := 0) hη.le (by linarith : 1 ≤ t₀ + 1) hρi_nn le_rfl
        (Nat.succ_pos l) hmt hstep
      simpa only [mul_zero, add_zero] using hlo
    have hq_pos : 0 < ((l : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1)) := by positivity
    have hpow_fac : ((((l + 1 : ℕ) : ℝ) + (t₀ + 1) - 1) / ((t : ℝ) + (t₀ + 1))) ^ (η * ρi) =
        (((l : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1))) *
          ((((l : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1))) ^ (η * ρi - 1)) := by
      have heq : ((((l + 1 : ℕ) : ℝ) + (t₀ + 1) - 1) / ((t : ℝ) + (t₀ + 1))) =
          ((l : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1)) := by push_cast; ring
      rw [heq]
      conv_lhs => rw [show η * ρi = 1 + (η * ρi - 1) by ring, Real.rpow_add hq_pos, Real.rpow_one]
    have hcancel : (t : ℝ) * spgStepSize η t₀ (l - 1) *
        (((l : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1))) =
        η * ((t : ℝ) / ((t : ℝ) + (t₀ + 1))) := by
      rw [hspg]
      have h1 : (l : ℝ) + (t₀ + 1) ≠ 0 := by positivity
      have h2 : (t : ℝ) + (t₀ + 1) ≠ 0 := by positivity
      field_simp [h1, h2]
    have hmul_pos : 0 ≤ (t : ℝ) * spgStepSize η t₀ (l - 1) :=
      mul_nonneg (Nat.cast_nonneg t) (spgStepSize_pos hη ht₀ (l - 1)).le
    have hexp_eq : (((l + 1 : ℕ) : ℝ) + (t₀ + 1) - 1) = (l : ℝ) + (t₀ + 1) := by push_cast; ring
    have h1 := mul_le_mul_of_nonneg_left hlo_prod hmul_pos
    rw [hpow_fac, hexp_eq] at h1
    refine le_trans (le_of_eq ?_) h1
    dsimp only [lower, l]
    rw [← hcancel]; ring
  · filter_upwards [ht_sub_ev] with t ⟨hm1, hmt, _⟩
    let l : ℕ := Nat.ceil (x * (t : ℝ))
    have hl_eq : l - 1 + 1 = l := Nat.sub_add_cancel hm1
    have hspg : spgStepSize η t₀ (l - 1) = η / ((l : ℝ) + (t₀ + 1)) := by
      rw [spgStepSize_eq_div_succ, hl_eq]
    have hup_prod :
        ∏ k ∈ Finset.Ico l t, (1 - spgStepSize η t₀ k * ρi) ≤
          ((((l + 1 : ℕ) : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1) + 1)) ^ (η * ρi) := by
      rw [prod_Ico_spgStepSize_eq_Icc]
      have hnn : ∀ j ∈ Finset.Icc (l + 1) t,
          0 ≤ 1 - (η / ((j : ℝ) + (t₀ + 1))) * ρi + (η / ((j : ℝ) + (t₀ + 1))) ^ 2 * 0 :=
        fun j hj ↦ by
          rw [mul_zero, add_zero]
          have hj1 : 1 ≤ j := (Nat.succ_pos l).trans_le (Finset.mem_Icc.mp hj).1
          have h := one_sub_spgStepSize_mul_eigen_nonneg P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀ hη₀
            (j - 1) i
          rwa [spgStepSize_eq_div_succ, Nat.sub_add_cancel hj1] at h
      have hup := seq_prod_upper_bound hη.le (by linarith : 1 ≤ t₀ + 1) hρi_nn le_rfl
        (Nat.succ_pos l) hmt hnn
      simpa only [mul_zero, zero_div, Real.exp_zero, mul_one, add_zero] using hup
    have hr_pos : 0 < ((l : ℝ) + (t₀ + 2)) / ((t : ℝ) + (t₀ + 2)) := by positivity
    have hpow_fac : ((((l + 1 : ℕ) : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1) + 1)) ^ (η * ρi) =
        (((l : ℝ) + (t₀ + 2)) / ((t : ℝ) + (t₀ + 2))) *
          ((((l : ℝ) + (t₀ + 2)) / ((t : ℝ) + (t₀ + 2))) ^ (η * ρi - 1)) := by
      have heq : ((((l + 1 : ℕ) : ℝ) + (t₀ + 1)) / ((t : ℝ) + (t₀ + 1) + 1)) =
          ((l : ℝ) + (t₀ + 2)) / ((t : ℝ) + (t₀ + 2)) := by push_cast; ring
      rw [heq]
      conv_lhs => rw [show η * ρi = 1 + (η * ρi - 1) by ring, Real.rpow_add hr_pos, Real.rpow_one]
    have hmul_pos : 0 ≤ (t : ℝ) * spgStepSize η t₀ (l - 1) :=
      mul_nonneg (Nat.cast_nonneg t) (spgStepSize_pos hη ht₀ (l - 1)).le
    have h1 := mul_le_mul_of_nonneg_left hup_prod hmul_pos
    rw [hpow_fac] at h1
    refine h1.trans_eq ?_
    dsimp only [upper]
    rw [hspg]
    have h1ne : (l : ℝ) + (t₀ + 1) ≠ 0 := by positivity
    have h2ne : (t : ℝ) + (t₀ + 2) ≠ 0 := by positivity
    change (t : ℝ) * (η / ((l : ℝ) + (t₀ + 1))) *
        (((l : ℝ) + (t₀ + 2)) / ((t : ℝ) + (t₀ + 2)) *
          (((l : ℝ) + (t₀ + 2)) / ((t : ℝ) + (t₀ + 2))) ^ (η * ρi - 1)) =
      η * ((t : ℝ) / ((t : ℝ) + (t₀ + 2))) *
        (((l : ℝ) + (t₀ + 2)) / ((l : ℝ) + (t₀ + 1))) *
        (((l : ℝ) + (t₀ + 2)) / ((t : ℝ) + (t₀ + 2))) ^ (η * ρi - 1)
    field_simp [h1ne, h2ne]

/-- Bajovic et al. (2023) Lemma C.3: convergence of the time-averaged conditional LMGF along
Step 0 dual vectors to the limiting integral $\int_0^1 \Lambda(\eta Q D(x) Q^\top P_0 \lambda;
\theta^\star)\,dx$. -/
theorem tendsto_riemannSum_condLMGF_eq_integral
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    {σ : ℝ} (hSG : IsSubGaussianNoise κ σ) {L₁ : ℝ≥0}
    (hL : LipschitzWith L₁ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ)) (hL₁ : (0 : ℝ) < L₁)
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 0 ≤ t₀) (hη₀ : spgStepSize η t₀ 0 ≤ (L₁ : ℝ)⁻¹)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (lam θStar : EuclideanSpace ℝ (S × A)) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ n ∈ Finset.range t,
        condLMGF κ (spgStepSize η t₀ n • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n + 1) lam)
          θStar)
      atTop
      (𝓝 (∫ x in (0 : ℝ)..1,
        condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar)) := by
  let coef : ℕ → ℕ → ℝ := fun t n ↦
    condLMGF κ (spgStepSize η t₀ n • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n + 1) lam) θStar
  let s : ℕ → ℝ → ℝ := fun t x ↦
    ∑ n ∈ Finset.range t, (Set.Ioc ((n : ℝ) / t) ((n + 1 : ℝ) / t)).indicator (fun _ ↦ coef t n) x
  let f : ℝ → ℝ := fun x ↦ condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar
  let B : ℝ := 2 * η * ‖rowCenterLogits lam‖
  have hB₀ : 0 ≤ B := by positivity
  obtain ⟨vMax, _, hvMax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (S × A)) B).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hB₀⟩
    ((continuous_condLMGF_left hSG θStar).norm.continuousOn)
  let M : ℝ := ‖condLMGF κ vMax θStar‖
  have hM₀ : 0 ≤ M := norm_nonneg _
  have hs_meas : ∀ t : ℕ, AEStronglyMeasurable (s t) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun t ↦ (Finset.measurable_sum (Finset.range t) fun _ _ ↦
      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
  have hM_int : Integrable (fun _ : ℝ ↦ M) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h_bound : ∀ t : ℕ, ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖s t x‖ ≤ M := by
    intro t
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht
    · simp [s, hM₀]
    · by_cases hex : ∃ n ∈ Finset.range t, x ∈ Set.Ioc ((n : ℝ) / t) ((n + 1 : ℝ) / t)
      · obtain ⟨n₀, hn₀, hx₀⟩ := hex
        have hdisj : ∀ n ∈ Finset.range t, n ≠ n₀ →
            x ∉ Set.Ioc ((n : ℝ) / t) ((n + 1 : ℝ) / t) := fun n _ hne hmem ↦ by
          have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : ((n + 1 : ℝ) / t) ≤ (n₀ : ℝ) / t :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) htpos.le
            linarith [hmem.2, hx₀.1]
          · have hle : ((n₀ + 1 : ℝ) / t) ≤ (n : ℝ) / t :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) htpos.le
            linarith [hx₀.2, hmem.1]
        have hs_eq : s t x = coef t n₀ := by
          dsimp only [s]
          rw [Finset.sum_eq_single n₀
            (fun n hn hne ↦ Set.indicator_of_notMem (hdisj n hn hne) _)
            (fun h ↦ absurd hn₀ h), Set.indicator_of_mem hx₀]
        rw [hs_eq]
        have hnorm_v : ‖spgStepSize η t₀ n₀ •
            hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n₀ + 1) lam‖ ≤ B := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (spgStepSize_pos hη ht₀ n₀)]
          exact spgStepSize_mul_norm_hessStepDualVec_succ_le P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀ hη₀
            hη_eig (Finset.mem_range.mp hn₀) lam
        have hmem_ball : spgStepSize η t₀ n₀ •
            hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n₀ + 1) lam ∈
              Metric.closedBall (0 : EuclideanSpace ℝ (S × A)) B := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_v
        exact hvMax hmem_ball
      · have hs0 : s t x = 0 := by
          dsimp only [s]
          refine Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem (fun hx ↦ hex ⟨n, hn, hx⟩) _
        rw [hs0, norm_zero]
        exact hM₀
  have h_lim : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      Tendsto (fun t : ℕ ↦ s t x) atTop (𝓝 (f x)) := by
    have hIoo : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hdiff : Set.Ioc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1 ⊆ {(1 : ℝ)} := by
        rintro x ⟨⟨hx0, hx1⟩, hxnot⟩
        simp only [Set.mem_singleton_iff]
        by_contra hne
        exact hxnot ⟨hx0, lt_of_le_of_ne hx1 hne⟩
      have hnull : volume (Set.Ioc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1) = 0 :=
        measure_mono_null hdiff Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hmem
      by_contra hxnot
      exact hx ⟨hmem, hxnot⟩
    filter_upwards [hIoo] with x ⟨hx₀, hx₁⟩
    let l : ℕ → ℕ := fun t ↦ Nat.ceil (x * (t : ℝ))
    have hvec_lim : Tendsto (fun t : ℕ ↦
        spgStepSize η t₀ (l t - 1) • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (l t) lam)
        atTop (𝓝 (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam)) := by
      have hsum_lim : Tendsto (fun t : ℕ ↦ ∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
          (((t : ℝ) * spgStepSize η t₀ (l t - 1) *
            ∏ k ∈ Finset.Ico (l t) t,
              (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)) *
            ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
              EuclideanSpace ℝ (S × A))⟫_ℝ) •
            ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
              EuclideanSpace ℝ (S × A)))
          atTop
          (𝓝 (∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
            ((η * x ^ (η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i - 1)) *
              ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
                EuclideanSpace ℝ (S × A))⟫_ℝ) •
              ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
                EuclideanSpace ℝ (S × A)))) := by
        refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
        have hscal := tendsto_spgProd_scaled_atTop P c hγ₀ hγ₁ hτ ρ hL hL₁ hη ht₀ hη₀ hx₀ hx₁ i
        exact (hscal.mul tendsto_const_nhds).smul tendsto_const_nhds
      have hev : ∀ᶠ t : ℕ in atTop,
          spgStepSize η t₀ (l t - 1) • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (l t) lam =
            ∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
              (((t : ℝ) * spgStepSize η t₀ (l t - 1) *
                ∏ k ∈ Finset.Ico (l t) t,
                  (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)) *
                ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
                  EuclideanSpace ℝ (S × A))⟫_ℝ) •
                ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
                  EuclideanSpace ℝ (S × A)) := by
        have h2 : ∀ᶠ t : ℕ in atTop, (1 : ℝ) < (1 - x) * (t : ℝ) :=
          (Tendsto.const_mul_atTop (sub_pos.mpr hx₁)
            tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
        filter_upwards [h2] with t ht
        have hlt : l t ≤ t := by
          have hceil_lt : (l t : ℝ) < x * (t : ℝ) + 1 :=
            Nat.ceil_lt_add_one (mul_nonneg hx₀.le (Nat.cast_nonneg t))
          have ht_le : x * (t : ℝ) + 1 < t := by linarith
          exact Nat.cast_le.mp (le_of_lt (hceil_lt.trans ht_le))
        rw [hessStepDualVec_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ η t₀ hlt lam, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← smul_smul, smul_smul, smul_smul]
        congr 1; ring
      have hrhs : η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam =
          ∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
            ((η * x ^ (η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i - 1)) *
              ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
                EuclideanSpace ℝ (S × A))⟫_ℝ) •
              ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
                EuclideanSpace ℝ (S × A)) := by
        rw [hessPowerScale_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_assoc]
      rw [hrhs]
      exact Tendsto.congr' (EventuallyEq.symm hev) hsum_lim
    have hcond_lim : Tendsto (fun t : ℕ ↦
        condLMGF κ (spgStepSize η t₀ (l t - 1) • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (l t) lam)
          θStar) atTop (𝓝 (f x)) :=
      (continuous_condLMGF_left hSG θStar).continuousAt.tendsto.comp hvec_lim
    have hs_ev : ∀ᶠ t : ℕ in atTop,
        s t x = condLMGF κ
          (spgStepSize η t₀ (l t - 1) • hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (l t) lam)
          θStar := by
      have h1 : ∀ᶠ t : ℕ in atTop, (0 : ℝ) < x * (t : ℝ) :=
        (Tendsto.const_mul_atTop hx₀ tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
      filter_upwards [eventually_ge_atTop 1, h1] with t ht hxt
      have hl_pos : 1 ≤ l t := Nat.ceil_pos.mpr hxt
      have hl_le : l t ≤ t := Nat.ceil_le.mpr (by
        calc x * (t : ℝ) ≤ 1 * (t : ℝ) := mul_le_mul_of_nonneg_right hx₁.le (Nat.cast_nonneg t)
          _ = t := one_mul _)
      have hn0_lt : l t - 1 < t :=
        lt_of_lt_of_le (Nat.pred_lt (Nat.pos_iff_ne_zero.mp hl_pos)) hl_le
      have hx_mem : x ∈ Set.Ioc (((l t - 1 : ℕ) : ℝ) / t) ((((l t - 1 : ℕ) : ℝ) + 1) / t) := by
        have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
        have hl_eq : ((l t - 1 : ℕ) : ℝ) + 1 = (l t : ℝ) := by
          rw [Nat.cast_sub hl_pos, Nat.cast_one]; ring
        rw [hl_eq, Set.mem_Ioc, div_lt_iff₀ ht0, le_div_iff₀ ht0]
        refine ⟨?_, Nat.le_ceil _⟩
        have hlt := Nat.ceil_lt_add_one hxt.le
        rw [Nat.cast_sub hl_pos, Nat.cast_one]
        linarith
      have hdisj : ∀ n ∈ Finset.range t, n ≠ l t - 1 →
          x ∉ Set.Ioc ((n : ℝ) / t) ((n + 1 : ℝ) / t) := fun n _ hne hmem ↦ by
        have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : ((n + 1 : ℝ) / t) ≤ ((l t - 1 : ℕ) : ℝ) / t :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) ht0.le
          linarith [hmem.2, hx_mem.1]
        · have hle : (((l t - 1 : ℕ) : ℝ) + 1) / t ≤ (n : ℝ) / t := by
            refine div_le_div_of_nonneg_right ?_ ht0.le
            have hlt' : (l t - 1 : ℕ) + 1 ≤ n := Nat.succ_le_of_lt hgt
            exact_mod_cast hlt'
          linarith [hx_mem.2, hmem.1]
      dsimp only [s]
      rw [Finset.sum_eq_single (l t - 1)
        (fun n hn hne ↦ Set.indicator_of_notMem (hdisj n hn hne) _)
        (fun h ↦ absurd (Finset.mem_range.mpr hn0_lt) h), Set.indicator_of_mem hx_mem]
      dsimp only [coef]
      rw [Nat.sub_add_cancel hl_pos]
    exact Tendsto.congr' (EventuallyEq.symm hs_ev) hcond_lim
  have hdom := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ M)
    hs_meas hM_int h_bound h_lim
  have hint_eq : ∀ t : ℕ, 1 ≤ t →
      ∫ x in Set.Ioc (0 : ℝ) 1, s t x = (t : ℝ)⁻¹ * ∑ n ∈ Finset.range t, coef t n := by
    intro t ht
    have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    dsimp only [s]
    have hint_n : ∀ n ∈ Finset.range t,
        Integrable ((Set.Ioc ((n : ℝ) / t) ((n + 1 : ℝ) / t)).indicator fun _ ↦ coef t n)
          (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun n _ ↦
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc
    rw [integral_finsetSum (Finset.range t) hint_n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_lt : n < t := Finset.mem_range.mp hn
    have hsub : Set.Ioc ((n : ℝ) / t) ((n + 1 : ℝ) / t) ⊆ Set.Ioc (0 : ℝ) 1 := by
      refine Set.Ioc_subset_Ioc (div_nonneg (Nat.cast_nonneg n) ht0.le) ?_
      rw [div_le_one ht0]
      exact_mod_cast Nat.succ_le_of_lt hn_lt
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by gcongr; linarith)]
    have hlen : ((n + 1 : ℝ) / t - (n : ℝ) / t) = (t : ℝ)⁻¹ := by
      field_simp [ht0.ne']; ring
    rw [hlen]
  have hrhs_eq : ∫ x in (0 : ℝ)..1, f x = ∫ x in Set.Ioc (0 : ℝ) 1, f x :=
    intervalIntegral.integral_of_le zero_le_one
  rw [hrhs_eq]
  refine Tendsto.congr' ?_ hdom
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact hint_eq t ht

end RiemannSumLimit

/-! ### 2. Outer Gaussian Tail Integral Bound -/

section OuterTailIntegral

private lemma setLIntegral_exp_mul_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {R : Ω → ℝ} (hR : Measurable R) {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (htail : ∀ u : ℝ, δ ≤ u → P.real (E ∩ {ω | u ≤ R ω}) ≤ Real.exp (1 - α * u ^ 2))
    (hR_ge : ∀ ω ∈ E, δ ≤ R ω) (hδ_ge : 2 * β / α ≤ δ) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (β * R ω)) ∂P ≤ ENNReal.ofReal (2 * Real.exp 1) := by
  have hterm1 : ∫⁻ _ω in E, ENNReal.ofReal (Real.exp (β * δ)) ∂P ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [setLIntegral_const, ← MeasureTheory.ofReal_measureReal,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hPE : P.real E ≤ Real.exp (1 - α * δ ^ 2) := by
      have hEq : E ∩ {ω | δ ≤ R ω} = E := Set.inter_eq_left.mpr fun ω hω ↦ hR_ge ω hω
      simpa [hEq] using htail δ le_rfl
    have hmul : Real.exp (β * δ) * P.real E ≤ Real.exp (β * δ) * Real.exp (1 - α * δ ^ 2) :=
      mul_le_mul_of_nonneg_left hPE (Real.exp_pos _).le
    refine hmul.trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2β : 2 * β ≤ α * δ := by linarith [(div_le_iff₀ hα).mp hδ_ge]
    nlinarith [mul_nonneg hδ (by linarith : 0 ≤ α * δ - β)]
  let g : ℝ → ℝ := fun u ↦ β * Real.exp (β * u)
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ mul_nonneg hβ.le (Real.exp_pos _).le
  have hrep : ∀ ω ∈ E, ENNReal.ofReal (Real.exp (β * R ω)) =
      ENNReal.ofReal (Real.exp (β * δ)) +
        ∫⁻ u in Set.Ioi δ,
          {p : Ω × ℝ | p.2 ≤ R p.1}.indicator (fun p ↦ ENNReal.ofReal (g p.2)) (ω, u) := by
    intro ω hω
    have hind : (fun u : ℝ ↦ {p : Ω × ℝ | p.2 ≤ R p.1}.indicator
        (fun p ↦ ENNReal.ofReal (g p.2)) (ω, u)) =
        (Set.Iic (R ω)).indicator (fun u ↦ ENNReal.ofReal (g u)) := by
      ext u
      by_cases hu : u ≤ R ω
      · simp [hu]
      · simp [hu]
    rw [hind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.Iic_inter_Ioi]
    have hint : IntervalIntegrable g volume δ (R ω) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hint_ioc : IntegrableOn g (Set.Ioc δ (R ω)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hR_ge ω hω)).mp hint
    have hval : ∫⁻ u in Set.Ioc δ (R ω), ENNReal.ofReal (g u) =
        ENNReal.ofReal (∫ u in Set.Ioc δ (R ω), g u) :=
      (ofReal_integral_eq_lintegral_ofReal hint_ioc
        (Filter.Eventually.of_forall fun u ↦ hg_nn u)).symm
    change ENNReal.ofReal (Real.exp (β * R ω)) =
      ENNReal.ofReal (Real.exp (β * δ)) + ∫⁻ u in Set.Ioc δ (R ω), ENNReal.ofReal (g u)
    rw [hval, ← intervalIntegral.integral_of_le (hR_ge ω hω)]
    have hftc : ∫ u in δ..(R ω), g u = Real.exp (β * R ω) - Real.exp (β * δ) := by
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul hβ.ne']
      field_simp [hβ.ne']
    rw [hftc, ← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hR_ge ω hω) hβ.le)))]
    congr 1; ring
  have hlhs_eq : ∫⁻ ω in E, ENNReal.ofReal (Real.exp (β * R ω)) ∂P =
      ∫⁻ _ω in E, ENNReal.ofReal (Real.exp (β * δ)) ∂P +
        ∫⁻ ω in E, (∫⁻ u in Set.Ioi δ,
          {p : Ω × ℝ | p.2 ≤ R p.1}.indicator (fun p ↦ ENNReal.ofReal (g p.2)) (ω, u)) ∂P := by
    have hae : (fun ω ↦ ENNReal.ofReal (Real.exp (β * R ω))) =ᵐ[P.restrict E]
        fun ω ↦ ENNReal.ofReal (Real.exp (β * δ)) +
          ∫⁻ u in Set.Ioi δ,
            {p : Ω × ℝ | p.2 ≤ R p.1}.indicator (fun p ↦ ENNReal.ofReal (g p.2)) (ω, u) := by
      filter_upwards [ae_restrict_mem hE] with ω hω using hrep ω hω
    rw [lintegral_congr_ae hae, lintegral_add_left measurable_const]
  have hS_meas : MeasurableSet {p : Ω × ℝ | p.2 ≤ R p.1} :=
    measurableSet_le measurable_snd (hR.comp measurable_fst)
  have hf_meas : Measurable (Function.uncurry fun (ω : Ω) (u : ℝ) ↦
      {p : Ω × ℝ | p.2 ≤ R p.1}.indicator (fun p ↦ ENNReal.ofReal (g p.2)) (ω, u)) := by
    have hg_meas : Measurable (fun p : Ω × ℝ ↦ ENNReal.ofReal (g p.2)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_snd)))
    exact hg_meas.indicator hS_meas
  have hton : ∫⁻ ω in E, (∫⁻ u in Set.Ioi δ,
        {p : Ω × ℝ | p.2 ≤ R p.1}.indicator (fun p ↦ ENNReal.ofReal (g p.2)) (ω, u)) ∂P =
      ∫⁻ u in Set.Ioi δ, ENNReal.ofReal (g u) * P (E ∩ {ω | u ≤ R ω}) := by
    rw [lintegral_lintegral_swap hf_meas.aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    have hind : (fun ω : Ω ↦ {p : Ω × ℝ | p.2 ≤ R p.1}.indicator
        (fun p ↦ ENNReal.ofReal (g p.2)) (ω, u)) =
        {ω : Ω | u ≤ R ω}.indicator (fun _ ↦ ENNReal.ofReal (g u)) := by
      ext ω
      by_cases hω : u ≤ R ω
      · simp [hω]
      · simp [hω]
    have hRu_meas : MeasurableSet {ω : Ω | u ≤ R ω} := hR measurableSet_Ici
    rw [hind, lintegral_indicator hRu_meas, setLIntegral_const,
      Measure.restrict_apply hRu_meas, Set.inter_comm]
  have hterm2 : ∫⁻ u in Set.Ioi δ, ENNReal.ofReal (g u) * P (E ∩ {ω | u ≤ R ω}) ≤
      ENNReal.ofReal (Real.exp 1) := by
    have hle : ∀ᵐ u ∂(volume.restrict (Set.Ioi δ)),
        ENNReal.ofReal (g u) * P (E ∩ {ω | u ≤ R ω}) ≤
          ENNReal.ofReal (β * Real.exp 1 * Real.exp ((-β) * u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hdu : δ ≤ u := le_of_lt hu
      have hPu : P (E ∩ {ω | u ≤ R ω}) ≤ ENNReal.ofReal (Real.exp (1 - α * u ^ 2)) := by
        rw [← MeasureTheory.ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (htail u hdu)
      refine (mul_le_mul_of_nonneg_left hPu (by positivity)).trans ?_
      rw [← ENNReal.ofReal_mul (hg_nn u)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2β : 2 * β ≤ α * u := by
        have h1 : 2 * β ≤ u * α := (div_le_iff₀ hα).mp (hδ_ge.trans hdu)
        linarith
      have hexp_le : 1 + β * u - α * u ^ 2 ≤ 1 - β * u := by
        nlinarith [mul_nonneg (hδ.trans hdu) (by linarith : 0 ≤ α * u - 2 * β)]
      calc g u * Real.exp (1 - α * u ^ 2)
          = β * Real.exp (1 + β * u - α * u ^ 2) := by
            dsimp only [g]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ β * Real.exp (1 - β * u) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hβ.le
        _ = β * Real.exp 1 * Real.exp ((-β) * u) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hint_exp : IntegrableOn (fun u : ℝ ↦ β * Real.exp 1 * Real.exp ((-β) * u))
        (Set.Ioi δ) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -β < 0) δ).const_mul _
    have hval_exp : ∫⁻ u in Set.Ioi δ, ENNReal.ofReal (β * Real.exp 1 * Real.exp ((-β) * u)) =
        ENNReal.ofReal (∫ u in Set.Ioi δ, β * Real.exp 1 * Real.exp ((-β) * u)) :=
      (ofReal_integral_eq_lintegral_ofReal hint_exp
        (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
    refine (lintegral_mono_ae hle).trans (le_of_eq hval_exp |>.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -β < 0) δ]
    have hcalc : β * Real.exp 1 * (-Real.exp (-β * δ) / -β) =
        Real.exp 1 * Real.exp (-β * δ) := by
      field_simp [hβ.ne']
    rw [hcalc]
    exact mul_le_of_le_one_right (Real.exp_pos 1).le
      (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [hlhs_eq, hton]
  calc ∫⁻ _ω in E, ENNReal.ofReal (Real.exp (β * δ)) ∂P +
        ∫⁻ u in Set.Ioi δ, ENNReal.ofReal (g u) * P (E ∩ {ω | u ≤ R ω})
      ≤ ENNReal.ofReal (Real.exp 1) + ENNReal.ofReal (Real.exp 1) := add_le_add hterm1 hterm2
    _ = ENNReal.ofReal (2 * Real.exp 1) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos 1).le (Real.exp_pos 1).le, two_mul]

/-- Outer Gaussian tail `lintegral` bound $\int_E \exp(\beta R(\omega))\,dP(\omega) \le 2e$ for
Step 4 of Theorem 1 (`mainVDec9.tex` lines 556–565). -/
theorem outer_tail_lintegral_le_two_mul_exp_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {R : Ω → ℝ} (hR : Measurable R) {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (htail : ∀ u : ℝ, δ ≤ u → P.real (E ∩ {ω | u ≤ R ω}) ≤ Real.exp (1 - α * u ^ 2))
    (hR_ge : ∀ ω ∈ E, δ ≤ R ω) (hδ_ge : 0 < β → 2 * β / α ≤ δ) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (β * R ω)) ∂P ≤ ENNReal.ofReal (2 * Real.exp 1) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_const, one_mul]
    rw [← MeasureTheory.ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hEq : E ∩ {ω | δ ≤ R ω} = E := Set.inter_eq_left.mpr fun ω hω ↦ hR_ge ω hω
    have hPE : P.real E ≤ Real.exp (1 - α * δ ^ 2) := by simpa [hEq] using htail δ le_rfl
    have hexp : Real.exp (1 - α * δ ^ 2) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ])
    linarith [Real.exp_pos (1 : ℝ)]
  · exact setLIntegral_exp_mul_of_tail_bound P hE hR hα hβ_pos hδ htail hR_ge (hδ_ge hβ_pos)

/-- Outer Gaussian tail Bochner integrability on `E`. -/
theorem integrableOn_exp_mul_of_gaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {R : Ω → ℝ} (hR : Measurable R) {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (htail : ∀ u : ℝ, δ ≤ u → P.real (E ∩ {ω | u ≤ R ω}) ≤ Real.exp (1 - α * u ^ 2))
    (hR_ge : ∀ ω ∈ E, δ ≤ R ω) (hδ_ge : 0 < β → 2 * β / α ≤ δ) :
    IntegrableOn (fun ω ↦ Real.exp (β * R ω)) E P := by
  refine ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul hR)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hfin : ∫⁻ ω in E, ‖Real.exp (β * R ω)‖ₑ ∂P =
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (β * R ω)) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le]
  rw [hfin]
  exact (outer_tail_lintegral_le_two_mul_exp_one P hE hR hα hβ hδ htail hR_ge hδ_ge).trans_lt
    ENNReal.ofReal_lt_top

/-- Outer Gaussian tail Bochner integral bound $\int_E \exp(\beta R(\omega))\,dP(\omega) \le 2e$.
-/
theorem outer_tail_integral_le_two_mul_exp_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {R : Ω → ℝ} (hR : Measurable R) {α β δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (htail : ∀ u : ℝ, δ ≤ u → P.real (E ∩ {ω | u ≤ R ω}) ≤ Real.exp (1 - α * u ^ 2))
    (hR_ge : ∀ ω ∈ E, δ ≤ R ω) (hδ_ge : 0 < β → 2 * β / α ≤ δ) :
    ∫ ω in E, Real.exp (β * R ω) ∂P ≤ 2 * Real.exp 1 := by
  have hint := integrableOn_exp_mul_of_gaussian_tail P hE hR hα hβ hδ htail hR_ge hδ_ge
  have hofReal : ENNReal.ofReal (∫ ω in E, Real.exp (β * R ω) ∂P) =
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (β * R ω)) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hle := outer_tail_lintegral_le_two_mul_exp_one P hE hR hα hβ hδ htail hR_ge hδ_ge
  rw [← hofReal] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

end OuterTailIntegral

/-! ### 3. Local Quadratic Taylor Remainder Wrapper at `softmaxOptLogits` -/

section TaylorRemainderWrapper
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)

/-- Local quadratic Taylor remainder bound for $g(\theta) - H^\star (\theta - \theta^\star_\tau)$
on closed balls centered at `softmaxOptLogits` (`mainVDec9.tex` lines 510–517). -/
theorem exists_taylor_residual_softmaxOptLogits_le_sq {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : EuclideanSpace ℝ (S × A),
      ‖θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ≤ R →
      ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ -
          softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (θ - softmaxOptLogits P c hγ₀ hγ₁ hτ)‖ ≤
        M * ‖θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ^ 2 := by
  obtain ⟨M, hM, hbound⟩ := exists_taylor_residual_softmaxRegGrad_le_sq P c τ hγ₀ hγ₁ ρ
    (softmaxOptLogits P c hγ₀ hγ₁ hτ) hR
  refine ⟨M, hM, fun θ hθ ↦ ?_⟩
  have h := hbound θ hθ
  rwa [softmaxRegGrad_softmaxOptLogits, sub_zero, ← softmaxOptHessian_def] at h

/-- Row-centered variant of `exists_taylor_residual_softmaxOptLogits_le_sq`: the residual depends
only on `rowCenterLogits θ - softmaxOptLogits`. -/
theorem exists_taylor_residual_softmaxOptLogits_rowCenterLogits_le_sq {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : EuclideanSpace ℝ (S × A),
      ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ≤ R →
      ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ -
          softmaxOptHessian P c hγ₀ hγ₁ hτ ρ (θ - softmaxOptLogits P c hγ₀ hγ₁ hτ)‖ ≤
        M * ‖rowCenterLogits θ - softmaxOptLogits P c hγ₀ hγ₁ hτ‖ ^ 2 := by
  obtain ⟨M, hM, hbound⟩ := exists_taylor_residual_softmaxOptLogits_le_sq P c hγ₀ hγ₁ hτ ρ hR
  refine ⟨M, hM, fun θ hθ ↦ ?_⟩
  have h := hbound (rowCenterLogits θ) hθ
  rw [softmaxRegGrad_rowCenterLogits] at h
  rwa [← softmaxOptHessian_rowCenterLogits P c hγ₀ hγ₁ hτ ρ (θ - softmaxOptLogits P c hγ₀ hγ₁ hτ),
    map_sub, rowCenterLogits_softmaxOptLogits]

end TaylorRemainderWrapper

end Papers.arxiv_2311_07411

end
end
