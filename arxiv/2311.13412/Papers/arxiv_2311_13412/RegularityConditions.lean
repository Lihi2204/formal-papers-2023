module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiushi Bu, Hua Liang, Xinyu Zhang, Jiahui
   Zou, "Improving tensor regression by optimal model averaging", arXiv:2311.13412 (v1),
   https://arxiv.org/abs/2311.13412v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import Papers.arxiv_2311_13412.ExpFamilyCV

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Regularity Conditions, Bregman KL Sandwiches, and Score Concentration

Formalizes the asymptotic tensor-regression setup and Regularity Conditions 1–7 of Section 3 of
Bu, Liang, Zhang, and Zou (2023), *Improving tensor regression by optimal model averaging*
(`arXiv:2311.13412v1`), together with Remarks 1–6 and key analytic/probabilistic consequences:

* **Condition 1 (`Condition1`) & Remark 1 (`isBigOInProbability_vec_sub_of_condition1`)**:
  $n^{-1/2}$-consistency of the CP factor estimators toward the quasi-true factors in the
  interior of the compact convex parameter space $\mathbb{B}$, and the deduced tensor-level
  $O_p(n^{-1/2})$ consistency $\|\mathrm{vec}(\widehat{\mathcal{B}}_{(s)}) -
  \mathrm{vec}(\mathcal{B}^*_{(s)})\| = O_p(n^{-1/2})$.
* **Condition 2 (`Condition2`) & Remark 2 (`condition2_of_bounded_factors_covariates`)**: uniform
  boundedness of the CP link gradient $\partial \theta_i\{\mathcal{B}\} / \partial
  \beta_{\mathcal{B}}$ on $\mathbb{B}$, verified from `norm_thetaGrad_le`.
* **Condition 3 (`Condition3`) & Condition 4 (`Condition4`) & Remark 3 (`gramMatrix_rank_eq_card`,
  `design_quadratic_sandwich`)**: boundedness of $n^{-1}\|\boldsymbol{\mu}\|^2$ and
  $\|\mathrm{vec}(\mathcal{X}_i)\|$, uniform spectral bounds $0 < c_{\min} \le
  \lambda_{\min}(\Sigma_n) \le \lambda_{\max}(\Sigma_n) \le c_{\max}$, full rank of $\Sigma_n$,
  and the two-sided quadratic sandwich for $n^{-1}\sum_{i=1}^n \langle \Delta \mathcal{B},
  \mathcal{X}_i \rangle^2$.
* **Condition 5 (`Condition5`) (`bregman_sandwich_on_BSpace`, `klLossTensor_sandwich`)**: uniform
  bounds on $b'(\theta_i\{\mathcal{B}\})$ and $b''(\theta_i\{\mathcal{B}\})$ on $\mathbb{B}$,
  yielding two-sided quadratic sandwiches for the Bregman divergence and $\mathrm{KL}$ loss.
* **Condition 6 (`Condition6`) & Remark 4 (`xiInf_eq_zero_of_correct_model`)**: divergence of the
  minimum quasi-true loss $\xi_n$ faster than $n^{1/2}$ ($n \xi_n^{-2} = o(1)$) under global
  misspecification, and vanishing $\xi_n = 0$ when a correctly specified model is included.
* **Score concentration (`isBigOInProbability_norm_score_sum`)**: under uncorrelated response
  errors $\epsilon_i = y_i - \mu_i$ with $\mathbb{E}[\epsilon_i^2] \le \phi c_3$,
  $\|\sum_{i=1}^n \epsilon_i \mathrm{vec}(\mathcal{X}_i)\| = O_p(n^{1/2})$.
* **Condition 7 (`Condition7`) (`underfittedContrastMatrix`)**: uniform positive lower bound on
  $\lambda_{\min}(\Delta_j \Delta_j^\top)$ separating underfitted models from the true model.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix InnerProductSpace

namespace Papers.arxiv_2311_13412

/-! ### 1. Second-Order Bregman Taylor Sandwich -/

section BregmanTaylor

/-- **Second-order Taylor sandwich for Bregman divergence**: if `f` is twice differentiable on
the closed segment `[min θ₀ θ, max θ₀ θ]` with `c_low ≤ f''(u) ≤ c_high` throughout, then
`(c_low / 2) * (θ - θ₀)^2 ≤ f θ - f θ₀ - f' θ₀ * (θ - θ₀) ≤ (c_high / 2) * (θ - θ₀)^2`. -/
theorem bregman_taylor_sandwich {f f' f'' : ℝ → ℝ} {θ₀ θ c_low c_high : ℝ}
    (hf' : ∀ t ∈ Set.uIcc θ₀ θ, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Set.uIcc θ₀ θ, HasDerivAt f' (f'' t) t)
    (hlow : ∀ t ∈ Set.uIcc θ₀ θ, c_low ≤ f'' t)
    (hhigh : ∀ t ∈ Set.uIcc θ₀ θ, f'' t ≤ c_high) :
    (c_low / 2) * (θ - θ₀) ^ 2 ≤ f θ - f θ₀ - f' θ₀ * (θ - θ₀) ∧
      f θ - f θ₀ - f' θ₀ * (θ - θ₀) ≤ (c_high / 2) * (θ - θ₀) ^ 2 := by
  have hexact : ∀ c : ℝ, ∃ ξ₁ ∈ Set.uIcc θ₀ θ, ∃ ξ₂ ∈ Set.uIcc θ₀ θ,
      f θ - f θ₀ - f' θ₀ * (θ - θ₀) - (c / 2) * (θ - θ₀) ^ 2 =
        (f'' ξ₂ - c) * (ξ₁ - θ₀) * (θ - θ₀) := by
    intro c
    rcases eq_or_ne θ θ₀ with rfl | hne
    · exact ⟨θ, Set.left_mem_uIcc, θ, Set.left_mem_uIcc, by simp⟩
    let g : ℝ → ℝ := fun t ↦ f t - f θ₀ - f' θ₀ * (t - θ₀) - (c / 2) * (t - θ₀) ^ 2
    let g' : ℝ → ℝ := fun t ↦ f' t - f' θ₀ - c * (t - θ₀)
    have hg_deriv : ∀ t ∈ Set.uIcc θ₀ θ, HasDerivAt g (g' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ f' θ₀ * (s - θ₀)) (f' θ₀ * 1) t :=
        ((hasDerivAt_id t).sub_const θ₀).const_mul (f' θ₀)
      have h2 : HasDerivAt (fun s : ℝ ↦ (c / 2) * (s - θ₀) ^ 2)
          ((c / 2) * (2 * (t - θ₀) ^ 1 * 1)) t :=
        (((hasDerivAt_id t).sub_const θ₀).pow 2).const_mul (c / 2)
      convert (((hf' t ht).sub_const (f θ₀)).sub h1).sub h2 using 1
      dsimp [g']; ring
    have hg_cont : ContinuousOn g (Set.uIcc θ₀ θ) := fun t ht ↦
      (hg_deriv t ht).continuousAt.continuousWithinAt
    have h1_mvt : ∃ ξ₁ ∈ Set.Ioo (min θ₀ θ) (max θ₀ θ), g' ξ₁ = (g θ - g θ₀) / (θ - θ₀) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Set.uIcc_of_ge hlt.le] at hg_cont
        obtain ⟨ξ₁, hξ₁, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont
          (fun t ht ↦ hg_deriv t (Set.uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self ht))
        refine ⟨ξ₁, ?_, ?_⟩
        · rwa [min_eq_right hlt.le, max_eq_left hlt.le]
        · rw [hslope, ← neg_div_neg_eq, neg_sub, neg_sub]
      · rw [Set.uIcc_of_le hgt.le] at hg_cont
        obtain ⟨ξ₁, hξ₁, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt hg_cont
          (fun t ht ↦ hg_deriv t (Set.uIcc_of_le hgt.le ▸ Set.Ioo_subset_Icc_self ht))
        refine ⟨ξ₁, ?_, hslope⟩
        rwa [min_eq_left hgt.le, max_eq_right hgt.le]
    obtain ⟨ξ₁, hξ₁_oo, hξ₁_eq⟩ := h1_mvt
    have hξ₁_mem : ξ₁ ∈ Set.uIcc θ₀ θ := Set.Ioo_subset_Icc_self hξ₁_oo
    have hξ₁_ne : ξ₁ ≠ θ₀ := by
      intro heq; subst heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [max_eq_left hlt.le] at hξ₁_oo; exact lt_irrefl _ hξ₁_oo.2
      · rw [min_eq_left hgt.le] at hξ₁_oo; exact lt_irrefl _ hξ₁_oo.1
    have hg'_deriv : ∀ t ∈ Set.uIcc θ₀ ξ₁, HasDerivAt g' (f'' t - c) t := by
      intro t ht
      have ht' : t ∈ Set.uIcc θ₀ θ := Set.uIcc_subset_uIcc Set.left_mem_uIcc hξ₁_mem ht
      have hlin : HasDerivAt (fun s : ℝ ↦ c * (s - θ₀)) (c * 1) t :=
        ((hasDerivAt_id t).sub_const θ₀).const_mul c
      convert ((hf'' t ht').sub_const (f' θ₀)).sub hlin using 1; ring
    have hg'_cont : ContinuousOn g' (Set.uIcc θ₀ ξ₁) := fun t ht ↦
      (hg'_deriv t ht).continuousAt.continuousWithinAt
    have h2_mvt : ∃ ξ₂ ∈ Set.uIcc θ₀ θ, f'' ξ₂ - c = (g' ξ₁ - g' θ₀) / (ξ₁ - θ₀) := by
      rcases lt_or_gt_of_ne hξ₁_ne with hlt | hgt
      · obtain ⟨ξ₂, hξ₂, hslope⟩ := exists_hasDerivAt_eq_slope g' (fun t ↦ f'' t - c) hlt
          (by rwa [Set.uIcc_of_ge hlt.le] at hg'_cont)
          (fun t ht ↦ hg'_deriv t (Set.uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self ht))
        refine ⟨ξ₂, Set.uIcc_subset_uIcc Set.left_mem_uIcc hξ₁_mem ?_, ?_⟩
        · rw [Set.uIcc_of_ge hlt.le]; exact Set.Ioo_subset_Icc_self hξ₂
        · rw [hslope, ← neg_div_neg_eq, neg_sub, neg_sub]
      · obtain ⟨ξ₂, hξ₂, hslope⟩ := exists_hasDerivAt_eq_slope g' (fun t ↦ f'' t - c) hgt
          (by rwa [Set.uIcc_of_le hgt.le] at hg'_cont)
          (fun t ht ↦ hg'_deriv t (Set.uIcc_of_le hgt.le ▸ Set.Ioo_subset_Icc_self ht))
        refine ⟨ξ₂, Set.uIcc_subset_uIcc Set.left_mem_uIcc hξ₁_mem ?_, hslope⟩
        rw [Set.uIcc_of_le hgt.le]; exact Set.Ioo_subset_Icc_self hξ₂
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := h2_mvt
    refine ⟨ξ₁, hξ₁_mem, ξ₂, hξ₂_mem, ?_⟩
    have hg0 : g θ₀ = 0 := by simp [g]
    have hg'0 : g' θ₀ = 0 := by simp [g']
    have hsub1 : g θ = g' ξ₁ * (θ - θ₀) := by
      have := (div_eq_iff (sub_ne_zero.mpr hne)).mp hξ₁_eq.symm
      linarith
    have hsub2 : g' ξ₁ = (f'' ξ₂ - c) * (ξ₁ - θ₀) := by
      have := (div_eq_iff (sub_ne_zero.mpr hξ₁_ne)).mp hξ₂_eq.symm
      linarith
    calc f θ - f θ₀ - f' θ₀ * (θ - θ₀) - (c / 2) * (θ - θ₀) ^ 2
        = g θ := rfl
      _ = g' ξ₁ * (θ - θ₀) := hsub1
      _ = (f'' ξ₂ - c) * (ξ₁ - θ₀) * (θ - θ₀) := by rw [hsub2]
  have hprod_nonneg : ∀ ξ₁ ∈ Set.uIcc θ₀ θ, 0 ≤ (ξ₁ - θ₀) * (θ - θ₀) := by
    intro ξ₁ hξ₁
    rcases le_total θ₀ θ with hle | hge
    · rw [Set.uIcc_of_le hle] at hξ₁
      exact mul_nonneg (sub_nonneg.mpr hξ₁.1) (sub_nonneg.mpr hle)
    · rw [Set.uIcc_of_ge hge] at hξ₁
      have h1 : ξ₁ - θ₀ ≤ 0 := sub_nonpos.mpr hξ₁.2
      have h2 : θ - θ₀ ≤ 0 := sub_nonpos.mpr hge
      nlinarith
  refine ⟨?_, ?_⟩
  · obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, heq⟩ := hexact c_low
    have hmul : 0 ≤ (f'' ξ₂ - c_low) * (ξ₁ - θ₀) * (θ - θ₀) := by
      rw [mul_assoc]; exact mul_nonneg (sub_nonneg.mpr (hlow ξ₂ hξ₂)) (hprod_nonneg ξ₁ hξ₁)
    linarith
  · obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, heq⟩ := hexact c_high
    have hmul : (f'' ξ₂ - c_high) * (ξ₁ - θ₀) * (θ - θ₀) ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hhigh ξ₂ hξ₂)) (hprod_nonneg ξ₁ hξ₁)
    linarith

end BregmanTaylor

/-! ### 2. Asymptotic Tensor Regression Setup and Conditions 1–7 -/

section Conditions

/-- Fixed-dimension, increasing-sample-size framework for $J$-fold cross-validated CP tensor
model averaging (`J ≥ 2`, `S ≥ 1`, `∀ d, 0 < p d`, sample sizes `n k = J * n0 k`). -/
structure AsymptoticTRMASetup where
  /-- Canonical exponential family governing the response distribution. -/
  fam : CanonicalExpFamily
  /-- Tensor order $D$. -/
  D : ℕ
  /-- Mode dimensions $p_1, \dots, p_D$. -/
  p : Fin D → ℕ
  /-- All mode dimensions are positive so $\prod_{d=1}^D p_d > 0$. -/
  hp : ∀ d : Fin D, 0 < p d
  /-- Number of candidate CP models $S$. -/
  S : ℕ
  /-- At least one candidate model is present. -/
  hS : 0 < S
  /-- Candidate CP ranks $R_1, \dots, R_S$. -/
  R : Fin S → ℕ
  /-- Number of cross-validation folds $J \ge 2$. -/
  J : ℕ
  /-- At least two CV folds are used. -/
  hJ : 1 < J
  /-- Per-fold sample size $n_0(k) \ge 1$ along the asymptotic sequence $k \in \mathbb{N}$. -/
  n0 : ℕ → ℕ
  /-- Positivity of per-fold sample size. -/
  hn0 : ∀ k : ℕ, 0 < n0 k
  /-- Per-fold sample size tends to infinity as $k \to \infty$. -/
  hn0_tendsto : Tendsto n0 atTop atTop
  /-- True coefficient tensor $\mathcal{B}_0$. -/
  B0 : ((d : Fin D) → Fin (p d)) → ℝ
  /-- Compact convex parameter space $\mathbb{B}$ containing $\mathcal{B}_0$ and the quasi-true
  tensors. -/
  BSpace : Set (((d : Fin D) → Fin (p d)) → ℝ)
  /-- Compactness of $\mathbb{B}$. -/
  hBSpace_compact : IsCompact BSpace
  /-- Convexity of $\mathbb{B}$. -/
  hBSpace_convex : Convex ℝ BSpace
  /-- Covariate tensor sequence $\mathcal{X}_{k, i}$ for $i \in \mathrm{Fin}(J \cdot n_0(k))$. -/
  X : ∀ k : ℕ, Fin (J * n0 k) → ((d : Fin D) → Fin (p d)) → ℝ

/-- Total sample size $n_k = J \cdot n_0(k)$ at asymptotic index `k`. -/
abbrev AsymptoticTRMASetup.n (cfg : AsymptoticTRMASetup) (k : ℕ) : ℕ :=
  cfg.J * cfg.n0 k

/-- Positivity of total sample size $n_k > 0$. -/
theorem AsymptoticTRMASetup.n_pos (cfg : AsymptoticTRMASetup) (k : ℕ) : 0 < cfg.n k :=
  Nat.mul_pos (Nat.zero_lt_of_lt cfg.hJ) (cfg.hn0 k)

/-- Total sample size $n_k \to \infty$ as $k \to \infty$. -/
theorem AsymptoticTRMASetup.tendsto_n (cfg : AsymptoticTRMASetup) :
    Tendsto cfg.n atTop atTop := by
  have hn0 := cfg.hn0_tendsto
  rw [tendsto_atTop_atTop] at hn0 ⊢
  intro b
  obtain ⟨K, hK⟩ := hn0 b
  refine ⟨K, fun k hk ↦ le_trans (hK k hk) ?_⟩
  exact Nat.le_mul_of_pos_left (cfg.n0 k) (Nat.zero_lt_of_lt cfg.hJ)

/-- Nonemptiness of the multi-index type `(d : Fin cfg.D) → Fin (cfg.p d)`. -/
instance AsymptoticTRMASetup.instNonemptyIdx (cfg : AsymptoticTRMASetup) :
    Nonempty ((d : Fin cfg.D) → Fin (cfg.p d)) :=
  ⟨fun d ↦ ⟨0, cfg.hp d⟩⟩

/-- **Condition 1**: for every candidate model $s \in \mathrm{Fin}\,S$,
there exist quasi-true CP factors $\mathbf{B}^*_{(s)}$ with $\mathcal{B}^*_{(s)} =
\mathrm{kruskalTensor}\,\mathbf{B}^*_{(s)} \in \mathrm{interior}\,\mathbb{B}$ and $\mathcal{B}_0
\in \mathrm{interior}\,\mathbb{B}$ such that both full-sample and leave-fold-out CP factor
estimators satisfy $\|\beta_{\widehat{\mathbf{B}}_{(s)}} - \beta_{\mathbf{B}^*_{(s)}}\| =
O_p(n^{-1/2})$. -/
structure Condition1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (cfg : AsymptoticTRMASetup)
    (B_star_fac : ∀ s : Fin cfg.S, (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ)
    (B_hat_fac : ℕ → ∀ s : Fin cfg.S,
      Ω → (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ)
    (B_cv_fac : ℕ → Fin cfg.J → ∀ s : Fin cfg.S,
      Ω → (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ) : Prop where
  /-- True tensor $\mathcal{B}_0$ lies in the interior of $\mathbb{B}$. -/
  hB0_int : cfg.B0 ∈ interior cfg.BSpace
  /-- Each quasi-true tensor $\mathcal{B}^*_{(s)}$ lies in the interior of $\mathbb{B}$. -/
  hBstar_int : ∀ s : Fin cfg.S, kruskalTensor (B_star_fac s) ∈ interior cfg.BSpace
  /-- Full-sample CP factor estimation error is $O_p(n_k^{-1/2})$. -/
  hfull_op : ∀ s : Fin cfg.S,
    IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun k ω ↦ ‖factorVecEquiv cfg.p (B_hat_fac k s ω) - factorVecEquiv cfg.p (B_star_fac s)‖)
      (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ)))
  /-- Leave-fold-$j$-out CP factor estimation error is $O_p(n_k^{-1/2})$. -/
  hcv_op : ∀ (j : Fin cfg.J) (s : Fin cfg.S),
    IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun k ω ↦
        ‖factorVecEquiv cfg.p (B_cv_fac k j s ω) - factorVecEquiv cfg.p (B_star_fac s)‖)
      (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ)))

/-- **Remark 1**: Condition 1 together with local Lipschitz continuity of the
Kruskal map (`frobeniusNorm_kruskalTensor_sub_le`) implies tensor-level $O_p(n^{-1/2})$
consistency $\|\mathrm{vec}(\widehat{\mathcal{B}}_{(s)}) - \mathrm{vec}(\mathcal{B}^*_{(s)})\| =
O_p(n^{-1/2})$ and $\|\mathrm{vec}(\widehat{\mathcal{B}}^{[-j]}_{(s)}) -
\mathrm{vec}(\mathcal{B}^*_{(s)})\| = O_p(n^{-1/2})$. -/
theorem isBigOInProbability_vec_sub_of_condition1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {cfg : AsymptoticTRMASetup}
    {B_star_fac : ∀ s : Fin cfg.S, (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ}
    {B_hat_fac : ℕ → ∀ s : Fin cfg.S,
      Ω → (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ}
    {B_cv_fac : ℕ → Fin cfg.J → ∀ s : Fin cfg.S,
      Ω → (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ}
    (hc1 : Condition1 P cfg B_star_fac B_hat_fac B_cv_fac) :
    (∀ s : Fin cfg.S,
      IsBigOInProbability (fun _ : ℕ ↦ P)
        (fun k ω ↦ ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_hat_fac k s ω)) -
          vecEuclideanEquiv cfg.p (kruskalTensor (B_star_fac s))‖)
        (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ)))) ∧
    (∀ (j : Fin cfg.J) (s : Fin cfg.S),
      IsBigOInProbability (fun _ : ℕ ↦ P)
        (fun k ω ↦ ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_cv_fac k j s ω)) -
          vecEuclideanEquiv cfg.p (kruskalTensor (B_star_fac s))‖)
        (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  have hstep : ∀ {R : ℕ} (Bstar : (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin R) ℝ)
      (Bhat : ℕ → Ω → (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin R) ℝ),
      IsBigOInProbability (fun _ : ℕ ↦ P)
        (fun k ω ↦ ‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖)
        (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) →
      IsBigOInProbability (fun _ : ℕ ↦ P)
        (fun k ω ↦ ‖vecEuclideanEquiv cfg.p (kruskalTensor (Bhat k ω)) -
          vecEuclideanEquiv cfg.p (kruskalTensor Bstar)‖)
        (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro R Bstar Bhat hop ε hε
    obtain ⟨M1, hM1, htail1⟩ := hop (ε / 2) (half_pos hε)
    obtain ⟨M2, hM2, htail2⟩ := (hop.mul hop) (ε / 2) (half_pos hε)
    let L : ℝ := (cfg.D : ℝ) * (R : ℝ) ^ (1 / 2 : ℝ) *
      (‖factorVecEquiv cfg.p Bstar‖ + M1 + 1) ^ (cfg.D - 1)
    let M : ℝ := L * (M1 + M2) + 1
    refine ⟨M, by positivity, fun k ↦ ?_⟩
    set r : ℝ := (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (cfg.n_pos k)) _
    have hsub : {ω | M * |r| <
          |‖vecEuclideanEquiv cfg.p (kruskalTensor (Bhat k ω)) -
            vecEuclideanEquiv cfg.p (kruskalTensor Bstar)‖|} ⊆
        {ω | M1 * |r| < |‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖|} ∪
        {ω | M2 * |r * r| <
          |‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖ *
            ‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖|} := by
      intro ω hω
      by_contra hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, abs_norm,
        abs_mul] at hmem hω
      have hd1 : ‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖ ≤ M1 * |r| := hmem.1
      have hd2 : ‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖ ^ 2 ≤
          M2 * (|r| * |r|) := by
        simpa [sq] using hmem.2
      have hlip := frobeniusNorm_kruskalTensor_sub_le (Bhat k ω) Bstar
        (le_max_left ‖factorVecEquiv cfg.p (Bhat k ω)‖ ‖factorVecEquiv cfg.p Bstar‖)
        (le_max_right ‖factorVecEquiv cfg.p (Bhat k ω)‖ ‖factorVecEquiv cfg.p Bstar‖)
      rw [Real.sqrt_eq_rpow] at hlip
      have hvec : ‖vecEuclideanEquiv cfg.p (kruskalTensor (Bhat k ω)) -
            vecEuclideanEquiv cfg.p (kruskalTensor Bstar)‖ =
          Matrix.frobeniusNorm (kruskalTensor (Bhat k ω) - kruskalTensor Bstar) := by
        rw [← map_sub, norm_vecEuclideanEquiv_eq_frobeniusNorm]
      have hM_bound : max ‖factorVecEquiv cfg.p (Bhat k ω)‖ ‖factorVecEquiv cfg.p Bstar‖ ≤
          ‖factorVecEquiv cfg.p Bstar‖ + M1 + 1 := by
        refine max_le ?_ (by linarith [hM1.le])
        have htri : ‖factorVecEquiv cfg.p (Bhat k ω)‖ ≤
            ‖factorVecEquiv cfg.p Bstar‖ +
              ‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖ := by
          simpa using norm_add_le (factorVecEquiv cfg.p Bstar)
            (factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar)
        have hr_le1 : |r| ≤ 1 := by
          rw [abs_of_pos hr_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (Nat.one_le_cast.mpr (cfg.n_pos k)) (by norm_num)
        have hM1_r : M1 * |r| ≤ M1 := mul_le_of_le_one_right hM1.le hr_le1
        linarith
      have hpow : (max ‖factorVecEquiv cfg.p (Bhat k ω)‖ ‖factorVecEquiv cfg.p Bstar‖) ^
          (cfg.D - 1) ≤ (‖factorVecEquiv cfg.p Bstar‖ + M1 + 1) ^ (cfg.D - 1) :=
        pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _)) hM_bound _
      have hL_nonneg : 0 ≤ L := by positivity
      have hlip2 : ‖vecEuclideanEquiv cfg.p (kruskalTensor (Bhat k ω)) -
            vecEuclideanEquiv cfg.p (kruskalTensor Bstar)‖ ≤
          L * ‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖ := by
        rw [hvec]
        refine hlip.trans ?_
        dsimp [L]
        gcongr
      have hquad : ‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖ ≤
          (M1 + M2) * |r| := by
        rcases le_or_gt |r| 1 with hr1 | hr1
        · have : M1 * |r| ≤ (M1 + M2) * |r| := by nlinarith [abs_nonneg r]
          linarith
        · have h1sq : ‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖ ≤
              ‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖ ^ 2 + 1 := by
            have hsq0 :=
              sq_nonneg (‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖ - 1)
            nlinarith
          nlinarith [abs_nonneg r]
      have hfinal : ‖vecEuclideanEquiv cfg.p (kruskalTensor (Bhat k ω)) -
            vecEuclideanEquiv cfg.p (kruskalTensor Bstar)‖ ≤ M * |r| := by
        have : L * ‖factorVecEquiv cfg.p (Bhat k ω) - factorVecEquiv cfg.p Bstar‖ ≤
            L * ((M1 + M2) * |r|) := mul_le_mul_of_nonneg_left hquad hL_nonneg
        have : L * ((M1 + M2) * |r|) ≤ M * |r| := by
          dsimp [M]; nlinarith [abs_nonneg r]
        linarith
      linarith
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((add_le_add (htail1 k) (htail2 k)).trans_eq (add_halves ε)))
  exact ⟨fun s ↦ hstep (B_star_fac s) (fun k ω ↦ B_hat_fac k s ω) (hc1.hfull_op s),
    fun j s ↦ hstep (B_star_fac s) (fun k ω ↦ B_cv_fac k j s ω) (hc1.hcv_op j s)⟩

/-- **Condition 2**: there exist $c_0, M_B > 0$ such that for every
candidate model $s \in \mathrm{Fin}\,S$, every rank-$R_s$ CP factor tuple $\mathbf{B}_{(s)}$ with
$\|\boldsymbol{\beta}_{\mathbf{B}_{(s)}}\| \le M_B$, and all covariates $\mathcal{X}_{k, i}$, the
CP link gradient satisfies
$\|\partial \theta_{k, i}\{\mathbf{B}_{(s)}\} / \partial \beta_{\mathbf{B}_{(s)}}\| \le c_0$. -/
def Condition2 (cfg : AsymptoticTRMASetup) : Prop :=
  ∃ c0 M_B : ℝ, 0 < c0 ∧ 0 < M_B ∧
    ∀ (s : Fin cfg.S) (B : (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ),
      ‖factorVecEquiv cfg.p B‖ ≤ M_B →
      ∀ (k : ℕ) (i : Fin (cfg.n k)), ‖thetaGrad (cfg.X k i) B‖ ≤ c0

/-- **Remark 2 verification**: bounded CP factor norms (for candidate ranks) and bounded
covariate norms imply the gradient bound of Condition 2 via `norm_thetaGrad_le`. -/
theorem thetaGrad_bound_of_bounded_factors_covariates (cfg : AsymptoticTRMASetup) {R : ℕ}
    {M_B c2 : ℝ} (hMB : 0 < M_B)
    (B : (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin R) ℝ)
    (hfac : ‖factorVecEquiv cfg.p B‖ ≤ M_B)
    (k : ℕ) (i : Fin (cfg.n k))
    (hX : ‖vecEuclideanEquiv cfg.p (cfg.X k i)‖ ≤ c2) :
    ‖thetaGrad (cfg.X k i) B‖ ≤
      (Real.sqrt (Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin R)) + 1) *
        c2 * M_B ^ (cfg.D - 1) := by
  refine (norm_thetaGrad_le (cfg.X k i) B).trans ?_
  have hX_frob : Matrix.frobeniusNorm (cfg.X k i) ≤ c2 := by
    simpa [norm_vecEuclideanEquiv_eq_frobeniusNorm] using hX
  have hB_pow : ‖factorVecEquiv cfg.p B‖ ^ (cfg.D - 1) ≤ M_B ^ (cfg.D - 1) :=
    pow_le_pow_left₀ (norm_nonneg _) hfac _
  have hcard_le : Real.sqrt (Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin R)) ≤
      Real.sqrt (Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin R)) + 1 := by linarith
  have hX_nonneg : 0 ≤ Matrix.frobeniusNorm (cfg.X k i) := Matrix.frobeniusNorm_nonneg _
  calc Real.sqrt (Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin R)) *
        ‖factorVecEquiv cfg.p B‖ ^ (cfg.D - 1) * Matrix.frobeniusNorm (cfg.X k i)
      ≤ (Real.sqrt (Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin R)) + 1) *
          M_B ^ (cfg.D - 1) * c2 := by gcongr
    _ = (Real.sqrt (Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin R)) + 1) *
          c2 * M_B ^ (cfg.D - 1) := by ring

/-- **Condition 3**: there exist $c_1, c_2 > 0$ such that
$n_k^{-1} \|\boldsymbol{\mu}_k\|^2 \le c_1$ and $\max_i \|\mathrm{vec}(\mathcal{X}_{k, i})\| \le
c_2$ uniformly in $k$. -/
structure Condition3 (cfg : AsymptoticTRMASetup) where
  /-- Upper bound $c_1 > 0$ on $n_k^{-1} \|\boldsymbol{\mu}_k\|^2$. -/
  c1 : ℝ
  /-- Positivity of $c_1$. -/
  hc1 : 0 < c1
  /-- Upper bound $c_2 > 0$ on covariate Euclidean norms. -/
  c2 : ℝ
  /-- Positivity of $c_2$. -/
  hc2 : 0 < c2
  /-- Mean-vector norm bound $n_k^{-1} \sum_{i=1}^{n_k} \mu_{k, i}^2 \le c_1$. -/
  hmu_bound : ∀ k : ℕ,
    ((cfg.n k : ℝ))⁻¹ * ∑ i : Fin (cfg.n k),
      (cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) ^ 2 ≤ c1
  /-- Covariate norm bound $\|\mathrm{vec}(\mathcal{X}_{k, i})\| \le c_2$. -/
  hX_bound : ∀ (k : ℕ) (i : Fin (cfg.n k)), ‖vecEuclideanEquiv cfg.p (cfg.X k i)‖ ≤ c2

/-- **Remark 2 (`condition2_of_bounded_factors_covariates`)**: uniform covariate norm bounds
(`Condition3`) automatically imply Condition 2 on any bounded factor ball (`M_B = 1`). -/
theorem condition2_of_bounded_factors_covariates (cfg : AsymptoticTRMASetup)
    (hc3 : Condition3 cfg) : Condition2 cfg := by
  let Rmax : ℕ := Finset.univ.sup cfg.R
  let c0 : ℝ :=
    (Real.sqrt (Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin Rmax)) + 1) *
      hc3.c2 * (1 : ℝ) ^ (cfg.D - 1) + 1
  refine ⟨c0, 1, by have := hc3.hc2; positivity, Real.zero_lt_one, fun s B hfac k i ↦ ?_⟩
  have hbound := thetaGrad_bound_of_bounded_factors_covariates cfg Real.zero_lt_one B hfac k i
    (hc3.hX_bound k i)
  have hRs : cfg.R s ≤ Rmax := Finset.le_sup (Finset.mem_univ s)
  have hcard_le :
      Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin (cfg.R s)) ≤
      Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin Rmax) := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    exact Finset.sum_le_sum fun d _ ↦ Nat.mul_le_mul_left _ hRs
  have hsqrt_le :
      Real.sqrt (Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin (cfg.R s))) ≤
      Real.sqrt (Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin Rmax)) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hcard_le)
  have hc2_nonneg : 0 ≤ hc3.c2 := hc3.hc2.le
  have hstep :
      (Real.sqrt (Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin (cfg.R s))) + 1) *
        hc3.c2 * (1 : ℝ) ^ (cfg.D - 1) ≤
      (Real.sqrt (Fintype.card ((d : Fin cfg.D) × Fin (cfg.p d) × Fin Rmax)) + 1) *
        hc3.c2 * (1 : ℝ) ^ (cfg.D - 1) := by gcongr
  dsimp only [c0]
  linarith [hbound, hstep]

/-- Sample design Gram matrix
$\Sigma_k = n_k^{-1} \sum_{i=1}^{n_k} \mathrm{vec}(\mathcal{X}_{k, i})
\mathrm{vec}(\mathcal{X}_{k, i})^\top$. -/
noncomputable def sampleGramMatrix (cfg : AsymptoticTRMASetup) (k : ℕ) :
    Matrix ((d : Fin cfg.D) → Fin (cfg.p d)) ((d : Fin cfg.D) → Fin (cfg.p d)) ℝ :=
  ((cfg.n k : ℝ))⁻¹ • ∑ i : Fin (cfg.n k), Matrix.vecMulVec (cfg.X k i) (cfg.X k i)

/-- Definitional expansion of `sampleGramMatrix`. -/
theorem sampleGramMatrix_def (cfg : AsymptoticTRMASetup) (k : ℕ) :
    sampleGramMatrix cfg k =
      ((cfg.n k : ℝ))⁻¹ • ∑ i : Fin (cfg.n k), Matrix.vecMulVec (cfg.X k i) (cfg.X k i) := rfl

/-- Symmetry (`IsHermitian`) of `sampleGramMatrix cfg k`. -/
theorem isHermitian_sampleGramMatrix (cfg : AsymptoticTRMASetup) (k : ℕ) :
    (sampleGramMatrix cfg k).IsHermitian := by
  unfold sampleGramMatrix
  ext idx₁ idx₂
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, star_trivial, mul_comm]

/-- **Condition 4**: for sufficiently large $k$, the minimum and maximum
eigenvalues of $\Sigma_k$ satisfy $0 < c_{\min} \le \lambda_{\min}(\Sigma_k)$ and
$\lambda_{\max}(\Sigma_k) \le c_{\max}$ for constants $c_{\min}, c_{\max} > 0$ independent of $k$.
-/
structure Condition4 (cfg : AsymptoticTRMASetup) where
  /-- Lower spectral bound $c_{\min} > 0$. -/
  c_min : ℝ
  /-- Positivity of $c_{\min}$. -/
  hc_min : 0 < c_min
  /-- Upper spectral bound $c_{\max} > 0$. -/
  c_max : ℝ
  /-- Positivity of $c_{\max}$. -/
  hc_max : 0 < c_max
  /-- Threshold index $K_4$ beyond which the eigenvalue bounds hold. -/
  K4 : ℕ
  /-- Lower bound $c_{\min} \le \lambda_{\min}(\Sigma_k)$ for $k \ge K_4$. -/
  heig_min : ∀ k ≥ K4,
    c_min ≤ (isHermitian_sampleGramMatrix cfg k).eigenvalues₀
      ⟨Fintype.card ((d : Fin cfg.D) → Fin (cfg.p d)) - 1,
        Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  /-- Upper bound $\lambda_{\max}(\Sigma_k) \le c_{\max}$ for $k \ge K_4$. -/
  heig_max : ∀ k ≥ K4,
    (isHermitian_sampleGramMatrix cfg k).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ c_max

/-- **Remark 3 (full rank of $\Sigma_k$)**: under Condition 4, $\Sigma_k$ is positive semidefinite
and has full rank equal to $\prod_{d=1}^D p_d$ for all $k \ge K_4$. -/
theorem gramMatrix_rank_eq_card {cfg : AsymptoticTRMASetup} (hc4 : Condition4 cfg) {k : ℕ}
    (hk : hc4.K4 ≤ k) :
    (sampleGramMatrix cfg k).rank = Fintype.card ((d : Fin cfg.D) → Fin (cfg.p d)) := by
  have hherm := isHermitian_sampleGramMatrix cfg k
  have hpos_eig : 0 < hherm.eigenvalues₀
      ⟨Fintype.card ((d : Fin cfg.D) → Fin (cfg.p d)) - 1,
        Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    lt_of_lt_of_le hc4.hc_min (hc4.heig_min k hk)
  have hpsd : (sampleGramMatrix cfg k).PosSemidef :=
    (hherm.posDef_of_eigenvalues₀_last_pos hpos_eig).posSemidef
  exact hpsd.rank_eq_card_of_eigenvalues₀_last_pos hpos_eig

/-- **Two-sided quadratic form sandwich from Condition 4**: for every tensor $\Delta \mathcal{B}$
and $k \ge K_4$,
$c_{\min} \|\mathrm{vec}(\Delta \mathcal{B})\|^2 \le n_k^{-1} \sum_{i=1}^{n_k}
\langle \Delta \mathcal{B}, \mathcal{X}_{k, i} \rangle^2 \le c_{\max}
\|\mathrm{vec}(\Delta \mathcal{B})\|^2$. -/
theorem design_quadratic_sandwich {cfg : AsymptoticTRMASetup} (hc4 : Condition4 cfg) {k : ℕ}
    (hk : hc4.K4 ≤ k) (ΔB : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ) :
    hc4.c_min * ‖vecEuclideanEquiv cfg.p ΔB‖ ^ 2 ≤
      ((cfg.n k : ℝ))⁻¹ * ∑ i : Fin (cfg.n k),
        (Matrix.frobeniusInner ΔB (cfg.X k i)) ^ 2 ∧
      ((cfg.n k : ℝ))⁻¹ * ∑ i : Fin (cfg.n k),
        (Matrix.frobeniusInner ΔB (cfg.X k i)) ^ 2 ≤
      hc4.c_max * ‖vecEuclideanEquiv cfg.p ΔB‖ ^ 2 := by
  let v : EuclideanSpace ℝ ((d : Fin cfg.D) → Fin (cfg.p d)) :=
    (WithLp.linearEquiv 2 ℝ (((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ)).symm ΔB
  have hv_norm : ‖v‖ = ‖vecEuclideanEquiv cfg.p ΔB‖ := by
    have hsq : ‖v‖ ^ 2 = ‖vecEuclideanEquiv cfg.p ΔB‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, norm_vecEuclideanEquiv_eq_frobeniusNorm,
        Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp [v, Real.norm_eq_abs, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hquad : inner ℝ v ((sampleGramMatrix cfg k).toEuclideanLin v) =
      ((cfg.n k : ℝ))⁻¹ * ∑ i : Fin (cfg.n k), (Matrix.frobeniusInner ΔB (cfg.X k i)) ^ 2 := by
    rw [PiLp.inner_apply, Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
    have hcoord : ∀ idx₁ : (d : Fin cfg.D) → Fin (cfg.p d),
        (∑ idx₂, sampleGramMatrix cfg k idx₁ idx₂ * v.ofLp idx₂) * v.ofLp idx₁ =
          ((cfg.n k : ℝ))⁻¹ * ∑ i : Fin (cfg.n k),
            (ΔB idx₁ * cfg.X k i idx₁) * ∑ idx₂, ΔB idx₂ * cfg.X k i idx₂ := by
      intro idx₁
      simp only [sampleGramMatrix, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun idx₂ _ ↦ ?_
      change (((cfg.n k : ℝ))⁻¹ * (cfg.X k i idx₁ * cfg.X k i idx₂) * ΔB idx₂) * ΔB idx₁ =
        ((cfg.n k : ℝ))⁻¹ * (ΔB idx₁ * cfg.X k i idx₁ * (ΔB idx₂ * cfg.X k i idx₂))
      ring
    refine (Finset.sum_congr rfl fun idx₁ _ ↦ hcoord idx₁).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congr_arg (((cfg.n k : ℝ))⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← Finset.sum_mul, ← Matrix.frobeniusInner_def, sq]
  have hherm := isHermitian_sampleGramMatrix cfg k
  have hlow := hherm.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
  have hhigh := hherm.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v
  rw [hquad, hv_norm] at hlow hhigh
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (hc4.heig_min k hk) (sq_nonneg _)).trans hlow
  · exact hhigh.trans (mul_le_mul_of_nonneg_right (hc4.heig_max k hk) (sq_nonneg _))

/-- **Condition 5**: on $\mathbb{B}$, all linear predictors lie in
`cfg.fam.paramSet`, $|b'(\theta_i\{\mathcal{B}\})| \le c_3$, $|b''(\theta_i\{\mathcal{B}\})| \le
c_3$, and $b''(\theta_i\{\mathcal{B}\}) \ge c_4 > 0$. -/
structure Condition5 (cfg : AsymptoticTRMASetup) where
  /-- Upper derivative bound $c_3 > 0$. -/
  c3 : ℝ
  /-- Positivity of $c_3$. -/
  hc3 : 0 < c3
  /-- Lower second-derivative bound $c_4 > 0$. -/
  c4 : ℝ
  /-- Positivity of $c_4$. -/
  hc4 : 0 < c4
  /-- Every linear predictor $\langle \mathcal{B}, \mathcal{X}_{k, i} \rangle$ for $\mathcal{B} \in
  \mathbb{B}$ lies in `cfg.fam.paramSet`. -/
  hparam : ∀ (B : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ), B ∈ cfg.BSpace →
    ∀ (k : ℕ) (i : Fin (cfg.n k)), Matrix.frobeniusInner B (cfg.X k i) ∈ cfg.fam.paramSet
  /-- First derivative bound $|b'(\langle \mathcal{B}, \mathcal{X}_{k, i} \rangle)| \le c_3$. -/
  hb1_le : ∀ (B : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ), B ∈ cfg.BSpace →
    ∀ (k : ℕ) (i : Fin (cfg.n k)),
      |cfg.fam.canonicalMean (Matrix.frobeniusInner B (cfg.X k i))| ≤ c3
  /-- Second derivative upper bound $b''(\langle \mathcal{B}, \mathcal{X}_{k, i} \rangle) \le c_3$.
  -/
  hb2_le : ∀ (B : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ), B ∈ cfg.BSpace →
    ∀ (k : ℕ) (i : Fin (cfg.n k)),
      iteratedDeriv 2 cfg.fam.cumulantFn (Matrix.frobeniusInner B (cfg.X k i)) ≤ c3
  /-- Second derivative lower bound $b''(\langle \mathcal{B}, \mathcal{X}_{k, i} \rangle) \ge c_4$.
  -/
  hb2_ge : ∀ (B : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ), B ∈ cfg.BSpace →
    ∀ (k : ℕ) (i : Fin (cfg.n k)),
      c4 ≤ iteratedDeriv 2 cfg.fam.cumulantFn (Matrix.frobeniusInner B (cfg.X k i))

/-- **Bregman divergence sandwich on $\mathbb{B}$**: under Condition 5, for any $\mathcal{B}_1,
\mathcal{B}_2 \in \mathbb{B}$ and observation `(k, i)`,
$(c_4 / 2) (\theta_2 - \theta_1)^2 \le b(\theta_2) - b(\theta_1) - b'(\theta_1)(\theta_2 -
\theta_1) \le (c_3 / 2) (\theta_2 - \theta_1)^2$. -/
theorem bregman_sandwich_on_BSpace {cfg : AsymptoticTRMASetup} (hc5 : Condition5 cfg)
    {B₁ B₂ : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ}
    (hB₁ : B₁ ∈ cfg.BSpace) (hB₂ : B₂ ∈ cfg.BSpace)
    (k : ℕ) (i : Fin (cfg.n k)) :
    let θ₁ := Matrix.frobeniusInner B₁ (cfg.X k i)
    let θ₂ := Matrix.frobeniusInner B₂ (cfg.X k i)
    (hc5.c4 / 2) * (θ₂ - θ₁) ^ 2 ≤
      cfg.fam.cumulantFn θ₂ - cfg.fam.cumulantFn θ₁ - cfg.fam.canonicalMean θ₁ * (θ₂ - θ₁) ∧
      cfg.fam.cumulantFn θ₂ - cfg.fam.cumulantFn θ₁ - cfg.fam.canonicalMean θ₁ * (θ₂ - θ₁) ≤
      (hc5.c3 / 2) * (θ₂ - θ₁) ^ 2 := by
  dsimp only
  set θ₁ := Matrix.frobeniusInner B₁ (cfg.X k i)
  set θ₂ := Matrix.frobeniusInner B₂ (cfg.X k i)
  have hseg : ∀ t ∈ Set.uIcc θ₁ θ₂, ∃ B : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ,
      B ∈ cfg.BSpace ∧ Matrix.frobeniusInner B (cfg.X k i) = t := by
    intro t ht
    rcases eq_or_ne θ₁ θ₂ with heq | hne
    · rw [heq, Set.uIcc_self, Set.mem_singleton_iff] at ht
      exact ⟨B₁, hB₁, by simp [θ₁, heq, ht]⟩
    · let α : ℝ := (t - θ₁) / (θ₂ - θ₁)
      have hα0 : 0 ≤ α := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Set.uIcc_of_le hlt.le] at ht
          exact div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hlt.le)
        · rw [Set.uIcc_of_ge hgt.le] at ht
          exact div_nonneg_of_nonpos (sub_nonpos.mpr ht.2) (sub_nonpos.mpr hgt.le)
      have hα1 : α ≤ 1 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Set.uIcc_of_le hlt.le] at ht
          exact (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht.2 _)
        · rw [Set.uIcc_of_ge hgt.le] at ht
          rw [div_le_iff_of_neg (sub_neg.mpr hgt)]
          linarith [ht.1]
      refine ⟨(1 - α) • B₁ + α • B₂, cfg.hBSpace_convex hB₁ hB₂ (sub_nonneg.mpr hα1) hα0
        (by ring), ?_⟩
      simp_rw [Matrix.frobeniusInner_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsum_lin : ∑ idx, ((1 - α) * B₁ idx + α * B₂ idx) * cfg.X k i idx =
          (1 - α) * θ₁ + α * θ₂ := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Matrix.frobeniusInner_def, θ₁, θ₂]
      rw [hsum_lin]
      dsimp [α]
      field_simp [sub_ne_zero.mpr (Ne.symm hne)]
      ring
  refine bregman_taylor_sandwich
    (f := cfg.fam.cumulantFn)
    (f' := cfg.fam.canonicalMean)
    (f'' := iteratedDeriv 2 cfg.fam.cumulantFn)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨B, hB, rfl⟩ := hseg t ht
    have hd := cfg.fam.hasDerivAt_cumulantFn (hc5.hparam B hB k i)
    rw [CanonicalExpFamily.canonicalMean_def, hd.deriv]
    exact hd
  · obtain ⟨B, hB, rfl⟩ := hseg t ht
    have hd := cfg.fam.hasDerivAt_canonicalMean (hc5.hparam B hB k i)
    rw [cfg.fam.iteratedDeriv_two_cumulantFn_eq, hd.deriv]
    exact hd
  · obtain ⟨B, hB, rfl⟩ := hseg t ht
    exact hc5.hb2_ge B hB k i
  · obtain ⟨B, hB, rfl⟩ := hseg t ht
    exact hc5.hb2_le B hB k i

/-- **Two-sided KL-to-Euclidean-norm sandwich**: under Conditions 4 and 5, for any
$\mathcal{B}_0, \mathcal{B} \in \mathbb{B}$ and $k \ge K_4$,
$\phi^{-1} c_4 c_{\min} \, n_k \|\mathrm{vec}(\mathcal{B}) - \mathrm{vec}(\mathcal{B}_0)\|^2 \le
\mathrm{klLossTensor}(\mathcal{B}_0, \mathcal{B}) \le \phi^{-1} c_3 c_{\max} \, n_k
\|\mathrm{vec}(\mathcal{B}) - \mathrm{vec}(\mathcal{B}_0)\|^2$. -/
theorem klLossTensor_sandwich {cfg : AsymptoticTRMASetup}
    (hc4 : Condition4 cfg) (hc5 : Condition5 cfg)
    (hB0 : cfg.B0 ∈ cfg.BSpace) {B : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ}
    (hB : B ∈ cfg.BSpace) {k : ℕ} (hk : hc4.K4 ≤ k) :
    cfg.fam.phi⁻¹ * hc5.c4 * hc4.c_min * (cfg.n k : ℝ) *
        ‖vecEuclideanEquiv cfg.p B - vecEuclideanEquiv cfg.p cfg.B0‖ ^ 2 ≤
      klLossTensor cfg.fam (cfg.X k) cfg.B0 B ∧
      klLossTensor cfg.fam (cfg.X k) cfg.B0 B ≤
      cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
        ‖vecEuclideanEquiv cfg.p B - vecEuclideanEquiv cfg.p cfg.B0‖ ^ 2 := by
  have hlin_sub : ∀ i : Fin (cfg.n k),
      Matrix.frobeniusInner B (cfg.X k i) - Matrix.frobeniusInner cfg.B0 (cfg.X k i) =
        Matrix.frobeniusInner (B - cfg.B0) (cfg.X k i) := by
    intro i
    simp_rw [Matrix.frobeniusInner_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hsum_low : (hc5.c4 / 2) * ∑ i : Fin (cfg.n k),
      (Matrix.frobeniusInner (B - cfg.B0) (cfg.X k i)) ^ 2 ≤
      ∑ i : Fin (cfg.n k),
        (cfg.fam.cumulantFn (Matrix.frobeniusInner B (cfg.X k i)) -
          cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) -
          cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) *
            (Matrix.frobeniusInner B (cfg.X k i) - Matrix.frobeniusInner cfg.B0 (cfg.X k i))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← hlin_sub i]
    exact (bregman_sandwich_on_BSpace hc5 hB0 hB k i).1
  have hsum_high : ∑ i : Fin (cfg.n k),
      (cfg.fam.cumulantFn (Matrix.frobeniusInner B (cfg.X k i)) -
        cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) -
        cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) *
          (Matrix.frobeniusInner B (cfg.X k i) - Matrix.frobeniusInner cfg.B0 (cfg.X k i))) ≤
      (hc5.c3 / 2) * ∑ i : Fin (cfg.n k),
        (Matrix.frobeniusInner (B - cfg.B0) (cfg.X k i)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← hlin_sub i]
    exact (bregman_sandwich_on_BSpace hc5 hB0 hB k i).2
  have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
  have hquad := design_quadratic_sandwich hc4 hk (B - cfg.B0)
  have hquad_sum_low : (cfg.n k : ℝ) * (hc4.c_min * ‖vecEuclideanEquiv cfg.p (B - cfg.B0)‖ ^ 2) ≤
      ∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B - cfg.B0) (cfg.X k i)) ^ 2 := by
    have := (le_inv_mul_iff₀ hn_pos).mp hquad.1
    linarith
  have hquad_sum_high : ∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B - cfg.B0) (cfg.X k i)) ^ 2 ≤
      (cfg.n k : ℝ) * (hc4.c_max * ‖vecEuclideanEquiv cfg.p (B - cfg.B0)‖ ^ 2) := by
    have := (inv_mul_le_iff₀ hn_pos).mp hquad.2
    linarith
  have hphi_pos : 0 < 2 * cfg.fam.phi⁻¹ := by have := cfg.fam.hphi; positivity
  rw [klLossTensor_def]
  refine ⟨?_, ?_⟩
  · calc cfg.fam.phi⁻¹ * hc5.c4 * hc4.c_min * (cfg.n k : ℝ) *
            ‖vecEuclideanEquiv cfg.p B - vecEuclideanEquiv cfg.p cfg.B0‖ ^ 2
        = (2 * cfg.fam.phi⁻¹) * ((hc5.c4 / 2) *
            ((cfg.n k : ℝ) * (hc4.c_min *
              ‖vecEuclideanEquiv cfg.p B - vecEuclideanEquiv cfg.p cfg.B0‖ ^ 2))) := by ring
      _ ≤ (2 * cfg.fam.phi⁻¹) * ((hc5.c4 / 2) *
            ∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B - cfg.B0) (cfg.X k i)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hphi_pos.le
          refine mul_le_mul_of_nonneg_left ?_ (by have := hc5.hc4; positivity)
          simpa [map_sub] using hquad_sum_low
      _ ≤ (2 * cfg.fam.phi⁻¹) * ∑ i : Fin (cfg.n k),
            (cfg.fam.cumulantFn (Matrix.frobeniusInner B (cfg.X k i)) -
              cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) -
              cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) *
                (Matrix.frobeniusInner B (cfg.X k i) -
                  Matrix.frobeniusInner cfg.B0 (cfg.X k i))) :=
          mul_le_mul_of_nonneg_left hsum_low hphi_pos.le
  · calc (2 * cfg.fam.phi⁻¹) * ∑ i : Fin (cfg.n k),
            (cfg.fam.cumulantFn (Matrix.frobeniusInner B (cfg.X k i)) -
              cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) -
              cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) *
                (Matrix.frobeniusInner B (cfg.X k i) -
                  Matrix.frobeniusInner cfg.B0 (cfg.X k i)))
        ≤ (2 * cfg.fam.phi⁻¹) * ((hc5.c3 / 2) *
            ∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B - cfg.B0) (cfg.X k i)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_high hphi_pos.le
      _ ≤ (2 * cfg.fam.phi⁻¹) * ((hc5.c3 / 2) *
            ((cfg.n k : ℝ) * (hc4.c_max *
              ‖vecEuclideanEquiv cfg.p B - vecEuclideanEquiv cfg.p cfg.B0‖ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hphi_pos.le
          refine mul_le_mul_of_nonneg_left ?_ (by have := hc5.hc3; positivity)
          simpa [map_sub] using hquad_sum_high
      _ = cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
            ‖vecEuclideanEquiv cfg.p B - vecEuclideanEquiv cfg.p cfg.B0‖ ^ 2 := by ring

/-- **Condition 6**: the minimum quasi-true Kullback–Leibler loss
$\xi_{n_k} = \inf_{\mathbf{w} \in \mathcal{W}} \mathrm{KL}^*(\mathbf{w})$ satisfies
$n_k \xi_{n_k}^{-2} = o(1)$ as $k \to \infty$ (with $\xi_{n_k} > 0$ eventually). -/
def Condition6 (cfg : AsymptoticTRMASetup)
    (B_star : Fin cfg.S → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ) : Prop :=
  (∀ᶠ k in atTop, 0 < xiInf cfg.fam (cfg.X k) cfg.B0 B_star) ∧
  Tendsto (fun k ↦ (cfg.n k : ℝ) * (xiInf cfg.fam (cfg.X k) cfg.B0 B_star)⁻¹ ^ 2)
    atTop (nhds 0)

/-- **Remark 4**: if a candidate model $s^*$ is correctly specified ($\mathcal{B}^*_{(s^*)} =
\mathcal{B}_0$), then $\mathrm{KL}^*(\mathbf{w}_{s^*}) = 0$ and $\xi_{n_k} = 0$, so Condition 6
cannot hold. -/
theorem xiInf_eq_zero_of_correct_model {cfg : AsymptoticTRMASetup} (hc5 : Condition5 cfg)
    (hB0 : cfg.B0 ∈ cfg.BSpace)
    {B_star : Fin cfg.S → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ}
    (hBstar : ∀ s : Fin cfg.S, B_star s ∈ cfg.BSpace)
    (s_star : Fin cfg.S) (hcorr : B_star s_star = cfg.B0) (k : ℕ) :
    xiInf cfg.fam (cfg.X k) cfg.B0 B_star = 0 := by
  have hnonneg : ∀ w : WeightSimplex cfg.S,
      0 ≤ klLossStar cfg.fam (cfg.X k) cfg.B0 B_star w := by
    intro w
    have hw_mem : modelAvgTensor B_star w ∈ cfg.BSpace := by
      rw [modelAvgTensor_def]
      exact cfg.hBSpace_convex.sum_mem (fun s _ ↦ w.weights_nonneg s) (by simp)
        (fun s _ ↦ hBstar s)
    rw [klLossStar_def, klLossTensor_def]
    refine mul_nonneg (by have := cfg.fam.hphi; positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact le_trans (by have := hc5.hc4; positivity)
      (bregman_sandwich_on_BSpace hc5 hB0 hw_mem k i).1
  have hzero :
      klLossStar cfg.fam (cfg.X k) cfg.B0 B_star (Convexity.StdSimplex.single s_star) = 0 := by
    simp [klLossStar_def, hcorr]
  refine le_antisymm ?_ ?_
  · rw [xiInf_def, ← hzero]
    exact csInf_le ⟨0, Set.forall_mem_range.mpr hnonneg⟩ ⟨_, rfl⟩
  · rw [xiInf_def]
    exact Real.sInf_nonneg (Set.forall_mem_range.mpr hnonneg)

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- **Score vector concentration**: under uncorrelated centered response errors $\epsilon_{k, i} =
y_{k, i} - \mu_{k, i}$ with bounded second moment $\mathbb{E}[\epsilon_{k, i}^2] \le \phi c_3$
and Condition 3 ($\|\mathrm{vec}(\mathcal{X}_{k, i})\| \le c_2$), the score sum satisfies
$\|\sum_{i=1}^{n_k} \epsilon_{k, i} \mathrm{vec}(\mathcal{X}_{k, i})\| = O_p(n_k^{1/2})$. -/
theorem isBigOInProbability_norm_score_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {cfg : AsymptoticTRMASetup}
    (hc3 : Condition3 cfg) (hc5 : Condition5 cfg)
    (y : ∀ k : ℕ, Fin (cfg.n k) → Ω → ℝ)
    (h_int : ∀ (k : ℕ) (i j : Fin (cfg.n k)),
      Integrable (fun ω ↦
        (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
        (y k j ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k j)))) P)
    (h_uncorr : ∀ (k : ℕ) (i j : Fin (cfg.n k)), i ≠ j →
      ∫ ω, (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
        (y k j ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k j))) ∂P = 0)
    (h_var : ∀ (k : ℕ) (i : Fin (cfg.n k)),
      ∫ ω, (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) ^ 2 ∂P ≤
        cfg.fam.phi * hc5.c3) :
    IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun k ω ↦ ‖∑ i : Fin (cfg.n k),
        (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) •
          vecEuclideanEquiv cfg.p (cfg.X k i)‖)
      (fun k ↦ (cfg.n k : ℝ) ^ (1 / 2 : ℝ)) := by
  have hexp : ∀ (k : ℕ) (ω : Ω), ‖∑ i : Fin (cfg.n k),
      (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) •
        vecEuclideanEquiv cfg.p (cfg.X k i)‖ ^ 2 =
      ∑ i : Fin (cfg.n k), ∑ j : Fin (cfg.n k),
        ((y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
         (y k j ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k j)))) *
        inner ℝ (vecEuclideanEquiv cfg.p (cfg.X k i)) (vecEuclideanEquiv cfg.p (cfg.X k j)) := by
    intro k ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  refine isBigOInProbability_of_second_moment_le
    (C := cfg.fam.phi * hc5.c3 * hc3.c2 ^ 2) (fun k ↦ ?_) (fun k ↦ ?_)
  · simp_rw [hexp]
    refine integrable_finset_sum_aux Finset.univ fun i _ ↦
      integrable_finset_sum_aux Finset.univ fun j _ ↦ ?_
    exact (h_int k i j).mul_const _
  · simp_rw [hexp]
    rw [integral_finset_sum_aux Finset.univ fun i _ ↦
      integrable_finset_sum_aux Finset.univ fun j _ ↦ (h_int k i j).mul_const _]
    have hdiag : ∑ i : Fin (cfg.n k), ∫ ω, ∑ j : Fin (cfg.n k),
        ((y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
         (y k j ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k j)))) *
        inner ℝ (vecEuclideanEquiv cfg.p (cfg.X k i)) (vecEuclideanEquiv cfg.p (cfg.X k j)) ∂P =
        ∑ i : Fin (cfg.n k),
          (∫ ω, (y k i ω -
            cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) ^ 2 ∂P) *
          ‖vecEuclideanEquiv cfg.p (cfg.X k i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finset_sum_aux Finset.univ fun j _ ↦ (h_int k i j).mul_const _,
        Finset.sum_eq_single i]
      · rw [integral_mul_const, real_inner_self_eq_norm_sq]
        simp [sq]
      · intro j _ hji
        rw [integral_mul_const, h_uncorr k i j (Ne.symm hji), zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdiag]
    have hterm_le : ∀ i : Fin (cfg.n k),
        (∫ ω, (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) ^ 2 ∂P) *
        ‖vecEuclideanEquiv cfg.p (cfg.X k i)‖ ^ 2 ≤ cfg.fam.phi * hc5.c3 * hc3.c2 ^ 2 := by
      intro i
      have hx2 : ‖vecEuclideanEquiv cfg.p (cfg.X k i)‖ ^ 2 ≤ hc3.c2 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hc3.hX_bound k i) 2
      exact mul_le_mul (h_var k i) hx2 (sq_nonneg _)
        (by have := cfg.fam.hphi; have := hc5.hc3; positivity)
    have hsum_le : ∑ i : Fin (cfg.n k),
        (∫ ω, (y k i ω -
          cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) ^ 2 ∂P) *
        ‖vecEuclideanEquiv cfg.p (cfg.X k i)‖ ^ 2 ≤
        (cfg.n k : ℝ) * (cfg.fam.phi * hc5.c3 * hc3.c2 ^ 2) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ hterm_le i
    have hrpow : ((cfg.n k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (cfg.n k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [hrpow]
    linarith

/-- Underfitted-model leave-fold-$j$-out contrast matrix
$\Delta_j = [\mathrm{vec}(\widehat{\mathcal{B}}^{[-j]}_{(1)}) -
\mathrm{vec}(\widehat{\mathcal{B}}^{[-j]}_{(s_0+1)}), \dots,
\mathrm{vec}(\widehat{\mathcal{B}}^{[-j]}_{(s_0)}) -
\mathrm{vec}(\widehat{\mathcal{B}}^{[-j]}_{(s_0+1)})]^\top$ (Section 3.3). -/
def underfittedContrastMatrix {D S : ℕ} {p : Fin D → ℕ}
    (s0 : ℕ) (hs0 : s0 < S)
    (B_cv_j : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) :
    Matrix (Fin s0) ((d : Fin D) → Fin (p d)) ℝ :=
  Matrix.of fun r idx ↦
    B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx

/-- Definitional expansion of `underfittedContrastMatrix`. -/
theorem underfittedContrastMatrix_def {D S : ℕ} {p : Fin D → ℕ}
    (s0 : ℕ) (hs0 : s0 < S)
    (B_cv_j : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) :
    underfittedContrastMatrix s0 hs0 B_cv_j =
      Matrix.of fun r idx ↦
        B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx := rfl

/-- Symmetry (`IsHermitian`) of $\Delta_j \Delta_j^\top$. -/
theorem isHermitian_underfittedGram {D S : ℕ} {p : Fin D → ℕ}
    (s0 : ℕ) (hs0 : s0 < S)
    (B_cv_j : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) :
    (underfittedContrastMatrix s0 hs0 B_cv_j *
      (underfittedContrastMatrix s0 hs0 B_cv_j)ᵀ).IsHermitian := by
  ext r₁ r₂
  simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]

/-- **Condition 7**: when $s_0 > 0$ underfitted models precede the
just-fitted model `⟨s0, hs0⟩`, for sufficiently large $k$ there exists $c_0 > 0$ such that
$\min_{1 \le j \le J} \lambda_{\min}(\Delta_{j, k} \Delta_{j, k}^\top) \ge c_0$ almost surely. -/
structure Condition7 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (cfg : AsymptoticTRMASetup) (s0 : ℕ) (hs0 : s0 < cfg.S) (hs0_pos : 0 < s0)
    (B_cv : ℕ → Fin cfg.J → Fin cfg.S →
      Ω → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ) where
  /-- Lower spectral gap constant $c_0 > 0$. -/
  c0 : ℝ
  /-- Positivity of $c_0$. -/
  hc0 : 0 < c0
  /-- Threshold index $K_7$ beyond which the spectral gap holds almost surely. -/
  K7 : ℕ
  /-- Almost-sure lower bound $\lambda_{\min}(\Delta_{j, k} \Delta_{j, k}^\top) \ge c_0$ for all
  folds $j$ and $k \ge K_7$. -/
  heig_min_ae : ∀ k ≥ K7, ∀ j : Fin cfg.J,
    ∀ᵐ ω ∂P,
      c0 ≤ (isHermitian_underfittedGram s0 hs0 (fun s ↦ B_cv k j s ω)).eigenvalues₀
        ⟨s0 - 1, by simp; omega⟩

end Conditions

end Papers.arxiv_2311_13412
