module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
"Optimal inexactness schedules for Tunable Oracle based Methods", arXiv:2309.07787 (v1),
https://arxiv.org/abs/2309.07787v1. Original paper copyright (c) 2023 Guillaume Van Dessel,
François Glineur, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2309_07787.MasterProblem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Consistency of Optimal Schedules in Separable Resource Allocation

This module establishes monotonicity and ranking consistency of optimal schedules for separable
nonlinear resource allocation problems and specializes them to the accuracy-controlled master
problem in tunable oracle methods under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_07787.le_of_isOptimalAlloc_of_strictAntiOn_ratio`,
  `Papers.arxiv_2309_07787.lt_of_isOptimalAlloc_of_strictAntiOn_ratio`,
  `Papers.arxiv_2309_07787.le_of_isOptimalAlloc`,
  `Papers.arxiv_2309_07787.lt_of_isOptimalAlloc`,
  `Papers.arxiv_2309_07787.isOptimalAlloc_consistency`: interior-differentiable and $C^1$
  consistency theorems when each marginal ratio $\mathcal{I}_k = n_k' / d_k'$ is strictly
  decreasing and strictly negative.
* `Papers.arxiv_2309_07787.exists_counterexample_strictMonoOn_marginalRatio`: genuine-carrier
  counterexample on $[3, 4]$ showing literal `StrictMonoOn` on $\mathcal{I}_k < 0$ fails.
* `Papers.arxiv_2309_07787.cubicLinearObjective`, `Papers.arxiv_2309_07787.negLogBudgetCost`,
  `Papers.arxiv_2309_07787.marginalRatio_cubicLinearObjective_negLogBudgetCost`,
  `Papers.arxiv_2309_07787.strictAntiOn_marginalRatio_cubicLinearObjective`,
  `Papers.arxiv_2309_07787.funDomGe_marginalRatio_cubicLinearObjective`: cubic-linear /
  negative-logarithm example on $[1, 10^5]$ with exact marginal ratio $-(k+1)^3 \sigma$.
* `Papers.arxiv_2309_07787.le_of_isOptimalAlloc_of_rank_lt`,
  `Papers.arxiv_2309_07787.strictAntiOn_master_marginalRatio_Ioo`,
  `Papers.arxiv_2309_07787.le_of_isOptimalAccuracySchedule_of_ratio_ge`,
  `Papers.arxiv_2309_07787.le_of_isOptimalAccuracySchedule_of_rank_lt`,
  `Papers.arxiv_2309_07787.lt_of_isOptimalAccuracySchedule_of_ratio_gt`,
  `Papers.arxiv_2309_07787.eq_of_isOptimalAccuracySchedule_of_ratio_eq`,
  `Papers.arxiv_2309_07787.antitone_optimalAccuracySchedule_comp_symm`: ranking, equal-ratio
  coordinate equality, and descending-rank sorting for the accuracy-controlled master problem.

## Source correspondence

* Section 3.2.1 & Appendix A.1 (`TOM.tex`, lines 353–400, 780–813, `arXiv:2309.07787v1`):
  `\label{consistency}`, `\label{eq:inphase}`.

## Formalization Notes

* Statement discrepancy in Section 3.2.1 (`\label{consistency}`, `TOM.tex` line 358) and
  Appendix A.1 (`TOM.tex` line 807) of `arXiv:2309.07787v1`: the text states that each negative
  marginal ratio $\mathcal{I}_k = n_k' / d_k' < 0$ is strictly increasing on $\Xi = [l, u]$.
  Increasing $|\mathcal{I}_k|$ for $\mathcal{I}_k < 0$ corresponds to `StrictAntiOn` (satisfied by
  $n_k(\sigma) = a_k \sigma$, $d_k(\sigma) = b_k h(\sigma)$ when $h' < 0$ is strictly increasing).
  Under literal `StrictMonoOn`, global minimizers can violate `\eqref{eq:consistency}`
  (`exists_counterexample_strictMonoOn_marginalRatio`).
* Algebraic discrepancy in `\label{general_alloc_refined}` (`TOM.tex` lines 379–380) of
  `arXiv:2309.07787v1`: line 379 writes $n_k(\sigma) = -\log(\sigma)$ where $d_k(\sigma) =
  -\log(\sigma)$ is intended, and $(k+1)^3 / (-\sigma^{-1}) = -(k+1)^3 \sigma$ rather than
  $-(k+1)^3 \sigma^{-1}$, making $\mathcal{I}_k$ strictly decreasing and negative on $[1, 10^5]$.
-/

public section

namespace Papers.arxiv_2309_07787

/-! ### 1. General Interior-Differentiable Consistency Theorems -/

private lemma sum_double_update {N : ℕ} (f : Fin N → ℝ → ℝ) (σ : Fin N → ℝ)
    {k₁ k₂ : Fin N} (hne : k₁ ≠ k₂) (x₁ x₂ : ℝ) :
    (∑ k, f k (Function.update (Function.update σ k₁ x₁) k₂ x₂ k)) - ∑ k, f k (σ k) =
      (f k₁ x₁ - f k₁ (σ k₁)) + (f k₂ x₂ - f k₂ (σ k₂)) := by
  have hm₁ : k₁ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ k₁
  have hm₂ : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩
  set σ' := Function.update (Function.update σ k₁ x₁) k₂ x₂
  have hrest : ∑ k ∈ (Finset.univ.erase k₁).erase k₂, f k (σ' k) =
      ∑ k ∈ (Finset.univ.erase k₁).erase k₂, f k (σ k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rcases Finset.mem_erase.mp hk with ⟨hk₂, hk⟩
      simp [σ', hk₂, (Finset.mem_erase.mp hk).1]
  rw [← Finset.add_sum_erase _ _ hm₁, ← Finset.add_sum_erase _ _ hm₂,
    ← Finset.add_sum_erase _ (fun k ↦ f k (σ k)) hm₁,
    ← Finset.add_sum_erase _ (fun k ↦ f k (σ k)) hm₂, hrest]
  simp [σ', hne]; ring

private lemma double_update_mem_allocFeasibleSet {N : ℕ} {d : Fin N → ℝ → ℝ} {l u D : ℝ}
    {σ : Fin N → ℝ} (hfeas : σ ∈ allocFeasibleSet d l u D) {k₁ k₂ : Fin N} (hne : k₁ ≠ k₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc l u) (hx₂ : x₂ ∈ Set.Icc l u)
    (hd : (d k₁ x₁ - d k₁ (σ k₁)) + (d k₂ x₂ - d k₂ (σ k₂)) = 0) :
    Function.update (Function.update σ k₁ x₁) k₂ x₂ ∈ allocFeasibleSet d l u D := by
  rcases mem_allocFeasibleSet_iff.mp hfeas with ⟨hbds, hsumD⟩
  rw [mem_allocFeasibleSet_iff]
  refine ⟨fun k ↦ ?_, by linarith [sum_double_update d σ hne x₁ x₂]⟩
  by_cases hk₂ : k = k₂
  · subst hk₂; simpa using hx₂
  · by_cases hk₁ : k = k₁
    · subst hk₁; simpa [hk₂] using hx₁
    · simpa [hk₂, hk₁] using hbds k

private lemma deriv_cost_neg_on_Ioo {nk dk : ℝ → ℝ} {l u x : ℝ}
    (hn_mono : StrictMonoOn nk (Set.Icc l u))
    (hratio_neg : ∀ z ∈ Set.Ioo l u, deriv nk z / deriv dk z < 0) (hx : x ∈ Set.Ioo l u) :
    deriv dk x < 0 := by
  have hdiv := hratio_neg x hx
  have hnk_ne : deriv nk x ≠ 0 := fun h0 ↦ by simp [h0] at hdiv
  have hnk_nn : 0 ≤ deriv nk x := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hn_mono.monotoneOn.derivWithin_nonneg
  by_contra! hdk_nn
  linarith [div_nonneg (lt_of_le_of_ne hnk_nn hnk_ne.symm).le hdk_nn]

private lemma strictAntiOn_cost_of_ratio_neg {nk dk : ℝ → ℝ} {l u : ℝ}
    (hn_mono : StrictMonoOn nk (Set.Icc l u)) (hd_cont : ContinuousOn dk (Set.Icc l u))
    (hratio_neg : ∀ x ∈ Set.Ioo l u, deriv nk x / deriv dk x < 0) :
    StrictAntiOn dk (Set.Icc l u) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc l u) hd_cont ?_
  rw [interior_Icc]; exact fun x hx ↦ deriv_cost_neg_on_Ioo hn_mono hratio_neg hx

private lemma exists_balanced_cost_perturbation {d₁ d₂ : ℝ → ℝ} {l u s₁ b₁ a₂ s₂ : ℝ}
    (hd₁_cont : ContinuousOn d₁ (Set.Icc l u)) (hd₂_cont : ContinuousOn d₂ (Set.Icc l u))
    (hd₁_anti : StrictAntiOn d₁ (Set.Icc l u)) (hd₂_anti : StrictAntiOn d₂ (Set.Icc l u))
    (h₁ : s₁ < b₁) (h₂ : a₂ < s₂)
    (hsub₁ : Set.Icc s₁ b₁ ⊆ Set.Icc l u) (hsub₂ : Set.Icc a₂ s₂ ⊆ Set.Icc l u) :
    ∃ Δ > 0, ∃ x₁ ∈ Set.Ioc s₁ b₁, ∃ x₂ ∈ Set.Ico a₂ s₂,
      d₁ x₁ - d₁ s₁ = -Δ ∧ d₂ x₂ - d₂ s₂ = Δ := by
  let Δ := min (d₁ s₁ - d₁ b₁) (d₂ a₂ - d₂ s₂)
  have hΔ : 0 < Δ := lt_min
    (sub_pos.mpr (hd₁_anti (hsub₁ ⟨le_rfl, h₁.le⟩) (hsub₁ ⟨h₁.le, le_rfl⟩) h₁))
    (sub_pos.mpr (hd₂_anti (hsub₂ ⟨le_rfl, h₂.le⟩) (hsub₂ ⟨h₂.le, le_rfl⟩) h₂))
  have hivt₁ : d₁ s₁ - Δ ∈ Set.Icc (d₁ b₁) (d₁ s₁) :=
    ⟨by linarith [min_le_left (d₁ s₁ - d₁ b₁) (d₂ a₂ - d₂ s₂)], by linarith⟩
  have hivt₂ : d₂ s₂ + Δ ∈ Set.Icc (d₂ s₂) (d₂ a₂) :=
    ⟨by linarith, by linarith [min_le_right (d₁ s₁ - d₁ b₁) (d₂ a₂ - d₂ s₂)]⟩
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := intermediate_value_Icc' h₁.le (hd₁_cont.mono hsub₁) hivt₁
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := intermediate_value_Icc' h₂.le (hd₂_cont.mono hsub₂) hivt₂
  refine ⟨Δ, hΔ, x₁, ⟨lt_of_le_of_ne hx₁.1 fun h ↦ ?_, hx₁.2⟩,
    x₂, ⟨hx₂.1, lt_of_le_of_ne hx₂.2 fun h ↦ ?_⟩, by linarith, by linarith⟩
  · rw [← h] at hx₁_eq; linarith
  · rw [h] at hx₂_eq; linarith

private lemma exists_c_ratio_deriv {nk dk : ℝ → ℝ} {l u a b : ℝ}
    (hn_cont : ContinuousOn nk (Set.Icc l u)) (hd_cont : ContinuousOn dk (Set.Icc l u))
    (hn_diff : ∀ x ∈ Set.Ioo l u, DifferentiableAt ℝ nk x)
    (hd_diff : ∀ x ∈ Set.Ioo l u, DifferentiableAt ℝ dk x)
    (hab : a < b) (ha : l ≤ a) (hb : b ≤ u) :
    ∃ c ∈ Set.Ioo a b, c ∈ Set.Ioo l u ∧
      (dk b - dk a) * deriv nk c = (nk b - nk a) * deriv dk c := by
  have hIcc : Set.Icc a b ⊆ Set.Icc l u := fun z hz ↦ ⟨le_trans ha hz.1, le_trans hz.2 hb⟩
  have hIoo : Set.Ioo a b ⊆ Set.Ioo l u :=
    fun z hz ↦ ⟨lt_of_le_of_lt ha hz.1, lt_of_lt_of_le hz.2 hb⟩
  obtain ⟨c, hc, hceq⟩ := exists_ratio_deriv_eq_ratio_slope nk hab (hn_cont.mono hIcc)
    (fun z hz ↦ (hn_diff z (hIoo hz)).differentiableWithinAt) dk (hd_cont.mono hIcc)
    (fun z hz ↦ (hd_diff z (hIoo hz)).differentiableWithinAt)
  exact ⟨c, hc, hIoo hc, hceq⟩

/-- Separable resource allocation consistency under interior differentiability: if each $n_k$ is
continuous and strictly increasing on $[l, u]$, each $d_k$ is continuous on $[l, u]$, and each
marginal ratio $n_k' / d_k'$ is strictly decreasing and strictly negative on $(l, u)$, then weak
dominance on $(l, u)$ implies $\sigma^*_{k_2} \le \sigma^*_{k_1}$ at every global minimizer. -/
theorem le_of_isOptimalAlloc_of_strictAntiOn_ratio {N : ℕ} {n d : Fin N → ℝ → ℝ} {l u D : ℝ}
    {σStar : Fin N → ℝ} (hn_cont : ∀ k, ContinuousOn (n k) (Set.Icc l u))
    (hd_cont : ∀ k, ContinuousOn (d k) (Set.Icc l u))
    (hn_mono : ∀ k, StrictMonoOn (n k) (Set.Icc l u))
    (hn_diff : ∀ k, ∀ x ∈ Set.Ioo l u, DifferentiableAt ℝ (n k) x)
    (hd_diff : ∀ k, ∀ x ∈ Set.Ioo l u, DifferentiableAt ℝ (d k) x)
    (hratio_anti : ∀ k, StrictAntiOn (fun x ↦ deriv (n k) x / deriv (d k) x) (Set.Ioo l u))
    (hratio_neg : ∀ k, ∀ x ∈ Set.Ioo l u, deriv (n k) x / deriv (d k) x < 0)
    (hopt : IsOptimalAlloc n d l u D σStar) (hfeas : σStar ∈ allocFeasibleSet d l u D)
    {k₁ k₂ : Fin N} (hdom : FunDomGe (fun x ↦ deriv (n k₁) x / deriv (d k₁) x)
      (fun x ↦ deriv (n k₂) x / deriv (d k₂) x) (Set.Ioo l u)) : σStar k₂ ≤ σStar k₁ := by
  by_contra! hlt
  have hk_ne : k₁ ≠ k₂ := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  have hb₁ := (mem_allocFeasibleSet_iff.mp hfeas).1 k₁
  have hb₂ := (mem_allocFeasibleSet_iff.mp hfeas).1 k₂
  set m := (σStar k₁ + σStar k₂) / 2
  have hm₁ : σStar k₁ < m := by dsimp [m]; linarith
  have hm₂ : m < σStar k₂ := by dsimp [m]; linarith
  have hsub₁ : Set.Icc (σStar k₁) m ⊆ Set.Icc l u :=
    fun z hz ↦ ⟨le_trans hb₁.1 hz.1, by linarith [hz.2, hb₂.2]⟩
  have hsub₂ : Set.Icc m (σStar k₂) ⊆ Set.Icc l u :=
    fun z hz ↦ ⟨by linarith [hb₁.1, hz.1], le_trans hz.2 hb₂.2⟩
  obtain ⟨Δ, hΔ_pos, x₁, hx₁_mem, x₂, hx₂_mem, hd₁_eq, hd₂_eq⟩ :=
    exists_balanced_cost_perturbation (hd_cont k₁) (hd_cont k₂)
      (strictAntiOn_cost_of_ratio_neg (hn_mono k₁) (hd_cont k₁) (hratio_neg k₁))
      (strictAntiOn_cost_of_ratio_neg (hn_mono k₂) (hd_cont k₂) (hratio_neg k₂))
      hm₁ hm₂ hsub₁ hsub₂
  have hx₁_Icc := hsub₁ ⟨hx₁_mem.1.le, hx₁_mem.2⟩; have hx₂_Icc := hsub₂ ⟨hx₂_mem.1, hx₂_mem.2.le⟩
  set σPert := Function.update (Function.update σStar k₁ x₁) k₂ x₂
  have hPert_feas := double_update_mem_allocFeasibleSet hfeas hk_ne hx₁_Icc hx₂_Icc (by linarith)
  obtain ⟨c₁, hc₁_mem, hc₁_Ioo, hc₁_eq⟩ := exists_c_ratio_deriv (hn_cont k₁) (hd_cont k₁)
    (hn_diff k₁) (hd_diff k₁) hx₁_mem.1 hb₁.1 hx₁_Icc.2
  obtain ⟨c₂, hc₂_mem, hc₂_Ioo, hc₂_eq⟩ := exists_c_ratio_deriv (hn_cont k₂) (hd_cont k₂)
    (hn_diff k₂) (hd_diff k₂) hx₂_mem.2 hx₂_Icc.1 hb₂.2
  have hn₁_diff : n k₁ x₁ - n k₁ (σStar k₁) = -Δ * (deriv (n k₁) c₁ / deriv (d k₁) c₁) := by
    have hdc₁ := (deriv_cost_neg_on_Ioo (hn_mono k₁) (hratio_neg k₁) hc₁_Ioo).ne
    rw [← mul_div_assoc, eq_div_iff hdc₁]; rw [hd₁_eq] at hc₁_eq; exact hc₁_eq.symm
  have hn₂_diff : n k₂ x₂ - n k₂ (σStar k₂) = Δ * (deriv (n k₂) c₂ / deriv (d k₂) c₂) := by
    have hdc₂ := (deriv_cost_neg_on_Ioo (hn_mono k₂) (hratio_neg k₂) hc₂_Ioo).ne
    rw [← mul_div_assoc, eq_div_iff hdc₂]
    have hd₂' : d k₂ (σStar k₂) - d k₂ x₂ = -Δ := by linarith
    rw [hd₂'] at hc₂_eq; linarith
  have hc_lt := lt_of_lt_of_le hc₁_mem.2 (le_trans hx₁_mem.2 (le_trans hx₂_mem.1 hc₂_mem.1.le))
  have hI_dom := (funDomGe_iff.mp hdom) c₁ hc₁_Ioo
  have hI_anti := hratio_anti k₂ hc₁_Ioo hc₂_Ioo hc_lt
  have hobj_lt : (∑ k, n k (σPert k)) < ∑ k, n k (σStar k) := by
    have hupd := sum_double_update n σStar hk_ne x₁ x₂
    dsimp [σPert] at hupd ⊢; rw [hn₁_diff, hn₂_diff] at hupd; nlinarith
  exact ((isMinOn_iff.mp (isOptimalAlloc_iff.mp hopt)) σPert hPert_feas).not_gt hobj_lt

/-- Strict interior consistency under interior differentiability: if $n_{k_1}' / d_{k_1}'$
strictly dominates $n_{k_2}' / d_{k_2}'$ on $(l, u)$ and $\sigma^*_{k_1}, \sigma^*_{k_2} \in
(l, u)$, then $\sigma^*_{k_2} < \sigma^*_{k_1}$. -/
theorem lt_of_isOptimalAlloc_of_strictAntiOn_ratio {N : ℕ} {n d : Fin N → ℝ → ℝ} {l u D : ℝ}
    {σStar : Fin N → ℝ} (hn_cont : ∀ k, ContinuousOn (n k) (Set.Icc l u))
    (hd_cont : ∀ k, ContinuousOn (d k) (Set.Icc l u))
    (hn_mono : ∀ k, StrictMonoOn (n k) (Set.Icc l u))
    (hn_diff : ∀ k, ∀ x ∈ Set.Ioo l u, DifferentiableAt ℝ (n k) x)
    (hd_diff : ∀ k, ∀ x ∈ Set.Ioo l u, DifferentiableAt ℝ (d k) x)
    (hratio_anti : ∀ k, StrictAntiOn (fun x ↦ deriv (n k) x / deriv (d k) x) (Set.Ioo l u))
    (hratio_neg : ∀ k, ∀ x ∈ Set.Ioo l u, deriv (n k) x / deriv (d k) x < 0)
    (hopt : IsOptimalAlloc n d l u D σStar) (hfeas : σStar ∈ allocFeasibleSet d l u D)
    {k₁ k₂ : Fin N} (hdom : FunDomGt (fun x ↦ deriv (n k₁) x / deriv (d k₁) x)
      (fun x ↦ deriv (n k₂) x / deriv (d k₂) x) (Set.Ioo l u))
    (hσ₁ : σStar k₁ ∈ Set.Ioo l u) (hσ₂ : σStar k₂ ∈ Set.Ioo l u) : σStar k₂ < σStar k₁ := by
  refine lt_of_le_of_ne (le_of_isOptimalAlloc_of_strictAntiOn_ratio hn_cont hd_cont hn_mono
    hn_diff hd_diff hratio_anti hratio_neg hopt hfeas hdom.funDomGe) fun heq ↦ ?_
  set s := σStar k₁
  have hs_lt_u : s < u := hσ₁.2
  have hs_gt_l : l < s := by dsimp [s]; linarith [hσ₂.1, heq]
  have hs_mem : s ∈ Set.Ioo l u := ⟨hs_gt_l, hs_lt_u⟩
  have hI_lt := (funDomGt_iff.mp hdom) s hs_mem
  have hk_ne : k₁ ≠ k₂ := fun hk ↦ lt_irrefl _ (hk ▸ hI_lt)
  set μ := (deriv (n k₁) s / deriv (d k₁) s + deriv (n k₂) s / deriv (d k₂) s) / 2
  set f₁ : ℝ → ℝ := fun x ↦ n k₁ x - μ * d k₁ x; set f₂ : ℝ → ℝ := fun x ↦ n k₂ x - μ * d k₂ x
  have hf₁'_neg : deriv (n k₁) s - μ * deriv (d k₁) s < 0 := by
    have hd₁ := deriv_cost_neg_on_Ioo (hn_mono k₁) (hratio_neg k₁) hs_mem
    linarith [(lt_div_iff_of_neg hd₁).mp
      (show μ < deriv (n k₁) s / deriv (d k₁) s by dsimp [μ]; linarith)]
  have hf₂'_pos : 0 < deriv (n k₂) s - μ * deriv (d k₂) s := by
    have hd₂ := deriv_cost_neg_on_Ioo (hn_mono k₂) (hratio_neg k₂) hs_mem
    linarith [(div_lt_iff_of_neg hd₂).mp
      (show deriv (n k₂) s / deriv (d k₂) s < μ by dsimp [μ]; linarith)]
  have hev₁ : ∀ᶠ x in nhdsWithin s (Set.Ioi s), slope f₁ s x < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp ((hn_diff k₁ s hs_mem).hasDerivAt.sub
      ((hd_diff k₁ s hs_mem).hasDerivAt.const_mul μ))).mono_left
      (nhdsWithin_mono s fun _ hz ↦ ne_of_gt hz)).eventually (Iio_mem_nhds hf₁'_neg)
  have hev₂ : ∀ᶠ x in nhdsWithin s (Set.Iio s), 0 < slope f₂ s x :=
    ((hasDerivAt_iff_tendsto_slope.mp ((hn_diff k₂ s hs_mem).hasDerivAt.sub
      ((hd_diff k₂ s hs_mem).hasDerivAt.const_mul μ))).mono_left
      (nhdsWithin_mono s fun _ hz ↦ ne_of_lt hz)).eventually (Ioi_mem_nhds hf₂'_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev₁ hev₂
  rcases hev₁ with ⟨ε₁, hε₁_pos, hε₁⟩; rcases hev₂ with ⟨ε₂, hε₂_pos, hε₂⟩
  let r := min (min (ε₁ / 2) (ε₂ / 2)) (min ((u - s) / 2) ((s - l) / 2))
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hε₁_pos) (half_pos hε₂_pos))
    (lt_min (half_pos (sub_pos.mpr hs_lt_u)) (half_pos (sub_pos.mpr hs_gt_l)))
  have hru : r ≤ (u - s) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrl : r ≤ (s - l) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsub₁ : Set.Icc s (s + r) ⊆ Set.Icc l u :=
    fun _ hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsub₂ : Set.Icc (s - r) s ⊆ Set.Icc l u :=
    fun _ hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨Δ, _, x₁, hx₁_mem, x₂, hx₂_mem, hd₁_eq, hd₂_eq⟩ :=
    exists_balanced_cost_perturbation (hd_cont k₁) (hd_cont k₂)
      (strictAntiOn_cost_of_ratio_neg (hn_mono k₁) (hd_cont k₁) (hratio_neg k₁))
      (strictAntiOn_cost_of_ratio_neg (hn_mono k₂) (hd_cont k₂) (hratio_neg k₂))
      (by linarith) (by linarith) hsub₁ hsub₂
  have hr_ε₁ : r < ε₁ :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hε₁_pos)
  have hr_ε₂ : r < ε₂ :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hε₂_pos)
  have hf₁_lt : f₁ x₁ < f₁ s := by
    have hd : dist x₁ s < ε₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx₁_mem.1)]; linarith [hx₁_mem.2]
    have hsl := hε₁ hd hx₁_mem.1
    rw [slope_def_field] at hsl; linarith [(div_lt_iff₀ (sub_pos.mpr hx₁_mem.1)).mp hsl]
  have hf₂_lt : f₂ x₂ < f₂ s := by
    have hd : dist x₂ s < ε₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx₂_mem.2)]; linarith [hx₂_mem.1]
    have hsl := hε₂ hd hx₂_mem.2
    rw [slope_def_field] at hsl; linarith [(lt_div_iff_of_neg (sub_neg.mpr hx₂_mem.2)).mp hsl]
  set σPert := Function.update (Function.update σStar k₁ x₁) k₂ x₂
  have hPert_feas := double_update_mem_allocFeasibleSet hfeas hk_ne
    (hsub₁ ⟨hx₁_mem.1.le, hx₁_mem.2⟩) (hsub₂ ⟨hx₂_mem.1, hx₂_mem.2.le⟩) (by rw [heq]; linarith)
  have hobj_lt : (∑ k, n k (σPert k)) < ∑ k, n k (σStar k) := by
    have hupd := sum_double_update n σStar hk_ne x₁ x₂
    dsimp [σPert, f₁, f₂] at hupd hf₁_lt hf₂_lt ⊢; rw [heq] at hupd
    have hd0 : μ * ((d k₁ x₁ - d k₁ s) + (d k₂ x₂ - d k₂ s)) = 0 := by
      rw [show (d k₁ x₁ - d k₁ s) + (d k₂ x₂ - d k₂ s) = 0 by linarith, mul_zero]
    linarith
  exact ((isMinOn_iff.mp (isOptimalAlloc_iff.mp hopt)) σPert hPert_feas).not_gt hobj_lt

/-! ### 2. Continuously Differentiable Resource Allocation Consistency and Counterexample -/

private lemma contDiffOn_marginalRatio_Ioo {nk dk : ℝ → ℝ} {l u : ℝ}
    (hn_cd : ContDiffOn ℝ 1 nk (Set.Icc l u)) (hd_cd : ContDiffOn ℝ 1 dk (Set.Icc l u))
    (hratio_anti : StrictAntiOn (marginalRatio nk dk (Set.Icc l u)) (Set.Icc l u))
    (hratio_neg : ∀ σ ∈ Set.Icc l u, marginalRatio nk dk (Set.Icc l u) σ < 0) :
    (∀ x ∈ Set.Ioo l u, DifferentiableAt ℝ nk x) ∧
      (∀ x ∈ Set.Ioo l u, DifferentiableAt ℝ dk x) ∧
      (∀ x ∈ Set.Ioo l u, marginalRatio nk dk (Set.Icc l u) x = deriv nk x / deriv dk x) ∧
      StrictAntiOn (fun x ↦ deriv nk x / deriv dk x) (Set.Ioo l u) ∧
      ∀ x ∈ Set.Ioo l u, deriv nk x / deriv dk x < 0 := by
  have hn_d : ∀ x ∈ Set.Ioo l u, DifferentiableAt ℝ nk x := fun x hx ↦
    (hn_cd.differentiableOn_one x ⟨hx.1.le, hx.2.le⟩).differentiableAt (Icc_mem_nhds hx.1 hx.2)
  have hd_d : ∀ x ∈ Set.Ioo l u, DifferentiableAt ℝ dk x := fun x hx ↦
    (hd_cd.differentiableOn_one x ⟨hx.1.le, hx.2.le⟩).differentiableAt (Icc_mem_nhds hx.1 hx.2)
  have hmr : ∀ x ∈ Set.Ioo l u, marginalRatio nk dk (Set.Icc l u) x = deriv nk x / deriv dk x :=
    fun x hx ↦ marginalRatio_eq_deriv_div (lt_trans hx.1 hx.2) ⟨hx.1.le, hx.2.le⟩
      (hn_d x hx) (hd_d x hx)
  refine ⟨hn_d, hd_d, hmr, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only; rw [← hmr x hx, ← hmr y hy]
    exact hratio_anti ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy
  · rw [← hmr x hx]; exact hratio_neg x ⟨hx.1.le, hx.2.le⟩

/-- Separable nonlinear resource allocation consistency on $\Xi = [l, u]$: under $C^1$ regularity,
strict monotonicity of $n_k$, and strictly decreasing negative marginal ratios $\mathcal{I}_k$,
$\mathcal{I}_{k_1} \succeq \mathcal{I}_{k_2}$ implies $\sigma^*_{k_2} \le \sigma^*_{k_1}$. -/
theorem le_of_isOptimalAlloc {N : ℕ} {n d : Fin N → ℝ → ℝ} {l u D : ℝ} {σStar : Fin N → ℝ}
    (hn_cd : ∀ k, ContDiffOn ℝ 1 (n k) (Set.Icc l u))
    (hd_cd : ∀ k, ContDiffOn ℝ 1 (d k) (Set.Icc l u))
    (hn_mono : ∀ k, StrictMonoOn (n k) (Set.Icc l u))
    (hratio_anti : ∀ k, StrictAntiOn (marginalRatio (n k) (d k) (Set.Icc l u)) (Set.Icc l u))
    (hratio_neg : ∀ k, ∀ σ ∈ Set.Icc l u, marginalRatio (n k) (d k) (Set.Icc l u) σ < 0)
    (hopt : IsOptimalAlloc n d l u D σStar) (hfeas : σStar ∈ allocFeasibleSet d l u D)
    {k₁ k₂ : Fin N} (hdom : FunDomGe (marginalRatio (n k₁) (d k₁) (Set.Icc l u))
      (marginalRatio (n k₂) (d k₂) (Set.Icc l u)) (Set.Icc l u)) :
    σStar k₂ ≤ σStar k₁ := by
  by_cases hlu : l < u
  · have hb := fun k ↦
      contDiffOn_marginalRatio_Ioo (hn_cd k) (hd_cd k) (hratio_anti k) (hratio_neg k)
    refine le_of_isOptimalAlloc_of_strictAntiOn_ratio
      (fun k ↦ (hn_cd k).continuousOn) (fun k ↦ (hd_cd k).continuousOn) hn_mono
      (fun k ↦ (hb k).1) (fun k ↦ (hb k).2.1) (fun k ↦ (hb k).2.2.2.1) (fun k ↦ (hb k).2.2.2.2)
      hopt hfeas (funDomGe_iff.mpr fun x hx ↦ ?_)
    rw [← (hb k₁).2.2.1 x hx, ← (hb k₂).2.2.1 x hx]
    exact (funDomGe_iff.mp hdom) x ⟨hx.1.le, hx.2.le⟩
  · have hbds := (mem_allocFeasibleSet_iff.mp hfeas).1
    linarith [(hbds k₁).1, (hbds k₁).2, (hbds k₂).1, (hbds k₂).2]

/-- Strict interior resource allocation consistency on $\Xi = [l, u]$: if
$\mathcal{I}_{k_1} \succ \mathcal{I}_{k_2}$ on $[l, u]$ and $\sigma^*_{k_1}, \sigma^*_{k_2} \in
(l, u)$, then $\sigma^*_{k_2} < \sigma^*_{k_1}$. -/
theorem lt_of_isOptimalAlloc {N : ℕ} {n d : Fin N → ℝ → ℝ} {l u D : ℝ} {σStar : Fin N → ℝ}
    (hn_cd : ∀ k, ContDiffOn ℝ 1 (n k) (Set.Icc l u))
    (hd_cd : ∀ k, ContDiffOn ℝ 1 (d k) (Set.Icc l u))
    (hn_mono : ∀ k, StrictMonoOn (n k) (Set.Icc l u))
    (hratio_anti : ∀ k, StrictAntiOn (marginalRatio (n k) (d k) (Set.Icc l u)) (Set.Icc l u))
    (hratio_neg : ∀ k, ∀ σ ∈ Set.Icc l u, marginalRatio (n k) (d k) (Set.Icc l u) σ < 0)
    (hopt : IsOptimalAlloc n d l u D σStar) (hfeas : σStar ∈ allocFeasibleSet d l u D)
    {k₁ k₂ : Fin N} (hdom : FunDomGt (marginalRatio (n k₁) (d k₁) (Set.Icc l u))
      (marginalRatio (n k₂) (d k₂) (Set.Icc l u)) (Set.Icc l u))
    (hσ₁ : σStar k₁ ∈ Set.Ioo l u) (hσ₂ : σStar k₂ ∈ Set.Ioo l u) :
    σStar k₂ < σStar k₁ := by
  have hb := fun k ↦
    contDiffOn_marginalRatio_Ioo (hn_cd k) (hd_cd k) (hratio_anti k) (hratio_neg k)
  refine lt_of_isOptimalAlloc_of_strictAntiOn_ratio
    (fun k ↦ (hn_cd k).continuousOn) (fun k ↦ (hd_cd k).continuousOn) hn_mono
    (fun k ↦ (hb k).1) (fun k ↦ (hb k).2.1) (fun k ↦ (hb k).2.2.2.1) (fun k ↦ (hb k).2.2.2.2)
    hopt hfeas (funDomGt_iff.mpr fun x hx ↦ ?_) hσ₁ hσ₂
  rw [← (hb k₁).2.2.1 x hx, ← (hb k₂).2.2.1 x hx]
  exact (funDomGt_iff.mp hdom) x ⟨hx.1.le, hx.2.le⟩

/-- Combined resource allocation consistency pairing weak coordinate ordering under weak
marginal-ratio dominance and strict interior ordering under strict marginal-ratio dominance. -/
theorem isOptimalAlloc_consistency {N : ℕ} {n d : Fin N → ℝ → ℝ} {l u D : ℝ} {σStar : Fin N → ℝ}
    (hn_cd : ∀ k, ContDiffOn ℝ 1 (n k) (Set.Icc l u))
    (hd_cd : ∀ k, ContDiffOn ℝ 1 (d k) (Set.Icc l u))
    (hn_mono : ∀ k, StrictMonoOn (n k) (Set.Icc l u))
    (hratio_anti : ∀ k, StrictAntiOn (marginalRatio (n k) (d k) (Set.Icc l u)) (Set.Icc l u))
    (hratio_neg : ∀ k, ∀ σ ∈ Set.Icc l u, marginalRatio (n k) (d k) (Set.Icc l u) σ < 0)
    (hopt : IsOptimalAlloc n d l u D σStar) (hfeas : σStar ∈ allocFeasibleSet d l u D)
    (k₁ k₂ : Fin N) :
    (FunDomGe (marginalRatio (n k₁) (d k₁) (Set.Icc l u))
        (marginalRatio (n k₂) (d k₂) (Set.Icc l u)) (Set.Icc l u) → σStar k₂ ≤ σStar k₁) ∧
    (FunDomGt (marginalRatio (n k₁) (d k₁) (Set.Icc l u))
        (marginalRatio (n k₂) (d k₂) (Set.Icc l u)) (Set.Icc l u) ∧
        σStar k₁ ∈ Set.Ioo l u ∧ σStar k₂ ∈ Set.Ioo l u → σStar k₂ < σStar k₁) :=
  ⟨le_of_isOptimalAlloc hn_cd hd_cd hn_mono hratio_anti hratio_neg hopt hfeas,
   fun ⟨hdom, hσ₁, hσ₂⟩ ↦
     lt_of_isOptimalAlloc hn_cd hd_cd hn_mono hratio_anti hratio_neg hopt hfeas hdom hσ₁ hσ₂⟩

/-- Genuine-carrier counterexample showing that under literal `StrictMonoOn` of negative marginal
ratios $\mathcal{I}_k = n_k' / d_k' < 0$ on $[l, u]$, a global minimizer $\sigma^*$ can satisfy
all standing nonnegativity, $C^1$, monotonicity, and dominance assumptions while violating
$\sigma^*_1 \le \sigma^*_0$ ($N = 2$, $[l, u] = [3, 4]$, $D = 25$, $n_k(\sigma) = \sigma$,
$d_k(\sigma) = 25 - \sigma^2$, $\sigma^* = (3, 4)$). -/
theorem exists_counterexample_strictMonoOn_marginalRatio :
    ∃ (n d : Fin 2 → ℝ → ℝ) (l u D : ℝ) (σStar : Fin 2 → ℝ),
      l < u ∧ 0 < D ∧ (∀ k, Set.MapsTo (n k) (Set.Icc l u) (Set.Ici 0)) ∧
      (∀ k, Set.MapsTo (d k) (Set.Icc l u) (Set.Ici 0)) ∧
      (∀ k, ContDiffOn ℝ 1 (n k) (Set.Icc l u)) ∧ (∀ k, ContDiffOn ℝ 1 (d k) (Set.Icc l u)) ∧
      (∀ k, StrictMonoOn (n k) (Set.Icc l u)) ∧
      (∀ k, StrictMonoOn (marginalRatio (n k) (d k) (Set.Icc l u)) (Set.Icc l u)) ∧
      (∀ k, ∀ σ ∈ Set.Icc l u, marginalRatio (n k) (d k) (Set.Icc l u) σ < 0) ∧
      σStar ∈ allocFeasibleSet d l u D ∧ IsOptimalAlloc n d l u D σStar ∧
      FunDomGe (marginalRatio (n 0) (d 0) (Set.Icc l u))
        (marginalRatio (n 1) (d 1) (Set.Icc l u)) (Set.Icc l u) ∧ σStar 0 < σStar 1 := by
  have hmr : ∀ σ ∈ Set.Icc (3 : ℝ) 4,
      marginalRatio (fun x ↦ x) (fun x ↦ 25 - x ^ 2) (Set.Icc 3 4) σ = -1 / (2 * σ) := by
    intro σ hσ
    have hdn : HasDerivAt (fun x : ℝ ↦ x) 1 σ := hasDerivAt_id σ
    have hdd : HasDerivAt (fun x : ℝ ↦ 25 - x ^ 2) (0 - 2 * σ ^ (2 - 1)) σ :=
      (hasDerivAt_const σ (25 : ℝ)).sub (hasDerivAt_pow 2 σ)
    rw [marginalRatio_eq_deriv_div (by norm_num) hσ hdn.differentiableAt hdd.differentiableAt,
      hdn.deriv, hdd.deriv]
    field_simp [show σ ≠ 0 by linarith [hσ.1]]; ring
  refine ⟨fun _ σ ↦ σ, fun _ σ ↦ 25 - σ ^ 2, 3, 4, 25, ![3, 4],
    by norm_num, by norm_num, fun _ _ hσ ↦ le_trans (by norm_num) hσ.1,
    fun _ σ hσ ↦ show 0 ≤ 25 - σ ^ 2 by nlinarith [hσ.1, hσ.2], fun _ ↦ contDiffOn_id,
    fun _ ↦ contDiffOn_const.sub (contDiffOn_id.pow 2), fun _ _ _ _ _ hxy ↦ hxy,
    ?_, ?_, ?_, ?_, funDomGe_iff.mpr fun _ _ ↦ le_rfl, by norm_num⟩
  · intro _ x hx y hy hxy
    rw [hmr x hx, hmr y hy, neg_div, neg_div, one_div, one_div, neg_lt_neg_iff]
    exact inv_strictAnti₀ (by linarith [hx.1]) (by linarith)
  · intro _ σ hσ; rw [hmr σ hσ]; exact div_neg_of_neg_of_pos (by norm_num) (by linarith [hσ.1])
  · rw [mem_allocFeasibleSet_iff]
    exact ⟨fun k ↦ by fin_cases k <;> simp <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  · rw [isOptimalAlloc_iff, isMinOn_iff]; intro σ hσ
    rcases mem_allocFeasibleSet_iff.mp hσ with ⟨hbds, hsum⟩
    rcases hbds 0 with ⟨hb₀_lo, hb₀_hi⟩; have hb₁_lo : 3 ≤ σ 1 := (hbds 1).1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hsum ⊢
    have hsq : σ 0 ^ 2 + σ 1 ^ 2 = 25 := by linarith
    have hmul : 0 ≤ (σ 0 ^ 2 - 9) * (16 - σ 0 ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
    have hprod_pos : 0 < σ 0 * σ 1 := by positivity
    have hprod : 12 ≤ σ 0 * σ 1 := by nlinarith
    have hsum_sq : 49 ≤ (σ 0 + σ 1) ^ 2 := by nlinarith
    nlinarith

/-! ### 3. Cubic-Linear / Negative-Logarithm Illustrative Example -/

/-- Cubic-weighted linear objective term $n_k(\sigma) = (k + 1)^3 \sigma$. -/
def cubicLinearObjective {N : ℕ} (k : Fin N) (σ : ℝ) : ℝ := ((k : ℝ) + 1) ^ 3 * σ

theorem cubicLinearObjective_def {N : ℕ} (k : Fin N) :
    cubicLinearObjective k = fun σ ↦ ((k : ℝ) + 1) ^ 3 * σ := by rfl

@[simp, grind =]
theorem cubicLinearObjective_apply {N : ℕ} (k : Fin N) (σ : ℝ) :
    cubicLinearObjective k σ = ((k : ℝ) + 1) ^ 3 * σ := by rfl

/-- Negative-logarithm budget function $d_k(\sigma) = -\log(\sigma)$. -/
noncomputable def negLogBudgetCost (σ : ℝ) : ℝ := -Real.log σ

theorem negLogBudgetCost_def : negLogBudgetCost = fun σ ↦ -Real.log σ := by rfl

@[simp, grind =]
theorem negLogBudgetCost_apply (σ : ℝ) : negLogBudgetCost σ = -Real.log σ := by rfl

/-- Both `cubicLinearObjective k` and `negLogBudgetCost` are $C^1$ on $[1, 10^5]$, and
`cubicLinearObjective k` is strictly increasing on $[1, 10^5]$. -/
theorem contDiffOn_and_strictMonoOn_cubicLinearObjective {N : ℕ} (k : Fin N) :
    ContDiffOn ℝ 1 (cubicLinearObjective k) (Set.Icc 1 (10 ^ 5)) ∧
      ContDiffOn ℝ 1 negLogBudgetCost (Set.Icc 1 (10 ^ 5)) ∧
      StrictMonoOn (cubicLinearObjective k) (Set.Icc 1 (10 ^ 5)) := by
  refine ⟨?_, ?_, fun x _ y _ hxy ↦ ?_⟩
  · rw [cubicLinearObjective_def]; exact contDiffOn_const.mul contDiffOn_id
  · rw [negLogBudgetCost_def]
    exact (Real.contDiffOn_log.mono fun σ hσ ↦ by simp; linarith [hσ.1]).neg
  · simp only [cubicLinearObjective_apply]; exact mul_lt_mul_of_pos_left hxy (by positivity)

/-- Exact marginal ratio formula on $[1, 10^5]$: dividing $n_k'(\sigma) = (k + 1)^3$ by
$d_k'(\sigma) = -\sigma^{-1}$ yields $\mathcal{I}_k(\sigma) = -(k + 1)^3 \sigma$. -/
theorem marginalRatio_cubicLinearObjective_negLogBudgetCost {N : ℕ} (k : Fin N) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 1 (10 ^ 5)) :
    marginalRatio (cubicLinearObjective k) negLogBudgetCost (Set.Icc 1 (10 ^ 5)) σ =
      -(((k : ℝ) + 1) ^ 3 * σ) := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ.1
  have hdn : HasDerivAt (cubicLinearObjective k) (((k : ℝ) + 1) ^ 3 * 1) σ := by
    rw [cubicLinearObjective_def]; exact (hasDerivAt_id σ).const_mul (((k : ℝ) + 1) ^ 3)
  have hdd : HasDerivAt negLogBudgetCost (-σ⁻¹) σ := by
    rw [negLogBudgetCost_def]; exact (Real.hasDerivAt_log hσ_pos.ne').neg
  rw [marginalRatio_eq_deriv_div (by norm_num) hσ hdn.differentiableAt hdd.differentiableAt,
    hdn.deriv, hdd.deriv]; field_simp [hσ_pos.ne']

/-- For $\sigma > 1$, the ratio $-(k + 1)^3 \sigma$ differs from $-(k + 1)^3 \sigma^{-1}$. -/
theorem marginalRatio_cubicLinearObjective_ne_inv {N : ℕ} (k : Fin N) {σ : ℝ}
    (hσ_gt : 1 < σ) (hσ_le : σ ≤ 10 ^ 5) :
    marginalRatio (cubicLinearObjective k) negLogBudgetCost (Set.Icc 1 (10 ^ 5)) σ ≠
      -(((k : ℝ) + 1) ^ 3 * σ⁻¹) := by
  rw [marginalRatio_cubicLinearObjective_negLogBudgetCost k ⟨hσ_gt.le, hσ_le⟩]; intro heq
  have hk_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 3 := by positivity
  have hlt : σ⁻¹ < σ := lt_trans (inv_lt_one_of_one_lt₀ hσ_gt) hσ_gt
  nlinarith

/-- On $[1, 10^5]$, the marginal ratio of `cubicLinearObjective k` and `negLogBudgetCost` is
strictly decreasing (`StrictAntiOn`) and strictly negative. -/
theorem strictAntiOn_marginalRatio_cubicLinearObjective {N : ℕ} (k : Fin N) :
    StrictAntiOn
      (marginalRatio (cubicLinearObjective k) negLogBudgetCost (Set.Icc 1 (10 ^ 5)))
      (Set.Icc 1 (10 ^ 5)) ∧
    ∀ σ ∈ Set.Icc 1 (10 ^ 5),
      marginalRatio (cubicLinearObjective k) negLogBudgetCost (Set.Icc 1 (10 ^ 5)) σ < 0 := by
  have hk_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 3 := by positivity
  refine ⟨fun x hx y hy hxy ↦ ?_, fun σ hσ ↦ ?_⟩
  · rw [marginalRatio_cubicLinearObjective_negLogBudgetCost k hx,
      marginalRatio_cubicLinearObjective_negLogBudgetCost k hy, neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left hxy hk_pos
  · rw [marginalRatio_cubicLinearObjective_negLogBudgetCost k hσ]
    exact neg_lt_zero.mpr (mul_pos hk_pos (lt_of_lt_of_le zero_lt_one hσ.1))

/-- Whenever $k_1 \le k_2$, $\mathcal{I}_{k_1}$ weakly dominates $\mathcal{I}_{k_2}$ on
$[1, 10^5]$. -/
theorem funDomGe_marginalRatio_cubicLinearObjective {N : ℕ} {k₁ k₂ : Fin N} (hle : k₁ ≤ k₂) :
    FunDomGe
      (marginalRatio (cubicLinearObjective k₁) negLogBudgetCost (Set.Icc 1 (10 ^ 5)))
      (marginalRatio (cubicLinearObjective k₂) negLogBudgetCost (Set.Icc 1 (10 ^ 5)))
      (Set.Icc 1 (10 ^ 5)) := by
  rw [funDomGe_iff]; intro σ hσ
  rw [marginalRatio_cubicLinearObjective_negLogBudgetCost k₁ hσ,
    marginalRatio_cubicLinearObjective_negLogBudgetCost k₂ hσ, neg_le_neg_iff]
  have hk_le : ((k₁ : ℝ) + 1) ≤ ((k₂ : ℝ) + 1) := by
    have hnat : (k₁ : ℕ) ≤ (k₂ : ℕ) := hle
    exact_mod_cast Nat.add_le_add_right hnat 1
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk_le 3)
    (le_trans zero_le_one hσ.1)

/-! ### 4. Permutation Ranking and Accuracy-Controlled Master Problem Consistency -/

/-- Reordering corollary for separable resource allocation: if $\tau(k_1) < \tau(k_2)$ implies
$\mathcal{I}_{k_1} \succeq \mathcal{I}_{k_2}$, then $\tau(k_1) < \tau(k_2)$ implies
$\sigma^*_{k_2} \le \sigma^*_{k_1}$ at every optimal allocation $\sigma^*$. -/
theorem le_of_isOptimalAlloc_of_rank_lt {N : ℕ} {n d : Fin N → ℝ → ℝ} {l u D : ℝ}
    {σStar : Fin N → ℝ} {τ : Equiv.Perm (Fin N)}
    (hn_cd : ∀ k, ContDiffOn ℝ 1 (n k) (Set.Icc l u))
    (hd_cd : ∀ k, ContDiffOn ℝ 1 (d k) (Set.Icc l u))
    (hn_mono : ∀ k, StrictMonoOn (n k) (Set.Icc l u))
    (hratio_anti : ∀ k, StrictAntiOn (marginalRatio (n k) (d k) (Set.Icc l u)) (Set.Icc l u))
    (hratio_neg : ∀ k, ∀ σ ∈ Set.Icc l u, marginalRatio (n k) (d k) (Set.Icc l u) σ < 0)
    (hopt : IsOptimalAlloc n d l u D σStar) (hfeas : σStar ∈ allocFeasibleSet d l u D)
    (hord : ∀ k₁ k₂, τ k₁ < τ k₂ → FunDomGe (marginalRatio (n k₁) (d k₁) (Set.Icc l u))
      (marginalRatio (n k₂) (d k₂) (Set.Icc l u)) (Set.Icc l u))
    {k₁ k₂ : Fin N} (hrank : τ k₁ < τ k₂) : σStar k₂ ≤ σStar k₁ :=
  le_of_isOptimalAlloc hn_cd hd_cd hn_mono hratio_anti hratio_neg hopt hfeas (hord k₁ k₂ hrank)

private lemma master_allocFeasibleSet_eq {N : ℕ} (b : Fin N → ℝ) (h : ℝ → ℝ) (δBar m M : ℝ) :
    allocFeasibleSet (fun k σ ↦ b k * h σ) (m * δBar) (M * δBar)
        (oracleBudget b h (fun _ ↦ δBar)) = accuracyFeasibleSet b h δBar m M := by
  ext δ; simp [mem_allocFeasibleSet_iff, mem_accuracyFeasibleSet_iff, oracleBudget_apply]

private lemma master_isOptimalAlloc_iff {N : ℕ} (a b : Fin N → ℝ) (h : ℝ → ℝ) (δBar m M : ℝ)
    (δStar : Fin N → ℝ) :
    IsOptimalAlloc (fun k σ ↦ a k * σ) (fun k σ ↦ b k * h σ) (m * δBar) (M * δBar)
        (oracleBudget b h (fun _ ↦ δBar)) δStar ↔
      IsOptimalAccuracySchedule a b h δBar m M δStar := by
  rw [isOptimalAlloc_iff, isOptimalAccuracySchedule_iff, master_allocFeasibleSet_eq,
    linearInexactImpact_def]

private lemma master_deriv_ratio_eq {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ} {l u : ℝ}
    (hB : IsTunableOracleCost b h (Set.Icc l u)) (k : Fin N) {x : ℝ} (hx : x ∈ Set.Ioo l u) :
    deriv (fun σ ↦ a k * σ) x / deriv (fun σ ↦ b k * h σ) x =
      (a k / b k) * (deriv h x)⁻¹ := by
  rcases isTunableOracleCost_iff.mp hB with ⟨hb, _, _, _, hdiff, _, _⟩
  have hx_int : x ∈ interior (Set.Icc l u) := by rwa [interior_Icc]
  have hdn : deriv (fun σ ↦ a k * σ) x = a k := by simp
  rw [hdn, ((hdiff x hx_int).hasDerivAt.const_mul (b k)).deriv]; field_simp [(hb.pos k).ne']

/-- Under `IsTunableOracleCost` on $[l, u]$ and $a \succ 0$, each master-problem marginal ratio
$a_k / (b_k h'(\sigma))$ is strictly decreasing (`StrictAntiOn`) and negative on $(l, u)$. -/
theorem strictAntiOn_master_marginalRatio_Ioo {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ} {l u : ℝ}
    (ha : CoordLt 0 a) (hB : IsTunableOracleCost b h (Set.Icc l u)) (k : Fin N) :
    StrictAntiOn (fun σ ↦ deriv (fun z ↦ a k * z) σ / deriv (fun z ↦ b k * h z) σ) (Set.Ioo l u) ∧
    ∀ σ ∈ Set.Ioo l u, deriv (fun z ↦ a k * z) σ / deriv (fun z ↦ b k * h z) σ < 0 := by
  rcases isTunableOracleCost_iff.mp hB with ⟨hb, _, _, _, _, _, hmono⟩
  have hab_pos : 0 < a k / b k := div_pos (ha.pos k) (hb.pos k)
  rw [interior_Icc] at hmono
  refine ⟨fun x hx y hy hxy ↦ ?_, fun σ hσ ↦ ?_⟩
  · dsimp only
    rw [master_deriv_ratio_eq (a := a) hB k hx, master_deriv_ratio_eq (a := a) hB k hy]
    have hinv := (inv_lt_inv_of_neg (hB.deriv_neg_on_Ioo hy) (hB.deriv_neg_on_Ioo hx)).mpr
      (hmono hx hy hxy)
    exact mul_lt_mul_of_pos_left hinv hab_pos
  · rw [master_deriv_ratio_eq (a := a) hB k hσ]
    exact mul_neg_of_pos_of_neg hab_pos (inv_lt_zero.mpr (hB.deriv_neg_on_Ioo hσ))

/-- Under `IsTunableOracleCost` on $[m \bar{\delta}, M \bar{\delta}]$ and $a \succ 0$,
$b_{k_1} / a_{k_1} \ge b_{k_2} / a_{k_2}$ implies $\delta^*_{k_1} \ge \delta^*_{k_2}$. -/
theorem le_of_isOptimalAccuracySchedule_of_ratio_ge {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {δStar : Fin N → ℝ} (ha : CoordLt 0 a)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hopt : IsOptimalAccuracySchedule a b h δBar m M δStar)
    (hfeas : δStar ∈ accuracyFeasibleSet b h δBar m M) {k₁ k₂ : Fin N}
    (hratio : b k₂ / a k₂ ≤ b k₁ / a k₁) : δStar k₂ ≤ δStar k₁ := by
  rcases isTunableOracleCost_iff.mp hB with ⟨hb, _, hcont, _, hdiff, _, _⟩
  rw [interior_Icc] at hdiff
  refine le_of_isOptimalAlloc_of_strictAntiOn_ratio (n := fun k σ ↦ a k * σ)
    (d := fun k σ ↦ b k * h σ) (l := m * δBar) (u := M * δBar)
    (D := oracleBudget b h (fun _ ↦ δBar)) (fun _ ↦ continuousOn_const.mul continuousOn_id)
    (fun _ ↦ continuousOn_const.mul hcont)
    (fun k _ _ _ _ hxy ↦ mul_lt_mul_of_pos_left hxy (ha.pos k))
    (fun k _ _ ↦ differentiableAt_id.const_mul (a k)) (fun k x hx ↦ (hdiff x hx).const_mul (b k))
    (fun k ↦ (strictAntiOn_master_marginalRatio_Ioo ha hB k).1)
    (fun k ↦ (strictAntiOn_master_marginalRatio_Ioo ha hB k).2)
    ((master_isOptimalAlloc_iff a b h δBar m M δStar).mpr hopt)
    (by rwa [master_allocFeasibleSet_eq]) (funDomGe_iff.mpr fun x hx ↦ ?_)
  rw [master_deriv_ratio_eq hB k₁ hx, master_deriv_ratio_eq hB k₂ hx]
  have hab_le : a k₁ / b k₁ ≤ a k₂ / b k₂ := by
    simpa [inv_div] using inv_anti₀ (div_pos (hb.pos k₂) (ha.pos k₂)) hratio
  exact mul_le_mul_of_nonpos_right hab_le (inv_lt_zero.mpr (hB.deriv_neg_on_Ioo hx)).le

/-- Descending-rank consistency: if $\rho$ ranks $\nu_k = b_k / a_k$ descendingly, then
$\rho(k_1) < \rho(k_2)$ implies $\delta^*_{k_2} \le \delta^*_{k_1}$. -/
theorem le_of_isOptimalAccuracySchedule_of_rank_lt {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {δStar : Fin N → ℝ} {ρ : Equiv.Perm (Fin N)} (ha : CoordLt 0 a)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hopt : IsOptimalAccuracySchedule a b h δBar m M δStar)
    (hfeas : δStar ∈ accuracyFeasibleSet b h δBar m M)
    (hρ : IsDescendingRank (fun k ↦ b k / a k) ρ) {k₁ k₂ : Fin N} (hrank : ρ k₁ < ρ k₂) :
    δStar k₂ ≤ δStar k₁ :=
  le_of_isOptimalAccuracySchedule_of_ratio_ge ha hB hopt hfeas (hρ.ge_of_lt hrank)

/-- Strict interior consistency: if $b_{k_2} / a_{k_2} < b_{k_1} / a_{k_1}$ and
$\delta^*_{k_1}, \delta^*_{k_2} \in (m \bar{\delta}, M \bar{\delta})$, then
$\delta^*_{k_2} < \delta^*_{k_1}$. -/
theorem lt_of_isOptimalAccuracySchedule_of_ratio_gt {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {δStar : Fin N → ℝ} (ha : CoordLt 0 a)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hopt : IsOptimalAccuracySchedule a b h δBar m M δStar)
    (hfeas : δStar ∈ accuracyFeasibleSet b h δBar m M) {k₁ k₂ : Fin N}
    (hratio : b k₂ / a k₂ < b k₁ / a k₁) (hδ₁ : δStar k₁ ∈ Set.Ioo (m * δBar) (M * δBar))
    (hδ₂ : δStar k₂ ∈ Set.Ioo (m * δBar) (M * δBar)) : δStar k₂ < δStar k₁ := by
  rcases isTunableOracleCost_iff.mp hB with ⟨hb, _, hcont, _, hdiff, _, _⟩
  rw [interior_Icc] at hdiff
  refine lt_of_isOptimalAlloc_of_strictAntiOn_ratio (n := fun k σ ↦ a k * σ)
    (d := fun k σ ↦ b k * h σ) (l := m * δBar) (u := M * δBar)
    (D := oracleBudget b h (fun _ ↦ δBar)) (fun _ ↦ continuousOn_const.mul continuousOn_id)
    (fun _ ↦ continuousOn_const.mul hcont)
    (fun k _ _ _ _ hxy ↦ mul_lt_mul_of_pos_left hxy (ha.pos k))
    (fun k _ _ ↦ differentiableAt_id.const_mul (a k)) (fun k x hx ↦ (hdiff x hx).const_mul (b k))
    (fun k ↦ (strictAntiOn_master_marginalRatio_Ioo ha hB k).1)
    (fun k ↦ (strictAntiOn_master_marginalRatio_Ioo ha hB k).2)
    ((master_isOptimalAlloc_iff a b h δBar m M δStar).mpr hopt)
    (by rwa [master_allocFeasibleSet_eq]) (funDomGt_iff.mpr fun x hx ↦ ?_) hδ₁ hδ₂
  rw [master_deriv_ratio_eq hB k₁ hx, master_deriv_ratio_eq hB k₂ hx]
  have hab_lt : a k₁ / b k₁ < a k₂ / b k₂ := by
    simpa [inv_div] using inv_strictAnti₀ (div_pos (hb.pos k₂) (ha.pos k₂)) hratio
  exact mul_lt_mul_of_neg_right hab_lt (inv_lt_zero.mpr (hB.deriv_neg_on_Ioo hx))

/-- Equal cost-to-impact ratios $b_{k_1} / a_{k_1} = b_{k_2} / a_{k_2}$ force equal coordinates
$\delta^*_{k_1} = \delta^*_{k_2}$ in any optimal schedule. -/
theorem eq_of_isOptimalAccuracySchedule_of_ratio_eq {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {δStar : Fin N → ℝ} (ha : CoordLt 0 a)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hopt : IsOptimalAccuracySchedule a b h δBar m M δStar)
    (hfeas : δStar ∈ accuracyFeasibleSet b h δBar m M) {k₁ k₂ : Fin N}
    (hratio : b k₁ / a k₁ = b k₂ / a k₂) : δStar k₁ = δStar k₂ :=
  le_antisymm (le_of_isOptimalAccuracySchedule_of_ratio_ge ha hB hopt hfeas hratio.le)
    (le_of_isOptimalAccuracySchedule_of_ratio_ge ha hB hopt hfeas hratio.ge)

/-- Any descending-rank permutation $\rho$ of $\nu_k = b_k / a_k$ sorts every optimal accuracy
schedule $\delta^*$ in nonincreasing order: $j \mapsto \delta^*_{\rho^{-1}(j)}$ is antitone. -/
theorem antitone_optimalAccuracySchedule_comp_symm {N : ℕ} {a b : Fin N → ℝ} {h : ℝ → ℝ}
    {δBar m M : ℝ} {δStar : Fin N → ℝ} {ρ : Equiv.Perm (Fin N)} (ha : CoordLt 0 a)
    (hB : IsTunableOracleCost b h (Set.Icc (m * δBar) (M * δBar)))
    (hopt : IsOptimalAccuracySchedule a b h δBar m M δStar)
    (hfeas : δStar ∈ accuracyFeasibleSet b h δBar m M)
    (hρ : IsDescendingRank (fun k ↦ b k / a k) ρ) : Antitone (fun j : Fin N ↦ δStar (ρ.symm j)) :=
  fun _ _ hj ↦ le_of_isOptimalAccuracySchedule_of_ratio_ge ha hB hopt hfeas
    ((isDescendingRank_iff.mp hρ) hj)

end Papers.arxiv_2309_07787
