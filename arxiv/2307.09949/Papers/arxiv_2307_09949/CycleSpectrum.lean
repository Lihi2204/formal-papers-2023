module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Gerencsér, Julien M. Hendrickx,
   "Improved Mixing Rates of Directed Cycles with Additional Sparse Interconnections",
   arXiv:2307.09949, https://arxiv.org/abs/2307.09949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09949.ArcsSpectrum
public import Papers.arxiv_2307_09949.ConditionalTail

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spectral Gap Lower Bounds for the Reconnected Cycle Model

This module establishes the small-angle and large-angle eigenvalue exclusion propositions and the
main asymptotic almost sure spectral gap lower bound for the random transition matrix $H_n(A)$
(`reconnectedCycleMatrix`) of the reconnected cycle model under `cycleCutLaw n k` from
`arXiv:2307.09949`, proved completely in Lean under standard Lean axioms.

First, combining the event-level conditioning bridge and conditional second-moment tail bound from
`ConditionalTail` with the point-mass lower bound $\mathbb{P}(\sum_{i=1}^k L_i = n) \ge 1/n$ at
$L = n / k$ and the small-angle empirical moment criterion from `LowDimensional`, we prove
small-angle impossibility for $H_n(A)$ purely from Section 4 estimates. Second, combining the
conditioning bridge with the large-angle tail bound for $G_L(A)$ from `ArcsSpectrum` and choosing
$M > 1 + \rho_u$, we establish large-angle eigenvalue exclusion for $H_n(A)$. Third, we deduce the
main theorem $\lambda(H_n(A_k)) \ge k / (n \log^\gamma k)$ asymptotically almost surely for
$\gamma > 7 + \alpha$ (resolving the paper's display notation $\lambda(\bar{A})$ to
$\lambda(H_n(A_k))$), together with dense (`uniformMatrix`) and sparse (`lazyHypercubeMatrix`)
intended-domain witnesses.

## Main declarations

* **Small-angle impossibility for $H_n(A)$**:
  `exists_measureReal_not_disjoint_smallAngleRegion_cycle_le`,
  `prp_smallangle_main_of_gt_three_pi_mul`, `prp_smallangle_main`.
* **Large-angle impossibility for $H_n(A)$**:
  `exists_measureReal_not_disjoint_largeAngleRegion_cycle_le`, `prp_largeangle_main_cycle`.
* **Spectral-gap bridge and main theorem for $H_n(A)$**:
  `le_spectralGap_reconnectedCycleMatrix_of_disjoint_forbiddenRegion`,
  `exists_measureReal_not_disjoint_forbiddenRegion_cycle_le`,
  `exists_measureReal_spectralGap_reconnectedCycleMatrix_ge`, `thm_main`.
* **Dense and sparse intended-domain witnesses**:
  `exists_dense_witness_thm_main`, `exists_sparse_witness_thm_main`.

## Source correspondence

Source file: `main_arXiv.tex` (`arXiv:2307.09949`):

* Proposition 12 (`\label{prp:smallangle_main}`, Section 4, lines 453–457 and 676–700):
  `exists_measureReal_not_disjoint_smallAngleRegion_cycle_le`,
  `prp_smallangle_main_of_gt_three_pi_mul`, `prp_smallangle_main`.
* Proposition 19 (`\label{prp:largeangle_main}`, second part, Section 5, lines 723–726 and
  871–874): `exists_measureReal_not_disjoint_largeAngleRegion_cycle_le`,
  `prp_largeangle_main_cycle`.
* Theorem 6 (`\label{thm:main}`, Section 2.2, lines 181–187, and Section 5.2, lines 877–879):
  `le_spectralGap_reconnectedCycleMatrix_of_disjoint_forbiddenRegion`,
  `exists_measureReal_not_disjoint_forbiddenRegion_cycle_le`,
  `exists_measureReal_spectralGap_reconnectedCycleMatrix_ge`, `thm_main`,
  `exists_dense_witness_thm_main`, `exists_sparse_witness_thm_main`.

## Formalization Notes

In `main_arXiv.tex` line 185 (Theorem `\label{thm:main}`), the display formula writes
`\lambda(\bar A) \ge \frac{k}{n\log^\gamma k}` whereas the theorem text on line 183 specifies the
spectral gap of $H_n(A_k)$; we formalize the intended matrix $H_n(A_k)$ (`reconnectedCycleMatrix`).
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2307_09949

/-! ### 1. Growth Regime, Conditional Subsets, and Parameter Helpers -/

private lemma deltaParam_le_two_mul_epsParam_div_deltaGap' {c α M γ : ℝ} {k : ℕ}
    (hc : 0 < c) (hM : 0 < M) (hk : 2 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A ∈ classA c α k) (hratio : epsParam M γ k / deltaGap c α k ≤ 1 / 2) :
    0 ≤ deltaParam c α M γ k ∧
      deltaParam c α M γ k ≤ 2 * (epsParam M γ k / deltaGap c α k) := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  set Δ : ℝ := deltaGap c α k
  set ε : ℝ := epsParam M γ k
  have hΔ_pos : 0 < Δ := deltaGap_pos hc hk
  have hΔ_le_one : Δ ≤ 1 := deltaGap_le_one_of_mem_classA hA
  have hε_pos : 0 < ε := by
    dsimp only [ε]; rw [epsParam_def]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hlog_pos _)
  have hε_le : ε ≤ Δ / 2 := by linarith [(div_le_iff₀ hΔ_pos).mp hratio]
  have hdenom_ge : Δ / 2 ≤ 2 * Δ - Δ ^ 2 - ε := by nlinarith
  have hdenom_pos : 0 < 2 * Δ - Δ ^ 2 - ε := lt_of_lt_of_le (half_pos hΔ_pos) hdenom_ge
  rw [deltaParam_def]
  refine ⟨div_nonneg hε_pos.le hdenom_pos.le, ?_⟩
  calc ε / (2 * Δ - Δ ^ 2 - ε)
      ≤ ε / (Δ / 2) := div_le_div_of_nonneg_left hε_pos.le (half_pos hΔ_pos) hdenom_ge
    _ = 2 * (ε / Δ) := by ring

private lemma cond_arcLengthLaw_real_mono_of_inter {n k : ℕ} {L : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hL : 1 < L) {E F : Set (Fin k → ℕ)}
    (hsub : {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n} ∩ E ⊆ F) :
    ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).real E ≤
      ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).real F := by
  set S : Set (Fin k → ℕ) := {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}
  have hS_pos : 0 < (arcLengthLaw k L).real S := arcLengthLaw_real_sum_pos hk hkn hL
  have hmulE : ((arcLengthLaw k L)[|S]).real E * (arcLengthLaw k L).real S =
      (arcLengthLaw k L).real (S ∩ E) := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_mul,
      ProbabilityTheory.cond_mul_eq_inter MeasurableSet.of_discrete E (arcLengthLaw k L),
      ← Measure.real]
  have hmulF : ((arcLengthLaw k L)[|S]).real F * (arcLengthLaw k L).real S =
      (arcLengthLaw k L).real (S ∩ F) := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_mul,
      ProbabilityTheory.cond_mul_eq_inter MeasurableSet.of_discrete F (arcLengthLaw k L),
      ← Measure.real]
  refine le_of_mul_le_mul_right ?_ hS_pos
  rw [hmulE, hmulF]
  exact measureReal_mono fun ω hω ↦ ⟨hω.1, hsub hω⟩

private lemma natCast_lt_rpow_of_div_log_lt {n k : ℕ} {ρ : ℝ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hdiv : Real.log (n : ℝ) / Real.log (k : ℝ) < ρ) : (n : ℝ) < (k : ℝ) ^ ρ := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  have hlog : Real.log (n : ℝ) < ρ * Real.log (k : ℝ) := (div_lt_iff₀ hlogk).mp hdiv
  rw [Real.rpow_def_of_pos hk_pos, mul_comm]
  exact (Real.exp_log hn_pos).symm.trans_lt (Real.exp_lt_exp.mpr hlog)

private lemma log_div_ratio_eq_sub_one {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    Real.log ((n : ℝ) / (k : ℝ)) / Real.log (k : ℝ) =
      Real.log (n : ℝ) / Real.log (k : ℝ) - 1 := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [Real.log_div hn_pos.ne' hk_pos.ne', sub_div, div_self hlogk]

private lemma eventually_two_mul_le_of_div_log {ρ_l : ℝ} (hρ_l : 1 < ρ_l)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop)
    (hρ : ∀ᶠ m in atTop, ρ_l < Real.log (n m : ℝ) / Real.log (k m : ℝ)) :
    ∀ᶠ m in atTop, 2 * k m ≤ n m := by
  have hrpow : Tendsto (fun m : ℕ ↦ (k m : ℝ) ^ (ρ_l - 1)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hρ_l)).comp tendsto_natCast_atTop_atTop).comp hk
  filter_upwards [hn.eventually_ge_atTop 1, hk.eventually_ge_atTop 2, hρ,
    hrpow.eventually_ge_atTop 2] with m hnm hkm hρm hpowm
  have hk1 : (1 : ℝ) < (k m : ℝ) := by exact_mod_cast (show 1 < k m by omega)
  have hk_pos : (0 : ℝ) < (k m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr hnm
  have hlogk : 0 < Real.log (k m : ℝ) := Real.log_pos hk1
  have hlog : (ρ_l - 1) * Real.log (k m : ℝ) < Real.log ((n m : ℝ) / (k m : ℝ)) := by
    rw [← lt_div_iff₀ hlogk, log_div_ratio_eq_sub_one hnm hkm]
    linarith
  have hdiv_ge : (2 : ℝ) ≤ (n m : ℝ) / (k m : ℝ) := by
    have hexp : (k m : ℝ) ^ (ρ_l - 1) < (n m : ℝ) / (k m : ℝ) := by
      rw [Real.rpow_def_of_pos hk_pos, mul_comm]
      exact (Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log (div_pos hn_pos hk_pos))
    exact hpowm.trans hexp.le
  exact_mod_cast (le_div_iff₀ hk_pos).mp hdiv_ge

private lemma tendsto_const_mul_rpow_neg_one_zero (a : ℝ) :
    Tendsto (fun j : ℕ ↦ a * (j : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun j : ℕ ↦ a * (j : ℝ) ^ (-1 : ℝ)) atTop (𝓝 (a * 0)) := by
    simpa only [neg_eq_iff_eq_neg] using h0.const_mul a
  simpa only [mul_zero] using h1

private lemma tendsto_const_div_two_mul_natCast_zero (a : ℝ) :
    Tendsto (fun j : ℕ ↦ a / (2 * (j : ℝ))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun j : ℕ ↦ (a / 2) / (j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact h0.congr fun j ↦ by ring

private lemma tendsto_cycleCutLaw_one_of_compl_le {n k : ℕ → ℕ}
    {E : ∀ m : ℕ, Set (CycleCutConfig (n m) (k m))} {ub : ℕ → ℝ} (hub : Tendsto ub atTop (𝓝 0))
    (hvalid : ∀ᶠ m in atTop, 1 ≤ k m ∧ k m ≤ n m)
    (hle : ∀ᶠ m in atTop, (cycleCutLaw (n m) (k m)).real (E m)ᶜ ≤ ub m) :
    Tendsto (fun m ↦ (cycleCutLaw (n m) (k m)).real (E m)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m ↦ (cycleCutLaw (n m) (k m)).real (E m)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle
  have h1 : Tendsto (fun m ↦ 1 - (cycleCutLaw (n m) (k m)).real (E m)ᶜ) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine h1.congr' ?_
  filter_upwards [hvalid] with m ⟨hkm, hkn⟩
  have : IsProbabilityMeasure (cycleCutLaw (n m) (k m)) :=
    isProbabilityMeasure_cycleCutLaw hkm hkn
  have hc := probReal_compl_eq_one_sub (μ := cycleCutLaw (n m) (k m)) (s := E m)
    MeasurableSet.of_discrete
  linarith

private lemma tendsto_cycleCutLaw_one_of_eventual_bound {c α ρ_l ρ_u : ℝ} (hρ_l : 1 < ρ_l)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop)
    (hρ : ∀ᶠ m in atTop,
      ρ_l < Real.log (n m : ℝ) / Real.log (k m : ℝ) ∧
        Real.log (n m : ℝ) / Real.log (k m : ℝ) < ρ_u)
    {A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ}
    (hA : ∀ᶠ m in atTop, A m ∈ classA c α (k m))
    (E : ∀ m : ℕ, Set (CycleCutConfig (n m) (k m))) (ub : ℕ → ℝ) (k₀ : ℕ)
    (hub : Tendsto ub atTop (𝓝 0))
    (hle : ∀ m : ℕ, k₀ ≤ k m → 1 ≤ k m → 2 * k m ≤ n m →
      ρ_l < Real.log (n m : ℝ) / Real.log (k m : ℝ) →
      Real.log (n m : ℝ) / Real.log (k m : ℝ) < ρ_u →
      A m ∈ classA c α (k m) →
      (cycleCutLaw (n m) (k m)).real (E m)ᶜ ≤ ub (k m)) :
    Tendsto (fun m ↦ (cycleCutLaw (n m) (k m)).real (E m)) atTop (𝓝 1) := by
  have h2k : ∀ᶠ m in atTop, 2 * k m ≤ n m :=
    eventually_two_mul_le_of_div_log hρ_l hn hk (hρ.mono fun _ h ↦ h.1)
  have hvalid : ∀ᶠ m in atTop, 1 ≤ k m ∧ k m ≤ n m :=
    (hk.eventually_ge_atTop 1).and (h2k.mono fun _ h ↦ by omega)
  refine tendsto_cycleCutLaw_one_of_compl_le (hub.comp hk) hvalid ?_
  filter_upwards [hk.eventually_ge_atTop (max k₀ 1), h2k, hρ, hA] with m hkm hnk hρm hAm
  exact hle m (le_of_max_le_left hkm) (le_of_max_le_right hkm) hnk hρm.1 hρm.2 hAm

private lemma tendsto_forbiddenRegion_ub_zero (ρ_u : ℝ) {c_exp : ℝ} (hc_exp : 0 < c_exp) :
    Tendsto (fun j : ℕ ↦
      (j : ℝ) ^ ρ_u * Real.exp (-c_exp * (j : ℝ) / Real.log (j : ℝ) ^ (2 : ℝ)) +
        4 * (j : ℝ) ^ (-1 : ℝ) + 25 / (2 * (j : ℝ))) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_div_log_rpow_zero ρ_u hc_exp 2
  simpa only [add_zero] using
    (h1.add (tendsto_const_mul_rpow_neg_one_zero 4)).add
      (tendsto_const_div_two_mul_natCast_zero 25)

/-! ### 2. Small-Angle Eigenvalue Impossibility for $H_n(A)$ -/

/-- Quantitative explicit-tail small-angle exclusion for the reconnected cycle model $H_n(A)$:
for $c > 0$, $\alpha \ge 0$, $\rho_u > 0$, $M > 1 + \rho_u$, $M_\varphi \ge 3 \pi M$, and
$\gamma > \alpha + 1$, there exists $k_0 \in \mathbb{N}$ such that for all $k \ge k_0$, all
$n \ge 2 k$ with $\log n / \log k < \rho_u$, and all $A \in \mathcal{A}_{c,\alpha}$, the
probability under `cycleCutLaw n k` that `reconnectedCycleMatrix A cfg` has a complex eigenvalue in
`smallAngleRegion M_φ (n / k) k γ` is at most $2 k^{1 + \rho_u - M} + 25 / (2 k)$. -/
theorem exists_measureReal_not_disjoint_smallAngleRegion_cycle_le {c α ρ_u M M_φ γ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_u : 0 < ρ_u) (hM : 1 + ρ_u < M)
    (hM_φ : 3 * Real.pi * M ≤ M_φ) (hγ : α + 1 < γ) :
    ∃ k₀ : ℕ, ∀ ⦃k n : ℕ⦄, k₀ ≤ k → 2 * k ≤ n →
      Real.log (n : ℝ) / Real.log (k : ℝ) < ρ_u →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      (cycleCutLaw n k).real
        {cfg : CycleCutConfig n k |
          ¬ Disjoint (spectrum ℂ ((reconnectedCycleMatrix A cfg).map Complex.ofReal))
              (smallAngleRegion M_φ ((n : ℝ) / (k : ℝ)) k γ)} ≤
        2 * (k : ℝ) ^ (1 + ρ_u - M) + 25 / (2 * (k : ℝ)) := by
  have hM1 : 1 < M := by linarith
  obtain ⟨k₁, hk₁⟩ :=
    exists_smallAngle_empirical_moment_bound_of_mem_spectrum hc hα hM1 hM_φ hγ
  obtain ⟨k₂, hk₂⟩ := exists_cond_arcLengthLaw_sum_sq_gt_le
  obtain ⟨k₃, hk₃⟩ := exists_arcLengthLaw_sum_eq_ge_inv_natCast
  obtain ⟨k₄, hk₄⟩ := eventually_atTop.mp
    ((tendsto_epsParam_div_deltaGap_zero (M := M) hc hγ).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 96)))
  refine ⟨max (max (max k₁ k₂) (max k₃ k₄)) 2, fun k n hk hnk hρ_hi A hA ↦ ?_⟩
  have hk_ge2 : 2 ≤ k := le_of_max_le_right hk
  have hk_ge1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hkn_lt : k < n := by omega
  have hk_left := le_of_max_le_left hk
  have hk_ge_k₁ : k₁ ≤ k := le_of_max_le_left (le_of_max_le_left hk_left)
  have hk_ge_k₂ : k₂ ≤ k := le_of_max_le_right (le_of_max_le_left hk_left)
  have hk_ge_k₃ : k₃ ≤ k := le_of_max_le_left (le_of_max_le_right hk_left)
  have hk_ge_k₄ : k₄ ≤ k := le_of_max_le_right (le_of_max_le_right hk_left)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := (n : ℝ) / (k : ℝ)
  have hL2 : 2 ≤ L := (le_div_iff₀ hk_pos).mpr (by exact_mod_cast hnk)
  have hL1 : 1 ≤ L := by linarith
  have hL_gt1 : 1 < L := by linarith
  obtain ⟨hδ_nn, hδ_le⟩ := deltaParam_le_two_mul_epsParam_div_deltaGap' hc (by linarith) hk_ge2 hA
    ((hk₄ k hk_ge_k₄).le.trans (by norm_num))
  have hδ_lt : deltaParam c α M γ k < 1 / 48 := by linarith [hk₄ k hk_ge_k₄]
  rw [cycleCutLaw_real_spectrum_pred_eq_cond_arcLengthLaw hk_ge1 hkn hL_gt1 A
    (fun s ↦ ¬ Disjoint s (smallAngleRegion M_φ L k γ))]
  set P : Measure (Fin k → ℕ) := arcLengthLaw k L
  set S : Set (Fin k → ℕ) := {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}
  set Bad : Set (Fin k → ℕ) :=
    {ω : Fin k → ℕ |
      ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
          (smallAngleRegion M_φ L k γ)}
  set E₀ : Set (Fin k → ℕ) := {ω : Fin k → ℕ | ¬ ∀ i : Fin k, 1 ≤ ω i}
  set E₁ : Set (Fin k → ℕ) := (boundedArcEvent k M L)ᶜ
  set E₂ : Set (Fin k → ℕ) :=
    {ω : Fin k → ℕ | 4 * (k : ℝ) * L ^ 2 < ∑ i : Fin k, (ω i : ℝ) ^ 2}
  have hsub : S ∩ Bad ⊆ (E₀ ∪ E₁) ∪ E₂ := by
    rintro ω ⟨hωS, hωBad⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hn0, hn1⟩, hn2⟩
    have hω_pos : ∀ i : Fin k, 1 ≤ ω i := by
      simpa only [E₀, Set.mem_ofPred_eq, not_not] using hn0
    have hω_bdd : ω ∈ boundedArcEvent k M L := by
      simpa only [E₁, Set.mem_compl_iff, not_not] using hn1
    have hω_sq : ∑ i : Fin k, (ω i : ℝ) ^ 2 ≤ 4 * (k : ℝ) * L ^ 2 :=
      le_of_not_gt (by simpa only [E₂, Set.mem_ofPred_eq] using hn2)
    obtain ⟨μ, hμ_spec, hμ_small⟩ := Set.not_disjoint_iff.mp hωBad
    have hmom := hk₁ hk_ge_k₁ hL1 hA hω_pos hω_bdd hμ_small hμ_spec
    have hsum_eq : (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) = L := by
      have hcast : ∑ i : Fin k, (ω i : ℝ) = (n : ℝ) := by
        exact_mod_cast (by simpa [S] using hωS : ∑ i : Fin k, ω i = n)
      rw [hcast]; dsimp only [L]; ring
    rw [hsum_eq] at hmom
    have hsq_div : (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2 ≤ 4 * L ^ 2 := by
      calc (1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2
          ≤ (1 / (k : ℝ)) * (4 * (k : ℝ) * L ^ 2) :=
            mul_le_mul_of_nonneg_left hω_sq (by positivity)
        _ = 4 * L ^ 2 := by field_simp [hk_pos.ne']
    have hL_sq_pos : 0 < L ^ 2 := by positivity
    have hub : 12 * deltaParam c α M γ k * ((1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2) <
        L ^ 2 := by
      calc 12 * deltaParam c α M γ k * ((1 / (k : ℝ)) * ∑ i : Fin k, (ω i : ℝ) ^ 2)
          ≤ 12 * deltaParam c α M γ k * (4 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_div (by positivity)
        _ < 12 * (1 / 48 : ℝ) * (4 * L ^ 2) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = L ^ 2 := by ring
    linarith
  have hC_le : (P[|S]).real Bad ≤ (P[|S]).real E₀ + (P[|S]).real E₁ + (P[|S]).real E₂ := by
    calc (P[|S]).real Bad
        ≤ (P[|S]).real ((E₀ ∪ E₁) ∪ E₂) :=
          cond_arcLengthLaw_real_mono_of_inter hk_ge1 hkn hL_gt1 hsub
      _ ≤ (P[|S]).real (E₀ ∪ E₁) + (P[|S]).real E₂ := measureReal_union_le _ _
      _ ≤ ((P[|S]).real E₀ + (P[|S]).real E₁) + (P[|S]).real E₂ :=
          add_le_add (measureReal_union_le _ _) le_rfl
  have hE₀_zero : (P[|S]).real E₀ ≤ 0 := by
    refine (cond_arcLengthLaw_real_le_div hk_ge1 hkn hL_gt1 E₀).trans ?_
    have hP0 : P.real E₀ = 0 := by
      rw [Measure.real, ae_iff.mp (ae_one_le_arcLengthLaw k hL1), ENNReal.toReal_zero]
    rw [hP0, zero_div]
  have hE₁_le : (P[|S]).real E₁ ≤ 2 * (k : ℝ) ^ (1 + ρ_u - M) := by
    have hdiv := cond_arcLengthLaw_real_le_div hk_ge1 hkn hL_gt1 E₁
    have hnum : P.real E₁ ≤ 2 * (k : ℝ) ^ (1 - M) :=
      measureReal_compl_boundedArcEvent_le hL1 hk_ge1
    have hden : 1 / (n : ℝ) ≤ P.real S := hk₃ hk_ge_k₃ hkn_lt
    have hn_lt : (n : ℝ) < (k : ℝ) ^ ρ_u := natCast_lt_rpow_of_div_log_lt (by omega) hk_ge2 hρ_hi
    have hpow_eq : (k : ℝ) ^ ρ_u * (k : ℝ) ^ (1 - M) = (k : ℝ) ^ (1 + ρ_u - M) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    calc (P[|S]).real E₁
        ≤ P.real E₁ / P.real S := hdiv
      _ ≤ (2 * (k : ℝ) ^ (1 - M)) / (1 / (n : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * ((n : ℝ) * (k : ℝ) ^ (1 - M)) := by rw [div_div_eq_mul_div, div_one]; ring
      _ ≤ 2 * ((k : ℝ) ^ ρ_u * (k : ℝ) ^ (1 - M)) := by gcongr
      _ = 2 * (k : ℝ) ^ (1 + ρ_u - M) := by rw [hpow_eq]
  have hE₂_le : (P[|S]).real E₂ ≤ 25 / (2 * (k : ℝ)) := hk₂ hk_ge_k₂ hnk
  linarith

/-- Asymptotic almost sure small-angle exclusion for the reconnected cycle model $H_n(A)$ proved
purely from Section 4 conditioning and low-dimensional empirical moment bounds: for $c > 0$,
$\alpha \ge 0$, $1 < \rho_l < \rho_u$, $\gamma > \alpha + 1$, and $M_\varphi > 3 \pi (1 + \rho_u)$,
whenever $n_m, k_m \to \infty$ with $\rho_l < \log n_m / \log k_m < \rho_u$ eventually and
$A_m \in \mathcal{A}_{c,\alpha}$ eventually, the probability that $H_{n_m}(A_m)$ has no eigenvalue
in $\mathcal{B}_\gamma$ (with $L = n_m / k_m$) tends to $1$. -/
theorem prp_smallangle_main_of_gt_three_pi_mul {c α ρ_l ρ_u γ M_φ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 1 < ρ_l) (hρ_u : ρ_l < ρ_u) (hγ : α + 1 < γ)
    (hM_φ : 3 * Real.pi * (1 + ρ_u) < M_φ)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop)
    (hρ : ∀ᶠ m in atTop,
      ρ_l < Real.log (n m : ℝ) / Real.log (k m : ℝ) ∧
        Real.log (n m : ℝ) / Real.log (k m : ℝ) < ρ_u)
    {A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ}
    (hA : ∀ᶠ m in atTop, A m ∈ classA c α (k m)) :
    Tendsto
      (fun m ↦ (cycleCutLaw (n m) (k m)).real
        {cfg : CycleCutConfig (n m) (k m) |
          Disjoint (spectrum ℂ ((reconnectedCycleMatrix (A m) cfg).map Complex.ofReal))
            (smallAngleRegion M_φ ((n m : ℝ) / (k m : ℝ)) (k m) γ)})
      atTop (𝓝 1) := by
  have hpi3 : 0 < 3 * Real.pi := by positivity
  set M : ℝ := ((1 + ρ_u) + M_φ / (3 * Real.pi)) / 2
  have hdiv : 1 + ρ_u < M_φ / (3 * Real.pi) := (lt_div_iff₀' hpi3).mpr hM_φ
  have hM : 1 + ρ_u < M := by dsimp only [M]; linarith
  have hM_le : 3 * Real.pi * M ≤ M_φ := by
    have heq : 3 * Real.pi * M = (3 * Real.pi * (1 + ρ_u) + M_φ) / 2 := by
      dsimp only [M]; field_simp [hpi3.ne']
    linarith
  obtain ⟨k₀, hk₀⟩ := exists_measureReal_not_disjoint_smallAngleRegion_cycle_le hc hα
    (by linarith : 0 < ρ_u) hM hM_le hγ
  have hub_k : Tendsto (fun j : ℕ ↦ 2 * (j : ℝ) ^ (1 + ρ_u - M) + 25 / (2 * (j : ℝ)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (-(M - (1 + ρ_u)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < M - (1 + ρ_u))).comp
        tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun j : ℕ ↦ 2 * (j : ℝ) ^ (1 + ρ_u - M)) atTop (𝓝 0) := by
      rw [show (1 + ρ_u - M : ℝ) = -(M - (1 + ρ_u)) by ring]
      simpa only [mul_zero] using h0.const_mul 2
    simpa only [add_zero] using h1.add (tendsto_const_div_two_mul_natCast_zero 25)
  refine tendsto_cycleCutLaw_one_of_eventual_bound hρ_l hn hk hρ hA _ _ k₀ hub_k
    fun m hkm _ hnk _ hρ_hi hAm ↦ by
      simpa only [Set.compl_ofPred] using hk₀ hkm hnk hρ_hi hAm

/-! ### 3. Large-Angle Eigenvalue Impossibility for $H_n(A)$ -/

/-- Quantitative explicit-tail large-angle exclusion for the reconnected cycle model $H_n(A)$:
for $c > 0$, $\alpha \ge 0$, $1 < \rho_l < \rho_u$, $M_\varphi > 0$, $\gamma > 7 + \alpha$,
$M > 1 + \rho_u$, and $\theta > 1$, there exist $c_{\mathrm{exp}} > 0$ and $k_0 \in \mathbb{N}$
such that for all $k \ge k_0$, all $n \ge 2 k$ with $\rho_l < \log n / \log k < \rho_u$, and all
$A \in \mathcal{A}_{c,\alpha}$, the probability under `cycleCutLaw n k` that
`reconnectedCycleMatrix A cfg` has a complex eigenvalue in `largeAngleRegion M_φ (n / k) k γ` is
at most $k^{\rho_u} \exp(-c_{\mathrm{exp}} k / \log^\theta k) + 2 k^{1 + \rho_u - M}$. -/
theorem exists_measureReal_not_disjoint_largeAngleRegion_cycle_le {c α ρ_l ρ_u M_φ γ M θ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 1 < ρ_l) (hρ_u : ρ_l < ρ_u) (hM_φ : 0 < M_φ)
    (hγ : 7 + α < γ) (hM : 1 + ρ_u < M) (hθ : 1 < θ) :
    ∃ c_exp > 0, ∃ k₀ : ℕ, ∀ ⦃k n : ℕ⦄, k₀ ≤ k → 2 * k ≤ n →
      ρ_l < Real.log (n : ℝ) / Real.log (k : ℝ) →
      Real.log (n : ℝ) / Real.log (k : ℝ) < ρ_u →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      (cycleCutLaw n k).real
        {cfg : CycleCutConfig n k |
          ¬ Disjoint (spectrum ℂ ((reconnectedCycleMatrix A cfg).map Complex.ofReal))
              (largeAngleRegion M_φ ((n : ℝ) / (k : ℝ)) k γ)} ≤
        (k : ℝ) ^ ρ_u * Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ θ) +
          2 * (k : ℝ) ^ (1 + ρ_u - M) := by
  have hM1 : 1 < M := by linarith
  have hρ_l' : 0 < ρ_l - 1 := sub_pos.mpr hρ_l
  have hρ_u' : ρ_l - 1 < ρ_u - 1 := by linarith
  obtain ⟨c_exp, hc_exp, k₁, hk₁⟩ :=
    exists_measureReal_not_disjoint_largeAngleRegion_arcs_le hc hα hρ_l' hρ_u' hM_φ hγ hM1 hθ
  obtain ⟨k₂, hk₂⟩ := exists_arcLengthLaw_sum_eq_ge_inv_natCast
  refine ⟨c_exp, hc_exp, max (max k₁ k₂) 2, fun k n hk hnk hρ_lo hρ_hi A hA ↦ ?_⟩
  have hk_ge2 : 2 ≤ k := le_of_max_le_right hk
  have hk_ge1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hkn_lt : k < n := by omega
  have hk_ge_k₁ : k₁ ≤ k := le_of_max_le_left (le_of_max_le_left hk)
  have hk_ge_k₂ : k₂ ≤ k := le_of_max_le_right (le_of_max_le_left hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := (n : ℝ) / (k : ℝ)
  have hL2 : 2 ≤ L := (le_div_iff₀ hk_pos).mpr (by exact_mod_cast hnk)
  have hL1 : 1 ≤ L := by linarith
  have hL_gt1 : 1 < L := by linarith
  have hlogL_lo : ρ_l - 1 < Real.log L / Real.log (k : ℝ) := by
    rw [log_div_ratio_eq_sub_one (by omega) hk_ge2]; linarith
  have hlogL_hi : Real.log L / Real.log (k : ℝ) < ρ_u - 1 := by
    rw [log_div_ratio_eq_sub_one (by omega) hk_ge2]; linarith
  set Bad : Set (Fin k → ℕ) :=
    {ω : Fin k → ℕ |
      ¬ Disjoint (spectrum ℂ ((reconnectedArcsMatrix A ω).map Complex.ofReal))
          (largeAngleRegion M_φ L k γ)}
  rw [cycleCutLaw_real_spectrum_pred_eq_cond_arcLengthLaw hk_ge1 hkn hL_gt1 A
    (fun s ↦ ¬ Disjoint s (largeAngleRegion M_φ L k γ))]
  have hdiv := cond_arcLengthLaw_real_le_div hk_ge1 hkn hL_gt1 Bad
  have hnum := hk₁ hk_ge_k₁ hL1 hlogL_lo hlogL_hi hA
  have hden : 1 / (n : ℝ) ≤ (arcLengthLaw k L).real {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n} :=
    hk₂ hk_ge_k₂ hkn_lt
  have hn_lt : (n : ℝ) < (k : ℝ) ^ ρ_u := natCast_lt_rpow_of_div_log_lt (by omega) hk_ge2 hρ_hi
  have hexp_nn : 0 ≤ Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ θ) := (Real.exp_pos _).le
  have hpow_eq : (k : ℝ) ^ ρ_u * (k : ℝ) ^ (1 - M) = (k : ℝ) ^ (1 + ρ_u - M) := by
    rw [← Real.rpow_add hk_pos]; congr 1; ring
  calc ((arcLengthLaw k L)[|{ω : Fin k → ℕ | ∑ i : Fin k, ω i = n}]).real Bad
      ≤ (arcLengthLaw k L).real Bad /
          (arcLengthLaw k L).real {ω : Fin k → ℕ | ∑ i : Fin k, ω i = n} := hdiv
    _ ≤ (Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ θ) + 2 * (k : ℝ) ^ (1 - M)) /
          (1 / (n : ℝ)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (n : ℝ) * (Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ θ) + 2 * (k : ℝ) ^ (1 - M)) :=
        by rw [div_div_eq_mul_div, div_one]; ring
    _ ≤ (k : ℝ) ^ ρ_u *
          (Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ θ) + 2 * (k : ℝ) ^ (1 - M)) :=
        mul_le_mul_of_nonneg_right hn_lt.le (by positivity)
    _ = (k : ℝ) ^ ρ_u * Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ θ) +
          2 * (k : ℝ) ^ (1 + ρ_u - M) := by rw [mul_add, ← mul_assoc, mul_comm ((k : ℝ) ^ ρ_u) 2,
            mul_assoc 2, hpow_eq]

/-- Sequential asymptotic almost sure large-angle exclusion for the reconnected cycle model
$H_n(A)$: for $c > 0$, $\alpha \ge 0$, $1 < \rho_l < \rho_u$, $M_\varphi > 0$, and
$\gamma > 7 + \alpha$, whenever $n_m, k_m \to \infty$ with $\rho_l < \log n_m / \log k_m < \rho_u$
eventually and $A_m \in \mathcal{A}_{c,\alpha}$ eventually, the probability that $H_{n_m}(A_m)$
has no eigenvalue in $\mathcal{U}_\gamma$ (with $L = n_m / k_m$) tends to $1$. -/
theorem prp_largeangle_main_cycle {c α ρ_l ρ_u M_φ γ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 1 < ρ_l) (hρ_u : ρ_l < ρ_u) (hM_φ : 0 < M_φ)
    (hγ : 7 + α < γ) {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop)
    (hρ : ∀ᶠ m in atTop,
      ρ_l < Real.log (n m : ℝ) / Real.log (k m : ℝ) ∧
        Real.log (n m : ℝ) / Real.log (k m : ℝ) < ρ_u)
    {A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ}
    (hA : ∀ᶠ m in atTop, A m ∈ classA c α (k m)) :
    Tendsto
      (fun m ↦ (cycleCutLaw (n m) (k m)).real
        {cfg : CycleCutConfig (n m) (k m) |
          Disjoint (spectrum ℂ ((reconnectedCycleMatrix (A m) cfg).map Complex.ofReal))
            (largeAngleRegion M_φ ((n m : ℝ) / (k m : ℝ)) (k m) γ)})
      atTop (𝓝 1) := by
  obtain ⟨c_exp, hc_exp, k₀, hk₀⟩ :=
    exists_measureReal_not_disjoint_largeAngleRegion_cycle_le hc hα hρ_l hρ_u hM_φ hγ
      (M := ρ_u + 2) (θ := 2) (by linarith) one_lt_two
  have hub :
      Tendsto (fun j : ℕ ↦
        (j : ℝ) ^ ρ_u * Real.exp (-c_exp * (j : ℝ) / Real.log (j : ℝ) ^ (2 : ℝ)) +
          2 * (j : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_div_log_rpow_zero ρ_u hc_exp 2
    simpa only [add_zero] using h1.add (tendsto_const_mul_rpow_neg_one_zero 2)
  refine tendsto_cycleCutLaw_one_of_eventual_bound hρ_l hn hk hρ hA _ _ k₀ hub
    fun m hkm _ hnk hρ_lo hρ_hi hAm ↦ by
      have hlexp : 1 + ρ_u - (ρ_u + 2) = (-1 : ℝ) := by ring
      simpa only [hlexp, Set.compl_ofPred] using hk₀ hkm hnk hρ_lo hρ_hi hAm

/-! ### 4. Spectral-Gap Bridge and Main Theorem for $H_n(A)$ -/

/-- Deterministic bridge from forbidden-annulus disjointness to the absolute spectral gap of
`reconnectedCycleMatrix A cfg`: when $c > 0$, $2 \le k \le n$, $A \in \mathcal{A}_{c,\alpha}$,
and `reconnectedCycleMatrix A cfg` has no complex eigenvalue in `forbiddenRegion (n / k) k γ`,
one has $\lambda(H_n(A)) \ge k / (n \log^\gamma k)$. -/
theorem le_spectralGap_reconnectedCycleMatrix_of_disjoint_forbiddenRegion {c α γ : ℝ} {n k : ℕ}
    (hc : 0 < c) (hk : 2 ≤ k) (hkn : k ≤ n) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A ∈ classA c α k) (cfg : CycleCutConfig n k)
    (hdisj : Disjoint (spectrum ℂ ((reconnectedCycleMatrix A cfg).map Complex.ofReal))
      (forbiddenRegion ((n : ℝ) / (k : ℝ)) k γ)) :
    (k : ℝ) / ((n : ℝ) * Real.log (k : ℝ) ^ γ) ≤ spectralGap (reconnectedCycleMatrix A cfg) := by
  have hH_ds : reconnectedCycleMatrix A cfg ∈ doublyStochastic ℝ (Fin n) :=
    reconnectedCycleMatrix_mem_doublyStochastic (mem_classA_iff.mp hA).1 cfg
  have hH_stoch : IsStochasticMatrix (reconnectedCycleMatrix A cfg) :=
    isStochasticMatrix_of_mem_doublyStochastic hH_ds
  have hH_irr : (reconnectedCycleMatrix A cfg).IsIrreducible :=
    isIrreducible_reconnectedCycleMatrix_of_mem_classA hc hk hA cfg
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hk.trans hkn
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_eq : 1 / (((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) ^ γ) =
      (k : ℝ) / ((n : ℝ) * Real.log (k : ℝ) ^ γ) := by
    field_simp [hk_ne]
  refine le_spectralGap_of_card_ge_two hH_ds hH_irr hcard fun μ hμ hne ↦ ?_
  have hnorm_le : ‖μ‖ ≤ 1 := Matrix.norm_le_one_of_mem_spectrum_of_isStochasticMatrix hH_stoch hμ
  by_contra! hlt
  have hge : 1 - 1 / (((n : ℝ) / (k : ℝ)) * Real.log (k : ℝ) ^ γ) ≤ ‖μ‖ := by
    rw [hdiv_eq]; linarith
  exact Set.disjoint_left.mp hdisj hμ (mem_forbiddenRegion_iff.mpr ⟨hne, hnorm_le, hge⟩)

/-- Quantitative uniform bound on the probability that `reconnectedCycleMatrix A cfg` has a complex
eigenvalue in `forbiddenRegion (n / k) k γ`: for $c > 0$, $\alpha \ge 0$, $1 < \rho_l < \rho_u$,
and $\gamma > 7 + \alpha$, there exist $c_{\mathrm{exp}} > 0$ and $k_0 \in \mathbb{N}$ such that
for all $k \ge k_0$, $n \ge 2 k$ with $\rho_l < \log n / \log k < \rho_u$, and
$A \in \mathcal{A}_{c,\alpha}$, the exception probability under `cycleCutLaw n k` is at most
$k^{\rho_u} \exp(-c_{\mathrm{exp}} k / \log^2 k) + 4 k^{-1} + 25 / (2 k)$. -/
theorem exists_measureReal_not_disjoint_forbiddenRegion_cycle_le {c α ρ_l ρ_u γ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 1 < ρ_l) (hρ_u : ρ_l < ρ_u) (hγ : 7 + α < γ) :
    ∃ c_exp > 0, ∃ k₀ : ℕ, ∀ ⦃k n : ℕ⦄, k₀ ≤ k → 2 * k ≤ n →
      ρ_l < Real.log (n : ℝ) / Real.log (k : ℝ) →
      Real.log (n : ℝ) / Real.log (k : ℝ) < ρ_u →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      (cycleCutLaw n k).real
        {cfg : CycleCutConfig n k |
          ¬ Disjoint (spectrum ℂ ((reconnectedCycleMatrix A cfg).map Complex.ofReal))
              (forbiddenRegion ((n : ℝ) / (k : ℝ)) k γ)} ≤
        (k : ℝ) ^ ρ_u * Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) +
          4 * (k : ℝ) ^ (-1 : ℝ) + 25 / (2 * (k : ℝ)) := by
  set M : ℝ := ρ_u + 2
  set M_φ : ℝ := 3 * Real.pi * M
  have hM : 1 + ρ_u < M := by dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hM_φ_pos : 0 < M_φ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hM_pos
  obtain ⟨k₁, hk₁⟩ := exists_measureReal_not_disjoint_smallAngleRegion_cycle_le hc hα
    (by linarith : 0 < ρ_u) hM le_rfl (by linarith : α + 1 < γ)
  obtain ⟨c_exp, hc_exp, k₂, hk₂⟩ :=
    exists_measureReal_not_disjoint_largeAngleRegion_cycle_le hc hα hρ_l hρ_u hM_φ_pos hγ
      (M := M) (θ := 2) hM one_lt_two
  refine ⟨c_exp, hc_exp, max (max k₁ k₂) 1, fun k n hk hnk hρ_lo hρ_hi A hA ↦ ?_⟩
  have hk_ge1 : 1 ≤ k := le_of_max_le_right hk
  have : IsProbabilityMeasure (cycleCutLaw n k) :=
    isProbabilityMeasure_cycleCutLaw hk_ge1 (by omega)
  set L : ℝ := (n : ℝ) / (k : ℝ)
  set BadF : Set (CycleCutConfig n k) :=
    {cfg | ¬ Disjoint (spectrum ℂ ((reconnectedCycleMatrix A cfg).map Complex.ofReal))
        (forbiddenRegion L k γ)}
  set BadS : Set (CycleCutConfig n k) :=
    {cfg | ¬ Disjoint (spectrum ℂ ((reconnectedCycleMatrix A cfg).map Complex.ofReal))
        (smallAngleRegion M_φ L k γ)}
  set BadL : Set (CycleCutConfig n k) :=
    {cfg | ¬ Disjoint (spectrum ℂ ((reconnectedCycleMatrix A cfg).map Complex.ofReal))
        (largeAngleRegion M_φ L k γ)}
  have hsub : BadF ⊆ BadS ∪ BadL := by
    intro cfg hcfg; by_contra hnot
    simp only [Set.mem_union, not_or, BadS, BadL, Set.mem_ofPred_eq, not_not] at hnot
    apply hcfg
    rw [← smallAngleRegion_union_largeAngleRegion M_φ L k γ, Set.disjoint_union_right]
    exact hnot
  have hlexp : 1 + ρ_u - M = (-1 : ℝ) := by dsimp only [M]; ring
  calc (cycleCutLaw n k).real BadF
      ≤ (cycleCutLaw n k).real (BadS ∪ BadL) := measureReal_mono hsub
    _ ≤ (cycleCutLaw n k).real BadS + (cycleCutLaw n k).real BadL := measureReal_union_le _ _
    _ ≤ (2 * (k : ℝ) ^ (1 + ρ_u - M) + 25 / (2 * (k : ℝ))) +
          ((k : ℝ) ^ ρ_u * Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) +
            2 * (k : ℝ) ^ (1 + ρ_u - M)) :=
        add_le_add (hk₁ (le_of_max_le_left (le_of_max_le_left hk)) hnk hρ_hi hA)
          (hk₂ (le_of_max_le_right (le_of_max_le_left hk)) hnk hρ_lo hρ_hi hA)
    _ = (k : ℝ) ^ ρ_u * Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) +
          4 * (k : ℝ) ^ (-1 : ℝ) + 25 / (2 * (k : ℝ)) := by
        rw [hlexp]; ring

/-- Quantitative high-probability spectral gap lower bound for the reconnected cycle model $H_n(A)$:
for $c > 0$, $\alpha \ge 0$, $1 < \rho_l < \rho_u$, and $\gamma > 7 + \alpha$, there exist
$c_{\mathrm{exp}} > 0$ and $k_0 \in \mathbb{N}$ such that for all $k \ge k_0$, $n \ge 2 k$ with
$\rho_l < \log n / \log k < \rho_u$, and $A \in \mathcal{A}_{c,\alpha}$, with probability at least
$1 - k^{\rho_u} \exp(-c_{\mathrm{exp}} k / \log^2 k) - 4 k^{-1} - 25 / (2 k)$ under
`cycleCutLaw n k` one has $\lambda(H_n(A)) \ge k / (n \log^\gamma k)$. -/
theorem exists_measureReal_spectralGap_reconnectedCycleMatrix_ge {c α ρ_l ρ_u γ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 1 < ρ_l) (hρ_u : ρ_l < ρ_u) (hγ : 7 + α < γ) :
    ∃ c_exp > 0, ∃ k₀ : ℕ, ∀ ⦃k n : ℕ⦄, k₀ ≤ k → 2 * k ≤ n →
      ρ_l < Real.log (n : ℝ) / Real.log (k : ℝ) →
      Real.log (n : ℝ) / Real.log (k : ℝ) < ρ_u →
      ∀ ⦃A : Matrix (Fin k) (Fin k) ℝ⦄, A ∈ classA c α k →
      1 - ((k : ℝ) ^ ρ_u * Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) +
            4 * (k : ℝ) ^ (-1 : ℝ) + 25 / (2 * (k : ℝ))) ≤
        (cycleCutLaw n k).real
          {cfg : CycleCutConfig n k |
            (k : ℝ) / ((n : ℝ) * Real.log (k : ℝ) ^ γ) ≤
              spectralGap (reconnectedCycleMatrix A cfg)} := by
  obtain ⟨c_exp, hc_exp, k₁, hk₁⟩ :=
    exists_measureReal_not_disjoint_forbiddenRegion_cycle_le hc hα hρ_l hρ_u hγ
  refine ⟨c_exp, hc_exp, max k₁ 2, fun k n hk hnk hρ_lo hρ_hi A hA ↦ ?_⟩
  have hk_ge2 : 2 ≤ k := le_of_max_le_right hk
  have : IsProbabilityMeasure (cycleCutLaw n k) :=
    isProbabilityMeasure_cycleCutLaw (by omega) (by omega)
  set Good : Set (CycleCutConfig n k) :=
    {cfg | (k : ℝ) / ((n : ℝ) * Real.log (k : ℝ) ^ γ) ≤
      spectralGap (reconnectedCycleMatrix A cfg)}
  set BadF : Set (CycleCutConfig n k) :=
    {cfg | ¬ Disjoint (spectrum ℂ ((reconnectedCycleMatrix A cfg).map Complex.ofReal))
        (forbiddenRegion ((n : ℝ) / (k : ℝ)) k γ)}
  have hsub : Goodᶜ ⊆ BadF := fun cfg hcfg ↦ by
    by_contra hnot
    exact hcfg (le_spectralGap_reconnectedCycleMatrix_of_disjoint_forbiddenRegion hc
      hk_ge2 (by omega) hA cfg (by simpa [BadF] using hnot))
  have hcompl_le :
      (cycleCutLaw n k).real Goodᶜ ≤
        (k : ℝ) ^ ρ_u * Real.exp (-c_exp * (k : ℝ) / Real.log (k : ℝ) ^ (2 : ℝ)) +
          4 * (k : ℝ) ^ (-1 : ℝ) + 25 / (2 * (k : ℝ)) :=
    (measureReal_mono hsub).trans (hk₁ (le_of_max_le_left hk) hnk hρ_lo hρ_hi hA)
  have hprob := probReal_compl_eq_one_sub (μ := cycleCutLaw n k) (s := Good)
    MeasurableSet.of_discrete
  linarith

/-- Main asymptotic almost sure spectral gap lower bound for the reconnected cycle model $H_n(A)$:
assume $n_m, k_m \to \infty$ in parallel with $\rho_l < \log n_m / \log k_m < \rho_u$ eventually
for constants $1 < \rho_l < \rho_u$, and $A_m \in \mathcal{A}_{c,\alpha}$ eventually for constants
$c > 0$, $\alpha \ge 0$. Then for every $\gamma > 7 + \alpha$, the probability under
`cycleCutLaw (n m) (k m)` that $\lambda(H_{n_m}(A_m)) \ge k_m / (n_m \log^\gamma k_m)$ tends to
$1$ as $m \to \infty$. -/
theorem thm_main {c α ρ_l ρ_u γ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 1 < ρ_l) (hρ_u : ρ_l < ρ_u) (hγ : 7 + α < γ)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop)
    (hρ : ∀ᶠ m in atTop,
      ρ_l < Real.log (n m : ℝ) / Real.log (k m : ℝ) ∧
        Real.log (n m : ℝ) / Real.log (k m : ℝ) < ρ_u)
    {A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ}
    (hA : ∀ᶠ m in atTop, A m ∈ classA c α (k m)) :
    Tendsto
      (fun m ↦ (cycleCutLaw (n m) (k m)).real
        {cfg : CycleCutConfig (n m) (k m) |
          (k m : ℝ) / ((n m : ℝ) * Real.log (k m : ℝ) ^ γ) ≤
            spectralGap (reconnectedCycleMatrix (A m) cfg)})
      atTop (𝓝 1) := by
  obtain ⟨c_exp, hc_exp, k₀, hk₀⟩ :=
    exists_measureReal_spectralGap_reconnectedCycleMatrix_ge hc hα hρ_l hρ_u hγ
  refine tendsto_cycleCutLaw_one_of_eventual_bound hρ_l hn hk hρ hA _ _ k₀
    (tendsto_forbiddenRegion_ub_zero ρ_u hc_exp) fun m hkm hk1 hnk hρ_lo hρ_hi hAm ↦ ?_
  have : IsProbabilityMeasure (cycleCutLaw (n m) (k m)) :=
    isProbabilityMeasure_cycleCutLaw hk1 (by omega)
  set Good : Set (CycleCutConfig (n m) (k m)) :=
    {cfg | (k m : ℝ) / ((n m : ℝ) * Real.log (k m : ℝ) ^ γ) ≤
      spectralGap (reconnectedCycleMatrix (A m) cfg)}
  have hge := hk₀ hkm hnk hρ_lo hρ_hi hAm
  have hprob := probReal_compl_eq_one_sub (μ := cycleCutLaw (n m) (k m)) (s := Good)
    MeasurableSet.of_discrete
  linarith

/-- Asymptotic almost sure small-angle exclusion for $H_n(A)$ at an arbitrary angle-cutoff
constant $M_\varphi \in \mathbb{R}$ under the parallel growth regime of `thm_main`:
$n_m, k_m \to \infty$, $\rho_l < \log n_m / \log k_m < \rho_u$, $A_m \in \mathcal{A}_{c,\alpha}$,
and $\gamma > 7 + \alpha$. -/
theorem prp_smallangle_main {c α ρ_l ρ_u γ : ℝ} (M_φ : ℝ)
    (hc : 0 < c) (hα : 0 ≤ α) (hρ_l : 1 < ρ_l) (hρ_u : ρ_l < ρ_u) (hγ : 7 + α < γ)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop)
    (hρ : ∀ᶠ m in atTop,
      ρ_l < Real.log (n m : ℝ) / Real.log (k m : ℝ) ∧
        Real.log (n m : ℝ) / Real.log (k m : ℝ) < ρ_u)
    {A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ}
    (hA : ∀ᶠ m in atTop, A m ∈ classA c α (k m)) :
    Tendsto
      (fun m ↦ (cycleCutLaw (n m) (k m)).real
        {cfg : CycleCutConfig (n m) (k m) |
          Disjoint (spectrum ℂ ((reconnectedCycleMatrix (A m) cfg).map Complex.ofReal))
            (smallAngleRegion M_φ ((n m : ℝ) / (k m : ℝ)) (k m) γ)})
      atTop (𝓝 1) := by
  obtain ⟨c_exp, hc_exp, k₀, hk₀⟩ :=
    exists_measureReal_not_disjoint_forbiddenRegion_cycle_le hc hα hρ_l hρ_u hγ
  refine tendsto_cycleCutLaw_one_of_eventual_bound hρ_l hn hk hρ hA _ _ k₀
    (tendsto_forbiddenRegion_ub_zero ρ_u hc_exp) fun m hkm hk1 hnk hρ_lo hρ_hi hAm ↦ ?_
  have : IsProbabilityMeasure (cycleCutLaw (n m) (k m)) :=
    isProbabilityMeasure_cycleCutLaw hk1 (by omega)
  have hsub :
      {cfg : CycleCutConfig (n m) (k m) |
        Disjoint (spectrum ℂ ((reconnectedCycleMatrix (A m) cfg).map Complex.ofReal))
          (smallAngleRegion M_φ ((n m : ℝ) / (k m : ℝ)) (k m) γ)}ᶜ ⊆
      {cfg : CycleCutConfig (n m) (k m) |
        ¬ Disjoint (spectrum ℂ ((reconnectedCycleMatrix (A m) cfg).map Complex.ofReal))
            (forbiddenRegion ((n m : ℝ) / (k m : ℝ)) (k m) γ)} := by
    intro cfg hcfg; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hcfg ⊢
    exact fun hdisj ↦ hcfg (hdisj.mono_right
      (smallAngleRegion_subset_forbiddenRegion M_φ ((n m : ℝ) / (k m : ℝ)) (k m) γ))
  exact (measureReal_mono hsub).trans (hk₀ hkm hnk hρ_lo hρ_hi hAm)

/-! ### 5. Concrete Dense and Sparse Intended-Domain Non-Vacuity Witnesses -/

private lemma log_sq_div_mem_Ioo {k : ℕ} (hk : 2 ≤ k) :
    (3 / 2 : ℝ) < Real.log ((k ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) ∧
      Real.log ((k ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) < (5 / 2 : ℝ) := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlog : Real.log (k : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog]
  constructor <;> norm_num

/-- Concrete dense witness for `thm_main`: taking $k_m = m + 2$, $n_m = (m + 2)^2$, and
$A_m = \mathrm{uniformMatrix}(m + 2) \in \mathcal{A}_{1,0}$ jointly satisfies every hypothesis of
`thm_main` (with $c = 1$, $\alpha = 0$, $\rho_l = 3/2$, $\rho_u = 5/2$) and achieves
$\lambda(H_{n_m}(A_m)) \ge k_m / (n_m \log^\gamma k_m)$ asymptotically almost surely for every
$\gamma > 7$. -/
theorem exists_dense_witness_thm_main :
    ∃ (n k : ℕ → ℕ) (A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ),
      Tendsto n atTop atTop ∧
      Tendsto k atTop atTop ∧
      (∀ m : ℕ, k m ≤ n m) ∧
      (∀ m : ℕ,
        (3 / 2 : ℝ) < Real.log (n m : ℝ) / Real.log (k m : ℝ) ∧
          Real.log (n m : ℝ) / Real.log (k m : ℝ) < (5 / 2 : ℝ)) ∧
      (∀ m : ℕ, A m ∈ classA 1 0 (k m)) ∧
      ∀ γ : ℝ, 7 < γ →
        Tendsto
          (fun m ↦ (cycleCutLaw (n m) (k m)).real
            {cfg : CycleCutConfig (n m) (k m) |
              (k m : ℝ) / ((n m : ℝ) * Real.log (k m : ℝ) ^ γ) ≤
                spectralGap (reconnectedCycleMatrix (A m) cfg)})
          atTop (𝓝 1) := by
  let k : ℕ → ℕ := fun m ↦ m + 2
  let n : ℕ → ℕ := fun m ↦ (k m) ^ 2
  let A : ∀ m : ℕ, Matrix (Fin (k m)) (Fin (k m)) ℝ := fun m ↦ uniformMatrix (k m)
  have hk : Tendsto k atTop atTop := tendsto_add_atTop_nat 2
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono (fun m ↦ by
    dsimp only [n, k]; nlinarith) hk
  have hkn : ∀ m : ℕ, k m ≤ n m := fun m ↦ by dsimp only [n, k]; nlinarith
  have hρ : ∀ m : ℕ,
      (3 / 2 : ℝ) < Real.log (n m : ℝ) / Real.log (k m : ℝ) ∧
        Real.log (n m : ℝ) / Real.log (k m : ℝ) < (5 / 2 : ℝ) :=
    fun m ↦ log_sq_div_mem_Ioo (by dsimp only [k]; omega)
  have hA : ∀ m : ℕ, A m ∈ classA 1 0 (k m) := fun m ↦
    uniformMatrix_mem_classA (by dsimp only [k]; omega) (by simp [deltaGap_def])
  refine ⟨n, k, A, hn, hk, hkn, hρ, hA, fun γ hγ ↦ ?_⟩
  exact thm_main zero_lt_one le_rfl (by norm_num) (by norm_num) (by linarith) hn hk
    (Eventually.of_forall hρ) (Eventually.of_forall hA)

/-- Genuine sparse intended-domain witness for `thm_main`: taking $k_d = 2^{d+1}$,
$n_d = (2^{d+1})^2$, and $A_d = \mathrm{lazyHypercubeMatrix}(d + 1) \in \mathcal{A}_{\log 2, 1}$
gives symmetric doubly stochastic expanders with vanishing row-support density
$|\{j : (A_d)_{i,j} \ne 0\}| / k_d \to 0$ that jointly satisfy every hypothesis of `thm_main`
(with $c = \log 2$, $\alpha = 1$, $\rho_l = 3/2$, $\rho_u = 5/2$) and achieve
$\lambda(H_{n_d}(A_d)) \ge k_d / (n_d \log^\gamma k_d)$ asymptotically almost surely for every
$\gamma > 8$. -/
theorem exists_sparse_witness_thm_main :
    ∃ (n k : ℕ → ℕ) (A : ∀ d : ℕ, Matrix (Fin (k d)) (Fin (k d)) ℝ),
      Tendsto n atTop atTop ∧
      Tendsto k atTop atTop ∧
      (∀ d : ℕ, k d ≤ n d) ∧
      (∀ d : ℕ,
        (3 / 2 : ℝ) < Real.log (n d : ℝ) / Real.log (k d : ℝ) ∧
          Real.log (n d : ℝ) / Real.log (k d : ℝ) < (5 / 2 : ℝ)) ∧
      (∀ d : ℕ, A d ∈ classA (Real.log 2) 1 (k d)) ∧
      (∀ i : ∀ d : ℕ, Fin (k d),
        Tendsto
          (fun d : ℕ ↦
            ((Finset.univ.filter fun j : Fin (k d) ↦ A d (i d) j ≠ 0).card : ℝ) / (k d : ℝ))
          atTop (𝓝 0)) ∧
      ∀ γ : ℝ, 8 < γ →
        Tendsto
          (fun d ↦ (cycleCutLaw (n d) (k d)).real
            {cfg : CycleCutConfig (n d) (k d) |
              (k d : ℝ) / ((n d : ℝ) * Real.log (k d : ℝ) ^ γ) ≤
                spectralGap (reconnectedCycleMatrix (A d) cfg)})
          atTop (𝓝 1) := by
  let k : ℕ → ℕ := fun d ↦ 2 ^ (d + 1)
  let n : ℕ → ℕ := fun d ↦ (k d) ^ 2
  let A : ∀ d : ℕ, Matrix (Fin (k d)) (Fin (k d)) ℝ := fun d ↦ lazyHypercubeMatrix (d + 1)
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun d ↦ (Nat.lt_two_pow_self (n := d + 1)).le) (tendsto_add_atTop_nat 1)
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono (fun d ↦ by
    dsimp only [n, k]; nlinarith) hk
  have hkn : ∀ d : ℕ, k d ≤ n d := fun d ↦ by dsimp only [n, k]; nlinarith
  have hρ : ∀ d : ℕ,
      (3 / 2 : ℝ) < Real.log (n d : ℝ) / Real.log (k d : ℝ) ∧
        Real.log (n d : ℝ) / Real.log (k d : ℝ) < (5 / 2 : ℝ) := fun d ↦
    log_sq_div_mem_Ioo (le_trans (by norm_num : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right two_pos (by omega)))
  have hA : ∀ d : ℕ, A d ∈ classA (Real.log 2) 1 (k d) := fun d ↦
    lazyHypercubeMatrix_mem_classA (by omega : 1 ≤ d + 1)
  have hsparse : ∀ i : ∀ d : ℕ, Fin (k d),
      Tendsto
        (fun d : ℕ ↦
          ((Finset.univ.filter fun j : Fin (k d) ↦ A d (i d) j ≠ 0).card : ℝ) / (k d : ℝ))
        atTop (𝓝 0) := by
    intro i
    refine (tendsto_lazyHypercubeMatrix_degree_density.comp (tendsto_add_atTop_nat 1)).congr
      fun d ↦ ?_
    simp only [Function.comp_apply, A, k, card_row_support_lazyHypercubeMatrix_eq]
  refine ⟨n, k, A, hn, hk, hkn, hρ, hA, hsparse, fun γ hγ ↦ ?_⟩
  exact thm_main (Real.log_pos one_lt_two) zero_le_one (by norm_num) (by norm_num)
    (by linarith) hn hk (Eventually.of_forall hρ) (Eventually.of_forall hA)

end Papers.arxiv_2307_09949
