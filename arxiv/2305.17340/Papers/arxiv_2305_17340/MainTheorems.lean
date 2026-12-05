module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Proximity Mapping
   Method for Convex-Concave Saddle-Point Problems", arXiv:2305.17340,
   https://arxiv.org/abs/2305.17340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2305_17340.BilinearAlgorithm
public import Papers.arxiv_2305_17340.BilinearBounds
public import Papers.arxiv_2305_17340.Defs
public import Papers.arxiv_2305_17340.Section2

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Main Convergence Theorems for Bilinear-Coupled APMM (`arXiv:2305.17340`, Section 4)

This module formalizes the step-size threshold lemma, the ergodic
objective-value convergence and boundedness theorem (`\label{theorem:convergencef}`, all four
parts), and the weak-cluster and finite-dimensional strong iterate convergence theorem
(`\label{theorem:pointsconvergence}`, both parts) of Hui Ouyang's *Alternating Proximity Mapping
Method for Convex-Concave Saddle-Point Problems* (`arXiv:2305.17340`).

## Main declarations

* `Papers.arxiv_2305_17340.lemma_infsup_of_lt`, `Papers.arxiv_2305_17340.lemma_infsup`.
* `Papers.arxiv_2305_17340.theorem_convergencef_energy`,
  `Papers.arxiv_2305_17340.theorem_convergencef_tail_of_lt`,
  `Papers.arxiv_2305_17340.theorem_convergencef_diff_tendsto`,
  `Papers.arxiv_2305_17340.theorem_convergencef_bounded`,
  `Papers.arxiv_2305_17340.theorem_convergencef_fktohat`,
  `Papers.arxiv_2305_17340.theorem_convergencef`.
* `Papers.arxiv_2305_17340.theorem_pointsconvergence_cluster`,
  `Papers.arxiv_2305_17340.theorem_pointsconvergence_cluster_of_finiteOn`,
  `Papers.arxiv_2305_17340.theorem_pointsconvergence_finite_dim`.

## Source correspondence

* `ccspp_proximity.tex` (Section 4, lines 1766–2214): `\label{lemma:infsup}`,
  `\label{theorem:pointsconvergence}`.

## Formalization Notes

* Proof of `\label{theorem:pointsconvergence:clusterfinitedim}`, Step 3
  (`ccspp_proximity.tex:2200-2206`): the text writes upper bounds `≤ 1/(2 inf τ)` and
  `≤ 1/(2 inf σ)` when lower-bounding the prefactors of `‖x^* - x^{k+1}‖^2` and
  `‖y^* - y^{k+1}‖^2`; the positive lower bounds from `\label{lemma:infsup}` already give
  strong convergence cleanly (here proved directly via an `ε`-`N` squeeze from `corollary_Ineqxy`).
-/

public section

open Bornology Filter Finset Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2305_17340

/-! ### Lemma 4.10: asymptotic positive lower bounds on weights -/

section StepSizeThresholds

/-- Parametric form of **Lemma**: given positive step-size sequences
`(τ k)` and `(σ k)` bounded above with `limsup τ < τBar`, `limsup σ < σBar`, `‖K‖ * τBar < 1/2`,
and `‖K‖ * σBar < 1/2`, there exists `N : ℕ` such that all four asymptotic lower bounds in
`\label{eq:lemma:infsup}` hold for every `k ≥ N`. -/
theorem lemma_infsup_of_lt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) {τ σ : ℕ → ℝ≥0}
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hτ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)))
    (hσ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (σ i : ℝ)))
    {τBar σBar : ℝ}
    (hτ_lt : Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < τBar)
    (hσ_lt : Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < σBar)
    (hKτ : ‖K‖ * τBar < 1 / 2) (hKσ : ‖K‖ * σBar < 1 / 2) :
    0 < τBar ∧ 0 < σBar ∧
      ∃ N : ℕ, ∀ k ≥ N,
        (0 < 1 / (2 * τBar) ∧ 1 / (2 * τBar) ≤ 1 / (2 * (τ (k + 1) : ℝ))) ∧
        (0 < 1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2 ∧
          1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2 ≤
            1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) ∧
        (0 < 1 / (2 * τBar) - ‖K‖ ∧ 1 / (2 * τBar) - ‖K‖ ≤ 1 / (2 * (τ k : ℝ)) - ‖K‖) ∧
        (0 < 1 / (2 * σBar) - ‖K‖ ∧ 1 / (2 * σBar) - ‖K‖ ≤ 1 / (2 * (σ k : ℝ)) - ‖K‖) := by
  have hLτ_nn : 0 ≤ Filter.limsup (fun i ↦ (τ i : ℝ)) atTop :=
    Filter.le_limsup_of_frequently_le
      (Eventually.of_forall fun i ↦ NNReal.coe_nonneg (τ i)).frequently hτ_bdd
  have hLσ_nn : 0 ≤ Filter.limsup (fun i ↦ (σ i : ℝ)) atTop :=
    Filter.le_limsup_of_frequently_le
      (Eventually.of_forall fun i ↦ NNReal.coe_nonneg (σ i)).frequently hσ_bdd
  have hτBar : 0 < τBar := hLτ_nn.trans_lt hτ_lt
  have hσBar : 0 < σBar := hLσ_nn.trans_lt hσ_lt
  have hK_nn : 0 ≤ ‖K‖ := norm_nonneg K
  have h1 : 0 < 1 / (2 * τBar) := by positivity
  have h3 : 0 < 1 / (2 * τBar) - ‖K‖ := by
    have hmul : ‖K‖ * (2 * τBar) < 1 := by linarith
    have hdiv : ‖K‖ < 1 / (2 * τBar) := (lt_div_iff₀ (by positivity)).mpr hmul
    linarith
  have h4 : 0 < 1 / (2 * σBar) - ‖K‖ := by
    have hmul : ‖K‖ * (2 * σBar) < 1 := by linarith
    have hdiv : ‖K‖ < 1 / (2 * σBar) := (lt_div_iff₀ (by positivity)).mpr hmul
    linarith
  have h2 : 0 < 1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2 := by
    have hprod : (‖K‖ * τBar) * (‖K‖ * σBar) < (1 / 2) * (1 / 2) :=
      mul_lt_mul' hKτ.le hKσ (mul_nonneg hK_nn hσBar.le) (by norm_num)
    have hlt1 : ‖K‖ ^ 2 * τBar * σBar < 1 := by linarith
    have hdiv : ‖K‖ ^ 2 * τBar / 2 < 1 / (2 * σBar) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith
  have hev_τ : ∀ᶠ k in atTop, (τ k : ℝ) < τBar :=
    Filter.eventually_lt_of_limsup_lt hτ_lt hτ_bdd
  have hev_σ : ∀ᶠ k in atTop, (σ k : ℝ) < σBar :=
    Filter.eventually_lt_of_limsup_lt hσ_lt hσ_bdd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_τ.and hev_σ)
  refine ⟨hτBar, hσBar, N, fun k hk ↦ ?_⟩
  obtain ⟨hτk, hσk⟩ := hN k hk
  obtain ⟨hτk1, hσk1⟩ := hN (k + 1) (hk.trans (Nat.le_succ k))
  have hτk_pos : (0 : ℝ) < τ k := NNReal.coe_pos.mpr (hτ k)
  have hσk_pos : (0 : ℝ) < σ k := NNReal.coe_pos.mpr (hσ k)
  have hτk1_pos : (0 : ℝ) < τ (k + 1) := NNReal.coe_pos.mpr (hτ (k + 1))
  have hσk1_pos : (0 : ℝ) < σ (k + 1) := NNReal.coe_pos.mpr (hσ (k + 1))
  have hinv_τk : 1 / (2 * τBar) ≤ 1 / (2 * (τ k : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hinv_σk : 1 / (2 * σBar) ≤ 1 / (2 * (σ k : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hinv_τk1 : 1 / (2 * τBar) ≤ 1 / (2 * (τ (k + 1) : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hinv_σk1 : 1 / (2 * σBar) ≤ 1 / (2 * (σ (k + 1) : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hK2 : ‖K‖ ^ 2 * (τ k : ℝ) / 2 ≤ ‖K‖ ^ 2 * τBar / 2 := by
    have : ‖K‖ ^ 2 * (τ k : ℝ) ≤ ‖K‖ ^ 2 * τBar :=
      mul_le_mul_of_nonneg_left hτk.le (sq_nonneg _)
    linarith
  exact ⟨⟨h1, hinv_τk1⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩

private lemma exists_stepsize_thresholds {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) {τ σ : ℕ → ℝ≥0}
    (hKτ : ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2)
    (hKσ : ‖K‖ * Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < 1 / 2) :
    ∃ τBar σBar : ℝ,
      Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < τBar ∧
        Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < σBar ∧
        ‖K‖ * τBar < 1 / 2 ∧ ‖K‖ * σBar < 1 / 2 := by
  let Lτ : ℝ := Filter.limsup (fun i ↦ (τ i : ℝ)) atTop
  let Lσ : ℝ := Filter.limsup (fun i ↦ (σ i : ℝ)) atTop
  let m : ℝ := min (1 / 2 - ‖K‖ * Lτ) (1 / 2 - ‖K‖ * Lσ)
  have hm : 0 < m := lt_min (sub_pos.mpr hKτ) (sub_pos.mpr hKσ)
  let ε : ℝ := m / (2 * (‖K‖ + 1))
  have hK1 : 0 < ‖K‖ + 1 := by linarith [norm_nonneg K]
  have hε : 0 < ε := div_pos hm (by positivity)
  have hKε : ‖K‖ * ε ≤ m / 2 := by
    have hmul : ‖K‖ * ε ≤ (‖K‖ + 1) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε.le
    have heq : (‖K‖ + 1) * ε = m / 2 := by
      dsimp only [ε]; field_simp [hK1.ne']
    exact hmul.trans_eq heq
  have hKτ' : ‖K‖ * (Lτ + ε) < 1 / 2 := by
    have : m ≤ 1 / 2 - ‖K‖ * Lτ := min_le_left _ _
    linarith
  have hKσ' : ‖K‖ * (Lσ + ε) < 1 / 2 := by
    have : m ≤ 1 / 2 - ‖K‖ * Lσ := min_le_right _ _
    linarith
  exact ⟨Lτ + ε, Lσ + ε, lt_add_of_pos_right Lτ hε, lt_add_of_pos_right Lσ hε, hKτ', hKσ'⟩

/-- **Lemma**: if `limsup τ < ∞`, `limsup σ < ∞`, `‖K‖ limsup τ < 1/2`,
and `‖K‖ limsup σ < 1/2`, then there exist `N : ℕ` and positive `τBar, σBar : ℝ` satisfying
all four asymptotic lower bounds in `\label{eq:lemma:infsup}` for every `k ≥ N`. -/
theorem lemma_infsup {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) {τ σ : ℕ → ℝ≥0}
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hτ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)))
    (hσ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (σ i : ℝ)))
    (hKτ : ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2)
    (hKσ : ‖K‖ * Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < 1 / 2) :
    ∃ (N : ℕ) (τBar σBar : ℝ), 0 < τBar ∧ 0 < σBar ∧
      ∀ k ≥ N,
        (0 < 1 / (2 * τBar) ∧ 1 / (2 * τBar) ≤ 1 / (2 * (τ (k + 1) : ℝ))) ∧
        (0 < 1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2 ∧
          1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2 ≤
            1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) ∧
        (0 < 1 / (2 * τBar) - ‖K‖ ∧ 1 / (2 * τBar) - ‖K‖ ≤ 1 / (2 * (τ k : ℝ)) - ‖K‖) ∧
        (0 < 1 / (2 * σBar) - ‖K‖ ∧ 1 / (2 * σBar) - ‖K‖ ≤ 1 / (2 * (σ k : ℝ)) - ‖K‖) := by
  obtain ⟨τBar, σBar, hτ_lt, hσ_lt, hKτ', hKσ'⟩ := exists_stepsize_thresholds K hKτ hKσ
  obtain ⟨hτBar, hσBar, N, hN⟩ :=
    lemma_infsup_of_lt K hτ hσ hτ_bdd hσ_bdd hτ_lt hσ_lt hKτ' hKσ'
  exact ⟨N, τBar, σBar, hτBar, hσBar, hN⟩

end StepSizeThresholds

/-! ### Private arithmetic & boundedness helpers -/

section Helpers

private lemma abs_sub_lt_of_two_sided {a b c : ℝ} (h1 : a - b ≤ c) (h2 : b - a ≤ c) :
    |a - b| ≤ c := by
  rw [abs_le]; constructor <;> linarith

private lemma bounded_range_of_tail {H : Type*} [NormedAddCommGroup H]
    {s : ℕ → H} {N : ℕ} {R : ℝ} (hR : ∀ k ≥ N, ‖s k‖ ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖s k‖ ≤ M := by
  let M : ℝ := max (max R 0) ((Finset.range (N + 1)).sup' nonempty_range_add_one fun i ↦ ‖s i‖)
  refine ⟨M, (le_max_right R 0).trans (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k ≤ N
  · have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    exact (Finset.le_sup' (fun i ↦ ‖s i‖) hmem).trans (le_max_right _ _)
  · exact (hR k (Nat.le_of_not_ge hk)).trans ((le_max_left R 0).trans (le_max_left _ _))

private lemma apmmAvg_bounded_of_bounded {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : ℕ → H} (hs : IsBounded (range s)) :
    IsBounded (range (apmmAvg s)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
  have hR_nn : 0 ≤ R := (norm_nonneg (s 0)).trans (hR (s 0) (mem_range_self 0))
  refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [apmmAvg_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ i ∈ range (k + 1), s (i + 1)‖ ≤ ((k : ℝ) + 1) * R := by
    calc ‖∑ i ∈ range (k + 1), s (i + 1)‖
        ≤ ∑ i ∈ range (k + 1), ‖s (i + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range (k + 1), R := sum_le_sum fun i _ ↦ hR (s (i + 1)) (mem_range_self _)
      _ = ((k : ℝ) + 1) * R := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hdiv : ((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1) * R) = R := by
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq hdiv

private lemma sum_range_split_Ico {N k : ℕ} (hk : N + 1 ≤ k) (f : ℕ → ℝ) :
    ∑ i ∈ range k, f i = ∑ i ∈ range (N + 1), f i + ∑ i ∈ Ico (N + 1) k, f i := by
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
  exact (Finset.sum_Ico_consecutive f (Nat.zero_le (N + 1)) hk).symm

private lemma tendsto_const_div_succ_zero (C : ℝ) :
    Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma sum_range_tail_le_init {H : Type*} [NormedAddCommGroup H]
    (s : ℕ → H) (r : ℕ → ℝ≥0) (c : ℝ) {N m : ℕ} (hm : N + 1 ≤ m)
    (hle : ∀ i ≥ N, 0 ≤ 1 / (2 * (r i : ℝ)) - c) :
    ∑ i ∈ range m, (c - 1 / (2 * (r i : ℝ))) * ‖s i - s (i + 1)‖ ^ 2 ≤
      ∑ i ∈ range (N + 1), (c - 1 / (2 * (r i : ℝ))) * ‖s i - s (i + 1)‖ ^ 2 := by
  have htail : ∑ i ∈ Ico (N + 1) m,
      (c - 1 / (2 * (r i : ℝ))) * ‖s i - s (i + 1)‖ ^ 2 ≤ 0 := by
    refine sum_nonpos fun i hi ↦ ?_
    have hiN : N ≤ i := (Nat.le_succ N).trans (mem_Ico.mp hi).1
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle i hiN]) (sq_nonneg _)
  rw [sum_range_split_Ico hm]
  linarith

private lemma bilinear_step_norm_le_both {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq) :
    (∀ i, ∀ y ∈ Y, h y ≠ ⊤ →
      (1 / (2 * (σ i : ℝ))) *
        (‖ySeq i - ySeq (i + 1)‖ ^ 2 + ‖y - ySeq (i + 1)‖ ^ 2 - ‖y - ySeq i‖ ^ 2) +
      fBilinear K g h (xSeq (i + 1)) y - fBilinear K g h (xSeq (i + 1)) (ySeq (i + 1)) +
      ⟪K (xSeq (i + 1) - apmmXBar xSeq α i), ySeq (i + 1) - y⟫_ℝ ≤ 0) ∧
    (∀ i, ∀ x ∈ X, g x ≠ ⊤ →
      (1 / (2 * (τ i : ℝ))) *
        (‖xSeq i - xSeq (i + 1)‖ ^ 2 + ‖x - xSeq (i + 1)‖ ^ 2 - ‖x - xSeq i‖ ^ 2) +
      fBilinear K g h (xSeq (i + 1)) (ySeq (i + 1)) - fBilinear K g h x (ySeq (i + 1)) -
      ⟪K (xSeq (i + 1) - x), ySeq (i + 1) - apmmYBar ySeq β (i + 1)⟫_ℝ ≤ 0) :=
  ⟨fun i y hy hy_top ↦
      hseq.norm_sq_le_y hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ i y hy hy_top,
    fun i x hx hx_top ↦
      hseq.norm_sq_le_x hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ i x hx hx_top⟩

end Helpers

/-! ### Theorem 4.10: value convergence & boundedness -/

section ConvergenceF

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Theorem 4.10(i)**: Fejér-type energy inequality for the
bilinear-coupled APMM iterates relative to a saddle point `(xStar, yStar)`. -/
theorem theorem_convergencef_energy
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (k : ℕ) :
    (1 / (2 * (τ (k + 1) : ℝ))) * ‖xStar - xSeq (k + 1)‖ ^ 2 +
      (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖yStar - ySeq (k + 1)‖ ^ 2 +
      ∑ i ∈ range k, (1 / (2 * (τ i : ℝ)) - ‖K‖) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ)) - ‖K‖) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 ≤
    (1 / (2 * (τ 0 : ℝ))) * ‖xStar - xSeq 0‖ ^ 2 +
      (1 / (2 * (σ 0 : ℝ))) * ‖yStar - ySeq 0‖ ^ 2 := by
  obtain ⟨hxS, hyS, hgS, _, hhS, _, _⟩ := isBilinearSaddlePoint_iff.mp hsad
  have hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤ := ⟨xStar, hxS, hgS⟩
  have hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤ := ⟨yStar, hyS, hhS⟩
  exact corollary_ineqxy_saddle_zero_of_norm_le K g h X Y τ σ α β xSeq ySeq
    (fun i y hy hy_top ↦ hseq.norm_sq_le_y hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ i y
      hy hy_top)
    (fun i x hx hx_top ↦ hseq.norm_sq_le_x hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ i x
      hx hx_top)
    hbeta halpha
    (fun i ↦ let hd := hseq.mem_dom_succ_left hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ i
      ⟨hd.1, hd.2.1⟩)
    (fun i ↦ let hd := hseq.mem_dom_succ_right hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ i
      ⟨hd.1, hd.2.1⟩)
    hsad k (hτ k)

/-- **Theorem 4.10(ii), tail inequality**: for any
thresholds `τBar, σBar` above `limsup τ, limsup σ` with `‖K‖ * τBar < 1/2` and `‖K‖ * σBar < 1/2`,
there is `N : ℕ` giving uniform lower-bounded weights for all `k ≥ N + 1`. -/
theorem theorem_convergencef_tail_of_lt
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (hτ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)))
    (hσ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (σ i : ℝ)))
    {τBar σBar : ℝ}
    (hτ_lt : Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < τBar)
    (hσ_lt : Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < σBar)
    (hKτ : ‖K‖ * τBar < 1 / 2) (hKσ : ‖K‖ * σBar < 1 / 2) :
    0 < 1 / (2 * τBar) ∧ 0 < 1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2 ∧
      0 < 1 / (2 * τBar) - ‖K‖ ∧ 0 < 1 / (2 * σBar) - ‖K‖ ∧
      ∃ N : ℕ, ∀ k ≥ N + 1,
        (1 / (2 * τBar)) * ‖xStar - xSeq (k + 1)‖ ^ 2 +
          (1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2) * ‖yStar - ySeq (k + 1)‖ ^ 2 +
          (1 / (2 * τBar) - ‖K‖) * ∑ i ∈ Ico (N + 1) k, ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
          (1 / (2 * σBar) - ‖K‖) * ∑ i ∈ Ico (N + 1) (k + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 ≤
        (1 / (2 * (τ 0 : ℝ))) * ‖xStar - xSeq 0‖ ^ 2 +
          (1 / (2 * (σ 0 : ℝ))) * ‖yStar - ySeq 0‖ ^ 2 +
          ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
          ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
  obtain ⟨_, _, N, hN⟩ :=
    lemma_infsup_of_lt K hτ hσ hτ_bdd hσ_bdd hτ_lt hσ_lt hKτ hKσ
  have hN0 := hN N le_rfl
  refine ⟨hN0.1.1, hN0.2.1.1, hN0.2.2.1.1, hN0.2.2.2.1, N, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := Nat.le_of_succ_le hk
  have hNk := hN k hkN
  have henergy := theorem_convergencef_energy hX_closed hX_conv hY_closed hY_conv hg_bot hg_conv
    hg_lsc hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha k
  have hx_term : (1 / (2 * τBar)) * ‖xStar - xSeq (k + 1)‖ ^ 2 ≤
      (1 / (2 * (τ (k + 1) : ℝ))) * ‖xStar - xSeq (k + 1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hNk.1.2 (sq_nonneg _)
  have hy_term : (1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2) * ‖yStar - ySeq (k + 1)‖ ^ 2 ≤
      (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖yStar - ySeq (k + 1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hNk.2.1.2 (sq_nonneg _)
  have hsplit_x := sum_range_split_Ico hk fun i ↦ (1 / (2 * (τ i : ℝ)) - ‖K‖) *
    ‖xSeq i - xSeq (i + 1)‖ ^ 2
  have hsplit_y := sum_range_split_Ico (hk.trans (Nat.le_succ k))
    fun i ↦ (1 / (2 * (σ i : ℝ)) - ‖K‖) * ‖ySeq i - ySeq (i + 1)‖ ^ 2
  have hx_tail : (1 / (2 * τBar) - ‖K‖) * ∑ i ∈ Ico (N + 1) k, ‖xSeq i - xSeq (i + 1)‖ ^ 2 ≤
      ∑ i ∈ Ico (N + 1) k, (1 / (2 * (τ i : ℝ)) - ‖K‖) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (hN i ((Nat.le_succ N).trans (mem_Ico.mp hi).1)).2.2.1.2
  have hy_tail : (1 / (2 * σBar) - ‖K‖) * ∑ i ∈ Ico (N + 1) (k + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 ≤
      ∑ i ∈ Ico (N + 1) (k + 1), (1 / (2 * (σ i : ℝ)) - ‖K‖) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (hN i ((Nat.le_succ N).trans (mem_Ico.mp hi).1)).2.2.2.2
  have hneg_x : -∑ i ∈ range (N + 1), (1 / (2 * (τ i : ℝ)) - ‖K‖) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 =
      ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  have hneg_y : -∑ i ∈ range (N + 1), (1 / (2 * (σ i : ℝ)) - ‖K‖) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 =
      ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma theorem_convergencef_tail_const
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (hτ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)))
    (hσ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (σ i : ℝ)))
    (hKτ : ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2)
    (hKσ : ‖K‖ * Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < 1 / 2) :
    ∃ (τBar σBar C : ℝ) (N : ℕ),
      0 < 1 / (2 * τBar) ∧ 0 < 1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2 ∧
      0 < 1 / (2 * τBar) - ‖K‖ ∧ 0 < 1 / (2 * σBar) - ‖K‖ ∧ 0 ≤ C ∧
      ∀ k ≥ N + 1,
        (1 / (2 * τBar)) * ‖xStar - xSeq (k + 1)‖ ^ 2 +
          (1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2) * ‖yStar - ySeq (k + 1)‖ ^ 2 +
          (1 / (2 * τBar) - ‖K‖) * ∑ i ∈ Ico (N + 1) k, ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
          (1 / (2 * σBar) - ‖K‖) * ∑ i ∈ Ico (N + 1) (k + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 ≤
        C := by
  obtain ⟨τBar, σBar, hτ_lt, hσ_lt, hKτ', hKσ'⟩ := exists_stepsize_thresholds K hKτ hKσ
  obtain ⟨hc1, hc2, hc3, hc4, N, htail⟩ := theorem_convergencef_tail_of_lt hX_closed hX_conv
    hY_closed hY_conv hg_bot hg_conv hg_lsc hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha
    hτ_bdd hσ_bdd hτ_lt hσ_lt hKτ' hKσ'
  let C : ℝ := (1 / (2 * (τ 0 : ℝ))) * ‖xStar - xSeq 0‖ ^ 2 +
    (1 / (2 * (σ 0 : ℝ))) * ‖yStar - ySeq 0‖ ^ 2 +
    ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
    ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2
  have hC_nn : 0 ≤ C := by
    have ht := htail (N + 1) le_rfl
    have hx_nn : 0 ≤ (1 / (2 * τBar)) * ‖xStar - xSeq (N + 1 + 1)‖ ^ 2 :=
      mul_nonneg hc1.le (sq_nonneg _)
    have hy_nn : 0 ≤ (1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2) *
        ‖yStar - ySeq (N + 1 + 1)‖ ^ 2 := mul_nonneg hc2.le (sq_nonneg _)
    have hsx_nn : 0 ≤ (1 / (2 * τBar) - ‖K‖) *
        ∑ i ∈ Ico (N + 1) (N + 1), ‖xSeq i - xSeq (i + 1)‖ ^ 2 := by simp
    have hsy_nn : 0 ≤ (1 / (2 * σBar) - ‖K‖) *
        ∑ i ∈ Ico (N + 1) (N + 1 + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 :=
      mul_nonneg hc4.le (sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [C]; linarith
  exact ⟨τBar, σBar, C, N, hc1, hc2, hc3, hc4, hC_nn, htail⟩

/-- **Theorem 4.10(ii), vanishing steps**:
`‖x^k - x^{k+1}‖ → 0` and `‖y^k - y^{k+1}‖ → 0`. -/
theorem theorem_convergencef_diff_tendsto
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (hτ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)))
    (hσ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (σ i : ℝ)))
    (hKτ : ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2)
    (hKσ : ‖K‖ * Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < 1 / 2) :
    Tendsto (fun k ↦ ‖xSeq k - xSeq (k + 1)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖ySeq k - ySeq (k + 1)‖) atTop (𝓝 0) := by
  obtain ⟨τBar, σBar, C, N, hc1, hc2, hc3, hc4, hC_nn, htail⟩ :=
    theorem_convergencef_tail_const hX_closed hX_conv hY_closed hY_conv hg_bot hg_conv hg_lsc
      hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha hτ_bdd hσ_bdd hKτ hKσ
  have hsum_x : Summable (fun i ↦ ‖xSeq i - xSeq (i + 1)‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (c := ∑ i ∈ range (N + 1), ‖xSeq i - xSeq (i + 1)‖ ^ 2 + C / (1 / (2 * τBar) - ‖K‖))
      fun n ↦ ?_
    by_cases hn : n ≤ N + 1
    · have hsub : ∑ i ∈ range n, ‖xSeq i - xSeq (i + 1)‖ ^ 2 ≤
          ∑ i ∈ range (N + 1), ‖xSeq i - xSeq (i + 1)‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (range_mono hn) fun _ _ _ ↦ sq_nonneg _
      have hdiv_nn : 0 ≤ C / (1 / (2 * τBar) - ‖K‖) := div_nonneg hC_nn hc3.le
      linarith
    · have hnk : N + 1 ≤ n := Nat.le_of_not_ge hn
      have ht := htail n hnk
      have hx_nn : 0 ≤ (1 / (2 * τBar)) * ‖xStar - xSeq (n + 1)‖ ^ 2 :=
        mul_nonneg hc1.le (sq_nonneg _)
      have hy_nn : 0 ≤ (1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2) *
          ‖yStar - ySeq (n + 1)‖ ^ 2 := mul_nonneg hc2.le (sq_nonneg _)
      have hsy_nn : 0 ≤ (1 / (2 * σBar) - ‖K‖) *
          ∑ i ∈ Ico (N + 1) (n + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 :=
        mul_nonneg hc4.le (sum_nonneg fun _ _ ↦ sq_nonneg _)
      have htail_le : ∑ i ∈ Ico (N + 1) n, ‖xSeq i - xSeq (i + 1)‖ ^ 2 ≤
          C / (1 / (2 * τBar) - ‖K‖) := by
        rw [le_div_iff₀ hc3, mul_comm]; linarith
      rw [sum_range_split_Ico hnk]; linarith
  have hsum_y : Summable (fun i ↦ ‖ySeq i - ySeq (i + 1)‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (c := ∑ i ∈ range (N + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 + C / (1 / (2 * σBar) - ‖K‖))
      fun n ↦ ?_
    by_cases hn : n ≤ N + 1
    · have hsub : ∑ i ∈ range n, ‖ySeq i - ySeq (i + 1)‖ ^ 2 ≤
          ∑ i ∈ range (N + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (range_mono hn) fun _ _ _ ↦ sq_nonneg _
      have hdiv_nn : 0 ≤ C / (1 / (2 * σBar) - ‖K‖) := div_nonneg hC_nn hc4.le
      linarith
    · have hnk : N + 1 ≤ n := Nat.le_of_not_ge hn
      have ht := htail n hnk
      have hx_nn : 0 ≤ (1 / (2 * τBar)) * ‖xStar - xSeq (n + 1)‖ ^ 2 :=
        mul_nonneg hc1.le (sq_nonneg _)
      have hy_nn : 0 ≤ (1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2) *
          ‖yStar - ySeq (n + 1)‖ ^ 2 := mul_nonneg hc2.le (sq_nonneg _)
      have hsx_nn : 0 ≤ (1 / (2 * τBar) - ‖K‖) *
          ∑ i ∈ Ico (N + 1) n, ‖xSeq i - xSeq (i + 1)‖ ^ 2 :=
        mul_nonneg hc3.le (sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hinc : ∑ i ∈ Ico (N + 1) n, ‖ySeq i - ySeq (i + 1)‖ ^ 2 ≤
          ∑ i ∈ Ico (N + 1) (n + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ n))
          fun _ _ _ ↦ sq_nonneg _
      have htail_le : ∑ i ∈ Ico (N + 1) n, ‖ySeq i - ySeq (i + 1)‖ ^ 2 ≤
          C / (1 / (2 * σBar) - ‖K‖) := by
        refine hinc.trans ?_; rw [le_div_iff₀ hc4, mul_comm]; linarith
      rw [sum_range_split_Ico hnk]; linarith
  have hx_sq0 := hsum_x.tendsto_atTop_zero
  have hy_sq0 := hsum_y.tendsto_atTop_zero
  have hsqrt_x :
      Tendsto (fun k ↦ Real.sqrt (‖xSeq k - xSeq (k + 1)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hx_sq0
  have hsqrt_y :
      Tendsto (fun k ↦ Real.sqrt (‖ySeq k - ySeq (k + 1)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hy_sq0
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt_x hsqrt_y
  exact ⟨hsqrt_x, hsqrt_y⟩

/-- **Theorem 4.10(iii)**: the iterate sequence
`(xSeq, ySeq)` and Cesàro-averaged sequence `(apmmAvg xSeq, apmmAvg ySeq)` are bounded in
`H₁ × H₂`. -/
theorem theorem_convergencef_bounded
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (hτ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)))
    (hσ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (σ i : ℝ)))
    (hKτ : ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2)
    (hKσ : ‖K‖ * Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < 1 / 2) :
    IsBounded (range xSeq) ∧ IsBounded (range ySeq) ∧
      IsBounded (range (apmmAvg xSeq)) ∧ IsBounded (range (apmmAvg ySeq)) := by
  obtain ⟨τBar, σBar, C, N, hc1, hc2, hc3, hc4, _, htail⟩ :=
    theorem_convergencef_tail_const hX_closed hX_conv hY_closed hY_conv hg_bot hg_conv hg_lsc
      hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha hτ_bdd hσ_bdd hKτ hKσ
  have hx_tail : ∀ k ≥ N + 2, ‖xSeq k‖ ≤ ‖xStar‖ + Real.sqrt (C / (1 / (2 * τBar))) := by
    intro k hk
    obtain ⟨m', rfl⟩ : ∃ m', k = m' + 1 := ⟨k - 1, by omega⟩
    have hm' : N + 1 ≤ m' := by omega
    have ht := htail m' hm'
    have hy_nn : 0 ≤ (1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2) *
        ‖yStar - ySeq (m' + 1)‖ ^ 2 := mul_nonneg hc2.le (sq_nonneg _)
    have hsx_nn : 0 ≤ (1 / (2 * τBar) - ‖K‖) *
        ∑ i ∈ Ico (N + 1) m', ‖xSeq i - xSeq (i + 1)‖ ^ 2 :=
      mul_nonneg hc3.le (sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsy_nn : 0 ≤ (1 / (2 * σBar) - ‖K‖) *
        ∑ i ∈ Ico (N + 1) (m' + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 :=
      mul_nonneg hc4.le (sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq : ‖xStar - xSeq (m' + 1)‖ ^ 2 ≤ C / (1 / (2 * τBar)) := by
      rw [le_div_iff₀ hc1, mul_comm]; linarith
    have hnorm : ‖xStar - xSeq (m' + 1)‖ ≤ Real.sqrt (C / (1 / (2 * τBar))) := by
      rw [← Real.sqrt_sq (norm_nonneg (xStar - xSeq (m' + 1)))]
      exact Real.sqrt_le_sqrt hsq
    calc ‖xSeq (m' + 1)‖
        = ‖xStar - (xStar - xSeq (m' + 1))‖ := by abel_nf
      _ ≤ ‖xStar‖ + ‖xStar - xSeq (m' + 1)‖ := norm_sub_le _ _
      _ ≤ ‖xStar‖ + Real.sqrt (C / (1 / (2 * τBar))) := by linarith
  have hy_tail : ∀ k ≥ N + 2,
      ‖ySeq k‖ ≤ ‖yStar‖ + Real.sqrt (C / (1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2)) := by
    intro k hk
    obtain ⟨m', rfl⟩ : ∃ m', k = m' + 1 := ⟨k - 1, by omega⟩
    have hm' : N + 1 ≤ m' := by omega
    have ht := htail m' hm'
    have hx_nn : 0 ≤ (1 / (2 * τBar)) * ‖xStar - xSeq (m' + 1)‖ ^ 2 :=
      mul_nonneg hc1.le (sq_nonneg _)
    have hsx_nn : 0 ≤ (1 / (2 * τBar) - ‖K‖) *
        ∑ i ∈ Ico (N + 1) m', ‖xSeq i - xSeq (i + 1)‖ ^ 2 :=
      mul_nonneg hc3.le (sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsy_nn : 0 ≤ (1 / (2 * σBar) - ‖K‖) *
        ∑ i ∈ Ico (N + 1) (m' + 1), ‖ySeq i - ySeq (i + 1)‖ ^ 2 :=
      mul_nonneg hc4.le (sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq : ‖yStar - ySeq (m' + 1)‖ ^ 2 ≤
        C / (1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2) := by
      rw [le_div_iff₀ hc2, mul_comm]; linarith
    have hnorm : ‖yStar - ySeq (m' + 1)‖ ≤
        Real.sqrt (C / (1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2)) := by
      rw [← Real.sqrt_sq (norm_nonneg (yStar - ySeq (m' + 1)))]
      exact Real.sqrt_le_sqrt hsq
    calc ‖ySeq (m' + 1)‖
        = ‖yStar - (yStar - ySeq (m' + 1))‖ := by abel_nf
      _ ≤ ‖yStar‖ + ‖yStar - ySeq (m' + 1)‖ := norm_sub_le _ _
      _ ≤ ‖yStar‖ + Real.sqrt (C / (1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2)) := by linarith
  obtain ⟨Mx, _, hMx⟩ := bounded_range_of_tail hx_tail
  obtain ⟨My, _, hMy⟩ := bounded_range_of_tail hy_tail
  have hbx : IsBounded (range xSeq) :=
    isBounded_iff_forall_norm_le.mpr ⟨Mx, by rintro _ ⟨k, rfl⟩; exact hMx k⟩
  have hby : IsBounded (range ySeq) :=
    isBounded_iff_forall_norm_le.mpr ⟨My, by rintro _ ⟨k, rfl⟩; exact hMy k⟩
  exact ⟨hbx, hby, apmmAvg_bounded_of_bounded hbx, apmmAvg_bounded_of_bounded hby⟩

/-- **Theorem 4.10(iv)**: the objective values at the
Cesàro averages converge to the saddle value:
`fBilinear K g h (x̂_k, ŷ_k) → fBilinear K g h (x*, y*)`. -/
theorem theorem_convergencef_fktohat
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (hτ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)))
    (hσ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (σ i : ℝ)))
    (hKτ : ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2)
    (hKσ : ‖K‖ * Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < 1 / 2) :
    Tendsto (fun k ↦ fBilinear K g h (apmmAvg xSeq k) (apmmAvg ySeq k))
      atTop (𝓝 (fBilinear K g h xStar yStar)) := by
  obtain ⟨hxS, hyS, hgS, _, hhS, _, _⟩ := isBilinearSaddlePoint_iff.mp hsad
  have hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤ := ⟨xStar, hxS, hgS⟩
  have hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤ := ⟨yStar, hyS, hhS⟩
  obtain ⟨N, τBar, σBar, _, _, hN⟩ := lemma_infsup K hτ hσ hτ_bdd hσ_bdd hKτ hKσ
  obtain ⟨_, _, hbx_avg, hby_avg⟩ := theorem_convergencef_bounded hX_closed hX_conv hY_closed
    hY_conv hg_bot hg_conv hg_lsc hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha hτ_bdd hσ_bdd
    hKτ hKσ
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.mp hbx_avg
  obtain ⟨Ry, hRy⟩ := isBounded_iff_forall_norm_le.mp hby_avg
  have hRx0 : ‖xStar - xSeq 0‖ ^ 2 ≤ (‖xStar‖ + ‖xSeq 0‖) ^ 2 := by
    have : ‖xStar - xSeq 0‖ ≤ ‖xStar‖ + ‖xSeq 0‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (xStar - xSeq 0)]
  let Mx : ℝ := (max Rx 0 + ‖xSeq 0‖) ^ 2 + (‖xStar‖ + ‖xSeq 0‖) ^ 2
  let My : ℝ := (max Ry 0 + ‖ySeq 0‖) ^ 2 + (‖yStar‖ + ‖ySeq 0‖) ^ 2
  have hx_avg_sq : ∀ k, ‖apmmAvg xSeq k - xSeq 0‖ ^ 2 ≤ Mx := fun k ↦ by
    have h1 : ‖apmmAvg xSeq k‖ ≤ max Rx 0 :=
      (hRx (apmmAvg xSeq k) (mem_range_self k)).trans (le_max_left _ _)
    have h2 : ‖apmmAvg xSeq k - xSeq 0‖ ≤ max Rx 0 + ‖xSeq 0‖ :=
      (norm_sub_le _ _).trans (by linarith)
    have h3 : ‖apmmAvg xSeq k - xSeq 0‖ ^ 2 ≤ (max Rx 0 + ‖xSeq 0‖) ^ 2 := by
      nlinarith [norm_nonneg (apmmAvg xSeq k - xSeq 0)]
    dsimp only [Mx]; linarith [sq_nonneg (‖xStar‖ + ‖xSeq 0‖)]
  have hy_avg_sq : ∀ k, ‖apmmAvg ySeq k - ySeq 0‖ ^ 2 ≤ My := fun k ↦ by
    have h1 : ‖apmmAvg ySeq k‖ ≤ max Ry 0 :=
      (hRy (apmmAvg ySeq k) (mem_range_self k)).trans (le_max_left _ _)
    have h2 : ‖apmmAvg ySeq k - ySeq 0‖ ≤ max Ry 0 + ‖ySeq 0‖ :=
      (norm_sub_le _ _).trans (by linarith)
    have h3 : ‖apmmAvg ySeq k - ySeq 0‖ ^ 2 ≤ (max Ry 0 + ‖ySeq 0‖) ^ 2 := by
      nlinarith [norm_nonneg (apmmAvg ySeq k - ySeq 0)]
    dsimp only [My]; linarith [sq_nonneg (‖yStar‖ + ‖ySeq 0‖)]
  let S₀ : ℝ :=
    ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
    ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2
  let M : ℝ := (1 / (2 * (τ 0 : ℝ))) * Mx + (1 / (2 * (σ 0 : ℝ))) * My + S₀
  obtain ⟨hstep_y', hstep_x'⟩ := bilinear_step_norm_le_both hX_closed hX_conv hY_closed hY_conv
    hg_bot hg_conv hg_lsc hx_dom hh_bot hh_conv hh_lsc hy_dom hτ hσ hseq
  have hx_dom_succ : ∀ i, xSeq (i + 1) ∈ X ∧ g (xSeq (i + 1)) ≠ ⊤ := fun i ↦
    let hd := hseq.mem_dom_succ_left hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ i
    ⟨hd.1, hd.2.1⟩
  have hy_dom_succ : ∀ i, ySeq (i + 1) ∈ Y ∧ h (ySeq (i + 1)) ≠ ⊤ := fun i ↦
    let hd := hseq.mem_dom_succ_right hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ i
    ⟨hd.1, hd.2.1⟩
  have hbound : ∀ k ≥ N + 1,
      |fBilinear K g h (apmmAvg xSeq k) (apmmAvg ySeq k) - fBilinear K g h xStar yStar| ≤
        M / ((k : ℝ) + 1) := by
    intro k hk
    have hkN : N ≤ k := Nat.le_of_succ_le hk
    have hNk := hN k hkN
    have hτk1 : 0 ≤ 1 / (2 * (τ (k + 1) : ℝ) * ((k : ℝ) + 1)) := by positivity
    have hσk1 : 0 ≤ (1 / ((k : ℝ) + 1)) * (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) :=
      mul_nonneg (by positivity) (hNk.2.1.1.le.trans hNk.2.1.2)
    have hsumx := sum_range_tail_le_init xSeq τ ‖K‖ hk
      fun i hi ↦ (hN i hi).2.2.1.1.le.trans (hN i hi).2.2.1.2
    have hsumy := sum_range_tail_le_init ySeq σ ‖K‖ (hk.trans (Nat.le_succ k))
      fun i hi ↦ (hN i hi).2.2.2.1.le.trans (hN i hi).2.2.2.2
    have hub := fBilinear_apmmAvg_sub_saddle_le_of_norm_le K g h X Y τ σ α β xSeq ySeq
      hstep_y' hstep_x' hbeta halpha hg_bot hg_conv hh_bot hh_conv hY_conv
      (fun i ↦ (hx_dom_succ i).2) hy_dom_succ hsad k (hτ k)
    have hlb := fBilinear_saddle_sub_apmmAvg_le_of_norm_le K g h X Y τ σ α β xSeq ySeq
      hstep_y' hstep_x' hbeta halpha hg_bot hg_conv hh_bot hh_conv hX_conv
      hx_dom_succ (fun i ↦ (hy_dom_succ i).2) hsad k (hτ k)
    have hτ0_pos : 0 < (τ 0 : ℝ) := NNReal.coe_pos.mpr (hτ 0)
    have hσ0_pos : 0 < (σ 0 : ℝ) := NNReal.coe_pos.mpr (hσ 0)
    have h1 : fBilinear K g h (apmmAvg xSeq k) (apmmAvg ySeq k) - fBilinear K g h xStar yStar ≤
        M / ((k : ℝ) + 1) := by
      have ht1 := mul_nonneg hτk1 (sq_nonneg ‖xStar - xSeq (k + 1)‖)
      have ht2 := mul_nonneg hσk1 (sq_nonneg ‖apmmAvg ySeq k - ySeq (k + 1)‖)
      have hx_eq : (1 / (2 * (τ 0 : ℝ) * ((k : ℝ) + 1))) * ‖xStar - xSeq 0‖ ^ 2 ≤
          ((1 / (2 * (τ 0 : ℝ))) * Mx) / ((k : ℝ) + 1) := by
        have hMx' : ‖xStar - xSeq 0‖ ^ 2 ≤ Mx := by
          dsimp only [Mx]; linarith [sq_nonneg (max Rx 0 + ‖xSeq 0‖)]
        have := mul_le_mul_of_nonneg_left hMx'
          (show 0 ≤ 1 / (2 * (τ 0 : ℝ) * ((k : ℝ) + 1)) by positivity)
        have heq : 1 / (2 * (τ 0 : ℝ) * ((k : ℝ) + 1)) * Mx =
            ((1 / (2 * (τ 0 : ℝ))) * Mx) / ((k : ℝ) + 1) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        exact this.trans_eq heq
      have hy_eq : (1 / (2 * (σ 0 : ℝ) * ((k : ℝ) + 1))) * ‖apmmAvg ySeq k - ySeq 0‖ ^ 2 ≤
          ((1 / (2 * (σ 0 : ℝ))) * My) / ((k : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left (hy_avg_sq k)
          (show 0 ≤ 1 / (2 * (σ 0 : ℝ) * ((k : ℝ) + 1)) by positivity)
        have heq : 1 / (2 * (σ 0 : ℝ) * ((k : ℝ) + 1)) * My =
            ((1 / (2 * (σ 0 : ℝ))) * My) / ((k : ℝ) + 1) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        exact this.trans_eq heq
      have hsx := mul_le_mul_of_nonneg_left hsumx (show 0 ≤ 1 / ((k : ℝ) + 1) by positivity)
      have hsy := mul_le_mul_of_nonneg_left hsumy (show 0 ≤ 1 / ((k : ℝ) + 1) by positivity)
      have hM_eq : ((1 / (2 * (τ 0 : ℝ))) * Mx) / ((k : ℝ) + 1) +
          ((1 / (2 * (σ 0 : ℝ))) * My) / ((k : ℝ) + 1) +
          1 / ((k : ℝ) + 1) * ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (τ i : ℝ))) *
            ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
          1 / ((k : ℝ) + 1) * ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) *
            ‖ySeq i - ySeq (i + 1)‖ ^ 2 = M / ((k : ℝ) + 1) := by
        dsimp only [M, S₀]; ring
      linarith
    have h2 : fBilinear K g h xStar yStar - fBilinear K g h (apmmAvg xSeq k) (apmmAvg ySeq k) ≤
        M / ((k : ℝ) + 1) := by
      have ht1 := mul_nonneg hτk1 (sq_nonneg ‖apmmAvg xSeq k - xSeq (k + 1)‖)
      have ht2 := mul_nonneg hσk1 (sq_nonneg ‖yStar - ySeq (k + 1)‖)
      have hx_eq : (1 / (2 * (τ 0 : ℝ) * ((k : ℝ) + 1))) * ‖apmmAvg xSeq k - xSeq 0‖ ^ 2 ≤
          ((1 / (2 * (τ 0 : ℝ))) * Mx) / ((k : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left (hx_avg_sq k)
          (show 0 ≤ 1 / (2 * (τ 0 : ℝ) * ((k : ℝ) + 1)) by positivity)
        have heq : 1 / (2 * (τ 0 : ℝ) * ((k : ℝ) + 1)) * Mx =
            ((1 / (2 * (τ 0 : ℝ))) * Mx) / ((k : ℝ) + 1) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        exact this.trans_eq heq
      have hy_eq : (1 / (2 * (σ 0 : ℝ) * ((k : ℝ) + 1))) * ‖yStar - ySeq 0‖ ^ 2 ≤
          ((1 / (2 * (σ 0 : ℝ))) * My) / ((k : ℝ) + 1) := by
        have hMy' : ‖yStar - ySeq 0‖ ^ 2 ≤ My := by
          have : ‖yStar - ySeq 0‖ ≤ ‖yStar‖ + ‖ySeq 0‖ := norm_sub_le _ _
          have hsq : ‖yStar - ySeq 0‖ ^ 2 ≤ (‖yStar‖ + ‖ySeq 0‖) ^ 2 := by
            nlinarith [norm_nonneg (yStar - ySeq 0)]
          dsimp only [My]; linarith [sq_nonneg (max Ry 0 + ‖ySeq 0‖)]
        have := mul_le_mul_of_nonneg_left hMy'
          (show 0 ≤ 1 / (2 * (σ 0 : ℝ) * ((k : ℝ) + 1)) by positivity)
        have heq : 1 / (2 * (σ 0 : ℝ) * ((k : ℝ) + 1)) * My =
            ((1 / (2 * (σ 0 : ℝ))) * My) / ((k : ℝ) + 1) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        exact this.trans_eq heq
      have hsx := mul_le_mul_of_nonneg_left hsumx (show 0 ≤ 1 / ((k : ℝ) + 1) by positivity)
      have hsy := mul_le_mul_of_nonneg_left hsumy (show 0 ≤ 1 / ((k : ℝ) + 1) by positivity)
      have hM_eq : ((1 / (2 * (τ 0 : ℝ))) * Mx) / ((k : ℝ) + 1) +
          ((1 / (2 * (σ 0 : ℝ))) * My) / ((k : ℝ) + 1) +
          1 / ((k : ℝ) + 1) * ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (τ i : ℝ))) *
            ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
          1 / ((k : ℝ) + 1) * ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) *
            ‖ySeq i - ySeq (i + 1)‖ ^ 2 = M / ((k : ℝ) + 1) := by
        dsimp only [M, S₀]; ring
      linarith
    exact abs_sub_lt_of_two_sided h1 h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩) (tendsto_const_div_succ_zero M)
  simpa only [Real.norm_eq_abs] using hbound k hk

/-- **Theorem 4.10**: combined summary statement packaging
Fejér energy inequality, vanishing successive step differences, iterate and ergodic-average
boundedness, and objective-value convergence `f(x̂_k, ŷ_k) → f(x*, y*)`. -/
theorem theorem_convergencef
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (hτ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)))
    (hσ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (σ i : ℝ)))
    (hKτ : ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2)
    (hKσ : ‖K‖ * Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < 1 / 2) :
    (∀ k : ℕ,
      (1 / (2 * (τ (k + 1) : ℝ))) * ‖xStar - xSeq (k + 1)‖ ^ 2 +
        (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖yStar - ySeq (k + 1)‖ ^ 2 +
        ∑ i ∈ range k, (1 / (2 * (τ i : ℝ)) - ‖K‖) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
        ∑ i ∈ range (k + 1), (1 / (2 * (σ i : ℝ)) - ‖K‖) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 ≤
      (1 / (2 * (τ 0 : ℝ))) * ‖xStar - xSeq 0‖ ^ 2 +
        (1 / (2 * (σ 0 : ℝ))) * ‖yStar - ySeq 0‖ ^ 2) ∧
    (Tendsto (fun k ↦ ‖xSeq k - xSeq (k + 1)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖ySeq k - ySeq (k + 1)‖) atTop (𝓝 0)) ∧
    (IsBounded (range xSeq) ∧ IsBounded (range ySeq) ∧
      IsBounded (range (apmmAvg xSeq)) ∧ IsBounded (range (apmmAvg ySeq))) ∧
    Tendsto (fun k ↦ fBilinear K g h (apmmAvg xSeq k) (apmmAvg ySeq k))
      atTop (𝓝 (fBilinear K g h xStar yStar)) :=
  ⟨theorem_convergencef_energy hX_closed hX_conv hY_closed hY_conv hg_bot hg_conv hg_lsc
    hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha,
   theorem_convergencef_diff_tendsto hX_closed hX_conv hY_closed hY_conv hg_bot hg_conv hg_lsc
    hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha hτ_bdd hσ_bdd hKτ hKσ,
   theorem_convergencef_bounded hX_closed hX_conv hY_closed hY_conv hg_bot hg_conv hg_lsc
    hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha hτ_bdd hσ_bdd hKτ hKσ,
   theorem_convergencef_fktohat hX_closed hX_conv hY_closed hY_conv hg_bot hg_conv hg_lsc
    hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha hτ_bdd hσ_bdd hKτ hKσ⟩

end ConvergenceF

/-! ### Theorem 4.11: cluster & finite-dim convergence -/

section PointsConvergence

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Theorem 4.11(i)**: the Cesàro-averaged
sequence `(apmmAvg xSeq, apmmAvg ySeq)` has at least one weak sequential cluster point, and
every weak sequential cluster point is a bilinear saddle point of `fBilinear K g h` on `X × Y`
(proved for general proper, convex, lsc `EReal`-valued `g` and `h`). -/
theorem theorem_pointsconvergence_cluster
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (hτ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)))
    (hσ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (σ i : ℝ)))
    (hKτ : ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2)
    (hKσ : ‖K‖ * Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < 1 / 2) :
    (∃ xBar yBar, IsWeakSeqClusterPoint (apmmAvg xSeq) (apmmAvg ySeq) xBar yBar) ∧
      ∀ xBar yBar, IsWeakSeqClusterPoint (apmmAvg xSeq) (apmmAvg ySeq) xBar yBar →
        IsBilinearSaddlePoint K g h X Y xBar yBar := by
  obtain ⟨_, _, hbx_avg, hby_avg⟩ := theorem_convergencef_bounded hX_closed hX_conv hY_closed
    hY_conv hg_bot hg_conv hg_lsc hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha hτ_bdd hσ_bdd
    hKτ hKσ
  refine ⟨exists_isWeakSeqClusterPoint_of_bdd hbx_avg hby_avg, fun xBar yBar hclust ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hx_weak, hy_weak⟩ := isWeakSeqClusterPoint_iff.mp hclust
  obtain ⟨hxS, hyS, hgS, _, hhS, _, hsad_ineq⟩ := isBilinearSaddlePoint_iff.mp hsad
  have hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤ := ⟨xStar, hxS, hgS⟩
  have hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤ := ⟨yStar, hyS, hhS⟩
  have hx_avg_dom : ∀ k, apmmAvg xSeq k ∈ X ∧ g (apmmAvg xSeq k) ≠ ⊤ ∧ g (apmmAvg xSeq k) ≠ ⊥ :=
    hseq.apmmAvg_mem_dom_left hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ
  have hy_avg_dom : ∀ k, apmmAvg ySeq k ∈ Y ∧ h (apmmAvg ySeq k) ≠ ⊤ ∧ h (apmmAvg ySeq k) ≠ ⊥ :=
    hseq.apmmAvg_mem_dom_right hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ
  have hxBar : xBar ∈ X := (TauCeti.isWeakSeqClosed_iff.mp
    (hX_closed.isWeakSeqClosed_of_convex hX_conv)) (fun i ↦ (hx_avg_dom (φ i)).1) hx_weak
  have hyBar : yBar ∈ Y := (TauCeti.isWeakSeqClosed_iff.mp
    (hY_closed.isWeakSeqClosed_of_convex hY_conv)) (fun i ↦ (hy_avg_dom (φ i)).1) hy_weak
  obtain ⟨N, τBar, σBar, _, _, hN⟩ := lemma_infsup K hτ hσ hτ_bdd hσ_bdd hKτ hKσ
  obtain ⟨hstep_y', hstep_x'⟩ := bilinear_step_norm_le_both hX_closed hX_conv hY_closed hY_conv
    hg_bot hg_conv hg_lsc hx_dom hh_bot hh_conv hh_lsc hy_dom hτ hσ hseq
  have hgap_tail : ∀ x ∈ X, g x ≠ ⊤ → ∀ y ∈ Y, h y ≠ ⊤ →
      ∃ C : ℝ, ∀ k ≥ N + 1,
        fBilinear K g h (apmmAvg xSeq k) y - fBilinear K g h x (apmmAvg ySeq k) ≤
          C / ((k : ℝ) + 1) := by
    intro x hx hgx y hy hhy
    let C : ℝ := (1 / (2 * (τ 0 : ℝ))) * ‖x - xSeq 0‖ ^ 2 +
      (1 / (2 * (σ 0 : ℝ))) * ‖y - ySeq 0‖ ^ 2 +
      ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
      ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2
    refine ⟨C, fun k hk ↦ ?_⟩
    have hkN : N ≤ k := Nat.le_of_succ_le hk
    have hNk := hN k hkN
    have hinv_τ : 0 ≤ ‖x - xSeq (k + 1)‖ ^ 2 / (τ (k + 1) : ℝ) :=
      div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)
    have hσ_term : 0 ≤ (1 / ((k : ℝ) + 1)) *
        (1 / (2 * (σ (k + 1) : ℝ)) - ‖K‖ ^ 2 * (τ k : ℝ) / 2) * ‖y - ySeq (k + 1)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (hNk.2.1.1.le.trans hNk.2.1.2)) (sq_nonneg _)
    have hsumx := sum_range_tail_le_init xSeq τ ‖K‖ hk
      fun i hi ↦ (hN i hi).2.2.1.1.le.trans (hN i hi).2.2.1.2
    have hsumy := sum_range_tail_le_init ySeq σ ‖K‖ (hk.trans (Nat.le_succ k))
      fun i hi ↦ (hN i hi).2.2.2.1.le.trans (hN i hi).2.2.2.2
    have hbnd := lemma_f_sub_f_bounded_of_norm_le K g h X Y τ σ α β xSeq ySeq
      hstep_y' hstep_x' hbeta halpha hg_bot hg_conv hh_bot hh_conv
      (fun i ↦ (hseq.mem_dom_succ_left hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ i).2.1)
      (fun i ↦ (hseq.mem_dom_succ_right hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ i).2.1)
      hx hgx hy hhy k (hτ k)
    have ht1 : 0 ≤ (1 / (2 * ((k : ℝ) + 1))) * (‖x - xSeq (k + 1)‖ ^ 2 / (τ (k + 1) : ℝ)) :=
      mul_nonneg (by positivity) hinv_τ
    have hsx := mul_le_mul_of_nonneg_left hsumx (show 0 ≤ 1 / ((k : ℝ) + 1) by positivity)
    have hsy := mul_le_mul_of_nonneg_left hsumy (show 0 ≤ 1 / ((k : ℝ) + 1) by positivity)
    have hdiv_eq : (1 / (2 * ((k : ℝ) + 1))) *
        (‖x - xSeq 0‖ ^ 2 / (τ 0 : ℝ) + ‖y - ySeq 0‖ ^ 2 / (σ 0 : ℝ)) =
        ((1 / (2 * (τ 0 : ℝ))) * ‖x - xSeq 0‖ ^ 2 +
          (1 / (2 * (σ 0 : ℝ))) * ‖y - ySeq 0‖ ^ 2) / ((k : ℝ) + 1) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    have heq : (1 / (2 * ((k : ℝ) + 1))) *
        (‖x - xSeq 0‖ ^ 2 / (τ 0 : ℝ) + ‖y - ySeq 0‖ ^ 2 / (σ 0 : ℝ)) +
        1 / ((k : ℝ) + 1) * ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (τ i : ℝ))) *
          ‖xSeq i - xSeq (i + 1)‖ ^ 2 +
        1 / ((k : ℝ) + 1) * ∑ i ∈ range (N + 1), (‖K‖ - 1 / (2 * (σ i : ℝ))) *
          ‖ySeq i - ySeq (i + 1)‖ ^ 2 = C / ((k : ℝ) + 1) := by
      rw [hdiv_eq]; dsimp only [C]; ring
    linarith
  obtain ⟨Csad, hCsad⟩ := hgap_tail xStar hxS hgS yStar hyS hhS
  have hx_sp_nn : ∀ k, 0 ≤ fBilinear K g h (apmmAvg xSeq k) yStar - fBilinear K g h xStar yStar :=
    fun k ↦ by
      have hk := (hsad_ineq (apmmAvg xSeq k) (hx_avg_dom k).1 (hx_avg_dom k).2.1
        yStar hyS hhS).2
      linarith
  have hy_sp_nn : ∀ k, 0 ≤ fBilinear K g h xStar yStar - fBilinear K g h xStar (apmmAvg ySeq k) :=
    fun k ↦ by
      have hk := (hsad_ineq xStar hxS hgS (apmmAvg ySeq k) (hy_avg_dom k).1
        (hy_avg_dom k).2.1).1
      linarith
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.mp hbx_avg
  obtain ⟨Ry, hRy⟩ := isBounded_iff_forall_norm_le.mp hby_avg
  have hg_tail_bdd : ∀ k ≥ N + 1,
      (g (apmmAvg xSeq k)).toReal ≤ max Csad 0 + fBilinear K g h xStar yStar +
        ‖K‖ * Rx * ‖yStar‖ + (h yStar).toReal := by
    intro k hk
    have h1 := hCsad k hk
    have h2 := hy_sp_nn k
    have h3 : fBilinear K g h (apmmAvg xSeq k) yStar - fBilinear K g h xStar yStar ≤
        Csad / ((k : ℝ) + 1) := by linarith
    have h4 : Csad / ((k : ℝ) + 1) ≤ max Csad 0 := by
      have hpos : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      calc Csad / ((k : ℝ) + 1) ≤ max Csad 0 / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max Csad 0 / 1 := div_le_div_of_nonneg_left (le_max_right _ _) zero_lt_one hpos
        _ = max Csad 0 := div_one _
    have hK_bd : -⟪K (apmmAvg xSeq k), yStar⟫_ℝ ≤ ‖K‖ * Rx * ‖yStar‖ := by
      calc -⟪K (apmmAvg xSeq k), yStar⟫_ℝ
          ≤ |⟪K (apmmAvg xSeq k), yStar⟫_ℝ| := neg_le_abs _
        _ ≤ ‖K (apmmAvg xSeq k)‖ * ‖yStar‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖K‖ * ‖apmmAvg xSeq k‖) * ‖yStar‖ :=
            mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _)
        _ ≤ (‖K‖ * Rx) * ‖yStar‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hRx _ (mem_range_self k)) (norm_nonneg K))
              (norm_nonneg _)
    simp only [fBilinear_apply] at h3 ⊢
    linarith
  have hh_tail_bdd : ∀ k ≥ N + 1,
      (h (apmmAvg ySeq k)).toReal ≤ max Csad 0 - fBilinear K g h xStar yStar +
        ‖K‖ * ‖xStar‖ * Ry + (g xStar).toReal := by
    intro k hk
    have h1 := hCsad k hk
    have h2 := hx_sp_nn k
    have h3 : fBilinear K g h xStar yStar - fBilinear K g h xStar (apmmAvg ySeq k) ≤
        Csad / ((k : ℝ) + 1) := by linarith
    have h4 : Csad / ((k : ℝ) + 1) ≤ max Csad 0 := by
      have hpos : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      calc Csad / ((k : ℝ) + 1) ≤ max Csad 0 / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max Csad 0 / 1 := div_le_div_of_nonneg_left (le_max_right _ _) zero_lt_one hpos
        _ = max Csad 0 := div_one _
    have hK_bd : ⟪K xStar, apmmAvg ySeq k⟫_ℝ ≤ ‖K‖ * ‖xStar‖ * Ry := by
      calc ⟪K xStar, apmmAvg ySeq k⟫_ℝ
          ≤ |⟪K xStar, apmmAvg ySeq k⟫_ℝ| := le_abs_self _
        _ ≤ ‖K xStar‖ * ‖apmmAvg ySeq k‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖K‖ * ‖xStar‖) * ‖apmmAvg ySeq k‖ :=
            mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _)
        _ ≤ (‖K‖ * ‖xStar‖) * Ry :=
            mul_le_mul_of_nonneg_left (hRy _ (mem_range_self k))
              (mul_nonneg (norm_nonneg K) (norm_nonneg _))
    simp only [fBilinear_apply] at h3 ⊢
    linarith
  have hg_wsc : TauCeti.IsWeakSeqLowerSemicontinuous g :=
    hg_lsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hg_conv
  have hh_wsc : TauCeti.IsWeakSeqLowerSemicontinuous h :=
    hh_lsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hh_conv
  have hg_liminf : g xBar ≤ Filter.liminf (fun i ↦ g (apmmAvg xSeq (φ i))) atTop :=
    (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hg_wsc) hx_weak
  have hh_liminf : h yBar ≤ Filter.liminf (fun i ↦ h (apmmAvg ySeq (φ i))) atTop :=
    (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hh_wsc) hy_weak
  have hgBar_top : g xBar ≠ ⊤ := by
    let Mg : ℝ := max Csad 0 + fBilinear K g h xStar yStar + ‖K‖ * Rx * ‖yStar‖ + (h yStar).toReal
    have hlim_le : Filter.liminf (fun i ↦ g (apmmAvg xSeq (φ i))) atTop ≤ (Mg : EReal) := by
      refine Filter.liminf_le_of_frequently_le ?_ ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩
      refine (eventually_atTop.mpr ⟨N + 1, fun i hi ↦ ?_⟩).frequently
      have hφi : N + 1 ≤ φ i := hi.trans (hφ_mono.id_le i)
      rw [← EReal.coe_toReal (hx_avg_dom (φ i)).2.1 (hx_avg_dom (φ i)).2.2, EReal.coe_le_coe_iff]
      exact hg_tail_bdd (φ i) hφi
    exact ne_top_of_le_ne_top (EReal.coe_ne_top Mg) (hg_liminf.trans hlim_le)
  have hhBar_top : h yBar ≠ ⊤ := by
    let Mh : ℝ := max Csad 0 - fBilinear K g h xStar yStar + ‖K‖ * ‖xStar‖ * Ry + (g xStar).toReal
    have hlim_le : Filter.liminf (fun i ↦ h (apmmAvg ySeq (φ i))) atTop ≤ (Mh : EReal) := by
      refine Filter.liminf_le_of_frequently_le ?_ ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩
      refine (eventually_atTop.mpr ⟨N + 1, fun i hi ↦ ?_⟩).frequently
      have hφi : N + 1 ≤ φ i := hi.trans (hφ_mono.id_le i)
      rw [← EReal.coe_toReal (hy_avg_dom (φ i)).2.1 (hy_avg_dom (φ i)).2.2, EReal.coe_le_coe_iff]
      exact hh_tail_bdd (φ i) hφi
    exact ne_top_of_le_ne_top (EReal.coe_ne_top Mh) (hh_liminf.trans hlim_le)
  have hgBar_bot : g xBar ≠ ⊥ := hg_bot xBar
  have hhBar_bot : h yBar ≠ ⊥ := hh_bot yBar
  have hsub_nonpos : ∀ x ∈ X, g x ≠ ⊤ → ∀ y ∈ Y, h y ≠ ⊤ →
      fBilinear K g h xBar y - fBilinear K g h x yBar ≤ 0 := by
    intro x hx hgx y hy hhy
    obtain ⟨C, hC⟩ := hgap_tail x hx hgx y hy hhy
    have hlin_lim : Tendsto
        (fun i ↦ ((⟪K (apmmAvg xSeq (φ i)), y⟫_ℝ - (h y).toReal -
          ⟪K x, apmmAvg ySeq (φ i)⟫_ℝ - (g x).toReal : ℝ) : EReal))
        atTop (𝓝 ((⟪K xBar, y⟫_ℝ - (h y).toReal - ⟪K x, yBar⟫_ℝ - (g x).toReal : ℝ) : EReal)) := by
      have hx_inner : Tendsto (fun i ↦ ⟪K (apmmAvg xSeq (φ i)), y⟫_ℝ) atTop (𝓝 ⟪K xBar, y⟫_ℝ) := by
        let ℓ : StrongDual ℝ H₁ := InnerProductSpace.toDual ℝ H₁ (K.adjoint y)
        have hlim := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak ℓ
        have heq : (fun i ↦ ℓ (apmmAvg xSeq (φ i))) = fun i ↦ ⟪K (apmmAvg xSeq (φ i)), y⟫_ℝ :=
          funext fun i ↦ by
            dsimp only [ℓ]
            rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, K.adjoint_inner_right]
        have heq' : ℓ xBar = ⟪K xBar, y⟫_ℝ := by
          dsimp only [ℓ]
          rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, K.adjoint_inner_right]
        rwa [heq, heq'] at hlim
      have hy_inner : Tendsto (fun i ↦ ⟪K x, apmmAvg ySeq (φ i)⟫_ℝ) atTop (𝓝 ⟪K x, yBar⟫_ℝ) := by
        let ℓ : StrongDual ℝ H₂ := InnerProductSpace.toDual ℝ H₂ (K x)
        have hlim := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy_weak ℓ
        simpa only [ℓ, InnerProductSpace.toDual_apply_apply] using hlim
      have hreal :=
        ((hx_inner.sub (tendsto_const_nhds (x := (h y).toReal))).sub hy_inner).sub
          (tendsto_const_nhds (x := (g x).toReal))
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
    have hadd_gh : g xBar + h yBar ≤
        Filter.liminf (fun i ↦ g (apmmAvg xSeq (φ i)) + h (apmmAvg ySeq (φ i))) atTop :=
      (add_le_add hg_liminf hh_liminf).trans EReal.le_liminf_add
    have hadd_all :
        ((⟪K xBar, y⟫_ℝ - (h y).toReal - ⟪K x, yBar⟫_ℝ - (g x).toReal : ℝ) : EReal) +
          (g xBar + h yBar) ≤
        Filter.liminf (fun i ↦
          ((⟪K (apmmAvg xSeq (φ i)), y⟫_ℝ - (h y).toReal -
            ⟪K x, apmmAvg ySeq (φ i)⟫_ℝ - (g x).toReal : ℝ) : EReal) +
          (g (apmmAvg xSeq (φ i)) + h (apmmAvg ySeq (φ i)))) atTop := by
      have hlim_eq : Filter.liminf (fun i ↦
          ((⟪K (apmmAvg xSeq (φ i)), y⟫_ℝ - (h y).toReal -
            ⟪K x, apmmAvg ySeq (φ i)⟫_ℝ - (g x).toReal : ℝ) : EReal)) atTop =
          ((⟪K xBar, y⟫_ℝ - (h y).toReal - ⟪K x, yBar⟫_ℝ - (g x).toReal : ℝ) : EReal) :=
        hlin_lim.liminf_eq
      exact (add_le_add hlim_eq.symm.le hadd_gh).trans EReal.le_liminf_add
    have hlhs_eq :
        ((⟪K xBar, y⟫_ℝ - (h y).toReal - ⟪K x, yBar⟫_ℝ - (g x).toReal : ℝ) : EReal) +
          (g xBar + h yBar) =
        ((fBilinear K g h xBar y - fBilinear K g h x yBar : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hgBar_top hgBar_bot, ← EReal.coe_toReal hhBar_top hhBar_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      simp only [fBilinear_apply]; ring
    have hrhs_eq : (fun i ↦
        ((⟪K (apmmAvg xSeq (φ i)), y⟫_ℝ - (h y).toReal -
          ⟪K x, apmmAvg ySeq (φ i)⟫_ℝ - (g x).toReal : ℝ) : EReal) +
        (g (apmmAvg xSeq (φ i)) + h (apmmAvg ySeq (φ i)))) =
        fun i ↦ ((fBilinear K g h (apmmAvg xSeq (φ i)) y -
          fBilinear K g h x (apmmAvg ySeq (φ i)) : ℝ) : EReal) := by
      ext i
      rw [← EReal.coe_toReal (hx_avg_dom (φ i)).2.1 (hx_avg_dom (φ i)).2.2,
        ← EReal.coe_toReal (hy_avg_dom (φ i)).2.1 (hy_avg_dom (φ i)).2.2,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      simp only [fBilinear_apply]; ring
    have hlimsup_le : Filter.limsup (fun i ↦
        ((fBilinear K g h (apmmAvg xSeq (φ i)) y -
          fBilinear K g h x (apmmAvg ySeq (φ i)) : ℝ) : EReal)) atTop ≤ 0 := by
      have hev : ∀ᶠ i in atTop,
          ((fBilinear K g h (apmmAvg xSeq (φ i)) y -
            fBilinear K g h x (apmmAvg ySeq (φ i)) : ℝ) : EReal) ≤
          ((C / ((φ i : ℝ) + 1) : ℝ) : EReal) := by
        refine eventually_atTop.mpr ⟨N + 1, fun i hi ↦ ?_⟩
        rw [EReal.coe_le_coe_iff]
        exact hC (φ i) (hi.trans (hφ_mono.id_le i))
      have h0 : Tendsto (fun i ↦ ((C / ((φ i : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
        have ht := (tendsto_const_div_succ_zero C).comp hφ_mono.tendsto_atTop
        simpa only [Function.comp_def, EReal.coe_zero] using
          continuous_coe_real_ereal.continuousAt.tendsto.comp ht
      exact (Filter.limsup_le_limsup hev).trans_eq h0.limsup_eq
    rw [hlhs_eq, hrhs_eq] at hadd_all
    have hcomb := (hadd_all.trans Filter.liminf_le_limsup).trans hlimsup_le
    exact EReal.coe_le_coe_iff.mp (hcomb.trans_eq EReal.coe_zero.symm)
  refine isBilinearSaddlePoint_iff.mpr ⟨hxBar, hyBar, hgBar_top, hgBar_bot, hhBar_top, hhBar_bot,
    fun x hx hgx y hy hhy ↦ ⟨?_, ?_⟩⟩
  · have hle := hsub_nonpos xBar hxBar hgBar_top y hy hhy
    linarith
  · have hle := hsub_nonpos x hx hgx yBar hyBar hhBar_top
    linarith

/-- Finite-valued bridge of **Theorem 4.11(i)**
directly invoking `Section2.lemma:clustersaddletkxy`
(`exists_isWeakSeqClusterPoint_and_isSaddlePoint_of_limsup_nonpos`). -/
theorem theorem_pointsconvergence_cluster_of_finiteOn
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (hg_fin : ∀ x ∈ X, g x ≠ ⊤)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hh_fin : ∀ y ∈ Y, h y ≠ ⊤)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (hτ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)))
    (hσ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (σ i : ℝ)))
    (hKτ : ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2)
    (hKσ : ‖K‖ * Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < 1 / 2) :
    (∃ xBar yBar, IsWeakSeqClusterPoint (apmmAvg xSeq) (apmmAvg ySeq) xBar yBar) ∧
      ∀ xBar yBar, IsWeakSeqClusterPoint (apmmAvg xSeq) (apmmAvg ySeq) xBar yBar →
        IsSaddlePoint (fBilinear K g h) X Y xBar yBar := by
  obtain ⟨hclust, hsad_all⟩ := theorem_pointsconvergence_cluster hX_closed hX_conv hY_closed
    hY_conv hg_bot hg_conv hg_lsc hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha hτ_bdd hσ_bdd
    hKτ hKσ
  refine ⟨hclust, fun xBar yBar hc ↦ ?_⟩
  obtain ⟨hxB, hyB, _, _, _, _, hineq⟩ := isBilinearSaddlePoint_iff.mp (hsad_all xBar yBar hc)
  exact isSaddlePoint_iff.mpr
    ⟨hxB, hyB, fun x hx y hy ↦ hineq x hx (hg_fin x hx) y hy (hh_fin y hy)⟩

/-- **Theorem 4.11(ii)**: when `H₁` and
`H₂` are finite-dimensional and `(α k), (β k)` are nonnegative and bounded above with step sizes
bounded away from zero (`0 < ⨅ k, σ k` and `0 < ⨅ k, τ k`), the unaveraged iterate sequence
`((x^k, y^k))` converges in norm to a bilinear saddle point `(xBar, yBar)`. -/
theorem theorem_pointsconvergence_finite_dim
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂} {τ σ : ℕ → ℝ≥0} {α : ℤ → ℝ} {β : ℕ → ℝ}
    {xSeq : ℕ → H₁} {ySeq : ℕ → H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (hseq : IsBilinearApmmSeq K g h X Y τ σ α β xSeq ySeq)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar)
    (hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ))
    (halpha : ∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (σ i : ℝ) - 1 / (σ (i + 1) : ℝ))
    (hτ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)))
    (hσ_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (σ i : ℝ)))
    (hKτ : ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2)
    (hKσ : ‖K‖ * Filter.limsup (fun i ↦ (σ i : ℝ)) atTop < 1 / 2)
    (hα_nn : ∀ k : ℕ, 0 ≤ α (k : ℤ)) (hβ_nn : ∀ k : ℕ, 0 ≤ β k)
    (hα_bdd : BddAbove (Set.range fun k : ℕ ↦ α (k : ℤ))) (hβ_bdd : BddAbove (Set.range β))
    (hσ_inf : 0 < ⨅ k, (σ k : ℝ)) (hτ_inf : 0 < ⨅ k, (τ k : ℝ)) :
    ∃ xBar yBar, IsBilinearSaddlePoint K g h X Y xBar yBar ∧
      Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 yBar) := by
  have : ProperSpace H₁ := FiniteDimensional.proper ℝ H₁
  have : ProperSpace H₂ := FiniteDimensional.proper ℝ H₂
  obtain ⟨hxS, hyS, hgS, _, hhS, _, _⟩ := isBilinearSaddlePoint_iff.mp hsad
  have hx_dom : ∃ x₀ ∈ X, g x₀ ≠ ⊤ := ⟨xStar, hxS, hgS⟩
  have hy_dom : ∃ y₀ ∈ Y, h y₀ ≠ ⊤ := ⟨yStar, hyS, hhS⟩
  obtain ⟨hbx, hby, _, _⟩ := theorem_convergencef_bounded hX_closed hX_conv hY_closed hY_conv
    hg_bot hg_conv hg_lsc hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha hτ_bdd hσ_bdd
    hKτ hKσ
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.mp hbx
  obtain ⟨Ry, hRy⟩ := isBounded_iff_forall_norm_le.mp hby
  have hz_bdd : IsBounded (Set.range fun k : ℕ ↦ (xSeq k, ySeq k)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max (max Rx 0) (max Ry 0), ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Prod.norm_mk]
    exact max_le ((hRx _ (mem_range_self k)).trans ((le_max_left _ _).trans (le_max_left _ _)))
      ((hRy _ (mem_range_self k)).trans ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨zBar, _, φ, hφ_mono, hz_lim⟩ := tendsto_subseq_of_bounded hz_bdd
    (fun k ↦ mem_range_self k)
  let xBar : H₁ := zBar.1
  let yBar : H₂ := zBar.2
  have hx_lim : Tendsto (xSeq ∘ φ) atTop (𝓝 xBar) :=
    (continuous_fst.tendsto zBar).comp hz_lim
  have hy_lim : Tendsto (ySeq ∘ φ) atTop (𝓝 yBar) :=
    (continuous_snd.tendsto zBar).comp hz_lim
  obtain ⟨hx_diff, hy_diff⟩ := theorem_convergencef_diff_tendsto hX_closed hX_conv hY_closed
    hY_conv hg_bot hg_conv hg_lsc hh_bot hh_conv hh_lsc hτ hσ hseq hsad hbeta halpha hτ_bdd
    hσ_bdd hKτ hKσ
  have hsad_bar : IsBilinearSaddlePoint K g h X Y xBar yBar :=
    hseq.isBilinearSaddlePoint_of_subseq_tendsto hX_closed hX_conv hY_closed hY_conv
      hg_bot hg_conv hg_lsc hx_dom hh_bot hh_conv hh_lsc hy_dom hτ hσ
      hα_nn hβ_nn hα_bdd hβ_bdd hσ_inf hτ_inf hx_diff hy_diff hφ_mono hx_lim hy_lim
  obtain ⟨hxB, hyB, hgB, _, hhB, _, hsad_bar_ineq⟩ := isBilinearSaddlePoint_iff.mp hsad_bar
  obtain ⟨N, τBar, σBar, _, _, hN⟩ := lemma_infsup K hτ hσ hτ_bdd hσ_bdd hKτ hKσ
  have hN0 := hN N le_rfl
  let cx : ℝ := 1 / (2 * τBar)
  let cy : ℝ := 1 / (2 * σBar) - ‖K‖ ^ 2 * τBar / 2
  have hcx : 0 < cx := hN0.1.1
  have hcy : 0 < cy := hN0.2.1.1
  obtain ⟨hstep_y', hstep_x'⟩ := bilinear_step_norm_le_both hX_closed hX_conv hY_closed hY_conv
    hg_bot hg_conv hg_lsc hx_dom hh_bot hh_conv hh_lsc hy_dom hτ hσ hseq
  let E : ℕ → ℝ := fun i ↦
    (1 / (2 * (τ (φ i) : ℝ))) * ‖xBar - xSeq (φ i)‖ ^ 2 +
    (1 / (2 * (σ (φ i) : ℝ))) * ‖yBar - ySeq (φ i)‖ ^ 2 +
    ‖K‖ * ‖xSeq (φ i - 1) - xSeq (φ i)‖ ^ 2 +
    |⟪K (xSeq (φ i) - xSeq (φ i - 1)), ySeq (φ i) - yBar⟫_ℝ|
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have hτ_bdd_below : BddBelow (Set.range fun k : ℕ ↦ (τ k : ℝ)) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact NNReal.coe_nonneg _⟩
    have hσ_bdd_below : BddBelow (Set.range fun k : ℕ ↦ (σ k : ℝ)) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact NNReal.coe_nonneg _⟩
    have h1 : Tendsto (fun i ↦ (1 / (2 * (τ (φ i) : ℝ))) * ‖xBar - xSeq (φ i)‖ ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun i ↦ (1 / (2 * ⨅ k, (τ k : ℝ))) * ‖xBar - xSeq (φ i)‖ ^ 2)
        (fun i ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (by positivity)]
        have hle : 1 / (2 * (τ (φ i) : ℝ)) ≤ 1 / (2 * ⨅ k, (τ k : ℝ)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (ciInf_le hτ_bdd_below (φ i)) (by norm_num))
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      · have hdx : Tendsto (fun i ↦ ‖xBar - xSeq (φ i)‖ ^ 2) atTop (𝓝 0) := by
          have := (tendsto_const_nhds (x := xBar)).sub hx_lim
          simpa using (this.norm.pow 2)
        simpa using hdx.const_mul (1 / (2 * ⨅ k, (τ k : ℝ)))
    have h2 : Tendsto (fun i ↦ (1 / (2 * (σ (φ i) : ℝ))) * ‖yBar - ySeq (φ i)‖ ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun i ↦ (1 / (2 * ⨅ k, (σ k : ℝ))) * ‖yBar - ySeq (φ i)‖ ^ 2)
        (fun i ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (by positivity)]
        have hle : 1 / (2 * (σ (φ i) : ℝ)) ≤ 1 / (2 * ⨅ k, (σ k : ℝ)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (ciInf_le hσ_bdd_below (φ i)) (by norm_num))
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      · have hdy : Tendsto (fun i ↦ ‖yBar - ySeq (φ i)‖ ^ 2) atTop (𝓝 0) := by
          have := (tendsto_const_nhds (x := yBar)).sub hy_lim
          simpa using (this.norm.pow 2)
        simpa using hdy.const_mul (1 / (2 * ⨅ k, (σ k : ℝ)))
    have hpred : Tendsto (fun i ↦ φ i - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun i hi ↦ by
        have hle : i ≤ φ i := hφ_mono.id_le i
        omega⟩
    have hdiff_pred : Tendsto (fun i ↦ ‖xSeq (φ i - 1) - xSeq (φ i)‖) atTop (𝓝 0) := by
      have hev : (fun i ↦ ‖xSeq (φ i - 1) - xSeq (φ i - 1 + 1)‖) =ᶠ[atTop]
          fun i ↦ ‖xSeq (φ i - 1) - xSeq (φ i)‖ := by
        filter_upwards [eventually_ge_atTop 1] with i hi
        have h1i : 1 ≤ φ i := hi.trans (hφ_mono.id_le i)
        have hsucc : φ i - 1 + 1 = φ i := Nat.sub_add_cancel h1i
        rw [hsucc]
      exact (hx_diff.comp hpred).congr' hev
    have h3 : Tendsto (fun i ↦ ‖K‖ * ‖xSeq (φ i - 1) - xSeq (φ i)‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hdiff_pred.pow 2).const_mul ‖K‖
    have h4 : Tendsto (fun i ↦ |⟪K (xSeq (φ i) - xSeq (φ i - 1)), ySeq (φ i) - yBar⟫_ℝ|)
        atTop (𝓝 0) := by
      have hy_diff_0 : Tendsto (fun i ↦ ‖ySeq (φ i) - yBar‖) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, sub_self, norm_zero] using
          (hy_lim.sub (tendsto_const_nhds (x := yBar))).norm
      refine squeeze_zero (g := fun i ↦ ‖K‖ * ‖xSeq (φ i - 1) - xSeq (φ i)‖ * ‖ySeq (φ i) - yBar‖)
        (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) ?_
      · calc |⟪K (xSeq (φ i) - xSeq (φ i - 1)), ySeq (φ i) - yBar⟫_ℝ|
            ≤ ‖K (xSeq (φ i) - xSeq (φ i - 1))‖ * ‖ySeq (φ i) - yBar‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖K‖ * ‖xSeq (φ i) - xSeq (φ i - 1)‖) * ‖ySeq (φ i) - yBar‖ :=
              mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _)
          _ = ‖K‖ * ‖xSeq (φ i - 1) - xSeq (φ i)‖ * ‖ySeq (φ i) - yBar‖ := by
              rw [norm_sub_rev]
      · simpa using ((hdiff_pred.const_mul ‖K‖).mul hy_diff_0)
    simpa [E] using ((h1.add h2).add h3).add h4
  have hconv_both : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ‖xSeq m - xBar‖ < ε ∧ ‖ySeq m - yBar‖ < ε := by
    intro ε hε
    let δ : ℝ := min cx cy * ε ^ 2
    have hδ : 0 < δ := mul_pos (lt_min hcx hcy) (sq_pos_of_pos hε)
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp (hE0 (Iio_mem_nhds hδ))
    let i₀ := max I₀ (N + 1)
    have hE_lt : E i₀ < δ := hI₀ i₀ (le_max_left _ _)
    have hi₀N : N + 1 ≤ i₀ := le_max_right _ _
    let p : ℕ := φ i₀
    have hp_ge : N + 1 ≤ p := hi₀N.trans (hφ_mono.id_le i₀)
    have hp_pos : 1 ≤ p := (Nat.succ_pos N).trans_le hp_ge
    refine ⟨p + 1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hpk : p ≤ k := by omega
    have hkN : N ≤ k := by omega
    have hNk := hN k hkN
    have hcor := corollary_ineqxy_of_norm_le K g h X Y τ σ α β xSeq ySeq
      hstep_y' hstep_x' hbeta halpha hxB hgB hyB hhB hpk (hτ k)
    have hsum_nn : 0 ≤ ∑ i ∈ Ico p (k + 1),
        (fBilinear K g h (xSeq (i + 1)) yBar - fBilinear K g h xBar (ySeq (i + 1))) := by
      refine sum_nonneg fun i _ ↦ ?_
      have hx_dom_i := hseq.mem_dom_succ_left hX_closed hX_conv hg_bot hg_conv hg_lsc hx_dom hτ i
      have hy_dom_i := hseq.mem_dom_succ_right hY_closed hY_conv hh_bot hh_conv hh_lsc hy_dom hσ i
      have hsp := hsad_bar_ineq (xSeq (i + 1)) hx_dom_i.1 hx_dom_i.2.1
        (ySeq (i + 1)) hy_dom_i.1 hy_dom_i.2.1
      linarith only [hsp.1, hsp.2]
    have hx_sum_nonpos : ∑ i ∈ Ico p k,
        (‖K‖ - 1 / (2 * (τ i : ℝ))) * ‖xSeq i - xSeq (i + 1)‖ ^ 2 ≤ 0 := by
      refine sum_nonpos fun i hi ↦ ?_
      have hiN : N ≤ i := by have := (mem_Ico.mp hi).1; omega
      have hpos := (hN i hiN).2.2.1.1.le.trans (hN i hiN).2.2.1.2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hpos]) (sq_nonneg _)
    have hy_sum_nonpos : ∑ i ∈ Ico p (k + 1),
        (‖K‖ - 1 / (2 * (σ i : ℝ))) * ‖ySeq i - ySeq (i + 1)‖ ^ 2 ≤ 0 := by
      refine sum_nonpos fun i hi ↦ ?_
      have hiN : N ≤ i := by have := (mem_Ico.mp hi).1; omega
      have hpos := (hN i hiN).2.2.2.1.le.trans (hN i hiN).2.2.2.2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hpos]) (sq_nonneg _)
    have hshift : shiftPrev xSeq p = xSeq (p - 1) := by
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [hq, shiftPrev_succ, Nat.add_sub_cancel]
    have hupper : cx * ‖xBar - xSeq (k + 1)‖ ^ 2 + cy * ‖yBar - ySeq (k + 1)‖ ^ 2 ≤ E i₀ := by
      have hx_le := mul_le_mul_of_nonneg_right hNk.1.2 (sq_nonneg ‖xBar - xSeq (k + 1)‖)
      have hy_le := mul_le_mul_of_nonneg_right hNk.2.1.2 (sq_nonneg ‖yBar - ySeq (k + 1)‖)
      rw [hshift] at hcor
      dsimp only [cx, cy]
      change _ ≤ (1 / (2 * (τ p : ℝ))) * ‖xBar - xSeq p‖ ^ 2 +
        (1 / (2 * (σ p : ℝ))) * ‖yBar - ySeq p‖ ^ 2 +
        ‖K‖ * ‖xSeq (p - 1) - xSeq p‖ ^ 2 +
        |⟪K (xSeq p - xSeq (p - 1)), ySeq p - yBar⟫_ℝ|
      linarith only [hcor, hsum_nn, hx_sum_nonpos, hy_sum_nonpos, hx_le, hy_le]
    have hlt_sq : cx * ‖xBar - xSeq (k + 1)‖ ^ 2 + cy * ‖yBar - ySeq (k + 1)‖ ^ 2 <
        min cx cy * ε ^ 2 := hupper.trans_lt hE_lt
    have hx_lt_sq : ‖xSeq (k + 1) - xBar‖ ^ 2 < ε ^ 2 := by
      have hc_le : min cx cy ≤ cx := min_le_left _ _
      have hmin_le : min cx cy * ε ^ 2 ≤ cx * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hc_le (sq_nonneg ε)
      have hy_nn : 0 ≤ cy * ‖yBar - ySeq (k + 1)‖ ^ 2 :=
        mul_nonneg hcy.le (sq_nonneg _)
      have h1 : cx * ‖xBar - xSeq (k + 1)‖ ^ 2 < cx * ε ^ 2 := by
        linarith only [hlt_sq, hmin_le, hy_nn]
      rw [norm_sub_rev]
      nlinarith only [h1, hcx]
    have hy_lt_sq : ‖ySeq (k + 1) - yBar‖ ^ 2 < ε ^ 2 := by
      have hc_le : min cx cy ≤ cy := min_le_right _ _
      have hmin_le : min cx cy * ε ^ 2 ≤ cy * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hc_le (sq_nonneg ε)
      have hx_nn : 0 ≤ cx * ‖xBar - xSeq (k + 1)‖ ^ 2 :=
        mul_nonneg hcx.le (sq_nonneg _)
      have h1 : cy * ‖yBar - ySeq (k + 1)‖ ^ 2 < cy * ε ^ 2 := by
        linarith only [hlt_sq, hmin_le, hx_nn]
      rw [norm_sub_rev]
      nlinarith only [h1, hcy]
    have hx_lt : ‖xSeq (k + 1) - xBar‖ < ε := by
      nlinarith only [hx_lt_sq, hε, norm_nonneg (xSeq (k + 1) - xBar)]
    have hy_lt : ‖ySeq (k + 1) - yBar‖ < ε := by
      nlinarith only [hy_lt_sq, hε, norm_nonneg (ySeq (k + 1) - yBar)]
    exact ⟨hx_lt, hy_lt⟩
  refine ⟨xBar, yBar, hsad_bar, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hconv_both ε hε
    exact ⟨M, fun m hm ↦ by rw [dist_eq_norm]; exact (hM m hm).1⟩
  · obtain ⟨M, hM⟩ := hconv_both ε hε
    exact ⟨M, fun m hm ↦ by rw [dist_eq_norm]; exact (hM m hm).2⟩

end PointsConvergence

end Papers.arxiv_2305_17340
