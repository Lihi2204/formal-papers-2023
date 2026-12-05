module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.KestenMixing
public import PaperLib.Dynamics.Circle.DenjoyKoksma
public import Mathlib.Order.LiminfLimsup

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import PaperLib.Algebra.GeneralisedGaussKuzmin.DiamondVaaler
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Quantitative Chung–Erdős Second-Moment Borel–Cantelli Avoiding Prefix Bad Sets

This module develops quantitative measure-theoretic and Diophantine tools used to eliminate any
external growth-reduction majorant assumption in the divergent Khintchine-type theorems of
`arXiv:2303.15992`:

- `not_summable_max_linear`: taking `k ↦ max (φ k) (M₀ * k)` for `M₀ > 0` preserves monotonicity,
  nonnegativity, and divergence of `∑ 1 / φ (k + 1)` for every monotone nonneg divergent `φ`.
- `chungErdos_measure_le_limsup`: Chung–Erdős Paley–Zygmund lower bound
  `c₀ ≤ μ.real (limsup A atTop)` whenever `∑ μ(A_n) = ∞` and the second-moment ratio has
  `limsup ≥ c₀ > 0`.
- `ae_of_measurable_subset_lim_one`: boosts a sequence of measurable sets `S_k` of measures
  `≥ c_k → 1` (plus a full-measure event `R`) to `∀ᵐ ω ∂μ, Q ω` without requiring measurability
  of `Q`.
- `ae_restrict_Ico_infinite_mod_avoidBad`: congruence-refined Borel–Bernstein theorem avoiding a
  `digitSigmaAlgebra (K - 1)`-measurable bad event `Bad K` of small Gauss measure, yielding a
  measurable event `S` of Lebesgue measure `≥ (1 - η)^2` on which infinitely many good scales `K`
  occur outside `Bad K`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - Quantitative refinement of Lemma 3.6 (`\label{LemBorelCantelli}`) and Lemma 3.8
    (`\label{LemInfiniteSets}`) for general divergent monotone `ψ` without WLOG super-`K log K`
    growth assumptions.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_15992

open Dynamics Filter Function GenContFract MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Divergence Preservation Under Linear Floor Maximization -/

section MaxLinearDivergence

/-- Maximizing a monotone nonnegative sequence `φ : ℕ → ℝ` with divergent reciprocal series
`∑ 1 / φ (k + 1) = ∞` against a linear floor `M₀ * k` (`M₀ > 0`) yields a monotone nonnegative
sequence `g k = if k = 0 then 0 else max (φ k) (M₀ * k)` whose reciprocal series also diverges. -/
theorem not_summable_max_linear {φ : ℕ → ℝ} (hφ_mono : Monotone φ) (hφ_nn : ∀ k, 0 ≤ φ k)
    (hφ_div : ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1))) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    let g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else max (φ k) (M₀ * (k : ℝ))
    Monotone g ∧ (∀ k, 0 ≤ g k) ∧ ¬ Summable (fun k : ℕ ↦ 1 / g (k + 1)) := by
  intro g
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ by
    rcases k with _ | k
    · simp [g]
    · simp only [g, Nat.succ_ne_zero, ↓reduceIte, le_sup_iff]
      exact Or.inl (hφ_nn (k + 1))
  have hg_mono : Monotone g := fun i j hij ↦ by
    rcases i with _ | i <;> rcases j with _ | j
    · simp [g]
    · simp only [g, ↓reduceIte, Nat.succ_ne_zero]; exact hg_nn (j + 1)
    · omega
    · simp only [g, Nat.succ_ne_zero, ↓reduceIte]
      exact max_le_max (hφ_mono hij)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hM₀.le)
  refine ⟨hg_mono, hg_nn, fun hs ↦ ?_⟩
  by_cases hev : ∃ N₁ : ℕ, ∀ m ≥ N₁, M₀ * (m : ℝ) < φ m
  · obtain ⟨N₁, hN₁⟩ := hev
    have hs_shift : Summable (fun k : ℕ ↦ 1 / g (k + N₁ + 1)) :=
      (_root_.summable_nat_add_iff N₁).mpr hs
    have hcongr : (fun k : ℕ ↦ 1 / g (k + N₁ + 1)) = fun k : ℕ ↦ 1 / φ (k + N₁ + 1) := by
      ext k
      have hge : N₁ ≤ k + N₁ + 1 := by omega
      have hlt := hN₁ (k + N₁ + 1) hge
      simp only [g, show k + N₁ + 1 ≠ 0 by omega, ↓reduceIte, max_eq_left hlt.le]
    rw [hcongr] at hs_shift
    exact hφ_div ((_root_.summable_nat_add_iff (f := fun k ↦ 1 / φ (k + 1)) N₁).mp
      (by simpa only [add_assoc, add_comm N₁ 1] using hs_shift))
  · push Not at hev
    have htend : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, 1 / g (k + 1))
        atTop (𝓝 (∑' k : ℕ, 1 / g (k + 1))) := hs.hasSum.tendsto_sum_nat
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend (1 / (8 * M₀)) (by positivity)
    obtain ⟨m, hm_ge, hm_le⟩ := hev (2 * N₁ + 6)
    let a : ℕ := m / 2
    have ha_ge : N₁ ≤ a := by dsimp only [a]; omega
    have hm_gt_a : a ≤ m := by dsimp only [a]; omega
    have hblock_lt : ∑ k ∈ Finset.Ico a m, 1 / g (k + 1) < 1 / (4 * M₀) := by
      have hm_ge_N₁ : N₁ ≤ m := ha_ge.trans hm_gt_a
      have h1 := hN₁ a ha_ge
      have h2 := hN₁ m hm_ge_N₁
      have hsub := Finset.sum_Ico_eq_sub (fun k : ℕ ↦ 1 / g (k + 1)) hm_gt_a
      rw [Real.dist_eq] at h1 h2
      have habs : |∑ k ∈ Finset.Ico a m, 1 / g (k + 1)| < 1 / (4 * M₀) := by
        rw [hsub]
        calc |∑ k ∈ Finset.range m, 1 / g (k + 1) - ∑ k ∈ Finset.range a, 1 / g (k + 1)|
            ≤ |∑ k ∈ Finset.range m, 1 / g (k + 1) - ∑' k, 1 / g (k + 1)| +
                |∑ k ∈ Finset.range a, 1 / g (k + 1) - ∑' k, 1 / g (k + 1)| := by
              rw [show ∑ k ∈ Finset.range m, 1 / g (k + 1) - ∑ k ∈ Finset.range a, 1 / g (k + 1) =
                (∑ k ∈ Finset.range m, 1 / g (k + 1) - ∑' k, 1 / g (k + 1)) -
                  (∑ k ∈ Finset.range a, 1 / g (k + 1) - ∑' k, 1 / g (k + 1)) by ring]
              exact abs_sub _ _
          _ < 1 / (8 * M₀) + 1 / (8 * M₀) := add_lt_add h2 h1
          _ = 1 / (4 * M₀) := by ring
      exact (le_abs_self _).trans_lt habs
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm_ge : ∀ k ∈ Finset.Ico a m, 1 / (M₀ * (m : ℝ)) ≤ 1 / g (k + 1) := fun k hk ↦ by
      obtain ⟨_, hkm⟩ := Finset.mem_Ico.mp hk
      have hk1_le_m : k + 1 ≤ m := hkm
      have hg_pos : 0 < g (k + 1) := by
        simp only [g, Nat.succ_ne_zero, ↓reduceIte]
        exact lt_max_of_lt_right (mul_pos hM₀ (by positivity))
      have hg_le : g (k + 1) ≤ M₀ * (m : ℝ) := by
        simp only [g, Nat.succ_ne_zero, ↓reduceIte, max_le_iff]
        exact ⟨(hφ_mono hk1_le_m).trans hm_le,
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk1_le_m) hM₀.le⟩
      exact one_div_le_one_div_of_le hg_pos hg_le
    have hcard_ge : (m : ℝ) / 2 ≤ ((Finset.Ico a m).card : ℝ) := by
      rw [Nat.card_Ico]; dsimp only [a]
      have hnat : m ≤ 2 * (m - m / 2) := by omega
      have hcast : (m : ℝ) ≤ 2 * ((m - m / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hblock_ge : 1 / (2 * M₀) ≤ ∑ k ∈ Finset.Ico a m, 1 / g (k + 1) := by
      calc 1 / (2 * M₀) = ((m : ℝ) / 2) * (1 / (M₀ * (m : ℝ))) := by
            field_simp [hM₀.ne', hm_pos.ne']
        _ ≤ ((Finset.Ico a m).card : ℝ) * (1 / (M₀ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_ge (by positivity)
        _ = ∑ _k ∈ Finset.Ico a m, (1 / (M₀ * (m : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico a m, 1 / g (k + 1) := Finset.sum_le_sum hterm_ge
    have hcontra : 1 / (2 * M₀) < 1 / (4 * M₀) := hblock_ge.trans_lt hblock_lt
    have hlt_inv : 4 * M₀ < 2 * M₀ :=
      (one_div_lt_one_div (by positivity) (by positivity)).mp hcontra
    linarith

end MaxLinearDivergence

/-! ### 2. Almost-Everywhere Boosting and Chung–Erdős Borel–Cantelli Criterion -/

section ChungErdos

/-- Boost a sequence of measurable sets `S k` whose `μ.real` measures are bounded below by
`c k → 1` (together with a full-measure hypothesis `R`) to `∀ᵐ ω ∂μ, Q ω`, without requiring
measurability of `Q`. -/
theorem ae_of_measurable_subset_lim_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q R : Ω → Prop} (hR : ∀ᵐ ω ∂μ, R ω)
    {S : ℕ → Set Ω} (hS_meas : ∀ k, MeasurableSet (S k))
    {c : ℕ → ℝ} (hc_lim : Tendsto c atTop (𝓝 1)) (hc_le : ∀ k, c k ≤ μ.real (S k))
    (hsub : ∀ k ω, R ω → ω ∈ S k → Q ω) :
    ∀ᵐ ω ∂μ, Q ω := by
  rw [ae_iff]
  refine le_antisymm ?_ bot_le
  have htend_rhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 - c k)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - c k) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hc_lim
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend_rhs fun k ↦ ?_
  have hcov : {ω : Ω | ¬ Q ω} ⊆ (S k)ᶜ ∪ {ω : Ω | ¬ R ω} := fun ω hQ ↦ by
    by_cases hRω : R ω
    · left; exact fun hSk ↦ hQ (hsub k ω hRω hSk)
    · right; exact hRω
  have hnullR : μ {ω : Ω | ¬ R ω} = 0 := ae_iff.mp hR
  have hcompl : μ (S k)ᶜ = ENNReal.ofReal (1 - μ.real (S k)) := by
    rw [measure_compl (hS_meas k) (measure_ne_top μ _), measure_univ,
      ← ofReal_measureReal (h := measure_ne_top μ (S k)), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 measureReal_nonneg]
  calc μ {ω : Ω | ¬ Q ω}
      ≤ μ ((S k)ᶜ ∪ {ω : Ω | ¬ R ω}) := measure_mono hcov
    _ ≤ μ (S k)ᶜ + μ {ω : Ω | ¬ R ω} := measure_union_le _ _
    _ = ENNReal.ofReal (1 - μ.real (S k)) := by rw [hnullR, add_zero, hcompl]
    _ ≤ ENNReal.ofReal (1 - c k) := ENNReal.ofReal_le_ofReal (by linarith [hc_le k])

private lemma tendsto_sum_Icc_one_atTop_of_not_summable' {f : ℕ → ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hns : ¬ Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ K ∈ Finset.Icc 1 N, f K) atTop atTop := by
  have hns1 : ¬ Summable (fun k ↦ f (k + 1)) :=
    fun hs ↦ hns ((_root_.summable_nat_add_iff (f := f) 1).mp hs)
  refine ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ hf_nn (k + 1)).mp hns1).congr
    fun N ↦ Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega) (fun K hK ↦ by
        rw [Finset.mem_Icc] at hK; exact ⟨K - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)

/-- **Chung–Erdős second-moment Borel–Cantelli criterion**: if `∑ μ(A_n) = ∞`, `0 < c₀`, and
`c₀ ≤ limsup_{N → ∞} (∑_{K=1}^N μ(A_K))^2 / ∑_{K,L=1}^N μ(A_K ∩ A_L)`, then
`c₀ ≤ μ.real (limsup A atTop)`. -/
theorem chungErdos_measure_le_limsup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ℕ → Set Ω} (hA_meas : ∀ n, MeasurableSet (A n))
    (hsum : ¬ Summable (fun n ↦ μ.real (A n))) {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hlimsup : c₀ ≤ Filter.limsup (fun N : ℕ ↦ (∑ K ∈ Finset.Icc 1 N, μ.real (A K)) ^ 2 /
        ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N, μ.real (A K ∩ A L)) Filter.atTop) :
    c₀ ≤ μ.real (Filter.limsup A Filter.atTop) := by
  let S : ℕ → ℝ := fun N ↦ ∑ K ∈ Finset.Icc 1 N, μ.real (A K)
  let D : ℕ → ℝ := fun N ↦ ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N, μ.real (A K ∩ A L)
  let r : ℕ → ℝ := fun N ↦ S N ^ 2 / D N
  have hr_cobdd : IsCoboundedUnder (· ≤ ·) atTop r := isCoboundedUnder_le_of_le atTop fun _ ↦
    div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      measureReal_nonneg)
  have hr_freq : ∀ δ : ℝ, 0 < δ → ∃ᶠ N in atTop, c₀ - δ < r N := fun δ hδ ↦ by
    by_contra hnot; rw [Filter.not_frequently] at hnot
    linarith [hlimsup, Filter.limsup_le_of_le hr_cobdd (hnot.mono fun _ h ↦ not_lt.mp h)]
  have hS_atTop := tendsto_sum_Icc_one_atTop_of_not_summable' (fun _ ↦ measureReal_nonneg) hsum
  have htail_ge : ∀ M : ℕ, 1 ≤ M → c₀ ≤ μ.real (⋃ K ≥ M, A K) := fun M hM ↦ by
    set U_M : Set Ω := ⋃ K ≥ M, A K
    by_contra hlt; push Not at hlt
    let δ : ℝ := min ((c₀ - μ.real U_M) / (2 * (c₀ + 2))) (min (c₀ / 2) (1 / 2))
    have hδ0 : 0 < δ := by
      have hpos1 : 0 < (c₀ - μ.real U_M) / (2 * (c₀ + 2)) :=
        div_pos (by linarith) (by positivity)
      exact lt_min hpos1 (lt_min (by positivity) (by norm_num))
    have hδ_lt_c₀ : δ < c₀ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hδ_lt_1 : δ < 1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
    let C_M : ℝ := ∑ K ∈ Finset.Icc 1 (M - 1), μ.real (A K)
    have hCM_nn : 0 ≤ C_M := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    obtain ⟨N, hrN, _, hSN_big⟩ := ((hr_freq δ hδ0).and_eventually
      ((eventually_ge_atTop M).and (hS_atTop.eventually_ge_atTop ((C_M + 1) / δ)))).exists
    have hSN_pos : 0 < S N := lt_of_lt_of_le (div_pos (by linarith) hδ0) hSN_big
    have hCM_le : C_M ≤ δ * S N := by linarith [(div_le_iff₀ hδ0).mp hSN_big]
    have hsplit_S : ∑ K ∈ Finset.Icc M N, μ.real (A K) = S N - C_M := by
      have hunion : Finset.Icc 1 (M - 1) ∪ Finset.Icc M N = Finset.Icc 1 N := by
        ext K; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (M - 1)) (Finset.Icc M N) :=
        Finset.disjoint_left.mpr fun K h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      have hsum_u := Finset.sum_union hdisj (f := fun K ↦ μ.real (A K))
      rw [hunion] at hsum_u; dsimp only [S, C_M]; linarith
    have htail_pos : (1 - δ) * S N ≤ ∑ K ∈ Finset.Icc M N, μ.real (A K) := by linarith
    have htail_strict : 0 < ∑ K ∈ Finset.Icc M N, μ.real (A K) :=
      lt_of_lt_of_le (mul_pos (by linarith) hSN_pos) htail_pos
    have hsub : Finset.Icc M N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc hM le_rfl
    have hD_mono : ∑ K ∈ Finset.Icc M N, ∑ L ∈ Finset.Icc M N, μ.real (A K ∩ A L) ≤ D N :=
      (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        measureReal_nonneg).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    have hD_tail_pos : 0 < ∑ K ∈ Finset.Icc M N, ∑ L ∈ Finset.Icc M N, μ.real (A K ∩ A L) :=
      lt_of_lt_of_le htail_strict (Finset.sum_le_sum fun K hK ↦ by
        simpa only [Set.inter_self] using Finset.single_le_sum
          (f := fun L ↦ μ.real (A K ∩ A L)) (fun _ _ ↦ measureReal_nonneg) hK)
    have hUM_ge : (1 - δ) ^ 2 * (c₀ - δ) ≤ μ.real U_M := calc
      (1 - δ) ^ 2 * (c₀ - δ) ≤ (1 - δ) ^ 2 * r N :=
        mul_le_mul_of_nonneg_left hrN.le (sq_nonneg _)
      _ = ((1 - δ) * S N) ^ 2 / D N := by dsimp only [r]; ring
      _ ≤ (∑ K ∈ Finset.Icc M N, μ.real (A K)) ^ 2 / D N := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) htail_pos 2) (hD_tail_pos.trans_le hD_mono).le
      _ ≤ (∑ K ∈ Finset.Icc M N, μ.real (A K)) ^ 2 /
            (∑ K ∈ Finset.Icc M N, ∑ L ∈ Finset.Icc M N, μ.real (A K ∩ A L)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hD_tail_pos hD_mono
      _ ≤ μ.real U_M := (div_le_measureReal_biUnion_of_sum_pos μ (Finset.Icc M N) A
          (fun K _ ↦ hA_meas K) htail_strict).trans
          (measureReal_mono (iUnion₂_mono' fun K hK ↦ ⟨K, (Finset.mem_Icc.mp hK).1, Subset.rfl⟩))
    have h1mδ : c₀ - (2 * c₀ + 1) * δ ≤ (1 - δ) ^ 2 * (c₀ - δ) := by
      have hsq : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith [sq_nonneg δ]
      have hmul : (1 - 2 * δ) * (c₀ - δ) ≤ (1 - δ) ^ 2 * (c₀ - δ) :=
        mul_le_mul_of_nonneg_right hsq (by linarith)
      nlinarith [sq_nonneg δ]
    have hδ_le_main : δ ≤ (c₀ - μ.real U_M) / (2 * (c₀ + 2)) := min_le_left _ _
    have hmul_δ : (2 * (c₀ + 2)) * δ ≤ c₀ - μ.real U_M := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * (c₀ + 2))).mp hδ_le_main
      linarith
    linarith
  have hmeas_tail : ∀ n : ℕ, NullMeasurableSet (⋃ K ≥ n, A K) μ := fun n ↦
    (MeasurableSet.iUnion fun K ↦ MeasurableSet.iUnion fun _ ↦ hA_meas K).nullMeasurableSet
  have hanti : Antitone (fun n : ℕ ↦ ⋃ K ≥ n, A K) := fun i j hij _ hx ↦ by
    simp only [mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨K, hKj, hKA⟩ := hx; exact ⟨K, hij.trans hKj, hKA⟩
  have htend_tail : Tendsto (fun n : ℕ ↦ μ.real (⋃ K ≥ n, A K))
      atTop (𝓝 (μ.real (⋂ n : ℕ, ⋃ K ≥ n, A K))) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop hmeas_tail hanti
      ⟨0, measure_ne_top μ _⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  change c₀ ≤ μ.real (⋂ n : ℕ, ⋃ K ≥ n, A K)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend_tail fun n ↦ by
    rcases n with _ | n
    · exact (htail_ge 1 le_rfl).trans (measureReal_mono (iUnion₂_mono' fun K hK ↦
        ⟨K, Nat.zero_le K, Subset.rfl⟩))
    · exact htail_ge (n + 1) (by omega)

end ChungErdos

/-! ### 3. Sigma-Algebra, Gauss-Measure, and Avoidance Borel–Bernstein Helpers -/

section AvoidBadBorelBernstein

private lemma isProbabilityMeasure_restrict_Ico' :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  constructor; rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

private lemma measurable_cfDenSeq_digitSigmaAlgebra' {m k : ℕ} (hkm : k ≤ m) :
    Measurable[digitSigmaAlgebra m] (fun x : ℝ ↦ cfDenSeq (cfDigit x) k) := by
  induction k using Nat.strong_induction_on with | ind k ih =>
    rcases k with _ | _ | r
    · simp only [cfDenSeq_zero]; exact measurable_const
    · simp only [zero_add, cfDenSeq_one]; exact measurable_cfDigit_digitSigmaAlgebra le_rfl hkm
    · rw [funext fun x ↦ cfDenSeq_add_two (cfDigit x) r]
      have hm1 := measurable_cfDigit_digitSigmaAlgebra (by omega : 1 ≤ r + 2) hkm
      exact (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ p.1 * p.2).comp
        (hm1.prodMk (ih (r + 1) (by omega) (by omega)))) |>.add (ih r (by omega) (by omega))

private lemma measurable_cfDigit_tailSigmaAlgebra' (K : ℕ) :
    Measurable[tailSigmaAlgebra K] (fun x : ℝ ↦ cfDigit x K) := by
  rw [show (fun x : ℝ ↦ cfDigit x K) = fun x ↦ cfDigit x (K + 0) by simp]
  exact Measurable.mono (measurable_iff_comap_le.mpr
    (le_iSup (fun m : ℕ ↦ MeasurableSpace.comap (fun x : ℝ ↦ cfDigit x (K + m)) inferInstance) 0))
    le_rfl le_rfl

private lemma cfDenSeq_cfDigit_eq_convDen_of_mem_Ico' {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    cfDenSeq (cfDigit x) k = convDen x k := by
  rw [cfDenSeq_def, convDen_def]; exact cfDen_congr fun j _ ↦ cfDigit_eq_cfPartQuotNat hx j

private lemma cfPartQuotNat_eq_cfDigit_of_mem_Ico'' {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) : cfPartQuotNat x k = cfDigit x k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact (cfDigit_eq_cfPartQuotNat hx r).symm

private lemma gaussMeasure_real_inter_Ico'' (S : Set ℝ) :
    gaussMeasure.real (S ∩ Set.Ico 0 1) = gaussMeasure.real S := by
  have hc0 : gaussMeasure (Set.Ico (0 : ℝ) 1)ᶜ = 0 :=
    measure_mono_null (fun x hx ↦ if hx1 : x = 1 then Or.inr hx1
      else Or.inl fun hcc ↦ hx ⟨hcc.1, lt_of_le_of_ne hcc.2 hx1⟩)
      (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1))
  have hsdiff0 : gaussMeasure (S \ Set.Ico 0 1) = 0 :=
    measure_mono_null (fun _ (hx : _ ∈ S \ Set.Ico 0 1) ↦ hx.2) hc0
  have hadd := measure_inter_add_sdiff S (μ := gaussMeasure)
    (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
  rw [hsdiff0, add_zero] at hadd; simp [measureReal_def, hadd]

private lemma restrict_Ico_gaussMeasure_bounds' {S : Set ℝ} (hS : MeasurableSet S) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).real S ≤ 2 * gaussMeasure.real S ∧
      gaussMeasure.real S ≤ 2 * (volume.restrict (Set.Ico (0 : ℝ) 1)).real S := by
  let T : Set ℝ := S ∩ Set.Ico 0 1
  have hT_meas : MeasurableSet T := hS.inter measurableSet_Ico
  have hT_sub : T ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ Ico_subset_Icc_self hx.2
  have hT_fin : volume T ≠ ⊤ := ((measure_mono hT_sub).trans_lt measure_Icc_lt_top).ne
  have hP_eq : (volume.restrict (Set.Ico (0 : ℝ) 1)).real S = volume.real T := by
    rw [measureReal_def, Measure.restrict_apply hS, measureReal_def]
  have hG_T : gaussMeasure.real T = ∫ y in T, genGaussDensity 1 y := by
    rw [gaussMeasure_def, genGaussMeasure_real_apply zero_lt_one hT_meas, inter_eq_left.mpr hT_sub]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdens_lo : ∀ y ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ genGaussDensity 1 y := fun y hy ↦ by
    rw [genGaussDensity_def, genGaussNormConst_one, le_div_iff₀ (by linarith [hy.1])]
    exact (by linarith [hy.2] : (1 / 2 : ℝ) * (1 + y) ≤ 1).trans
      ((one_le_inv₀ hlog_pos).mpr (Real.log_two_lt_d9.trans (by norm_num)).le)
  have hdens_hi : ∀ y ∈ Set.Icc (0 : ℝ) 1, genGaussDensity 1 y ≤ 2 := fun y hy ↦ by
    rw [genGaussDensity_def, genGaussNormConst_one, div_le_iff₀ (by linarith [hy.1])]
    have hinv_le : (Real.log 2)⁻¹ ≤ 2 :=
      (inv_le_iff_one_le_mul₀' hlog_pos).mpr (by linarith [Real.log_two_gt_d9])
    exact hinv_le.trans (by linarith [hy.1])
  have hm_lo := setIntegral_mono_on (integrableOn_const hT_fin)
    ((integrableOn_genGaussDensity_unit zero_lt_one).mono_set hT_sub) hT_meas
    fun y hy ↦ hdens_lo y (hT_sub hy)
  have hm_hi := setIntegral_mono_on
    ((integrableOn_genGaussDensity_unit zero_lt_one).mono_set hT_sub)
    (integrableOn_const hT_fin) hT_meas fun y hy ↦ hdens_hi y (hT_sub hy)
  rw [setIntegral_const, smul_eq_mul] at hm_lo hm_hi
  have hG_eq := (gaussMeasure_real_inter_Ico'' S).symm; exact ⟨by linarith, by linarith⟩

private lemma not_summable_arithProg_of_monotone' {ψ : ℕ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_nonneg : ∀ k, 0 ≤ ψ k) (hψ_div : ¬ Summable (fun k ↦ 1 / ψ (k + 1)))
    {b a : ℕ} (hb : 1 ≤ b) (ha : a < b) :
    (∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ K ≥ k₀, 0 < ψ K) ∧ ¬ Summable (fun m : ℕ ↦ 1 / ψ (m * b + a)) := by
  have hex_pos : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ K ≥ k₀, 0 < ψ K := by
    have hne : ¬ ∀ k : ℕ, 1 / ψ (k + 1) = 0 := fun hall ↦ hψ_div ((funext hall) ▸ summable_zero)
    push Not at hne; obtain ⟨k, hk⟩ := hne
    have hpos : 0 < ψ (k + 1) := (hψ_nonneg (k + 1)).lt_of_ne' fun h0 ↦ hk (by simp [h0])
    exact ⟨k + 1, by omega, fun K hK ↦ hpos.trans_le (hψ_mono hK)⟩
  refine ⟨hex_pos, fun hs_ap ↦ hψ_div ?_⟩; obtain ⟨k₀, _, hk₀_pos⟩ := hex_pos
  have hs_shift : Summable (fun j : ℕ ↦ 1 / ψ ((j + k₀ + 1) * b + a)) := by
    rw [show (fun j : ℕ ↦ 1 / ψ ((j + k₀ + 1) * b + a)) =
      fun j ↦ (fun m : ℕ ↦ 1 / ψ (m * b + a)) (j + (k₀ + 1)) by
        ext j; dsimp only; rw [Nat.add_assoc]]
    exact (_root_.summable_nat_add_iff (k₀ + 1)).mpr hs_ap
  let g : ℕ → ℝ := fun k ↦ 1 / ψ (k + (k₀ + 2) * b)
  let h : ℕ → ℝ := fun j ↦ 1 / ψ ((j + k₀ + 1) * b + a)
  have hg_nn : ∀ k, 0 ≤ g k := fun _ ↦ div_nonneg zero_le_one (hψ_nonneg _)
  have hstep : ∀ j r : ℕ, r < b → g (j * b + r) ≤ h j := fun j r hr ↦ by
    have hle_idx : (j + k₀ + 1) * b + a ≤ j * b + r + (k₀ + 2) * b := by
      have : (j + k₀ + 1) * b + b = j * b + (k₀ + 2) * b := by ring
      omega
    exact div_le_div_of_nonneg_left zero_le_one (hk₀_pos _ (by nlinarith)) (hψ_mono hle_idx)
  have hblock : ∀ M : ℕ, ∑ k ∈ Finset.range (M * b), g k ≤
      (b : ℝ) * ∑ j ∈ Finset.range M, h j := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
      refine add_le_add ih ((Finset.sum_le_sum fun r hr ↦
        hstep M r (Finset.mem_range.mp hr)).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hg_sum : Summable g := summable_of_sum_range_le hg_nn (c := (b : ℝ) * ∑' j : ℕ, h j)
    fun n ↦ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_mul_of_pos_right n hb)) fun _ _ _ ↦ hg_nn _).trans
      ((hblock n).trans (mul_le_mul_of_nonneg_left (hs_shift.sum_le_tsum (Finset.range n)
        fun _ _ ↦ div_nonneg zero_le_one (hψ_nonneg _)) (Nat.cast_nonneg b)))
  obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_add_of_le' (by nlinarith : 1 ≤ (k₀ + 2) * b)
  rw [show g = fun k ↦ (fun n ↦ 1 / ψ (n + 1)) (k + m₀) by ext k; dsimp only [g]; congr 2; omega]
    at hg_sum
  exact (_root_.summable_nat_add_iff m₀).mp hg_sum

private lemma lt_cast_iff_floor_add_one_le' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x < (n : ℝ) ↔ ⌊x⌋₊ + 1 ≤ n := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦ (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hle)⟩
  by_contra hnot; linarith [(Nat.cast_le.mpr (by omega : n ≤ ⌊x⌋₊)).trans (Nat.floor_le hx)]

private def goodIdx' (ψ : ℕ → ℝ) (K₀ b a K : ℕ) : Prop :=
  K₀ ≤ K ∧ K % b = a ∧ ψ K < (K : ℝ) ^ 2 / 8

private noncomputable def digitWindowSet' (ψ : ℕ → ℝ) (K : ℕ) : Set ℝ :=
  {x : ℝ | ⌊ψ K⌋₊ + 1 ≤ cfDigit x K ∧ cfDigit x K < K ^ 2}

private noncomputable def modDigitEvent' (ψ : ℕ → ℝ) (K₀ b a d c K : ℕ) : Set ℝ :=
  {x : ℝ | goodIdx' ψ K₀ b a K ∧ cfDenSeq (cfDigit x) (K - 1) % d = c} ∩ digitWindowSet' ψ K

private noncomputable def badPrefixSet' (K : ℕ) : Set ℝ :=
  ⋃ i ∈ Finset.Icc 1 (K - 1),
    {x : ℝ | (1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ) ≤ (cfDigit x i : ℝ)}

private lemma measurableSet_digitWindowSet_tail' (ψ : ℕ → ℝ) (K : ℕ) :
    MeasurableSet[tailSigmaAlgebra K] (digitWindowSet' ψ K) :=
  (MeasurableSet.of_discrete (s := {n : ℕ | ⌊ψ K⌋₊ + 1 ≤ n ∧ n < K ^ 2})).preimage
    (measurable_cfDigit_tailSigmaAlgebra' K)

private lemma measurableSet_modDigitEvent_digit' (ψ : ℕ → ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    (b a d c L : ℕ) :
    MeasurableSet[digitSigmaAlgebra L] (modDigitEvent' ψ K₀ b a d c L) := by
  classical
  by_cases hL : goodIdx' ψ K₀ b a L
  · simp only [modDigitEvent', hL, true_and]
    exact @MeasurableSet.inter ℝ (digitSigmaAlgebra L) _ _
      ((MeasurableSet.of_discrete (s := {q : ℕ | q % d = c})).preimage
        (measurable_cfDenSeq_digitSigmaAlgebra' (Nat.sub_le L 1)))
      ((MeasurableSet.of_discrete (s := {n : ℕ | ⌊ψ L⌋₊ + 1 ≤ n ∧ n < L ^ 2})).preimage
        (measurable_cfDigit_digitSigmaAlgebra (hK₀.trans hL.1) le_rfl))
  · simp only [modDigitEvent', hL, false_and, ofPred_false, empty_inter]
    exact @MeasurableSet.empty ℝ (digitSigmaAlgebra L)

private lemma measurableSet_badPrefixSet_digit' (K : ℕ) :
    MeasurableSet[digitSigmaAlgebra (K - 1)] (badPrefixSet' K) :=
  @Finset.measurableSet_biUnion _ _ (digitSigmaAlgebra (K - 1)) _ (Finset.Icc 1 (K - 1))
    fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact (MeasurableSet.of_discrete
        (s := {n : ℕ | (1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ) ≤ (n : ℝ)})).preimage
        (measurable_cfDigit_digitSigmaAlgebra hi.1 hi.2)

private lemma digitWindowSet_prob_bounds' {ψ : ℕ → ℝ} (hψ_nonneg : ∀ k, 0 ≤ ψ k)
    {K₀ b a K : ℕ} (hK₀_16 : 16 ≤ K₀) (hK : goodIdx' ψ K₀ b a K) :
    1 / (2 * ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ)) ≤
        (volume.restrict (Set.Ico (0 : ℝ) 1)).real (digitWindowSet' ψ K) ∧
      2 / ((K : ℝ) ^ 2) ≤ (volume.restrict (Set.Ico (0 : ℝ) 1)).real (digitWindowSet' ψ K) := by
  have hK16 : 16 ≤ K := hK₀_16.trans hK.1
  have hK1 : 1 ≤ K := by omega
  have hM1_le_K2_4 : ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 / 4 := by
    have hfl := Nat.floor_le (hψ_nonneg K)
    have hK_r : (16 : ℝ) ≤ K := by exact_mod_cast hK16
    have hψ_lt := hK.2.2; push_cast; nlinarith
  have hM1_le_K2 : ⌊ψ K⌋₊ + 1 ≤ K ^ 2 := by
    have hle_r : ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; linarith [sq_nonneg (K : ℝ)]
    exact Nat.cast_le.mp hle_r
  let S₁ : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | ⌊ψ K⌋₊ + 1 ≤ cfDigit x K}
  let S₂ : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | K ^ 2 ≤ cfDigit x K}
  have hS₁_fin : volume S₁ ≠ ⊤ :=
    ((measure_mono (fun _ hx ↦ hx.1 : S₁ ⊆ Set.Ico 0 1)).trans_lt measure_Ico_lt_top).ne
  have hS₂_meas : MeasurableSet S₂ := measurableSet_Ico.inter
    ((MeasurableSet.of_discrete (s := {n | K ^ 2 ≤ n})).preimage (measurable_cfDigit K))
  have hS₂_sub : S₂ ⊆ S₁ := fun _ ⟨hx, hge⟩ ↦ ⟨hx, hM1_le_K2.trans hge⟩
  have hE_meas : MeasurableSet (digitWindowSet' ψ K) :=
    (tailSigmaAlgebra_le K) _ (measurableSet_digitWindowSet_tail' ψ K)
  have hPE_eq : (volume.restrict (Set.Ico (0 : ℝ) 1)).real (digitWindowSet' ψ K) =
      volume.real S₁ - volume.real S₂ := by
    have hEIco : digitWindowSet' ψ K ∩ Set.Ico (0 : ℝ) 1 = S₁ \ S₂ := by
      ext x; simp only [digitWindowSet', S₁, S₂, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, hx⟩ ↦ ⟨⟨hx, h1⟩, fun ⟨_, h3⟩ ↦ by omega⟩,
        fun ⟨⟨hx, h1⟩, hn⟩ ↦ ⟨⟨h1, lt_of_not_ge fun h3 ↦ hn ⟨hx, h3⟩⟩, hx⟩⟩
    rw [measureReal_def, Measure.restrict_apply hE_meas, hEIco,
      measure_sdiff hS₂_sub hS₂_meas.nullMeasurableSet
        (ne_top_of_le_ne_top hS₁_fin (measure_mono hS₂_sub)),
      ENNReal.toReal_sub_of_le (measure_mono hS₂_sub) hS₁_fin,
      ← measureReal_def, ← measureReal_def]
  have hlo1 : 1 / ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ) ≤ volume.real S₁ := by
    have h := ENNReal.toReal_mono hS₁_fin (one_div_le_volume_cfDigit_ge hK1 (by omega))
    rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at h
  have hhi2 : volume.real S₂ ≤ 2 / ((K : ℝ) ^ 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (volume_cfDigit_ge_le_two_div hK1 (by nlinarith : 1 ≤ K ^ 2))
    rwa [ENNReal.toReal_ofReal (by positivity), Nat.cast_pow, ← measureReal_def] at h
  have h2_le : 2 / ((K : ℝ) ^ 2) ≤ 1 / (2 * ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hM1_ne : ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hhalf : 1 / ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ) = 2 * (1 / (2 * ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ))) := by
    field_simp [hM1_ne]
  exact ⟨by linarith, by linarith⟩

private lemma not_summable_digitWindowSet_prob' {ψ : ℕ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_nonneg : ∀ k, 0 ≤ ψ k) {b a K₀ : ℕ} [DecidablePred (goodIdx' ψ K₀ b a)]
    (hb : 1 ≤ b) (ha : a < b) (hK₀_16 : 16 ≤ K₀)
    (hns_ap : ¬ Summable (fun m : ℕ ↦ 1 / ψ (m * b + a))) :
    ¬ Summable (fun K : ℕ ↦ if goodIdx' ψ K₀ b a K then
      (volume.restrict (Set.Ico (0 : ℝ) 1)).real (digitWindowSet' ψ K) else 0) := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1); intro hsE
  have hs_sub : Summable (fun m : ℕ ↦
      if goodIdx' ψ K₀ b a (m * b + a) then P.real (digitWindowSet' ψ (m * b + a)) else 0) :=
    hsE.comp_injective fun _ _ h ↦ by nlinarith
  have hmod_all : ∀ m : ℕ, (m * b + a) % b = a := fun m ↦ by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  by_cases hbdd1 : ∀ m : ℕ, ψ (m * b + a) < 1
  · obtain ⟨M_z, hM_z⟩ := Metric.tendsto_atTop.mp hs_sub.tendsto_atTop_zero (1 / 8) (by norm_num)
    let m_t : ℕ := max M_z K₀
    have hm_ge : K₀ ≤ m_t * b + a :=
      (le_max_right M_z K₀).trans ((Nat.le_mul_of_pos_right _ hb).trans (Nat.le_add_right _ _))
    have hK_r : (16 : ℝ) ≤ (m_t * b + a : ℕ) := by exact_mod_cast hK₀_16.trans hm_ge
    have hgood : goodIdx' ψ K₀ b a (m_t * b + a) :=
      ⟨hm_ge, hmod_all m_t, (hbdd1 m_t).trans (by nlinarith)⟩
    have hlo := (digitWindowSet_prob_bounds' hψ_nonneg hK₀_16 hgood).1
    rw [Nat.floor_eq_zero.mpr (hbdd1 m_t), zero_add, Nat.cast_one, mul_one] at hlo
    have hlt := hM_z m_t (le_max_left M_z K₀)
    simp only [hgood, ↓reduceIte, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
    linarith
  · push Not at hbdd1; obtain ⟨m₁, hm₁⟩ := hbdd1
    have hsq_sum : Summable (fun m : ℕ ↦ 8 / ((m : ℝ) ^ 2)) := by
      simpa only [div_eq_mul_inv, one_div] using
        (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 8
    refine hns_ap (Summable.of_norm_bounded_eventually ((hs_sub.mul_left 4).add hsq_sum) ?_)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (max (max m₁ K₀) 1)] with m hm
    have hm_m₁ : m₁ ≤ m := (le_max_left m₁ K₀).trans ((le_max_left _ 1).trans hm)
    have hm_K₀ : K₀ ≤ m := (le_max_right m₁ K₀).trans ((le_max_left _ 1).trans hm)
    have hm_1 : 1 ≤ m := (le_max_right _ 1).trans hm
    have hψ_ge1 : 1 ≤ ψ (m * b + a) := hm₁.trans (hψ_mono (by nlinarith : m₁ * b + a ≤ m * b + a))
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one (by linarith))]
    have hK_ge : K₀ ≤ m * b + a :=
      hm_K₀.trans ((Nat.le_mul_of_pos_right m hb).trans (Nat.le_add_right _ _))
    by_cases hlt8 : ψ (m * b + a) < ((m * b + a : ℕ) : ℝ) ^ 2 / 8
    · have hgood : goodIdx' ψ K₀ b a (m * b + a) := ⟨hK_ge, hmod_all m, hlt8⟩
      simp only [hgood, ↓reduceIte]
      have hlo := (digitWindowSet_prob_bounds' hψ_nonneg hK₀_16 hgood).1
      have hM1_le : ((⌊ψ (m * b + a)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * ψ (m * b + a) := by
        have hfl := Nat.floor_le (hψ_nonneg (m * b + a)); push_cast; linarith
      have h1 : 1 / (4 * ψ (m * b + a)) ≤ 1 / (2 * ((⌊ψ (m * b + a)⌋₊ + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have h4 : 1 / ψ (m * b + a) = 4 * (1 / (4 * ψ (m * b + a))) := by
        field_simp [(by linarith : ψ (m * b + a) ≠ 0)]
      linarith [show 0 ≤ 8 / ((m : ℝ) ^ 2) by positivity]
    · push Not at hlt8
      have hm_le_K : (m : ℝ) ≤ (m * b + a : ℕ) := by exact_mod_cast (by nlinarith : m ≤ m * b + a)
      have hm2_le : (m : ℝ) ^ 2 / 8 ≤ ψ (m * b + a) := by
        linarith [pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_K 2]
      have h1 : 1 / ψ (m * b + a) ≤ 8 / ((m : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
      have hnn_E : 0 ≤ 4 *
          (if goodIdx' ψ K₀ b a (m * b + a)
            then P.real (digitWindowSet' ψ (m * b + a)) else 0) := by
        split_ifs <;> positivity
      linarith

private lemma digitSigmaAlgebra_inter_digitWindow_le (ψ : ℕ → ℝ) {K : ℕ} (hK1 : 1 ≤ K)
    {S : Set ℝ} (hS : MeasurableSet[digitSigmaAlgebra (K - 1)] S) :
    let P := volume.restrict (Set.Ico (0 : ℝ) 1)
    P.real (S ∩ digitWindowSet' ψ K) ≤
      52 * gaussMeasure.real S * P.real (digitWindowSet' ψ K) := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  let B1 : Set ℝ := {y : ℝ | ⌊ψ K⌋₊ + 1 ≤ cfDigit y 1 ∧ cfDigit y 1 < K ^ 2}
  have hB1_meas : MeasurableSet B1 :=
    (MeasurableSet.of_discrete (s := {n : ℕ | ⌊ψ K⌋₊ + 1 ≤ n ∧ n < K ^ 2})).preimage
      (measurable_cfDigit 1)
  have hE_pre : digitWindowSet' ψ K = gaussMap^[(K - 1) + 0] ⁻¹' B1 := by
    ext x
    have hdig : cfDigit x K = cfDigit (gaussMap^[K - 1] x) 1 := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, cfDigit_succ]
      simp [cfDigit_succ]
    simp only [digitWindowSet', B1, Nat.add_zero, mem_preimage, mem_ofPred_eq, hdig]
  have hpsi := abs_gaussMeasure_real_digitSigmaAlgebra_inter_preimage_sub_le (K - 1) 0 hS hB1_meas
  rw [← hE_pre, pow_zero, mul_one, show gaussMeasure.real B1 =
    gaussMeasure.real (digitWindowSet' ψ K) by
      rw [hE_pre, Nat.add_zero, measureReal_def, measureReal_def,
        (measurePreserving_gaussMap.iterate (K - 1)).measure_preimage hB1_meas.nullMeasurableSet]]
    at hpsi
  have hG_inter : gaussMeasure.real (S ∩ digitWindowSet' ψ K) ≤
      13 * gaussMeasure.real S * gaussMeasure.real (digitWindowSet' ψ K) := by
    linarith [(abs_le.mp hpsi).2]
  have hS_m : MeasurableSet S := (digitSigmaAlgebra_le (K - 1)) _ hS
  have hE_m : MeasurableSet (digitWindowSet' ψ K) :=
    (tailSigmaAlgebra_le K) _ (measurableSet_digitWindowSet_tail' ψ K)
  calc P.real (S ∩ digitWindowSet' ψ K)
      ≤ 2 * (13 * gaussMeasure.real S * gaussMeasure.real (digitWindowSet' ψ K)) :=
        ((restrict_Ico_gaussMeasure_bounds' (hS_m.inter hE_m)).1).trans
          (mul_le_mul_of_nonneg_left hG_inter zero_le_two)
    _ ≤ 2 * (13 * gaussMeasure.real S * (2 * P.real (digitWindowSet' ψ K))) := by
        have hGE := (restrict_Ico_gaussMeasure_bounds' hE_m).2
        have hGn : 0 ≤ gaussMeasure.real S := measureReal_nonneg
        gcongr
    _ = 52 * gaussMeasure.real S * P.real (digitWindowSet' ψ K) := by ring

private lemma badPrefix_gaussMeasure_le {K : ℕ} (hK16 : 16 ≤ K) :
    gaussMeasure.real (badPrefixSet' K) ≤ 8 / Real.log (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := by positivity
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  let t : ℝ := (1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hstep : ∀ i ∈ Finset.Icc 1 (K - 1), gaussMeasure.real {x : ℝ | t ≤ (cfDigit x i : ℝ)} ≤
      8 / ((K : ℝ) * Real.log (K : ℝ)) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    rw [← gaussMeasure_real_inter_Ico'', show {x : ℝ | t ≤ (cfDigit x i : ℝ)} ∩ Set.Ico 0 1 =
      {x ∈ Set.Ico (0 : ℝ) 1 | t ≤ (cfDigit x i : ℝ)} by ext x; simp [and_comm]]
    refine (gaussMeasure_real_cfDigit_ge_le_four hi.1 ht_pos).trans_eq ?_
    change 4 / ((1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ)) = 8 / ((K : ℝ) * Real.log (K : ℝ))
    field_simp [hK_pos.ne', hlogK_pos.ne']; ring
  calc gaussMeasure.real (badPrefixSet' K)
      ≤ ∑ _i ∈ Finset.Icc 1 (K - 1), (8 / ((K : ℝ) * Real.log (K : ℝ))) :=
        (measureReal_biUnion_finset_le (Finset.Icc 1 (K - 1)) _).trans (Finset.sum_le_sum hstep)
    _ = ((K - 1 : ℕ) : ℝ) * (8 / ((K : ℝ) * Real.log (K : ℝ))) := by
        rw [Finset.sum_const, Nat.card_Icc, show K - 1 + 1 - 1 = K - 1 by omega, nsmul_eq_mul]
    _ ≤ (K : ℝ) * (8 / ((K : ℝ) * Real.log (K : ℝ))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le K 1)) (by positivity)
    _ = 8 / Real.log (K : ℝ) := by field_simp [hK_pos.ne', hlogK_pos.ne']

private lemma one_div_sq_le_kestenWeight {d : ℕ} (hd : 2 ≤ d) (c : ℕ) :
    1 / ((d : ℝ) ^ 2) ≤ (admissibleModFiberCard d c : ℝ) / (admissibleModPairCard d : ℝ) := by
  have h1 : (1 : ℝ) ≤ (admissibleModFiberCard d c : ℝ) := by
    exact_mod_cast one_le_admissibleModFiberCard hd c
  have hk_pos : (0 : ℝ) < (admissibleModPairCard d : ℝ) :=
    Nat.cast_pos.mpr (by linarith [add_one_le_admissibleModPairCard hd])
  have hk_le : (admissibleModPairCard d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hnat : admissibleModPairCard d ≤ d ^ 2 := by
      rw [← sum_admissibleModFiberCard_eq d]
      calc ∑ u ∈ Finset.range d, admissibleModFiberCard d u
          ≤ ∑ _u ∈ Finset.range d, d := Finset.sum_le_sum fun u _ ↦ admissibleModFiberCard_le d u
        _ = d * d := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ = d ^ 2 := (sq d).symm
    exact_mod_cast hnat
  calc 1 / ((d : ℝ) ^ 2)
      ≤ 1 / (admissibleModPairCard d : ℝ) := one_div_le_one_div_of_le hk_pos hk_le
    _ ≤ (admissibleModFiberCard d c : ℝ) / (admissibleModPairCard d : ℝ) :=
        div_le_div_of_nonneg_right h1 hk_pos.le

private lemma ae_restrict_Ico_infinite_mod_avoidBad_aux {ψ : ℕ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_nonneg : ∀ k, 0 ≤ ψ k) (hψ_div : ¬ Summable (fun k ↦ 1 / ψ (k + 1))) {b d : ℕ}
    (hb : 1 ≤ b) (hd : 2 ≤ d) {a c : ℕ} (ha : a < b) (hc : c < d)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {Bad : ℕ → Set ℝ} (hBad_meas : ∀ K, MeasurableSet[digitSigmaAlgebra (K - 1)] (Bad K))
    (hBad_small : ∃ K_bad : ℕ, ∀ K ≥ K_bad,
      gaussMeasure.real (Bad K) ≤ η / (208 * (d : ℝ) ^ 2)) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      (1 - η) ^ 2 ≤ (volume.restrict (Set.Ico (0 : ℝ) 1)).real S ∧
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), α ∈ S →
        {K : ℕ | 1 ≤ K ∧ K % b = a ∧ convDen α (K - 1) % d = c ∧
          ψ K < (cfPartQuotNat α K : ℝ) ∧ cfPartQuotNat α K < K ^ 2 ∧
          ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
            2 * (K : ℝ) * Real.log (K : ℝ) ∧ α ∉ Bad K}.Infinite := by
  classical
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_restrict_Ico'
  obtain ⟨⟨k_pos, _, _⟩, hns_ap⟩ :=
    not_summable_arithProg_of_monotone' hψ_mono hψ_nonneg hψ_div hb ha
  obtain ⟨C_K, hC_K, θ, hθ, hmix⟩ := exists_abs_measureReal_convDen_mod_sub_le hd
  let w_dc : ℝ := (admissibleModFiberCard d c : ℝ) / (admissibleModPairCard d : ℝ)
  have hw_lo : 1 / ((d : ℝ) ^ 2) ≤ w_dc := one_div_sq_le_kestenWeight hd c
  have hw_pos : 0 < w_dc := div_pos (Nat.cast_pos.mpr (one_le_admissibleModFiberCard hd c))
    (Nat.cast_pos.mpr (by linarith [add_one_le_admissibleModPairCard hd]))
  have hexp_decay : Tendsto (fun K : ℕ ↦ (d : ℝ) * C_K * (K : ℝ) ^ 2 * θ ^ (K - 1))
      atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 2 ((one_lt_inv₀ hθ.1).mpr hθ.2)
    have hrew : (fun K : ℕ ↦ ((d : ℝ) * C_K / θ) * ((K : ℝ) ^ 2 / (θ⁻¹) ^ K)) =ᶠ[atTop]
        fun K : ℕ ↦ (d : ℝ) * C_K * (K : ℝ) ^ 2 * θ ^ (K - 1) := by
      filter_upwards [eventually_ge_atTop 1] with K hK1
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hK1
      rw [Nat.add_sub_cancel, inv_pow, div_inv_eq_mul, pow_succ]; field_simp [hθ.1.ne']; ring
    simpa only [mul_zero] using (h0.const_mul ((d : ℝ) * C_K / θ)).congr' hrew
  obtain ⟨K₁_raw, hK₁_raw⟩ := Metric.tendsto_atTop.mp hexp_decay w_dc hw_pos
  obtain ⟨K₂_raw, hK₂_raw⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (1664 / (η * w_dc)))
  obtain ⟨K_bad, hK_bad⟩ := hBad_small
  let K₀ : ℕ := max (max (max (max k_pos 16) K₁_raw) K₂_raw) K_bad
  have hK₀_16 : 16 ≤ K₀ := (le_max_right k_pos 16).trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hK₀_K₁ : K₁_raw ≤ K₀ :=
    (le_max_right _ K₁_raw).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK₀_K₂ : K₂_raw ≤ K₀ := (le_max_right _ K₂_raw).trans (le_max_left _ _)
  have hK₀_bad : K_bad ≤ K₀ := le_max_right _ K_bad
  let A : ℕ → Set ℝ := modDigitEvent' ψ K₀ b a d c
  let A'' : ℕ → Set ℝ := fun K ↦ A K \ (badPrefixSet' K ∪ Bad K)
  have hA_borel : ∀ K, MeasurableSet (A K) := fun K ↦
    (digitSigmaAlgebra_le K) _ (measurableSet_modDigitEvent_digit' ψ K₀ (by omega) b a d c K)
  have hBadP_borel : ∀ K, MeasurableSet (badPrefixSet' K) := fun K ↦
    (digitSigmaAlgebra_le (K - 1)) _ (measurableSet_badPrefixSet_digit' K)
  have hBad_borel : ∀ K, MeasurableSet (Bad K) := fun K ↦
    (digitSigmaAlgebra_le (K - 1)) _ (hBad_meas K)
  have hA''_borel : ∀ K, MeasurableSet (A'' K) := fun K ↦
    (hA_borel K).diff ((hBadP_borel K).union (hBad_borel K))
  have hF_inter_A_eq : ∀ (F : Set ℝ) (K : ℕ), goodIdx' ψ K₀ b a K → P.real (F ∩ A K) =
      P.real (F ∩ {x : ℝ | convDen x (K - 1) % d = c % d} ∩ digitWindowSet' ψ K) :=
    fun F K hK ↦ by
      have hset : (F ∩ A K) ∩ Set.Ico 0 1 =
          (F ∩ {x : ℝ | convDen x (K - 1) % d = c % d} ∩ digitWindowSet' ψ K) ∩ Set.Ico 0 1 := by
        ext x; simp only [A, modDigitEvent', hK, true_and, mem_inter_iff, mem_ofPred_eq]
        refine ⟨fun ⟨⟨hxF, hq, hxE⟩, hx01⟩ ↦ ⟨⟨⟨hxF, ?_⟩, hxE⟩, hx01⟩,
          fun ⟨⟨⟨hxF, hq⟩, hxE⟩, hx01⟩ ↦ ⟨⟨hxF, ?_, hxE⟩, hx01⟩⟩
        · rwa [← cfDenSeq_cfDigit_eq_convDen_of_mem_Ico' hx01, Nat.mod_eq_of_lt hc]
        · rwa [cfDenSeq_cfDigit_eq_convDen_of_mem_Ico' hx01, ← Nat.mod_eq_of_lt hc]
      rw [measureReal_def, measureReal_def, Measure.restrict_apply' measurableSet_Ico,
        Measure.restrict_apply' measurableSet_Ico, hset]
  have hA_single : ∀ K : ℕ, goodIdx' ψ K₀ b a K →
      |P.real (A K) - w_dc * P.real (digitWindowSet' ψ K)| ≤ (d : ℝ) * C_K * θ ^ (K - 1) := by
    intro K hK; have hK16 : 16 ≤ K := hK₀_16.trans hK.1
    have hEK : MeasurableSet[tailSigmaAlgebra (0 + (K - 1) + 1)] (digitWindowSet' ψ K) := by
      rw [show 0 + (K - 1) + 1 = K by omega]; exact measurableSet_digitWindowSet_tail' ψ K
    have hm := hmix 0 (K - 1) (MeasurableSet.univ : MeasurableSet[digitSigmaAlgebra 0] univ) hEK c
    have heq := hF_inter_A_eq univ K hK; rw [univ_inter] at heq
    simpa only [zero_add, heq, probReal_univ, mul_one, mul_assoc] using hm
  have hEA_le : ∀ K : ℕ, goodIdx' ψ K₀ b a K →
      P.real (digitWindowSet' ψ K) ≤ (2 / w_dc) * P.real (A K) := fun K hK ↦ by
    have hd_lt := hK₁_raw K (hK₀_K₁.trans hK.1)
    have hnn : 0 ≤ (d : ℝ) * C_K * (K : ℝ) ^ 2 * θ ^ (K - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hC_K.le) (sq_nonneg _))
        (pow_nonneg hθ.1.le _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd_lt
    have herr_le : (d : ℝ) * C_K * θ ^ (K - 1) ≤ (w_dc / 2) * (2 / ((K : ℝ) ^ 2)) := by
      have hK16 : 16 ≤ K := hK₀_16.trans hK.1
      rw [show (w_dc / 2) * (2 / ((K : ℝ) ^ 2)) = w_dc / ((K : ℝ) ^ 2) by ring,
        le_div_iff₀ (by positivity)]; linarith
    have herr_E := herr_le.trans (mul_le_mul_of_nonneg_left
      (digitWindowSet_prob_bounds' hψ_nonneg hK₀_16 hK).2 (by positivity))
    have hge : (w_dc / 2) * P.real (digitWindowSet' ψ K) ≤ P.real (A K) := by
      linarith [(abs_le.mp (hA_single K hK)).1]
    calc P.real (digitWindowSet' ψ K)
        = (2 / w_dc) * ((w_dc / 2) * P.real (digitWindowSet' ψ K)) := by field_simp [hw_pos.ne']
      _ ≤ (2 / w_dc) * P.real (A K) := mul_le_mul_of_nonneg_left hge (by positivity)
  have hA_pair : ∀ L K : ℕ, L < K → P.real (A K ∩ A L) ≤
      P.real (A K) * P.real (A L) + 2 * (d : ℝ) * C_K * θ ^ (K - 1 - L) * P.real (A L) := by
    intro L K hLK; by_cases hK : goodIdx' ψ K₀ b a K
    · by_cases hL : goodIdx' ψ K₀ b a L
      · have hEK : MeasurableSet[tailSigmaAlgebra (L + (K - 1 - L) + 1)]
            (digitWindowSet' ψ K) := by
          rw [show L + (K - 1 - L) + 1 = K by omega]; exact measurableSet_digitWindowSet_tail' ψ K
        have hm := hmix L (K - 1 - L)
          (measurableSet_modDigitEvent_digit' ψ K₀ (by omega) b a d c L) hEK c
        rw [show L + (K - 1 - L) = K - 1 by omega] at hm
        rw [Set.inter_comm (A K) (A L), hF_inter_A_eq (A L) K hK]
        have h1 := (abs_le.mp hm).2
        have hpow : θ ^ (K - 1) ≤ θ ^ (K - 1 - L) :=
          pow_le_pow_of_le_one hθ.1.le hθ.2.le (Nat.sub_le (K - 1) L)
        have hdC_nn : 0 ≤ (d : ℝ) * C_K := mul_nonneg (Nat.cast_nonneg d) hC_K.le
        have h2 : w_dc * P.real (digitWindowSet' ψ K) ≤
            P.real (A K) + (d : ℝ) * C_K * θ ^ (K - 1 - L) := by
          linarith [(abs_le.mp (hA_single K hK)).1, mul_le_mul_of_nonneg_left hpow hdC_nn]
        have h3 := mul_le_mul_of_nonneg_left h2 (measureReal_nonneg (μ := P) (s := A L))
        linarith
      · simp [A, modDigitEvent', hL]
    · have hnn : 0 ≤ 2 * (d : ℝ) * C_K * θ ^ (K - 1 - L) * P.real (A L) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) hC_K.le)
          (pow_nonneg hθ.1.le _)) measureReal_nonneg
      simpa [A, modDigitEvent', hK] using hnn
  have hA''_ge : ∀ K : ℕ, (1 - η) * P.real (A K) ≤ P.real (A'' K) := fun K ↦ by
    by_cases hK : goodIdx' ψ K₀ b a K
    · have hK16 : 16 ≤ K := hK₀_16.trans hK.1
      have hK1 : 1 ≤ K := by omega
      have hlog_ge : 1664 / (η * w_dc) ≤ Real.log (K : ℝ) := hK₂_raw K (hK₀_K₂.trans hK.1)
      have hlog_pos : 0 < Real.log (K : ℝ) := lt_of_lt_of_le (by positivity) hlog_ge
      have hG_P : gaussMeasure.real (badPrefixSet' K) ≤ 8 / Real.log (K : ℝ) :=
        badPrefix_gaussMeasure_le hK16
      have hG_B : gaussMeasure.real (Bad K) ≤ (η / 2) * w_dc / 104 := by
        refine (hK_bad K (hK₀_bad.trans hK.1)).trans ?_
        calc η / (208 * (d : ℝ) ^ 2) = (η / 2) * (1 / ((d : ℝ) ^ 2)) / 104 := by ring
          _ ≤ (η / 2) * w_dc / 104 := by gcongr
      have hAP_le : P.real (A K ∩ badPrefixSet' K) ≤ (η / 2) * P.real (A K) := by
        have hsub : A K ∩ badPrefixSet' K ⊆ badPrefixSet' K ∩ digitWindowSet' ψ K :=
          fun _ ⟨hxA, hxB⟩ ↦ ⟨hxB, hxA.2⟩
        have h1 := (measureReal_mono hsub).trans
          (digitSigmaAlgebra_inter_digitWindow_le ψ hK1 (measurableSet_badPrefixSet_digit' K))
        have hcoef : 52 * (8 / Real.log (K : ℝ)) * (2 / w_dc) ≤ η / 2 := by
          have hmul : 1664 ≤ Real.log (K : ℝ) * (η * w_dc) :=
            (div_le_iff₀ (by positivity)).mp hlog_ge
          rw [show 52 * (8 / Real.log (K : ℝ)) * (2 / w_dc) =
              832 / (Real.log (K : ℝ) * w_dc) by ring, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        calc P.real (A K ∩ badPrefixSet' K)
            ≤ 52 * gaussMeasure.real (badPrefixSet' K) * P.real (digitWindowSet' ψ K) := h1
          _ ≤ 52 * (8 / Real.log (K : ℝ)) * ((2 / w_dc) * P.real (A K)) := by
              have hEA := hEA_le K hK
              gcongr
          _ = (52 * (8 / Real.log (K : ℝ)) * (2 / w_dc)) * P.real (A K) := by ring
          _ ≤ (η / 2) * P.real (A K) := mul_le_mul_of_nonneg_right hcoef measureReal_nonneg
      have hAB_le : P.real (A K ∩ Bad K) ≤ (η / 2) * P.real (A K) := by
        have hsub : A K ∩ Bad K ⊆ Bad K ∩ digitWindowSet' ψ K :=
          fun _ ⟨hxA, hxB⟩ ↦ ⟨hxB, hxA.2⟩
        have h1 := (measureReal_mono hsub).trans
          (digitSigmaAlgebra_inter_digitWindow_le ψ hK1 (hBad_meas K))
        have hcoef : 52 * ((η / 2) * w_dc / 104) * (2 / w_dc) = η / 2 := by
          field_simp [hw_pos.ne']; ring
        calc P.real (A K ∩ Bad K)
            ≤ 52 * gaussMeasure.real (Bad K) * P.real (digitWindowSet' ψ K) := h1
          _ ≤ 52 * ((η / 2) * w_dc / 104) * ((2 / w_dc) * P.real (A K)) := by
              have hEA := hEA_le K hK
              gcongr
          _ = (52 * ((η / 2) * w_dc / 104) * (2 / w_dc)) * P.real (A K) := by ring
          _ = (η / 2) * P.real (A K) := by rw [hcoef]
      have hsub_tot : A K ∩ (badPrefixSet' K ∪ Bad K) ⊆ A K := inter_subset_left
      have hm_tot : MeasurableSet (A K ∩ (badPrefixSet' K ∪ Bad K)) :=
        (hA_borel K).inter ((hBadP_borel K).union (hBad_borel K))
      have hdiff_eq : P.real (A'' K) = P.real (A K) - P.real (A K ∩ (badPrefixSet' K ∪ Bad K)) := by
        rw [show A'' K = A K \ (A K ∩ (badPrefixSet' K ∪ Bad K)) by
            ext x; simp only [A'', Set.mem_sdiff, mem_inter_iff]; tauto,
          measureReal_def, measure_sdiff hsub_tot hm_tot.nullMeasurableSet (measure_ne_top P _),
          ENNReal.toReal_sub_of_le (measure_mono hsub_tot) (measure_ne_top P _),
          ← measureReal_def, ← measureReal_def]
      have hunion_le : P.real (A K ∩ (badPrefixSet' K ∪ Bad K)) ≤ η * P.real (A K) := by
        rw [inter_union_distrib_left]
        exact (measureReal_union_le _ _).trans (by linarith)
      linarith
    · simp [A, A'', modDigitEvent', hK]
  have hE_ns := not_summable_digitWindowSet_prob' hψ_mono hψ_nonneg hb ha hK₀_16 hns_ap
  have hA_ns : ¬ Summable (fun K ↦ P.real (A K)) := fun hsA ↦
    hE_ns (Summable.of_nonneg_of_le
      (fun _ ↦ by split_ifs; exacts [measureReal_nonneg, le_rfl])
      (fun K ↦ by
        split_ifs with hK
        · exact hEA_le K hK
        · exact mul_nonneg (by positivity) measureReal_nonneg)
      (hsA.mul_left (2 / w_dc)))
  have hA''_ns : ¬ Summable (fun K ↦ P.real (A'' K)) := fun hsA'' ↦
    hA_ns (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun K ↦ by
        have hge := hA''_ge K
        have hhalf : (1 / 2 : ℝ) * P.real (A K) ≤ P.real (A'' K) :=
          (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg).trans hge
        linarith)
      (hsA''.mul_left 2))
  let S_A : ℕ → ℝ := fun N ↦ ∑ K ∈ Finset.Icc 1 N, P.real (A K)
  let S_A'' : ℕ → ℝ := fun N ↦ ∑ K ∈ Finset.Icc 1 N, P.real (A'' K)
  let D_A'' : ℕ → ℝ := fun N ↦ ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N, P.real (A'' K ∩ A'' L)
  have hSA_atTop := tendsto_sum_Icc_one_atTop_of_not_summable' (fun _ ↦ measureReal_nonneg) hA_ns
  let C_pair : ℝ := 2 * (d : ℝ) * C_K
  let C_tot : ℝ := 1 + 2 * C_pair / (1 - θ)
  have hC_pair_nn : 0 ≤ C_pair := by positivity
  have hC_tot_pos : 0 < C_tot := by have : 0 < 1 - θ := sub_pos.mpr hθ.2; positivity
  have hDA''_bound : ∀ N : ℕ, D_A'' N ≤ S_A N ^ 2 + C_tot * S_A N := fun N ↦ by
    have hgeom_sum : ∀ L ∈ Finset.Icc 1 N,
        ∑ K ∈ Finset.Icc 1 N, (if L < K then θ ^ (K - 1 - L) else 0) ≤ 1 / (1 - θ) := fun L _ ↦ by
      have hsub : Finset.Icc 1 N ⊆ Finset.range (L + 1 + N) := fun K hK ↦
        Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hK).2; omega)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
        split_ifs; exacts [pow_nonneg hθ.1.le _, le_rfl]).trans ?_
      rw [Finset.sum_range_add, Finset.sum_eq_zero fun K hK ↦ by
        rw [Finset.mem_range] at hK; simp [show ¬ L < K by omega], zero_add, one_div]
      have hgs := hasSum_geometric_of_lt_one hθ.1.le hθ.2
      have heq : ∑ x ∈ Finset.range N, (if L < L + 1 + x then θ ^ (L + 1 + x - 1 - L) else 0) =
          ∑ x ∈ Finset.range N, θ ^ x := Finset.sum_congr rfl fun x _ ↦ by
        simp [show L < L + 1 + x by omega]
      exact heq.le.trans ((hgs.summable.sum_le_tsum (Finset.range N) fun _ _ ↦
        pow_nonneg hθ.1.le _).trans_eq hgs.tsum_eq)
    have hpt : ∀ K L : ℕ, P.real (A'' K ∩ A'' L) ≤
        P.real (A K) * P.real (A L) + (if K = L then P.real (A K) else 0) +
          (if L < K then C_pair * θ ^ (K - 1 - L) * P.real (A L) else 0) +
          (if K < L then C_pair * θ ^ (L - 1 - K) * P.real (A K) else 0) := fun K L ↦ by
      have hsub : P.real (A'' K ∩ A'' L) ≤ P.real (A K ∩ A L) :=
        measureReal_mono (inter_subset_inter sdiff_subset sdiff_subset) (measure_ne_top P _)
      rcases lt_trichotomy K L with hKL | rfl | hLK
      · simp only [hKL.ne, not_lt.mpr hKL.le, hKL, ↓reduceIte, add_zero]
        have hp := hA_pair K L hKL
        rw [Set.inter_comm, mul_comm (P.real (A L))] at hp; exact hsub.trans hp
      · simp only [lt_irrefl, ↓reduceIte, add_zero, Set.inter_self] at hsub ⊢
        exact hsub.trans (le_add_of_nonneg_left (mul_self_nonneg _))
      · simp only [hLK.ne', hLK, not_lt.mpr hLK.le, ↓reduceIte, add_zero]
        exact hsub.trans (hA_pair L K hLK)
    have hsum1 : ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N,
        P.real (A K) * P.real (A L) = S_A N ^ 2 := by rw [sq, Finset.sum_mul_sum]
    have hsum2 : ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N,
        (if K = L then P.real (A K) else 0) ≤ S_A N :=
      Finset.sum_le_sum fun K hK ↦ by rw [Finset.sum_ite_eq]; simp [hK]
    have hsum3 : ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N,
        (if L < K then C_pair * θ ^ (K - 1 - L) * P.real (A L) else 0) ≤
        (C_pair / (1 - θ)) * S_A N := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum (g := fun L ↦ (C_pair * P.real (A L)) * (1 / (1 - θ)))
        fun L hL ↦ ?_).trans_eq ?_
      · rw [show ∑ K ∈ Finset.Icc 1 N, (if L < K then C_pair * θ ^ (K - 1 - L) * P.real (A L)
            else 0) = (C_pair * P.real (A L)) * ∑ K ∈ Finset.Icc 1 N,
            (if L < K then θ ^ (K - 1 - L) else 0) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
        exact mul_le_mul_of_nonneg_left (hgeom_sum L hL) (mul_nonneg hC_pair_nn measureReal_nonneg)
      · dsimp only [S_A]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum4 : ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N,
        (if K < L then C_pair * θ ^ (L - 1 - K) * P.real (A K) else 0) ≤
        (C_pair / (1 - θ)) * S_A N := by rw [Finset.sum_comm]; exact hsum3
    have hle := Finset.sum_le_sum (s := Finset.Icc 1 N) fun K _ ↦
      Finset.sum_le_sum (s := Finset.Icc 1 N) fun L _ ↦ hpt K L
    simp only [Finset.sum_add_distrib] at hle
    calc D_A'' N ≤ S_A N ^ 2 + S_A N + (C_pair / (1 - θ)) * S_A N +
            (C_pair / (1 - θ)) * S_A N := by linarith
      _ = S_A N ^ 2 + C_tot * S_A N := by dsimp only [C_tot]; ring
  have hlimsup_ge : (1 - η) ^ 2 ≤ Filter.limsup (fun N : ℕ ↦ S_A'' N ^ 2 / D_A'' N) atTop := by
    let lo : ℕ → ℝ := fun N ↦ (1 - η) ^ 2 / (1 + C_tot / S_A N)
    have hlo_tend : Tendsto lo atTop (𝓝 ((1 - η) ^ 2)) := by
      have hden : Tendsto (fun N : ℕ ↦ 1 + C_tot / S_A N) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hSA_atTop)
      have hdiv : Tendsto lo atTop (𝓝 ((1 - η) ^ 2 / (1 + 0))) :=
        (tendsto_const_nhds (x := (1 - η) ^ 2)).div hden (by norm_num)
      simpa only [add_zero, div_one] using hdiv
    have hev_lo : ∀ᶠ N : ℕ in atTop, lo N ≤ S_A'' N ^ 2 / D_A'' N := by
      filter_upwards [hSA_atTop.eventually_gt_atTop 0] with N hSA_pos
      have hS''_ge : (1 - η) * S_A N ≤ S_A'' N := by
        dsimp only [S_A, S_A'']; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun K _ ↦ hA''_ge K
      have hSA''_pos : 0 < S_A'' N := lt_of_lt_of_le (mul_pos (by linarith) hSA_pos) hS''_ge
      have hDA''_pos : 0 < D_A'' N := lt_of_lt_of_le hSA''_pos (Finset.sum_le_sum fun K hK ↦ by
        simpa only [Set.inter_self] using Finset.single_le_sum
          (f := fun L ↦ P.real (A'' K ∩ A'' L)) (fun _ _ ↦ measureReal_nonneg) hK)
      have hden_eq : S_A N ^ 2 * (1 + C_tot / S_A N) = S_A N ^ 2 + C_tot * S_A N := by
        have hSA_ne : S_A N ≠ 0 := hSA_pos.ne'
        calc S_A N ^ 2 * (1 + C_tot / S_A N) = S_A N ^ 2 + (C_tot / S_A N * S_A N) * S_A N := by
              ring
          _ = S_A N ^ 2 + C_tot * S_A N := by rw [div_mul_cancel₀ C_tot hSA_ne]
      have hnum_le : ((1 - η) * S_A N) ^ 2 ≤ S_A'' N ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hSA_pos.le) hS''_ge 2
      have hlo_eq : lo N = ((1 - η) * S_A N) ^ 2 / (S_A N ^ 2 + C_tot * S_A N) := by
        dsimp only [lo]
        rw [← hden_eq, mul_comm (S_A N ^ 2),
          show ((1 - η) * S_A N) ^ 2 = (1 - η) ^ 2 * S_A N ^ 2 by ring,
          mul_div_mul_right _ _ (pow_ne_zero 2 hSA_pos.ne')]
      calc lo N = ((1 - η) * S_A N) ^ 2 / (S_A N ^ 2 + C_tot * S_A N) := hlo_eq
        _ ≤ S_A'' N ^ 2 / (S_A N ^ 2 + C_tot * S_A N) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ S_A'' N ^ 2 / D_A'' N :=
            div_le_div_of_nonneg_left (sq_nonneg _) hDA''_pos (hDA''_bound N)
    have hr_bdd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ ↦ S_A'' N ^ 2 / D_A'' N) :=
      isBoundedUnder_of ⟨1, fun N ↦ by
        by_cases hpos : 0 < S_A'' N
        · exact (div_le_measureReal_biUnion_of_sum_pos P (Finset.Icc 1 N) A''
            (fun K _ ↦ hA''_borel K) hpos).trans
            ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
        · have h0 : S_A'' N = 0 := le_antisymm (not_lt.mp hpos)
            (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
          simp [h0]⟩
    have hr_cobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun N : ℕ ↦ S_A'' N ^ 2 / D_A'' N) :=
      isCoboundedUnder_ge_of_le atTop fun N ↦ by
        by_cases hpos : 0 < S_A'' N
        · exact (div_le_measureReal_biUnion_of_sum_pos P (Finset.Icc 1 N) A''
            (fun K _ ↦ hA''_borel K) hpos).trans
            ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
        · have h0 : S_A'' N = 0 := le_antisymm (not_lt.mp hpos)
            (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
          simp [h0]
    have hr_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ ↦ S_A'' N ^ 2 / D_A'' N) :=
      isBoundedUnder_of ⟨0, fun _ ↦ div_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)⟩
    exact hlo_tend.liminf_eq ▸
      (Filter.liminf_le_liminf hev_lo hlo_tend.isBoundedUnder_ge hr_cobdd_ge).trans
        (Filter.liminf_le_limsup hr_bdd hr_bdd_ge)
  let S : Set ℝ := Filter.limsup A'' atTop
  have hS_meas : MeasurableSet S := by
    dsimp only [S]
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun K ↦ MeasurableSet.iUnion fun _ ↦ hA''_borel K
  have hS_prob : (1 - η) ^ 2 ≤ P.real S :=
    chungErdos_measure_le_limsup hA''_borel hA''_ns (sq_pos_of_pos (by linarith)) hlimsup_ge
  refine ⟨S, hS_meas, hS_prob, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ico,
    ae_restrict_Ico_tendsto_trimmedPartQuotSum_div] with α hα01 hdv hαS
  have hfreq : ∃ᶠ K in atTop, α ∈ A'' K := by
    dsimp only [S] at hαS
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hαS
    change α ∈ ⋂ n : ℕ, ⋃ i ≥ n, A'' i at hαS
    exact frequently_atTop.mpr fun n ↦ by
      simpa only [mem_iInter, mem_iUnion, exists_prop] using mem_iInter.mp hαS n
  have hlog2_32 : (1 : ℝ) < (3 / 2) * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hev_dv : ∀ᶠ m : ℕ in atTop,
      (trimmedPartQuotSum α m : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) * Real.log (m : ℝ) := by
    filter_upwards [hdv.eventually (gt_mem_nhds hlog2_32), eventually_ge_atTop 2] with m hm hm2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hden_pos : 0 < (m : ℝ) * Real.log (m : ℝ) / Real.log 2 :=
      div_pos (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hm2))) hlog2_pos
    have h1 := (div_lt_iff₀ hden_pos).mp hm
    have h2 : (3 / 2 : ℝ) * Real.log 2 * ((m : ℝ) * Real.log (m : ℝ) / Real.log 2) =
        (3 / 2 : ℝ) * (m : ℝ) * Real.log (m : ℝ) := by field_simp [hlog2_pos.ne']
    linarith
  obtain ⟨M_dv, hM_dv⟩ := eventually_atTop.mp hev_dv; rw [← Nat.frequently_atTop_iff_infinite]
  refine (hfreq.and_eventually (eventually_ge_atTop (M_dv + 3))).mono ?_
  rintro K ⟨⟨⟨⟨hK_good, hq_mod⟩, hdig_lo, hdig_hi⟩, hαnUB⟩, hK_dv⟩
  have hαnBP : α ∉ badPrefixSet' K := fun h ↦ hαnUB (Or.inl h)
  have hαnB : α ∉ Bad K := fun h ↦ hαnUB (Or.inr h)
  have hK16 : 16 ≤ K := hK₀_16.trans hK_good.1
  have hK1 : 1 ≤ K := by omega
  have hq_conv : convDen α (K - 1) % d = c := by
    rwa [← cfDenSeq_cfDigit_eq_convDen_of_mem_Ico' hα01]
  have haK_eq := cfPartQuotNat_eq_cfDigit_of_mem_Ico'' hα01 hK1
  have hψ_lt_aK : ψ K < (cfPartQuotNat α K : ℝ) := by
    rw [haK_eq]; exact (lt_cast_iff_floor_add_one_le' (hψ_nonneg K) (cfDigit α K)).mpr hdig_lo
  have hsum_le : ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
      2 * (K : ℝ) * Real.log (K : ℝ) := by
    have hKm1_pos : 1 ≤ K - 1 := by omega
    obtain ⟨i₀, hi₀, _, htrim_eq⟩ := exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase α hKm1_pos
    have hsum_split : ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) =
        (trimmedPartQuotSum α (K - 1) : ℝ) + (cfPartQuotNat α i₀ : ℝ) := by
      have hnat := (Finset.sum_erase_add (Finset.Icc 1 (K - 1)) (cfPartQuotNat α) hi₀).symm
      rw [← htrim_eq] at hnat; exact_mod_cast hnat
    have hKm1_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 1)
    have htrim_K : (trimmedPartQuotSum α (K - 1) : ℝ) ≤
        (3 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ) := by
      have h1 := hM_dv (K - 1) (by omega)
      have h2 : ((K - 1 : ℕ) : ℝ) * Real.log ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) * Real.log (K : ℝ) :=
        mul_le_mul hKm1_le (Real.log_le_log (Nat.cast_pos.mpr hKm1_pos) hKm1_le)
          (Real.log_nonneg (by exact_mod_cast hKm1_pos)) (Nat.cast_nonneg K)
      linarith
    have hi₀_bound : (cfPartQuotNat α i₀ : ℝ) < (1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ) := by
      have hnot_mem : α ∉ {x : ℝ |
          (1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ) ≤ (cfDigit x i₀ : ℝ)} :=
        fun hm ↦ hαnBP (mem_iUnion₂.mpr ⟨i₀, hi₀, hm⟩)
      rw [mem_ofPred_eq, not_le] at hnot_mem
      rwa [cfPartQuotNat_eq_cfDigit_of_mem_Ico'' hα01 (Finset.mem_Icc.mp hi₀).1]
    linarith
  exact ⟨hK1, hK_good.2.1, hq_conv, hψ_lt_aK, haK_eq ▸ hdig_hi, hsum_le, hαnB⟩

/-- **Quantitative Borel–Bernstein modulo residue classes avoiding `Bad K`**: given `ψ` monotone
nonneg with `∑ 1 / ψ (k + 1) = ∞`, moduli `1 ≤ b, d`, residue classes `a < b`, `c < d`,
tolerance `η ∈ (0, 1 / 2]`, and `digitSigmaAlgebra (K - 1)`-measurable sets `Bad K` with eventual
Gauss measure `≤ η / (208 * (max 2 d)^2)`, there exists a Borel-measurable set `S` with
`P.real S ≥ (1 - η)^2` such that for a.e. `α ∈ S`, infinitely many indices `K` satisfy the
congruence, digit-window, prefix-sum, and `α ∉ Bad K` conditions. -/
theorem ae_restrict_Ico_infinite_mod_avoidBad {ψ : ℕ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_nonneg : ∀ k, 0 ≤ ψ k) (hψ_div : ¬ Summable (fun k ↦ 1 / ψ (k + 1))) {b d : ℕ}
    (hb : 1 ≤ b) (hd : 1 ≤ d) {a c : ℕ} (ha : a < b) (hc : c < d)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {Bad : ℕ → Set ℝ} (hBad_meas : ∀ K, MeasurableSet[digitSigmaAlgebra (K - 1)] (Bad K))
    (hBad_small : ∃ K_bad : ℕ, ∀ K ≥ K_bad,
      gaussMeasure.real (Bad K) ≤ η / (208 * ((max 2 d : ℕ) : ℝ) ^ 2)) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      (1 - η) ^ 2 ≤ (volume.restrict (Set.Ico (0 : ℝ) 1)).real S ∧
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), α ∈ S →
        {K : ℕ | 1 ≤ K ∧ K % b = a ∧ convDen α (K - 1) % d = c ∧
          ψ K < (cfPartQuotNat α K : ℝ) ∧ cfPartQuotNat α K < K ^ 2 ∧
          ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
            2 * (K : ℝ) * Real.log (K : ℝ) ∧ α ∉ Bad K}.Infinite := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hc0 : c = 0 := by omega
    subst hc0
    have hBad' : ∃ K_bad : ℕ, ∀ K ≥ K_bad,
        gaussMeasure.real (Bad K) ≤ η / (208 * ((2 : ℕ) : ℝ) ^ 2) := by
      simpa using hBad_small
    obtain ⟨S, hSm, hSp, hae⟩ := ae_restrict_Ico_infinite_mod_avoidBad_aux hψ_mono hψ_nonneg hψ_div
      hb (le_refl 2) ha (by omega : 0 < 2) hη0 hη1 hBad_meas hBad'
    refine ⟨S, hSm, hSp, hae.mono fun α hα hS ↦ (hα hS).mono fun K hK ↦ ?_⟩
    exact ⟨hK.1, hK.2.1, Nat.mod_one _, hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.1,
      hK.2.2.2.2.2.2⟩
  · have hBad' : ∃ K_bad : ℕ, ∀ K ≥ K_bad, gaussMeasure.real (Bad K) ≤ η / (208 * (d : ℝ) ^ 2) := by
      simpa only [max_eq_right (by omega : 2 ≤ d)] using hBad_small
    exact ae_restrict_Ico_infinite_mod_avoidBad_aux hψ_mono hψ_nonneg hψ_div hb hd2 ha hc
      hη0 hη1 hBad_meas hBad'

end AvoidBadBorelBernstein

end Papers.arxiv_2303_15992
