module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe, Dan Lascu, "Hausdorff
   dimension of exceptional sets arising in $\theta$-expansions", arXiv:2309.12662 (v1),
   https://arxiv.org/abs/2309.12662v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12662.Jarnik
public import Mathlib.Data.Nat.Nth

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Extreme-Value Growth Blocks and Non-Square Indexing

This module formalizes , , and equation `(5.3)` of Sebe and
Lascu (`arXiv:2309.12662v1`), together with asymptotic decay/monotonicity of $\beta_k(\eta)$ and
non-square index combinatorics.

## Main declarations

- `Papers.arxiv_2309_12662.tendsto_log_log_div_id`,
  `Papers.arxiv_2309_12662.log_log_div_antitone`,
  `Papers.arxiv_2309_12662.betaSeq_mono_of_le`,
  `Papers.arxiv_2309_12662.tendsto_betaSeq_atTop`: asymptotic decay and eventual monotonicity of
  $\log\log n / n$ and $\beta_k(\eta) = \lfloor \eta k^2 / \log\log k^2 \rfloor$.
- `Papers.arxiv_2309_12662.dimH_exceptionalMaxGrowth_zero`: $\dim_H(E(0)) = 1$.
- `Papers.arxiv_2309_12662.exceptionalMaxGrowthBoundedFrom_subset_exceptionalMaxGrowth`,
  `Papers.arxiv_2309_12662.exceptionalMaxGrowthBounded_subset_exceptionalMaxGrowth`: inclusion
  $E_M(\eta, k_0) \subseteq E(\eta)$ and $E_M(\eta) \subseteq E(\eta)$.
- `Papers.arxiv_2309_12662.isSquareIdx`, `Papers.arxiv_2309_12662.nthNonSquare`,
  `Papers.arxiv_2309_12662.insertSquareSeq`,
  `Papers.arxiv_2309_12662.squareIndexCount_eq_nat_sqrt_sub`,
  `Papers.arxiv_2309_12662.squareIndexCount_lt_sqrt`,
  `Papers.arxiv_2309_12662.deleteSquareIndices_eq_map_nthNonSquare`,
  `Papers.arxiv_2309_12662.deleteSquareIndices_mem_Icc`: non-square index combinatorics and
  equation `(5.3)`.

## Source correspondence

- `main.tex` (`arXiv:2309.12662v1`):
  - : `dimH_exceptionalMaxGrowth_zero`
  - : `exceptionalMaxGrowthBounded_subset_exceptionalMaxGrowth`,
    `exceptionalMaxGrowthBoundedFrom_subset_exceptionalMaxGrowth`
  - Equation `(5.3)`: `squareIndexCount_lt_sqrt`, `deleteSquareIndices_mem_Icc`

## Formalization Notes

See `README.md#formalization-notes` for details on empty $E_M(\eta)$ at small $\eta > 0$ and
non-monotonicity of $\{\beta_k(\eta)\}_{k \ge 2}$ at small indices.
-/

@[expose] public section

namespace Papers.arxiv_2309_12662

open Filter MeasureTheory Set Topology
open scoped ENNReal MeasureTheory NNReal

/-! ### Asymptotics and Eventual Monotonicity of $\log\log n / n$ and $\beta_k(\eta)$ -/

/-- Elementary squeeze limit $\lim_{n \to \infty} \frac{\log\log n}{n} = 0$. -/
theorem tendsto_log_log_div_id :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
  have h0 : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log (Real.log (n : ℝ)) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_gt : 1 < Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hn3)
    exact div_nonneg (Real.log_nonneg hlog_gt.le) hn_pos.le
  have hle : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (n : ℝ)) / (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_gt : 1 < Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hn3)
    have h1 : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog_gt)).trans (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h2 : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      calc
        Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) ^ 2) := by
          rw [Real.sq_sqrt hn_pos.le]
        _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by
          rw [Real.log_pow]
          norm_num
        _ ≤ 2 * (Real.sqrt (n : ℝ) - 1) := by
          gcongr
          exact Real.log_le_sub_one_of_pos hsqrt_pos
        _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    calc
      Real.log (Real.log (n : ℝ)) / (n : ℝ)
        ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (h1.trans h2) hn_pos.le
      _ = (2 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = 2 / Real.sqrt (n : ℝ) := by
          rw [mul_div_mul_right _ _ hsqrt_pos.ne']
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil (max B 0 ^ 2), fun n hn ↦ ?_⟩
    have hsq : max B 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hsq)
  have htend_top : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_top h0 hle

/-- Antitonicity of $t \mapsto \frac{\log\log t}{t}$ on $[256, \infty)$. -/
theorem log_log_div_antitone :
    AntitoneOn (fun t : ℝ ↦ Real.log (Real.log t) / t) (Set.Ici (256 : ℝ)) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  · have ha256 : (256 : ℝ) ≤ a := ha
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    set r : ℝ := b / a
    have hr_gt : 1 < r := (one_lt_div ha_pos).mpr hab_lt
    have hb_eq : b = r * a := (div_mul_cancel₀ b ha_pos.ne').symm
    set u : ℝ := Real.log a
    have hexp4 : Real.exp 4 < a := by
      calc
        Real.exp 4 = Real.exp ((4 : ℕ) * 1) := by norm_num
        _ = Real.exp 1 ^ 4 := Real.exp_nat_mul 1 4
        _ < 3 ^ 4 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
        _ < a := by linarith
    have hu4 : 4 < u := by
      rw [← Real.log_exp 4]
      exact Real.log_lt_log (Real.exp_pos 4) hexp4
    have hu_pos : 0 < u := by linarith
    have hlogu1 : 1 < Real.log u := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans (by linarith))
    have hu_inv : u⁻¹ ≤ Real.log u := by
      have h1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have hlogb_le : Real.log b ≤ u + (r - 1) := by
      rw [hb_eq, Real.log_mul (by positivity) ha_pos.ne']
      have hr_log : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by positivity)
      linarith
    have hlogb_pos : 0 < Real.log b := Real.log_pos (by linarith)
    have hr1_nn : 0 ≤ r - 1 := sub_nonneg.mpr hr_gt.le
    have hloglogb_le : Real.log (Real.log b) ≤ r * Real.log u := by
      have h1 : u + (r - 1) = u * (1 + (r - 1) / u) := by
        field_simp [hu_pos.ne']
      have h2 : 0 < 1 + (r - 1) / u := by positivity
      calc
        Real.log (Real.log b) ≤ Real.log (u + (r - 1)) := Real.log_le_log hlogb_pos hlogb_le
        _ = Real.log (u * (1 + (r - 1) / u)) := by rw [h1]
        _ = Real.log u + Real.log (1 + (r - 1) / u) := Real.log_mul hu_pos.ne' h2.ne'
        _ ≤ Real.log u + (r - 1) / u :=
            add_le_add_right ((Real.log_le_sub_one_of_pos h2).trans_eq (by ring)) _
        _ = Real.log u + (r - 1) * u⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ Real.log u + (r - 1) * Real.log u :=
            add_le_add_right (mul_le_mul_of_nonneg_left hu_inv hr1_nn) _
        _ = r * Real.log u := by ring
    calc
      Real.log (Real.log b) / b ≤ (r * Real.log u) / b :=
        div_le_div_of_nonneg_right hloglogb_le hb_pos.le
      _ = Real.log (Real.log a) / a := by
        simp only [r, u]
        field_simp [ha_pos.ne', hb_pos.ne']

/-- Eventual monotonicity of `betaSeq η` for `η ≥ 0` and `16 ≤ j ≤ k`. -/
theorem betaSeq_mono_of_le {η : ℝ} (hη : 0 ≤ η) {j k : ℕ} (hj : 16 ≤ j) (hjk : j ≤ k) :
    betaSeq η j ≤ betaSeq η k := by
  rw [betaSeq_def, betaSeq_def]
  refine Nat.floor_mono ?_
  have hj256 : (256 : ℝ) ≤ (j : ℝ) ^ 2 := by
    have : (16 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hk256 : (256 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (16 : ℝ) ≤ k := by exact_mod_cast (hj.trans hjk)
    nlinarith
  have hle : (j : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
    nlinarith
  have hanti := log_log_div_antitone hj256 hk256 hle
  have hk_log : 1 < Real.log ((k : ℝ) ^ 2) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans (by linarith))
  have hden_pos : 0 < Real.log (Real.log ((k : ℝ) ^ 2)) / (k : ℝ) ^ 2 :=
    div_pos (Real.log_pos hk_log) (by positivity)
  have hdiv : η / (Real.log (Real.log ((j : ℝ) ^ 2)) / (j : ℝ) ^ 2) ≤
      η / (Real.log (Real.log ((k : ℝ) ^ 2)) / (k : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left hη hden_pos hanti
  have hj_ne : (j : ℝ) ^ 2 ≠ 0 := by positivity
  have hk_ne : (k : ℝ) ^ 2 ≠ 0 := by positivity
  have hj_log : 1 < Real.log ((j : ℝ) ^ 2) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans (by linarith))
  have hj_ll : Real.log (Real.log ((j : ℝ) ^ 2)) ≠ 0 := (Real.log_pos hj_log).ne'
  have hk_ll : Real.log (Real.log ((k : ℝ) ^ 2)) ≠ 0 := (Real.log_pos hk_log).ne'
  calc
    η * (j : ℝ) ^ 2 / Real.log (Real.log ((j : ℝ) ^ 2))
      = η / (Real.log (Real.log ((j : ℝ) ^ 2)) / (j : ℝ) ^ 2) := by
          field_simp [hj_ne, hj_ll]
    _ ≤ η / (Real.log (Real.log ((k : ℝ) ^ 2)) / (k : ℝ) ^ 2) := hdiv
    _ = η * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)) := by
          field_simp [hk_ne, hk_ll]

/-- Divergence $\lim_{k \to \infty} \beta_k(\eta) = +\infty$ for any $\eta > 0$. -/
theorem tendsto_betaSeq_atTop {η : ℝ} (hη : 0 < η) : Tendsto (betaSeq η) atTop atTop := by
  have hlin : Tendsto (fun k : ℕ ↦ η * (k : ℝ) / 2) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ (η / 2) * (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη)
    refine h1.congr fun k ↦ ?_
    ring
  have hle : ∀ᶠ k : ℕ in atTop,
      η * (k : ℝ) / 2 ≤ η * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk_sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hlog_gt : 1 < Real.log ((k : ℝ) ^ 2) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1)
        (Real.exp_one_lt_three.trans_le (by linarith : (3 : ℝ) ≤ (k : ℝ) ^ 2))
    have hll_pos : 0 < Real.log (Real.log ((k : ℝ) ^ 2)) := Real.log_pos hlog_gt
    have hll_le : Real.log (Real.log ((k : ℝ) ^ 2)) ≤ 2 * (k : ℝ) := by
      have h1 : Real.log (Real.log ((k : ℝ) ^ 2)) ≤ Real.log ((k : ℝ) ^ 2) :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog_gt)).trans (by linarith)
      have h2 : Real.log ((k : ℝ) ^ 2) ≤ 2 * (k : ℝ) := by
        rw [Real.log_pow]
        push_cast
        gcongr
        exact (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
      exact h1.trans h2
    calc
      η * (k : ℝ) / 2 = η * (k : ℝ) ^ 2 / (2 * (k : ℝ)) := by
        field_simp [hk_pos.ne']
      _ ≤ η * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) hll_pos hll_le
  exact tendsto_nat_floor_atTop.comp (tendsto_atTop_mono' atTop hle hlin)

/-! ### Zero-Parameter Dimension and Inclusion -/

/-- **Full Hausdorff dimension of $E(0)$**: for any $m \ge 1$, $\dim_H(E(0)) = 1$. -/
theorem dimH_exceptionalMaxGrowth_zero {m : ℕ} (hm : 1 ≤ m) :
    dimH (exceptionalMaxGrowth m 0) = 1 := by
  refine le_antisymm ((dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ) ?_
  rw [← dimH_exceptionalBoundedSet_eq_one hm]
  refine dimH_mono fun x hx ↦ ?_
  obtain ⟨M, _, hxΩ, hbd⟩ := (mem_exceptionalBoundedSet_iff hm).mp hx
  have hfin : ∀ n, 1 ≤ n → digit m n x ≠ ⊤ := fun n hn ↦
    lt_top_iff_ne_top.mp ((hbd n hn).2.trans_lt (ENat.natCast_lt_top M))
  rw [mem_exceptionalMaxGrowth_iff]
  refine ⟨hxΩ, hfin, ?_⟩
  have hmax_le : ∀ n : ℕ, maxDigitNat m n x ≤ M := by
    intro n
    rw [maxDigitNat_def]
    refine Finset.sup_le fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hle := (hbd i hi1).2
    rw [← ENat.natCast_toNat (hfin i hi1), Nat.cast_le] at hle
    exact hle
  have h0 : ∀ᶠ n : ℕ in atTop,
      0 ≤ (maxDigitNat m n x : ℝ) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_gt : 1 < Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hn3)
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg hlog_gt.le) hn_pos.le)
  have hle : ∀ᶠ n : ℕ in atTop,
      (maxDigitNat m n x : ℝ) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤
        (M : ℝ) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_gt : 1 < Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hn3)
    have hdiv_nn : 0 ≤ Real.log (Real.log (n : ℝ)) / (n : ℝ) :=
      div_nonneg (Real.log_nonneg hlog_gt.le) hn_pos.le
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax_le n)) hdiv_nn
  have htend_top :
      Tendsto (fun n : ℕ ↦ (M : ℝ) * (Real.log (Real.log (n : ℝ)) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tendsto_log_log_div_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_top h0 hle

/-- **Cutoff bounded-complement inclusion**: for any $m, M, k_0 \in \mathbb{N}$ and $\eta > 0$,
$E_M(\eta, k_0) \subseteq E(\eta)$. -/
theorem exceptionalMaxGrowthBoundedFrom_subset_exceptionalMaxGrowth {m M k₀ : ℕ}
    {η : ℝ} (hη : 0 < η) :
    exceptionalMaxGrowthBoundedFrom m M η k₀ ⊆ exceptionalMaxGrowth m η := by
  intro x hx
  rcases mem_exceptionalMaxGrowthBoundedFrom_iff.mp hx with ⟨hxΩ, hsq, hnonsq⟩
  have hfin : ∀ n, 1 ≤ n → digit m n x ≠ ⊤ := by
    intro n hn
    by_cases hex : ∃ k, 2 ≤ k ∧ n = k ^ 2
    · rcases hex with ⟨k, hk2, rfl⟩
      rw [hsq k hk2]
      exact ENat.natCast_ne_top _
    · push Not at hex
      exact lt_top_iff_ne_top.mp ((hnonsq n hn hex).2.trans_lt (ENat.natCast_lt_top M))
  rw [mem_exceptionalMaxGrowth_iff]
  refine ⟨hxΩ, hfin, ?_⟩
  let K₀ : ℕ := max k₀ 16
  let B₀ : ℕ := (Finset.Icc 2 K₀).sup fun j ↦ if k₀ ≤ j then betaSeq η j else m
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((tendsto_betaSeq_atTop hη).eventually_ge_atTop (max M B₀))
  let K₂ : ℕ := max K₁ K₀
  have hmax_eq : ∀ n : ℕ, K₂ ^ 2 ≤ n → maxDigitNat m n x = betaSeq η (Nat.sqrt n) := by
    intro n hn
    set k : ℕ := Nat.sqrt n
    have hk_ge : K₂ ≤ k := Nat.le_sqrt.mpr (by simpa [sq] using hn)
    have hk2_le : k ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
    have hn_lt : n < (k + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
    have hk_k₀ : k₀ ≤ k := (le_max_left k₀ 16).trans ((le_max_right K₁ K₀).trans hk_ge)
    have hk_16 : 16 ≤ k := (le_max_right k₀ 16).trans ((le_max_right K₁ K₀).trans hk_ge)
    have hk_K₁ : K₁ ≤ k := (le_max_left K₁ K₀).trans hk_ge
    have hM_le : M ≤ betaSeq η k := (le_max_left M B₀).trans (hK₁ k hk_K₁)
    have hB₀_le : B₀ ≤ betaSeq η k := (le_max_right M B₀).trans (hK₁ k hk_K₁)
    refine le_antisymm ?_ ?_
    · rw [maxDigitNat_def]
      refine Finset.sup_le fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
      by_cases hex : ∃ j, 2 ≤ j ∧ i = j ^ 2
      · rcases hex with ⟨j, hj2, rfl⟩
        have hjk : j ≤ k := by
          by_contra hgt
          push Not at hgt
          have h1 : (k + 1) ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left hgt 2
          omega
        have hdig_j : (digit m (j ^ 2) x).toNat = if k₀ ≤ j then betaSeq η j else m := by
          rw [hsq j hj2]
          split_ifs <;> simp
        rw [hdig_j]
        by_cases hjK₀ : j ≤ K₀
        · exact (Finset.le_sup (f := fun r ↦ if k₀ ≤ r then betaSeq η r else m)
            (Finset.mem_Icc.mpr ⟨hj2, hjK₀⟩)).trans hB₀_le
        · push Not at hjK₀
          have hj_k₀ : k₀ ≤ j := (le_max_left k₀ 16).trans hjK₀.le
          have hj_16 : 16 ≤ j := (le_max_right k₀ 16).trans hjK₀.le
          simp only [hj_k₀, ↓reduceIte]
          exact betaSeq_mono_of_le hη.le hj_16 hjk
      · push Not at hex
        have hle := (hnonsq i hi1 hex).2
        rw [← ENat.natCast_toNat (hfin i hi1), Nat.cast_le] at hle
        exact hle.trans hM_le
    · have hk2_mem : k ^ 2 ∈ Finset.Icc 1 n := by
        refine Finset.mem_Icc.mpr ⟨?_, hk2_le⟩
        nlinarith [hk_16]
      have hsup := Finset.le_sup (f := fun i ↦ (digit m i x).toNat) hk2_mem
      rw [← maxDigitNat_def, hsq k (by omega)] at hsup
      simpa [hk_k₀] using hsup
  let lb : ℕ → ℝ := fun n ↦
    η * ((Nat.sqrt n : ℝ) ^ 2 / ((Nat.sqrt n : ℝ) + 1) ^ 2) -
      Real.log (Real.log ((Nat.sqrt n : ℝ) ^ 2)) / ((Nat.sqrt n : ℝ) + 1) ^ 2
  have hle_lb : ∀ᶠ n : ℕ in atTop,
      lb n ≤ (maxDigitNat m n x : ℝ) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max (K₂ ^ 2) 3)] with n hn
    have hn_K : K₂ ^ 2 ≤ n := (le_max_left _ _).trans hn
    have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
    set k : ℕ := Nat.sqrt n
    have hk_ge : K₂ ≤ k := Nat.le_sqrt.mpr (by simpa [sq] using hn_K)
    have hk_16 : 16 ≤ k := (le_max_right k₀ 16).trans ((le_max_right K₁ K₀).trans hk_ge)
    have hk2_le : (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n)
    have hn_lt : (n : ℝ) < ((k : ℝ) + 1) ^ 2 := by
      exact_mod_cast (by simpa [sq] using Nat.lt_succ_sqrt n)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hk_sq16 : (256 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (16 : ℝ) ≤ k := by exact_mod_cast hk_16
      nlinarith
    have hk_log : 1 < Real.log ((k : ℝ) ^ 2) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans (by linarith))
    have hllk_pos : 0 < Real.log (Real.log ((k : ℝ) ^ 2)) := Real.log_pos hk_log
    have hlog_le : Real.log ((k : ℝ) ^ 2) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hk2_le
    have hll_le : Real.log (Real.log ((k : ℝ) ^ 2)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (zero_lt_one.trans hk_log) hlog_le
    have hdiv_le : Real.log (Real.log ((k : ℝ) ^ 2)) / ((k : ℝ) + 1) ^ 2 ≤
        Real.log (Real.log (n : ℝ)) / (n : ℝ) := by
      calc
        Real.log (Real.log ((k : ℝ) ^ 2)) / ((k : ℝ) + 1) ^ 2
          ≤ Real.log (Real.log (n : ℝ)) / ((k : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_right hll_le (by positivity)
        _ ≤ Real.log (Real.log (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_left (hllk_pos.le.trans hll_le) hn_pos hn_lt.le
    have hbeta_lt : η * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)) - 1 <
        (betaSeq η k : ℝ) := by
      rw [betaSeq_def, sub_lt_iff_lt_add]
      exact Nat.lt_floor_add_one _
    have hdiv_nn : 0 ≤ Real.log (Real.log ((k : ℝ) ^ 2)) / ((k : ℝ) + 1) ^ 2 := by positivity
    rw [hmax_eq n hn_K]
    calc
      lb n = (η * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)) - 1) *
          (Real.log (Real.log ((k : ℝ) ^ 2)) / ((k : ℝ) + 1) ^ 2) := by
          dsimp only [lb, k]
          have hll_ne : Real.log (Real.log ((Nat.sqrt n : ℝ) ^ 2)) ≠ 0 := hllk_pos.ne'
          have hk1_ne : ((Nat.sqrt n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp [hll_ne, hk1_ne]
      _ ≤ (betaSeq η k : ℝ) * (Real.log (Real.log ((k : ℝ) ^ 2)) / ((k : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hbeta_lt.le hdiv_nn
      _ ≤ (betaSeq η k : ℝ) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
  have hle_ub : ∀ᶠ n : ℕ in atTop,
      (maxDigitNat m n x : ℝ) * (Real.log (Real.log (n : ℝ)) / (n : ℝ)) ≤ η := by
    filter_upwards [eventually_ge_atTop (max (K₂ ^ 2) 3)] with n hn
    have hn_K : K₂ ^ 2 ≤ n := (le_max_left _ _).trans hn
    set k : ℕ := Nat.sqrt n
    have hk_ge : K₂ ≤ k := Nat.le_sqrt.mpr (by simpa [sq] using hn_K)
    have hk_16 : 16 ≤ k := (le_max_right k₀ 16).trans ((le_max_right K₁ K₀).trans hk_ge)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk2_le : (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n)
    have hk_sq256 : (256 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (16 : ℝ) ≤ k := by exact_mod_cast hk_16
      nlinarith
    have hn_sq256 : (256 : ℝ) ≤ (n : ℝ) := hk_sq256.trans hk2_le
    have hanti := log_log_div_antitone hk_sq256 hn_sq256 hk2_le
    have hk_log : 1 < Real.log ((k : ℝ) ^ 2) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans (by linarith))
    have hllk_pos : 0 < Real.log (Real.log ((k : ℝ) ^ 2)) := Real.log_pos hk_log
    have hbeta_le : (betaSeq η k : ℝ) ≤
        η * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)) := by
      rw [betaSeq_def]
      exact Nat.floor_le (by positivity)
    rw [hmax_eq n hn_K]
    have hn_log : 1 < Real.log (n : ℝ) :=
      hk_log.trans_le (Real.log_le_log (by positivity) hk2_le)
    have hdiv_n_nn : 0 ≤ Real.log (Real.log (n : ℝ)) / (n : ℝ) :=
      div_nonneg (Real.log_pos hn_log).le (by positivity)
    have hrhs_nn : 0 ≤ η * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)) :=
      div_nonneg (mul_nonneg hη.le (by positivity)) hllk_pos.le
    calc
      (betaSeq η k : ℝ) * (Real.log (Real.log (n : ℝ)) / (n : ℝ))
        ≤ (η * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2))) *
            (Real.log (Real.log ((k : ℝ) ^ 2)) / (k : ℝ) ^ 2) :=
          mul_le_mul hbeta_le hanti hdiv_n_nn hrhs_nn
      _ = η := by
          have hk_ne : (k : ℝ) ^ 2 ≠ 0 := by positivity
          field_simp [hllk_pos.ne', hk_ne]
  have hsqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b ^ 2, fun n hn ↦ Nat.le_sqrt.mpr (by simpa [sq] using hn)⟩
  have hratio : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have hsq1 : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using h1.pow 2
    refine hsq1.congr fun k ↦ ?_
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1_ne]
    ring
  have hll_zero :
      Tendsto (fun k : ℕ ↦ Real.log (Real.log ((k : ℝ) ^ 2)) / ((k : ℝ) + 1) ^ 2)
        atTop (𝓝 0) := by
    have hpow2 : Tendsto (fun k : ℕ ↦ k ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    have hcomp : Tendsto (fun k : ℕ ↦ Real.log (Real.log ((k : ℝ) ^ 2)) / (k : ℝ) ^ 2)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_pow] using tendsto_log_log_div_id.comp hpow2
    have h0 : ∀ᶠ k : ℕ in atTop,
        0 ≤ Real.log (Real.log ((k : ℝ) ^ 2)) / ((k : ℝ) + 1) ^ 2 := by
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hk_sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hk_log : 1 < Real.log ((k : ℝ) ^ 2) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1)
          (Real.exp_one_lt_three.trans_le (by linarith : (3 : ℝ) ≤ (k : ℝ) ^ 2))
      exact div_nonneg (Real.log_nonneg hk_log.le) (by positivity)
    have hle : ∀ᶠ k : ℕ in atTop,
        Real.log (Real.log ((k : ℝ) ^ 2)) / ((k : ℝ) + 1) ^ 2 ≤
          Real.log (Real.log ((k : ℝ) ^ 2)) / (k : ℝ) ^ 2 := by
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hk_sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hk_log : 1 < Real.log ((k : ℝ) ^ 2) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1)
          (Real.exp_one_lt_three.trans_le (by linarith : (3 : ℝ) ≤ (k : ℝ) ^ 2))
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      have hsq_le : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (Real.log_nonneg hk_log.le) hk_pos hsq_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp h0 hle
  have hlb_tend : Tendsto lb atTop (𝓝 η) := by
    have h1 : Tendsto
        (fun k : ℕ ↦ η * ((k : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2) -
          Real.log (Real.log ((k : ℝ) ^ 2)) / ((k : ℝ) + 1) ^ 2)
        atTop (𝓝 (η * 1 - 0)) :=
      (tendsto_const_nhds.mul hratio).sub hll_zero
    rw [mul_one, sub_zero] at h1
    exact h1.comp hsqrt_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend tendsto_const_nhds hle_lb hle_ub

/-- **Bounded-complement inclusion**: for any $m, M \in \mathbb{N}$ and $\eta > 0$,
$E_M(\eta) \subseteq E(\eta)$. -/
theorem exceptionalMaxGrowthBounded_subset_exceptionalMaxGrowth {m M : ℕ}
    {η : ℝ} (hη : 0 < η) :
    exceptionalMaxGrowthBounded m M η ⊆ exceptionalMaxGrowth m η :=
  exceptionalMaxGrowthBoundedFrom_subset_exceptionalMaxGrowth hη

/-! ### Non-Square Index Enumeration, Prefix Deletion, and Insertion (`(5.3)`) -/

/-- Predicate asserting that $0$-based index $i$ corresponds to a square $1$-based position
$i + 1 = k^2$ with $k \ge 2$. -/
def isSquareIdx (i : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ k ^ 2 = i + 1

/-- Equivalence between `isSquareIdx i` and square root membership in `Finset.Icc 2 (i + 1)`. -/
theorem isSquareIdx_iff_mem_Icc (i : ℕ) :
    isSquareIdx i ↔ ∃ k ∈ Finset.Icc 2 (i + 1), k ^ 2 = i + 1 := by
  simp only [isSquareIdx, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk2, hk⟩
    have hki : k ≤ i + 1 := by
      calc
        k ≤ k * k := Nat.le_mul_self k
        _ = k ^ 2 := (sq k).symm
        _ = i + 1 := hk
    exact ⟨k, ⟨hk2, hki⟩, hk⟩
  · rintro ⟨k, ⟨hk2, _⟩, hk⟩
    exact ⟨k, hk2, hk⟩

/-- Decidability of `isSquareIdx`. -/
instance decidablePred_isSquareIdx : DecidablePred isSquareIdx := fun i ↦
  decidable_of_iff (∃ k ∈ Finset.Icc 2 (i + 1), k ^ 2 = i + 1)
    (isSquareIdx_iff_mem_Icc i).symm

/-- Infinitude of $0$-based indices whose $1$-based position is not a square $k^2$ ($k \ge 2$). -/
theorem infinite_not_isSquareIdx : {i : ℕ | ¬ isSquareIdx i}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  refine ⟨(n + 1) ^ 2, ?_, by nlinarith⟩
  rintro ⟨k, _, hk⟩
  have h1 : (n + 1) ^ 2 < k ^ 2 := by omega
  have h2 : k ^ 2 < (n + 2) ^ 2 := by
    have : (n + 1) ^ 2 + 1 < (n + 2) ^ 2 := by ring_nf; omega
    omega
  have hk1 : n + 1 < k := by nlinarith
  have hk2 : k < n + 2 := by nlinarith
  omega

/-- Exact closed form for `squareIndexCount n`: $c(n) = \lfloor \sqrt{n} \rfloor - 1$. -/
theorem squareIndexCount_eq_nat_sqrt_sub (n : ℕ) :
    squareIndexCount n = Nat.sqrt n - 1 := by
  rw [squareIndexCount_def]
  have hfilt : Finset.filter (fun k ↦ k ^ 2 ≤ n) (Finset.Icc 2 n) =
      Finset.Icc 2 (Nat.sqrt n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk2, _⟩, hsq⟩
      exact ⟨hk2, Nat.le_sqrt.mpr (by simpa [sq] using hsq)⟩
    · rintro ⟨hk2, hle⟩
      have hsq : k ^ 2 ≤ n := (Nat.pow_le_pow_left hle 2).trans (Nat.sqrt_le' n)
      have hkn : k ≤ n := (Nat.le_mul_self k).trans ((sq k).symm ▸ hsq)
      exact ⟨⟨hk2, hkn⟩, hsq⟩
  rw [hfilt, Nat.card_Icc]
  omega

/-- Upper bound `c(n) < √n` for `n ≥ 1`. -/
theorem squareIndexCount_lt_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (squareIndexCount n : ℝ) < Real.sqrt n := by
  rw [squareIndexCount_eq_nat_sqrt_sub]
  have hpos : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
  have hcast : ((Nat.sqrt n - 1 : ℕ) : ℝ) + 1 = (Nat.sqrt n : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hpos)
  have hsqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  linarith

/-- The $j$-th $0$-based index whose $1$-based position is not a square $k^2$ ($k \ge 2$). -/
noncomputable def nthNonSquare (j : ℕ) : ℕ :=
  Nat.nth (fun i ↦ ¬ isSquareIdx i) j

/-- Defining equation for `nthNonSquare`. -/
theorem nthNonSquare_def (j : ℕ) :
    nthNonSquare j = Nat.nth (fun i ↦ ¬ isSquareIdx i) j := rfl

/-- Strict monotonicity of `nthNonSquare`. -/
theorem nthNonSquare_strictMono : StrictMono nthNonSquare :=
  Nat.nth_strictMono infinite_not_isSquareIdx

/-- Every value `nthNonSquare j` is a non-square index. -/
theorem not_isSquareIdx_nthNonSquare (j : ℕ) : ¬ isSquareIdx (nthNonSquare j) :=
  Nat.nth_mem_of_infinite infinite_not_isSquareIdx j

/-- Left inverse `nthNonSquare (Nat.count (fun i ↦ ¬ isSquareIdx i) i) = i` on non-squares. -/
theorem nthNonSquare_count {i : ℕ} (hi : ¬ isSquareIdx i) :
    nthNonSquare (Nat.count (fun r ↦ ¬ isSquareIdx r) i) = i :=
  Nat.nth_count (p := fun r ↦ ¬ isSquareIdx r) hi

/-- Right inverse `Nat.count (fun i ↦ ¬ isSquareIdx i) (nthNonSquare j) = j`. -/
@[simp]
theorem count_nthNonSquare (j : ℕ) :
    Nat.count (fun i ↦ ¬ isSquareIdx i) (nthNonSquare j) = j :=
  Nat.count_nth_of_infinite infinite_not_isSquareIdx j

/-- Galois equivalence `j < Nat.count (fun i ↦ ¬ isSquareIdx i) n ↔ nthNonSquare j < n`. -/
theorem nthNonSquare_lt_iff_count_lt (j n : ℕ) :
    nthNonSquare j < n ↔ j < Nat.count (fun i ↦ ¬ isSquareIdx i) n :=
  (Nat.lt_nth_iff_count_lt (p := fun i ↦ ¬ isSquareIdx i) infinite_not_isSquareIdx).symm

/-- Conservation identity `Nat.count (fun i ↦ ¬ isSquareIdx i) n + squareIndexCount n = n`. -/
theorem count_not_isSquareIdx_add_squareIndexCount (n : ℕ) :
    Nat.count (fun i ↦ ¬ isSquareIdx i) n + squareIndexCount n = n := by
  induction n with
  | zero =>
    have h1 : squareIndexCount 0 = 0 := by rw [squareIndexCount_eq_nat_sqrt_sub]; simp
    simp [h1]
  | succ n ih =>
    rw [Nat.count_succ]
    by_cases h : isSquareIdx n
    · have hnot : ¬ (¬ isSquareIdx n) := not_not.mpr h
      rcases h with ⟨k, hk2, hk⟩
      have hle_sqrt : k ≤ Nat.sqrt (n + 1) := Nat.le_sqrt.mpr (by rw [← sq, hk])
      have hlt_sqrt : Nat.sqrt n < k := by
        by_contra hle
        push Not at hle
        have : k ^ 2 ≤ n := (Nat.pow_le_pow_left hle 2).trans (Nat.sqrt_le' n)
        omega
      have hsucc_sqrt : Nat.sqrt (n + 1) = k := by
        refine le_antisymm ?_ hle_sqrt
        by_contra hgt
        push Not at hgt
        have : (k + 1) ^ 2 ≤ n + 1 := (Nat.pow_le_pow_left hgt 2).trans (Nat.sqrt_le' (n + 1))
        nlinarith
      have hpred_sqrt : Nat.sqrt n = k - 1 := by
        refine le_antisymm (by omega) (Nat.le_sqrt.mpr ?_)
        have hk4 : 4 ≤ k ^ 2 := by nlinarith [hk2]
        have hmul : (k - 1) * (k - 1) ≤ n := by
          zify [show 1 ≤ k by omega, show k ^ 2 = n + 1 from hk]
          nlinarith [hk]
        exact hmul
      have hsq_succ : squareIndexCount (n + 1) = squareIndexCount n + 1 := by
        rw [squareIndexCount_eq_nat_sqrt_sub, squareIndexCount_eq_nat_sqrt_sub, hsucc_sqrt,
          hpred_sqrt]
        omega
      simp only [hnot, ↓reduceIte, add_zero]
      omega
    · have hsq_succ : squareIndexCount (n + 1) = squareIndexCount n := by
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [squareIndexCount_eq_nat_sqrt_sub, squareIndexCount_eq_nat_sqrt_sub]
          simp
        · have hsq_eq : Nat.sqrt (n + 1) = Nat.sqrt n := by
            refine le_antisymm ?_ (Nat.sqrt_le_sqrt (Nat.le_succ n))
            by_contra hgt
            push Not at hgt
            have h1 : (Nat.sqrt n + 1) ^ 2 ≤ n + 1 :=
              (Nat.pow_le_pow_left hgt 2).trans (Nat.sqrt_le' (n + 1))
            have h2 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
            have heq : (Nat.sqrt n + 1) ^ 2 = n + 1 := by omega
            have hsqrt_pos : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hn0)
            exact h ⟨Nat.sqrt n + 1, by omega, heq⟩
          rw [squareIndexCount_eq_nat_sqrt_sub, squareIndexCount_eq_nat_sqrt_sub, hsq_eq]
      rw [ite_eq_left h, hsq_succ]
      omega

private lemma filter_range_not_isSquareIdx_eq (n : ℕ) :
    ((List.range n).filter fun i ↦ decide (¬ ∃ k ∈ Finset.Icc 2 (i + 1), k ^ 2 = i + 1)) =
      (List.range (Nat.count (fun i ↦ ¬ isSquareIdx i) n)).map nthNonSquare := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih, Nat.count_succ, List.filter_cons, List.filter_nil]
    by_cases h : isSquareIdx n
    · have hc : ¬ (¬ ∃ k ∈ Finset.Icc 2 (n + 1), k ^ 2 = n + 1) :=
        not_not.mpr ((isSquareIdx_iff_mem_Icc n).mp h)
      have hnot : ¬ (¬ isSquareIdx n) := not_not.mpr h
      rw [decide_eq_false hc, ite_eq_right Bool.false_ne_true, List.append_nil, ite_eq_right hnot,
        add_zero]
    · have hc : ¬ ∃ k ∈ Finset.Icc 2 (n + 1), k ^ 2 = n + 1 :=
        mt (isSquareIdx_iff_mem_Icc n).mpr h
      rw [decide_eq_true hc, ite_eq_left rfl, ite_eq_left h, List.range_succ, List.map_append,
        List.map_singleton, nthNonSquare_count h]

/-- Sequence representation of `deleteSquareIndices ((List.range n).map α)`:
$\overline{(\alpha_0, \dots, \alpha_{n-1})} = (\alpha(\mathrm{nthNonSquare}(0)), \dots,
\alpha(\mathrm{nthNonSquare}(n - c(n) - 1)))$. -/
theorem deleteSquareIndices_eq_map_nthNonSquare (α : ℕ → ℕ) (n : ℕ) :
    deleteSquareIndices ((List.range n).map α) =
      (List.range (n - squareIndexCount n)).map (fun j ↦ α (nthNonSquare j)) := by
  rw [deleteSquareIndices_def, List.length_map, List.length_range,
    filter_range_not_isSquareIdx_eq]
  have hlen : Nat.count (fun i ↦ ¬ isSquareIdx i) n = n - squareIndexCount n := by
    have := count_not_isSquareIdx_add_squareIndexCount n
    omega
  rw [hlen, List.map_map]
  refine List.map_congr_left fun j hj ↦ ?_
  have hj_lt : j < Nat.count (fun i ↦ ¬ isSquareIdx i) n := by
    rw [List.mem_range] at hj
    omega
  have hlt_n : nthNonSquare j < n := (nthNonSquare_lt_iff_count_lt j n).mpr hj_lt
  simp [Function.comp_apply, hlt_n]

/-- Exact length of `deleteSquareIndices l`: $|\overline{l}| = |l| - c(|l|)$. -/
theorem deleteSquareIndices_length (l : List ℕ) :
    (deleteSquareIndices l).length = l.length - squareIndexCount l.length := by
  have hl_eq : l = (List.range l.length).map (fun i ↦ l[i]!) := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    have hi : i < l.length := by simpa using hi1
    simp [hi]
  conv_lhs => rw [hl_eq, deleteSquareIndices_eq_map_nthNonSquare]
  simp

/-- Boundedness of deleted prefixes: for any $l \in A_n(\eta, k_0)$, every entry of $\overline{l}$
belongs to $[m, M]$. -/
theorem deleteSquareIndices_mem_Icc {m M : ℕ} {η : ℝ} {k₀ n : ℕ} {l : List ℕ}
    (hl : l ∈ admissiblePrefixFrom m M η k₀ n) :
    ∀ a ∈ deleteSquareIndices l, m ≤ a ∧ a ≤ M := by
  rcases mem_admissiblePrefixFrom_iff.mp hl with ⟨_, hm_l, hdig⟩
  intro a ha
  rw [deleteSquareIndices_def, List.mem_map] at ha
  rcases ha with ⟨i, hi_filt, rfl⟩
  rw [List.mem_filter, List.mem_range] at hi_filt
  rcases hi_filt with ⟨hi_len, hi_pred⟩
  have hi_nonsq : ∀ k, 2 ≤ k → i + 1 ≠ k ^ 2 := by
    intro k hk2 heq
    apply of_decide_eq_true hi_pred
    exact (isSquareIdx_iff_mem_Icc i).mp ⟨k, hk2, heq.symm⟩
  have ha_mem : l[i] ∈ l := List.getElem_mem hi_len
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
  exact ⟨hm_l l[i] ha_mem, (hdig i hi_len).2 hi_nonsq⟩

/-- Interleaving a square-position sequence $\beta : \mathbb{N} \to \mathbb{N}$ ($k \ge 2 \mapsto$
value at $1$-based position $k^2$) and a non-square sequence $\gamma : \mathbb{N} \to \mathbb{N}$
into an infinite $0$-based digit sequence. -/
noncomputable def insertSquareSeq (β γ : ℕ → ℕ) (i : ℕ) : ℕ :=
  if isSquareIdx i then β (Nat.sqrt (i + 1)) else γ (Nat.count (fun r ↦ ¬ isSquareIdx r) i)

/-- Defining equation for `insertSquareSeq`. -/
theorem insertSquareSeq_def (β γ : ℕ → ℕ) (i : ℕ) :
    insertSquareSeq β γ i =
      if isSquareIdx i then β (Nat.sqrt (i + 1)) else γ (Nat.count (fun r ↦ ¬ isSquareIdx r) i) :=
  rfl

/-- Evaluation of `insertSquareSeq β γ` at square position $k^2 - 1$ ($k \ge 2$). -/
@[simp]
theorem insertSquareSeq_square_sub_one (β γ : ℕ → ℕ) {k : ℕ} (hk : 2 ≤ k) :
    insertSquareSeq β γ (k ^ 2 - 1) = β k := by
  have hk4 : 4 ≤ k ^ 2 := by nlinarith
  have hadd : k ^ 2 - 1 + 1 = k ^ 2 := by omega
  have hsq : isSquareIdx (k ^ 2 - 1) := ⟨k, hk, hadd.symm⟩
  rw [insertSquareSeq_def, ite_eq_left hsq, hadd, sq, Nat.sqrt_eq]

/-- Evaluation of `insertSquareSeq β γ` at non-square position `nthNonSquare j`. -/
@[simp]
theorem insertSquareSeq_nthNonSquare (β γ : ℕ → ℕ) (j : ℕ) :
    insertSquareSeq β γ (nthNonSquare j) = γ j := by
  rw [insertSquareSeq_def, ite_eq_right (not_isSquareIdx_nthNonSquare j), count_nthNonSquare]

/-- Lower bound `m ≤ insertSquareSeq β γ i` when `∀ k ≥ 2, m ≤ β k` and `∀ j, m ≤ γ j`. -/
theorem le_insertSquareSeq {m : ℕ} {β γ : ℕ → ℕ}
    (hβ : ∀ k, 2 ≤ k → m ≤ β k) (hγ : ∀ j, m ≤ γ j) (i : ℕ) :
    m ≤ insertSquareSeq β γ i := by
  rw [insertSquareSeq_def]
  split_ifs with h
  · rcases h with ⟨k, hk2, hk⟩
    have hsqrt : Nat.sqrt (i + 1) = k := by rw [← hk, sq, Nat.sqrt_eq]
    rw [hsqrt]
    exact hβ k hk2
  · exact hγ _

/-- Prefix deletion recovers `(List.range (n - squareIndexCount n)).map γ` on
`insertSquareSeq β γ`. -/
theorem deleteSquareIndices_map_insertSquareSeq (β γ : ℕ → ℕ) (n : ℕ) :
    deleteSquareIndices ((List.range n).map (insertSquareSeq β γ)) =
      (List.range (n - squareIndexCount n)).map γ := by
  rw [deleteSquareIndices_eq_map_nthNonSquare]
  refine List.map_congr_left fun j _ ↦ insertSquareSeq_nthNonSquare β γ j

end Papers.arxiv_2309_12662
