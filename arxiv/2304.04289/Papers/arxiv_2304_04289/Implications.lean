module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Ottolini, Stefan Steinerberger,
   "Concentration of hitting times in Erdős‐Rényi graphs", arXiv:2304.04289 (v2),
   https://arxiv.org/abs/2304.04289v2, DOI: https://doi.org/10.1002/jgt.23119. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04289.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Implications: Weighted Hitting Times, Stationary Hitting Times, Commute Times, and Resistance

This module formalizes the deterministic and high-probability implications of the hitting-time
concentration theorem of Ottolini and Steinerberger (`arXiv:2304.04289v2`) for general starting
measures, the stationary distribution, pairwise commute times, and electrical effective
resistances in Erdős–Rényi random graphs `G(Fin n, p)` (`0 < p < 1`) under standard Lean axioms:

1. **Weighted hitting times from arbitrary starting distributions**:
   `IsWellConcentratedAt.abs_measureHittingTime_sub_sum_formula_le`,
   `IsWellConcentratedAt.abs_measureHittingTime_sub_le`, and
   `tendsto_binomialRandom_measureHittingTime`, showing that for any probability distribution `μ`
   vanishing at the target vertex `v`, `H_{μ v}` concentrates around
   `2 |E| / deg(v) - 1 + (1 / p) ∑_{w ∈ B} μ(w)` within `O((log n)^(3/2) / √n)`.
2. **Stationary hitting-time expansion**:
   `IsWellConcentratedAt.abs_stationary_srwHittingTime_sub_le` and
   `tendsto_binomialRandom_stationary_srwHittingTime`, proving
   `H_{π v} = 2 |E| / deg(v) - 3 + 1 / p + O((log n)^(3/2) / √n)` uniformly in `v`.
3. **Commute times and effective resistances**:
   `IsWellConcentratedAt.abs_graphCommuteTime_sub_le`,
   `tendsto_binomialRandom_graphCommuteTime`,
   `IsWellConcentratedAt.abs_walkEffectiveResistance_sub_le`,
   `IsWellConcentratedAt.abs_effectiveResistance_sub_le`,
   `tendsto_binomialRandom_walkEffectiveResistance`, and
   `tendsto_binomialRandom_effectiveResistance`, establishing the `O((log n)^(3/2) / n^(5/2))`
   asymptotic expansion of `σ_{wv} = κ_{wv} / (2 |E|)` and bridging directly to
   `ProbabilityTheory.effectiveResistance G.unitConductance w v`.
4. **Concrete finite-graph benchmark**:
   `stationary_and_resistance_top_fin_three_benchmark` on `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

* `IsWellConcentratedAt.abs_measureHittingTime_sub_sum_formula_le`,
  `IsWellConcentratedAt.abs_measureHittingTime_sub_le`,
  `tendsto_binomialRandom_measureHittingTime`.
* `IsWellConcentratedAt.abs_stationary_srwHittingTime_sub_le`,
  `tendsto_binomialRandom_stationary_srwHittingTime`.
* `IsWellConcentratedAt.abs_graphCommuteTime_sub_le`,
  `tendsto_binomialRandom_graphCommuteTime`,
  `IsWellConcentratedAt.abs_walkEffectiveResistance_sub_le`,
  `IsWellConcentratedAt.abs_effectiveResistance_sub_le`,
  `tendsto_binomialRandom_walkEffectiveResistance`,
  `tendsto_binomialRandom_effectiveResistance`.
* `stationary_and_resistance_top_fin_three_benchmark`.

## Source correspondence

`main.tex` (`arXiv:2304.04289v2`):
* Section 1.1 & Section 1.2 (lines 80, 98, weighted hitting times `H_{μ v}`):
  `IsWellConcentratedAt.abs_measureHittingTime_sub_sum_formula_le`,
  `IsWellConcentratedAt.abs_measureHittingTime_sub_le`,
  `tendsto_binomialRandom_measureHittingTime`.
* Section 1.3 (lines 117–119, stationary hitting time `H_{π v}`):
  `IsWellConcentratedAt.abs_stationary_srwHittingTime_sub_le`,
  `tendsto_binomialRandom_stationary_srwHittingTime`.
* Section 1.3 (lines 120–130, commute time `κ_{wv}` and effective resistance `σ_{wv}`):
  `IsWellConcentratedAt.abs_graphCommuteTime_sub_le`,
  `tendsto_binomialRandom_graphCommuteTime`,
  `IsWellConcentratedAt.abs_walkEffectiveResistance_sub_le`,
  `IsWellConcentratedAt.abs_effectiveResistance_sub_le`,
  `tendsto_binomialRandom_walkEffectiveResistance`,
  `tendsto_binomialRandom_effectiveResistance`,
  `stationary_and_resistance_top_fin_three_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04289

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### 0. Elementary Real-Analysis and Graph-Sum Helpers -/

section Helpers

private noncomputable def hittingFormulaConst (p c_mix : ℝ) : ℝ :=
  1004 / p ^ 3 + 1184 / p ^ 2 + 180 / p +
    (8 / p + 2) * c_mix * (154 / p + 32 * c_mix + 1)

private lemma hittingFormulaConst_pos {p c_mix : ℝ} (hp0 : 0 < p) (hcmix : 0 ≤ c_mix) :
    0 < hittingFormulaConst p c_mix := by
  dsimp only [hittingFormulaConst]
  positivity

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.le_log_iff_exp_le hn_pos]
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [Real.exp_one_lt_d9]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · rw [show ((3 : ℝ) / 2) = (1 : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add hx_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma rpow_five_halves_eq_sq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.zero_rpow (by norm_num : ((5 : ℝ) / 2) ≠ 0)]
  · rw [show ((5 : ℝ) / 2) = (2 : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add hx_pos,
      show x ^ (2 : ℝ) = x ^ (2 : ℕ) by exact Real.rpow_natCast x 2, ← Real.sqrt_eq_rpow]

private lemma sqrt_log_div_sqrt_le_log_rpow_three_halves_div_sqrt {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) ≤
      (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
  have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [rpow_three_halves_eq_mul_sqrt (by linarith)]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hlog_ge

private lemma inv_natCast_le_log_rpow_three_halves_div_sqrt {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ))⁻¹ ≤ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_ge : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
    have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt h1
    rw [rpow_three_halves_eq_mul_sqrt (by linarith)]
    nlinarith
  calc ((n : ℝ))⁻¹ = 1 / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [Real.mul_self_sqrt hn_pos.le, one_div]
    _ ≤ 1 / (1 * Real.sqrt (n : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_pos.le)
    _ ≤ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
        rw [one_mul]
        exact div_le_div_of_nonneg_right hlog_ge hsqrt_pos.le

private lemma sqrt_log_div_cube_le_log_rpow_three_halves_div_rpow_five_halves
    {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ 3 ≤
      (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  rw [rpow_three_halves_eq_mul_sqrt (by linarith), rpow_five_halves_eq_sq_mul_sqrt hn_pos.le]
  have hcube : (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [Real.mul_self_sqrt hn_pos.le]; ring
  rw [hcube]
  calc Real.sqrt (Real.log (n : ℝ)) /
          ((n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)))
      ≤ Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * 1)) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_ge hsqrt_pos.le)
            (by positivity))
    _ ≤ (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) /
          ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
        rw [mul_one]
        exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_left (Real.sqrt_nonneg _) hlog_ge) (by positivity)

private lemma card_filter_adj_target {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter (fun w : V ↦ G.Adj w v)).card = (G.neighborSet v).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [mem_neighborSet, G.adj_comm]

private lemma exists_pos_tendsto_binomialRandom {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (Q : ℝ → ∀ n : ℕ, SimpleGraph (Fin n) → Prop) (f : ℝ → ℝ) (hf : ∀ c > 0, 0 < f c)
    (hQ : ∀ c_mix > 0, ∀ n : ℕ, 3 ≤ n →
      3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * (p : ℝ) ^ 2 / 2 →
      3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 1 ≤ (n : ℝ) * (1 - (p : ℝ)) / 2 →
      ∀ G : SimpleGraph (Fin n), IsWellConcentratedAt G (p : ℝ) c_mix → Q (f c_mix) n G) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real {G : SimpleGraph (Fin n) | Q C n G})
      atTop (nhds 1) := by
  obtain ⟨c_mix, hcmix, hlim⟩ := tendsto_binomialRandom_of_isWellConcentratedAt hp0 hp1
    (fun c_mix n G ↦ Q (f c_mix) n G) hQ
  exact ⟨f c_mix, hf c_mix hcmix, hlim⟩

private lemma sum_erase_mul_srwHittingTimeFormula {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (μ : V → ℝ) (v : V) :
    ∑ w ∈ Finset.univ.erase v, μ w * srwHittingTimeFormula G p w v =
      (∑ w ∈ Finset.univ.erase v, μ w) *
        (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1) +
      (1 / p) * ∑ w ∈ Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj w v), μ w := by
  let hA := 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1
  have hterm : ∀ w : V,
      μ w * srwHittingTimeFormula G p w v =
        μ w * hA + if ¬ G.Adj w v then (1 / p) * μ w else 0 := fun w ↦ by
    by_cases hadj : G.Adj w v
    · rw [srwHittingTimeFormula_of_adj hadj, ite_eq_right (not_not.mpr hadj), add_zero]
    · rw [srwHittingTimeFormula_of_not_adj hadj, ite_eq_left hadj]; ring
  have hset : (Finset.univ.erase v).filter (fun w ↦ ¬ G.Adj w v) =
      Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj w v) := by
    ext w; simp
  calc ∑ w ∈ Finset.univ.erase v, μ w * srwHittingTimeFormula G p w v
      = ∑ w ∈ Finset.univ.erase v,
          (μ w * hA + if ¬ G.Adj w v then (1 / p) * μ w else 0) :=
        Finset.sum_congr rfl fun w _ ↦ hterm w
    _ = (∑ w ∈ Finset.univ.erase v, μ w) * hA +
          ∑ w ∈ (Finset.univ.erase v).filter (fun w ↦ ¬ G.Adj w v), (1 / p) * μ w := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_filter]
    _ = (∑ w ∈ Finset.univ.erase v, μ w) * hA +
          (1 / p) * ∑ w ∈ Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj w v), μ w := by
        rw [← Finset.mul_sum, hset]

end Helpers

/-! ### 1. Weighted Hitting Times from Arbitrary Starting Distributions -/

section MeasureHittingTime

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p c_mix : ℝ}

/-- **Deterministic weighted hitting-time concentration around the shell formula**: for any
target vertex `v` and any probability weight vector `μ : Fin n → ℝ` (`0 ≤ μ` and `∑ w, μ w = 1`)
on a well-concentrated graph, `measureHittingTime G μ v` concentrates around
`∑_{w ≠ v} μ(w) srwHittingTimeFormula G p w v` within `O((log n)^(3/2) / √n)`. -/
theorem IsWellConcentratedAt.abs_measureHittingTime_sub_sum_formula_le
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    (v : Fin n) {μ : Fin n → ℝ} (hμ_nn : ∀ w : Fin n, 0 ≤ μ w)
    (hμ_sum : ∑ w : Fin n, μ w = 1) :
    |measureHittingTime G μ v -
        ∑ w ∈ Finset.univ.erase v, μ w * srwHittingTimeFormula G p w v| ≤
      (1004 / p ^ 3 + 1184 / p ^ 2 + 180 / p +
          (8 / p + 2) * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  let E_n := (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)
  have hE_nn : 0 ≤ hittingFormulaConst p c_mix * E_n := by
    have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
    exact mul_nonneg (hittingFormulaConst_pos hp0 hcmix).le
      (div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _))
  have hsplit : measureHittingTime G μ v =
      ∑ w ∈ Finset.univ.erase v, μ w * srwHittingTime G w v := by
    rw [measureHittingTime_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      srwHittingTime_self, mul_zero, zero_add]
  have herase_le : ∑ w ∈ Finset.univ.erase v, μ w ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg hμ_nn).trans_eq hμ_sum
  rw [hsplit, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc |∑ w ∈ Finset.univ.erase v,
          μ w * (srwHittingTime G w v - srwHittingTimeFormula G p w v)|
      ≤ ∑ w ∈ Finset.univ.erase v,
          |μ w * (srwHittingTime G w v - srwHittingTimeFormula G p w v)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w ∈ Finset.univ.erase v,
          μ w * |srwHittingTime G w v - srwHittingTimeFormula G p w v| :=
        Finset.sum_congr rfl fun w _ ↦ by rw [abs_mul, abs_of_nonneg (hμ_nn w)]
    _ ≤ ∑ w ∈ Finset.univ.erase v, μ w * (hittingFormulaConst p c_mix * E_n) :=
        Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left
          (hG.abs_srwHittingTime_sub_srwHittingTimeFormula_le hn hp0 hp1 hcmix hrad
            (Finset.ne_of_mem_erase hw))
          (hμ_nn w)
    _ = (∑ w ∈ Finset.univ.erase v, μ w) * (hittingFormulaConst p c_mix * E_n) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (hittingFormulaConst p c_mix * E_n) :=
        mul_le_mul_of_nonneg_right herase_le hE_nn
    _ = _ := by dsimp only [hittingFormulaConst, E_n]; ring

/-- **Deterministic weighted hitting-time formula for starting measures supported away from `v`**:
for any probability weight vector `μ : Fin n → ℝ` with `μ v = 0` on a well-concentrated graph,
`measureHittingTime G μ v` concentrates around
`2 |E| / deg(v) - 1 + (1 / p) * ∑_{w ∈ B} μ(w)` within `O((log n)^(3/2) / √n)`. -/
theorem IsWellConcentratedAt.abs_measureHittingTime_sub_le [DecidableRel G.Adj]
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    (v : Fin n) {μ : Fin n → ℝ} (hμ_nn : ∀ w : Fin n, 0 ≤ μ w)
    (hμ_sum : ∑ w : Fin n, μ w = 1) (hμ_v : μ v = 0) :
    |measureHittingTime G μ v -
        (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 +
          (1 / p) * ∑ w ∈ Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj w v), μ w)| ≤
      (1004 / p ^ 3 + 1184 / p ^ 2 + 180 / p +
          (8 / p + 2) * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  have herase_sum : ∑ w ∈ Finset.univ.erase v, μ w = 1 := by
    have h := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ v)
    linarith
  have hform : ∑ w ∈ Finset.univ.erase v, μ w * srwHittingTimeFormula G p w v =
      2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 +
        (1 / p) * ∑ w ∈ Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj w v), μ w := by
    rw [sum_erase_mul_srwHittingTimeFormula G p μ v, herase_sum, one_mul]
  rw [← hform]
  exact hG.abs_measureHittingTime_sub_sum_formula_le hn hp0 hp1 hcmix hrad v hμ_nn hμ_sum

/-- **High-probability weighted hitting-time formula in `G(Fin n, p)`**: for fixed `0 < (p : ℝ)`
and `(p : ℝ) < 1`, there exists `C > 0` such that with probability tending to `1` as `n → ∞`,
`G` is connected, every vertex has positive degree, and for every target vertex `v` and every
probability distribution `μ : Fin n → ℝ` with `μ v = 0`, `measureHittingTime G μ v` concentrates
around `2 |E| / deg(v) - 1 + (1 / p) * ∑_{w ∈ B} μ(w)` within `C * ((log n)^(3/2) / √n)`. -/
theorem tendsto_binomialRandom_measureHittingTime {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          G.Connected ∧ (∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧
          ∀ (v : Fin n) (μ : Fin n → ℝ),
            (∀ w : Fin n, 0 ≤ μ w) → ∑ w : Fin n, μ w = 1 → μ v = 0 →
            |measureHittingTime G μ v -
                (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 +
                  (1 / (p : ℝ)) *
                    ∑ w : Fin n, Set.indicator {w : Fin n | w ≠ v ∧ ¬ G.Adj w v} μ w)| ≤
              C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ))})
      atTop (nhds 1) := by
  refine exists_pos_tendsto_binomialRandom hp0 hp1 _
    (hittingFormulaConst (p : ℝ))
    (fun _ hc ↦ hittingFormulaConst_pos hp0 hc.le)
    (fun c_mix hcmix n hn hrad _ G hG ↦ by
      classical
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨hG.connected, fun u ↦ Nat.succ_le_of_lt (by
        exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * (p : ℝ) / 2)
          (hG.ncard_neighborSet_ge hp0 p.2.2 hrad u)),
        fun v μ hμ_nn hμ_sum hμ_v ↦ ?_⟩
      have hind : (∑ w : Fin n, Set.indicator {w : Fin n | w ≠ v ∧ ¬ G.Adj w v} μ w) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ w ≠ v ∧ ¬ G.Adj w v), μ w := by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_ite,
          Finset.sum_const_zero, add_zero]
      rw [hind]
      exact hG.abs_measureHittingTime_sub_le hn hp0 p.2.2 hcmix.le hrad v hμ_nn hμ_sum hμ_v)

end MeasureHittingTime

/-! ### 2. Stationary Hitting-Time Asymptotics -/

section StationaryHittingTime

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p c_mix : ℝ}

private lemma abs_sum_adj_srwStationaryDist_sub_le [DecidableRel G.Adj]
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) (v : Fin n) :
    |(∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ G.Adj w v), srwStationaryDist G w) - p| ≤
      26 * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h2E_lo := hG.two_mul_ncard_edgeSet_ge hn hp0 hp1 hrad
  have h2E_pos : 0 < 2 * (G.edgeSet.ncard : ℝ) := lt_of_lt_of_le (by positivity) h2E_lo
  let A := Finset.univ.filter (fun w : Fin n ↦ G.Adj w v)
  have hA_card : (A.card : ℝ) = ((G.neighborSet v).ncard : ℝ) := by
    exact_mod_cast card_filter_adj_target G v
  have hsum_eq : (∑ w ∈ A, srwStationaryDist G w) =
      (∑ w ∈ A, ((G.neighborSet w).ncard : ℝ)) / (2 * (G.edgeSet.ncard : ℝ)) := by
    simp_rw [srwStationaryDist_def, div_eq_mul_inv]
    rw [← Finset.sum_mul]
  have hdeg_sum_dev : |(∑ w ∈ A, ((G.neighborSet w).ncard : ℝ)) - (n : ℝ) ^ 2 * p ^ 2| ≤
      9 * p * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hd1 : |(∑ w ∈ A, ((G.neighborSet w).ncard : ℝ)) -
          ((G.neighborSet v).ncard : ℝ) * ((n : ℝ) * p)| ≤
        6 * p * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      have hlin : (∑ w ∈ A, ((G.neighborSet w).ncard : ℝ)) -
            ((G.neighborSet v).ncard : ℝ) * ((n : ℝ) * p) =
          ∑ w ∈ A, (((G.neighborSet w).ncard : ℝ) - (n : ℝ) * p) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hA_card]
      rw [hlin]
      calc |∑ w ∈ A, (((G.neighborSet w).ncard : ℝ) - (n : ℝ) * p)|
          ≤ ∑ w ∈ A, |((G.neighborSet w).ncard : ℝ) - (n : ℝ) * p| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ A, (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
            Finset.sum_le_sum fun w _ ↦ hG.abs_ncard_neighborSet_sub_le w
        _ = ((G.neighborSet v).ncard : ℝ) * (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hA_card]
        _ ≤ (2 * (n : ℝ) * p) * (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (hG.ncard_neighborSet_le hp0 hp1 hrad v) (by positivity)
        _ = 6 * p * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by ring
    have hd2 : |((G.neighborSet v).ncard : ℝ) * ((n : ℝ) * p) - (n : ℝ) ^ 2 * p ^ 2| ≤
        3 * p * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [show ((G.neighborSet v).ncard : ℝ) * ((n : ℝ) * p) - (n : ℝ) ^ 2 * p ^ 2 =
        ((n : ℝ) * p) * (((G.neighborSet v).ncard : ℝ) - (n : ℝ) * p) by ring,
        abs_mul, abs_of_pos (by positivity)]
      calc ((n : ℝ) * p) * |((G.neighborSet v).ncard : ℝ) - (n : ℝ) * p|
          ≤ ((n : ℝ) * p) * (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (hG.abs_ncard_neighborSet_sub_le v) (by positivity)
        _ = 3 * p * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by ring
    have htri := abs_sub_le (∑ w ∈ A, ((G.neighborSet w).ncard : ℝ))
      (((G.neighborSet v).ncard : ℝ) * ((n : ℝ) * p)) ((n : ℝ) ^ 2 * p ^ 2)
    exact (htri.trans (add_le_add hd1 hd2)).trans_eq (by ring)
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt (by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hlog : 0 ≤ Real.log (n : ℝ) := by linarith [one_le_log_of_three_le hn]
      nlinarith)
  have hnum : |((∑ w ∈ A, ((G.neighborSet w).ncard : ℝ)) - (n : ℝ) ^ 2 * p ^ 2) -
        p * (2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * p)| ≤
      13 * p * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have he := mul_le_mul_of_nonneg_left hG.abs_two_mul_ncard_edgeSet_sub_le hp0.le
    have he' : p * (4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) ≤
        4 * p * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 4 * p * (n : ℝ) by positivity)
      linarith
    calc _ ≤ |(∑ w ∈ A, ((G.neighborSet w).ncard : ℝ)) - (n : ℝ) ^ 2 * p ^ 2| +
              |p * (2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * p)| := abs_sub _ _
      _ = |(∑ w ∈ A, ((G.neighborSet w).ncard : ℝ)) - (n : ℝ) ^ 2 * p ^ 2| +
            p * |2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * p| := by
          rw [abs_mul, abs_of_pos hp0]
      _ ≤ 9 * p * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
            p * (4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
          add_le_add hdeg_sum_dev he
      _ ≤ 13 * p * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by linarith
  have hE_pos : 0 < (G.edgeSet.ncard : ℝ) := by linarith
  have hquot : (∑ w ∈ A, srwStationaryDist G w) - p =
      (((∑ w ∈ A, ((G.neighborSet w).ncard : ℝ)) - (n : ℝ) ^ 2 * p ^ 2) -
        p * (2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * p)) /
        (2 * (G.edgeSet.ncard : ℝ)) := by
    rw [hsum_eq]; field_simp [hE_pos.ne']; ring
  change |(∑ w ∈ A, srwStationaryDist G w) - p| ≤ _
  rw [hquot, abs_div, abs_of_pos h2E_pos]
  calc _ ≤ (13 * p * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) /
            ((n : ℝ) ^ 2 * p / 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) h2E_lo
    _ = 26 * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
        rw [Real.sqrt_mul hn_pos.le]; field_simp [hn_pos.ne', hp0.ne', hsqrt_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]; ring

/-- **Deterministic stationary hitting-time asymptotic**: on a well-concentrated graph, for every
vertex `v : Fin n`, the hitting time `measureHittingTime G (srwStationaryDist G) v` started from
the stationary distribution `π` concentrates around `2 |E| / deg(v) - 3 + 1 / p` within
`O((log n)^(3/2) / √n)`. -/
theorem IsWellConcentratedAt.abs_stationary_srwHittingTime_sub_le
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) (v : Fin n) :
    |measureHittingTime G (srwStationaryDist G) v -
        (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 3 + 1 / p)| ≤
      (1004 / p ^ 3 + 1184 / p ^ 2 + 210 / p +
          (8 / p + 2) * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2E_lo := hG.two_mul_ncard_edgeSet_ge hn hp0 hp1 hrad
  have h2E_pos : 0 < 2 * (G.edgeSet.ncard : ℝ) := lt_of_lt_of_le (by positivity) h2E_lo
  have hE_pos : 0 < (G.edgeSet.ncard : ℝ) := by linarith
  have hedge : 1 ≤ G.edgeSet.ncard := Nat.succ_le_of_lt (Nat.cast_pos.mp hE_pos)
  have hdv_pos : 0 < ((G.neighborSet v).ncard : ℝ) :=
    lt_of_lt_of_le (by positivity) (hG.ncard_neighborSet_ge hp0 hp1 hrad v)
  have hπ_sum : ∑ w : Fin n, srwStationaryDist G w = 1 := sum_srwStationaryDist hedge
  have hbase := hG.abs_measureHittingTime_sub_sum_formula_le hn hp0 hp1 hcmix hrad v
    (srwStationaryDist_nonneg G) hπ_sum
  let A := Finset.univ.filter (fun w : Fin n ↦ G.Adj w v)
  let B := Finset.univ.filter (fun w : Fin n ↦ w ≠ v ∧ ¬ G.Adj w v)
  have herase_sum : ∑ w ∈ Finset.univ.erase v, srwStationaryDist G w =
      1 - srwStationaryDist G v := by
    have h := Finset.add_sum_erase Finset.univ (srwStationaryDist G) (Finset.mem_univ v)
    linarith
  have hB_sum : ∑ w ∈ B, srwStationaryDist G w =
      1 - srwStationaryDist G v - ∑ w ∈ A, srwStationaryDist G w := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase v)
      (fun w : Fin n ↦ G.Adj w v) (srwStationaryDist G)).symm
    have hA_eq : (Finset.univ.erase v).filter (fun w : Fin n ↦ G.Adj w v) = A := by
      ext w
      simp only [A, Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
    have hB_eq : (Finset.univ.erase v).filter (fun w : Fin n ↦ ¬ G.Adj w v) = B := by
      ext w
      simp only [B, Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, true_and, and_true]
    rw [herase_sum, hA_eq, hB_eq] at hpart
    linarith
  have hπv_mul : srwStationaryDist G v *
      (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)) = 1 := by
    rw [srwStationaryDist_def]
    field_simp [hE_pos.ne', hdv_pos.ne']
  have hform_diff :
      (∑ w ∈ Finset.univ.erase v, srwStationaryDist G w * srwHittingTimeFormula G p w v) -
        (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 3 + 1 / p) =
      (1 - 1 / p) * srwStationaryDist G v -
        (1 / p) * ((∑ w ∈ A, srwStationaryDist G w) - p) := by
    rw [sum_erase_mul_srwHittingTimeFormula G p (srwStationaryDist G) v, herase_sum]
    change (1 - srwStationaryDist G v) *
        (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1) +
      (1 / p) * (∑ w ∈ B, srwStationaryDist G w) -
      (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 3 + 1 / p) = _
    rw [hB_sum]
    have hprod : (1 - srwStationaryDist G v) *
        (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1) =
        2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 2 +
          srwStationaryDist G v := by
      linear_combination -hπv_mul
    rw [hprod]
    field_simp [hp0.ne']
    ring
  let E_n := (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)
  have hπv_le : srwStationaryDist G v ≤ 4 * ((n : ℝ))⁻¹ := by
    rw [srwStationaryDist_def]
    calc ((G.neighborSet v).ncard : ℝ) / (2 * (G.edgeSet.ncard : ℝ))
        ≤ (2 * (n : ℝ) * p) / ((n : ℝ) ^ 2 * p / 2) :=
          div_le_div₀ (by positivity) (hG.ncard_neighborSet_le hp0 hp1 hrad v)
            (by positivity) h2E_lo
      _ = 4 * ((n : ℝ))⁻¹ := by field_simp [hn_pos.ne', hp0.ne']; ring
  have ht1 : |(1 - 1 / p) * srwStationaryDist G v| ≤ (4 / p) * E_n := by
    have h1p : |1 - 1 / p| ≤ 1 / p := by
      have hge : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [abs_mul, abs_of_nonneg (srwStationaryDist_nonneg G v)]
    calc |1 - 1 / p| * srwStationaryDist G v
        ≤ (1 / p) * (4 * ((n : ℝ))⁻¹) :=
          mul_le_mul h1p hπv_le (srwStationaryDist_nonneg G v) (by positivity)
      _ = (4 / p) * ((n : ℝ))⁻¹ := by ring
      _ ≤ (4 / p) * E_n := mul_le_mul_of_nonneg_left
          (inv_natCast_le_log_rpow_three_halves_div_sqrt hn) (by positivity)
  have ht2 : |(1 / p) * ((∑ w ∈ A, srwStationaryDist G w) - p)| ≤ (26 / p) * E_n := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (1 / p) * |(∑ w ∈ A, srwStationaryDist G w) - p|
        ≤ (1 / p) * (26 * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (abs_sum_adj_srwStationaryDist_sub_le hG hn hp0 hp1 hrad v) (by positivity)
      _ = (26 / p) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by ring
      _ ≤ (26 / p) * E_n := mul_le_mul_of_nonneg_left
          (sqrt_log_div_sqrt_le_log_rpow_three_halves_div_sqrt hn) (by positivity)
  have htail : |(∑ w ∈ Finset.univ.erase v,
        srwStationaryDist G w * srwHittingTimeFormula G p w v) -
      (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 3 + 1 / p)| ≤
      (30 / p) * E_n := by
    rw [hform_diff]
    exact ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
  have htri := abs_sub_le (measureHittingTime G (srwStationaryDist G) v)
    (∑ w ∈ Finset.univ.erase v, srwStationaryDist G w * srwHittingTimeFormula G p w v)
    (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 3 + 1 / p)
  exact (htri.trans (add_le_add hbase htail)).trans_eq (by dsimp only [E_n]; ring)

/-- **High-probability stationary hitting-time asymptotic in `G(Fin n, p)`**: for fixed
`0 < (p : ℝ)` and `(p : ℝ) < 1`, there exists `C > 0` such that with probability tending to `1`
as `n → ∞`, `G` is connected, `1 ≤ G.edgeSet.ncard`, all vertex degrees are positive, and
`measureHittingTime G (srwStationaryDist G) v` concentrates around
`2 |E| / deg(v) - 3 + 1 / p` within `C * ((log n)^(3/2) / √n)` uniformly in `v`. -/
theorem tendsto_binomialRandom_stationary_srwHittingTime {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          G.Connected ∧ 1 ≤ G.edgeSet.ncard ∧
          (∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧
          ∀ v : Fin n,
            |measureHittingTime G (srwStationaryDist G) v -
                (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 3 +
                  1 / (p : ℝ))| ≤
              C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ))})
      atTop (nhds 1) := by
  refine exists_pos_tendsto_binomialRandom hp0 hp1 _
    (fun c_mix ↦ 1004 / (p : ℝ) ^ 3 + 1184 / (p : ℝ) ^ 2 + 210 / (p : ℝ) +
      (8 / (p : ℝ) + 2) * c_mix * (154 / (p : ℝ) + 32 * c_mix + 1))
    (fun _ _ ↦ by positivity)
    (fun c_mix hcmix n hn hrad _ G hG ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2E_lo := hG.two_mul_ncard_edgeSet_ge hn hp0 p.2.2 hrad
      have hedge : 1 ≤ G.edgeSet.ncard := by
        have hpos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) :=
          by linarith [show (0 : ℝ) < (n : ℝ) ^ 2 * (p : ℝ) / 2 by positivity]
        exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
      refine ⟨hG.connected, hedge, fun u ↦ Nat.succ_le_of_lt (by
        exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * (p : ℝ) / 2)
          (hG.ncard_neighborSet_ge hp0 p.2.2 hrad u)),
        fun v ↦ hG.abs_stationary_srwHittingTime_sub_le hn hp0 p.2.2 hcmix.le hrad v⟩)

end StationaryHittingTime

/-! ### 3. Commute-Time and Effective-Resistance Asymptotics -/

section CommuteAndResistance

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p c_mix : ℝ}

/-- **Deterministic commute-time asymptotic**: for distinct vertices `w ≠ v` in a
well-concentrated graph, `graphCommuteTime G w v` concentrates around
`2 |E| (deg(v)⁻¹ + deg(w)⁻¹) + 2 * (if G.Adj w v then -1 else -1 + 1 / p)` within
`O((log n)^(3/2) / √n)`. -/
theorem IsWellConcentratedAt.abs_graphCommuteTime_sub_le [DecidableRel G.Adj]
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |graphCommuteTime G w v -
        (2 * (G.edgeSet.ncard : ℝ) *
            (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹) +
          2 * if G.Adj w v then (-1 : ℝ) else -1 + 1 / p)| ≤
      (2008 / p ^ 3 + 2368 / p ^ 2 + 360 / p +
          (16 / p + 4) * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  have h1 := hG.abs_srwHittingTime_sub_srwHittingTimeFormula_le hn hp0 hp1 hcmix hrad hwv
  have h2 := hG.abs_srwHittingTime_sub_srwHittingTimeFormula_le hn hp0 hp1 hcmix hrad hwv.symm
  have hsum_form : srwHittingTimeFormula G p w v + srwHittingTimeFormula G p v w =
      2 * (G.edgeSet.ncard : ℝ) *
          (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹) +
        2 * if G.Adj w v then (-1 : ℝ) else -1 + 1 / p := by
    by_cases hadj : G.Adj w v
    · rw [srwHittingTimeFormula_of_adj hadj, srwHittingTimeFormula_of_adj hadj.symm,
        ite_eq_left hadj]
      ring
    · have hnadj' : ¬ G.Adj v w := fun h ↦ hadj h.symm
      rw [srwHittingTimeFormula_of_not_adj hadj, srwHittingTimeFormula_of_not_adj hnadj',
        ite_eq_right hadj]
      ring
  rw [graphCommuteTime_def, ← hsum_form,
    show srwHittingTime G w v + srwHittingTime G v w -
        (srwHittingTimeFormula G p w v + srwHittingTimeFormula G p v w) =
      (srwHittingTime G w v - srwHittingTimeFormula G p w v) +
        (srwHittingTime G v w - srwHittingTimeFormula G p v w) by ring]
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- **High-probability commute-time asymptotic in `G(Fin n, p)`**: for fixed `0 < (p : ℝ)` and
`(p : ℝ) < 1`, there exists `C > 0` such that with probability tending to `1` as `n → ∞`, `G` is
connected, all vertex degrees are positive, and `graphCommuteTime G w v` concentrates around
`2 |E| (deg(v)⁻¹ + deg(w)⁻¹) + 2 * (if G.Adj w v then -1 else -1 + 1 / p)` within
`C * ((log n)^(3/2) / √n)` uniformly over all distinct pairs `w ≠ v`. -/
theorem tendsto_binomialRandom_graphCommuteTime {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          G.Connected ∧ (∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧
          ∀ v w : Fin n, w ≠ v →
            (G.Adj w v →
              |graphCommuteTime G w v -
                  (2 * (G.edgeSet.ncard : ℝ) *
                      (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹) +
                    2 * (-1 : ℝ))| ≤
                C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ))) ∧
            (¬ G.Adj w v →
              |graphCommuteTime G w v -
                  (2 * (G.edgeSet.ncard : ℝ) *
                      (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹) +
                    2 * (-1 + 1 / (p : ℝ)))| ≤
                C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)))})
      atTop (nhds 1) := by
  refine exists_pos_tendsto_binomialRandom hp0 hp1 _
    (fun c_mix ↦ 2 * hittingFormulaConst (p : ℝ) c_mix)
    (fun _ hc ↦ mul_pos zero_lt_two (hittingFormulaConst_pos hp0 hc.le))
    (fun c_mix hcmix n hn hrad _ G hG ↦ by
      classical
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨hG.connected, fun u ↦ Nat.succ_le_of_lt (by
        exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * (p : ℝ) / 2)
          (hG.ncard_neighborSet_ge hp0 p.2.2 hrad u)),
        fun v w hwv ↦ ⟨fun hadj ↦ ?_, fun hnadj ↦ ?_⟩⟩
      · have hres := hG.abs_graphCommuteTime_sub_le hn hp0 p.2.2 hcmix.le hrad hwv
        rw [ite_eq_left hadj] at hres
        exact hres.trans_eq (by dsimp only [hittingFormulaConst]; ring)
      · have hres := hG.abs_graphCommuteTime_sub_le hn hp0 p.2.2 hcmix.le hrad hwv
        rw [ite_eq_right hnadj] at hres
        exact hres.trans_eq (by dsimp only [hittingFormulaConst]; ring))

/-- **Deterministic walk-normalized effective-resistance asymptotic**: for distinct vertices
`w ≠ v` in a well-concentrated graph, `walkEffectiveResistance G w v` concentrates around
`deg(v)⁻¹ + deg(w)⁻¹ + (2 / (n ^ 2 * p)) * (if G.Adj v w then -1 else -1 + 1 / p)` within
`O((log n)^(3/2) / n^(5/2))`. -/
theorem IsWellConcentratedAt.abs_walkEffectiveResistance_sub_le [DecidableRel G.Adj]
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |walkEffectiveResistance G w v -
        (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹ +
          (2 / ((n : ℝ) ^ 2 * p)) * if G.Adj v w then (-1 : ℝ) else -1 + 1 / p)| ≤
      (4016 / p ^ 4 + 4752 / p ^ 3 + 720 / p ^ 2 +
          (32 / p ^ 2 + 8 / p) * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((5 : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h2E_lo := hG.two_mul_ncard_edgeSet_ge hn hp0 hp1 hrad
  have h2E_pos : 0 < 2 * (G.edgeSet.ncard : ℝ) := lt_of_lt_of_le (by positivity) h2E_lo
  have hE_pos : 0 < (G.edgeSet.ncard : ℝ) := by linarith
  let s : ℝ := if G.Adj v w then (-1 : ℝ) else -1 + 1 / p
  have hs_symm : (if G.Adj w v then (-1 : ℝ) else -1 + 1 / p) = s := by
    dsimp only [s]; simp only [G.adj_comm]
  let κ₀ : ℝ := 2 * (G.edgeSet.ncard : ℝ) *
      (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹) + 2 * s
  have hsplit : walkEffectiveResistance G w v -
        (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹ +
          (2 / ((n : ℝ) ^ 2 * p)) * s) =
      (graphCommuteTime G w v - κ₀) / (2 * (G.edgeSet.ncard : ℝ)) +
        (2 * s) * ((2 * (G.edgeSet.ncard : ℝ))⁻¹ - ((n : ℝ) ^ 2 * p)⁻¹) := by
    rw [walkEffectiveResistance_def]
    dsimp only [κ₀]
    field_simp [hE_pos.ne', hn_pos.ne', hp0.ne']
    ring
  let R_n := (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((5 : ℝ) / 2)
  have hκ_bound : |graphCommuteTime G w v - κ₀| ≤
      (2 * hittingFormulaConst p c_mix) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
    have h := hG.abs_graphCommuteTime_sub_le hn hp0 hp1 hcmix hrad hwv
    rw [hs_symm] at h
    exact h.trans_eq (by dsimp only [hittingFormulaConst]; ring)
  have ht1 : |(graphCommuteTime G w v - κ₀) / (2 * (G.edgeSet.ncard : ℝ))| ≤
      (4 * hittingFormulaConst p c_mix / p) * R_n := by
    rw [abs_div, abs_of_pos h2E_pos]
    calc |graphCommuteTime G w v - κ₀| / (2 * (G.edgeSet.ncard : ℝ))
        ≤ ((2 * hittingFormulaConst p c_mix) *
            ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ))) /
            ((n : ℝ) ^ 2 * p / 2) :=
          div_le_div₀ (by
            have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
            exact mul_nonneg (mul_nonneg zero_le_two (hittingFormulaConst_pos hp0 hcmix).le)
              (div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _)))
            hκ_bound (by positivity) h2E_lo
      _ = (4 * hittingFormulaConst p c_mix / p) * R_n := by
          dsimp only [R_n]
          rw [rpow_five_halves_eq_sq_mul_sqrt hn_pos.le]
          field_simp [hn_pos.ne', hp0.ne', hsqrt_pos.ne']
          ring
  have hs_abs : |2 * s| ≤ 2 / p := by
    have h1p : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
    have hs1 : |s| ≤ 1 / p := by
      dsimp only [s]
      split_ifs
      · rw [abs_neg, abs_one]; exact h1p
      · rw [abs_of_nonneg (by linarith)]; linarith
    rw [abs_mul, abs_of_pos zero_lt_two]
    calc 2 * |s| ≤ 2 * (1 / p) := mul_le_mul_of_nonneg_left hs1 zero_le_two
      _ = 2 / p := by ring
  have hinv_diff : |(2 * (G.edgeSet.ncard : ℝ))⁻¹ - ((n : ℝ) ^ 2 * p)⁻¹| ≤
      (8 / p ^ 2) * R_n := by
    have hnp_pos : 0 < (n : ℝ) ^ 2 * p := by positivity
    have hdiff : (2 * (G.edgeSet.ncard : ℝ))⁻¹ - ((n : ℝ) ^ 2 * p)⁻¹ =
        ((n : ℝ) ^ 2 * p - 2 * (G.edgeSet.ncard : ℝ)) /
          ((2 * (G.edgeSet.ncard : ℝ)) * ((n : ℝ) ^ 2 * p)) := by
      field_simp [hE_pos.ne', hn_pos.ne', hp0.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos h2E_pos hnp_pos), abs_sub_comm]
    calc |2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * p| /
            ((2 * (G.edgeSet.ncard : ℝ)) * ((n : ℝ) ^ 2 * p))
        ≤ (4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) /
            (((n : ℝ) ^ 2 * p / 2) * ((n : ℝ) ^ 2 * p)) :=
          div_le_div₀ (by positivity) hG.abs_two_mul_ncard_edgeSet_sub_le (by positivity)
            (mul_le_mul_of_nonneg_right h2E_lo hnp_pos.le)
      _ = (8 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ 3) := by
          field_simp [hn_pos.ne', hp0.ne']; ring
      _ ≤ (8 / p ^ 2) * R_n := mul_le_mul_of_nonneg_left
          (sqrt_log_div_cube_le_log_rpow_three_halves_div_rpow_five_halves hn) (by positivity)
  have ht2 : |(2 * s) * ((2 * (G.edgeSet.ncard : ℝ))⁻¹ - ((n : ℝ) ^ 2 * p)⁻¹)| ≤
      (16 / p ^ 3) * R_n := by
    rw [abs_mul]
    calc |2 * s| * |(2 * (G.edgeSet.ncard : ℝ))⁻¹ - ((n : ℝ) ^ 2 * p)⁻¹|
        ≤ (2 / p) * ((8 / p ^ 2) * R_n) :=
          mul_le_mul hs_abs hinv_diff (abs_nonneg _) (by positivity)
      _ = (16 / p ^ 3) * R_n := by ring
  change |walkEffectiveResistance G w v -
      (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹ +
        (2 / ((n : ℝ) ^ 2 * p)) * s)| ≤ _
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq
    (by dsimp only [hittingFormulaConst, R_n]; field_simp [hp0.ne']; ring)

/-- **Deterministic electrical effective-resistance asymptotic**: for distinct vertices `w ≠ v` in
a well-concentrated graph, `ProbabilityTheory.effectiveResistance G.unitConductance w v`
concentrates around
`deg(v)⁻¹ + deg(w)⁻¹ + (2 / (n ^ 2 * p)) * (if G.Adj v w then -1 else -1 + 1 / p)` within
`O((log n)^(3/2) / n^(5/2))`. -/
theorem IsWellConcentratedAt.abs_effectiveResistance_sub_le [DecidableRel G.Adj]
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |effectiveResistance G.unitConductance w v -
        (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹ +
          (2 / ((n : ℝ) ^ 2 * p)) * if G.Adj v w then (-1 : ℝ) else -1 + 1 / p)| ≤
      (4016 / p ^ 4 + 4752 / p ^ 3 + 720 / p ^ 2 +
          (32 / p ^ 2 + 8 / p) * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((5 : ℝ) / 2)) := by
  rw [← walkEffectiveResistance_eq_effectiveResistance hG.connected hwv]
  exact hG.abs_walkEffectiveResistance_sub_le hn hp0 hp1 hcmix hrad hwv

/-- **High-probability walk-normalized effective-resistance asymptotic in `G(Fin n, p)`**: for
fixed `0 < (p : ℝ)` and `(p : ℝ) < 1`, there exists `C > 0` such that with probability tending to
`1` as `n → ∞`, `G` is connected, `1 ≤ G.edgeSet.ncard`, all vertex degrees are positive, and
`walkEffectiveResistance G w v` satisfies the `O((log n)^(3/2) / n^(5/2))` asymptotic expansion
uniformly over all distinct pairs `w ≠ v`. -/
theorem tendsto_binomialRandom_walkEffectiveResistance {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          G.Connected ∧ 1 ≤ G.edgeSet.ncard ∧
          (∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧
          ∀ v w : Fin n, w ≠ v →
            (G.Adj v w →
              |walkEffectiveResistance G w v -
                  (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹ +
                    (2 / ((n : ℝ) ^ 2 * (p : ℝ))) * (-1 : ℝ))| ≤
                C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((5 : ℝ) / 2))) ∧
            (¬ G.Adj v w →
              |walkEffectiveResistance G w v -
                  (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹ +
                    (2 / ((n : ℝ) ^ 2 * (p : ℝ))) * (-1 + 1 / (p : ℝ)))| ≤
                C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((5 : ℝ) / 2)))})
      atTop (nhds 1) := by
  refine exists_pos_tendsto_binomialRandom hp0 hp1 _
    (fun c_mix ↦ 4016 / (p : ℝ) ^ 4 + 4752 / (p : ℝ) ^ 3 + 720 / (p : ℝ) ^ 2 +
      (32 / (p : ℝ) ^ 2 + 8 / (p : ℝ)) * c_mix * (154 / (p : ℝ) + 32 * c_mix + 1))
    (fun _ _ ↦ by positivity)
    (fun c_mix hcmix n hn hrad _ G hG ↦ by
      classical
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2E_lo := hG.two_mul_ncard_edgeSet_ge hn hp0 p.2.2 hrad
      have hedge : 1 ≤ G.edgeSet.ncard := by
        have hpos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) :=
          by linarith [show (0 : ℝ) < (n : ℝ) ^ 2 * (p : ℝ) / 2 by positivity]
        exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
      refine ⟨hG.connected, hedge, fun u ↦ Nat.succ_le_of_lt (by
        exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * (p : ℝ) / 2)
          (hG.ncard_neighborSet_ge hp0 p.2.2 hrad u)),
        fun v w hwv ↦ ⟨fun hadj ↦ ?_, fun hnadj ↦ ?_⟩⟩
      · have hres := hG.abs_walkEffectiveResistance_sub_le hn hp0 p.2.2 hcmix.le hrad hwv
        rwa [ite_eq_left hadj] at hres
      · have hres := hG.abs_walkEffectiveResistance_sub_le hn hp0 p.2.2 hcmix.le hrad hwv
        rwa [ite_eq_right hnadj] at hres)

/-- **High-probability electrical effective-resistance asymptotic in `G(Fin n, p)`**: for fixed
`0 < (p : ℝ)` and `(p : ℝ) < 1`, there exists `C > 0` such that with probability tending to `1`
as `n → ∞`, `G` is connected, `1 ≤ G.edgeSet.ncard`, all vertex degrees are positive, and
`ProbabilityTheory.effectiveResistance G.unitConductance w v` satisfies the
`O((log n)^(3/2) / n^(5/2))` asymptotic expansion uniformly over all distinct pairs `w ≠ v`. -/
theorem tendsto_binomialRandom_effectiveResistance {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          G.Connected ∧ 1 ≤ G.edgeSet.ncard ∧
          (∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧
          ∀ v w : Fin n, w ≠ v →
            (G.Adj v w →
              |effectiveResistance G.unitConductance w v -
                  (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹ +
                    (2 / ((n : ℝ) ^ 2 * (p : ℝ))) * (-1 : ℝ))| ≤
                C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((5 : ℝ) / 2))) ∧
            (¬ G.Adj v w →
              |effectiveResistance G.unitConductance w v -
                  (((G.neighborSet v).ncard : ℝ)⁻¹ + ((G.neighborSet w).ncard : ℝ)⁻¹ +
                    (2 / ((n : ℝ) ^ 2 * (p : ℝ))) * (-1 + 1 / (p : ℝ)))| ≤
                C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((5 : ℝ) / 2)))})
      atTop (nhds 1) := by
  obtain ⟨C, hC, hlim⟩ := tendsto_binomialRandom_walkEffectiveResistance hp0 hp1
  refine ⟨C, hC, tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun _ ↦ measureReal_mono (fun G hG ↦ ⟨hG.1, hG.2.1, hG.2.2.1, fun v w hwv ↦
      ⟨fun hadj ↦ ?_, fun hnadj ↦ ?_⟩⟩) (measure_ne_top _ _))
    (fun _ ↦ measureReal_le_one)⟩
  · rw [← walkEffectiveResistance_eq_effectiveResistance hG.1 hwv]
    exact (hG.2.2.2 v w hwv).1 hadj
  · rw [← walkEffectiveResistance_eq_effectiveResistance hG.1 hwv]
    exact (hG.2.2.2 v w hwv).2 hnadj

end CommuteAndResistance

/-! ### 4. Concrete Finite-Graph Benchmark on `⊤ : SimpleGraph (Fin 3)` -/

section CompleteThreeBenchmark

private lemma ncard_neighborSet_top_fin_three (v : Fin 3) :
    ((⊤ : SimpleGraph (Fin 3)).neighborSet v).ncard = 2 := by
  rw [(⊤ : SimpleGraph (Fin 3)).ncard_neighborSet v]
  fin_cases v <;> decide

private lemma ncard_edgeSet_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).edgeSet).ncard = 3 := by
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet, card_edgeFinset_top_eq_card_choose_two]
  decide

/-- Concrete benchmark on `K₃ = ⊤ : SimpleGraph (Fin 3)` verifying the stationary hitting time
`measureHittingTime ⊤ (srwStationaryDist ⊤) 2 = 4 / 3`, commute time
`graphCommuteTime ⊤ 0 2 = 4`, and effective resistance `walkEffectiveResistance ⊤ 0 2 = 2 / 3`. -/
theorem stationary_and_resistance_top_fin_three_benchmark :
    measureHittingTime (⊤ : SimpleGraph (Fin 3))
        (srwStationaryDist (⊤ : SimpleGraph (Fin 3))) 2 = 4 / 3 ∧
      graphCommuteTime (⊤ : SimpleGraph (Fin 3)) 0 2 = 4 ∧
      walkEffectiveResistance (⊤ : SimpleGraph (Fin 3)) 0 2 = 2 / 3 := by
  have hbench := srwHittingTime_top_fin_three_benchmark
  have hH02 : srwHittingTime (⊤ : SimpleGraph (Fin 3)) 0 2 = 2 := hbench.1
  have hH12 : srwHittingTime (⊤ : SimpleGraph (Fin 3)) 1 2 = 2 := hbench.2.1
  have hstat : ∀ u : Fin 3,
      srwStationaryDist (⊤ : SimpleGraph (Fin 3)) u = 1 / 3 := fun u ↦ by
    rw [srwStationaryDist_def, ncard_neighborSet_top_fin_three u, ncard_edgeSet_top_fin_three]
    norm_num
  have hstat_hit : measureHittingTime (⊤ : SimpleGraph (Fin 3))
      (srwStationaryDist (⊤ : SimpleGraph (Fin 3))) 2 = 4 / 3 := by
    rw [measureHittingTime_def, Fin.sum_univ_three, hstat 0, hstat 1, hstat 2, hH02, hH12,
      srwHittingTime_self]
    norm_num
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have h10 : (⊤ : SimpleGraph (Fin 3)).Adj 1 0 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
  have heq1 : srwHittingTime (⊤ : SimpleGraph (Fin 3)) 1 0 =
      1 + (1 / 2 : ℝ) * srwHittingTime (⊤ : SimpleGraph (Fin 3)) 2 0 := by
    have h := srwHittingTime_eq_one_add_sum_mul hconn (w := (1 : Fin 3)) (v := 0) (by decide)
    rw [Fin.sum_univ_three, srwTransitionMatrix_of_adj h10, srwHittingTime_self, mul_zero,
      zero_add, srwTransitionMatrix_self, zero_mul, zero_add, srwTransitionMatrix_of_adj h12,
      ncard_neighborSet_top_fin_three] at h
    linarith
  have heq2 : srwHittingTime (⊤ : SimpleGraph (Fin 3)) 2 0 =
      1 + (1 / 2 : ℝ) * srwHittingTime (⊤ : SimpleGraph (Fin 3)) 1 0 := by
    have h := srwHittingTime_eq_one_add_sum_mul hconn (w := (2 : Fin 3)) (v := 0) (by decide)
    rw [Fin.sum_univ_three, srwTransitionMatrix_of_adj h20, srwHittingTime_self, mul_zero,
      zero_add, srwTransitionMatrix_of_adj h12.symm, srwTransitionMatrix_self, zero_mul, add_zero,
      ncard_neighborSet_top_fin_three] at h
    linarith
  have hH20 : srwHittingTime (⊤ : SimpleGraph (Fin 3)) 2 0 = 2 := by linarith
  have hcomm : graphCommuteTime (⊤ : SimpleGraph (Fin 3)) 0 2 = 4 := by
    rw [graphCommuteTime_def, hH02, hH20]
    norm_num
  have hres : walkEffectiveResistance (⊤ : SimpleGraph (Fin 3)) 0 2 = 2 / 3 := by
    rw [walkEffectiveResistance_def, hcomm, ncard_edgeSet_top_fin_three]
    norm_num
  exact ⟨hstat_hit, hcomm, hres⟩

end CompleteThreeBenchmark

end Papers.arxiv_2304_04289

end
