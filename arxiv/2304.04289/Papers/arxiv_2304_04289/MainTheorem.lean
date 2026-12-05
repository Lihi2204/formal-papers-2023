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

public import Papers.arxiv_2304_04289.AprioriBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Concentration of Hitting Times in Erdős–Rényi Graphs: Shell Concentration and Main Theorem

This module completes the hitting-time concentration proof of Ottolini and Steinerberger
(`arXiv:2304.04289v2`, Sections 1.2 and 2.5–2.7), establishing sub-unit `O((log n)^(3/2) / √n)`
oscillation within both the non-neighbor shell `B` and the neighbor shell `A` of any target vertex
`v`, the `1 / p` shell gap `H_B - H_A`, and the explicit asymptotic hitting-time formula in
`G(Fin n, p)` (`0 < p < 1`).

1. **Shellwise hitting-time concentration (Sections 2.5–2.6)**: `O((log n)^(3/2) / √n)` oscillation
   bounds among non-neighbors `w₁, w₂ ∈ B` and among neighbors `w₁, w₂ ∈ A` of any target `v`.
2. **Neighbor/non-neighbor averages, `1 / p` shell gap, and Main Theorem (Sections 2.7 & 1.2)**:
   `neighborAvgHittingTime`, `nonNeighborAvgHittingTime`, the exact identity
   `H_A = 2 |E| / deg(v) - 1`, the `1 / p` gap `H_B - H_A`, and `srwHittingTimeFormula`
   (`2 |E| / deg(v) - 1` on `A`, `2 |E| / deg(v) - 1 + 1 / p` on `B`).

## Main declarations

* `IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le_of_not_adj`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le_of_adj`,
  `tendsto_binomialRandom_srwHittingTime_concentration_not_adj`,
  `tendsto_binomialRandom_srwHittingTime_concentration_adj`.
* `neighborAvgHittingTime`, `nonNeighborAvgHittingTime`,
  `neighborAvgHittingTime_eq`, `srwHittingTimeFormula`.
* `IsWellConcentratedAt.abs_srwHittingTime_sub_of_adj`,
  `IsWellConcentratedAt.abs_ncard_neighborSet_div_commonNeighbors_sub_inv_le`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_of_not_adj`,
  `IsWellConcentratedAt.abs_nonNeighborAvgHittingTime_sub_neighborAvgHittingTime_le`,
  `tendsto_binomialRandom_nonNeighborAvgHittingTime_sub_neighborAvgHittingTime`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTimeFormula_le`,
  `tendsto_binomialRandom_srwHittingTime_main_guarded`,
  `tendsto_binomialRandom_srwHittingTime_main`,
  `tendsto_binomialRandom_srwHittingTime_main_cases`.

## Source correspondence

`main.tex` (`arXiv:2304.04289v2`):
* `\label{mainresult}` & Section 1.2 (lines 87–96): `srwHittingTimeFormula`,
  `tendsto_binomialRandom_srwHittingTime_main_guarded`,
  `tendsto_binomialRandom_srwHittingTime_main`,
  `tendsto_binomialRandom_srwHittingTime_main_cases`.
* Sections 2.5–2.6, `\eqref{concentrationforb}` & `\eqref{concentrationfora}` (lines 356–394):
  `IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le_of_not_adj`,
  `tendsto_binomialRandom_srwHittingTime_concentration_not_adj`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le_of_adj`,
  `tendsto_binomialRandom_srwHittingTime_concentration_adj`.
* Section 2.7, `\eqref{baba}` & `\eqref{eq:diff}` (lines 396–437):
  `neighborAvgHittingTime_eq`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_of_adj`,
  `IsWellConcentratedAt.abs_ncard_neighborSet_div_commonNeighbors_sub_inv_le`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_of_not_adj`,
  `IsWellConcentratedAt.abs_nonNeighborAvgHittingTime_sub_neighborAvgHittingTime_le`,
  `tendsto_binomialRandom_nonNeighborAvgHittingTime_sub_neighborAvgHittingTime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04289

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### 0. Elementary Real-Analysis Helpers -/

section Helpers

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

private lemma sqrt_log_div_sqrt_le_log_rpow_three_halves_div_sqrt {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) ≤
      (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
  have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [rpow_three_halves_eq_mul_sqrt (by linarith)]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hlog_ge

private lemma card_filter_adj {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    (Finset.univ.filter (fun w : V ↦ G.Adj w v)).card = (G.neighborSet v).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [mem_neighborSet, G.adj_comm]

private lemma card_filter_commonNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w v : V) :
    (Finset.univ.filter (fun z : V ↦ G.Adj w z ∧ G.Adj z v)).card =
      (G.commonNeighbors w v).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp [mem_commonNeighbors, G.adj_comm]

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

private lemma abs_inv_card_mul_sum_le {α : Type*} (S : Finset α) (f : α → ℝ) {B : ℝ}
    (hS : S.Nonempty) (hf : ∀ x ∈ S, |f x| ≤ B) :
    |(S.card : ℝ)⁻¹ * ∑ x ∈ S, f x| ≤ B := by
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc (S.card : ℝ)⁻¹ * |∑ x ∈ S, f x|
      ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, |f x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ (S.card : ℝ)⁻¹ * ∑ _x ∈ S, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) (inv_nonneg.mpr hpos.le)
    _ = B := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

end Helpers

/-! ### 1. Shellwise Concentration of Hitting Times in `B` and `A` -/

section ShellConcentration

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p c_mix : ℝ}

private lemma abs_two_step_error_diff_le (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w₁ w₂ v : Fin n} (hw₁ : w₁ ≠ v) (hw₂ : w₂ ≠ v) :
    |-(walkDist G w₁ 2 v * (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ))) -
        (-(walkDist G w₂ 2 v * (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ))))| ≤
      (192 / p ^ 2 + 144 / p) * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  let r₀ := -(2 * (G.edgeSet.ncard : ℝ) / ((n : ℝ) ^ 2 * p))
  have hde₁ := hG.abs_neg_walkDist_two_mul_edge_ratio_sub_le hn hp0 hp1 hrad hw₁
  have hde₂ := hG.abs_neg_walkDist_two_mul_edge_ratio_sub_le hn hp0 hp1 hrad hw₂
  have htri := abs_sub_le
    (-(walkDist G w₁ 2 v * (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)))) r₀
    (-(walkDist G w₂ 2 v * (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ))))
  rw [abs_sub_comm r₀] at htri
  exact ((htri.trans (add_le_add hde₁ hde₂)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (sqrt_log_div_sqrt_le_log_rpow_three_halves_div_sqrt hn)
      (by positivity))

/-- **Deterministic concentration of hitting times in `B`**: for any target vertex `v` and any two
non-neighbors `w₁, w₂` of `v` (`w₁ ≠ v`, `¬ G.Adj w₁ v`, `w₂ ≠ v`, `¬ G.Adj w₂ v`) in a
well-concentrated graph, the hitting times `H_{w₁ v}` and `H_{w₂ v}` differ by `O((log n)^(3/2) /
√n)`. -/
theorem IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le_of_not_adj
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w₁ w₂ v : Fin n} (hw₁ : w₁ ≠ v) (hnadj₁ : ¬ G.Adj w₁ v)
    (hw₂ : w₂ ≠ v) (hnadj₂ : ¬ G.Adj w₂ v) :
    |srwHittingTime G w₁ v - srwHittingTime G w₂ v| ≤
      (248 / p ^ 2 + 180 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  rw [srwHittingTime_eq_three_add_of_not_adj hG.connected hw₁ hnadj₁,
    srwHittingTime_eq_three_add_of_not_adj hG.connected hw₂ hnadj₂]
  let r := 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)
  let dm := measureHittingTime G (walkDist G w₁ 3) v - measureHittingTime G (walkDist G w₂ 3) v
  let de := -(walkDist G w₁ 2 v * r) - -(walkDist G w₂ 2 v * r)
  rw [show 3 + measureHittingTime G (walkDist G w₁ 3) v - walkDist G w₁ 2 v * r -
    (3 + measureHittingTime G (walkDist G w₂ 3) v - walkDist G w₂ 2 v * r) = dm + de by ring]
  exact ((abs_add_le _ _).trans
    (add_le_add (hG.abs_measureHittingTime_walkDist_three_sub_le hn hp0 hp1 hcmix hrad w₁ w₂ v)
      (abs_two_step_error_diff_le hG hn hp0 hp1 hrad hw₁ hw₂))).trans_eq (by ring)

/-- **Deterministic concentration of hitting times in `A`**: for any target vertex `v` and any two
neighbors `w₁, w₂` of `v` (`G.Adj w₁ v`, `G.Adj w₂ v`) in a well-concentrated graph, the hitting
times `H_{w₁ v}` and `H_{w₂ v}` differ by `O((log n)^(3/2) / √n)`. -/
theorem IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le_of_adj
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w₁ w₂ v : Fin n} (hadj₁ : G.Adj w₁ v) (hadj₂ : G.Adj w₂ v) :
    |srwHittingTime G w₁ v - srwHittingTime G w₂ v| ≤
      (464 / p ^ 2 + 180 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdeg_pos : ∀ u : Fin n, 0 < (G.neighborSet u).ncard := fun u ↦ by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * p / 2)
      (hG.ncard_neighborSet_ge hp0 hp1 hrad u)
  rw [srwHittingTime_eq_three_add_of_adj hG.connected hadj₁,
    srwHittingTime_eq_three_add_of_adj hG.connected hadj₂]
  let r := 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)
  let o₁ := -2 - measureHittingTime G (walkDist G v 2) v
  let dm := measureHittingTime G (walkDist G w₁ 3) v - measureHittingTime G (walkDist G w₂ 3) v
  let ds₁ := (((G.neighborSet w₁).ncard : ℝ)⁻¹ - ((G.neighborSet w₂).ncard : ℝ)⁻¹) * o₁
  let de := -(walkDist G w₁ 2 v * r) - -(walkDist G w₂ 2 v * r)
  have hds₁ : |ds₁| ≤
      (216 / p ^ 2) * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
    have hH2_nn : 0 ≤ measureHittingTime G (walkDist G v 2) v :=
      measureHittingTime_nonneg (walkDist_nonneg G v 2)
    have hH2_le : measureHittingTime G (walkDist G v 2) v ≤ 16 * (n : ℝ) :=
      measureHittingTime_le_of_srwHittingTime_le (walkDist_nonneg G v 2)
        (sum_walkDist hdeg_pos v 2) (fun u ↦ hG.srwHittingTime_le hn hp0 hp1 hrad u v)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have ho₁ : |o₁| ≤ 18 * (n : ℝ) := by
      dsimp only [o₁]; rw [abs_of_nonpos (by linarith)]; linarith
    dsimp only [ds₁]; rw [abs_mul]
    calc _ ≤ ((12 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2))) *
              (18 * (n : ℝ)) :=
            mul_le_mul (hG.abs_inv_ncard_neighborSet_sub_inv_le hn hp0 hp1 hrad w₁ w₂) ho₁
              (abs_nonneg _) (by positivity)
      _ = (216 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
          rw [rpow_three_halves_eq_mul_sqrt hn_pos.le]; field_simp [hn_pos.ne', hsqrt_pos.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sqrt_log_div_sqrt_le_log_rpow_three_halves_div_sqrt hn) (by positivity)
  rw [show 3 + measureHittingTime G (walkDist G w₁ 3) v +
      ((G.neighborSet w₁).ncard : ℝ)⁻¹ * o₁ - walkDist G w₁ 2 v * r -
      (3 + measureHittingTime G (walkDist G w₂ 3) v +
      ((G.neighborSet w₂).ncard : ℝ)⁻¹ * o₁ - walkDist G w₂ 2 v * r) = dm + ds₁ + de by ring]
  exact (((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add
      (hG.abs_measureHittingTime_walkDist_three_sub_le hn hp0 hp1 hcmix hrad w₁ w₂ v) hds₁)
      (abs_two_step_error_diff_le hG hn hp0 hp1 hrad hadj₁.ne hadj₂.ne))).trans_eq (by ring)

/-- **High-probability concentration of hitting times in `B` for `G(Fin n, p)`**: for fixed
`0 < (p : ℝ)` and `(p : ℝ) < 1`, there exists `C > 0` such that with probability tending to `1` as
`n → ∞`, `G` is connected and `|H_{w₁ v} - H_{w₂ v}| ≤ C * ((log n)^(3/2) / √n)` uniformly over all
`v` and all non-neighbors `w₁, w₂ ∉ {v} ∪ N(v)`. -/
theorem tendsto_binomialRandom_srwHittingTime_concentration_not_adj {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          G.Connected ∧
          ∀ v w₁ w₂ : Fin n, w₁ ≠ v → ¬ G.Adj w₁ v → w₂ ≠ v → ¬ G.Adj w₂ v →
            |srwHittingTime G w₁ v - srwHittingTime G w₂ v| ≤
              C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ))})
      atTop (nhds 1) := by
  refine exists_pos_tendsto_binomialRandom hp0 hp1 _
    (fun c_mix ↦ 248 / (p : ℝ) ^ 2 + 180 / (p : ℝ) +
      2 * c_mix * (154 / (p : ℝ) + 32 * c_mix + 1))
    (fun _ _ ↦ by positivity)
    (fun _ hcmix _ hn hrad _ _ hG ↦
      ⟨hG.connected, fun _ _ _ hw₁ hn₁ hw₂ hn₂ ↦
        hG.abs_srwHittingTime_sub_srwHittingTime_le_of_not_adj hn hp0 p.2.2 hcmix.le hrad hw₁ hn₁
          hw₂ hn₂⟩)

/-- **High-probability concentration of hitting times in `A` for `G(Fin n, p)`**: for fixed
`0 < (p : ℝ)` and `(p : ℝ) < 1`, there exists `C > 0` such that with probability tending to `1` as
`n → ∞`, `G` is connected and `|H_{w₁ v} - H_{w₂ v}| ≤ C * ((log n)^(3/2) / √n)` uniformly over all
`v` and all neighbors `w₁, w₂ ∈ N(v)`. -/
theorem tendsto_binomialRandom_srwHittingTime_concentration_adj {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          G.Connected ∧
          ∀ v w₁ w₂ : Fin n, G.Adj w₁ v → G.Adj w₂ v →
            |srwHittingTime G w₁ v - srwHittingTime G w₂ v| ≤
              C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ))})
      atTop (nhds 1) := by
  refine exists_pos_tendsto_binomialRandom hp0 hp1 _
    (fun c_mix ↦ 464 / (p : ℝ) ^ 2 + 180 / (p : ℝ) +
      2 * c_mix * (154 / (p : ℝ) + 32 * c_mix + 1))
    (fun _ _ ↦ by positivity)
    (fun _ hcmix _ hn hrad _ _ hG ↦
      ⟨hG.connected, fun _ _ _ ha₁ ha₂ ↦
        hG.abs_srwHittingTime_sub_srwHittingTime_le_of_adj hn hp0 p.2.2 hcmix.le hrad ha₁ ha₂⟩)

end ShellConcentration

/-! ### 2. Neighbor/Non-Neighbor Averages, `1 / p` Shell Gap, and Main Theorem -/

section ShellAveragesAndMainTheorem

/-- Average hitting time `H_A = |A|⁻¹ * ∑_{w ∈ A} H_{wv}` over `A = {w | G.Adj w v}`. -/
noncomputable def neighborAvgHittingTime {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v : V) : ℝ := by
  classical exact ((G.neighborSet v).ncard : ℝ)⁻¹ *
    ∑ w ∈ Finset.univ.filter (fun w ↦ G.Adj w v), srwHittingTime G w v

/-- Definitional expansion of `neighborAvgHittingTime`. -/
theorem neighborAvgHittingTime_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v : V) :
    neighborAvgHittingTime G v = ((G.neighborSet v).ncard : ℝ)⁻¹ *
      ∑ w ∈ @Finset.filter V (fun w ↦ G.Adj w v) (Classical.decPred _) Finset.univ,
        srwHittingTime G w v := by rfl

/-- Average hitting time `H_B = |B|⁻¹ * ∑_{w ∈ B} H_{wv}` over `B = {w | w ≠ v ∧ ¬ G.Adj w v}`. -/
noncomputable def nonNeighborAvgHittingTime {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v : V) : ℝ := by
  classical exact ({w : V | w ≠ v ∧ ¬ G.Adj w v}.ncard : ℝ)⁻¹ *
    ∑ w ∈ Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj w v), srwHittingTime G w v

/-- Definitional expansion of `nonNeighborAvgHittingTime`. -/
theorem nonNeighborAvgHittingTime_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (v : V) :
    nonNeighborAvgHittingTime G v = ({w : V | w ≠ v ∧ ¬ G.Adj w v}.ncard : ℝ)⁻¹ *
      ∑ w ∈ @Finset.filter V (fun w ↦ w ≠ v ∧ ¬ G.Adj w v) (Classical.decPred _) Finset.univ,
        srwHittingTime G w v := by
  classical
  change ({w : V | w ≠ v ∧ ¬ G.Adj w v}.ncard : ℝ)⁻¹ *
      (∑ w ∈ Finset.univ.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj w v), srwHittingTime G w v) = _
  congr 2; ext w; simp

/-- **Exact neighbor-average identity**: when `1 ≤ (G.neighborSet v).ncard` on a connected finite
simple graph `G`, `neighborAvgHittingTime G v = 2 * |E| / deg(v) - 1`. -/
theorem neighborAvgHittingTime_eq {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {v : V}
    (hdeg : 1 ≤ (G.neighborSet v).ncard) :
    neighborAvgHittingTime G v =
      2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 := by
  classical
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet v).ncard ≠ 0)
  rw [mem_neighborSet] at hw; let _ : Nontrivial V := ⟨⟨v, w, hw.ne⟩⟩
  rw [neighborAvgHittingTime_def, ← sum_neighbor_srwHittingTime hG v]
  congr 2; ext u; simp [G.adj_comm]

/-- Leading-order hitting-time formula (`2 * |E| / deg(v) - 1` if `G.Adj w v`, else `+ 1 / p`). -/
noncomputable def srwHittingTimeFormula {V : Type*} (G : SimpleGraph V) (p : ℝ) (w v : V) : ℝ := by
  classical exact 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) +
    if G.Adj w v then (-1 : ℝ) else -1 + 1 / p

/-- Definitional expansion of `srwHittingTimeFormula`. -/
theorem srwHittingTimeFormula_def {V : Type*} (G : SimpleGraph V) (p : ℝ) (w v : V) :
    srwHittingTimeFormula G p w v = 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) +
      @ite ℝ (G.Adj w v) (Classical.propDecidable (G.Adj w v)) (-1 : ℝ) (-1 + 1 / p) := by rfl

@[simp, grind =]
theorem srwHittingTimeFormula_of_adj {V : Type*} {G : SimpleGraph V} {p : ℝ} {w v : V}
    (h : G.Adj w v) :
    srwHittingTimeFormula G p w v =
      2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 := by
  rw [srwHittingTimeFormula_def, ite_eq_left h]; ring

@[simp, grind =]
theorem srwHittingTimeFormula_of_not_adj {V : Type*} {G : SimpleGraph V} {p : ℝ} {w v : V}
    (h : ¬ G.Adj w v) :
    srwHittingTimeFormula G p w v =
      2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 + 1 / p := by
  rw [srwHittingTimeFormula_def, ite_eq_right h]; ring

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p c_mix : ℝ}

/-- **Deterministic hitting-time formula on `A`**: for `G.Adj w v`, `H_{wv}` concentrates around
`2 * |E| / deg(v) - 1` up to `O((log n)^(3/2) / √n)`. -/
theorem IsWellConcentratedAt.abs_srwHittingTime_sub_of_adj
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hadj : G.Adj w v) :
    |srwHittingTime G w v - (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1)| ≤
      (464 / p ^ 2 + 180 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdv_pos : 0 < (G.neighborSet v).ncard := by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * p / 2)
      (hG.ncard_neighborSet_ge hp0 hp1 hrad v)
  rw [← neighborAvgHittingTime_eq hG.connected hdv_pos, neighborAvgHittingTime_def G v]
  let A := Finset.univ.filter (fun u : Fin n ↦ G.Adj u v)
  have hA_eq : @Finset.filter (Fin n) (fun w ↦ G.Adj w v) (Classical.decPred _)
      Finset.univ = A := by ext u; simp [A]
  rw [hA_eq]
  have hA_ne : A.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩⟩
  have hA_card : (A.card : ℝ) = ((G.neighborSet v).ncard : ℝ) := by
    exact_mod_cast card_filter_adj G v
  have hA_pos : (A.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA_ne.card_pos).ne'
  have hdiff :
      srwHittingTime G w v - ((G.neighborSet v).ncard : ℝ)⁻¹ * ∑ u ∈ A, srwHittingTime G u v =
        (A.card : ℝ)⁻¹ * ∑ u ∈ A, (srwHittingTime G w v - srwHittingTime G u v) := by
    rw [← hA_card, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hA_pos, one_mul]
  change |srwHittingTime G w v -
      ((G.neighborSet v).ncard : ℝ)⁻¹ * ∑ u ∈ A, srwHittingTime G u v| ≤ _
  rw [hdiff]
  exact abs_inv_card_mul_sum_le A _ hA_ne fun u hu ↦
    hG.abs_srwHittingTime_sub_srwHittingTime_le_of_adj hn hp0 hp1 hcmix hrad hadj
      (Finset.mem_filter.mp hu).2

/-- Inverse overlap-ratio concentration (`deg(w) / #N_A(w) = 1 / p + O(√(log n) / √n)`): for any
distinct vertices `w ≠ v` in a well-concentrated graph,
`|deg(w) / (G.commonNeighbors w v).ncard - 1 / p| ≤ (12 / p ^ 3) * (√(log n) / √n)`. -/
theorem IsWellConcentratedAt.abs_ncard_neighborSet_div_commonNeighbors_sub_inv_le
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |((G.neighborSet w).ncard : ℝ) / ((G.commonNeighbors w v).ncard : ℝ) - 1 / p| ≤
      (12 / p ^ 3) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hc_lo := hG.ncard_commonNeighbors_ge hrad hwv
  have hc_pos : 0 < ((G.commonNeighbors w v).ncard : ℝ) := lt_of_lt_of_le (by positivity) hc_lo
  have hdiff : ((G.neighborSet w).ncard : ℝ) / ((G.commonNeighbors w v).ncard : ℝ) - 1 / p =
      (p * (((G.neighborSet w).ncard : ℝ) - (n : ℝ) * p) -
        (((G.commonNeighbors w v).ncard : ℝ) - (n : ℝ) * p ^ 2)) /
        (p * ((G.commonNeighbors w v).ncard : ℝ)) := by field_simp [hp0.ne', hc_pos.ne']; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hp0 hc_pos)]
  have hnum : |p * (((G.neighborSet w).ncard : ℝ) - (n : ℝ) * p) -
        (((G.commonNeighbors w v).ncard : ℝ) - (n : ℝ) * p ^ 2)| ≤
      6 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (hG.abs_ncard_neighborSet_sub_le w) hp0.le
    have h2 := hG.abs_ncard_commonNeighbors_sub_le w v hwv
    have htri := abs_sub (p * (((G.neighborSet w).ncard : ℝ) - (n : ℝ) * p))
      (((G.commonNeighbors w v).ncard : ℝ) - (n : ℝ) * p ^ 2)
    rw [abs_mul, abs_of_pos hp0] at htri
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))]
  calc _ ≤ (6 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) / (p * ((n : ℝ) * p ^ 2 / 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_left hc_lo hp0.le)
    _ = (12 / p ^ 3) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
        rw [Real.sqrt_mul hn_pos.le]; field_simp [hn_pos.ne', hp0.ne', hsqrt_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]; ring

/-- **Deterministic hitting-time formula on `B`**: for any non-neighbor `w` of `v` (`w ≠ v`,
`¬ G.Adj w v`) in a well-concentrated graph, `H_{wv}` concentrates around
`2 * |E| / deg(v) - 1 + 1 / p` up to `O((log n)^(3/2) / √n)`. -/
theorem IsWellConcentratedAt.abs_srwHittingTime_sub_of_not_adj
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) (hnadj : ¬ G.Adj w v) :
    |srwHittingTime G w v -
        (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 + 1 / p)| ≤
      (1004 / p ^ 3 + 1184 / p ^ 2 + 180 / p +
          (8 / p + 2) * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdw_lo := hG.ncard_neighborSet_ge hp0 hp1 hrad w
  have hdw_hi := hG.ncard_neighborSet_le hp0 hp1 hrad w
  have hdw_pos : 0 < ((G.neighborSet w).ncard : ℝ) := lt_of_lt_of_le (by positivity) hdw_lo
  have hc_lo := hG.ncard_commonNeighbors_ge hrad hwv
  have hc_pos : 0 < ((G.commonNeighbors w v).ncard : ℝ) := lt_of_lt_of_le (by positivity) hc_lo
  let S := Finset.univ.filter (G.Adj w ·)
  let SA := S.filter (fun z : Fin n ↦ G.Adj z v)
  let SB := S.filter (fun z : Fin n ↦ ¬ G.Adj z v)
  have hSA_card : (SA.card : ℝ) = ((G.commonNeighbors w v).ncard : ℝ) := by
    have hEq : SA = Finset.univ.filter (fun z : Fin n ↦ G.Adj w z ∧ G.Adj z v) := by
      ext z; simp [SA, S]
    rw [hEq]; exact_mod_cast card_filter_commonNeighbors G w v
  have hS_card : (S.card : ℝ) = ((G.neighborSet w).ncard : ℝ) := by
    have hEq : S = Finset.univ.filter (fun z : Fin n ↦ G.Adj z w) := by
      ext z; simp [S, G.adj_comm]
    rw [hEq]; exact_mod_cast card_filter_adj G w
  have hcard_split : (S.card : ℝ) = (SA.card : ℝ) + (SB.card : ℝ) := by
    simpa [SA, SB] using (Finset.sum_filter_add_sum_filter_not S (fun z : Fin n ↦ G.Adj z v)
      (fun _ ↦ (1 : ℝ))).symm
  let hA := 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1
  have hmul_dw : ((G.neighborSet w).ncard : ℝ) * srwHittingTime G w v =
      ((G.neighborSet w).ncard : ℝ) + (∑ z ∈ SA, srwHittingTime G z v) +
        ∑ z ∈ SB, srwHittingTime G z v := by
    have h1 := congrArg (((G.neighborSet w).ncard : ℝ) * ·)
      (srwHittingTime_eq_one_add_sum hG.connected hwv)
    change ((G.neighborSet w).ncard : ℝ) * srwHittingTime G w v =
      ((G.neighborSet w).ncard : ℝ) * (1 + ((G.neighborSet w).ncard : ℝ)⁻¹ *
        ∑ z ∈ S, srwHittingTime G z v) at h1
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hdw_pos.ne', one_mul,
      ← Finset.sum_filter_add_sum_filter_not S (fun z : Fin n ↦ G.Adj z v)] at h1
    linarith
  have hkey : srwHittingTime G w v - (hA + 1 / p) =
      (((G.neighborSet w).ncard : ℝ) / ((G.commonNeighbors w v).ncard : ℝ) - 1 / p) +
        (SA.card : ℝ)⁻¹ * (∑ z ∈ SA, (srwHittingTime G z v - hA)) +
        ((G.commonNeighbors w v).ncard : ℝ)⁻¹ *
          ∑ z ∈ SB, (srwHittingTime G z v - srwHittingTime G w v) := by
    have hlin_SA : ∑ z ∈ SA, (srwHittingTime G z v - hA) =
        (∑ z ∈ SA, srwHittingTime G z v) - (SA.card : ℝ) * hA := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hlin_SB : ∑ z ∈ SB, (srwHittingTime G z v - srwHittingTime G w v) =
        (∑ z ∈ SB, srwHittingTime G z v) - (SB.card : ℝ) * srwHittingTime G w v := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hdw_split : ((G.neighborSet w).ncard : ℝ) * srwHittingTime G w v =
        (SA.card : ℝ) * srwHittingTime G w v + (SB.card : ℝ) * srwHittingTime G w v := by
      rw [← hS_card, hcard_split, add_mul]
    have hkey_mul : ((G.commonNeighbors w v).ncard : ℝ) * (srwHittingTime G w v - hA) =
        ((G.neighborSet w).ncard : ℝ) + (∑ z ∈ SA, (srwHittingTime G z v - hA)) +
          ∑ z ∈ SB, (srwHittingTime G z v - srwHittingTime G w v) := by
      rw [← hSA_card, mul_sub]; linarith
    have hdiv := congrArg (((G.commonNeighbors w v).ncard : ℝ)⁻¹ * ·) hkey_mul
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hdiv
    rw [hSA_card, div_eq_inv_mul ((G.neighborSet w).ncard : ℝ)]; linarith
  let E_n := (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)
  let cA := 464 / p ^ 2 + 180 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1)
  let cB := 248 / p ^ 2 + 180 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1)
  have ht1 : |((G.neighborSet w).ncard : ℝ) / ((G.commonNeighbors w v).ncard : ℝ) - 1 / p| ≤
      (12 / p ^ 3) * E_n :=
    (hG.abs_ncard_neighborSet_div_commonNeighbors_sub_inv_le hn hp0 hp1 hrad hwv).trans
      (mul_le_mul_of_nonneg_left (sqrt_log_div_sqrt_le_log_rpow_three_halves_div_sqrt hn)
        (by positivity))
  have hSA_ne : SA.Nonempty := Finset.card_pos.mp (by exact_mod_cast (hSA_card ▸ hc_pos))
  have ht2 : |(SA.card : ℝ)⁻¹ * ∑ z ∈ SA, (srwHittingTime G z v - hA)| ≤ cA * E_n :=
    abs_inv_card_mul_sum_le SA _ hSA_ne fun z hz ↦
      hG.abs_srwHittingTime_sub_of_adj hn hp0 hp1 hcmix hrad (Finset.mem_filter.mp hz).2
  have ht3 : |((G.commonNeighbors w v).ncard : ℝ)⁻¹ *
        ∑ z ∈ SB, (srwHittingTime G z v - srwHittingTime G w v)| ≤ (4 / p) * cB * E_n := by
    have hSB_le : (SB.card : ℝ) ≤ 2 * (n : ℝ) * p := by
      have : (0 : ℝ) ≤ (SA.card : ℝ) := Nat.cast_nonneg _
      linarith [hcard_split, hS_card, hdw_hi]
    have hrat_le : ((G.commonNeighbors w v).ncard : ℝ)⁻¹ * (SB.card : ℝ) ≤ 4 / p := by
      rw [inv_mul_eq_div]
      exact (div_le_div₀ (by positivity) hSB_le (by positivity) hc_lo).trans_eq
        (by field_simp [hn_pos.ne', hp0.ne']; ring)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
    have hsum_le : |∑ z ∈ SB, (srwHittingTime G z v - srwHittingTime G w v)| ≤
        (SB.card : ℝ) * (cB * E_n) := by
      calc _ ≤ ∑ z ∈ SB, |srwHittingTime G z v - srwHittingTime G w v| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z ∈ SB, (cB * E_n) := Finset.sum_le_sum fun z hz ↦ by
            have hz_mem := Finset.mem_filter.mp hz
            exact hG.abs_srwHittingTime_sub_srwHittingTime_le_of_not_adj hn hp0 hp1 hcmix hrad
              (fun h ↦ hnadj (h ▸ (Finset.mem_filter.mp hz_mem.1).2)) hz_mem.2 hwv hnadj
        _ = (SB.card : ℝ) * (cB * E_n) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ((G.commonNeighbors w v).ncard : ℝ)⁻¹ *
            |∑ z ∈ SB, (srwHittingTime G z v - srwHittingTime G w v)|
        ≤ (((G.commonNeighbors w v).ncard : ℝ)⁻¹ * (SB.card : ℝ)) * (cB * E_n) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hc_pos.le)
      _ ≤ (4 / p) * cB * E_n := by
          rw [mul_assoc (4 / p)]
          exact mul_le_mul_of_nonneg_right hrat_le (by dsimp only [cB, E_n]; positivity)
  change |srwHittingTime G w v - (hA + 1 / p)| ≤ _
  rw [hkey]
  exact (((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add ht1 ht2) ht3)).trans_eq (by dsimp only [cA, cB, E_n]; ring)

private lemma exists_not_adj_of_isWellConcentratedAt (hG : IsWellConcentratedAt G p c_mix)
    (hn : 3 ≤ n) (hp1 : p < 1)
    (hrad_compl : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 1 ≤ (n : ℝ) * (1 - p) / 2)
    (v : Fin n) :
    ∃ w : Fin n, w ≠ v ∧ ¬ G.Adj w v := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hdv_hi : ((G.neighborSet v).ncard : ℝ) + 1 < (n : ℝ) := by
    have hdev := (abs_le.mp (hG.abs_ncard_neighborSet_sub_le v)).2
    linarith [show 0 < (n : ℝ) * (1 - p) / 2 by positivity]
  have hnat_lt : (G.neighborSet v).ncard + 1 < n := by exact_mod_cast hdv_hi
  let T := insert v (Finset.univ.filter (fun w : Fin n ↦ G.Adj w v))
  have hT_card : T.card < (Finset.univ : Finset (Fin n)).card := by
    have hle : T.card ≤ (Finset.univ.filter (fun w : Fin n ↦ G.Adj w v)).card + 1 :=
      Finset.card_insert_le _ _
    rw [card_filter_adj G v] at hle; rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨w, _, hwT⟩ := Finset.exists_mem_notMem_of_card_lt_card hT_card
  rw [Finset.mem_insert, not_or, Finset.mem_filter, not_and] at hwT
  exact ⟨w, hwT.1, hwT.2 (Finset.mem_univ w)⟩

/-- **Deterministic `1 / p` shell gap (`H_B - H_A = 1 / p + O((log n)^(3/2) / √n)`)**: in a
well-concentrated graph with `p < 1` and `3 * √(n * log n) + 1 ≤ n * (1 - p) / 2`, the difference
between `nonNeighborAvgHittingTime G v` and `neighborAvgHittingTime G v` concentrates around
`1 / p`. -/
theorem IsWellConcentratedAt.abs_nonNeighborAvgHittingTime_sub_neighborAvgHittingTime_le
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    (hrad_compl : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 1 ≤ (n : ℝ) * (1 - p) / 2)
    (v : Fin n) :
    |nonNeighborAvgHittingTime G v - neighborAvgHittingTime G v - 1 / p| ≤
      (1004 / p ^ 3 + 1184 / p ^ 2 + 180 / p +
          (8 / p + 2) * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdv_pos : 1 ≤ (G.neighborSet v).ncard := by
    exact_mod_cast (show 0 < (G.neighborSet v).ncard by
      exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * p / 2)
        (hG.ncard_neighborSet_ge hp0 hp1.le hrad v))
  rw [neighborAvgHittingTime_eq hG.connected hdv_pos, nonNeighborAvgHittingTime_def G v]
  let B := Finset.univ.filter (fun w : Fin n ↦ w ≠ v ∧ ¬ G.Adj w v)
  have hB_eq : @Finset.filter (Fin n) (fun w ↦ w ≠ v ∧ ¬ G.Adj w v) (Classical.decPred _)
      Finset.univ = B := by ext w; simp [B]
  rw [hB_eq]
  have hB_card : B.card = {w : Fin n | w ≠ v ∧ ¬ G.Adj w v}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [B]
  obtain ⟨w₀, hw₀⟩ := exists_not_adj_of_isWellConcentratedAt hG hn hp1 hrad_compl v
  have hB_ne : B.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀⟩⟩
  have hB_pos : (B.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB_ne.card_pos).ne'
  let t := 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 + 1 / p
  have hsub : ({w : Fin n | w ≠ v ∧ ¬ G.Adj w v}.ncard : ℝ)⁻¹ *
      (∑ w ∈ B, srwHittingTime G w v) -
      (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1) - 1 / p =
      (B.card : ℝ)⁻¹ * ∑ w ∈ B, (srwHittingTime G w v - t) := by
    rw [← hB_card, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hB_pos, one_mul]; dsimp only [t]; ring
  change |({w : Fin n | w ≠ v ∧ ¬ G.Adj w v}.ncard : ℝ)⁻¹ * (∑ w ∈ B, srwHittingTime G w v) -
      (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1) - 1 / p| ≤ _
  rw [hsub]
  exact abs_inv_card_mul_sum_le B _ hB_ne fun w hw ↦
    hG.abs_srwHittingTime_sub_of_not_adj hn hp0 hp1.le hcmix hrad
      (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2

/-- **Deterministic unified hitting-time formula**: for `w ≠ v`, `srwHittingTime G w v`
concentrates around `srwHittingTimeFormula G p w v` up to `O((log n)^(3/2) / √n)`. -/
theorem IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTimeFormula_le
    (hG : IsWellConcentratedAt G p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |srwHittingTime G w v - srwHittingTimeFormula G p w v| ≤
      (1004 / p ^ 3 + 1184 / p ^ 2 + 180 / p +
          (8 / p + 2) * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  by_cases hadj : G.Adj w v
  · rw [srwHittingTimeFormula_of_adj hadj]
    refine (hG.abs_srwHittingTime_sub_of_adj hn hp0 hp1 hcmix hrad hadj).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h2 : 464 / p ^ 2 ≤ 1184 / p ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [show 0 ≤ 1004 / p ^ 3 by positivity,
      show 0 ≤ (8 / p) * c_mix * (154 / p + 32 * c_mix + 1) by positivity]
  · rw [srwHittingTimeFormula_of_not_adj hadj]
    exact hG.abs_srwHittingTime_sub_of_not_adj hn hp0 hp1 hcmix hrad hwv hadj

/-- **High-probability `1 / p` shell gap in `G(Fin n, p)`**: `G` is connected, both neighbor and
non-neighbor shells of every vertex `v` are non-empty, and
`|H_B - H_A - 1 / p| ≤ C * ((log n)^(3/2) / √n)` uniformly in `v` w.h.p. -/
theorem tendsto_binomialRandom_nonNeighborAvgHittingTime_sub_neighborAvgHittingTime
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
      G.Connected ∧
      (∀ v : Fin n, (∃ w : Fin n, G.Adj w v) ∧ (∃ w : Fin n, w ≠ v ∧ ¬ G.Adj w v)) ∧
      (∀ v : Fin n, |nonNeighborAvgHittingTime G v - neighborAvgHittingTime G v - 1 / (p : ℝ)| ≤
        C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)))}) atTop (nhds 1) := by
  refine exists_pos_tendsto_binomialRandom hp0 hp1 _
    (fun c_mix ↦ 1004 / (p : ℝ) ^ 3 + 1184 / (p : ℝ) ^ 2 + 180 / (p : ℝ) +
      (8 / (p : ℝ) + 2) * c_mix * (154 / (p : ℝ) + 32 * c_mix + 1))
    (fun _ _ ↦ by positivity) (fun _ hcmix n hn hrad hrad_compl G hG ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨hG.connected, fun v ↦ ⟨?_, ?_⟩, fun v ↦
        hG.abs_nonNeighborAvgHittingTime_sub_neighborAvgHittingTime_le hn hp0 hp1 hcmix.le hrad
          hrad_compl v⟩
      · have hdv_pos : 0 < (G.neighborSet v).ncard := by
          exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * (p : ℝ) / 2)
            (hG.ncard_neighborSet_ge hp0 p.2.2 hrad v)
        obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero hdv_pos.ne'
        exact ⟨w, ((mem_neighborSet G v w).mp hw).symm⟩
      · exact exists_not_adj_of_isWellConcentratedAt hG hn hp1 hrad_compl v)

/-- **Guarded Main Theorem on concentration of hitting times in `G(Fin n, p)`**: connectivity,
diameter `2`, positive vertex degrees, non-empty neighbor and non-neighbor shells, and uniform
`O((log n)^(3/2) / √n)` concentration of `H_{wv}` around `srwHittingTimeFormula`. -/
theorem tendsto_binomialRandom_srwHittingTime_main_guarded {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
      G.Connected ∧ G.diam = 2 ∧ (∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧
      (∀ v : Fin n, (∃ w : Fin n, G.Adj w v) ∧ (∃ w : Fin n, w ≠ v ∧ ¬ G.Adj w v)) ∧
      (∀ v w : Fin n, w ≠ v → |srwHittingTime G w v - srwHittingTimeFormula G (p : ℝ) w v| ≤
        C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)))}) atTop (nhds 1) := by
  refine exists_pos_tendsto_binomialRandom hp0 hp1 _
    (fun c_mix ↦ 1004 / (p : ℝ) ^ 3 + 1184 / (p : ℝ) ^ 2 + 180 / (p : ℝ) +
      (8 / (p : ℝ) + 2) * c_mix * (154 / (p : ℝ) + 32 * c_mix + 1))
    (fun _ _ ↦ by positivity) (fun _ hcmix n hn hrad hrad_compl G hG ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdeg1 : ∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard := fun u ↦ by
        exact_mod_cast (show 0 < (G.neighborSet u).ncard by
          exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * (p : ℝ) / 2)
            (hG.ncard_neighborSet_ge hp0 p.2.2 hrad u))
      refine ⟨hG.connected, hG.diam_eq_two, hdeg1, fun v ↦ ⟨?_, ?_⟩, fun v w hwv ↦
        hG.abs_srwHittingTime_sub_srwHittingTimeFormula_le hn hp0 p.2.2 hcmix.le hrad hwv⟩
      · obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (Nat.one_le_iff_ne_zero.mp (hdeg1 v))
        exact ⟨w, ((mem_neighborSet G v w).mp hw).symm⟩
      · exact exists_not_adj_of_isWellConcentratedAt hG hn hp1 hrad_compl v)

/-- **Main Theorem on concentration of hitting times in `G(Fin n, p)`** (`0 < p < 1`). -/
theorem tendsto_binomialRandom_srwHittingTime_main {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
      ∀ v w : Fin n, w ≠ v → |srwHittingTime G w v - srwHittingTimeFormula G (p : ℝ) w v| ≤
        C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ))}) atTop (nhds 1) := by
  obtain ⟨C, hC, hlim⟩ := tendsto_binomialRandom_srwHittingTime_main_guarded hp0 hp1
  exact ⟨C, hC, tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun _ ↦ measureReal_mono (fun _ hG ↦ hG.2.2.2.2) (measure_ne_top _ _))
    (fun _ ↦ measureReal_le_one)⟩

/-- **Case-split Main Theorem on concentration of hitting times in `G(Fin n, p)`**. -/
theorem tendsto_binomialRandom_srwHittingTime_main_cases {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C > 0, Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
      G.Connected ∧
      ∀ v w : Fin n, w ≠ v →
        (G.Adj w v → |srwHittingTime G w v -
            (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1)| ≤
          C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ))) ∧
        (¬ G.Adj w v → |srwHittingTime G w v -
            (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1 + 1 / (p : ℝ))| ≤
          C * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)))}) atTop (nhds 1) := by
  obtain ⟨C, hC, hlim⟩ := tendsto_binomialRandom_srwHittingTime_main_guarded hp0 hp1
  refine ⟨C, hC, tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun _ ↦ measureReal_mono (fun G hG ↦ ⟨hG.1, fun v w hwv ↦ ⟨fun hadj ↦ ?_, fun hnadj ↦ ?_⟩⟩)
      (measure_ne_top _ _)) (fun _ ↦ measureReal_le_one)⟩
  · simpa [srwHittingTimeFormula_of_adj hadj] using hG.2.2.2.2 v w hwv
  · simpa [srwHittingTimeFormula_of_not_adj hnadj] using hG.2.2.2.2 v w hwv

end ShellAveragesAndMainTheorem

end Papers.arxiv_2304_04289

end
