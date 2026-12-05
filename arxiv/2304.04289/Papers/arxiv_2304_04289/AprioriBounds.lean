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

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.CodegreeConcentration
public import Papers.arxiv_2304_04289.WalkSetup

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2304_04289.SpectralMixing
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# A Priori Hitting-Time Bounds in Erdős–Rényi Graphs

This module establishes the deterministic and high-probability a priori hitting-time estimates for
concentrated diameter-two graphs and Erdős–Rényi random graphs `G(Fin n, p)` (`0 < p < 1`) from
Sections 2.3–2.4 of Ottolini and Steinerberger (`arXiv:2304.04289v2`):

1. **Concentrated diameter-two regularity (`IsWellConcentratedAt`)**: bundles
   connectivity, diameter `2`, uniform degree concentration `|(G.neighborSet u).ncard - n p| ≤
   3 √(n log n)`, codegree concentration `|(G.commonNeighbors u v).ncard - n p²| ≤ 3 √(n log n)`,
   total edge concentration `|2 |E| - n² p| ≤ 4 n √(log n)`, and 3-step `ℓ¹` mixing
   `∑ a, |μ_{u, 3}(a) - π(a)| ≤ c_mix (log n / n)`, with a concrete `Fin 4` witness, w.h.p.
   realization in `G(Fin n, p)`, and `tendsto_binomialRandom_of_isWellConcentratedAt`.
2. **Derived degree, codegree, edge-count, and inverse-degree bounds**: two-sided bounds on vertex
   degrees, common neighbors, edge counts, `2 |E| / deg(v)`, and `deg(u)⁻¹` (centered directly at
   `(n p)⁻¹` rather than `((n - 1) p)⁻¹` prior to `\eqref{eq:four}`).
3. **Two-step and three-step arrival asymptotics**: deterministic estimates for `#N_A(w) / deg(w)`,
   `walkDist G w 2 v`, `walkDist G w 3 v`, and `-P²(w, v) * (2 |E| / deg(v))` for `w ≠ v`, plus
   their `G(Fin n, p)` corollary.
4. **Cheap uniform bound**: 2-step maximum-principle bound `H_{uv} ≤ 2 d_max² /
   c_min` (`H_{uv} ≤ 16 n`), bootstrapped via 3-step expansions and `ℓ¹` mixing to `|H_{w₁ v} -
   H_{w₂ v}| ≲ log n` and `|H_{wv} - n| ≲ √(n log n)`. Feeding the latter back into the 3-step
   measure difference while separating `a = v` (`H_{vv} - n = -n`) via the 3-step arrival estimate
   yields `abs_measureHittingTime_walkDist_three_sub_le` and `|H_{w₁ v} - H_{w₂ v}| ≲ 1`.

## Main declarations

* `measureHittingTime_nonneg`, `measureHittingTime_le_of_srwHittingTime_le`:
  nonnegativity and convex-combination upper bound for `measureHittingTime`.
* `IsWellConcentratedAt`, `isWellConcentratedAt_iff`,
  `isWellConcentratedAt_cycleFour_benchmark`,
  `exists_const_tendsto_binomialRandom_isWellConcentratedAt`,
  `tendsto_binomialRandom_of_isWellConcentratedAt`.
* `IsWellConcentratedAt.ncard_neighborSet_ge`,
  `IsWellConcentratedAt.ncard_neighborSet_le`,
  `IsWellConcentratedAt.ncard_commonNeighbors_ge`,
  `IsWellConcentratedAt.ncard_commonNeighbors_le`,
  `IsWellConcentratedAt.two_mul_ncard_edgeSet_ge`,
  `IsWellConcentratedAt.two_mul_ncard_edgeSet_le`,
  `IsWellConcentratedAt.two_mul_ncard_edgeSet_div_ncard_neighborSet_le`,
  `IsWellConcentratedAt.abs_two_mul_ncard_edgeSet_div_sub_le`,
  `IsWellConcentratedAt.abs_inv_ncard_neighborSet_sub_le`,
  `IsWellConcentratedAt.abs_inv_ncard_neighborSet_sub_inv_le`.
* `IsWellConcentratedAt.abs_ncard_commonNeighbors_div_ncard_neighborSet_sub_le`,
  `IsWellConcentratedAt.walkDist_two_sub_degree_div_le`,
  `IsWellConcentratedAt.abs_walkDist_two_sub_inv_le`,
  `IsWellConcentratedAt.abs_walkDist_two_sub_walkDist_two_le`,
  `IsWellConcentratedAt.abs_neg_walkDist_two_mul_edge_ratio_sub_le`,
  `IsWellConcentratedAt.abs_walkDist_three_sub_ncard_neighborSet_div_le`,
  `tendsto_binomialRandom_walkDist_two_and_error_bound`.
* `srwHittingTime_le_of_ncard_neighborSet_le_of_commonNeighbors_ge`,
  `IsWellConcentratedAt.srwHittingTime_le`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le_log`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_two_mul_edges_div_le_log`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_le`,
  `IsWellConcentratedAt.abs_measureHittingTime_walkDist_three_sub_le`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le`,
  `tendsto_binomialRandom_srwHittingTime_apriori_bound`.

## Source correspondence

`main.tex` (`arXiv:2304.04289v2`):
* Section 2.3, `\eqref{eq:four}` and `Error(w)` estimate (lines 270–292):
  `IsWellConcentratedAt.abs_ncard_commonNeighbors_div_ncard_neighborSet_sub_le`,
  `IsWellConcentratedAt.walkDist_two_sub_degree_div_le`,
  `IsWellConcentratedAt.abs_neg_walkDist_two_mul_edge_ratio_sub_le`,
  `tendsto_binomialRandom_walkDist_two_and_error_bound`.
* Section 2.4, `\label{lem:1}` (lines 319–353):
  `srwHittingTime_le_of_ncard_neighborSet_le_of_commonNeighbors_ge`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le_log`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_two_mul_edges_div_le_log`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_le`,
  `IsWellConcentratedAt.abs_measureHittingTime_walkDist_three_sub_le`,
  `IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le`,
  `tendsto_binomialRandom_srwHittingTime_apriori_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04289

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### 0. Elementary Real-Analysis and Finite-Graph Helpers -/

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

private lemma log_le_sqrt_mul_log {n : ℕ} (hn : 3 ≤ n) :
    Real.log (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith [one_le_log_of_three_le hn]
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hsq : Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) * Real.log (n : ℝ) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hlog_le_n hlog_nn
  exact (Real.sqrt_sq hlog_nn).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma sqrt_log_div_sqrt_le_log_rpow_three_halves_div_sqrt {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) ≤
      (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
  have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [rpow_three_halves_eq_mul_sqrt (by linarith)]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hlog_ge

private lemma log_div_mul_sqrt_mul_log_eq {n : ℕ} (hn : 3 ≤ n) :
    (Real.log (n : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
      (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith [one_le_log_of_three_le hn]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [Real.sqrt_mul hn_pos.le, rpow_three_halves_eq_mul_sqrt hlog_nn]
  field_simp [hn_pos.ne', hsqrt_pos.ne']
  rw [Real.sq_sqrt hn_pos.le]

private lemma log_rpow_three_halves_div_sqrt_le_three {n : ℕ} (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ) ≤ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hexp := Real.sum_le_exp_of_nonneg ht 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, Real.exp_log hn_pos] at hexp
  simp only [Nat.factorial] at hexp
  have hcube : (Real.log (n : ℝ)) ^ 3 ≤ 9 * (n : ℝ) := by
    have h1 : 0 ≤ Real.log (n : ℝ) ^ 2 / 2 := by positivity
    norm_num at hexp; nlinarith
  have hsq : ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 = (Real.log (n : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul ht]; norm_num
  have hnum : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ 3 * Real.sqrt (n : ℝ) := by
    have hrhs_sq : (3 * Real.sqrt (n : ℝ)) ^ 2 = 9 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
    nlinarith [Real.rpow_nonneg ht ((3 : ℝ) / 2), Real.sqrt_nonneg (n : ℝ)]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)).mpr hnum

private lemma card_filter_adj_and_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w v : V) :
    (Finset.univ.filter (fun z : V ↦ G.Adj w z ∧ G.Adj z v)).card =
      (G.commonNeighbors w v).ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [mem_commonNeighbors, G.adj_comm]

private lemma walkDist_three_apply_eq_sum_walkDist_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w v : V) :
    walkDist G w 3 v = ∑ x : V, srwTransitionMatrix G w x * walkDist G x 2 v := by
  rw [walkDist_apply, show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← walkDist_apply]

/-- For any nonnegative weight vector `μ : V → ℝ` on a finite simple graph `G`, the weighted
expected hitting time `measureHittingTime G μ v` is nonnegative. -/
theorem measureHittingTime_nonneg {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} {μ : V → ℝ} {v : V}
    (hμ_nn : ∀ u, 0 ≤ μ u) : 0 ≤ measureHittingTime G μ v := by
  rw [measureHittingTime_def]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hμ_nn u) (srwHittingTime_nonneg G u v)

/-- If `μ : V → ℝ` is a nonnegative weight vector of total mass `1` and `srwHittingTime G u v ≤ M`
for every vertex `u`, then `measureHittingTime G μ v ≤ M`. -/
theorem measureHittingTime_le_of_srwHittingTime_le {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} {μ : V → ℝ} {v : V}
    {M : ℝ} (hμ_nn : ∀ u, 0 ≤ μ u) (hμ_sum : ∑ u : V, μ u = 1)
    (hH : ∀ u, srwHittingTime G u v ≤ M) : (measureHittingTime G) μ v ≤ M := by
  rw [measureHittingTime_def]
  calc ∑ u : V, μ u * srwHittingTime G u v
      ≤ ∑ u : V, μ u * M :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hH u) (hμ_nn u)
    _ = M := by rw [← Finset.sum_mul, hμ_sum, one_mul]

private lemma tendsto_inter_one {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {μ : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (μ n)]
    {A B : ∀ n, Set (α n)} (hAm : ∀ n, MeasurableSet (A n)) (hBm : ∀ n, MeasurableSet (B n))
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (nhds 1))
    (hB : Tendsto (fun n ↦ (μ n).real (B n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (μ n).real (A n ∩ B n)) atTop (nhds 1) := by
  have hlo : Tendsto (fun n ↦ (μ n).real (A n) + (μ n).real (B n) - 1) atTop (nhds 1) := by
    have h := (hA.add hB).sub (tendsto_const_nhds (x := (1 : ℝ))); norm_num at h; exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ measureReal_le_one)
  have hcompl : (μ n).real (A n ∩ B n)ᶜ ≤ (μ n).real (A n)ᶜ + (μ n).real (B n)ᶜ :=
    Set.compl_inter (A n) (B n) ▸ measureReal_union_le _ _
  rw [probReal_compl_eq_one_sub ((hAm n).inter (hBm n)),
    probReal_compl_eq_one_sub (hAm n), probReal_compl_eq_one_sub (hBm n)] at hcompl
  linarith

private lemma eventually_three_mul_sqrt_mul_log_le {p : ℝ} (hp0 : 0 < p) :
    ∀ᶠ n : ℕ in atTop,
      3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2 := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) < p ^ 4 / 36 :=
    (tendsto_order.mp hlog_div).2 _ (by positivity)
  filter_upwards [eventually_ge_atTop 3, hsmall] with n hn hln
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith [one_le_log_of_three_le hn]
  have hlt : Real.log (n : ℝ) < (n : ℝ) * (p ^ 4 / 36) := by
    have h := (div_lt_iff₀ hn_pos).mp hln; linarith
  have hsq : (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 ≤ ((n : ℝ) * p ^ 2 / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlt.le hn_pos.le; nlinarith
  nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ)),
    show (0 : ℝ) ≤ (n : ℝ) * p ^ 2 / 2 by positivity]

private lemma eventually_three_mul_sqrt_mul_log_add_one_le {p : ℝ} (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop,
      3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 1 ≤ (n : ℝ) * (1 - p) / 2 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hr : 0 < Real.sqrt ((1 - p) / 2) := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [eventually_three_mul_sqrt_mul_log_le hr,
    eventually_ge_atTop ⌈4 / (1 - p)⌉₊] with n hn1 hn2
  rw [Real.sq_sqrt (by positivity)] at hn1
  have hn2_cast : 4 / (1 - p) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
  have hn2' : 4 ≤ (n : ℝ) * (1 - p) := (div_le_iff₀ hq).mp hn2_cast
  linarith

end Helpers

/-! ### 1. Concentrated Diameter-Two Regularity Predicate -/

section WellConcentrated

/-- Deterministic regularity predicate capturing the typical structural, degree, codegree,
edge-count, and 3-step `ℓ¹` random-walk mixing concentration of `G(Fin n, p)` at edge density `p`
and mixing constant `c_mix`. -/
structure IsWellConcentratedAt {n : ℕ} (G : SimpleGraph (Fin n)) (p c_mix : ℝ) : Prop where
  /-- `G` is connected. -/
  connected : G.Connected
  /-- `G` has diameter `2`. -/
  diam_eq_two : G.diam = 2
  /-- Uniform vertex-degree concentration around `n * p`. -/
  abs_ncard_neighborSet_sub_le : ∀ u : Fin n,
    |((G.neighborSet u).ncard : ℝ) - (n : ℝ) * p| ≤
      3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  /-- Uniform common-neighbor (codegree) concentration around `n * p ^ 2`. -/
  abs_ncard_commonNeighbors_sub_le : ∀ u v : Fin n, u ≠ v →
    |((G.commonNeighbors u v).ncard : ℝ) - (n : ℝ) * p ^ 2| ≤
      3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  /-- Total edge-count concentration: `|2 * |E| - n ^ 2 * p| ≤ 4 * n * √(log n)`. -/
  abs_two_mul_ncard_edgeSet_sub_le :
    |2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * p| ≤
      4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))
  /-- Uniform 3-step `ℓ¹` mixing to `srwStationaryDist G` at rate `c_mix * (log n / n)`. -/
  sum_abs_walkDist_three_sub_srwStationaryDist_le : ∀ u : Fin n,
    ∑ a : Fin n, |walkDist G u 3 a - srwStationaryDist G a| ≤
      c_mix * (Real.log (n : ℝ) / (n : ℝ))

/-- Characterization of `IsWellConcentratedAt` as an explicit conjunction. -/
theorem isWellConcentratedAt_iff {n : ℕ} (G : SimpleGraph (Fin n)) (p c_mix : ℝ) :
    IsWellConcentratedAt G p c_mix ↔
      G.Connected ∧
      G.diam = 2 ∧
      (∀ u : Fin n, |((G.neighborSet u).ncard : ℝ) - (n : ℝ) * p| ≤
        3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ∧
      (∀ u v : Fin n, u ≠ v → |((G.commonNeighbors u v).ncard : ℝ) - (n : ℝ) * p ^ 2| ≤
        3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ∧
      |2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * p| ≤
        4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ∧
      (∀ u : Fin n, ∑ a : Fin n, |walkDist G u 3 a - srwStationaryDist G a| ≤
        c_mix * (Real.log (n : ℝ) / (n : ℝ))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

private def cycleFour : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

private instance : DecidableRel cycleFour.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val))

private lemma ncard_neighborSet_cycleFour (u : Fin 4) : (cycleFour.neighborSet u).ncard = 2 := by
  rw [cycleFour.ncard_neighborSet u]; fin_cases u <;> decide

private lemma ncard_edgeSet_cycleFour : cycleFour.edgeSet.ncard = 4 := by
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet]; decide

private lemma ncard_commonNeighbors_cycleFour (u v : Fin 4) (huv : u ≠ v) :
    (cycleFour.commonNeighbors u v).ncard = 0 ∨ (cycleFour.commonNeighbors u v).ncard = 2 := by
  rw [← card_filter_adj_and_adj cycleFour u v]
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide

private lemma walkDist_three_cycleFour (u a : Fin 4) :
    walkDist cycleFour u 3 a = if (u.val + a.val) % 2 = 1 then (1 / 2 : ℝ) else 0 := by
  have hM : ∀ x y : Fin 4, srwTransitionMatrix cycleFour x y =
      if cycleFour.Adj x y then (1 / 2 : ℝ) else 0 := fun x y ↦ by
    rw [srwTransitionMatrix_apply cycleFour, ncard_neighborSet_cycleFour x]; norm_num
  have h2 : ∀ x y : Fin 4, walkDist cycleFour x 2 y =
      if (x.val + y.val) % 2 = 0 then (1 / 2 : ℝ) else 0 := fun x y ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, walkDist_succ_apply cycleFour]
    simp_rw [walkDist_one_eq_srwTransitionMatrix cycleFour, hM]
    fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_four, cycleFour] <;> norm_num
  rw [walkDist_three_apply_eq_sum_walkDist_two]
  simp_rw [hM, h2]
  fin_cases u <;> fin_cases a <;> simp [Fin.sum_univ_four, cycleFour] <;> norm_num

/-- Concrete non-degenerate instantiation of `IsWellConcentratedAt`: the 4-cycle on
`Fin 4` is neither complete nor edgeless and satisfies `IsWellConcentratedAt (1 / 2) 4`. -/
theorem isWellConcentratedAt_cycleFour_benchmark :
    ∃ G : SimpleGraph (Fin 4), G ≠ ⊤ ∧ G ≠ ⊥ ∧ IsWellConcentratedAt G (1 / 2) 4 := by
  refine ⟨cycleFour, ?_, ?_, ?_⟩
  · intro htop; have hadj : cycleFour.Adj 0 2 := by rw [htop]; decide
    exact absurd hadj (by decide)
  · intro hbot; have hadj : cycleFour.Adj 0 1 := by decide
    rw [hbot] at hadj; exact hadj
  · have hlog4 : (1 : ℝ) ≤ Real.log ((4 : ℕ) : ℝ) := one_le_log_of_three_le (by omega)
    have hlog4' : (1 : ℝ) ≤ Real.log (4 : ℝ) := by simpa using hlog4
    have hsqrt4 : (2 : ℝ) ≤ Real.sqrt ((4 : ℝ) * Real.log (4 : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h01 : cycleFour.Adj 0 1 := by decide
    have h12 : cycleFour.Adj 1 2 := by decide
    have h30 : cycleFour.Adj 3 0 := by decide
    have hreach0 : ∀ v : Fin 4, cycleFour.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h30.symm.reachable
    have hconn : cycleFour.Connected := ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
    have hediam_le : cycleFour.ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ by
      by_cases huv : u = v
      · simp [huv]
      · by_cases hadj : cycleFour.Adj u v
        · rw [edist_eq_one_iff_adj.mpr hadj]; norm_num
        · have hcn : (cycleFour.commonNeighbors u v).Nonempty := by
            fin_cases u <;> fin_cases v <;>
              first | exact absurd rfl huv | exact absurd (by decide : cycleFour.Adj _ _) hadj
                    | exact ⟨1, by decide, by decide⟩ | exact ⟨0, by decide, by decide⟩
          rw [edist_eq_two_iff.mpr ⟨huv, hadj, hcn⟩]
    have hed02 : cycleFour.edist 0 2 = 2 :=
      edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, h01, h12.symm⟩⟩
    have hediam : cycleFour.ediam = 2 :=
      le_antisymm hediam_le (hed02.symm.trans_le edist_le_ediam)
    refine ⟨hconn, by rw [diam, hediam]; rfl, fun u ↦ ?_, fun u v huv ↦ ?_, ?_, fun u ↦ ?_⟩
    · rw [ncard_neighborSet_cycleFour u]
      rw [show |((2 : ℕ) : ℝ) - ((4 : ℕ) : ℝ) * (1 / 2 : ℝ)| = 0 by norm_num]; positivity
    · have hsqrt_cast : (2 : ℝ) ≤ Real.sqrt (((4 : ℕ) : ℝ) * Real.log ((4 : ℕ) : ℝ)) := by
        simpa using hsqrt4
      rcases ncard_commonNeighbors_cycleFour u v huv with h0 | h2
      · rw [h0, show |((0 : ℕ) : ℝ) - ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2| = 1 by norm_num]; linarith
      · rw [h2, show |((2 : ℕ) : ℝ) - ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2| = 1 by norm_num]; linarith
    · rw [ncard_edgeSet_cycleFour]
      rw [show |2 * ((4 : ℕ) : ℝ) - ((4 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ)| = 0 by norm_num]; positivity
    · have hstat : ∀ a : Fin 4, srwStationaryDist cycleFour a = (1 / 4 : ℝ) := fun a ↦ by
        rw [srwStationaryDist_def cycleFour, ncard_neighborSet_cycleFour a,
          ncard_edgeSet_cycleFour]; norm_num
      have hsum1 :
          ∑ a : Fin 4, |walkDist cycleFour u 3 a - srwStationaryDist cycleFour a| = 1 := by
        simp_rw [walkDist_three_cycleFour, hstat]
        fin_cases u <;> simp [Fin.sum_univ_four] <;> norm_num
      rw [hsum1, show (4 : ℝ) * (Real.log ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) =
        Real.log ((4 : ℕ) : ℝ) by push_cast; ring]
      exact hlog4

/-- **High-probability regularity in `G(Fin n, p)`**: for any fixed `p : unitInterval` with
`0 < (p : ℝ)` and `(p : ℝ) < 1`, there exists `c_mix > 0` such that `G(Fin n, p)` satisfies
`IsWellConcentratedAt (p : ℝ) c_mix` with probability tending to `1` as `n → ∞`. -/
theorem exists_const_tendsto_binomialRandom_isWellConcentratedAt {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c_mix > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) | IsWellConcentratedAt G (p : ℝ) c_mix})
      atTop (nhds 1) := by
  classical
  obtain ⟨c_mix, hcmix_pos, hmix⟩ := tendsto_binomialRandom_walk_l1_mixing_three hp0 hp1
  have hm : ∀ (n : ℕ) (S : Set (SimpleGraph (Fin n))), MeasurableSet S :=
    fun _ S ↦ (Set.toFinite S).measurableSet
  have h12 := tendsto_inter_one (fun n ↦ hm n _) (fun n ↦ hm n _)
    (tendsto_binomialRandom_real_connected_and_diam_eq_two hp0 hp1)
    (tendsto_binomialRandom_real_forall_abs_neighborSet_ncard_sub_le p)
  have h123 := tendsto_inter_one (fun n ↦ hm n _) (fun n ↦ hm n _) h12
    (tendsto_binomialRandom_real_forall_abs_commonNeighbors_sub_le p)
  have h1234 := tendsto_inter_one (fun n ↦ hm n _) (fun n ↦ hm n _) h123
    (tendsto_binomialRandom_real_abs_two_mul_edgeSet_ncard_sub_le p)
  have hall := tendsto_inter_one (fun n ↦ hm n _) (fun n ↦ hm n _) h1234 hmix
  refine ⟨c_mix, hcmix_pos,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hall tendsto_const_nhds (fun n ↦ ?_)
      (fun _ ↦ measureReal_le_one)⟩
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  exact ⟨hG.1.1.1.1.1, hG.1.1.1.1.2, hG.1.1.1.2, hG.1.1.2, hG.1.2, hG.2⟩

/-- **Asymptotic transfer principle for `IsWellConcentratedAt`**: for fixed `p : unitInterval` with
`0 < (p : ℝ)` and `(p : ℝ) < 1`, any graph property `P c_mix n` implied by
`IsWellConcentratedAt G (p : ℝ) c_mix` whenever `3 ≤ n`,
`3 * √(n * log n) ≤ n * p ^ 2 / 2`, and `3 * √(n * log n) + 1 ≤ n * (1 - p) / 2` holds in
`G(Fin n, p)` with probability tending to `1` as `n → ∞` for some `c_mix > 0`. -/
theorem tendsto_binomialRandom_of_isWellConcentratedAt {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (P : ℝ → ∀ n : ℕ, SimpleGraph (Fin n) → Prop)
    (hP : ∀ c_mix > 0, ∀ n : ℕ, 3 ≤ n →
      3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * (p : ℝ) ^ 2 / 2 →
      3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 1 ≤ (n : ℝ) * (1 - (p : ℝ)) / 2 →
      ∀ G : SimpleGraph (Fin n), IsWellConcentratedAt G (p : ℝ) c_mix → P c_mix n G) :
    ∃ c_mix > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) | P c_mix n G})
      atTop (nhds 1) := by
  obtain ⟨c_mix, hcmix_pos, hconc⟩ :=
    exists_const_tendsto_binomialRandom_isWellConcentratedAt hp0 hp1
  refine ⟨c_mix, hcmix_pos,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩
  filter_upwards [eventually_ge_atTop 3, eventually_three_mul_sqrt_mul_log_le hp0,
    eventually_three_mul_sqrt_mul_log_add_one_le hp1] with n hn hrad hrad_compl
  exact measureReal_mono (fun G hG ↦ hP c_mix hcmix_pos n hn hrad hrad_compl G hG)
    (measure_ne_top _ _)

end WellConcentrated

/-! ### 2. Derived Degree, Codegree, Edge-Count, and Inverse-Degree Bounds -/

section BasicConsequences

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p c_mix : ℝ}

/-- Lower bound `n * p / 2 ≤ deg(u)` on every vertex of a well-concentrated graph in the
asymptotic regime `3 * √(n * log n) ≤ n * p ^ 2 / 2`. -/
theorem IsWellConcentratedAt.ncard_neighborSet_ge (hG : (IsWellConcentratedAt G) p c_mix)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) (u : Fin n) :
    (n : ℝ) * p / 2 ≤ ((G.neighborSet u).ncard : ℝ) := by
  have hdev := (abs_le.mp (hG.abs_ncard_neighborSet_sub_le u)).1
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp2 : p ^ 2 ≤ p := by nlinarith
  nlinarith

/-- Upper bound `deg(u) ≤ 2 * n * p` on every vertex of a well-concentrated graph in the
asymptotic regime `3 * √(n * log n) ≤ n * p ^ 2 / 2`. -/
theorem IsWellConcentratedAt.ncard_neighborSet_le (hG : (IsWellConcentratedAt G) p c_mix)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) (u : Fin n) :
    ((G.neighborSet u).ncard : ℝ) ≤ 2 * (n : ℝ) * p := by
  have hdev := (abs_le.mp (hG.abs_ncard_neighborSet_sub_le u)).2
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp2 : p ^ 2 ≤ p := by nlinarith
  nlinarith

/-- Lower bound `n * p ^ 2 / 2 ≤ (G.commonNeighbors u v).ncard` for distinct vertices `u ≠ v` of a
well-concentrated graph in the regime `3 * √(n * log n) ≤ n * p ^ 2 / 2`. -/
theorem IsWellConcentratedAt.ncard_commonNeighbors_ge (hG : (IsWellConcentratedAt G) p c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {u v : Fin n} (huv : u ≠ v) :
    (n : ℝ) * p ^ 2 / 2 ≤ ((G.commonNeighbors u v).ncard : ℝ) := by
  have hdev := (abs_le.mp (hG.abs_ncard_commonNeighbors_sub_le u v huv)).1; linarith

/-- Upper bound `(G.commonNeighbors u v).ncard ≤ 2 * n * p ^ 2` for distinct vertices `u ≠ v` of a
well-concentrated graph in the regime `3 * √(n * log n) ≤ n * p ^ 2 / 2`. -/
theorem IsWellConcentratedAt.ncard_commonNeighbors_le (hG : (IsWellConcentratedAt G) p c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {u v : Fin n} (huv : u ≠ v) :
    ((G.commonNeighbors u v).ncard : ℝ) ≤ 2 * (n : ℝ) * p ^ 2 := by
  have hdev := (abs_le.mp (hG.abs_ncard_commonNeighbors_sub_le u v huv)).2
  have hnn : (0 : ℝ) ≤ (n : ℝ) * p ^ 2 := by positivity
  linarith

private lemma four_mul_n_sqrt_log_le_half_sq_mul (hn : 3 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) :
    4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) ^ 2 * p / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h43 : (4 / 3 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    refine Real.sqrt_le_sqrt ?_
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [show ((4 / 3 : ℝ) ^ 2 : ℝ) ≤ 3 by norm_num]
  have hsplit : 4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) =
      (4 / 3 : ℝ) * Real.sqrt (n : ℝ) * (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
    rw [Real.sqrt_mul hn_pos.le]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc 4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))
        = 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := by rw [hsq]
      _ = (4 / 3 : ℝ) * Real.sqrt (n : ℝ) *
            (3 * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) := by ring
  rw [hsplit]
  calc (4 / 3 : ℝ) * Real.sqrt (n : ℝ) * (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      ≤ (4 / 3 : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) * p ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hrad (by positivity)
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) * ((n : ℝ) * p / 2) := by
        have hp2 : p ^ 2 ≤ p := by nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right h43 hsqrt_pos.le) (by nlinarith)
          (by positivity) (by positivity)
    _ = (n : ℝ) ^ 2 * p / 2 := by rw [Real.mul_self_sqrt hn_pos.le]; ring

/-- Lower bound `n ^ 2 * p / 2 ≤ 2 * |E|` on a well-concentrated graph. -/
theorem IsWellConcentratedAt.two_mul_ncard_edgeSet_ge (hG : (IsWellConcentratedAt G) p c_mix)
    (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) :
    (n : ℝ) ^ 2 * p / 2 ≤ 2 * (G.edgeSet.ncard : ℝ) := by
  have hdev := (abs_le.mp hG.abs_two_mul_ncard_edgeSet_sub_le).1
  linarith [four_mul_n_sqrt_log_le_half_sq_mul hn hp0 hp1 hrad]

/-- Upper bound `2 * |E| ≤ 2 * n ^ 2 * p` on a well-concentrated graph. -/
theorem IsWellConcentratedAt.two_mul_ncard_edgeSet_le (hG : (IsWellConcentratedAt G) p c_mix)
    (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) :
    2 * (G.edgeSet.ncard : ℝ) ≤ 2 * (n : ℝ) ^ 2 * p := by
  have hdev := (abs_le.mp hG.abs_two_mul_ncard_edgeSet_sub_le).2
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 * p := by positivity
  linarith [four_mul_n_sqrt_log_le_half_sq_mul hn hp0 hp1 hrad]

/-- Upper bound `2 * |E| / deg(v) ≤ 4 * n` for every vertex `v` of a well-concentrated graph. -/
theorem IsWellConcentratedAt.two_mul_ncard_edgeSet_div_ncard_neighborSet_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) (v : Fin n) :
    2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) ≤ 4 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdv_lo := hG.ncard_neighborSet_ge hp0 hp1 hrad v
  have h2E_hi := hG.two_mul_ncard_edgeSet_le hn hp0 hp1 hrad
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hdv_lo)]
  nlinarith

/-- Deviation of `2 * |E| / deg(v)` from `n`:
`|2 * |E| / deg(v) - n| ≤ (14 / p) * √(n * log n)`. -/
theorem IsWellConcentratedAt.abs_two_mul_ncard_edgeSet_div_sub_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) (v : Fin n) :
    |2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - (n : ℝ)| ≤
      (14 / p) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith [one_le_log_of_three_le hn]
  have hdv_lo := hG.ncard_neighborSet_ge hp0 hp1 hrad v
  have hdv_pos : 0 < ((G.neighborSet v).ncard : ℝ) := lt_of_lt_of_le (by positivity) hdv_lo
  have hdiff : 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - (n : ℝ) =
      ((2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * p) -
        (n : ℝ) * (((G.neighborSet v).ncard : ℝ) - (n : ℝ) * p)) /
        ((G.neighborSet v).ncard : ℝ) := by field_simp [hdv_pos.ne']; ring
  rw [hdiff, abs_div, abs_of_pos hdv_pos]
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt (by have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
                          nlinarith)
  have hnum : |(2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * p) -
        (n : ℝ) * (((G.neighborSet v).ncard : ℝ) - (n : ℝ) * p)| ≤
      7 * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    calc _ ≤ |2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * p| +
              |(n : ℝ) * (((G.neighborSet v).ncard : ℝ) - (n : ℝ) * p)| := abs_sub _ _
      _ = |2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * p| +
            (n : ℝ) * |((G.neighborSet v).ncard : ℝ) - (n : ℝ) * p| := by
          rw [abs_mul, abs_of_pos hn_pos]
      _ ≤ 4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) +
            (n : ℝ) * (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
          add_le_add hG.abs_two_mul_ncard_edgeSet_sub_le
            (mul_le_mul_of_nonneg_left (hG.abs_ncard_neighborSet_sub_le v) hn_pos.le)
      _ ≤ 7 * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by nlinarith
  calc _ ≤ (7 * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) / ((n : ℝ) * p / 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hdv_lo
    _ = (14 / p) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        field_simp [hn_pos.ne', hp0.ne']; ring

/-- Inverse-degree concentration around `1 / (n * p)`:
`|deg(u)⁻¹ - (n * p)⁻¹| ≤ (6 / p ^ 2) * (√(log n) / n ^ (3 / 2))`. -/
theorem IsWellConcentratedAt.abs_inv_ncard_neighborSet_sub_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) (u : Fin n) :
    |((G.neighborSet u).ncard : ℝ)⁻¹ - ((n : ℝ) * p)⁻¹| ≤
      (6 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdu_lo := hG.ncard_neighborSet_ge hp0 hp1 hrad u
  have hdu_pos : 0 < ((G.neighborSet u).ncard : ℝ) := lt_of_lt_of_le (by positivity) hdu_lo
  have hnp_pos : 0 < (n : ℝ) * p := by positivity
  have hdiff : ((G.neighborSet u).ncard : ℝ)⁻¹ - ((n : ℝ) * p)⁻¹ =
      ((n : ℝ) * p - ((G.neighborSet u).ncard : ℝ)) /
        (((G.neighborSet u).ncard : ℝ) * ((n : ℝ) * p)) := by
    field_simp [hdu_pos.ne', hnp_pos.ne']
  rw [hdiff, abs_div, abs_of_pos (mul_pos hdu_pos hnp_pos), abs_sub_comm]
  calc _ ≤ (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) / (((n : ℝ) * p / 2) * ((n : ℝ) * p)) :=
        div_le_div₀ (by positivity) (hG.abs_ncard_neighborSet_sub_le u) (by positivity)
          (mul_le_mul_of_nonneg_right hdu_lo hnp_pos.le)
    _ = (6 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
        rw [Real.sqrt_mul hn_pos.le, rpow_three_halves_eq_mul_sqrt hn_pos.le]
        field_simp [hn_pos.ne', hp0.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring

/-- Pairwise inverse-degree oscillation bound:
`|deg(w₁)⁻¹ - deg(w₂)⁻¹| ≤ (12 / p ^ 2) * (√(log n) / n ^ (3 / 2))`. -/
theorem IsWellConcentratedAt.abs_inv_ncard_neighborSet_sub_inv_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    (w₁ w₂ : Fin n) :
    |((G.neighborSet w₁).ncard : ℝ)⁻¹ - ((G.neighborSet w₂).ncard : ℝ)⁻¹| ≤
      (12 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have h1 := hG.abs_inv_ncard_neighborSet_sub_le hn hp0 hp1 hrad w₁
  have h2 := hG.abs_inv_ncard_neighborSet_sub_le hn hp0 hp1 hrad w₂
  have htri := abs_sub_le ((G.neighborSet w₁).ncard : ℝ)⁻¹ ((n : ℝ) * p)⁻¹
    ((G.neighborSet w₂).ncard : ℝ)⁻¹
  rw [abs_sub_comm ((n : ℝ) * p)⁻¹] at htri
  exact (htri.trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma walkDist_succ_le (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    (w : Fin n) (k : ℕ) (v : Fin n) :
    walkDist G w (k + 1) v ≤ 2 / ((n : ℝ) * p) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeg_pos : ∀ u : Fin n, 0 < (G.neighborSet u).ncard := fun u ↦ by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * p / 2)
      (hG.ncard_neighborSet_ge hp0 hp1 hrad u)
  have hP_le : ∀ z : Fin n, srwTransitionMatrix G z v ≤ 2 / ((n : ℝ) * p) := fun z ↦ by
    rw [srwTransitionMatrix_apply G]
    split_ifs
    · calc ((G.neighborSet z).ncard : ℝ)⁻¹
          ≤ ((n : ℝ) * p / 2)⁻¹ :=
            inv_anti₀ (by positivity) (hG.ncard_neighborSet_ge hp0 hp1 hrad z)
        _ = 2 / ((n : ℝ) * p) := by field_simp [hn_pos.ne', hp0.ne']
    · positivity
  rw [walkDist_succ_apply G]
  calc ∑ z : Fin n, walkDist G w k z * srwTransitionMatrix G z v
      ≤ ∑ z : Fin n, walkDist G w k z * (2 / ((n : ℝ) * p)) :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hP_le z) (walkDist_nonneg G w k z)
    _ = 2 / ((n : ℝ) * p) := by rw [← Finset.sum_mul, sum_walkDist hdeg_pos w k, one_mul]

end BasicConsequences

/-! ### 3. Two-Step and Three-Step Arrival Probability Asymptotics -/

section TwoStepAsymptotics

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p c_mix : ℝ}

/-- Neighbor-overlap fraction estimate (`#N_A(w) / deg(w) = |A| / n + O(√(log n) / √n)`):
for any distinct vertices `w ≠ v` of a well-concentrated graph,
`|(G.commonNeighbors w v).ncard / deg(w) - deg(v) / n| ≤ (12 / p + 3) * (√(log n) / √n)`. -/
theorem IsWellConcentratedAt.abs_ncard_commonNeighbors_div_ncard_neighborSet_sub_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |((G.commonNeighbors w v).ncard : ℝ) / ((G.neighborSet w).ncard : ℝ) -
        ((G.neighborSet v).ncard : ℝ) / (n : ℝ)| ≤
      (12 / p + 3) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdw_lo := hG.ncard_neighborSet_ge hp0 hp1 hrad w
  have hdw_pos : 0 < ((G.neighborSet w).ncard : ℝ) := lt_of_lt_of_le (by positivity) hdw_lo
  have hterm1 : |((G.commonNeighbors w v).ncard : ℝ) / ((G.neighborSet w).ncard : ℝ) - p| ≤
      (12 / p) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
    have hdiff : ((G.commonNeighbors w v).ncard : ℝ) / ((G.neighborSet w).ncard : ℝ) - p =
        ((((G.commonNeighbors w v).ncard : ℝ) - (n : ℝ) * p ^ 2) -
          p * (((G.neighborSet w).ncard : ℝ) - (n : ℝ) * p)) /
          ((G.neighborSet w).ncard : ℝ) := by field_simp [hdw_pos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hdw_pos]
    have hnum : |(((G.commonNeighbors w v).ncard : ℝ) - (n : ℝ) * p ^ 2) -
          p * (((G.neighborSet w).ncard : ℝ) - (n : ℝ) * p)| ≤
        6 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      calc _ ≤ |((G.commonNeighbors w v).ncard : ℝ) - (n : ℝ) * p ^ 2| +
                |p * (((G.neighborSet w).ncard : ℝ) - (n : ℝ) * p)| := abs_sub _ _
        _ = |((G.commonNeighbors w v).ncard : ℝ) - (n : ℝ) * p ^ 2| +
              p * |((G.neighborSet w).ncard : ℝ) - (n : ℝ) * p| := by rw [abs_mul, abs_of_pos hp0]
        _ ≤ 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
              p * (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
            add_le_add (hG.abs_ncard_commonNeighbors_sub_le w v hwv)
              (mul_le_mul_of_nonneg_left (hG.abs_ncard_neighborSet_sub_le w) hp0.le)
        _ ≤ 6 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
            nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))]
    calc _ ≤ (6 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) / ((n : ℝ) * p / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hdw_lo
      _ = (12 / p) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
          rw [Real.sqrt_mul hn_pos.le]; field_simp [hn_pos.ne', hp0.ne', hsqrt_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]; ring
  have hterm2 : |((G.neighborSet v).ncard : ℝ) / (n : ℝ) - p| ≤
      3 * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
    have hdiff : ((G.neighborSet v).ncard : ℝ) / (n : ℝ) - p =
        (((G.neighborSet v).ncard : ℝ) - (n : ℝ) * p) / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hn_pos]
    calc _ ≤ (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) / (n : ℝ) :=
          div_le_div_of_nonneg_right (hG.abs_ncard_neighborSet_sub_le v) hn_pos.le
      _ = 3 * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
          rw [Real.sqrt_mul hn_pos.le]; field_simp [hn_pos.ne', hsqrt_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]; ring
  have htri := abs_sub_le
    (((G.commonNeighbors w v).ncard : ℝ) / ((G.neighborSet w).ncard : ℝ)) p
    (((G.neighborSet v).ncard : ℝ) / (n : ℝ))
  rw [abs_sub_comm p] at htri
  exact (htri.trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

/-- **Two-step arrival probability asymptotics**, valid uniformly for all distinct vertices
`w ≠ v` (both non-neighbors `w ∈ B` and neighbors `w ∈ A`):
`|walkDist G w 2 v - deg(v) / (n ^ 2 * p)| ≤ (24 / p ^ 2 + 18 / p) * (√(log n) / n ^ (3 / 2))`.
-/
theorem IsWellConcentratedAt.walkDist_two_sub_degree_div_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |walkDist G w 2 v - ((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p)| ≤
      (24 / p ^ 2 + 18 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let S : Finset (Fin n) := Finset.univ.filter (fun z : Fin n ↦ G.Adj w z ∧ G.Adj z v)
  have hScard : (S.card : ℝ) = ((G.commonNeighbors w v).ncard : ℝ) := by
    exact_mod_cast card_filter_adj_and_adj G w v
  have hS_pos : 0 < (S.card : ℝ) :=
    hScard ▸ lt_of_lt_of_le (by positivity) (hG.ncard_commonNeighbors_ge hrad hwv)
  let a : ℝ := ((G.commonNeighbors w v).ncard : ℝ) / ((G.neighborSet w).ncard : ℝ)
  let a₀ : ℝ := ((G.neighborSet v).ncard : ℝ) / (n : ℝ)
  let b : ℝ := (S.card : ℝ)⁻¹ * ∑ z ∈ S, ((G.neighborSet z).ncard : ℝ)⁻¹
  let b₀ : ℝ := ((n : ℝ) * p)⁻¹
  have hw2 : (walkDist G) w 2 v = a * b := by
    rw [walkDist_two G w v]; dsimp only [a, b]; rw [← hScard]
    change ((G.neighborSet w).ncard : ℝ)⁻¹ * ∑ z ∈ S, ((G.neighborSet z).ncard : ℝ)⁻¹ = _
    field_simp [hS_pos.ne']
  have htarget : ((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p) = a₀ * b₀ := by
    dsimp only [a₀, b₀]; field_simp [hn_pos.ne', hp0.ne']
  have hb_nn : 0 ≤ b :=
    mul_nonneg (inv_nonneg.mpr hS_pos.le) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hb_le : b ≤ 2 / ((n : ℝ) * p) := by
    dsimp only [b]
    have hinv : ∀ z ∈ S, ((G.neighborSet z).ncard : ℝ)⁻¹ ≤ 2 / ((n : ℝ) * p) := fun z _ ↦ by
      calc ((G.neighborSet z).ncard : ℝ)⁻¹
          ≤ ((n : ℝ) * p / 2)⁻¹ :=
            inv_anti₀ (by positivity) (hG.ncard_neighborSet_ge hp0 hp1 hrad z)
        _ = 2 / ((n : ℝ) * p) := by field_simp [hn_pos.ne', hp0.ne']
    calc (S.card : ℝ)⁻¹ * ∑ z ∈ S, ((G.neighborSet z).ncard : ℝ)⁻¹
        ≤ (S.card : ℝ)⁻¹ * ∑ _z ∈ S, (2 / ((n : ℝ) * p)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinv) (inv_nonneg.mpr hS_pos.le)
      _ = 2 / ((n : ℝ) * p) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
  have hb_dev : |b - b₀| ≤
      (6 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hsub : b - b₀ = (S.card : ℝ)⁻¹ * ∑ z ∈ S, (((G.neighborSet z).ncard : ℝ)⁻¹ - b₀) := by
      dsimp only [b]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hS_pos.ne', one_mul]
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
    calc (S.card : ℝ)⁻¹ * |∑ z ∈ S, (((G.neighborSet z).ncard : ℝ)⁻¹ - b₀)|
        ≤ (S.card : ℝ)⁻¹ * ∑ z ∈ S, |((G.neighborSet z).ncard : ℝ)⁻¹ - b₀| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hS_pos.le)
      _ ≤ (S.card : ℝ)⁻¹ * ∑ _z ∈ S,
            ((6 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun z _ ↦ hG.abs_inv_ncard_neighborSet_sub_le hn hp0 hp1 hrad z)
            (inv_nonneg.mpr hS_pos.le)
      _ = (6 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
  have ha_dev := hG.abs_ncard_commonNeighbors_div_ncard_neighborSet_sub_le hn hp0 hp1 hrad hwv
  have ha0_nn : 0 ≤ a₀ := by dsimp only [a₀]; positivity
  have ha0_le : a₀ ≤ 2 * p := by
    dsimp only [a₀]; rw [div_le_iff₀ hn_pos]; linarith [hG.ncard_neighborSet_le hp0 hp1 hrad v]
  have h1 : |(a - a₀) * b| ≤
      (24 / p ^ 2 + 6 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [abs_mul, abs_of_nonneg hb_nn]
    calc |a - a₀| * b
        ≤ ((12 / p + 3) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ))) *
            (2 / ((n : ℝ) * p)) := mul_le_mul ha_dev hb_le hb_nn (by positivity)
      _ = (24 / p ^ 2 + 6 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [rpow_three_halves_eq_mul_sqrt hn_pos.le]
          field_simp [hn_pos.ne', hp0.ne', hsqrt_pos.ne']; ring
  have h2 : |a₀ * (b - b₀)| ≤
      (12 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [abs_mul, abs_of_nonneg ha0_nn]
    calc a₀ * |b - b₀|
        ≤ (2 * p) * ((6 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2))) :=
          mul_le_mul ha0_le hb_dev (abs_nonneg _) (by positivity)
      _ = (12 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
          field_simp [hp0.ne']; ring
  rw [hw2, htarget, show a * b - a₀ * b₀ = (a - a₀) * b + a₀ * (b - b₀) by ring]
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- Two-step arrival probability centered at `1 / n`:
`|walkDist G w 2 v - n⁻¹| ≤ (24 / p ^ 2 + 21 / p) * (√(log n) / n ^ (3 / 2))`. -/
theorem IsWellConcentratedAt.abs_walkDist_two_sub_inv_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |walkDist G w 2 v - (n : ℝ)⁻¹| ≤
      (24 / p ^ 2 + 21 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1 := hG.walkDist_two_sub_degree_div_le hn hp0 hp1 hrad hwv
  have h2 : |((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p) - (n : ℝ)⁻¹| ≤
      (3 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hdiff : ((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p) - (n : ℝ)⁻¹ =
        (((G.neighborSet v).ncard : ℝ) - (n : ℝ) * p) / ((n : ℝ) ^ 2 * p) := by
      field_simp [hn_pos.ne', hp0.ne']
    have hden_pos : 0 < (n : ℝ) ^ 2 * p := by positivity
    rw [hdiff, abs_div, abs_of_pos hden_pos]
    calc |((G.neighborSet v).ncard : ℝ) - (n : ℝ) * p| / ((n : ℝ) ^ 2 * p)
        ≤ (3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) / ((n : ℝ) ^ 2 * p) :=
          div_le_div_of_nonneg_right (hG.abs_ncard_neighborSet_sub_le v) hden_pos.le
      _ = (3 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [Real.sqrt_mul hn_pos.le, rpow_three_halves_eq_mul_sqrt hn_pos.le]
          field_simp [hn_pos.ne', hp0.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
  have htri := abs_sub_le (walkDist G w 2 v)
    (((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p)) (n : ℝ)⁻¹
  exact (htri.trans (add_le_add h1 h2)).trans_eq (by ring)

/-- Pairwise difference of two-step arrival probabilities for distinct starting vertices
`w₁, w₂ ≠ v`:
`|walkDist G w₁ 2 v - walkDist G w₂ 2 v| ≤ (48 / p ^ 2 + 36 / p) * (√(log n) / n ^ (3 / 2))`. -/
theorem IsWellConcentratedAt.abs_walkDist_two_sub_walkDist_two_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w₁ w₂ v : Fin n} (hw₁ : w₁ ≠ v) (hw₂ : w₂ ≠ v) :
    |walkDist G w₁ 2 v - walkDist G w₂ 2 v| ≤
      (48 / p ^ 2 + 36 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have h1 := hG.walkDist_two_sub_degree_div_le hn hp0 hp1 hrad hw₁
  have h2 := hG.walkDist_two_sub_degree_div_le hn hp0 hp1 hrad hw₂
  have htri := abs_sub_le (walkDist G w₁ 2 v)
    (((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p)) (walkDist G w₂ 2 v)
  rw [abs_sub_comm (((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p))] at htri
  exact (htri.trans (add_le_add h1 h2)).trans_eq (by ring)

/-- **Simplified 3-step error-term estimate (`Error(w) = -2 |E| / (n² p) ± O(√(log n) / √n)`)**:
for every `w ≠ v` in a well-concentrated graph,
`|-P²(w, v) * (2 |E| / deg(v)) - (-2 |E| / (n² p))| ≤ (96 / p² + 72 / p) * (√(log n) / √n)`. -/
theorem IsWellConcentratedAt.abs_neg_walkDist_two_mul_edge_ratio_sub_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |-(walkDist G w 2 v * (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ))) -
        (-(2 * (G.edgeSet.ncard : ℝ) / ((n : ℝ) ^ 2 * p)))| ≤
      (96 / p ^ 2 + 72 / p) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdv_pos : 0 < ((G.neighborSet v).ncard : ℝ) :=
    lt_of_lt_of_le (by positivity) (hG.ncard_neighborSet_ge hp0 hp1 hrad v)
  have hrat_nn : 0 ≤ 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) := by positivity
  have hfactor : -(walkDist G w 2 v * (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ))) -
      (-(2 * (G.edgeSet.ncard : ℝ) / ((n : ℝ) ^ 2 * p))) =
      -(walkDist G w 2 v - ((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p)) *
        (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)) := by
    field_simp [hn_pos.ne', hp0.ne', hdv_pos.ne']; ring
  rw [hfactor, abs_mul, abs_neg, abs_of_nonneg hrat_nn]
  have hw2 := hG.walkDist_two_sub_degree_div_le hn hp0 hp1 hrad hwv
  have hrat := hG.two_mul_ncard_edgeSet_div_ncard_neighborSet_le hn hp0 hp1 hrad v
  calc |walkDist G w 2 v - ((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p)| *
        (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ))
      ≤ ((24 / p ^ 2 + 18 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2))) *
          (4 * (n : ℝ)) := mul_le_mul hw2 hrat hrat_nn (by positivity)
    _ = (96 / p ^ 2 + 72 / p) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
        rw [rpow_three_halves_eq_mul_sqrt hn_pos.le]; field_simp [hn_pos.ne', hsqrt_pos.ne']; ring

/-- Three-step arrival probability estimate at an arbitrary target `v` (without requiring `w ≠ v`):
`|walkDist G w 3 v - deg(v) / (n ^ 2 * p)| ≤ (28 / p ^ 2 + 18 / p) * (√(log n) / n ^ (3 / 2))`. -/
theorem IsWellConcentratedAt.abs_walkDist_three_sub_ncard_neighborSet_div_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    (w v : Fin n) :
    |walkDist G w 3 v - ((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p)| ≤
      (28 / p ^ 2 + 18 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdeg_pos : ∀ u : Fin n, 0 < (G.neighborSet u).ncard := fun u ↦ by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * p / 2)
      (hG.ncard_neighborSet_ge hp0 hp1 hrad u)
  let q₀ : ℝ := ((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p)
  have hsplit : (walkDist G) w 3 v - q₀ =
      srwTransitionMatrix G w v * (walkDist G v 2 v - q₀) +
        ∑ x ∈ Finset.univ.erase v, srwTransitionMatrix G w x * (walkDist G x 2 v - q₀) := by
    have hsum1 : ∑ x : Fin n, srwTransitionMatrix G w x = 1 := sum_srwTransitionMatrix (hdeg_pos w)
    have hall : (walkDist G) w 3 v - q₀ =
        ∑ x : Fin n, srwTransitionMatrix G w x * (walkDist G x 2 v - q₀) := by
      rw [walkDist_three_apply_eq_sum_walkDist_two]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [hall, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have hPwv_le : (srwTransitionMatrix G) w v ≤ 2 / ((n : ℝ) * p) :=
    walkDist_one_eq_srwTransitionMatrix G w v ▸ walkDist_succ_le hG hn hp0 hp1 hrad w 0 v
  have hq0_le : q₀ ≤ 2 / ((n : ℝ) * p) := by
    have hdv_hi := hG.ncard_neighborSet_le hp0 hp1 hrad v
    have h1 : q₀ ≤ 2 / (n : ℝ) := by
      dsimp only [q₀]; rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
  have hv_abs : |walkDist G v 2 v - q₀| ≤ 2 / ((n : ℝ) * p) := by
    have h1 := walkDist_succ_le hG hn hp0 hp1 hrad v 1 v
    have h2 := walkDist_nonneg G v 2 v
    have h3 : 0 ≤ q₀ := by dsimp only [q₀]; positivity
    rw [abs_le]; constructor <;> linarith
  have hterm_v : |srwTransitionMatrix G w v * (walkDist G v 2 v - q₀)| ≤
      (4 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [abs_mul, abs_of_nonneg (srwTransitionMatrix_nonneg G w v)]
    have hlog1 : (1 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (one_le_log_of_three_le hn)
    have hn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    calc srwTransitionMatrix G w v * |walkDist G v 2 v - q₀|
        ≤ (2 / ((n : ℝ) * p)) * (2 / ((n : ℝ) * p)) :=
          mul_le_mul hPwv_le hv_abs (abs_nonneg _) (by positivity)
      _ = (4 / p ^ 2) * (1 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne', hp0.ne']; ring
      _ ≤ (4 / p ^ 2) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [rpow_three_halves_eq_mul_sqrt hn_pos.le,
            div_le_div_iff₀ (by positivity) (by positivity)]
          calc 1 * ((n : ℝ) * Real.sqrt (n : ℝ))
              ≤ (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) *
                  ((n : ℝ) * Real.sqrt (n : ℝ)) := by
                rw [one_mul]; exact le_mul_of_one_le_left (by positivity) (by nlinarith)
            _ = Real.sqrt (Real.log (n : ℝ)) * (n : ℝ) *
                  (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
            _ = Real.sqrt (Real.log (n : ℝ)) * (n : ℝ) ^ 2 := by
                rw [Real.mul_self_sqrt hn_pos.le]; ring
  let err₂ : ℝ := (24 / p ^ 2 + 18 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2))
  have hterm_rest : |∑ x ∈ Finset.univ.erase v,
        srwTransitionMatrix G w x * (walkDist G x 2 v - q₀)| ≤ err₂ := by
    have hsum_le : ∑ x ∈ Finset.univ.erase v, srwTransitionMatrix G w x ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun x ↦ srwTransitionMatrix_nonneg G w x).trans_eq
        (sum_srwTransitionMatrix (hdeg_pos w))
    calc _ ≤ ∑ x ∈ Finset.univ.erase v, |srwTransitionMatrix G w x * (walkDist G x 2 v - q₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ Finset.univ.erase v, srwTransitionMatrix G w x * |walkDist G x 2 v - q₀| :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [abs_mul, abs_of_nonneg (srwTransitionMatrix_nonneg G w x)]
      _ ≤ ∑ x ∈ Finset.univ.erase v, srwTransitionMatrix G w x * err₂ :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
            (hG.walkDist_two_sub_degree_div_le hn hp0 hp1 hrad (Finset.ne_of_mem_erase hx))
            (srwTransitionMatrix_nonneg G w x)
      _ = (∑ x ∈ Finset.univ.erase v, srwTransitionMatrix G w x) * err₂ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * err₂ := mul_le_mul_of_nonneg_right hsum_le (by dsimp only [err₂]; positivity)
      _ = err₂ := one_mul _
  change |walkDist G w 3 v - q₀| ≤ _
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add hterm_v hterm_rest)).trans_eq (by ring)

/-- **High-probability two-step arrival and error-term asymptotics in `G(Fin n, p)`**: for fixed
`0 < (p : ℝ)` and `(p : ℝ) < 1`, there exist positive constants `C₁, C₂ > 0` such that with
probability tending to `1` as `n → ∞`, `G` is connected, all vertex degrees are positive, and both
the two-step arrival probability asymptotic and the simplified `Error(w)` bound hold uniformly for
all distinct vertices `w ≠ v`. -/
theorem tendsto_binomialRandom_walkDist_two_and_error_bound {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          G.Connected ∧ (∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧
          (∀ w v : Fin n, w ≠ v →
            |walkDist G w 2 v - ((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * (p : ℝ))| ≤
              C₁ * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2))) ∧
          (∀ w v : Fin n, w ≠ v →
            |-(walkDist G w 2 v * (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ))) -
                (-(2 * (G.edgeSet.ncard : ℝ) / ((n : ℝ) ^ 2 * (p : ℝ))))| ≤
              C₂ * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)))})
      atTop (nhds 1) := by
  let C₁ : ℝ := 24 / (p : ℝ) ^ 2 + 18 / (p : ℝ)
  let C₂ : ℝ := 96 / (p : ℝ) ^ 2 + 72 / (p : ℝ)
  obtain ⟨_, _, hlim⟩ := tendsto_binomialRandom_of_isWellConcentratedAt hp0 hp1
    (fun _ n G ↦
      G.Connected ∧ (∀ u : Fin n, 1 ≤ (G.neighborSet u).ncard) ∧
      (∀ w v : Fin n, w ≠ v →
        |walkDist G w 2 v - ((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * (p : ℝ))| ≤
          C₁ * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2))) ∧
      (∀ w v : Fin n, w ≠ v →
        |-(walkDist G w 2 v * (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ))) -
            (-(2 * (G.edgeSet.ncard : ℝ) / ((n : ℝ) ^ 2 * (p : ℝ))))| ≤
          C₂ * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ))))
    (fun _ _ n hn hrad _ _ hG ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨hG.connected, fun u ↦ Nat.succ_le_of_lt (by
        exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * (p : ℝ) / 2)
          (hG.ncard_neighborSet_ge hp0 p.2.2 hrad u)),
        fun _ _ hwv ↦ hG.walkDist_two_sub_degree_div_le hn hp0 p.2.2 hrad hwv,
        fun _ _ hwv ↦ hG.abs_neg_walkDist_two_mul_edge_ratio_sub_le hn hp0 p.2.2 hrad hwv⟩)
  exact ⟨C₁, by positivity, C₂, by positivity, hlim⟩

end TwoStepAsymptotics

/-! ### 4. Cheap Uniform Bound -/

section CheapUniformBound

/-- **General deterministic linear hitting-time upper bound via the 2-step maximum principle**:
on any connected finite simple graph `G` with all degrees at most `d_max > 0` and all distinct
vertex pairs sharing at least `c_min > 0` common neighbors, every pairwise hitting time satisfies
`srwHittingTime G u v ≤ 2 * d_max ^ 2 / c_min`. -/
theorem srwHittingTime_le_of_ncard_neighborSet_le_of_commonNeighbors_ge
    {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} (hG : G.Connected) {d_max c_min : ℝ} (hd : 0 < d_max) (hc : 0 < c_min)
    (hdeg : ∀ u : V, ((G.neighborSet u).ncard : ℝ) ≤ d_max)
    (hcodeg : ∀ u w : V, u ≠ w → c_min ≤ ((G.commonNeighbors u w).ncard : ℝ)) (u v : V) :
    srwHittingTime G u v ≤ 2 * d_max ^ 2 / c_min := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  let M : ℝ := Finset.univ.sup' hne (fun x : V ↦ srwHittingTime G x v)
  obtain ⟨w, _, hwM⟩ := Finset.exists_mem_eq_sup' hne (fun x : V ↦ srwHittingTime G x v)
  have hMw : M = srwHittingTime G w v := hwM
  have hM_ge : ∀ x : V, srwHittingTime G x v ≤ M :=
    fun x ↦ Finset.le_sup' (fun y : V ↦ srwHittingTime G y v) (Finset.mem_univ x)
  have hM_nn : 0 ≤ M := (srwHittingTime_nonneg G v v).trans (hM_ge v)
  suffices hM_le : M ≤ 2 * d_max ^ 2 / c_min from (hM_ge u).trans hM_le
  by_cases hwv : w = v
  · rw [hMw, hwv, srwHittingTime_self G v]; positivity
  · let _ : Nontrivial V := ⟨⟨w, v, hwv⟩⟩
    have hdeg_pos : ∀ x : V, 0 < (G.neighborSet x).ncard := ncard_neighborSet_pos_of_connected hG
    let U := Finset.univ.erase v
    have hstep1 : (srwHittingTime G) w v =
        1 + ∑ x ∈ U, srwTransitionMatrix G w x * srwHittingTime G x v := by
      rw [srwHittingTime_eq_one_add_sum_mul hG hwv,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v), srwHittingTime_self G v, mul_zero, zero_add]
    have hsum_w : ∑ x ∈ U, srwTransitionMatrix G w x = 1 - srwTransitionMatrix G w v := by
      have h := Finset.add_sum_erase Finset.univ (srwTransitionMatrix G w) (Finset.mem_univ v)
      rw [sum_srwTransitionMatrix (hdeg_pos w)] at h; linarith
    let q : V → ℝ := fun z ↦ ∑ x ∈ U, srwTransitionMatrix G w x * srwTransitionMatrix G x z
    have hq_nn : ∀ z : V, 0 ≤ q z := fun z ↦ Finset.sum_nonneg fun x _ ↦
      mul_nonneg (srwTransitionMatrix_nonneg G w x) (srwTransitionMatrix_nonneg G x z)
    have hstep2 : (srwHittingTime G) w v =
        (2 - srwTransitionMatrix G w v) + ∑ z ∈ U, q z * srwHittingTime G z v := by
      have hexp : ∑ x ∈ U, srwTransitionMatrix G w x * srwHittingTime G x v =
          (∑ x ∈ U, srwTransitionMatrix G w x) + ∑ z ∈ U, q z * srwHittingTime G z v := by
        calc _ = ∑ x ∈ U, (srwTransitionMatrix G w x +
                    ∑ z ∈ U, srwTransitionMatrix G w x * srwTransitionMatrix G x z *
                      srwHittingTime G z v) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hxv := srwHittingTime_eq_one_add_sum_mul hG (Finset.ne_of_mem_erase hx)
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), srwHittingTime_self G v, mul_zero,
                zero_add] at hxv
              rw [hxv, mul_add, mul_one, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
          _ = (∑ x ∈ U, srwTransitionMatrix G w x) + ∑ z ∈ U, q z * srwHittingTime G z v := by
              rw [Finset.sum_add_distrib, Finset.sum_comm]
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hstep1, hexp, hsum_w]; ring
    have hsum_q : ∑ z ∈ U, q z = 1 - srwTransitionMatrix G w v - walkDist G w 2 v := by
      calc ∑ z ∈ U, q z
          = ∑ x ∈ U, srwTransitionMatrix G w x * ∑ z ∈ U, srwTransitionMatrix G x z := by
            simp only [q]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ x ∈ U, srwTransitionMatrix G w x * (1 - srwTransitionMatrix G x v) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have h := Finset.add_sum_erase Finset.univ (srwTransitionMatrix G x) (Finset.mem_univ v)
            rw [sum_srwTransitionMatrix (hdeg_pos x)] at h; congr 1; linarith
        _ = (∑ x ∈ U, srwTransitionMatrix G w x) -
              ∑ x ∈ U, srwTransitionMatrix G w x * srwTransitionMatrix G x v := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        _ = (1 - srwTransitionMatrix G w v) - walkDist G w 2 v := by
            rw [hsum_w]; congr 1
            have h := Finset.add_sum_erase Finset.univ
              (fun x ↦ srwTransitionMatrix G w x * srwTransitionMatrix G x v) (Finset.mem_univ v)
            rw [srwTransitionMatrix_self G v, mul_zero, zero_add] at h
            rw [h, show (2 : ℕ) = 1 + 1 from rfl, walkDist_succ_apply G]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [walkDist_one_eq_srwTransitionMatrix G]
    have hM_ineq : (walkDist G) w 2 v * M ≤ 2 := by
      have hsum_bound : ∑ z ∈ U, q z * srwHittingTime G z v ≤
          (1 - srwTransitionMatrix G w v - walkDist G w 2 v) * M := by
        calc _ ≤ ∑ z ∈ U, q z * M :=
              Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hM_ge z) (hq_nn z)
          _ = (1 - srwTransitionMatrix G w v - walkDist G w 2 v) * M := by
              rw [← Finset.sum_mul, hsum_q]
      nlinarith [hMw, hstep2, srwTransitionMatrix_nonneg G w v]
    have hw2_lo : c_min / d_max ^ 2 ≤ walkDist G w 2 v := by
      rw [walkDist_two G w v]
      let S := Finset.univ.filter (fun z : V ↦ G.Adj w z ∧ G.Adj z v)
      have hinv_ge : ∀ x : V, d_max⁻¹ ≤ ((G.neighborSet x).ncard : ℝ)⁻¹ := fun x ↦
        inv_anti₀ (Nat.cast_pos.mpr (hdeg_pos x)) (hdeg x)
      have hsum_ge : c_min * d_max⁻¹ ≤ ∑ z ∈ S, ((G.neighborSet z).ncard : ℝ)⁻¹ := by
        calc c_min * d_max⁻¹
            ≤ ((G.commonNeighbors w v).ncard : ℝ) * d_max⁻¹ :=
              mul_le_mul_of_nonneg_right (hcodeg w v hwv) (by positivity)
          _ = (S.card : ℝ) * d_max⁻¹ := by dsimp only [S]; rw [card_filter_adj_and_adj]
          _ = ∑ _z ∈ S, d_max⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ z ∈ S, ((G.neighborSet z).ncard : ℝ)⁻¹ := Finset.sum_le_sum fun z _ ↦ hinv_ge z
      calc c_min / d_max ^ 2 = d_max⁻¹ * (c_min * d_max⁻¹) := by field_simp [hd.ne']
        _ ≤ ((G.neighborSet w).ncard : ℝ)⁻¹ * ∑ z ∈ S, ((G.neighborSet z).ncard : ℝ)⁻¹ :=
            mul_le_mul (hinv_ge w) hsum_ge (by positivity) (by positivity)
    have hprod : (c_min / d_max ^ 2) * M ≤ 2 :=
      (mul_le_mul_of_nonneg_right hw2_lo hM_nn).trans hM_ineq
    rw [le_div_iff₀ hc]
    have hmul := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ d_max ^ 2 by positivity)
    have hlhs : d_max ^ 2 * ((c_min / d_max ^ 2) * M) = M * c_min := by field_simp [hd.ne']
    linarith

variable {n : ℕ} {G : SimpleGraph (Fin n)} {p c_mix : ℝ}

/-- Crude linear upper bound `srwHittingTime G u v ≤ 16 * n` on a well-concentrated graph. -/
theorem IsWellConcentratedAt.srwHittingTime_le (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) (u v : Fin n) :
    srwHittingTime G u v ≤ 16 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := srwHittingTime_le_of_ncard_neighborSet_le_of_commonNeighbors_ge hG.connected
    (d_max := 2 * (n : ℝ) * p) (c_min := (n : ℝ) * p ^ 2 / 2) (by positivity) (by positivity)
    (hG.ncard_neighborSet_le hp0 hp1 hrad)
    (fun _ _ huv ↦ hG.ncard_commonNeighbors_ge hrad huv) u v
  refine h.trans_eq ?_; field_simp [hn_pos.ne', hp0.ne']; ring

private lemma abs_srwHittingTime_sub_three_add_walkDist_three_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |srwHittingTime G w v - (3 + measureHittingTime G (walkDist G w 3) v)| ≤ 70 / p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hdeg_pos : ∀ u : Fin n, 0 < (G.neighborSet u).ncard := fun u ↦ by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * p / 2)
      (hG.ncard_neighborSet_ge hp0 hp1 hrad u)
  have hH_le : ∀ u : Fin n, srwHittingTime G u v ≤ 16 * (n : ℝ) :=
    fun u ↦ hG.srwHittingTime_le hn hp0 hp1 hrad u v
  have hν_nn : ∀ u : Fin n, 0 ≤ neighborUniformDist G v u := fun u ↦ by
    rw [neighborUniformDist_eq_srwTransitionMatrix G]; exact (srwTransitionMatrix_nonneg G) v u
  have hν_sum : ∑ u : Fin n, neighborUniformDist G v u = 1 := by
    simp_rw [neighborUniformDist_eq_srwTransitionMatrix G]
    exact sum_srwTransitionMatrix (hdeg_pos v)
  have hHν_nn : 0 ≤ measureHittingTime G (neighborUniformDist G v) v :=
    measureHittingTime_nonneg hν_nn
  have hHν_le : (measureHittingTime G) (neighborUniformDist G v) v ≤ 16 * (n : ℝ) :=
    measureHittingTime_le_of_srwHittingTime_le hν_nn hν_sum hH_le
  have hterm2 : |walkDist G w 2 v * (-1 - measureHittingTime G (neighborUniformDist G v) v)| ≤
      34 / p := by
    have habs : |-1 - measureHittingTime G (neighborUniformDist G v) v| =
        1 + measureHittingTime G (neighborUniformDist G v) v := by
      rw [show -1 - measureHittingTime G (neighborUniformDist G v) v =
        -(1 + measureHittingTime G (neighborUniformDist G v) v) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
    rw [abs_mul, abs_of_nonneg (walkDist_nonneg G w 2 v), habs]
    calc walkDist G w 2 v * (1 + measureHittingTime G (neighborUniformDist G v) v)
        ≤ (2 / ((n : ℝ) * p)) * (17 * (n : ℝ)) :=
          mul_le_mul (walkDist_succ_le hG hn hp0 hp1 hrad w 1 v) (by linarith) (by linarith)
            (by positivity)
      _ = 34 / p := by field_simp [hn_pos.ne', hp0.ne']; ring
  by_cases hadj : G.Adj w v
  · have heq := srwHittingTime_eq_three_add_of_adj_aux hG.connected hadj
    have hH2_nn : 0 ≤ measureHittingTime G (walkDist G v 2) v :=
      measureHittingTime_nonneg (walkDist_nonneg G v 2)
    have hH2_le : (measureHittingTime G) (walkDist G v 2) v ≤ 16 * (n : ℝ) :=
      measureHittingTime_le_of_srwHittingTime_le (walkDist_nonneg G v 2)
        (sum_walkDist hdeg_pos v 2) hH_le
    have hterm1 : |((G.neighborSet w).ncard : ℝ)⁻¹ *
          (-2 - measureHittingTime G (walkDist G v 2) v)| ≤ 36 / p := by
      have habs : |-2 - measureHittingTime G (walkDist G v 2) v| =
          2 + measureHittingTime G (walkDist G v 2) v := by
        rw [show -2 - measureHittingTime G (walkDist G v 2) v =
          -(2 + measureHittingTime G (walkDist G v 2) v) by ring, abs_neg,
          abs_of_nonneg (by linarith)]
      rw [abs_mul, abs_of_nonneg (by positivity), habs]
      have hdw_inv : ((G.neighborSet w).ncard : ℝ)⁻¹ ≤ 2 / ((n : ℝ) * p) :=
        (inv_anti₀ (by positivity) (hG.ncard_neighborSet_ge hp0 hp1 hrad w)).trans_eq
          (by field_simp [hn_pos.ne', hp0.ne'])
      calc ((G.neighborSet w).ncard : ℝ)⁻¹ * (2 + measureHittingTime G (walkDist G v 2) v)
          ≤ (2 / ((n : ℝ) * p)) * (18 * (n : ℝ)) :=
            mul_le_mul hdw_inv (by linarith) (by linarith) (by positivity)
        _ = 36 / p := by field_simp [hn_pos.ne', hp0.ne']; ring
    rw [show (srwHittingTime G) w v - (3 + measureHittingTime G (walkDist G w 3) v) =
        ((G.neighborSet w).ncard : ℝ)⁻¹ * (-2 - measureHittingTime G (walkDist G v 2) v) +
          walkDist G w 2 v * (-1 - measureHittingTime G (neighborUniformDist G v) v) by linarith]
    exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)
  · have heq := srwHittingTime_eq_three_add_of_not_adj_aux hG.connected hwv hadj
    rw [show (srwHittingTime G) w v - (3 + measureHittingTime G (walkDist G w 3) v) =
        walkDist G w 2 v * (-1 - measureHittingTime G (neighborUniformDist G v) v) by linarith]
    exact hterm2.trans (div_le_div_of_nonneg_right (by norm_num) hp0.le)

private lemma sum_abs_walkDist_three_sub_le (hG : (IsWellConcentratedAt G) p c_mix)
    (w₁ w₂ : Fin n) :
    ∑ a : Fin n, |walkDist G w₁ 3 a - walkDist G w₂ 3 a| ≤
      2 * c_mix * (Real.log (n : ℝ) / (n : ℝ)) := by
  calc ∑ a : Fin n, |walkDist G w₁ 3 a - walkDist G w₂ 3 a|
      ≤ ∑ a : Fin n, (|walkDist G w₁ 3 a - srwStationaryDist G a| +
          |walkDist G w₂ 3 a - srwStationaryDist G a|) :=
        Finset.sum_le_sum fun a _ ↦ by
          have ht := abs_sub_le (walkDist G w₁ 3 a) (srwStationaryDist G a) (walkDist G w₂ 3 a)
          rw [abs_sub_comm (srwStationaryDist G a)] at ht; exact ht
    _ = (∑ a : Fin n, |walkDist G w₁ 3 a - srwStationaryDist G a|) +
          ∑ a : Fin n, |walkDist G w₂ 3 a - srwStationaryDist G a| := Finset.sum_add_distrib
    _ ≤ c_mix * (Real.log (n : ℝ) / (n : ℝ)) + c_mix * (Real.log (n : ℝ) / (n : ℝ)) :=
        add_le_add (hG.sum_abs_walkDist_three_sub_srwStationaryDist_le w₁)
          (hG.sum_abs_walkDist_three_sub_srwStationaryDist_le w₂)
    _ = 2 * c_mix * (Real.log (n : ℝ) / (n : ℝ)) := by ring

/-- Intermediate logarithmic hitting-time oscillation bound (`|H_{w₁ v} - H_{w₂ v}| ≲ log n`):
for distinct starting vertices `w₁ ≠ v` and `w₂ ≠ v` in a well-concentrated graph,
`|srwHittingTime G w₁ v - srwHittingTime G w₂ v| ≤ (140 / p + 32 * c_mix) * log n`. -/
theorem IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le_log
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w₁ w₂ v : Fin n} (hw₁ : w₁ ≠ v) (hw₂ : w₂ ≠ v) :
    |srwHittingTime G w₁ v - srwHittingTime G w₂ v| ≤
      (140 / p + 32 * c_mix) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  have h1 := abs_srwHittingTime_sub_three_add_walkDist_three_le hG hn hp0 hp1 hrad hw₁
  have h2 := abs_srwHittingTime_sub_three_add_walkDist_three_le hG hn hp0 hp1 hrad hw₂
  have hmix : |measureHittingTime G (walkDist G w₁ 3) v -
        measureHittingTime G (walkDist G w₂ 3) v| ≤ 32 * c_mix * Real.log (n : ℝ) := by
    rw [measureHittingTime_def, measureHittingTime_def, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    calc _ ≤ ∑ a : Fin n, |(walkDist G w₁ 3 a - walkDist G w₂ 3 a) * srwHittingTime G a v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin n, |walkDist G w₁ 3 a - walkDist G w₂ 3 a| * srwHittingTime G a v :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg (srwHittingTime_nonneg G a v)]
      _ ≤ ∑ a : Fin n, |walkDist G w₁ 3 a - walkDist G w₂ 3 a| * (16 * (n : ℝ)) :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hG.srwHittingTime_le hn hp0 hp1 hrad a v) (abs_nonneg _)
      _ = (∑ a : Fin n, |walkDist G w₁ 3 a - walkDist G w₂ 3 a|) * (16 * (n : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * c_mix * (Real.log (n : ℝ) / (n : ℝ))) * (16 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_abs_walkDist_three_sub_le hG w₁ w₂) (by positivity)
      _ = 32 * c_mix * Real.log (n : ℝ) := by field_simp [hn_pos.ne']; ring
  have h140 : 70 / p + 70 / p ≤ (140 / p) * Real.log (n : ℝ) := by
    rw [show 70 / p + 70 / p = 140 / p by ring]
    exact le_mul_of_one_le_right (by positivity) hlog1
  let e₁ := srwHittingTime G w₁ v - (3 + measureHittingTime G (walkDist G w₁ 3) v)
  let e₂ := srwHittingTime G w₂ v - (3 + measureHittingTime G (walkDist G w₂ 3) v)
  let dm := measureHittingTime G (walkDist G w₁ 3) v - measureHittingTime G (walkDist G w₂ 3) v
  rw [show (srwHittingTime G) w₁ v - srwHittingTime G w₂ v = e₁ + dm - e₂ by ring]
  calc |e₁ + dm - e₂| ≤ |e₁ + dm| + |e₂| := abs_sub _ _
    _ ≤ |e₁| + |dm| + |e₂| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 70 / p + 32 * c_mix * Real.log (n : ℝ) + 70 / p := add_le_add (add_le_add h1 hmix) h2
    _ ≤ (140 / p) * Real.log (n : ℝ) + 32 * c_mix * Real.log (n : ℝ) := by linarith
    _ = (140 / p + 32 * c_mix) * Real.log (n : ℝ) := by ring

/-- Logarithmic comparison to `2 * |E| / deg(v) - 1` by averaging over the neighbor law `ν_v`:
for `w ≠ v`, `|srwHittingTime G w v - (2 |E| / deg(v) - 1)| ≤ (140 / p + 32 * c_mix) * log n`. -/
theorem IsWellConcentratedAt.abs_srwHittingTime_sub_two_mul_edges_div_le_log
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |srwHittingTime G w v - (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1)| ≤
      (140 / p + 32 * c_mix) * Real.log (n : ℝ) := by
  let _ : Nontrivial (Fin n) := ⟨⟨w, v, hwv⟩⟩
  have hdeg_pos : ∀ u : Fin n, 0 < (G.neighborSet u).ncard := fun u ↦ by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * p / 2)
      (hG.ncard_neighborSet_ge hp0 hp1 hrad u)
  have hν_nn : ∀ u : Fin n, 0 ≤ neighborUniformDist G v u := fun u ↦ by
    rw [neighborUniformDist_eq_srwTransitionMatrix G]; exact (srwTransitionMatrix_nonneg G) v u
  have hν_sum : ∑ u : Fin n, neighborUniformDist G v u = 1 := by
    simp_rw [neighborUniformDist_eq_srwTransitionMatrix G]
    exact sum_srwTransitionMatrix (hdeg_pos v)
  rw [← measureHittingTime_neighborUniformDist hG.connected v]
  have hdiff : (srwHittingTime G) w v - measureHittingTime G (neighborUniformDist G v) v =
      ∑ u : Fin n, neighborUniformDist G v u *
        (srwHittingTime G w v - srwHittingTime G u v) := by
    rw [measureHittingTime_def]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hν_sum, one_mul]
  rw [hdiff]
  calc _ ≤ ∑ u : Fin n,
          |neighborUniformDist G v u * (srwHittingTime G w v - srwHittingTime G u v)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : Fin n,
          neighborUniformDist G v u * |srwHittingTime G w v - srwHittingTime G u v| :=
        Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_of_nonneg (hν_nn u)]
    _ ≤ ∑ u : Fin n,
          neighborUniformDist G v u * ((140 / p + 32 * c_mix) * Real.log (n : ℝ)) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        by_cases huv : u = v
        · subst huv; rw [neighborUniformDist_eq_srwTransitionMatrix G, srwTransitionMatrix_self G,
            zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (hG.abs_srwHittingTime_sub_srwHittingTime_le_log hn hp0 hp1 hrad hwv huv) (hν_nn u)
    _ = (140 / p + 32 * c_mix) * Real.log (n : ℝ) := by rw [← Finset.sum_mul, hν_sum, one_mul]

/-- **First deterministic a priori hitting-time estimate** for all `w ≠ v`:
`|srwHittingTime G w v - n| ≤ (154 / p + 32 * c_mix + 1) * √(n * log n)`. -/
theorem IsWellConcentratedAt.abs_srwHittingTime_sub_le (hG : (IsWellConcentratedAt G) p c_mix)
    (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w v : Fin n} (hwv : w ≠ v) :
    |srwHittingTime G w v - (n : ℝ)| ≤
      (154 / p + 32 * c_mix + 1) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hlog_le := log_le_sqrt_mul_log hn
  have h1_le : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    (one_le_log_of_three_le hn).trans hlog_le
  have hA := (hG.abs_srwHittingTime_sub_two_mul_edges_div_le_log hn hp0 hp1 hrad hwv).trans
    (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  have hB := hG.abs_two_mul_ncard_edgeSet_div_sub_le hn hp0 hp1 hrad v
  let dA := srwHittingTime G w v - (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - 1)
  let dB := 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ) - (n : ℝ)
  rw [show (srwHittingTime G) w v - (n : ℝ) = dA + dB - 1 by ring]
  calc |dA + dB - 1| ≤ |dA + dB| + |(1 : ℝ)| := abs_sub _ _
    _ ≤ |dA| + |dB| + 1 := by rw [abs_one]; exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (140 / p + 32 * c_mix) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
          (14 / p) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := add_le_add (add_le_add hA hB) h1_le
    _ = (154 / p + 32 * c_mix + 1) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by ring

/-- **Bootstrapped 3-step measure hitting-time difference bound**: for all `w₁, w₂, v : Fin n`,
`|H_{μ_{w₁, 3}, v} - H_{μ_{w₂, 3}, v}| ≤
  (56 / p² + 36 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1)) * ((log n)^(3/2) / √n)`. -/
theorem IsWellConcentratedAt.abs_measureHittingTime_walkDist_three_sub_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    (w₁ w₂ v : Fin n) :
    |measureHittingTime G (walkDist G w₁ 3) v - measureHittingTime G (walkDist G w₂ 3) v| ≤
      (56 / p ^ 2 + 36 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1)) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdeg_pos : ∀ u : Fin n, 0 < (G.neighborSet u).ncard := fun u ↦ by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) * p / 2)
      (hG.ncard_neighborSet_ge hp0 hp1 hrad u)
  have hshift : (measureHittingTime G) (walkDist G w₁ 3) v -
      measureHittingTime G (walkDist G w₂ 3) v =
      (walkDist G w₁ 3 v - walkDist G w₂ 3 v) * (-(n : ℝ)) +
        ∑ a ∈ Finset.univ.erase v,
          (walkDist G w₁ 3 a - walkDist G w₂ 3 a) * (srwHittingTime G a v - (n : ℝ)) := by
    have h0 : ∑ a : Fin n, (walkDist G w₁ 3 a - walkDist G w₂ 3 a) * (n : ℝ) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_walkDist hdeg_pos w₁ 3,
        sum_walkDist hdeg_pos w₂ 3, sub_self, zero_mul]
    have hall : (measureHittingTime G) (walkDist G w₁ 3) v -
        measureHittingTime G (walkDist G w₂ 3) v =
        ∑ a : Fin n,
          (walkDist G w₁ 3 a - walkDist G w₂ 3 a) * (srwHittingTime G a v - (n : ℝ)) := by
      rw [measureHittingTime_def, measureHittingTime_def]
      calc _ = (∑ a : Fin n, (walkDist G w₁ 3 a - walkDist G w₂ 3 a) * srwHittingTime G a v) -
                ∑ a : Fin n, (walkDist G w₁ 3 a - walkDist G w₂ 3 a) * (n : ℝ) := by
              rw [h0, sub_zero, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ a : Fin n,
              (walkDist G w₁ 3 a - walkDist G w₂ 3 a) * (srwHittingTime G a v - (n : ℝ)) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hall, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), srwHittingTime_self G v, zero_sub]
  have hterm_v : |(walkDist G w₁ 3 v - walkDist G w₂ 3 v) * (-(n : ℝ))| ≤
      (56 / p ^ 2 + 36 / p) * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
    have h1 := hG.abs_walkDist_three_sub_ncard_neighborSet_div_le hn hp0 hp1 hrad w₁ v
    have h2 := hG.abs_walkDist_three_sub_ncard_neighborSet_div_le hn hp0 hp1 hrad w₂ v
    have hdiff : |walkDist G w₁ 3 v - walkDist G w₂ 3 v| ≤
        (56 / p ^ 2 + 36 / p) * (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
      have htri := abs_sub_le (walkDist G w₁ 3 v)
        (((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p)) (walkDist G w₂ 3 v)
      rw [abs_sub_comm (((G.neighborSet v).ncard : ℝ) / ((n : ℝ) ^ 2 * p))] at htri
      exact (htri.trans (add_le_add h1 h2)).trans_eq (by ring)
    rw [abs_mul, abs_neg, abs_of_pos hn_pos]
    calc |walkDist G w₁ 3 v - walkDist G w₂ 3 v| * (n : ℝ)
        ≤ ((56 / p ^ 2 + 36 / p) *
            (Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2))) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hdiff hn_pos.le
      _ = (56 / p ^ 2 + 36 / p) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
          rw [rpow_three_halves_eq_mul_sqrt hn_pos.le]; field_simp [hn_pos.ne', hsqrt_pos.ne']
      _ ≤ (56 / p ^ 2 + 36 / p) * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (sqrt_log_div_sqrt_le_log_rpow_three_halves_div_sqrt hn) (by positivity)
  have hterm_rest : |∑ a ∈ Finset.univ.erase v,
        (walkDist G w₁ 3 a - walkDist G w₂ 3 a) * (srwHittingTime G a v - (n : ℝ))| ≤
      2 * c_mix * (154 / p + 32 * c_mix + 1) *
        ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
    have hl1 : ∑ a ∈ Finset.univ.erase v, |walkDist G w₁ 3 a - walkDist G w₂ 3 a| ≤
        2 * c_mix * (Real.log (n : ℝ) / (n : ℝ)) :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans
        (sum_abs_walkDist_three_sub_le hG w₁ w₂)
    calc _ ≤ ∑ a ∈ Finset.univ.erase v,
            |(walkDist G w₁ 3 a - walkDist G w₂ 3 a) * (srwHittingTime G a v - (n : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a ∈ Finset.univ.erase v,
            |walkDist G w₁ 3 a - walkDist G w₂ 3 a| * |srwHittingTime G a v - (n : ℝ)| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ a ∈ Finset.univ.erase v, |walkDist G w₁ 3 a - walkDist G w₂ 3 a| *
            ((154 / p + 32 * c_mix + 1) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
          Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
            (hG.abs_srwHittingTime_sub_le hn hp0 hp1 hcmix hrad (Finset.ne_of_mem_erase ha))
            (abs_nonneg _)
      _ = (∑ a ∈ Finset.univ.erase v, |walkDist G w₁ 3 a - walkDist G w₂ 3 a|) *
            ((154 / p + 32 * c_mix + 1) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * c_mix * (Real.log (n : ℝ) / (n : ℝ))) *
            ((154 / p + 32 * c_mix + 1) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hl1 (by positivity)
      _ = 2 * c_mix * (154 / p + 32 * c_mix + 1) *
            ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
          rw [← log_div_mul_sqrt_mul_log_eq hn]; ring
  rw [hshift]
  exact ((abs_add_le _ _).trans (add_le_add hterm_v hterm_rest)).trans_eq (by ring)

/-- **Second deterministic a priori hitting-time estimate** for all `w₁, w₂ ≠ v`:
`|srwHittingTime G w₁ v - srwHittingTime G w₂ v| ≤
  140 / p + 3 * (56 / p² + 36 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1))`. -/
theorem IsWellConcentratedAt.abs_srwHittingTime_sub_srwHittingTime_le
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcmix : 0 ≤ c_mix)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {w₁ w₂ v : Fin n} (hw₁ : w₁ ≠ v) (hw₂ : w₂ ≠ v) :
    |srwHittingTime G w₁ v - srwHittingTime G w₂ v| ≤
      140 / p + 3 * (56 / p ^ 2 + 36 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1)) := by
  have h1 := abs_srwHittingTime_sub_three_add_walkDist_three_le hG hn hp0 hp1 hrad hw₁
  have h2 := abs_srwHittingTime_sub_three_add_walkDist_three_le hG hn hp0 hp1 hrad hw₂
  have h3' : |measureHittingTime G (walkDist G w₁ 3) v -
        measureHittingTime G (walkDist G w₂ 3) v| ≤
      3 * (56 / p ^ 2 + 36 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1)) :=
    ((hG.abs_measureHittingTime_walkDist_three_sub_le hn hp0 hp1 hcmix hrad w₁ w₂ v).trans
      (mul_le_mul_of_nonneg_left (log_rpow_three_halves_div_sqrt_le_three (by omega))
        (by positivity))).trans_eq (by ring)
  let e₁ := srwHittingTime G w₁ v - (3 + measureHittingTime G (walkDist G w₁ 3) v)
  let e₂ := srwHittingTime G w₂ v - (3 + measureHittingTime G (walkDist G w₂ 3) v)
  let dm := measureHittingTime G (walkDist G w₁ 3) v - measureHittingTime G (walkDist G w₂ 3) v
  rw [show (srwHittingTime G) w₁ v - srwHittingTime G w₂ v = e₁ + dm - e₂ by ring]
  calc |e₁ + dm - e₂| ≤ |e₁ + dm| + |e₂| := abs_sub _ _
    _ ≤ |e₁| + |dm| + |e₂| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 70 / p + 3 * (56 / p ^ 2 + 36 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1)) + 70 / p :=
        add_le_add (add_le_add h1 h3') h2
    _ = 140 / p + 3 * (56 / p ^ 2 + 36 / p + 2 * c_mix * (154 / p + 32 * c_mix + 1)) := by ring

/-- **High-probability cheap uniform bound in `G(Fin n, p)`**:
for fixed `0 < (p : ℝ)` and `(p : ℝ) < 1`, there exist positive constants `C₁, C₂ > 0` such that
with probability tending to `1` as `n → ∞`, `G` is connected and simultaneously
`|srwHittingTime G w v - n| ≤ C₁ * √(n * log n)` for all `w ≠ v` and
`|srwHittingTime G w₁ v - srwHittingTime G w₂ v| ≤ C₂` for all `w₁, w₂ ≠ v`. -/
theorem tendsto_binomialRandom_srwHittingTime_apriori_bound {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, Tendsto (fun n : ℕ ↦
      (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          G.Connected ∧
          (∀ v w : Fin n, w ≠ v →
            |srwHittingTime G w v - (n : ℝ)| ≤ C₁ * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ∧
          (∀ v w₁ w₂ : Fin n, w₁ ≠ v → w₂ ≠ v →
            |srwHittingTime G w₁ v - srwHittingTime G w₂ v| ≤ C₂)})
      atTop (nhds 1) := by
  let C₁ : ℝ → ℝ := fun c_mix ↦ 154 / (p : ℝ) + 32 * c_mix + 1
  let C₂ : ℝ → ℝ := fun c_mix ↦
    140 / (p : ℝ) + 3 * (56 / (p : ℝ) ^ 2 + 36 / (p : ℝ) + 2 * c_mix * C₁ c_mix)
  obtain ⟨c_mix, _, hlim⟩ := tendsto_binomialRandom_of_isWellConcentratedAt hp0 hp1
    (fun c_mix n G ↦
      G.Connected ∧
      (∀ v w : Fin n, w ≠ v →
        |srwHittingTime G w v - (n : ℝ)| ≤ C₁ c_mix * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ∧
      (∀ v w₁ w₂ : Fin n, w₁ ≠ v → w₂ ≠ v →
        |srwHittingTime G w₁ v - srwHittingTime G w₂ v| ≤ C₂ c_mix))
    (fun c_mix hcmix _ hn hrad _ _ hG ↦
      ⟨hG.connected,
       fun _ _ hwv ↦ hG.abs_srwHittingTime_sub_le hn hp0 p.2.2 hcmix.le hrad hwv,
       fun _ _ _ hw₁ hw₂ ↦ hG.abs_srwHittingTime_sub_srwHittingTime_le hn hp0 p.2.2 hcmix.le hrad
         hw₁ hw₂⟩)
  exact ⟨C₁ c_mix, by dsimp only [C₁]; positivity, C₂ c_mix, by dsimp only [C₂, C₁]; positivity,
    hlim⟩

end CheapUniformBound

end Papers.arxiv_2304_04289

end
