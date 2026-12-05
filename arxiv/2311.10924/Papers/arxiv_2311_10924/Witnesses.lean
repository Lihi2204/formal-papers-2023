module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2311_10924.Defs
public import Papers.arxiv_2311_10924.DigraphConcentration
public import Papers.arxiv_2311_10924.MPC
public import Papers.arxiv_2311_10924.MPCModel
public import Papers.arxiv_2311_10924.MPCResult
public import Papers.arxiv_2311_10924.MultiPass
public import Papers.arxiv_2311_10924.SinglePass
public import Papers.arxiv_2311_10924.SinglePassLemmas
public import Papers.arxiv_2311_10924.SinglePassResult
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_10924.SinglePassCore

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses

Constructs concrete, asymmetric, non-degenerate finite directed graphs `asymBipartiteDigraph n a b`
on `Fin n` (complete directed bipartite core from `a` source vertices to `b` sink vertices, with
optimal aspect ratio `c = a / b`, optimal density `√(a · b) > 0`, and balanced 2-machine
`MPCPartition`), and discharges ALL joint hypotheses of every headline lemma, theorem, and result
in `Papers.arxiv_2311_10924` with strictly positive probability lower bounds.

## Main definitions

* `Papers.arxiv_2311_10924.asymBipartiteDigraph`: asymmetric complete directed bipartite core
  on `Fin n` with `a` sources and `b` sinks (`a + b ≤ n`).
* `Papers.arxiv_2311_10924.asymBipartiteS`, `asymBipartiteT`: the optimal source/sink sets.
* `Papers.arxiv_2311_10924.asymBipartitePartition2`: explicit balanced 2-machine `MPCPartition`.

## Main results

* `Papers.arxiv_2311_10924.asymBipartiteDigraph_isDensestSubgraph`: proves optimality of
  `(S*, T*)` with density `√(a · b)`.
* `Papers.arxiv_2311_10924.witness_base_peeling_approx`, `witness_lemma_gtoh`,
  `witness_theorem_approx`, `witness_lemma_newgtoh`, `witness_lemma_newhtog`,
  `witness_theorem_semi_streaming`, `witness_result_semi_streaming`,
  `witness_theorem_mpc_nearlylinear`, `witness_theorem_mpc_superlinear`, `witness_result_mpc`:
  joint non-vacuity witnesses for every headline result.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal

section ConcreteWitnesses

/-- Concrete asymmetric directed graph on `Fin n` containing a complete directed bipartite core
from `{0, ..., a - 1}` to `{a, ..., a + b - 1}` (mirroring the asymmetric structure of Figure 1
in `main.tex`). -/
@[expose] def asymBipartiteDigraph (n a b : ℕ) : Digraph (Fin n) where
  Adj u v := u.1 < a ∧ a ≤ v.1 ∧ v.1 < a + b

/-- Decidable adjacency for `asymBipartiteDigraph n a b`. -/
scoped instance instDecidableRelAsymBipartite (n a b : ℕ) :
    DecidableRel (asymBipartiteDigraph n a b).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 < a ∧ a ≤ v.1 ∧ v.1 < a + b))

/-- Optimal source set `S* = {u : Fin n | u.1 < a}` of `asymBipartiteDigraph n a b`. -/
@[expose] def asymBipartiteS (n a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ u.1 < a

/-- Optimal sink set `T* = {v : Fin n | a ≤ v.1 ∧ v.1 < a + b}` of
`asymBipartiteDigraph n a b`. -/
@[expose] def asymBipartiteT (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 < a + b

/-- Cardinality of `asymBipartiteS n a` is `a` whenever `a ≤ n`. -/
theorem card_asymBipartiteS {n a : ℕ} (ha : a ≤ n) :
    (asymBipartiteS n a).card = a := by
  have heq : asymBipartiteS n a = (Finset.univ : Finset (Fin a)).map
      ⟨fun i : Fin a ↦ ⟨i.1, lt_of_lt_of_le i.2 ha⟩,
       fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext ⟨x, hx⟩
    simp only [asymBipartiteS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨i, hi⟩ ↦ by cases hi; exact i.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `asymBipartiteT n a b` is `b` whenever `a + b ≤ n`. -/
theorem card_asymBipartiteT {n a b : ℕ} (hab : a + b ≤ n) :
    (asymBipartiteT n a b).card = b := by
  have heq : asymBipartiteT n a b = (Finset.univ : Finset (Fin b)).map
      ⟨fun j : Fin b ↦ (⟨a + j.1, by omega⟩ : Fin n),
       fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩ := by
    ext ⟨x, hx⟩
    simp only [asymBipartiteT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨⟨x - a, by omega⟩, Fin.ext (show a + (x - a) = x by omega)⟩
    · rintro ⟨j, hj⟩
      have hval : a + j.1 = x := congrArg Fin.val hj
      exact ⟨by omega, by have := j.2; omega⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Directed edges of `asymBipartiteDigraph n a b` between `S` and `T` equal
`(S ∩ S*) ×ˢ (T ∩ T*)`. -/
theorem edgesBetween_asymBipartite (n a b : ℕ) (S T : Finset (Fin n)) :
    edgesBetween (asymBipartiteDigraph n a b) S T =
      (S ∩ asymBipartiteS n a) ×ˢ (T ∩ asymBipartiteT n a b) := by
  ext ⟨u, v⟩
  simp only [mem_edgesBetween, Finset.mem_product, Finset.mem_inter,
    asymBipartiteS, asymBipartiteT, Finset.mem_filter, Finset.mem_univ, true_and]
  change (u ∈ S ∧ v ∈ T ∧ u.1 < a ∧ a ≤ v.1 ∧ v.1 < a + b) ↔ _
  tauto

/-- Full edge set of `asymBipartiteDigraph n a b` equals `S* ×ˢ T*`. -/
theorem edgeFinset_asymBipartite (n a b : ℕ) :
    edgeFinset (asymBipartiteDigraph n a b) = asymBipartiteS n a ×ˢ asymBipartiteT n a b := by
  have h := edgesBetween_asymBipartite n a b Finset.univ Finset.univ
  simpa only [Finset.univ_inter] using (edgeFinset_eq_edgesBetween _).trans h

/-- Cardinality of the edge set of `asymBipartiteDigraph n a b` is `a * b`. -/
theorem card_edgeFinset_asymBipartite {n a b : ℕ} (hab : a + b ≤ n) :
    (edgeFinset (asymBipartiteDigraph n a b)).card = a * b := by
  rw [edgeFinset_asymBipartite, Finset.card_product,
    card_asymBipartiteS (by omega), card_asymBipartiteT hab]

/-- Density of `(S*, T*)` in `asymBipartiteDigraph n a b` equals `√(a * b)`. -/
theorem density_asymBipartite_opt {n a b : ℕ} (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b ≤ n) :
    density (asymBipartiteDigraph n a b) (asymBipartiteS n a) (asymBipartiteT n a b) =
      Real.sqrt ((a : ℝ) * (b : ℝ)) := by
  rw [density_eq_div, edgesBetween_asymBipartite, Finset.inter_self, Finset.inter_self,
    Finset.card_product, card_asymBipartiteS (by omega), card_asymBipartiteT hab]
  push_cast
  have hpos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos (Nat.cast_pos.2 ha0) (Nat.cast_pos.2 hb0)
  rw [div_eq_iff (Real.sqrt_pos.2 hpos).ne', Real.mul_self_sqrt hpos.le]

/-- `(asymBipartiteS n a, asymBipartiteT n a b)` is an exact directed densest subgraph of
`asymBipartiteDigraph n a b` whenever `0 < a`, `0 < b`, and `a + b ≤ n`. -/
theorem asymBipartiteDigraph_isDensestSubgraph {n a b : ℕ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b ≤ n) :
    IsDensestSubgraph (asymBipartiteDigraph n a b) (asymBipartiteS n a) (asymBipartiteT n a b) := by
  have hScard : (asymBipartiteS n a).card = a := card_asymBipartiteS (by omega)
  have hTcard : (asymBipartiteT n a b).card = b := card_asymBipartiteT hab
  refine ⟨Finset.card_pos.1 (by omega), Finset.card_pos.1 (by omega), fun S T ↦ ?_⟩
  rw [density_asymBipartite_opt ha0 hb0 hab]
  by_cases hST : S = ∅ ∨ T = ∅
  · rcases hST with rfl | rfl
    · rw [density_empty_left]; exact Real.sqrt_nonneg _
    · rw [density_empty_right]; exact Real.sqrt_nonneg _
  · push Not at hST
    rw [density_eq_div, edgesBetween_asymBipartite, Finset.card_product]
    push_cast
    set x : ℝ := ((S ∩ asymBipartiteS n a).card : ℝ)
    set y : ℝ := ((T ∩ asymBipartiteT n a b).card : ℝ)
    have hx_leS : x ≤ (S.card : ℝ) := Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_left)
    have hy_leT : y ≤ (T.card : ℝ) := Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_left)
    have hx_lea : x ≤ (a : ℝ) := by
      rw [← hScard]; exact Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_right)
    have hy_leb : y ≤ (b : ℝ) := by
      rw [← hTcard]; exact Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_right)
    have hxy_nn : 0 ≤ x * y := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hST_pos : 0 < (S.card : ℝ) * (T.card : ℝ) :=
      mul_pos (Nat.cast_pos.2 hST.1.card_pos) (Nat.cast_pos.2 hST.2.card_pos)
    rw [div_le_iff₀ (Real.sqrt_pos.2 hST_pos)]
    have h1 : x * y ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
      calc x * y = Real.sqrt (x * y) * Real.sqrt (x * y) := (Real.mul_self_sqrt hxy_nn).symm
        _ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
            mul_le_mul
              (Real.sqrt_le_sqrt (mul_le_mul hx_lea hy_leb (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
              (Real.sqrt_le_sqrt (mul_le_mul hx_leS hy_leT (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact h1

/-- Explicit balanced 2-machine `MPCPartition` of `asymBipartiteDigraph n a b` (`N = 2`,
`S_mem = 2 * n + a * b`), splitting edges across Machine 0 (`u.1 < a / 2`) and Machine 1
(`a / 2 ≤ u.1`). -/
def asymBipartitePartition2 (n a b : ℕ) (hab : a + b ≤ n) :
    MPCPartition (Fin n) 2 (2 * n + a * b) (edgeFinset (asymBipartiteDigraph n a b)) where
  shard i :=
    if i.1 = 0 then
      (edgeFinset (asymBipartiteDigraph n a b)).filter fun e ↦ e.1.1 < a / 2
    else
      (edgeFinset (asymBipartiteDigraph n a b)).filter fun e ↦ a / 2 ≤ e.1.1
  disj i j hij := by
    rw [Finset.disjoint_left]
    intro e hei hej
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [↓reduceIte, one_ne_zero, Finset.mem_filter] at hei hej; omega
    · simp only [↓reduceIte, one_ne_zero, Finset.mem_filter] at hei hej; omega
    · exact hij rfl
  cover := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;>
        simp only [↓reduceIte, one_ne_zero, Finset.mem_filter] at hi <;>
        exact hi.1
    · intro he
      by_cases hlt : e.1.1 < a / 2
      · exact ⟨0, by simp [he, hlt]⟩
      · exact ⟨1, by simp [he, show a / 2 ≤ e.1.1 by omega]⟩
  card_le i := by
    have hcard := card_edgeFinset_asymBipartite hab
    fin_cases i <;>
      simp only [↓reduceIte, one_ne_zero] <;>
      exact ((Finset.card_filter_le _ _).trans_eq hcard).trans (by omega)

/-- Helper: strict positive probability lower bound `1 / 3 ≤ 1 - logb (3 / 2) 6 / 36` on `Fin 6`. -/
private theorem prob_lb_fin6 : (1 : ℝ) / 3 ≤ 1 - Real.logb (1 + (1 : ℝ) / 2) 6 / (6 : ℝ) ^ 2 := by
  have hlog6 : Real.log 6 ≤ 6 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog32 : (1 : ℝ) / 4 ≤ Real.log (1 + (1 : ℝ) / 2) := by
    have := half_le_log_one_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    linarith
  have hlogb_le : Real.logb (1 + (1 : ℝ) / 2) 6 ≤ 24 := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- Helper: strict positive probability lower bound `1 / 3 ≤ 1 - logb (3 / 2) 6 / 6^4` on
`Fin 6`. -/
private theorem prob_lb_fin6_pow4 :
    (1 : ℝ) / 3 ≤ 1 - Real.logb (1 + (1 : ℝ) / 2) 6 / (6 : ℝ) ^ 4 := by
  have hlogb_nn : 0 ≤ Real.logb (1 + (1 : ℝ) / 2) 6 :=
    Real.logb_nonneg (by norm_num) (by norm_num)
  have hdiv : Real.logb (1 + (1 : ℝ) / 2) 6 / (6 : ℝ) ^ 4 ≤
      Real.logb (1 + (1 : ℝ) / 2) 6 / (6 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left hlogb_nn (by norm_num) (by norm_num)
  linarith [prob_lb_fin6]

/-- Helper: strict positive probability lower bound on `Fin (2 ^ 200)` with `ε = 1 / 2`. -/
private theorem prob_lb_fin2pow200 :
    (1 : ℝ) / 2 ≤ 1 - Real.logb (1 +
      (1 : ℝ) / 2) ((2 ^ 200 : ℕ) : ℝ) / ((2 ^ 200 : ℕ) : ℝ) ^ 2 := by
  have hlog2_lt : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have hlogn : Real.log ((2 ^ 200 : ℕ) : ℝ) ≤ 200 := by
    have hcast : ((2 ^ 200 : ℕ) : ℝ) = (2 : ℝ) ^ (200 : ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast, Real.log_pow]; push_cast; linarith
  have hlog32 : (1 : ℝ) / 4 ≤ Real.log (1 + (1 : ℝ) / 2) := by
    have := half_le_log_one_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    linarith
  have hlogb_le : Real.logb (1 + (1 : ℝ) / 2) ((2 ^ 200 : ℕ) : ℝ) ≤ 800 := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    exact hlogn.trans (by linarith)
  have hpow_ge : (1600 : ℝ) ≤ ((2 ^ 200 : ℕ) : ℝ) ^ 2 := by
    have h1 : (40 : ℕ) ≤ 2 ^ 200 := by norm_num
    have h2 : (40 : ℝ) ≤ ((2 ^ 200 : ℕ) : ℝ) := by exact_mod_cast h1
    nlinarith
  have hdiv : Real.logb (1 + (1 : ℝ) / 2) ((2 ^ 200 : ℕ) : ℝ) / ((2 ^ 200 : ℕ) : ℝ) ^ 2 ≤
      1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- Helper: asymptotic dominance hypothesis for `result_mpc` on `n = 2 ^ 200`, `ε = 1 / 2`,
`δ = 1`. -/
private theorem dom_result_mpc_2pow200 :
    10 ^ 9 * (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 / ((1 : ℝ) / 2) ^ 3 ≤
      ((2 ^ 200 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  have hlog2_lt : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have hlogn_nn : 0 ≤ Real.log ((2 ^ 200 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 ^ 200 by norm_num))
  have hlogn : Real.log ((2 ^ 200 : ℕ) : ℝ) ≤ 200 := by
    have hcast : ((2 ^ 200 : ℕ) : ℝ) = (2 : ℝ) ^ (200 : ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast, Real.log_pow]; push_cast; linarith
  have hsq : (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 ≤ 40000 := by nlinarith
  have hrhs : ((2 ^ 200 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ (50 : ℕ) := by
    have hcast : ((2 ^ 200 : ℕ) : ℝ) = ((2 : ℝ) ^ (50 : ℕ)) ^ (4 : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    rw [hcast, ← Real.rpow_natCast ((2 : ℝ) ^ (50 : ℕ)) 4, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hrhs]
  have hrew : 10 ^ 9 * (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 / ((1 : ℝ) / 2) ^ 3 =
      8 * 10 ^ 9 * (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 := by ring
  have hnum : (320000000000000 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ) := by norm_num
  rw [hrew]; linarith

/-- Helper: asymptotic dominance hypothesis for `theorem_mpc_superlinear` on `n = 2 ^ 200`,
`ε = 1 / 2`, `δ = 1`. -/
private theorem dom_superlinear_2pow200 :
    10000 * (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 /
      (((1 : ℝ) / 2 / 12) ^ 3 * (1 - (1 : ℝ) / 2 / 12) ^ 2) ≤
      ((2 ^ 200 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hdom := dom_result_mpc_2pow200
  have h1 : 10000 * (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 /
      (((1 : ℝ) / 2 / 12) ^ 3 * (1 - (1 : ℝ) / 2 / 12) ^ 2) ≤
      10 ^ 9 * (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 / ((1 : ℝ) / 2) ^ 3 := by
    have hsq_nn : 0 ≤ (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    have hden1 : (((1 : ℝ) / 2 / 12) ^ 3 * (1 - (1 : ℝ) / 2 / 12) ^ 2) =
        (23 : ℝ) ^ 2 / (24 ^ 5) := by norm_num
    rw [hden1]
    have h1' : 10000 * (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 / ((23 : ℝ) ^ 2 / 24 ^ 5) =
        (10000 * 24 ^ 5 / 23 ^ 2) * (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 := by ring
    have h2' : 10 ^ 9 * (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 / ((1 : ℝ) / 2) ^ 3 =
        (8 * 10 ^ 9) * (Real.log ((2 ^ 200 : ℕ) : ℝ)) ^ 2 := by ring
    rw [h1', h2']
    have hcoeff : (10000 * 24 ^ 5 / 23 ^ 2 : ℝ) ≤ 8 * 10 ^ 9 := by norm_num
    exact mul_le_mul_of_nonneg_right hcoeff hsq_nn
  have h2 : ((2 ^ 200 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 ^ 200 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 2 ^ 200 by norm_num))
      (by norm_num)
  exact h1.trans (hdom.trans h2)

/-- Joint non-vacuity witness for **Algorithm 1 (`base_peeling_approx`)** and **Lemma 3.1
(`peeling_passes_bound`)** on the asymmetric 6-vertex, 8-edge digraph `asymBipartiteDigraph 6 4 2`
(`c = 2`, `ε = 1 / 2`, `density* = 2√2`). -/
theorem witness_base_peeling_approx :
    let G := asymBipartiteDigraph 6 4 2
    (∃ t ≤ maxPeelSteps (Fintype.card (Fin 6)) (1 / 2),
      IsApproxDensest G (2 * (1 + (1 : ℝ) / 2)) (peelSeq (fun _ ↦ G) 2 (1 / 2) t).1
        (peelSeq (fun _ ↦ G) 2 (1 / 2) t).2) ∧
    (∃ t ≤ maxPeelSteps (Fintype.card (Fin 6)) (1 / 2),
      (peelSeq (fun _ ↦ G) 2 (1 / 2) t).1 = ∅ ∨ (peelSeq (fun _ ↦ G) 2 (1 / 2) t).2 = ∅) := by
  refine ⟨base_peeling_approx (asymBipartiteDigraph 6 4 2) (by norm_num) (by norm_num)
    ⟨asymBipartiteS 6 4, asymBipartiteT 6 4 2,
      asymBipartiteDigraph_isDensestSubgraph (by norm_num) (by norm_num) (by norm_num),
      by rw [card_asymBipartiteS (by norm_num), card_asymBipartiteT (by norm_num)]; norm_num⟩,
    peeling_passes_bound (fun _ ↦ asymBipartiteDigraph 6 4 2) (c := 2) (by norm_num)⟩

/-- Joint non-vacuity witness for **Lemma 4.1 (`lemma_gtoh`)** on `asymBipartiteDigraph 6 4 2`
(`ε = 1 / 2`, `p = 1 / 2`) with strictly positive probability `≥ 215 / 216`. -/
theorem witness_lemma_gtoh :
    let G := asymBipartiteDigraph 6 4 2
    let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let ξ := threshold (Fintype.card (Fin 6)) (1 / 2)
    (215 : ℝ) / 216 ≤
      ((bernoulliSubsetPMF (edgeFinset G) p).toOuterMeasure {H | ∀ v : Fin 6,
        (ξ / (p : ℝ) ≤ (inDeg G v : ℝ) →
          (p : ℝ) * (inDeg G v : ℝ) ≤ (1 + (1 : ℝ) / 2) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
        ((inDeg G v : ℝ) < ξ / (p : ℝ) → (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
        (ξ / (p : ℝ) ≤ (outDeg G v : ℝ) →
          (p : ℝ) * (outDeg G v : ℝ) ≤ (1 + (1 : ℝ) / 2) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
        ((outDeg G v : ℝ) < ξ / (p : ℝ) → (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ)}).toReal := by
  have h := lemma_gtoh (asymBipartiteDigraph 6 4 2) (ε := 1 / 2) (by norm_num) (by norm_num)
    ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num)
  simpa [Fintype.card_fin] using (by norm_num : (215 : ℝ) / 216 ≤ 1 - 1 / (6 : ℝ) ^ 3).trans
    (by simpa [Fintype.card_fin] using h)

/-- Joint non-vacuity witness for **Lemma 4.2 (`lemma_firstmem`)** and **Theorem 4.3
(`theorem_approx`)** on `asymBipartiteDigraph 6 4 2` (`c = 2`, `ε = 1 / 2`), with strictly
positive probability lower bound `≥ 1 / 3`. -/
theorem witness_multipass :
    let G := asymBipartiteDigraph 6 4 2
    let n := Fintype.card (Fin 6)
    (1 : ℝ) / 3 ≤
      ((algFirstPMF G 2 (1 / 2)).toOuterMeasure
        {st | (st.totalEdges : ℝ) ≤
          360 * ((1 + (1 : ℝ) / 2) / (1 - (1 : ℝ) / 2)) *
            ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ((1 : ℝ) / 2) ^ 3)}).toReal ∧
    (1 : ℝ) / 3 ≤
      ((algFirstPMF G 2 ((1 / 2) / 4)).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + (1 : ℝ) / 2)) st.bestS st.bestT}).toReal := by
  have hmem := lemma_firstmem (asymBipartiteDigraph 6 4 2) 2 (ε :=
    1 / 2) (by norm_num) (by norm_num)
  have happ := theorem_approx (asymBipartiteDigraph 6 4 2) (c := 2) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨asymBipartiteS 6 4, asymBipartiteT 6 4 2,
      asymBipartiteDigraph_isDensestSubgraph (by norm_num) (by norm_num) (by norm_num),
      by rw [card_asymBipartiteS (by norm_num), card_asymBipartiteT (by norm_num)]; norm_num⟩
  exact ⟨prob_lb_fin6_pow4.trans (by simpa [Fintype.card_fin] using hmem),
    prob_lb_fin6.trans (by simpa [Fintype.card_fin] using happ)⟩

/-- Joint non-vacuity witness for **Lemma 4.5 (`lemma_newgtoh`)** and **Lemma 4.6
(`lemma_newhtog`)** on `asymBipartiteDigraph 6 4 2` (`E' = 4` edges, `E_rem = 4` edges,
`n_est = 2`, `k = 4`, `p = 1 / 2`, `ε = 1 / 2`), each succeeding with probability `≥ 215 / 216`. -/
theorem witness_singlepass_lemmas :
    let G := asymBipartiteDigraph 6 4 2
    let E' := (edgeFinset G).filter fun e ↦ e.1.1 < 2
    let E_rem := (edgeFinset G).filter fun e ↦ 2 ≤ e.1.1
    let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let ξ := threshold (Fintype.card (Fin 6)) (1 / 2)
    let q := ((2 : ℝ) / (E_rem.card : ℝ)) * (p : ℝ)
    (215 : ℝ) / 216 ≤
      ((setSamplePMF E' E_rem 2 p).toOuterMeasure {H | ∀ v : Fin 6,
        (ξ / q ≤ (inDeg G v : ℝ) →
          q * (inDeg G v : ℝ) ≤ (1 + (1 : ℝ) / 2) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
        ((inDeg G v : ℝ) < ξ / (p : ℝ) → (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
        (ξ / q ≤ (outDeg G v : ℝ) →
          q * (outDeg G v : ℝ) ≤ (1 + (1 : ℝ) / 2) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
        ((outDeg G v : ℝ) < ξ / (p : ℝ) → (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ)}).toReal ∧
    (∃ hk : 4 ≤ (edgeFinset G).card,
      let r := (4 : ℝ) / ((edgeFinset G).card : ℝ)
      (215 : ℝ) / 216 ≤
        ((uniformSubsetPMF (edgeFinset G) 4 hk).toOuterMeasure {H | ∀ v : Fin 6,
          (2 * ξ ≤ (inDeg (digraphOfEdges H) v : ℝ) →
            |(inDeg (digraphOfEdges H) v : ℝ) - r * (inDeg G v : ℝ)| ≤
              ((1 : ℝ) / 2) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
          ((inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ →
            (inDeg G v : ℝ) ≤ 2 * (1 + (1 : ℝ) / 2) * ξ / r) ∧
          (2 * ξ ≤ (outDeg (digraphOfEdges H) v : ℝ) →
            |(outDeg (digraphOfEdges H) v : ℝ) - r * (outDeg G v : ℝ)| ≤
              ((1 : ℝ) / 2) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
          ((outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ →
            (outDeg G v : ℝ) ≤ 2 * (1 + (1 : ℝ) / 2) * ξ / r)}).toReal) := by
  let G := asymBipartiteDigraph 6 4 2
  let E' := (edgeFinset G).filter fun e ↦ e.1.1 < 2
  let E_rem := (edgeFinset G).filter fun e ↦ 2 ≤ e.1.1
  have hdisj : Disjoint E' E_rem := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [E', E_rem, Finset.mem_filter] at he1 he2; omega
  have hpart : E' ∪ E_rem = edgeFinset G := by
    ext e; simp only [E', E_rem, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hlt : e.1.1 < 2 <;> [exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, by omega⟩]
  have hErem_ge2 : 2 ≤ E_rem.card := by
    have hsub : ({((⟨2, by norm_num⟩ : Fin 6), (⟨4, by norm_num⟩ : Fin 6)),
        ((⟨3, by norm_num⟩ : Fin 6), (⟨4, by norm_num⟩ : Fin 6))} : Finset (Fin 6 × Fin 6)) ⊆
        E_rem := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
        simp [E_rem, G, mem_edgeFinset, asymBipartiteDigraph]
    have h2 : ({((⟨2, by norm_num⟩ : Fin 6), (⟨4, by norm_num⟩ : Fin 6)),
        ((⟨3, by norm_num⟩ : Fin 6), (⟨4, by norm_num⟩ : Fin 6))} : Finset (Fin 6 × Fin 6)).card =
        2 := by
      rw [Finset.card_pair]; intro h; injection h with h1; injection h1; omega
    exact h2 ▸ Finset.card_le_card hsub
  have hk : 4 ≤ (edgeFinset G).card := by
    rw [card_edgeFinset_asymBipartite (by norm_num)]; norm_num
  have h1 := lemma_newgtoh G hdisj hpart (by norm_num) hErem_ge2 (ε := 1 / 2)
    (by norm_num) (by norm_num) ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num)
  have h2 := lemma_newhtog G (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hk
  have h215 : (215 : ℝ) / 216 ≤ 1 - 1 / (6 : ℝ) ^ 3 := by norm_num
  rw [Fintype.card_fin] at h1 h2
  exact ⟨h215.trans h1, ⟨hk, h215.trans h2⟩⟩

/-- Joint non-vacuity witness for **Lemma 4.7 (`lemma_newmem`)**, **Theorem 4.8
(`theorem_semi_streaming`)**, **Lemma 4.9 (`lemma_capprox`)**, and **Result 1
(`result_semi_streaming`)** on `asymBipartiteDigraph 6 4 2` (`ε = 1 / 2`), every probability
lower bound strictly exceeding `1 / 3`. -/
theorem witness_singlepass_results :
    let G := asymBipartiteDigraph 6 4 2
    let n := Fintype.card (Fin 6)
    let δ := 1 + ((1 : ℝ) / 2) / 8
    let ε' := ((1 : ℝ) / 2) / 36
    let M := cGridCount n δ
    (1 : ℝ) / 3 ≤
      ((algRandomPMF G 2 (1 / 2)).toOuterMeasure
        {st | (st.peakEdges : ℝ) ≤
          2800 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 /
            (((1 : ℝ) / 2) ^ 3 * (1 - (1 : ℝ) / 2) ^ 2)}).toReal ∧
    (1 : ℝ) / 3 ≤
      ((algRandomPMF G 2 ((1 / 2) / 12)).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + (1 : ℝ) / 2)) st.bestS st.bestT}).toReal ∧
    (1 : ℝ) / 3 ≤
      ((algRandomGridStreamPMF G δ ((1 / 2) / 12)).toOuterMeasure
        {f | ∃ i : Fin M,
          IsApproxDensest G (2 * (1 + (1 : ℝ) / 2) * Real.sqrt δ) (f i).bestS (f i).bestT}).toReal ∧
    (1 : ℝ) / 3 ≤
      ((algRandomGridStreamPMF G δ ε').toOuterMeasure
        {f | let st := bestGridState (cGridCount_pos n δ) f
          IsApproxDensest G (2 + (1 : ℝ) / 2) st.bestS st.bestT ∧
          ((∑ i : Fin M, (f i).peakEdges : ℕ) : ℝ) ≤
            10 ^ 10 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ((1 : ℝ) / 2) ^ 4}).toReal := by
  have hopt := asymBipartiteDigraph_isDensestSubgraph (n := 6) (a := 4) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hc_eq : ((asymBipartiteS 6 4).card : ℝ) / ((asymBipartiteT 6 4 2).card : ℝ) = 2 := by
    rw [card_asymBipartiteS (by norm_num), card_asymBipartiteT (by norm_num)]; norm_num
  have hmem := lemma_newmem (asymBipartiteDigraph 6 4 2) (c := 2) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by simp)
  have hss := theorem_semi_streaming (asymBipartiteDigraph 6 4 2) (ε := 1 / 2)
    (by norm_num) (by norm_num) hopt hopt.1 hopt.2.1
  rw [hc_eq] at hss
  have hcap := lemma_capprox (asymBipartiteDigraph 6 4 2) (ε := 1 / 2)
    (δ := 1 + ((1 : ℝ) / 2) / 8) (by norm_num) (by norm_num) (by norm_num)
  have hres := result_semi_streaming (asymBipartiteDigraph 6 4 2) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by simp)
  exact ⟨prob_lb_fin6_pow4.trans (by simpa [Fintype.card_fin] using hmem),
    prob_lb_fin6.trans (by simpa [Fintype.card_fin] using hss),
    prob_lb_fin6.trans (by simpa [Fintype.card_fin] using hcap),
    prob_lb_fin6.trans (by simpa [Fintype.card_fin] using hres)⟩

/-- Joint non-vacuity witness for **Theorem 5.2 (`theorem_mpc_nearlylinear`)** on
`asymBipartiteDigraph 6 4 2` (`ε = 1 / 2`, `N = 2` machines, `S_mem = 20`, balanced partition
`asymBipartitePartition2`), with strictly positive probability `≥ 1 / 3`. -/
theorem witness_theorem_mpc_nearlylinear :
    let G := asymBipartiteDigraph 6 4 2
    let n := Fintype.card (Fin 6)
    (1 : ℝ) / 3 ≤
      ((mpcNearlyLinearPMF G 2 ((1 / 2) / 12)).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + (1 : ℝ) / 2)) st.bestS st.bestT ∧
          (st.peakLocalEdges : ℝ) ≤
            3 * 10 ^ 8 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / ((1 : ℝ) / 2) ^ 3 ∧
          st.roundsUsed ≤ 13 * mpcNearlyLinearPhases n ((1 / 2) / 12) ∧
          Nonempty (Fin st.roundsUsed → MPCRound 2 (2 * 6 + 4 * 2)) ∧
          Nonempty (MPCPartition (Fin 6) 2 (2 * 6 + 4 * 2) st.E_rel)}).toReal := by
  have hopt := asymBipartiteDigraph_isDensestSubgraph (n := 6) (a := 4) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hc_eq : ((asymBipartiteS 6 4).card : ℝ) / ((asymBipartiteT 6 4 2).card : ℝ) = 2 := by
    rw [card_asymBipartiteS (by norm_num), card_asymBipartiteT (by norm_num)]; norm_num
  have hthm := theorem_mpc_nearlylinear (asymBipartiteDigraph 6 4 2) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by simp) hopt (N := 2) (S_mem := 2 * 6 + 4 * 2)
    (by norm_num) (by simp) (asymBipartitePartition2 6 4 2 (by norm_num))
  rw [hc_eq] at hthm
  exact prob_lb_fin6_pow4.trans (by simpa [Fintype.card_fin] using hthm)

/-- Joint non-vacuity witness for **Theorem 5.1 (`theorem_mpc_superlinear`)** and **Result 2
(`result_mpc`)** on the large asymmetric digraph `asymBipartiteDigraph (2 ^ 200) 4 2`
(`ε = 1 / 2`, `δ = 1`, `N = 2` machines, `S_mem = 2 * 2 ^ 200 + 8`), discharging both asymptotic
dominance hypotheses and achieving strictly positive probability lower bounds `≥ 1 / 2`. -/
theorem witness_mpc_superlinear_and_result2 :
    let G := asymBipartiteDigraph (2 ^ 200) 4 2
    let n := Fintype.card (Fin (2 ^ 200))
    let δg := 1 + ((1 : ℝ) / 2) / 8
    let ε' := ((1 : ℝ) / 2) / 36
    let M := cGridCount n δg
    (1 : ℝ) / 2 ≤
      ((mpcSuperlinearPMF G 2 ((1 / 2) / 12) 1).toOuterMeasure
        {st | IsApproxDensest G (2 * (1 + (1 : ℝ) / 2)) st.bestS st.bestT ∧
          st.peakLocalEdges ≤ 3 * mpcSuperlinearFetchCap n 1 ∧
          st.roundsUsed ≤ 5 * mpcSuperlinearPhases 1 ∧
          Nonempty (Fin st.roundsUsed → MPCRound 2 (2 * 2 ^ 200 + 4 * 2)) ∧
          Nonempty (MPCPartition (Fin (2 ^ 200)) 2 (2 * 2 ^ 200 + 4 * 2) st.E_rel)}).toReal ∧
    (1 : ℝ) / 2 ≤
      ((mpcGridPMF G false δg ε' (mpcSuperlinearFetchCap n ((1 : ℝ) / 2))
          (mpcSuperlinearPhases ((1 : ℝ) / 2))).toOuterMeasure
        {f | let st := bestMPCGridState (cGridCount_pos n δg) f
          IsApproxDensest G (2 + (1 : ℝ) / 2) st.bestS st.bestT ∧
          (∀ i : Fin M, (f i).roundsUsed ≤ 5 * mpcSuperlinearPhases ((1 : ℝ) / 2)) ∧
          ((∑ i : Fin M, (f i).peakLocalEdges : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 + (1 : ℝ))}).toReal ∧
    (1 : ℝ) / 2 ≤
      ((mpcGridPMF G true δg ε' (mpcNearlyLinearFetchCap n ε')
          (mpcNearlyLinearPhases n ε')).toOuterMeasure
        {f | let st := bestMPCGridState (cGridCount_pos n δg) f
          IsApproxDensest G (2 + (1 : ℝ) / 2) st.bestS st.bestT ∧
          (∀ i : Fin M, (f i).roundsUsed ≤ 13 * mpcNearlyLinearPhases n ε') ∧
          ((∑ i : Fin M, (f i).peakLocalEdges : ℕ) : ℝ) ≤
            10 ^ 12 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / ((1 : ℝ) / 2) ^ 4}).toReal := by
  have hhab : 4 + 2 ≤ 2 ^ 200 := by norm_num
  have hopt := asymBipartiteDigraph_isDensestSubgraph (n := 2 ^ 200) (a := 4) (b := 2)
    (by norm_num) (by norm_num) hhab
  have hc_eq : ((asymBipartiteS (2 ^ 200) 4).card : ℝ) /
      ((asymBipartiteT (2 ^ 200) 4 2).card : ℝ) = 2 := by
    rw [card_asymBipartiteS (by omega), card_asymBipartiteT hhab]; norm_num
  have hsup := theorem_mpc_superlinear (asymBipartiteDigraph (2 ^ 200) 4 2)
    (ε := 1 / 2) (δ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Fintype.card_fin]; norm_num)
    (by rw [Fintype.card_fin]; exact dom_superlinear_2pow200)
    hopt (N := 2) (S_mem := 2 * 2 ^ 200 + 4 * 2) (by norm_num)
    (by rw [Fintype.card_fin]; omega)
    (asymBipartitePartition2 (2 ^ 200) 4 2 hhab)
  rw [hc_eq] at hsup
  have hres := result_mpc (asymBipartiteDigraph (2 ^ 200) 4 2) (ε := 1 / 2) (δ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Fintype.card_fin]; norm_num)
    (by rw [Fintype.card_fin]; exact dom_result_mpc_2pow200)
  have hlb2 : (1 : ℝ) / 2 ≤
      1 - Real.logb (1 + (1 : ℝ) / 2) (Fintype.card (Fin (2 ^ 200)) : ℝ) /
        (Fintype.card (Fin (2 ^ 200)) : ℝ) ^ 2 := by
    rw [Fintype.card_fin]; exact prob_lb_fin2pow200
  have hlb4 : (1 : ℝ) / 2 ≤
      1 - Real.logb (1 + (1 : ℝ) / 2) (Fintype.card (Fin (2 ^ 200)) : ℝ) /
        (Fintype.card (Fin (2 ^ 200)) : ℝ) ^ 4 := by
    rw [Fintype.card_fin]
    have hlogb_nn : 0 ≤ Real.logb (1 + (1 : ℝ) / 2) ((2 ^ 200 : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ 2 ^ 200 by norm_num))
    have hpow : ((2 ^ 200 : ℕ) : ℝ) ^ 2 ≤ ((2 ^ 200 : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 2 ^ 200 by norm_num)) (by norm_num)
    have hdiv : Real.logb (1 + (1 : ℝ) / 2) ((2 ^ 200 : ℕ) : ℝ) / ((2 ^ 200 : ℕ) : ℝ) ^ 4 ≤
        Real.logb (1 + (1 : ℝ) / 2) ((2 ^ 200 : ℕ) : ℝ) / ((2 ^ 200 : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hlogb_nn (by positivity) hpow
    linarith [prob_lb_fin2pow200]
  exact ⟨hlb4.trans hsup, hlb2.trans hres.1, hlb2.trans hres.2⟩

end ConcreteWitnesses

end Papers.arxiv_2311_10924

end
