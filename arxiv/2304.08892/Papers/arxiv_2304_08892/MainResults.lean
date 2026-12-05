module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, D Ellis Hershkowitz,
   Zihan Tan, "Parallel Greedy Spanners", arXiv:2304.08892, https://arxiv.org/abs/2304.08892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_08892.Arboricity
public import Papers.arxiv_2304_08892.Counterexample
public import Papers.arxiv_2304_08892.Defs
public import Papers.arxiv_2304_08892.ExpanderDecomp
public import Papers.arxiv_2304_08892.FlowRouting
public import Papers.arxiv_2304_08892.NashWilliams
public import Papers.arxiv_2304_08892.RoutableSubgraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Spanner Theorem and Non-Vacuity Witnesses (`arXiv:2304.08892`)

This module proves the headline spanner sparsity theorem (Theorem 1, `\label{thm:main}`,
`main.tex:228-230`) of Haeupler, Hershkowitz, and Tan, *Parallel Greedy Spanners*
(`arXiv:2304.08892`), formalizes the `C_4` girth-4 observation (`main.tex:235-254`, `fig:girth4`),
and provides unconditional non-degenerate joint-hypothesis non-vacuity witnesses for all headline
theorems in the paper.

## Main results

* `Papers.«arxiv-2304.08892».isSpanner_of_no_unspanned_edges`: if no edge of `G` is `t`-unspanned
  with respect to `H ≤ G`, then `H` is a multiplicative `t`-spanner of `G`.
* `Papers.«arxiv-2304.08892».parallel_greedy_spanner_sparse`: Theorem 1 (`\label{thm:main}`,
  `main.tex:228-230`) — every Parallel Greedy output `H` on an `n`-vertex graph (`n ≥ 2`, `t ≥ 1`)
  is a `t`-spanner with at most `t^3 * (log n)^3 * n^(1 + pgArboricityConst / t)` edges.
* `Papers.«arxiv-2304.08892».parallel_greedy_girth_four_witness`: Figure 2 (`fig:girth4`,
  `main.tex:235-254`) — Parallel Greedy can output `C_4` (girth `4`) for every `t ≥ 1`.
* Non-vacuity witnesses: `parallel_greedy_proper_spanner_witness`,
  `routable_subgraph_nonvacuity_witness`, `length_expander_nonvacuity_witness`,
  `non_length_expander_nonvacuity_witness`, `linked_expander_decomp_nonvacuity_witness`.
-/

public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2304_08892

variable {V : Type*}

/-! ### 1. Spanner Correctness and Theorem 1 (`\label{thm:main}`, `main.tex:228-230`) -/

/-- If `H ≤ G` and no edge of `G` is `t`-unspanned with respect to `H`, then `H` is a
multiplicative `t`-spanner of `G` (`main.tex:185-198`). -/
theorem isSpanner_of_no_unspanned_edges {G H : SimpleGraph V} {t : ℕ}
    (hle : H ≤ G) (hno : ∀ e ∈ G.edgeSet, ¬ IsUnspannedEdge G H t e) :
    IsSpanner G (t : ℝ) H := by
  rw [isSpanner_iff, SimpleGraph.isMultSpanner_iff]
  refine ⟨hle, fun u v hreach ↦ ?_⟩
  have hwalk : ∀ {a b : V} (p : G.Walk a b),
      H.Reachable a b ∧ H.dist a b ≤ t * p.length := by
    intro a b p
    induction p with
    | nil =>
      exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
    | @cons a x b hax q ih =>
      have hnot : ¬ IsUnspannedEdge G H t s(a, x) := hno s(a, x) hax
      rw [isUnspannedEdge_mk_iff] at hnot
      have hed_le : H.edist a x ≤ (t : ℕ∞) := by
        by_contra hgt
        push Not at hgt
        exact hnot ⟨hax, hgt⟩
      have hne_top : H.edist a x ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed_le
      have hreach_ax : H.Reachable a x := SimpleGraph.edist_ne_top_iff_reachable.mp hne_top
      have hdist_ax : H.dist a x ≤ t := by
        have h1 : (H.dist a x : ℕ∞) = H.edist a x :=
          SimpleGraph.Reachable.coe_dist_eq_edist hreach_ax
        rw [← h1] at hed_le
        exact_mod_cast hed_le
      refine ⟨hreach_ax.trans ih.1, ?_⟩
      obtain ⟨p1, hp1⟩ := hreach_ax.exists_walk_length_eq_dist
      obtain ⟨p2, hp2⟩ := ih.1.exists_walk_length_eq_dist
      have htri : H.dist a b ≤ H.dist a x + H.dist x b := by
        have hle := H.dist_le (p1.append p2)
        rwa [SimpleGraph.Walk.length_append, hp1, hp2] at hle
      simp only [SimpleGraph.Walk.length_cons]
      have hmul : t * (q.length + 1) = t + t * q.length := by ring
      omega
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  obtain ⟨hHreach, hHdist⟩ := hwalk p
  refine ⟨hHreach, ?_⟩
  rw [hp] at hHdist
  exact_mod_cast hHdist

/-- **Theorem 1 (`\label{thm:main}`, `main.tex:228-230`)**:
every output `H` of the Parallel Greedy algorithm (`IsParallelGreedyOutput G t H`) on an `n`-vertex
graph `G` (`n ≥ 2`, `t ≥ 1`) is a multiplicative `t`-spanner of `G` containing at most
`t^3 * (Real.log n)^3 * n ^ (1 + pgArboricityConst / t)` edges. -/
theorem parallel_greedy_spanner_sparse [Fintype V] {G H : SimpleGraph V} {t : ℕ}
    (hn : 2 ≤ Fintype.card V) (ht : 1 ≤ t) (hpg : IsParallelGreedyOutput G t H) :
    IsSpanner G (t : ℝ) H ∧
      (H.edgeSet.ncard : ℝ) ≤
        (t : ℝ) ^ 3 * (Real.log (Fintype.card V : ℝ)) ^ 3 *
          (Fintype.card V : ℝ) ^ (1 + pgArboricityConst / (t : ℝ)) := by
  classical
  obtain ⟨hHG, hPGG, hno⟩ := isParallelGreedyOutput_iff.mp hpg
  refine ⟨isSpanner_of_no_unspanned_edges hHG hno, ?_⟩
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_real : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn_pos : 0 < n := by linarith
  by_cases ht1 : t = 1
  · subst ht1
    -- For t = 1: |E(H)| ≤ n^2 ≤ (log n)^3 * n ^ (1 + pgArboricityConst).
    have hE_le_n2 : H.edgeSet.ncard ≤ Fintype.card V * Fintype.card V := by
      have hhand : ∑ v : V, (H.neighborSet v).ncard = 2 * H.edgeSet.ncard := by
        have h1 : ∀ v : V, (H.neighborSet v).ncard = H.degree v := fun v ↦
          ncard_neighborSet_eq_degree H v
        simp_rw [h1]
        rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
        exact H.sum_degrees_eq_twice_card_edges
      have hdeg_le : ∀ v : V, (H.neighborSet v).ncard ≤ Fintype.card V := fun v ↦ by
        rw [ncard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_univ _
      have hsum_le : ∑ v : V, (H.neighborSet v).ncard ≤ Fintype.card V * Fintype.card V := by
        calc ∑ v : V, (H.neighborSet v).ncard
            ≤ ∑ _v : V, Fintype.card V := Finset.sum_le_sum fun v _ ↦ hdeg_le v
          _ = Fintype.card V * Fintype.card V := by simp
      omega
    have hE_r : (H.edgeSet.ncard : ℝ) ≤ n ^ 2 := by
      have : (H.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
        exact_mod_cast hE_le_n2
      dsimp only [n]; nlinarith
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
      have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
        have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have h2 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h4 : Real.exp 2 < 8 := by nlinarith [Real.exp_pos 1]
        by_contra hge
        push Not at hge
        have hpow : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hge 3
        linarith
      have hlog := Real.log_lt_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at hlog
    have hlogn_gt : (2 / 3 : ℝ) < Real.log n :=
      lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hn_real)
    have hlog3 : (1 / 4 : ℝ) ≤ (Real.log n) ^ 3 := by
      have h1 : ((2 / 3 : ℝ)) ^ 3 ≤ (Real.log n) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hlogn_gt.le 3
      norm_num at h1
      linarith
    have hpow_ge : 4 * n ^ 2 ≤ n ^ (1 + pgArboricityConst / ((1 : ℕ) : ℝ)) := by
      have hexp : (4 : ℝ) ≤ 1 + pgArboricityConst / ((1 : ℕ) : ℝ) := by
        rw [pgArboricityConst_eq]; norm_num
      have h4 : n ^ (4 : ℝ) ≤ n ^ (1 + pgArboricityConst / ((1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      have hn4 : n ^ (4 : ℝ) = n ^ 2 * n ^ 2 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hn2_ge4 : (4 : ℝ) ≤ n ^ 2 := by nlinarith
      have hmul : 4 * n ^ 2 ≤ n ^ 2 * n ^ 2 :=
        mul_le_mul_of_nonneg_right hn2_ge4 (by positivity)
      calc 4 * n ^ 2 ≤ n ^ 2 * n ^ 2 := hmul
        _ = n ^ (4 : ℝ) := hn4.symm
        _ ≤ n ^ (1 + pgArboricityConst / ((1 : ℕ) : ℝ)) := h4
    have hcomb : n ^ 2 ≤ (1 : ℝ) ^ 3 * (Real.log n) ^ 3 *
        n ^ (1 + pgArboricityConst / ((1 : ℕ) : ℝ)) := by
      have hmul := mul_le_mul hlog3 hpow_ge (by positivity) (by positivity)
      norm_num at hmul ⊢
      linarith
    simpa [n] using hE_r.trans hcomb
  · have ht2 : 2 ≤ t := by omega
    have harb := t_pg_arboricity_bound H hn ht2 hPGG
    -- By Nash–Williams on U = Finset.univ, |E(H)| ≤ arboricity H * (n - 1) ≤ arboricity H * n.
    have hNW := (arboricity_le_iff_forall_induce_edges_le H (arboricity H)).mp le_rfl
      (Finset.univ : Finset V)
    have hE_eq : (H.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = H.edgeSet.ncard := by
      let e : ((Finset.univ : Finset V) : Set V) ≃ V :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let iso : H.induce ((Finset.univ : Finset V) : Set V) ≃g H :=
        { toEquiv := e
          map_rel_iff' := Iff.rfl }
      rw [← (H.induce _).coe_edgeFinset, Set.ncard_coe_finset, ← H.coe_edgeFinset,
        Set.ncard_coe_finset]
      exact iso.card_edgeFinset_eq
    rw [hE_eq, Finset.card_univ] at hNW
    have hE_le : H.edgeSet.ncard ≤ arboricity H * Fintype.card V :=
      hNW.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hE_r : (H.edgeSet.ncard : ℝ) ≤ (arboricity H : ℝ) * n := by
      dsimp only [n]; exact_mod_cast hE_le
    have hrpow : n ^ (pgArboricityConst / (t : ℝ)) * n =
        n ^ (1 + pgArboricityConst / (t : ℝ)) := by
      rw [add_comm, Real.rpow_add hn_pos, Real.rpow_one]
    calc (H.edgeSet.ncard : ℝ)
        ≤ (arboricity H : ℝ) * n := hE_r
      _ ≤ ((t : ℝ) ^ 3 * (Real.log n) ^ 3 * n ^ (pgArboricityConst / (t : ℝ))) * n :=
          mul_le_mul_of_nonneg_right harb hn_pos.le
      _ = (t : ℝ) ^ 3 * (Real.log n) ^ 3 * (n ^ (pgArboricityConst / (t : ℝ)) * n) := by ring
      _ = (t : ℝ) ^ 3 * (Real.log n) ^ 3 * n ^ (1 + pgArboricityConst / (t : ℝ)) := by rw [hrpow]

/-! ### 2. `C_4` Girth-4 Observation (`fig:girth4`, `main.tex:235-254`) -/

/-- **Figure 2 (`fig:girth4`, `main.tex:235-254`)**: for every `t ≥ 1`, the 4-cycle `C_4` is a
valid output of Parallel Greedy on `C_4` (generated by the two disjoint matchings
`{{0, 1}, {2, 3}}` and `{{1, 2}, {3, 0}}`), demonstrating that Parallel Greedy outputs can have
girth `4` regardless of `t`. -/
theorem parallel_greedy_girth_four_witness {t : ℕ} (ht : 1 ≤ t) :
    ∃ G : SimpleGraph (Fin 4),
      IsParallelGreedyOutput G t G ∧
      ∃ c : G.Walk 0 0, c.IsCycle ∧ c.length = 4 := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
        (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
      symm := ⟨fun u v h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  let E₁ : Set (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  let E₂ : Set (Sym2 (Fin 4)) := {s(1, 2), s(3, 0)}
  let seq : List (Set (Sym2 (Fin 4))) := [E₁, E₂]
  have hseq : IsPGSequence t seq := by
    rw [isPGSequence_iff]
    intro i
    fin_cases i
    · refine ⟨isEdgeMatching_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v ⟨hv1, hv2⟩ ↦ ?_⟩,
        fun u v huv ↦ ?_⟩
      · rcases he with rfl | rfl <;> simp
      · rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact hne rfl
        · rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv2 with h | h <;> simp at h
        · rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv2 with h | h <;> simp at h
        · exact hne rfl
      · rw [prefixGraph_zero]
        have hne : u ≠ v := by
          rcases huv with h | h <;>
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have hed : (⊥ : SimpleGraph (Fin 4)).edist u v = ⊤ :=
          SimpleGraph.edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ by
            cases p with
            | nil => exact hne rfl
            | cons hadj _ => exact hadj
        rw [hed]; exact WithTop.coe_lt_top t
    · refine ⟨isEdgeMatching_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v ⟨hv1, hv2⟩ ↦ ?_⟩,
        fun u v huv ↦ ?_⟩
      · rcases he with rfl | rfl <;> simp
      · rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact hne rfl
        · rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv2 with h | h <;> simp at h
        · rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv2 with h | h <;> simp at h
        · exact hne rfl
      · -- In prefixGraph seq 1 = E₁, {0, 1} and {2, 3} are disconnected components!
        have hcomp : ∀ a b : Fin 4, (prefixGraph seq 1).Adj a b → (a.1 < 2 ↔ b.1 < 2) := by
          intro a b hab
          rw [prefixGraph_adj_iff] at hab
          obtain ⟨⟨j, hj⟩, _⟩ := hab
          have hj0 : j.1 = 0 := by have := j.2; dsimp [seq] at this; omega
          have hm : s(a, b) ∈ E₁ := by
            have hget : seq.get ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩ = E₁ := by
              simp [seq, hj0]
            rwa [hget] at hj
          rcases hm with h | h <;>
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have hwalk_pres : ∀ {a b : Fin 4}, (prefixGraph seq 1).Walk a b →
            (a.1 < 2 ↔ b.1 < 2) := by
          intro a b p
          induction p with
          | nil => rfl
          | cons hab _ ih => exact (hcomp _ _ hab).trans ih
        have hnot_reach : ¬ (prefixGraph seq 1).Reachable u v := fun ⟨p⟩ ↦ by
          have hiff := hwalk_pres p
          rcases huv with h | h <;>
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hiff
        change (t : ℕ∞) < (prefixGraph seq 1).edist u v
        rw [SimpleGraph.edist_eq_top_of_not_reachable hnot_reach]
        exact WithTop.coe_lt_top t
  have hunion : unionGraph seq = G := by
    ext u v
    rw [unionGraph_adj_iff]
    constructor
    · rintro ⟨⟨j, hj⟩, _⟩
      fin_cases j
      · rcases hj with h | h <;>
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [G]
      · rcases hj with h | h <;>
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [G]
    · intro huv
      refine ⟨?_, G.ne_of_adj huv⟩
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨0, by decide⟩, Or.inl rfl⟩
      · exact ⟨⟨0, by decide⟩, Or.inl Sym2.eq_swap⟩
      · exact ⟨⟨1, by decide⟩, Or.inl rfl⟩
      · exact ⟨⟨1, by decide⟩, Or.inl Sym2.eq_swap⟩
      · exact ⟨⟨0, by decide⟩, Or.inr rfl⟩
      · exact ⟨⟨0, by decide⟩, Or.inr Sym2.eq_swap⟩
      · exact ⟨⟨1, by decide⟩, Or.inr rfl⟩
      · exact ⟨⟨1, by decide⟩, Or.inr Sym2.eq_swap⟩
  have h01 : G.Adj 0 1 := by simp [G]
  have h12 : G.Adj 1 2 := by simp [G]
  have h23 : G.Adj 2 3 := by simp [G]
  have h30 : G.Adj 3 0 := by simp [G]
  let c : G.Walk 0 0 := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  have hc_cycle : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by simp [c]⟩, by simp [c], by simp [c]⟩
  refine ⟨G, isParallelGreedyOutput_iff.mpr
    ⟨le_rfl, isPGGraph_iff.mpr ⟨seq, hseq, hunion⟩, fun e he hunsp ↦ ?_⟩, c, hc_cycle, rfl⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [isUnspannedEdge_mk_iff] at hunsp
    have hed : G.edist u v ≤ 1 := SimpleGraph.edist_le (SimpleGraph.Walk.cons hunsp.1 .nil)
    have h1 : (1 : ℕ∞) ≤ (t : ℕ∞) := by exact_mod_cast ht
    exact not_lt_of_ge (hed.trans h1) hunsp.2

/-! ### 3. Unconditional Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate proper-spanner witness for Theorem 1 (`parallel_greedy_spanner_sparse`):
on `K_4` (`⊤ : SimpleGraph (Fin 4)`) with `t = 2`, the star `K_{1,3}` centered at `0` is a valid
Parallel Greedy output (`H ≠ ⊥`, `H ≠ ⊤`, `|E(H)| = 3`). -/
theorem parallel_greedy_proper_spanner_witness :
    ∃ H : SimpleGraph (Fin 4),
      IsParallelGreedyOutput (⊤ : SimpleGraph (Fin 4)) 2 H ∧
      H ≠ ⊥ ∧ H ≠ ⊤ ∧ H.edgeSet.ncard = 3 := by
  let H : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [right; left] <;> exact ⟨h1, h2⟩⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩ }
  let seq : List (Set (Sym2 (Fin 4))) := [{s(0, 1)}, {s(0, 2)}, {s(0, 3)}]
  have hseq : IsPGSequence 2 seq := by
    rw [isPGSequence_iff]
    intro i
    fin_cases i
    · refine ⟨isEdgeMatching_iff.mpr ⟨fun e he ↦ by rcases he with rfl; decide,
        fun e₁ he₁ e₂ he₂ hne ↦ by rcases he₁ with rfl; rcases he₂ with rfl; exact absurd rfl hne⟩,
        fun u v huv ↦ ?_⟩
      have hne : u ≠ v := by rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      rw [prefixGraph_zero, SimpleGraph.edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ by
        cases p with | nil => exact hne rfl | cons h _ => exact h]
      exact WithTop.coe_lt_top 2
    · refine ⟨isEdgeMatching_iff.mpr ⟨fun e he ↦ by rcases he with rfl; decide,
        fun e₁ he₁ e₂ he₂ hne ↦ by rcases he₁ with rfl; rcases he₂ with rfl; exact absurd rfl hne⟩,
        fun u v huv ↦ ?_⟩
      have hnot : ¬ (prefixGraph seq 1).Reachable u v := fun ⟨p⟩ ↦ by
        have hiso : ∀ w : Fin 4, ¬ (prefixGraph seq 1).Adj 2 w := fun w hw ↦ by
          rw [prefixGraph_adj_iff] at hw
          obtain ⟨⟨j, hj⟩, _⟩ := hw
          have hj0 : j.1 = 0 := by have := j.2; dsimp [seq] at this; omega
          have hm : s(2, w) ∈ ({s(0, 1)} : Set (Sym2 (Fin 4))) := by
            have hget : seq.get ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩ = {s(0, 1)} := by
              simp [seq, hj0]
            rwa [hget] at hj
          rcases Sym2.eq_iff.mp hm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
        rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hrev : p.reverse with
          | cons hadj _ => exact hiso _ hadj
        · cases p with
          | cons hadj _ => exact hiso _ hadj
      rw [SimpleGraph.edist_eq_top_of_not_reachable hnot]
      exact WithTop.coe_lt_top 2
    · refine ⟨isEdgeMatching_iff.mpr ⟨fun e he ↦ by rcases he with rfl; decide,
        fun e₁ he₁ e₂ he₂ hne ↦ by rcases he₁ with rfl; rcases he₂ with rfl; exact absurd rfl hne⟩,
        fun u v huv ↦ ?_⟩
      have hnot : ¬ (prefixGraph seq 2).Reachable u v := fun ⟨p⟩ ↦ by
        have hiso : ∀ w : Fin 4, ¬ (prefixGraph seq 2).Adj 3 w := fun w hw ↦ by
          rw [prefixGraph_adj_iff] at hw
          obtain ⟨⟨j, hj⟩, _⟩ := hw
          have hj2 : j.1 = 0 ∨ j.1 = 1 := by have := j.2; dsimp [seq] at this; omega
          rcases hj2 with hj0 | hj1
          · have hm : s(3, w) ∈ ({s(0, 1)} : Set (Sym2 (Fin 4))) := by
              have hget : seq.get ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩ = {s(0, 1)} := by
                simp [seq, hj0]
              rwa [hget] at hj
            rcases Sym2.eq_iff.mp hm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
          · have hm : s(3, w) ∈ ({s(0, 2)} : Set (Sym2 (Fin 4))) := by
              have hget : seq.get ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩ = {s(0, 2)} := by
                simp [seq, hj1]
              rwa [hget] at hj
            rcases Sym2.eq_iff.mp hm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
        rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hrev : p.reverse with
          | cons hadj _ => exact hiso _ hadj
        · cases p with
          | cons hadj _ => exact hiso _ hadj
      rw [SimpleGraph.edist_eq_top_of_not_reachable hnot]
      exact WithTop.coe_lt_top 2
  have hunion : unionGraph seq = H := by
    ext u v
    rw [unionGraph_adj_iff]
    constructor
    · rintro ⟨⟨j, hj⟩, _⟩
      fin_cases j
      · rcases Sym2.eq_iff.mp hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [H]
      · rcases Sym2.eq_iff.mp hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [H]
      · rcases Sym2.eq_iff.mp hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [H]
    · intro huv
      refine ⟨?_, H.ne_of_adj huv⟩
      rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
      · fin_cases v
        · exact absurd rfl hv
        · exact ⟨⟨0, by decide⟩, rfl⟩
        · exact ⟨⟨1, by decide⟩, rfl⟩
        · exact ⟨⟨2, by decide⟩, rfl⟩
      · fin_cases u
        · exact absurd rfl hu
        · exact ⟨⟨0, by decide⟩, Sym2.eq_swap⟩
        · exact ⟨⟨1, by decide⟩, Sym2.eq_swap⟩
        · exact ⟨⟨2, by decide⟩, Sym2.eq_swap⟩
  have hno_unsp : ∀ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet,
      ¬ IsUnspannedEdge (⊤ : SimpleGraph (Fin 4)) H 2 e := by
    intro e _ hunsp
    induction e using Sym2.ind with
    | _ u v =>
      rw [isUnspannedEdge_mk_iff] at hunsp
      have hed : H.edist u v ≤ 2 := by
        by_cases hu : u = 0
        · subst hu
          exact (SimpleGraph.edist_le
            (SimpleGraph.Walk.cons (G := H) (Or.inl ⟨rfl, hunsp.1.symm⟩) .nil)).trans (by norm_num)
        · by_cases hv : v = 0
          · subst hv
            exact (SimpleGraph.edist_le
              (SimpleGraph.Walk.cons (G := H) (Or.inr ⟨rfl, hu⟩) .nil)).trans (by norm_num)
          · exact SimpleGraph.edist_le
              (SimpleGraph.Walk.cons (G := H) (Or.inr ⟨rfl, hu⟩)
                (SimpleGraph.Walk.cons (G := H) (Or.inl ⟨rfl, hv⟩) .nil))
      exact not_lt_of_ge hed hunsp.2
  have hne_bot : H ≠ ⊥ := fun h ↦ by
    have : H.Adj 0 1 := Or.inl ⟨rfl, by decide⟩
    rw [h] at this; exact this
  have hne_top : H ≠ ⊤ := fun h ↦ by
    have : (⊤ : SimpleGraph (Fin 4)).Adj 1 2 := by decide
    rw [← h] at this
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  have hcard : H.edgeSet.ncard = 3 := by
    have hset : H.edgeSet = {s(0, 1), s(0, 2), s(0, 3)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro huv
          rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
          · fin_cases v
            · exact absurd rfl hv
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · fin_cases u
            · exact absurd rfl hu
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr Sym2.eq_swap)
        · rintro (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [H]
    rw [hset]
    have h1 : s((0 : Fin 4), 1) ∉ ({s(0, 2), s(0, 3)} : Set (Sym2 (Fin 4))) := by
      rintro (h | h) <;> (rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> simp at h')
    have h2 : s((0 : Fin 4), 2) ∉ ({s(0, 3)} : Set (Sym2 (Fin 4))) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> simp at h'
    rw [Set.ncard_insert_of_notMem h1 (Set.toFinite _),
      Set.ncard_insert_of_notMem h2 (Set.toFinite _), Set.ncard_singleton]
  exact ⟨H, isParallelGreedyOutput_iff.mpr
    ⟨le_top, isPGGraph_iff.mpr ⟨seq, hseq, hunion⟩, hno_unsp⟩, hne_bot, hne_top, hcard⟩

/-- Joint-hypothesis non-vacuity witness for Lemma 1 (`\label{lem: linked ED}`,
`exists_highMinDeg_routable_subgraph`): on the complete graph `K_{2^200}` at `t = 200000`, every
vertex satisfies `deg(v) ≥ δ`, so all hypotheses of Lemma 1 are simultaneously inhabited. -/
theorem routable_subgraph_nonvacuity_witness :
    let V := Fin (2 ^ 200)
    let H : SimpleGraph V := ⊤
    let t : ℕ := 200000
    let n : ℝ := (Fintype.card V : ℝ)
    let φ : ℝ := 1 / (2 * (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n)
    let δ : ℝ := 4 * flowRoutingConst * (t : ℝ) * Real.log n / φ ^ 2
    2 ≤ Fintype.card V ∧ 2 ≤ t ∧ ∀ v : V, δ ≤ ((H.neighborSet v).ncard : ℝ) := by
  intro V H t n φ δ
  have hcard : Fintype.card V = 2 ^ 200 := Fintype.card_fin _
  refine ⟨by rw [hcard]; norm_num, by decide, fun v ↦ ?_⟩
  have hdeg : (H.neighborSet v).ncard = 2 ^ 200 - 1 := by
    have hset : H.neighborSet v = (Finset.univ.erase v : Set V) := by
      ext w; simp [H, ne_comm]
    rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      hcard]
  have hn_eq : n = (2 : ℝ) ^ (200 : ℕ) := by dsimp only [n]; rw [hcard]; norm_cast
  have hdeg_r : ((H.neighborSet v).ncard : ℝ) = (2 : ℝ) ^ (200 : ℕ) - 1 := by
    rw [hdeg, Nat.cast_sub (by norm_num : 1 ≤ 2 ^ 200)]; norm_cast
  rw [hdeg_r]
  have hlogn_le : Real.log n ≤ 200 := by
    rw [hn_eq, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    push_cast
    linarith
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by rw [hn_eq]; norm_num)
  have hrpow : n ^ (expanderDecompConst / (t : ℝ)) = (2 : ℝ) ^ (40 : ℕ) := by
    rw [hn_eq, expanderDecompConst_eq]
    have hexp : (40000 : ℝ) / ((200000 : ℕ) : ℝ) = 1 / 5 := by norm_num
    rw [hexp, ← Real.rpow_natCast (2 : ℝ) 200, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hδ_eq : δ = 1600 * (t : ℝ) ^ 3 * (Real.log n) ^ 3 *
      (n ^ (expanderDecompConst / (t : ℝ))) ^ 2 := by
    dsimp only [δ, φ]
    rw [flowRoutingConst_eq]
    have ht_ne : (t : ℝ) ≠ 0 := by dsimp only [t]; norm_num
    have hn_ne : n ^ (expanderDecompConst / (t : ℝ)) ≠ 0 := by rw [hrpow]; positivity
    have hlog_ne : Real.log n ≠ 0 := by
      rw [hn_eq]; exact (Real.log_pos (by norm_num)).ne'
    field_simp [ht_ne, hn_ne, hlog_ne]
    ring
  rw [hδ_eq, hrpow]
  have hlog3 : (Real.log n) ^ 3 ≤ (200 : ℝ) ^ 3 := pow_le_pow_left₀ hlogn_nn hlogn_le 3
  have hfac : 0 ≤ 1600 * (t : ℝ) ^ 3 * ((2 : ℝ) ^ (40 : ℕ)) ^ 2 := by positivity
  have h1 : 1600 * (t : ℝ) ^ 3 * (Real.log n) ^ 3 * ((2 : ℝ) ^ (40 : ℕ)) ^ 2 ≤
      1600 * (t : ℝ) ^ 3 * (200 : ℝ) ^ 3 * ((2 : ℝ) ^ (40 : ℕ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlog3 hfac
    linarith
  have h2 : 1600 * ((200000 : ℕ) : ℝ) ^ 3 * (200 : ℝ) ^ 3 * ((2 : ℝ) ^ (40 : ℕ)) ^ 2 ≤
      (2 : ℝ) ^ (200 : ℕ) - 1 := by norm_num
  dsimp only [t] at h1
  linarith

/-- Non-vacuity witness for the positive side of Theorem 2 (`routing_characterization`):
`K_3` (`⊤ : SimpleGraph (Fin 3)`) is a `(1, 2)`-length `(1 / 12)`-expander under unit lengths. -/
theorem length_expander_nonvacuity_witness :
    IsLengthExpander (⊤ : SimpleGraph (Fin 3)) unitLen 1 2 (1 / 12) := by
  classical
  rw [isLengthExpander_iff, isCapLengthExpander_iff_mul]
  intro C D hD_cap hD_len
  by_cases hsep : sepDemand (⊤ : SimpleGraph (Fin 3)) unitLen (1 * 2) C D = 0
  · rw [hsep, mul_zero]; exact C.size_nonneg
  · -- Some pair (u, v) is separated with D u v > 0; then u ≠ v and C.val s(u, v) > 1/2.
    have hsep_pos : 0 < sepDemand (⊤ : SimpleGraph (Fin 3)) unitLen (1 * 2) C D :=
      lt_of_le_of_ne (sepDemand_nonneg _ _ _ _ _) (Ne.symm hsep)
    rw [sepDemand_eq_sum] at hsep_pos
    have hex : ∃ u v : Fin 3,
        ENNReal.ofReal ((1 * 2 : ℕ) : ℝ) <
          cutDist (⊤ : SimpleGraph (Fin 3)) unitLen (1 * 2) C u v ∧ 0 < D.val u v := by
      by_contra hall
      push Not at hall
      have h0 : (∑ u : Fin 3, ∑ v : Fin 3,
          if ENNReal.ofReal ((1 * 2 : ℕ) : ℝ) <
              cutDist (⊤ : SimpleGraph (Fin 3)) unitLen (1 * 2) C u v then
            D.val u v else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with hgt
        · exact le_antisymm (hall u v hgt) (D.nonneg u v)
        · rfl
      linarith
    obtain ⟨u, v, hgt, _⟩ := hex
    have hne : u ≠ v := by
      rintro rfl
      rw [cutDist_self] at hgt
      exact not_lt_of_ge bot_le hgt
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj u v := hne
    rw [ofReal_lt_cutDist_iff_applyCutLen (fun _ _ ↦ by simp) (by omega)] at hgt
    have hcd_le : wdist (⊤ : SimpleGraph (Fin 3)) (applyCutLen unitLen C) u v ≤
        ENNReal.ofReal (1 + (1 * 2 : ℕ) * C.val s(u, v)) := by
      have h1 := wdist_le_walkLen (applyCutLen unitLen C) (SimpleGraph.Walk.cons hadj .nil)
      simpa [walkLen_cons, applyCutLen_eq, unitLen_apply] using h1
    have hlt_real : ((1 * 2 : ℕ) : ℝ) < 1 + (1 * 2 : ℕ) * C.val s(u, v) := by
      have hlt_enn := lt_of_lt_of_le hgt hcd_le
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity [C.val_nonneg s(u, v)])).mp hlt_enn
    have hC_ge : (1 / 2 : ℝ) ≤ C.size := by
      rw [MovingCut.size_eq_sum]
      have hle := Finset.single_le_sum (f := fun e ↦ C.val e) (fun e _ ↦ C.val_nonneg e)
        ((⊤ : SimpleGraph (Fin 3)).mem_edgeFinset.mpr
          (show s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet from hadj))
      norm_num at hlt_real
      linarith
    have hsep_le6 : sepDemand (⊤ : SimpleGraph (Fin 3)) unitLen (1 * 2) C D ≤ 6 := by
      rw [sepDemand_eq_sum]
      calc (∑ u : Fin 3, ∑ v : Fin 3,
              if ENNReal.ofReal ((1 * 2 : ℕ) : ℝ) <
                  cutDist (⊤ : SimpleGraph (Fin 3)) unitLen (1 * 2) C u v then D.val u v else 0)
          ≤ ∑ u : Fin 3, ∑ v : Fin 3, D.val u v :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
              split_ifs <;> [exact le_rfl; exact D.nonneg u v]
        _ = ∑ u : Fin 3, D.outLoad u :=
            Finset.sum_congr rfl fun u _ ↦ (Demand.outLoad_eq_sum D u).symm
        _ ≤ ∑ u : Fin 3, (((⊤ : SimpleGraph (Fin 3)).neighborSet u).ncard : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ ((Demand.isCapBounded_iff.mp hD_cap) u).2
        _ ≤ ∑ _u : Fin 3, (2 : ℝ) := Finset.sum_le_sum fun u _ ↦ by
            have hdeg : ((⊤ : SimpleGraph (Fin 3)).neighborSet u).ncard ≤ 2 := by
              rw [ncard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
              have hsub : (⊤ : SimpleGraph (Fin 3)).neighborFinset u ⊆ Finset.univ.erase u :=
                fun w hw ↦ Finset.mem_erase.mpr
                  ⟨(((⊤ : SimpleGraph (Fin 3)).mem_neighborFinset u w).mp hw).symm,
                    Finset.mem_univ _⟩
              exact (Finset.card_le_card hsub).trans (by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin])
            exact_mod_cast hdeg
        _ = 6 := by norm_num
    linarith

/-- Non-vacuity witness for the negative side of Theorem 2 (`routing_characterization`):
`K_2` (`⊤ : SimpleGraph (Fin 2)`) is NOT a `(1, 2)`-length `(3 / 4)`-expander under unit lengths. -/
theorem non_length_expander_nonvacuity_witness :
    ¬ IsLengthExpander (⊤ : SimpleGraph (Fin 2)) unitLen 1 2 (3 / 4) := by
  classical
  rw [isLengthExpander_iff, isCapLengthExpander_iff_mul]
  intro hexp
  let S : Finset (Sym2 (Fin 2)) := {s(0, 1)}
  have hS_sub : (S : Set (Sym2 (Fin 2))) ⊆ (⊤ : SimpleGraph (Fin 2)).edgeSet := fun e he ↦ by
    have heq : e = s(0, 1) := by simpa [S] using he
    rw [heq]; decide
  let C : MovingCut (⊤ : SimpleGraph (Fin 2)) (1 * 2) :=
    MovingCut.ofPureSet (⊤ : SimpleGraph (Fin 2)) (1 * 2) (S : Set (Sym2 (Fin 2))) hS_sub
  have hC_pure : C.IsPure := MovingCut.isPure_ofPureSet _ _ _ hS_sub
  have hC_supp : C.support = (S : Set (Sym2 (Fin 2))) :=
    MovingCut.support_ofPureSet (by omega) _ hS_sub
  have hC_size : C.size = 1 := by
    rw [MovingCut.size_ofPureSet (by omega) S hS_sub]
    simp [S]
  let D : Demand (Fin 2) :=
    { val := fun u v ↦ if u ≠ v then 1 else 0
      nonneg := fun _ _ ↦ by split_ifs <;> norm_num }
  have hD_cap : D.IsUnit (⊤ : SimpleGraph (Fin 2)) := by
    rw [Demand.isUnit_iff, Demand.isCapBounded_iff]
    intro v
    have hdeg : ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard = 1 := by
      rw [ncard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      fin_cases v <;> decide
    rw [hdeg, Nat.cast_one, Demand.inLoad_eq_sum, Demand.outLoad_eq_sum]
    fin_cases v <;> simp [D, Fin.sum_univ_two]
  have hD_len : D.IsHLength (⊤ : SimpleGraph (Fin 2)) unitLen ((1 : ℕ) : ℝ) := by
    rw [Demand.isHLength_iff]
    intro u v hpos
    dsimp only [D] at hpos
    split_ifs at hpos with hne
    · simpa using wdist_le_walkLen (G := (⊤ : SimpleGraph (Fin 2))) unitLen
        (SimpleGraph.Walk.cons hne .nil)
    · linarith
  have hsep : sepDemand (⊤ : SimpleGraph (Fin 2)) unitLen (1 * 2) C D = 2 := by
    rw [sepDemand_eq_sum]
    have hcut_top : ∀ u v : Fin 2, u ≠ v →
        cutDist (⊤ : SimpleGraph (Fin 2)) unitLen (1 * 2) C u v = ⊤ := by
      intro u v hne
      rw [cutDist_of_isPure unitLen hC_pure, hC_supp]
      by_contra hnt
      obtain ⟨p⟩ := (wdist_lt_top_iff_reachable unitLen).mp (lt_top_iff_ne_top.mpr hnt)
      cases p with
      | nil => exact hne rfl
      | @cons _ w _ hadj _ =>
        rw [SimpleGraph.deleteEdges_adj] at hadj
        have hm : s(u, w) ∈ (S : Set (Sym2 (Fin 2))) := by
          have hne_uw : u ≠ w := hadj.1
          fin_cases u <;> fin_cases w <;> simp_all [S, Sym2.eq_swap]
        exact hadj.2 hm
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    have h01 : ENNReal.ofReal ((1 * 2 : ℕ) : ℝ) <
        cutDist (⊤ : SimpleGraph (Fin 2)) unitLen (1 * 2) C 0 1 := by
      rw [hcut_top 0 1 (by decide)]; exact ENNReal.ofReal_lt_top
    have h10 : ENNReal.ofReal ((1 * 2 : ℕ) : ℝ) <
        cutDist (⊤ : SimpleGraph (Fin 2)) unitLen (1 * 2) C 1 0 := by
      rw [hcut_top 1 0 (by decide)]; exact ENNReal.ofReal_lt_top
    have h00 : ¬ ENNReal.ofReal ((1 * 2 : ℕ) : ℝ) <
        cutDist (⊤ : SimpleGraph (Fin 2)) unitLen (1 * 2) C 0 0 := by
      rw [cutDist_self]; exact not_lt_of_ge bot_le
    have h11 : ¬ ENNReal.ofReal ((1 * 2 : ℕ) : ℝ) <
        cutDist (⊤ : SimpleGraph (Fin 2)) unitLen (1 * 2) C 1 1 := by
      rw [cutDist_self]; exact not_lt_of_ge bot_le
    simp only [h01, h10, h00, h11, ↓reduceIte, D]
    norm_num
  have hmul := hexp C D (Demand.isUnit_iff.mp hD_cap) hD_len
  rw [hsep, hC_size] at hmul
  linarith

/-- Non-vacuity witness for repaired Theorem 3 (`exists_linked_expander_decomposition`):
on `K_4` (`⊤ : SimpleGraph (Fin 4)`) with `h = 1, s = 100, φ = 1 / 1000000, ℓ = 1`, all
hypotheses hold simultaneously and produce a pure `1`-linked `(1, 100)`-length expander
decomposition. -/
theorem linked_expander_decomp_nonvacuity_witness :
    ∃ C : MovingCut (⊤ : SimpleGraph (Fin 4)) (1 * 100),
      IsPureLinkedExpanderDecomp (⊤ : SimpleGraph (Fin 4)) unitLen 1 100
        (1 / 1000000) 1
        (32 * ((1 * 100 : ℕ) : ℝ) * (Fintype.card (Fin 4) : ℝ) ^ ((32 : ℝ) / (100 : ℝ)) *
          Real.log (Fintype.card (Fin 4) : ℝ)) C := by
  refine exists_linked_expander_decomposition (⊤ : SimpleGraph (Fin 4)) (len := unitLen)
    (fun _ _ ↦ by simp) (by rw [Fintype.card_fin]; norm_num) (h := 1) (s := 100) le_rfl (by omega)
    (φ := 1 / 1000000) (ℓ := 1) (by norm_num) (by norm_num) ?_
  rw [Fintype.card_fin]
  have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlog4_le : Real.log (4 : ℝ) ≤ 4 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hpow4 : (4 : ℝ) ^ ((32 : ℝ) / (100 : ℝ)) ≤ 4 := by
    calc (4 : ℝ) ^ ((32 : ℝ) / (100 : ℝ))
        ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := Real.rpow_one 4
  rw [le_div_iff₀ (by positivity)]
  have h1 : (64 : ℝ) * ((1 * 100 : ℕ) : ℝ) * (4 : ℝ) ^ ((32 : ℝ) / (100 : ℝ)) *
      (1 / 1000000) * Real.log (4 : ℝ) ≤
      64 * 100 * 4 * (1 / 1000000) * 4 := by
    have ha : (4 : ℝ) ^ ((32 : ℝ) / (100 : ℝ)) * Real.log (4 : ℝ) ≤ 4 * 4 :=
      mul_le_mul hpow4 hlog4_le hlog4_pos.le (by norm_num)
    push_cast
    linarith
  linarith

end Papers.arxiv_2304_08892
