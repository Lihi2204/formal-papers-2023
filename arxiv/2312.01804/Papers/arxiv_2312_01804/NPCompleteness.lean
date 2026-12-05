module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2312_01804.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# NP-Completeness for `k ≥ 3` Agents (Theorem 5)

This module formalizes **Theorem 5 (`th:3agents`)** of arXiv:2312.01804: for every fixed `k ≥ 3`,
`CG Min-Max Dissatisfaction` is NP-complete, even when restricted to preference graphs having no
directed path of length two and maximum in-degree at most 2.

The proof reduces `k`-Colorability (`Cslib.Complexity.KColoring k`) to `MinMaxRestricted k` by
subdividing every undirected edge `{u, v}` of `H` with a new vertex `w_e` and arcs `(u, w_e)`,
`(v, w_e)`, taking `k` disjoint copies `kG`, and setting the threshold to
`totdiss = k|V(G)| - ∑_{v ∈ V(G)} |succ[v]| = (k - 1)|V(H)| + (k - 3)|E(H)|`.

## Main definitions

* `Papers.arxiv_2312_01804.canonicalEdges`: sorted duplicate-free edge list on `Fin |V(H)|`.
* `Papers.arxiv_2312_01804.kColoringToDigraph`: the subdivided-oriented `k`-copy DAG `kG`.
* `Papers.arxiv_2312_01804.kColoringToMinMax`: polynomial-time many-one reduction from
  `KColoring k` to `MinMaxRestricted k`.

## Main results

* `Papers.arxiv_2312_01804.kColoringToMinMax_mem_iff`: exact equivalence of `k`-colorability
  and membership in `MinMaxRestricted k` (and `MinMaxFixedK k`, `MinMaxProblem`).
* `Papers.arxiv_2312_01804.minMaxRestricted_npComplete`: **Theorem 5 (`th:3agents`)** —
  `NPComplete encMinMax (MinMaxRestricted k)` for every `k ≥ 3`.
* `Papers.arxiv_2312_01804.minMaxFixedK_npComplete`: `NPComplete encMinMax (MinMaxFixedK k)`
  for every `k ≥ 3`.
* `Papers.arxiv_2312_01804.minMaxProblem_npComplete`: `NPComplete encMinMax MinMaxProblem`.
-/

public section

namespace Papers.arxiv_2312_01804

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reduction Construction -/

/-- Canonical duplicate-free list of ordered index pairs `(i, j)` with `i < j < |V(H)|`
representing the undirected edges of `H : Cslib.Complexity.Graph` on `H.distinctVertices`. -/
def canonicalEdges (H : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let V := H.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      decide (i < j) && H.adjBool (V.getD i 0) (V.getD j 0)).map fun j => (i, j)

/-- The `k`-copy subdivided-oriented digraph `kG` associated to `H : Cslib.Complexity.Graph`.
Each copy `c ∈ {0, ..., k - 1}` has `N = n + m` vertices: `c * N + i` for original vertex `i < n`
and `c * N + n + e` for subdivided edge `e < m`, with arcs `(c * N + i, c * N + n + e)` and
`(c * N + j, c * N + n + e)` for the `e`-th edge `(i, j)`. -/
def kColoringToDigraph (k : ℕ) (H : Cslib.Complexity.Graph) : DigraphRep :=
  let n := H.distinctVertices.length
  let E := canonicalEdges H
  let m := E.length
  let N := n + m
  let arcs := (List.range k).flatMap fun c =>
    (List.range m).flatMap fun e =>
      let p := E.getD e (0, 0)
      [(c * N + p.1, c * N + n + e), (c * N + p.2, c * N + n + e)]
  { numVertices := k * N, arcs := arcs }

/-- The polynomial-time many-one reduction from `KColoring k` to `MinMaxRestricted k`. -/
def kColoringToMinMax (k : ℕ) (H : Cslib.Complexity.Graph) : MinMaxInstance :=
  let n := H.distinctVertices.length
  let m := (canonicalEdges H).length
  { graph := kColoringToDigraph k H
    numAgents := k
    threshold := (k - 1) * n + (k - 3) * m }

/-! ### Arithmetic and Structural Helpers -/

private theorem mul_add_div_eq {c N r : ℕ} (hr : r < N) : (c * N + r) / N = c := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem mul_add_mod_eq {c N r : ℕ} (hr : r < N) : (c * N + r) % N = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem mul_add_lt_mul {c k N r : ℕ} (hc : c < k) (hr : r < N) : c * N + r < k * N := by
  calc c * N + r < c * N + N := Nat.add_lt_add_left hr _
    _ = (c + 1) * N := by ring
    _ ≤ k * N := Nat.mul_le_mul_right N hc

private theorem pos_of_lt_mul {a k N : ℕ} (h : a < k * N) : 0 < N := by
  by_contra h0
  have hN0 : N = 0 := by omega
  rw [hN0, Nat.mul_zero] at h
  exact Nat.not_lt_zero a h

private theorem div_mul_add_mod (x N : ℕ) : (x / N) * N + x % N = x := by
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem copy0_lt {k : ℕ} (hk : 0 < k) (H : Cslib.Complexity.Graph) {r : ℕ}
    (hr : r < H.distinctVertices.length + (canonicalEdges H).length) :
    r < (kColoringToDigraph k H).numVertices := by
  have h := mul_add_lt_mul (c := 0) hk hr
  simp only [Nat.zero_mul, Nat.zero_add] at h
  exact h

private theorem mod_add_cancel {a b c k : ℕ} (hb : b < k) (hc : c < k)
    (h : (a + b) % k = (a + c) % k) : b = c := by
  have h1 : (a % k + b) % k = (a % k + c) % k := by
    simpa [Nat.add_mod, Nat.mod_mod] using h
  have ha : a % k < k := Nat.mod_lt a (by omega)
  have heq : ∀ x < k, (a % k + x) % k = if a % k + x < k then a % k + x else a % k + x - k :=
    fun x hx => by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [heq b hb, heq c hc] at h1
  split_ifs at h1 <;> omega

private theorem mem_canonicalEdges_iff (H : Cslib.Complexity.Graph) (i j : ℕ) :
    (i, j) ∈ canonicalEdges H ↔
      i < j ∧ j < H.distinctVertices.length ∧
      H.toSimpleGraph.Adj (H.distinctVertices.getD i 0) (H.distinctVertices.getD j 0) := by
  simp only [canonicalEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, Cslib.Complexity.Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨i', hi', j', ⟨hj', hij, hadj⟩, rfl, rfl⟩
    exact ⟨hij, hj', hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨i, Nat.lt_trans hij hj, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

private theorem canonicalEdges_getD_spec (H : Cslib.Complexity.Graph) {e : ℕ}
    (he : e < (canonicalEdges H).length) :
    let p := (canonicalEdges H).getD e (0, 0)
    p.1 < p.2 ∧ p.2 < H.distinctVertices.length ∧
      H.toSimpleGraph.Adj (H.distinctVertices.getD p.1 0) (H.distinctVertices.getD p.2 0) := by
  have hmem : (canonicalEdges H).getD e (0, 0) ∈ canonicalEdges H := by
    rw [List.getD_eq_getElem _ _ he]
    exact List.getElem_mem he
  exact (mem_canonicalEdges_iff H _ _).mp hmem

private theorem adj_kColoringToDigraph_iff (k : ℕ) (H : Cslib.Complexity.Graph)
    (u w : Fin (kColoringToDigraph k H).numVertices) :
    (kColoringToDigraph k H).toDigraph.Adj u w ↔
      ∃ c < k, ∃ e < (canonicalEdges H).length,
        w.val = c * (H.distinctVertices.length + (canonicalEdges H).length) +
            H.distinctVertices.length + e ∧
          (u.val = c * (H.distinctVertices.length + (canonicalEdges H).length) +
              ((canonicalEdges H).getD e (0, 0)).1 ∨
           u.val = c * (H.distinctVertices.length + (canonicalEdges H).length) +
              ((canonicalEdges H).getD e (0, 0)).2) := by
  rw [← DigraphRep.adjBool_fin_eq_true_iff, DigraphRep.adjBool_eq_true_iff]
  simp only [kColoringToDigraph, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, e, he, h | h⟩
    · exact ⟨c, hc, e, he, h.2, Or.inl h.1⟩
    · exact ⟨c, hc, e, he, h.2, Or.inr h.1⟩
  · rintro ⟨c, hc, e, he, hw, hu | hu⟩
    · exact ⟨c, hc, e, he, Or.inl ⟨hu, hw⟩⟩
    · exact ⟨c, hc, e, he, Or.inr ⟨hu, hw⟩⟩

private theorem adj_mod_lt_and_ge (k : ℕ) (H : Cslib.Complexity.Graph)
    {u w : Fin (kColoringToDigraph k H).numVertices}
    (h : (kColoringToDigraph k H).toDigraph.Adj u w) :
    u.val / (H.distinctVertices.length + (canonicalEdges H).length) =
      w.val / (H.distinctVertices.length + (canonicalEdges H).length) ∧
    u.val % (H.distinctVertices.length + (canonicalEdges H).length) <
      H.distinctVertices.length ∧
    H.distinctVertices.length ≤
      w.val % (H.distinctVertices.length + (canonicalEdges H).length) := by
  obtain ⟨c, _, e, he, hw, hu | hu⟩ := (adj_kColoringToDigraph_iff k H u w).mp h
  · have hp := canonicalEdges_getD_spec H he
    have hw_div : w.val / (H.distinctVertices.length + (canonicalEdges H).length) = c := by
      rw [hw, Nat.add_assoc]; exact mul_add_div_eq (by omega)
    have hw_mod : w.val % (H.distinctVertices.length + (canonicalEdges H).length) =
        H.distinctVertices.length + e := by
      rw [hw, Nat.add_assoc]; exact mul_add_mod_eq (by omega)
    have hu_div : u.val / (H.distinctVertices.length + (canonicalEdges H).length) = c := by
      rw [hu]; exact mul_add_div_eq (by omega)
    have hu_mod : u.val % (H.distinctVertices.length + (canonicalEdges H).length) =
        ((canonicalEdges H).getD e (0, 0)).1 := by
      rw [hu]; exact mul_add_mod_eq (by omega)
    omega
  · have hp := canonicalEdges_getD_spec H he
    have hw_div : w.val / (H.distinctVertices.length + (canonicalEdges H).length) = c := by
      rw [hw, Nat.add_assoc]; exact mul_add_div_eq (by omega)
    have hw_mod : w.val % (H.distinctVertices.length + (canonicalEdges H).length) =
        H.distinctVertices.length + e := by
      rw [hw, Nat.add_assoc]; exact mul_add_mod_eq (by omega)
    have hu_div : u.val / (H.distinctVertices.length + (canonicalEdges H).length) = c := by
      rw [hu]; exact mul_add_div_eq (by omega)
    have hu_mod : u.val % (H.distinctVertices.length + (canonicalEdges H).length) =
        ((canonicalEdges H).getD e (0, 0)).2 := by
      rw [hu]; exact mul_add_mod_eq (by omega)
    omega

/-- The constructed digraph `kColoringToDigraph k H` has no directed path of length two. -/
theorem hasNoPathOfLengthTwo_kColoringToDigraph (k : ℕ) (H : Cslib.Complexity.Graph) :
    HasNoPathOfLengthTwo (kColoringToDigraph k H).toDigraph := by
  rw [hasNoPathOfLengthTwo_iff]
  intro u v w huv hvw
  have h1 := adj_mod_lt_and_ge k H huv
  have h2 := adj_mod_lt_and_ge k H hvw
  omega

/-- The constructed digraph `kColoringToDigraph k H` is a DAG. -/
theorem isDAG_kColoringToDigraph (k : ℕ) (H : Cslib.Complexity.Graph) :
    IsDAG (kColoringToDigraph k H).toDigraph :=
  isDAG_of_hasNoPathOfLengthTwo
    (fun v hvv => by have h := adj_mod_lt_and_ge k H hvv; omega)
    (hasNoPathOfLengthTwo_kColoringToDigraph k H)

private theorem inNeighbors_kColoringToDigraph_lt (k : ℕ) (H : Cslib.Complexity.Graph)
    (w : Fin (kColoringToDigraph k H).numVertices)
    (hw : w.val % (H.distinctVertices.length + (canonicalEdges H).length) <
      H.distinctVertices.length) :
    inNeighbors (kColoringToDigraph k H).toDigraph w = ∅ := by
  classical
  ext u
  simp only [mem_inNeighbors, Finset.notMem_empty, iff_false]
  intro huv
  have h := adj_mod_lt_and_ge k H huv
  omega

private theorem inNeighbors_kColoringToDigraph_edge (k : ℕ) (H : Cslib.Complexity.Graph)
    (c e : ℕ) (hc : c < k) (he : e < (canonicalEdges H).length) :
    let n := H.distinctVertices.length
    let m := (canonicalEdges H).length
    let N := n + m
    let p := (canonicalEdges H).getD e (0, 0)
    have hN : c * N + n + e < (kColoringToDigraph k H).numVertices := by
      rw [Nat.add_assoc]; exact mul_add_lt_mul hc (by omega)
    have hp : p.1 < p.2 ∧ p.2 < n ∧
        H.toSimpleGraph.Adj (H.distinctVertices.getD p.1 0) (H.distinctVertices.getD p.2 0) :=
      canonicalEdges_getD_spec H he
    have hp1 : c * N + p.1 < (kColoringToDigraph k H).numVertices :=
      mul_add_lt_mul hc (by omega)
    have hp2 : c * N + p.2 < (kColoringToDigraph k H).numVertices :=
      mul_add_lt_mul hc (by omega)
    inNeighbors (kColoringToDigraph k H).toDigraph ⟨c * N + n + e, hN⟩ =
      {⟨c * N + p.1, hp1⟩, ⟨c * N + p.2, hp2⟩} := by
  classical
  intro hN hp hp1 hp2
  ext u
  simp only [mem_inNeighbors, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  rw [adj_kColoringToDigraph_iff]
  constructor
  · rintro ⟨c', hc', e', he', hweq, hu⟩
    have h1 : (c' * (H.distinctVertices.length + (canonicalEdges H).length) +
        H.distinctVertices.length + e') /
        (H.distinctVertices.length + (canonicalEdges H).length) = c' := by
      rw [Nat.add_assoc]; exact mul_add_div_eq (by omega)
    have h2 : (c * (H.distinctVertices.length + (canonicalEdges H).length) +
        H.distinctVertices.length + e) /
        (H.distinctVertices.length + (canonicalEdges H).length) = c := by
      rw [Nat.add_assoc]; exact mul_add_div_eq (by omega)
    have hc_eq : c' = c := by rw [← hweq] at h1; exact h1.symm.trans h2
    subst hc_eq
    have he_eq : e' = e := Nat.add_left_cancel hweq.symm
    subst he_eq
    exact hu
  · intro hu
    exact ⟨c, hc, e, he, rfl, hu⟩

/-- Every vertex of `kColoringToDigraph k H` has in-degree at most 2. -/
theorem maxInDegreeLe_kColoringToDigraph (k : ℕ) (H : Cslib.Complexity.Graph) :
    MaxInDegreeLe (kColoringToDigraph k H).toDigraph 2 := by
  classical
  rw [maxInDegreeLe_iff]
  intro w
  set n := H.distinctVertices.length
  set m := (canonicalEdges H).length
  set N := n + m
  have hNpos : 0 < N := pos_of_lt_mul w.isLt
  by_cases hw : w.val % N < n
  · rw [inDegree_eq_card_inNeighbors, inNeighbors_kColoringToDigraph_lt k H w hw]
    simp
  · set c := w.val / N
    set e := w.val % N - n
    have hc : c < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact w.isLt)
    have he : e < m := by have := Nat.mod_lt w.val hNpos; omega
    have hw_val : w.val = c * N + n + e := by
      have hdm := div_mul_add_mod w.val N
      have hmod : w.val % N = n + e := by omega
      rw [← hdm, hmod, Nat.add_assoc]
    have hw_eq : w = ⟨c * N + n + e, by rw [Nat.add_assoc]; exact mul_add_lt_mul hc (by omega)⟩ :=
      Fin.ext hw_val
    rw [inDegree_eq_card_inNeighbors, hw_eq, inNeighbors_kColoringToDigraph_edge k H c e hc he]
    exact Finset.card_le_two

private theorem reaches_iff_eq_or_adj_of_noPathLen2 {V : Type*} {G : Digraph V}
    (hDAG : IsDAG G) (h : HasNoPathOfLengthTwo G) {u v : V} :
    Reaches G u v ↔ u = v ∨ G.Adj u v := by
  constructor
  · intro huv
    by_cases heq : u = v
    · exact Or.inl heq
    · right
      obtain ⟨w, huw, hwv⟩ :=
        strictReaches_iff_exists_adj_reaches.mp ((strictReaches_iff_ne_and_reaches hDAG).mpr
          ⟨heq, huv⟩)
      by_cases hw : w = v
      · exact hw ▸ huw
      · obtain ⟨x, hwx, _⟩ :=
          strictReaches_iff_exists_adj_reaches.mp ((strictReaches_iff_ne_and_reaches hDAG).mpr
            ⟨hw, hwv⟩)
        exact absurd hwx (hasNoPathOfLengthTwo_iff.mp h u w x huw)
  · rintro (rfl | huv)
    · exact reaches_refl G u
    · exact reaches_single huv

private theorem succClosed_eq_insert_outNeighbors (k : ℕ) (H : Cslib.Complexity.Graph)
    (v : Fin (kColoringToDigraph k H).numVertices) :
    succClosed (kColoringToDigraph k H).toDigraph v =
      insert v (outNeighbors (kColoringToDigraph k H).toDigraph v) := by
  classical
  ext w
  simp only [mem_succClosed, Finset.mem_insert, mem_outNeighbors]
  rw [reaches_iff_eq_or_adj_of_noPathLen2 (isDAG_kColoringToDigraph k H)
    (hasNoPathOfLengthTwo_kColoringToDigraph k H)]
  exact or_congr_left eq_comm

private theorem card_succClosed_eq_one_add_outNeighbors (k : ℕ) (H : Cslib.Complexity.Graph)
    (v : Fin (kColoringToDigraph k H).numVertices) :
    (succClosed (kColoringToDigraph k H).toDigraph v).card =
      1 + (outNeighbors (kColoringToDigraph k H).toDigraph v).card := by
  classical
  rw [succClosed_eq_insert_outNeighbors, Finset.card_insert_of_notMem, Nat.add_comm]
  rw [mem_outNeighbors]
  intro hvv
  have h := adj_mod_lt_and_ge k H hvv
  omega

private theorem sum_card_succClosed_kColoringToDigraph (k : ℕ) (H : Cslib.Complexity.Graph) :
    ∑ v : Fin (kColoringToDigraph k H).numVertices,
      (succClosed (kColoringToDigraph k H).toDigraph v).card =
      k * (H.distinctVertices.length + 3 * (canonicalEdges H).length) := by
  classical
  set G := (kColoringToDigraph k H).toDigraph
  set n := H.distinctVertices.length
  set m := (canonicalEdges H).length
  set N := n + m
  have hstep1 : ∑ v : Fin (kColoringToDigraph k H).numVertices, (succClosed G v).card =
      k * N + ∑ v : Fin (kColoringToDigraph k H).numVertices, (outNeighbors G v).card := by
    calc ∑ v : Fin (kColoringToDigraph k H).numVertices, (succClosed G v).card
        = ∑ v : Fin (kColoringToDigraph k H).numVertices, (1 + (outNeighbors G v).card) :=
          Finset.sum_congr rfl fun v _ => card_succClosed_eq_one_add_outNeighbors k H v
      _ = (∑ _v : Fin (kColoringToDigraph k H).numVertices, 1) +
            ∑ v : Fin (kColoringToDigraph k H).numVertices, (outNeighbors G v).card :=
          Finset.sum_add_distrib
      _ = k * N + ∑ v : Fin (kColoringToDigraph k H).numVertices, (outNeighbors G v).card := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            Nat.mul_one]
          rfl
  have hdouble : ∑ v : Fin (kColoringToDigraph k H).numVertices, (outNeighbors G v).card =
      ∑ w : Fin (kColoringToDigraph k H).numVertices, (inNeighbors G w).card := by
    have h1 : ∀ v : Fin (kColoringToDigraph k H).numVertices,
        (outNeighbors G v).card =
          ∑ w : Fin (kColoringToDigraph k H).numVertices, if G.Adj v w then 1 else 0 := fun v => by
      have hset : outNeighbors G v = Finset.univ.filter fun w => G.Adj v w := by
        ext w; simp [mem_outNeighbors]
      rw [hset, Finset.card_filter]
    have h2 : ∀ w : Fin (kColoringToDigraph k H).numVertices,
        (inNeighbors G w).card =
          ∑ v : Fin (kColoringToDigraph k H).numVertices, if G.Adj v w then 1 else 0 := fun w => by
      have hset : inNeighbors G w = Finset.univ.filter fun v => G.Adj v w := by
        ext v; simp [mem_inNeighbors]
      rw [hset, Finset.card_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hin : ∑ w : Fin (kColoringToDigraph k H).numVertices, (inNeighbors G w).card =
      2 * (k * m) := by
    let S : Finset (Fin (kColoringToDigraph k H).numVertices) :=
      Finset.univ.filter fun w => n ≤ w.val % N
    have hsplit : ∑ w : Fin (kColoringToDigraph k H).numVertices, (inNeighbors G w).card =
        ∑ w ∈ S, (inNeighbors G w).card := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun w _ hw => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw
      rw [inNeighbors_kColoringToDigraph_lt k H w hw]
      simp
    rw [hsplit]
    have hcard_eq : ∀ w ∈ S, (inNeighbors G w).card = 2 := by
      intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hNpos : 0 < N := pos_of_lt_mul w.isLt
      set c := w.val / N
      set e := w.val % N - n
      have hc : c < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact w.isLt)
      have he : e < m := by have := Nat.mod_lt w.val hNpos; omega
      have hw_val : w.val = c * N + n + e := by
        have hdm := div_mul_add_mod w.val N
        have hmod : w.val % N = n + e := by omega
        rw [← hdm, hmod, Nat.add_assoc]
      have hw_eq : w = ⟨c * N + n + e, by rw [Nat.add_assoc]; exact mul_add_lt_mul hc (by omega)⟩ :=
        Fin.ext hw_val
      rw [hw_eq, inNeighbors_kColoringToDigraph_edge k H c e hc he]
      have hp := canonicalEdges_getD_spec H he
      rw [Finset.card_pair]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    congr 1
    have hScard : S.card = (Finset.univ : Finset (Fin k × Fin m)).card := by
      symm
      refine Finset.card_bij
        (fun p _ => (⟨p.1.val * N + n + p.2.val, by
          rw [Nat.add_assoc]; exact mul_add_lt_mul p.1.isLt (by have := p.2.isLt; omega)⟩ :
          Fin (kColoringToDigraph k H).numVertices)) ?_ ?_ ?_
      · intro p _
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmod : (p.1.val * N + n + p.2.val) % N = n + p.2.val := by
          rw [Nat.add_assoc]; exact mul_add_mod_eq (by have := p.2.isLt; omega)
        omega
      · intro p₁ _ p₂ _ heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        have hdiv1 : (p₁.1.val * N + n + p₁.2.val) / N = p₁.1.val := by
          rw [Nat.add_assoc]; exact mul_add_div_eq (by have := p₁.2.isLt; omega)
        have hdiv2 : (p₂.1.val * N + n + p₂.2.val) / N = p₂.1.val := by
          rw [Nat.add_assoc]; exact mul_add_div_eq (by have := p₂.2.isLt; omega)
        have hc_val : p₁.1.val = p₂.1.val := by rw [hval] at hdiv1; exact hdiv1.symm.trans hdiv2
        have hc : p₁.1 = p₂.1 := Fin.ext hc_val
        have he : p₁.2 = p₂.2 := Fin.ext (by rw [hc] at hval; omega)
        exact Prod.ext hc he
      · intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hNpos : 0 < N := pos_of_lt_mul w.isLt
        have hc : w.val / N < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact w.isLt)
        have he : w.val % N - n < m := by have := Nat.mod_lt w.val hNpos; omega
        refine ⟨(⟨w.val / N, hc⟩, ⟨w.val % N - n, he⟩), Finset.mem_univ _, ?_⟩
        apply Fin.ext
        dsimp only
        have hdm := div_mul_add_mod w.val N
        have hmod : n + (w.val % N - n) = w.val % N := by omega
        calc w.val / N * N + n + (w.val % N - n)
            = w.val / N * N + (n + (w.val % N - n)) := Nat.add_assoc _ _ _
          _ = w.val / N * N + w.val % N := by rw [hmod]
          _ = w.val := hdm
    simpa using hScard
  rw [hstep1, hdouble, hin]
  change k * (n + m) + 2 * (k * m) = k * (n + 3 * m)
  ring

/-! ### Correctness of the Reduction -/

private theorem card_biUnion_lt_sum_of_overlap {α β : Type*} [DecidableEq β]
    {s : Finset α} {f : α → Finset β} {a b : α} {x : β}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hxa : x ∈ f a) (hxb : x ∈ f b) :
    (s.biUnion f).card < ∑ i ∈ s, (f i).card := by
  classical
  have hlt : (f a ∪ f b).card < (f a).card + (f b).card := by
    have hpos : 0 < (f a ∩ f b).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
    have hiu := Finset.card_union_add_card_inter (f a) (f b)
    omega
  set t := (s.erase a).erase b
  have hb_er : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hbi : s.biUnion f = (f a ∪ f b) ∪ t.biUnion f := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_union, t, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi, hy⟩
      by_cases hia : i = a
      · exact Or.inl (Or.inl (hia ▸ hy))
      · by_cases hib : i = b
        · exact Or.inl (Or.inr (hib ▸ hy))
        · exact Or.inr ⟨i, ⟨hib, hia, hi⟩, hy⟩
    · rintro ((hy | hy) | ⟨i, ⟨_, _, hi⟩, hy⟩)
      · exact ⟨a, ha, hy⟩
      · exact ⟨b, hb, hy⟩
      · exact ⟨i, hi, hy⟩
  have hsum : ∑ i ∈ s, (f i).card = (f a).card + (f b).card + ∑ i ∈ t, (f i).card := by
    rw [← Finset.add_sum_erase s _ ha, ← Finset.add_sum_erase (s.erase a) _ hb_er, Nat.add_assoc]
  rw [hbi, hsum]
  calc ((f a ∪ f b) ∪ t.biUnion f).card
      ≤ (f a ∪ f b).card + (t.biUnion f).card := Finset.card_union_le _ _
    _ ≤ (f a ∪ f b).card + ∑ i ∈ t, (f i).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ < (f a).card + (f b).card + ∑ i ∈ t, (f i).card := Nat.add_lt_add_right hlt _

private theorem card_succClosed_shift (k : ℕ) (H : Cslib.Complexity.Graph)
    (c₁ c₂ r : ℕ) (hc₁ : c₁ < k) (hc₂ : c₂ < k)
    (hr : r < H.distinctVertices.length + (canonicalEdges H).length)
    (h₁ : c₁ * (H.distinctVertices.length + (canonicalEdges H).length) + r <
      (kColoringToDigraph k H).numVertices)
    (h₂ : c₂ * (H.distinctVertices.length + (canonicalEdges H).length) + r <
      (kColoringToDigraph k H).numVertices) :
    (succClosed (kColoringToDigraph k H).toDigraph ⟨_, h₁⟩).card =
      (succClosed (kColoringToDigraph k H).toDigraph ⟨_, h₂⟩).card := by
  classical
  set n := H.distinctVertices.length
  set m := (canonicalEdges H).length
  set N := n + m
  rw [card_succClosed_eq_one_add_outNeighbors, card_succClosed_eq_one_add_outNeighbors]
  congr 1
  refine Finset.card_bij
    (fun w _ => (⟨c₂ * N + w.val % N,
      mul_add_lt_mul hc₂ (Nat.mod_lt w.val (Nat.zero_lt_of_lt hr))⟩ :
      Fin (kColoringToDigraph k H).numVertices)) ?_ ?_ ?_
  · intro w hw
    rw [mem_outNeighbors] at hw ⊢
    obtain ⟨c', hc', e, he, hw_eq, hu_eq⟩ := (adj_kColoringToDigraph_iff k H _ w).mp hw
    have hp := canonicalEdges_getD_spec H he
    have hdiv_r : (c₁ * N + r) / N = c₁ := mul_add_div_eq hr
    have hc'_eq : c' = c₁ := by
      rcases hu_eq with hu | hu
      · have hdiv_u : (c' * N + ((canonicalEdges H).getD e (0, 0)).1) / N = c' :=
          mul_add_div_eq (by omega)
        dsimp only at hu; rw [← hu] at hdiv_u; exact hdiv_u.symm.trans hdiv_r
      · have hdiv_u : (c' * N + ((canonicalEdges H).getD e (0, 0)).2) / N = c' :=
          mul_add_div_eq (by omega)
        dsimp only at hu; rw [← hu] at hdiv_u; exact hdiv_u.symm.trans hdiv_r
    subst hc'_eq
    have hw_mod : w.val % N = n + e := by
      rw [hw_eq, Nat.add_assoc]; exact mul_add_mod_eq (by omega)
    rw [adj_kColoringToDigraph_iff]
    refine ⟨c₂, hc₂, e, he, by dsimp only; rw [hw_mod, Nat.add_assoc], ?_⟩
    rcases hu_eq with hu | hu
    · left; dsimp only at hu ⊢; have hr_eq : r = ((canonicalEdges H).getD e (0, 0)).1 :=
        Nat.add_left_cancel hu; rw [hr_eq]
    · right; dsimp only at hu ⊢; have hr_eq : r = ((canonicalEdges H).getD e (0, 0)).2 :=
        Nat.add_left_cancel hu; rw [hr_eq]
  · intro w₁ hw₁ w₂ hw₂ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    rw [mem_outNeighbors] at hw₁ hw₂
    have h1 := adj_mod_lt_and_ge k H hw₁
    have h2 := adj_mod_lt_and_ge k H hw₂
    have hdm1 := div_mul_add_mod w₁.val N
    have hdm2 := div_mul_add_mod w₂.val N
    have hdiv_eq : w₁.val / N = w₂.val / N := h1.1.symm.trans h2.1
    apply Fin.ext
    rw [← hdm1, ← hdm2, hdiv_eq]
    omega
  · intro w hw
    rw [mem_outNeighbors] at hw
    obtain ⟨c', hc', e, he, hw_eq, hu_eq⟩ := (adj_kColoringToDigraph_iff k H _ w).mp hw
    have hp := canonicalEdges_getD_spec H he
    have hdiv_r : (c₂ * N + r) / N = c₂ := mul_add_div_eq hr
    have hc'_eq : c' = c₂ := by
      rcases hu_eq with hu | hu
      · have hdiv_u : (c' * N + ((canonicalEdges H).getD e (0, 0)).1) / N = c' :=
          mul_add_div_eq (by omega)
        dsimp only at hu; rw [← hu] at hdiv_u; exact hdiv_u.symm.trans hdiv_r
      · have hdiv_u : (c' * N + ((canonicalEdges H).getD e (0, 0)).2) / N = c' :=
          mul_add_div_eq (by omega)
        dsimp only at hu; rw [← hu] at hdiv_u; exact hdiv_u.symm.trans hdiv_r
    subst hc'_eq
    have hw_lt : c₁ * N + n + e < (kColoringToDigraph k H).numVertices := by
      rw [Nat.add_assoc]; exact mul_add_lt_mul hc₁ (by omega)
    refine ⟨⟨c₁ * N + n + e, hw_lt⟩, ?_, ?_⟩
    · rw [mem_outNeighbors, adj_kColoringToDigraph_iff]
      refine ⟨c₁, hc₁, e, he, rfl, ?_⟩
      rcases hu_eq with hu | hu
      · left; dsimp only at hu ⊢; have hr_eq : r = ((canonicalEdges H).getD e (0, 0)).1 :=
          Nat.add_left_cancel hu; rw [hr_eq]
      · right; dsimp only at hu ⊢; have hr_eq : r = ((canonicalEdges H).getD e (0, 0)).2 :=
          Nat.add_left_cancel hu; rw [hr_eq]
    · apply Fin.ext
      dsimp only
      have hmod : (c₁ * N + n + e) % N = n + e := by
        rw [Nat.add_assoc]; exact mul_add_mod_eq (by omega)
      rw [hmod, hw_eq, Nat.add_assoc]

/-- Exact correctness of the reduction: for `k ≥ 3`, `H` is `k`-colorable iff
`kColoringToMinMax k H` is feasible (equivalently belongs to `MinMaxRestricted k`). -/
theorem kColoringToMinMax_mem_iff {k : ℕ} (hk : 3 ≤ k) (H : Cslib.Complexity.Graph) :
    H ∈ KColoring k ↔ kColoringToMinMax k H ∈ MinMaxRestricted k := by
  classical
  set V := H.distinctVertices
  set n := V.length
  set E := canonicalEdges H
  set m := E.length
  set N := n + m
  have hVlen : V.length = H.distinctVertices.length := rfl
  have hElen : E.length = (canonicalEdges H).length := rfl
  set G := (kColoringToDigraph k H).toDigraph
  set totdiss := (k - 1) * n + (k - 3) * m
  have hsum_succ : ∑ v : Fin (kColoringToDigraph k H).numVertices, (succClosed G v).card =
      k * (n + 3 * m) :=
    sum_card_succClosed_kColoringToDigraph k H
  have htot_eq : k * N = totdiss + (n + 3 * m) := by
    have : k = (k - 3) + 3 := by omega
    calc k * (n + m) = ((k - 3) + 3) * (n + m) := by rw [← this]
      _ = ((k - 3) + 2) * n + (k - 3) * m + (n + 3 * m) := by ring
      _ = (k - 1) * n + (k - 3) * m + (n + 3 * m) := by
        have h1 : (k - 3) + 2 = k - 1 := by omega
        rw [h1]
  have hmem_iff : kColoringToMinMax k H ∈ MinMaxRestricted k ↔
      MinMaxFeasible G k totdiss := by
    rw [mem_minMaxRestricted_iff, mem_minMaxProblem_iff]
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨rfl, hasNoPathOfLengthTwo_kColoringToDigraph k H,
      maxInDegreeLe_kColoringToDigraph k H, isDAG_kColoringToDigraph k H, h⟩⟩
  rw [hmem_iff, mem_KColoring_iff, minMaxFeasible_iff]
  constructor
  · -- (`→`) Construct the cyclic allocation from a valid `k`-coloring of `H`.
    rintro ⟨col, hcol_lt, hcol_adj⟩
    have hVmem : ∀ i < n, V.getD i 0 ∈ H.vertices := fun i hi => by
      rw [← Cslib.Complexity.Graph.mem_distinctVertices, List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    let edgeCol : ℕ → ℕ := fun e =>
      let p := E.getD e (0, 0)
      let c1 := col (V.getD p.1 0)
      let c2 := col (V.getD p.2 0)
      if c1 ≠ 0 ∧ c2 ≠ 0 then 0
      else if c1 ≠ 1 ∧ c2 ≠ 1 then 1
      else 2
    have hedgeCol_lt : ∀ e, edgeCol e < k := fun e => by
      dsimp only [edgeCol]; split_ifs <;> omega
    have hedgeCol_ne1 : ∀ e, edgeCol e ≠ col (V.getD (E.getD e (0, 0)).1 0) := fun e => by
      dsimp only [edgeCol]; split_ifs <;> omega
    have hedgeCol_ne2 : ∀ e, edgeCol e ≠ col (V.getD (E.getD e (0, 0)).2 0) := fun e => by
      dsimp only [edgeCol]; split_ifs <;> omega
    let baseCol : ℕ → ℕ := fun r =>
      if r < n then col (V.getD r 0) else edgeCol (r - n)
    have hbaseCol_lt : ∀ r < N, baseCol r < k := fun r hr => by
      dsimp only [baseCol]
      split_ifs with h
      · exact hcol_lt _ (hVmem r h)
      · exact hedgeCol_lt (r - n)
    let owner : Fin (kColoringToDigraph k H).numVertices → Fin k := fun v =>
      ⟨(baseCol (v.val % N) + v.val / N) % k, Nat.mod_lt _ (by omega)⟩
    let π : Allocation (Fin (kColoringToDigraph k H).numVertices) k :=
      { items := fun a => Finset.univ.filter fun v => owner v = a
        pairwiseDisjoint := fun a b hab => by
          rw [Finset.disjoint_left]
          intro v hva hvb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb
          exact hab (hva.symm.trans hvb) }
    refine ⟨π, fun a => ?_⟩
    have hdisj : Set.PairwiseDisjoint
        (π.items a : Set (Fin (kColoringToDigraph k H).numVertices)) (succClosed G) := by
      intro u hu v hv huv
      change Disjoint (succClosed G u) (succClosed G v)
      rw [Finset.disjoint_left]
      intro w hwu hwv
      simp only [Finset.mem_coe, π, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [mem_succClosed, reaches_iff_eq_or_adj_of_noPathLen2 (isDAG_kColoringToDigraph k H)
        (hasNoPathOfLengthTwo_kColoringToDigraph k H)] at hwu hwv
      have hNpos : 0 < N := pos_of_lt_mul u.isLt
      have hsame_copy : u.val / N = v.val / N := by
        rcases hwu with rfl | hwu <;> rcases hwv with rfl | hwv
        · exact absurd rfl huv
        · exact (adj_mod_lt_and_ge k H hwv).1.symm
        · exact (adj_mod_lt_and_ge k H hwu).1
        · exact (adj_mod_lt_and_ge k H hwu).1.trans (adj_mod_lt_and_ge k H hwv).1.symm
      have hsame_base : baseCol (u.val % N) = baseCol (v.val % N) := by
        have hmod : (baseCol (u.val % N) + u.val / N) % k =
            (baseCol (v.val % N) + v.val / N) % k := congrArg Fin.val (hu.trans hv.symm)
        have hlt1 := hbaseCol_lt (u.val % N) (Nat.mod_lt u.val hNpos)
        have hlt2 := hbaseCol_lt (v.val % N) (Nat.mod_lt v.val hNpos)
        rw [hsame_copy, Nat.add_comm _ (v.val / N), Nat.add_comm _ (v.val / N)] at hmod
        exact mod_add_cancel hlt1 hlt2 hmod
      rcases hwu with rfl | hwu <;> rcases hwv with rfl | hwv
      · exact huv rfl
      · obtain ⟨c, _, e, he, hu_eq, hv_eq⟩ := (adj_kColoringToDigraph_iff k H v u).mp hwv
        have hp : (E.getD e (0, 0)).1 < (E.getD e (0, 0)).2 ∧ (E.getD e (0, 0)).2 < n ∧
            H.toSimpleGraph.Adj (V.getD (E.getD e (0, 0)).1 0) (V.getD (E.getD e (0, 0)).2 0) :=
          canonicalEdges_getD_spec H he
        have hu_mod : u.val % N = n + e := by
          rw [hu_eq, Nat.add_assoc]; exact mul_add_mod_eq (by omega)
        have hbu : baseCol (u.val % N) = edgeCol e := by
          dsimp only [baseCol]; rw [hu_mod, ite_eq_right (by omega)]; simp
        rcases hv_eq with hv_eq | hv_eq
        · change v.val = c * N + (E.getD e (0, 0)).1 at hv_eq
          have hv_mod : v.val % N = (E.getD e (0, 0)).1 := by
            rw [hv_eq]; exact mul_add_mod_eq (by omega)
          have hbv : baseCol (v.val % N) = col (V.getD (E.getD e (0, 0)).1 0) := by
            dsimp only [baseCol]; rw [hv_mod, ite_eq_left (by omega)]
          exact hedgeCol_ne1 e (hbu.symm.trans (hsame_base.trans hbv))
        · change v.val = c * N + (E.getD e (0, 0)).2 at hv_eq
          have hv_mod : v.val % N = (E.getD e (0, 0)).2 := by
            rw [hv_eq]; exact mul_add_mod_eq (by omega)
          have hbv : baseCol (v.val % N) = col (V.getD (E.getD e (0, 0)).2 0) := by
            dsimp only [baseCol]; rw [hv_mod, ite_eq_left (by omega)]
          exact hedgeCol_ne2 e (hbu.symm.trans (hsame_base.trans hbv))
      · obtain ⟨c, _, e, he, hv_eq, hu_eq⟩ := (adj_kColoringToDigraph_iff k H u v).mp hwu
        have hp : (E.getD e (0, 0)).1 < (E.getD e (0, 0)).2 ∧ (E.getD e (0, 0)).2 < n ∧
            H.toSimpleGraph.Adj (V.getD (E.getD e (0, 0)).1 0) (V.getD (E.getD e (0, 0)).2 0) :=
          canonicalEdges_getD_spec H he
        have hv_mod : v.val % N = n + e := by
          rw [hv_eq, Nat.add_assoc]; exact mul_add_mod_eq (by omega)
        have hbv : baseCol (v.val % N) = edgeCol e := by
          dsimp only [baseCol]; rw [hv_mod, ite_eq_right (by omega)]; simp
        rcases hu_eq with hu_eq | hu_eq
        · change u.val = c * N + (E.getD e (0, 0)).1 at hu_eq
          have hu_mod : u.val % N = (E.getD e (0, 0)).1 := by
            rw [hu_eq]; exact mul_add_mod_eq (by omega)
          have hbu : baseCol (u.val % N) = col (V.getD (E.getD e (0, 0)).1 0) := by
            dsimp only [baseCol]; rw [hu_mod, ite_eq_left (by omega)]
          exact hedgeCol_ne1 e (hbv.symm.trans (hsame_base.symm.trans hbu))
        · change u.val = c * N + (E.getD e (0, 0)).2 at hu_eq
          have hu_mod : u.val % N = (E.getD e (0, 0)).2 := by
            rw [hu_eq]; exact mul_add_mod_eq (by omega)
          have hbu : baseCol (u.val % N) = col (V.getD (E.getD e (0, 0)).2 0) := by
            dsimp only [baseCol]; rw [hu_mod, ite_eq_left (by omega)]
          exact hedgeCol_ne2 e (hbv.symm.trans (hsame_base.symm.trans hbu))
      · obtain ⟨c, hc, e, he, hw_eq, _⟩ := (adj_kColoringToDigraph_iff k H u w).mp hwu
        have hmem_in : u ∈ inNeighbors G w ∧ v ∈ inNeighbors G w :=
          ⟨mem_inNeighbors.mpr hwu, mem_inNeighbors.mpr hwv⟩
        have hw_fin : w = ⟨c * N + n + e, by
            rw [Nat.add_assoc]; exact mul_add_lt_mul hc (by omega)⟩ := Fin.ext hw_eq
        rw [hw_fin, inNeighbors_kColoringToDigraph_edge k H c e hc he] at hmem_in
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem_in
        have hp : (E.getD e (0, 0)).1 < (E.getD e (0, 0)).2 ∧ (E.getD e (0, 0)).2 < n ∧
            H.toSimpleGraph.Adj (V.getD (E.getD e (0, 0)).1 0) (V.getD (E.getD e (0, 0)).2 0) :=
          canonicalEdges_getD_spec H he
        have hcol_ne : col (V.getD (E.getD e (0, 0)).1 0) ≠
            col (V.getD (E.getD e (0, 0)).2 0) :=
          hcol_adj _ (hVmem _ (Nat.lt_trans hp.1 hp.2.1)) _ (hVmem _ hp.2.1) hp.2.2
        have hmod1 : (c * N + (E.getD e (0, 0)).1) % N = (E.getD e (0, 0)).1 :=
          mul_add_mod_eq (by omega)
        have hmod2 : (c * N + (E.getD e (0, 0)).2) % N = (E.getD e (0, 0)).2 :=
          mul_add_mod_eq (by omega)
        rcases hmem_in.1 with hu1 | hu2 <;> rcases hmem_in.2 with hv1 | hv2
        · exact huv (Fin.ext (hu1.trans hv1.symm))
        · rw [hu1, hv2, hmod1, hmod2] at hsame_base
          dsimp only [baseCol] at hsame_base
          rw [ite_eq_left (by omega), ite_eq_left (by omega)] at hsame_base
          exact hcol_ne hsame_base
        · rw [hu2, hv1, hmod1, hmod2] at hsame_base
          dsimp only [baseCol] at hsame_base
          rw [ite_eq_left (by omega), ite_eq_left (by omega)] at hsame_base
          exact hcol_ne hsame_base.symm
        · exact huv (Fin.ext (hu2.trans hv2.symm))
    have hsat_sum : satisfaction G π a = ∑ v ∈ π.items a, (succClosed G v).card := by
      rw [satisfaction_eq_card_dominatedSet, dominatedSet_eq_biUnion, Finset.card_biUnion hdisj]
    have hsat_eq_copy0 : ∀ a' : Fin k,
        ∑ v ∈ π.items a', (succClosed G v).card =
          ∑ r : Fin N, (succClosed G ⟨r.val, copy0_lt (by omega) H r.isLt⟩).card := by
      intro a'
      refine Finset.sum_bij (fun v _ => (⟨v.val % N,
        Nat.mod_lt v.val (pos_of_lt_mul v.isLt)⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ hmod_eq
        simp only [π, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        have hmod : v₁.val % N = v₂.val % N := congrArg Fin.val hmod_eq
        have hcongr : (baseCol (v₁.val % N) + v₁.val / N) % k =
            (baseCol (v₂.val % N) + v₂.val / N) % k := congrArg Fin.val (hv₁.trans hv₂.symm)
        rw [hmod] at hcongr
        have hd1 : v₁.val / N < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact v₁.isLt)
        have hd2 : v₂.val / N < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact v₂.isLt)
        have hdiv_eq : v₁.val / N = v₂.val / N := mod_add_cancel hd1 hd2 hcongr
        apply Fin.ext
        have hdm1 := div_mul_add_mod v₁.val N
        have hdm2 := div_mul_add_mod v₂.val N
        rw [← hdm1, ← hdm2, hdiv_eq, hmod]
      · intro r _
        set c := (a'.val + k - baseCol r.val) % k
        have hc : c < k := Nat.mod_lt _ (by omega)
        have hlt : c * N + r.val < (kColoringToDigraph k H).numVertices :=
          mul_add_lt_mul hc r.isLt
        refine ⟨⟨c * N + r.val, hlt⟩, ?_, ?_⟩
        · simp only [π, Finset.mem_filter, Finset.mem_univ, true_and, owner]
          apply Fin.ext
          dsimp only
          rw [mul_add_mod_eq r.isLt, mul_add_div_eq r.isLt]
          have hb := hbaseCol_lt r.val r.isLt
          have ha' := a'.isLt
          have hc_eq : c = if baseCol r.val ≤ a'.val then a'.val - baseCol r.val
              else a'.val + k - baseCol r.val := by
            dsimp only [c]
            split_ifs with hle
            · have : a'.val + k - baseCol r.val = (a'.val - baseCol r.val) + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [hc_eq]
          split_ifs with hle
          · have : baseCol r.val + (a'.val - baseCol r.val) = a'.val := by omega
            rw [this, Nat.mod_eq_of_lt ha']
          · have : baseCol r.val + (a'.val + k - baseCol r.val) = a'.val + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha']
        · apply Fin.ext; dsimp only; exact mul_add_mod_eq r.isLt
      · intro v _
        have hNpos : 0 < N := pos_of_lt_mul v.isLt
        have hc : v.val / N < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact v.isLt)
        have hr : v.val % N < N := Nat.mod_lt v.val hNpos
        have h₁ : (v.val / N) * N + v.val % N < (kColoringToDigraph k H).numVertices :=
          mul_add_lt_mul hc hr
        have h₂ : 0 * N + v.val % N < (kColoringToDigraph k H).numVertices :=
          mul_add_lt_mul (by omega) hr
        have hv_eq : (⟨(v.val / N) * N + v.val % N, h₁⟩ :
            Fin (kColoringToDigraph k H).numVertices) = v :=
          Fin.ext (div_mul_add_mod v.val N)
        have hshift := card_succClosed_shift k H (v.val / N) 0 (v.val % N) hc (by omega) hr h₁ h₂
        rw [hv_eq] at hshift
        rw [hshift]
        congr 2
        exact Fin.ext (by simp only [Nat.zero_mul, Nat.zero_add])
    have hcopy0 : ∑ r : Fin N, (succClosed G ⟨r.val, copy0_lt (by omega) H r.isLt⟩).card =
        n + 3 * m := by
      have hpart : (Finset.univ : Finset (Fin (kColoringToDigraph k H).numVertices)) =
          Finset.univ.biUnion π.items := by
        ext v
        simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff, π, Finset.mem_filter]
        exact ⟨owner v, rfl⟩
      have htot : ∑ a' : Fin k, ∑ v ∈ π.items a', (succClosed G v).card = k * (n + 3 * m) := by
        rw [← Finset.sum_biUnion (fun i _ j _ hij => π.pairwiseDisjoint i j hij), ← hpart]
        exact hsum_succ
      rw [Finset.sum_congr rfl fun a' _ => hsat_eq_copy0 a', Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
      exact Nat.eq_of_mul_eq_mul_left (by omega) htot
    have hsat_val : satisfaction G π a = n + 3 * m := by
      rw [hsat_sum, hsat_eq_copy0 a, hcopy0]
    have hadd := satisfaction_add_dissatisfaction G π a
    rw [Fintype.card_fin, hsat_val] at hadd
    change n + 3 * m + dissatisfaction G π a = k * N at hadd
    omega
  · -- (`←`) Extract a valid `k`-coloring of `H` from copy 0 of a feasible allocation `π`.
    rintro ⟨π, hπ⟩
    have hsum_sat_ge : k * (n + 3 * m) ≤ ∑ a : Fin k, satisfaction G π a := by
      have h1 : ∑ a : Fin k, dissatisfaction G π a ≤ k * totdiss := by
        calc ∑ a : Fin k, dissatisfaction G π a
            ≤ ∑ _a : Fin k, totdiss := Finset.sum_le_sum fun a _ => hπ a
          _ = k * totdiss := by simp
      have h2 : ∑ a : Fin k, (satisfaction G π a + dissatisfaction G π a) = k * (k * N) := by
        calc ∑ a : Fin k, (satisfaction G π a + dissatisfaction G π a)
            = ∑ _a : Fin k, Fintype.card (Fin (kColoringToDigraph k H).numVertices) :=
              Finset.sum_congr rfl fun a _ => satisfaction_add_dissatisfaction G π a
          _ = k * (k * N) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              rfl
      rw [Finset.sum_add_distrib] at h2
      have h3 : k * (k * N) = k * totdiss + k * (n + 3 * m) := by
        rw [htot_eq, Nat.mul_add]
      omega
    have hsat_le : ∀ a : Fin k,
        satisfaction G π a ≤ ∑ v ∈ π.items a, (succClosed G v).card := fun a => by
      rw [satisfaction_eq_card_dominatedSet, dominatedSet_eq_biUnion]
      exact Finset.card_biUnion_le
    have hall_le : ∑ a : Fin k, ∑ v ∈ π.items a, (succClosed G v).card ≤ k * (n + 3 * m) := by
      rw [← Finset.sum_biUnion (fun i _ j _ hij => π.pairwiseDisjoint i j hij), ← hsum_succ]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hall_eq : ∑ a : Fin k, ∑ v ∈ π.items a, (succClosed G v).card = k * (n + 3 * m) :=
      le_antisymm hall_le (hsum_sat_ge.trans (Finset.sum_le_sum fun a _ => hsat_le a))
    have hsat_eq : ∀ a : Fin k,
        satisfaction G π a = ∑ v ∈ π.items a, (succClosed G v).card := fun a => by
      by_contra hne
      have hlt : satisfaction G π a < ∑ v ∈ π.items a, (succClosed G v).card :=
        lt_of_le_of_ne (hsat_le a) hne
      have hsum_lt : ∑ b : Fin k, satisfaction G π b <
          ∑ b : Fin k, ∑ v ∈ π.items b, (succClosed G v).card :=
        Finset.sum_lt_sum (fun b _ => hsat_le b) ⟨a, Finset.mem_univ a, hlt⟩
      omega
    have hcover : ∀ v : Fin (kColoringToDigraph k H).numVertices, ∃ a : Fin k, v ∈ π.items a := by
      intro v
      by_contra hnone
      have hv_not : v ∉ Finset.univ.biUnion π.items := by
        simpa [Finset.mem_biUnion] using hnone
      have hpos : 0 < (succClosed G v).card :=
        Finset.card_pos.mpr ⟨v, mem_succClosed.mpr (reaches_refl G v)⟩
      have hsub : ∑ u ∈ Finset.univ.biUnion π.items, (succClosed G u).card +
          (succClosed G v).card ≤
          ∑ u : Fin (kColoringToDigraph k H).numVertices, (succClosed G u).card := by
        rw [Nat.add_comm, ← Finset.sum_insert (f := fun u => (succClosed G u).card) hv_not]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [Finset.sum_biUnion (fun i _ j _ hij => π.pairwiseDisjoint i j hij), hall_eq, hsum_succ]
        at hsub
      omega
    let col : ℕ → ℕ := fun x =>
      if hx : V.idxOf x < n then
        have hlt : V.idxOf x < (kColoringToDigraph k H).numVertices :=
          copy0_lt (by omega) H (by omega)
        (Classical.choose (hcover ⟨V.idxOf x, hlt⟩)).val
      else 0
    refine ⟨col, fun x hx => ?_, fun x hx y hy hadj => ?_⟩
    · have hxV : x ∈ V := Cslib.Complexity.Graph.mem_distinctVertices.mpr hx
      have hidx : V.idxOf x < n := List.idxOf_lt_length_iff.mpr hxV
      dsimp only [col]
      rw [dite_eq_left hidx]
      exact (Classical.choose (hcover _)).isLt
    · have hxV : x ∈ V := Cslib.Complexity.Graph.mem_distinctVertices.mpr hx
      have hyV : y ∈ V := Cslib.Complexity.Graph.mem_distinctVertices.mpr hy
      set ix := V.idxOf x
      set iy := V.idxOf y
      have hix : ix < n := List.idxOf_lt_length_iff.mpr hxV
      have hiy : iy < n := List.idxOf_lt_length_iff.mpr hyV
      have hgetx : V.getD ix 0 = x := by
        rw [List.getD_eq_getElem _ _ hix]; exact List.getElem_idxOf hix
      have hgety : V.getD iy 0 = y := by
        rw [List.getD_eq_getElem _ _ hiy]; exact List.getElem_idxOf hiy
      have hxy : x ≠ y := hadj.ne
      have hne_idx : ix ≠ iy := fun heq => hxy (hgetx.symm.trans (by rw [heq]; exact hgety))
      have hlt_x : ix < (kColoringToDigraph k H).numVertices := copy0_lt (by omega) H (by omega)
      have hlt_y : iy < (kColoringToDigraph k H).numVertices := copy0_lt (by omega) H (by omega)
      set ax := Classical.choose (hcover ⟨ix, hlt_x⟩)
      set ay := Classical.choose (hcover ⟨iy, hlt_y⟩)
      have hmemx : (⟨ix, hlt_x⟩ : Fin (kColoringToDigraph k H).numVertices) ∈ π.items ax :=
        Classical.choose_spec (hcover ⟨ix, hlt_x⟩)
      have hmemy : (⟨iy, hlt_y⟩ : Fin (kColoringToDigraph k H).numVertices) ∈ π.items ay :=
        Classical.choose_spec (hcover ⟨iy, hlt_y⟩)
      have hcolx : col x = ax.val := by dsimp only [col]; rw [dite_eq_left hix]
      have hcoly : col y = ay.val := by dsimp only [col]; rw [dite_eq_left hiy]
      rw [hcolx, hcoly]
      intro heq_val
      have hax_eq : ax = ay := Fin.ext heq_val
      rw [← hax_eq] at hmemy
      have hedge_mem : (min ix iy, max ix iy) ∈ E := by
        rw [mem_canonicalEdges_iff]
        rcases lt_or_gt_of_ne hne_idx with hlt | hlt
        · rw [Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le]
          exact ⟨hlt, hiy, by rwa [hgetx, hgety]⟩
        · rw [Nat.min_eq_right hlt.le, Nat.max_eq_left hlt.le]
          exact ⟨hlt, hix, by rw [hgety, hgetx]; exact hadj.symm⟩
      set e := E.idxOf (min ix iy, max ix iy)
      have he : e < m := List.idxOf_lt_length_iff.mpr hedge_mem
      have hEget : E.getD e (0, 0) = (min ix iy, max ix iy) := by
        rw [List.getD_eq_getElem _ _ he]; exact List.getElem_idxOf he
      have hw_lt : n + e < (kColoringToDigraph k H).numVertices :=
        copy0_lt (by omega) H (by omega)
      let w : Fin (kColoringToDigraph k H).numVertices := ⟨n + e, hw_lt⟩
      have hwx : w ∈ succClosed G ⟨ix, hlt_x⟩ := by
        rw [mem_succClosed]
        apply reaches_single
        rw [adj_kColoringToDigraph_iff]
        refine ⟨0, by omega, e, he, by simp only [w, Nat.zero_mul, Nat.zero_add]; rfl, ?_⟩
        rw [hEget]
        rcases le_total ix iy with hle | hle
        · left; simp [Nat.min_eq_left hle]
        · right; simp [Nat.max_eq_left hle]
      have hwy : w ∈ succClosed G ⟨iy, hlt_y⟩ := by
        rw [mem_succClosed]
        apply reaches_single
        rw [adj_kColoringToDigraph_iff]
        refine ⟨0, by omega, e, he, by simp only [w, Nat.zero_mul, Nat.zero_add]; rfl, ?_⟩
        rw [hEget]
        rcases le_total ix iy with hle | hle
        · right; simp [Nat.max_eq_right hle]
        · left; simp [Nat.min_eq_right hle]
      have hne_fin :
          (⟨ix, hlt_x⟩ : Fin (kColoringToDigraph k H).numVertices) ≠ ⟨iy, hlt_y⟩ :=
        fun h => hne_idx (congrArg Fin.val h)
      have hlt_bi : satisfaction G π ax < ∑ v ∈ π.items ax, (succClosed G v).card := by
        rw [satisfaction_eq_card_dominatedSet, dominatedSet_eq_biUnion]
        exact card_biUnion_lt_sum_of_overlap hmemx hmemy hne_fin hwx hwy
      exact absurd (hsat_eq ax) (ne_of_lt hlt_bi)

/-! ### Polynomial-Time Computability and NP-Completeness -/

private theorem computableInPolyTime_canonicalEdges :
    ComputableInPolyTime canonicalEdges encGraph (encList (encPair encUnary encUnary)) := by
  have hV : ComputableInPolyTime Cslib.Complexity.Graph.distinctVertices
      encGraph (encList encNat) := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun H : Cslib.Complexity.Graph => H.distinctVertices.length)
      encGraph encUnary := (length_list encNat).comp hV
  have hr : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => List.range H.distinctVertices.length)
      encGraph (encList encUnary) := range.comp hn
  have hr2 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => List.range p.1.distinctVertices.length)
      (encPair encGraph encUnary) (encList encUnary) := hr.comp (fst _ _)
  have htest : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        decide (q.1.2 < q.2) &&
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD q.2 0))
      (encPair (encPair encGraph encUnary) encUnary) encBool := by
    have hlt : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
        (encPair (encPair encGraph encUnary) encUnary) encBool :=
      unary_lt' (by fun_prop) (by fun_prop)
    have hV1 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices)
        (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
      hV.comp (g := fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1) (by fun_prop)
    have hget1 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      listGetDWithInput hV1 (by fun_prop) 0
    have hget2 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      listGetDWithInput hV1 (by fun_prop) 0
    have hadj : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD q.2 0))
        (encPair (encPair encGraph encUnary) encUnary) encBool :=
      Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp (by fun_prop) hget1 hget2
    exact bool_and' hlt hadj
  have hfilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range p.1.distinctVertices.length).filter fun j =>
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0)
              (p.1.distinctVertices.getD j 0))
      (encPair encGraph encUnary) (encList encUnary) :=
    filterWithInput hr2 htest
  have hmap : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        ((List.range p.1.distinctVertices.length).filter fun j =>
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0)
              (p.1.distinctVertices.getD j 0)).map fun j => (p.2, j))
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) :=
    mapWith (f := fun q : ℕ × ℕ => (q.1, q.2)) id' (snd _ _) hfilt
  exact flatMapWithInput hr hmap

private theorem computableInPolyTime_pairToList :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => [p.1, p.2])
      (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encList (encPair encNat encNat)) := by
  have hnil : ComputableInPolyTime
      (fun _ : (ℕ × ℕ) × (ℕ × ℕ) => ([] : List (ℕ × ℕ)))
      (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encList (encPair encNat encNat)) := const []
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1)
      (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encPair encNat encNat) := fst _ _
  have h2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encPair encNat encNat) := snd _ _
  exact h1.cons' (h2.cons' hnil)

private def arcPairFromTuple (t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : List (ℕ × ℕ) :=
  [(t.1.1.1 * t.1.2.2 + t.2.1, t.1.1.1 * t.1.2.2 + t.1.2.1 + t.1.1.2),
   (t.1.1.1 * t.1.2.2 + t.2.2, t.1.1.1 * t.1.2.2 + t.1.2.1 + t.1.1.2)]

private theorem computableInPolyTime_arcPairFromTuple :
    ComputableInPolyTime arcPairFromTuple
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encUnary encUnary))
      (encList (encPair encNat encNat)) := by
  let encT := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair encUnary encUnary)
  have hc : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => t.1.1.1) encT encUnary :=
    by fun_prop
  have he : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => t.1.1.2) encT encUnary :=
    by fun_prop
  have hn : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => t.1.2.1) encT encUnary :=
    by fun_prop
  have hN : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => t.1.2.2) encT encUnary :=
    by fun_prop
  have hp1 : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => t.2.1) encT encUnary :=
    by fun_prop
  have hp2 : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => t.2.2) encT encUnary :=
    by fun_prop
  have hcN : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => t.1.1.1 * t.1.2.2)
      encT encUnary := unary_mul' hc hN
  have hu1 : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => t.1.1.1 * t.1.2.2 + t.2.1) encT encNat :=
    unary_to_binary.comp (unary_add' hcN hp1)
  have hu2 : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => t.1.1.1 * t.1.2.2 + t.2.2) encT encNat :=
    unary_to_binary.comp (unary_add' hcN hp2)
  have hw : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => t.1.1.1 * t.1.2.2 + t.1.2.1 + t.1.1.2)
      encT encNat :=
    unary_to_binary.comp (unary_add' (unary_add' hcN hn) he)
  have hcomp : arcPairFromTuple =
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => [p.1, p.2]) ∘
        fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          ((t.1.1.1 * t.1.2.2 + t.2.1, t.1.1.1 * t.1.2.2 + t.1.2.1 + t.1.1.2),
           (t.1.1.1 * t.1.2.2 + t.2.2, t.1.1.1 * t.1.2.2 + t.1.2.1 + t.1.1.2)) := rfl
  rw [hcomp]
  exact computableInPolyTime_pairToList.comp ((hu1.prod hw).prod (hu2.prod hw))

private def edgePairArcs (q : (Cslib.Complexity.Graph × ℕ) × ℕ) : List (ℕ × ℕ) :=
  let n := q.1.1.distinctVertices.length
  let N := n + (canonicalEdges q.1.1).length
  let p := (canonicalEdges q.1.1).getD q.2 (0, 0)
  [(q.1.2 * N + p.1, q.1.2 * N + n + q.2), (q.1.2 * N + p.2, q.1.2 * N + n + q.2)]

private theorem computableInPolyTime_edgePairArcs :
    ComputableInPolyTime edgePairArcs
      (encPair (encPair encGraph encUnary) encUnary) (encList (encPair encNat encNat)) := by
  let encQ := encPair (encPair encGraph encUnary) encUnary
  have hV : ComputableInPolyTime Cslib.Complexity.Graph.distinctVertices
      encGraph (encList encNat) := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun H : Cslib.Complexity.Graph => H.distinctVertices.length)
      encGraph encUnary := (length_list encNat).comp hV
  have hE : ComputableInPolyTime canonicalEdges
      encGraph (encList (encPair encUnary encUnary)) := computableInPolyTime_canonicalEdges
  have hm : ComputableInPolyTime (fun H : Cslib.Complexity.Graph => (canonicalEdges H).length)
      encGraph encUnary := (length_list (encPair encUnary encUnary)).comp hE
  have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1)
      encQ encGraph := by fun_prop
  have hc : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.2)
      encQ encUnary := by fun_prop
  have he : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.2)
      encQ encUnary := by fun_prop
  have hn' : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices.length) encQ encUnary :=
    hn.comp hG
  have hN' : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        q.1.1.distinctVertices.length + (canonicalEdges q.1.1).length) encQ encUnary :=
    unary_add' hn' (hm.comp hG)
  have hp' : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => (canonicalEdges q.1.1).getD q.2 (0, 0))
      encQ (encPair encUnary encUnary) :=
    listGetDWithInput (hE.comp hG) he (0, 0)
  have hcomp : edgePairArcs =
      arcPairFromTuple ∘ fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        (((q.1.2, q.2),
          (q.1.1.distinctVertices.length,
           q.1.1.distinctVertices.length + (canonicalEdges q.1.1).length)),
         (canonicalEdges q.1.1).getD q.2 (0, 0)) := rfl
  rw [hcomp]
  exact computableInPolyTime_arcPairFromTuple.comp (((hc.prod he).prod (hn'.prod hN')).prod hp')

private theorem computableInPolyTime_kColoringToDigraph (k : ℕ) :
    ComputableInPolyTime (kColoringToDigraph k) encGraph encDigraphRep := by
  have hV : ComputableInPolyTime Cslib.Complexity.Graph.distinctVertices
      encGraph (encList encNat) := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun H : Cslib.Complexity.Graph => H.distinctVertices.length)
      encGraph encUnary := (length_list encNat).comp hV
  have hE : ComputableInPolyTime canonicalEdges
      encGraph (encList (encPair encUnary encUnary)) := computableInPolyTime_canonicalEdges
  have hm : ComputableInPolyTime (fun H : Cslib.Complexity.Graph => (canonicalEdges H).length)
      encGraph encUnary := (length_list (encPair encUnary encUnary)).comp hE
  have hnumV : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph =>
        k * (H.distinctVertices.length + (canonicalEdges H).length))
      encGraph encUnary := unary_mul' (const k) (unary_add' hn hm)
  have hrm : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => List.range (canonicalEdges p.1).length)
      (encPair encGraph encUnary) (encList encUnary) :=
    range.comp (hm.comp (fst _ _))
  have harcs : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph =>
        (List.range k).flatMap fun c =>
          (List.range (canonicalEdges H).length).flatMap fun e => edgePairArcs ((H, c), e))
      encGraph (encList (encPair encNat encNat)) :=
    flatMapWithInput (const (List.range k)) (flatMapWithInput hrm computableInPolyTime_edgePairArcs)
  exact encDigraphRep_mk_polyTime hnumV harcs

/-- The reduction `kColoringToMinMax k` is computable in polynomial time. -/
theorem computableInPolyTime_kColoringToMinMax (k : ℕ) :
    ComputableInPolyTime (kColoringToMinMax k) encGraph encMinMax := by
  have hV : ComputableInPolyTime Cslib.Complexity.Graph.distinctVertices
      encGraph (encList encNat) := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun H : Cslib.Complexity.Graph => H.distinctVertices.length)
      encGraph encUnary := (length_list encNat).comp hV
  have hm : ComputableInPolyTime (fun H : Cslib.Complexity.Graph => (canonicalEdges H).length)
      encGraph encUnary :=
    (length_list (encPair encUnary encUnary)).comp computableInPolyTime_canonicalEdges
  have hthresh : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph =>
        (k - 1) * H.distinctVertices.length + (k - 3) * (canonicalEdges H).length)
      encGraph encNat :=
    unary_to_binary.comp
      (unary_add' (unary_mul' (const (k - 1)) hn) (unary_mul' (const (k - 3)) hm))
  exact encMinMax_mk_polyTime (computableInPolyTime_kColoringToDigraph k) (const k) hthresh

/-- `KColoring k` polynomial-time reduces to `MinMaxRestricted k` for every `k ≥ 3`. -/
theorem polyTimeReducible_kColoring_minMaxRestricted {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeReducible encGraph encMinMax (KColoring k) (MinMaxRestricted k) :=
  polyTimeReducible_iff_manyOneReducibleBy.mpr
    ⟨kColoringToMinMax k, computableInPolyTime_kColoringToMinMax k,
      kColoringToMinMax_mem_iff hk⟩

/-- `KColoring k` polynomial-time reduces to `MinMaxFixedK k` for every `k ≥ 3`. -/
theorem polyTimeReducible_kColoring_minMaxFixedK {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeReducible encGraph encMinMax (KColoring k) (MinMaxFixedK k) := by
  refine polyTimeReducible_iff_manyOneReducibleBy.mpr
    ⟨kColoringToMinMax k, computableInPolyTime_kColoringToMinMax k, fun H => ?_⟩
  rw [kColoringToMinMax_mem_iff hk H, mem_minMaxRestricted_iff, mem_minMaxFixedK_iff]
  exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, hasNoPathOfLengthTwo_kColoringToDigraph k H,
    maxInDegreeLe_kColoringToDigraph k H, h.2⟩⟩

/-- `KColoring k` polynomial-time reduces to `MinMaxProblem` for every `k ≥ 3`. -/
theorem polyTimeReducible_kColoring_minMaxProblem {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeReducible encGraph encMinMax (KColoring k) MinMaxProblem := by
  refine polyTimeReducible_iff_manyOneReducibleBy.mpr
    ⟨kColoringToMinMax k, computableInPolyTime_kColoringToMinMax k, fun H => ?_⟩
  rw [kColoringToMinMax_mem_iff hk H, mem_minMaxRestricted_iff]
  exact ⟨fun h => h.2.2.2, fun h => ⟨rfl, hasNoPathOfLengthTwo_kColoringToDigraph k H,
    maxInDegreeLe_kColoringToDigraph k H, h⟩⟩

/-- **Theorem 5 (`th:3agents`, restricted graph class)**: for every `k ≥ 3`,
`CG Min-Max Dissatisfaction` is NP-complete even when the preference graph has no directed path
of length two and maximum in-degree at most 2. -/
theorem minMaxRestricted_npComplete {k : ℕ} (hk : 3 ≤ k) :
    NPComplete encMinMax (MinMaxRestricted k) :=
  ⟨minMaxRestricted_mem_NP k,
    (KColoring_npHard hk).trans (polyTimeReducible_kColoring_minMaxRestricted hk)⟩

/-- **Theorem 5 (`th:3agents`, fixed `k ≥ 3`)**: for every `k ≥ 3`, `CG Min-Max Dissatisfaction`
for `k` agents is NP-complete. -/
theorem minMaxFixedK_npComplete {k : ℕ} (hk : 3 ≤ k) :
    NPComplete encMinMax (MinMaxFixedK k) :=
  ⟨minMaxFixedK_mem_NP k,
    (KColoring_npHard hk).trans (polyTimeReducible_kColoring_minMaxFixedK hk)⟩

/-- **Theorem 5 (`th:3agents`, general problem)**: `CG Min-Max Dissatisfaction` is NP-complete. -/
theorem minMaxProblem_npComplete :
    NPComplete encMinMax MinMaxProblem :=
  ⟨minMaxProblem_mem_NP,
    (KColoring_npHard (k := 3) le_rfl).trans (polyTimeReducible_kColoring_minMaxProblem le_rfl)⟩

end Papers.arxiv_2312_01804
