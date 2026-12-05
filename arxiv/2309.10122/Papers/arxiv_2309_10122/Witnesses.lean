module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik D. Demaine, Yael Kirkpatrick, Rebecca
   Lin, "Graph Threading", arXiv:2309.10122, https://arxiv.org/abs/2309.10122, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.38. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10122.DoubleThreadingSize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Graph Threading: Concrete Non-Degenerate Witnesses and Sharpness Examples

Constructive intended-domain witnesses jointly inhabiting the main structures, predicates,
auxiliary matching reductions, and sharpness bounds of *Graph Threading*
(Demaine, Kirkpatrick, and Lin, `arXiv:2309.10122`):

1. **Complete graph `K₄` (`k4Graph` on `Fin 4`)**: connected, bridgeless, cubic (`Δ = 3`, `n = 4`,
   `m = 6`), with an explicit perfect local threading of length `8 = 2m - n`, jointly witnessing
   `GraphThreading`, `IsPerfectThreading`, Theorem 2.2, Lemma 3.1, Lemma 3.3, Theorem 4.2,
   Theorem 4.5, Theorem 4.8, Petersen's theorem, and Algorithm 2 (`|V(G')| = 24`, `|E(G')| = 46`).
2. **4-cycle `C₄` (`c4Graph` on `Fin 4`)**: connected, 2-regular (`Δ = 2`, `n = 4`, `m = 4`), with
   constant-`1` perfect threading of length `4 = 2m - n`.
3. **London-vertex graph (`londonGraph` on `Fin 10`, Figure 4(b))**: connected graph with
   `δ(G) ≥ 2` (`n = 10`, `m = 12`) whose central vertex `0` is incident to three bridges, proving
   `IsLondonVertex londonGraph 0`, nonexistence of any perfect threading, and tightness of the
   London-vertex lower bound (`localLength = 15 = 2m - n + 1`).
4. **Dumbbell graph (`dumbbellGraph` on `Fin 6`)**: two triangles joined by a bridge `s(0, 3)`
   (`n = 6`, `m = 7`, `Δ = 3`, `δ = 2`), witnessing tightness of Lemma 3.5 (`x s(0, 3) ≥ 2 = Δ - 1`
   in every threading) while still admitting a perfect threading of length `8 = 2m - n`.
-/

public section

namespace Papers.arxiv_2309_10122

section K4Witness

/-- The complete graph `K₄` on `Fin 4`. -/
def k4Graph : SimpleGraph (Fin 4) := ⊤

/-- Decidable adjacency for `k4Graph`. -/
instance instDecidableRelK4Graph : DecidableRel k4Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v))

/-- `K₄` is connected. -/
theorem k4Graph_connected : k4Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable h

/-- `K₄` is cubic (3-regular). -/
theorem k4Graph_isRegularOfDegree_three : k4Graph.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

/-- `K₄` is bridgeless. -/
theorem k4Graph_bridgeless (e : Sym2 (Fin 4)) : ¬ k4Graph.IsBridge e := by
  intro hbr
  rcases e with ⟨u, v⟩
  rw [SimpleGraph.isBridge_iff] at hbr
  by_cases hne : u = v
  · subst hne; exact hbr (SimpleGraph.Reachable.refl u)
  · obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 4, w ≠ u ∧ w ≠ v := by
      fin_cases u <;> fin_cases v <;> decide
    have huw : (k4Graph.deleteEdges {s(u, v)}).Adj u w := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hwu.symm, fun hmem ↦ ?_⟩
      rcases Sym2.eq_iff.1 hmem with ⟨_, hEq⟩ | ⟨hEq, _⟩
      · exact hwv hEq
      · exact hne hEq
    have hwv' : (k4Graph.deleteEdges {s(u, v)}).Adj w v := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hwv, fun hmem ↦ ?_⟩
      rcases Sym2.eq_iff.1 hmem with ⟨hEq, _⟩ | ⟨_, hEq⟩
      · exact hwu hEq
      · exact hne hEq.symm
    exact hbr (huw.reachable.trans hwv'.reachable)

/-- `K₄` has `6` edges. -/
theorem k4Graph_card_edges : k4Graph.edgeFinset.card = 6 := by
  decide

/-- Explicit perfect local threading of `K₄`: double-thread the matching `{s(0, 1), s(2, 3)}` and
single-thread the complementary 4-cycle. -/
def k4PerfectThreading : Sym2 (Fin 4) → ℕ :=
  fun e ↦ if e = s(0, 1) ∨ e = s(2, 3) then 2 else 1

/-- `k4PerfectThreading` is a perfect local threading of `K₄` of length `8 = 2m - n`. -/
theorem k4_isPerfectLocalThreading :
    IsPerfectLocalThreading k4Graph k4PerfectThreading ∧
      localLength k4Graph k4PerfectThreading = 8 := by
  have hloc : IsLocalThreading k4Graph k4PerfectThreading :=
    { c1 := fun u v ↦ by fin_cases u <;> fin_cases v <;> decide
      c2 := fun v ↦ by fin_cases v <;> exact ⟨2, by decide⟩
      c3 := fun u v ↦ by fin_cases u <;> fin_cases v <;> decide
      c4 := fun v ↦ by fin_cases v <;> decide }
  have hlen : localLength k4Graph k4PerfectThreading = 8 := by
    rw [localLength_eq]; decide
  have hperf : IsPerfectLocalThreading k4Graph k4PerfectThreading := by
    rw [isPerfectLocalThreading_iff]
    refine ⟨hloc, ?_⟩
    rw [hlen, k4Graph_card_edges, Fintype.card_fin]
  exact ⟨hperf, hlen⟩

/-- Joint non-vacuity witness on `K₄`: `K₄` admits a genuine global perfect `GraphThreading` of
length `8`, a perfect matching in the auxiliary graph `H`, and a perfect matching of weight `4` in
Algorithm 2's auxiliary graph `G'` (`|V(G')| = 24`, `|E(G')| = 46`). -/
theorem k4_joint_witness :
    (∃ t : GraphThreading k4Graph, IsPerfectThreading k4Graph t ∧ t.walk.length = 8) ∧
    (∃ M : (perfectGraph k4Graph).Subgraph, M.IsPerfectMatching) ∧
    (∃ M : (doubleGraph k4Graph).Subgraph,
      M.IsPerfectMatching ∧ doubleMatchingWeight k4Graph M = 4) ∧
    Fintype.card (DoubleVert k4Graph) = 24 ∧
    (doubleGraph k4Graph).edgeFinset.card = 46 := by
  obtain ⟨hperf, hlen⟩ := k4_isPerfectLocalThreading
  have hmin : ∀ v : Fin 4, 2 ≤ k4Graph.degree v := fun v ↦ by
    rw [k4Graph_isRegularOfDegree_three v]; omega
  obtain ⟨t, ht_eq⟩ := exists_graphThreading_of_isLocalThreading k4Graph k4Graph_connected hmin
    k4PerfectThreading ((isPerfectLocalThreading_iff k4Graph _).1 hperf).1
  have ht_len : t.walk.length = 8 := ht_eq.2.1.trans hlen
  have ht_perf : IsPerfectThreading k4Graph t := by
    rw [isPerfectThreading_iff, ht_len, k4Graph_card_edges, Fintype.card_fin]
  have hPM : ∃ M : (perfectGraph k4Graph).Subgraph, M.IsPerfectMatching :=
    (exists_isPerfectLocalThreading_iff_exists_perfectMatching k4Graph hmin).1
      ⟨k4PerfectThreading, hperf⟩
  have hD : IsDoubleLocalThreading k4Graph k4PerfectThreading :=
    (isDoubleLocalThreading_iff k4Graph _).2
      ⟨((isPerfectLocalThreading_iff k4Graph _).1 hperf).1,
        fun e _ ↦ by dsimp [k4PerfectThreading]; split_ifs <;> omega⟩
  have hDM : ∃ M : (doubleGraph k4Graph).Subgraph,
      M.IsPerfectMatching ∧ doubleMatchingWeight k4Graph M = (4 : ℕ) :=
    (exists_doubleMatching_iff_exists_doubleLocalThreading k4Graph hmin 4).2
      ⟨k4PerfectThreading, hD, by rw [hlen, k4Graph_card_edges]⟩
  have hV : Fintype.card (DoubleVert k4Graph) = 24 := by
    rw [card_doubleVert_eq, k4Graph_card_edges]
  have hE : (doubleGraph k4Graph).edgeFinset.card = 46 := by
    rw [card_edgeFinset_doubleGraph_eq k4Graph hmin, k4Graph_card_edges, Fintype.card_fin]
    have hsq : ∑ v : Fin 4, (k4Graph.degree v) ^ 2 = 36 := by
      have : ∀ v : Fin 4, (k4Graph.degree v) ^ 2 = 9 := fun v ↦ by
        rw [k4Graph_isRegularOfDegree_three v]; rfl
      simp [this]
    omega
  exact ⟨⟨t, ht_perf, ht_len⟩, hPM, by simpa using hDM, hV, hE⟩

end K4Witness

section C4Witness

/-- The 4-cycle `C₄` on `Fin 4` with edges `0-1-2-3-0`. -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency for `c4Graph`. -/
instance instDecidableRelC4Graph : DecidableRel c4Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))

/-- `C₄` is connected. -/
theorem c4Graph_connected : c4Graph.Connected := by
  have h01 : c4Graph.Adj 0 1 := by decide
  have h12 : c4Graph.Adj 1 2 := by decide
  have h23 : c4Graph.Adj 2 3 := by decide
  have h0 : ∀ v : Fin 4, c4Graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- `C₄` is 2-regular. -/
theorem c4Graph_isRegularOfDegree_two : c4Graph.IsRegularOfDegree 2 := by
  intro v
  fin_cases v <;> decide

/-- Constant-`1` multiplicity is a perfect local threading of `C₄` of length `4 = 2m - n`,
realizing a global perfect `GraphThreading`. -/
theorem c4_perfect_witness :
    IsPerfectLocalThreading c4Graph (fun _ ↦ 1) ∧
    localLength c4Graph (fun _ ↦ 1) = 4 ∧
    (∃ t : GraphThreading c4Graph, IsPerfectThreading c4Graph t ∧ t.walk.length = 4) := by
  have hloc : IsLocalThreading c4Graph (fun _ ↦ 1) :=
    { c1 := fun _ _ _ ↦ le_rfl
      c2 := fun v ↦ by fin_cases v <;> exact ⟨1, by decide⟩
      c3 := fun u v ↦ by fin_cases u <;> fin_cases v <;> decide
      c4 := fun v ↦ by fin_cases v <;> decide }
  have hm : c4Graph.edgeFinset.card = 4 := by decide
  have hlen : localLength c4Graph (fun _ ↦ 1) = 4 := by
    rw [localLength_eq]; decide
  have hperf : IsPerfectLocalThreading c4Graph (fun _ ↦ 1) := by
    rw [isPerfectLocalThreading_iff]
    refine ⟨hloc, ?_⟩
    rw [hlen, hm, Fintype.card_fin]
  have hmin : ∀ v : Fin 4, 2 ≤ c4Graph.degree v := fun v ↦ by
    rw [c4Graph_isRegularOfDegree_two v]
  obtain ⟨t, ht_eq⟩ := exists_graphThreading_of_isLocalThreading c4Graph c4Graph_connected hmin
    (fun _ ↦ 1) hloc
  have ht_len : t.walk.length = 4 := ht_eq.2.1.trans hlen
  have ht_perf : IsPerfectThreading c4Graph t := by
    rw [isPerfectThreading_iff, ht_len, hm, Fintype.card_fin]
  exact ⟨hperf, hlen, ⟨t, ht_perf, ht_len⟩⟩

end C4Witness

section LondonWitness

/-- Adjacency predicate for the 10-vertex London-vertex graph (Figure 4(b)): central vertex `0`
joined by three bridges `0-1`, `0-4`, `0-7` to three disjoint triangles `{1,2,3}`, `{4,5,6}`, and
`{7,8,9}`. -/
abbrev londonAdj (u v : Fin 10) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 4 ∨ v = 7)) ∨
  (v = 0 ∧ (u = 1 ∨ u = 4 ∨ u = 7)) ∨
  (u ≠ v ∧
    ((1 ≤ u.val ∧ u.val ≤ 3 ∧ 1 ≤ v.val ∧ v.val ≤ 3) ∨
     (4 ≤ u.val ∧ u.val ≤ 6 ∧ 4 ≤ v.val ∧ v.val ≤ 6) ∨
     (7 ≤ u.val ∧ u.val ≤ 9 ∧ 7 ≤ v.val ∧ v.val ≤ 9)))

/-- The 10-vertex London-vertex graph (`n = 10`, `m = 12`, `δ = 2`, `Δ = 3`). -/
def londonGraph : SimpleGraph (Fin 10) where
  Adj := londonAdj
  symm := ⟨fun u v h ↦ by
    rcases h with h1 | h2 | ⟨hne, htri⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · refine Or.inr (Or.inr ⟨hne.symm, ?_⟩)
      rcases htri with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
      · exact Or.inl ⟨c, d, a, b⟩
      · exact Or.inr (Or.inl ⟨c, d, a, b⟩)
      · exact Or.inr (Or.inr ⟨c, d, a, b⟩)⟩
  loopless := ⟨fun u h ↦ by
    fin_cases u <;> simp [londonAdj] at h⟩

/-- Decidable adjacency for `londonGraph`. -/
instance instDecidableRelLondonGraph : DecidableRel londonGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (londonAdj u v))

/-- `londonGraph` is connected. -/
theorem londonGraph_connected : londonGraph.Connected := by
  have h0 : ∀ v : Fin 10, londonGraph.Reachable 0 v := by
    intro v
    have h01 : londonGraph.Adj 0 1 := by decide
    have h04 : londonGraph.Adj 0 4 := by decide
    have h07 : londonGraph.Adj 0 7 := by decide
    have h12 : londonGraph.Adj 1 2 := by decide
    have h13 : londonGraph.Adj 1 3 := by decide
    have h45 : londonGraph.Adj 4 5 := by decide
    have h46 : londonGraph.Adj 4 6 := by decide
    have h78 : londonGraph.Adj 7 8 := by decide
    have h79 : londonGraph.Adj 7 9 := by decide
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans h13.reachable
    · exact h04.reachable
    · exact h04.reachable.trans h45.reachable
    · exact h04.reachable.trans h46.reachable
    · exact h07.reachable
    · exact h07.reachable.trans h78.reachable
    · exact h07.reachable.trans h79.reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- `londonGraph` has minimum degree `2`. -/
theorem londonGraph_minDegree_ge_two (v : Fin 10) : 2 ≤ londonGraph.degree v := by
  fin_cases v <;> decide

private lemma walk_stays_in_closed_set {W : Type*} {H : SimpleGraph W} (A : Set W)
    (hclosed : ∀ a b : W, H.Adj a b → a ∈ A → b ∈ A)
    {u v : W} (p : H.Walk u v) (hu : u ∈ A) : v ∈ A := by
  induction p with
  | nil => exact hu
  | cons hab _ ih => exact ih (hclosed _ _ hab hu)

/-- The three edges `s(0, 1)`, `s(0, 4)`, `s(0, 7)` are all bridges of `londonGraph`, so vertex `0`
is a London vertex. -/
theorem londonGraph_isLondonVertex_zero : IsLondonVertex londonGraph 0 := by
  have hbr1 : londonGraph.IsBridge s(0, 1) := by
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨p⟩ := hreach.symm
    have hclosed : ∀ a b : Fin 10, londonGraph.Adj a b → s(a, b) ≠ s(0, 1) →
        1 ≤ a.val ∧ a.val ≤ 3 → 1 ≤ b.val ∧ b.val ≤ 3 := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have hmem : (0 : Fin 10) ∈ ({v : Fin 10 | 1 ≤ v.val ∧ v.val ≤ 3}) :=
      walk_stays_in_closed_set {v : Fin 10 | 1 ≤ v.val ∧ v.val ≤ 3}
        (fun a b hab ha ↦ by
          rw [SimpleGraph.deleteEdges_adj] at hab
          exact hclosed a b hab.1 hab.2 ha)
        p (by decide)
    simp at hmem
  have hbr4 : londonGraph.IsBridge s(0, 4) := by
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨p⟩ := hreach.symm
    have hclosed : ∀ a b : Fin 10, londonGraph.Adj a b → s(a, b) ≠ s(0, 4) →
        4 ≤ a.val ∧ a.val ≤ 6 → 4 ≤ b.val ∧ b.val ≤ 6 := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have hmem : (0 : Fin 10) ∈ ({v : Fin 10 | 4 ≤ v.val ∧ v.val ≤ 6}) :=
      walk_stays_in_closed_set {v : Fin 10 | 4 ≤ v.val ∧ v.val ≤ 6}
        (fun a b hab ha ↦ by
          rw [SimpleGraph.deleteEdges_adj] at hab
          exact hclosed a b hab.1 hab.2 ha)
        p (by decide)
    simp at hmem
  have hbr7 : londonGraph.IsBridge s(0, 7) := by
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨p⟩ := hreach.symm
    have hclosed : ∀ a b : Fin 10, londonGraph.Adj a b → s(a, b) ≠ s(0, 7) →
        7 ≤ a.val ∧ a.val ≤ 9 → 7 ≤ b.val ∧ b.val ≤ 9 := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have hmem : (0 : Fin 10) ∈ ({v : Fin 10 | 7 ≤ v.val ∧ v.val ≤ 9}) :=
      walk_stays_in_closed_set {v : Fin 10 | 7 ≤ v.val ∧ v.val ≤ 9}
        (fun a b hab ha ↦ by
          rw [SimpleGraph.deleteEdges_adj] at hab
          exact hclosed a b hab.1 hab.2 ha)
        p (by decide)
    simp at hmem
  rw [isLondonVertex_iff]
  intro u hu
  have hu' : u = 1 ∨ u = 4 ∨ u = 7 := by
    revert hu; fin_cases u <;> decide
  rcases hu' with rfl | rfl | rfl
  · exact hbr1
  · exact hbr4
  · exact hbr7

/-- Explicit optimal local threading of `londonGraph`: double-thread the three bridges and
single-thread the nine triangle edges, achieving length `15 = 2m - n + 1`. -/
def londonOptimalThreading : Sym2 (Fin 10) → ℕ :=
  fun e ↦ if e = s(0, 1) ∨ e = s(0, 4) ∨ e = s(0, 7) then 2 else 1

/-- Sharpness witness for London vertices (Section 3.1): `londonGraph` admits no perfect threading,
every local threading has length at least `15 = 2m - n + 1`, and `londonOptimalThreading` attains
length `15` (hence is optimal). -/
theorem london_sharpness_witness :
    (∀ x : Sym2 (Fin 10) → ℕ, ¬ IsPerfectLocalThreading londonGraph x) ∧
    (∀ t : GraphThreading londonGraph, ¬ IsPerfectThreading londonGraph t) ∧
    IsOptimalLocalThreading londonGraph londonOptimalThreading ∧
    localLength londonGraph londonOptimalThreading = 15 := by
  classical
  have hno_loc : ∀ x, ¬ IsPerfectLocalThreading londonGraph x :=
    fun x ↦ not_isPerfectLocalThreading_of_exists_londonVertex londonGraph
      londonGraph_minDegree_ge_two ⟨0, londonGraph_isLondonVertex_zero⟩ x
  have hno_glob : ∀ t : GraphThreading londonGraph, ¬ IsPerfectThreading londonGraph t := by
    intro t ht
    have hloc := t.isLocalThreading
    have hlen : localLength londonGraph (walkEdgeCount t.walk) = t.walk.length :=
      t.localLength_walkEdgeCount
    have hperf : IsPerfectLocalThreading londonGraph (walkEdgeCount t.walk) := by
      rw [isPerfectLocalThreading_iff, hlen]
      exact ⟨hloc, (isPerfectThreading_iff londonGraph t).1 ht⟩
    exact hno_loc _ hperf
  have hloc : IsLocalThreading londonGraph londonOptimalThreading :=
    { c1 := fun u v ↦ by fin_cases u <;> fin_cases v <;> decide
      c2 := fun v ↦ by
        fin_cases v
        · exact ⟨3, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨1, by decide⟩
      c3 := fun u v ↦ by fin_cases u <;> fin_cases v <;> decide
      c4 := fun v ↦ by fin_cases v <;> decide }
  have hlen : localLength londonGraph londonOptimalThreading = 15 := by
    rw [localLength_eq]; decide
  have hm : londonGraph.edgeFinset.card = 12 := by decide
  have hcardL : 1 ≤ {v : Fin 10 | IsLondonVertex londonGraph v}.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    exact Finset.card_pos.2 ⟨0, Set.mem_toFinset.2 londonGraph_isLondonVertex_zero⟩
  have hopt : IsOptimalLocalThreading londonGraph londonOptimalThreading := by
    rw [isOptimalLocalThreading_iff]
    refine ⟨hloc, fun y hy ↦ ?_⟩
    have hlb := localLength_ge_london_bound londonGraph londonGraph_minDegree_ge_two y hy
    rw [hm, Fintype.card_fin] at hlb
    omega
  exact ⟨hno_loc, hno_glob, hopt, hlen⟩

end LondonWitness

section DumbbellWitness

/-- Adjacency predicate for the 6-vertex dumbbell graph: triangles `{0, 1, 2}` and `{3, 4, 5}`
connected by the single bridge `0-3` (`n = 6`, `m = 7`, `δ = 2`, `Δ = 3`). -/
abbrev dumbbellAdj (u v : Fin 6) : Prop :=
  (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
  (u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)))

/-- The 6-vertex dumbbell graph witnessing tightness of Lemma 3.5 (`max x_e = Δ - 1 = 2`). -/
def dumbbellGraph : SimpleGraph (Fin 6) where
  Adj := dumbbellAdj
  symm := ⟨fun u v h ↦ by
    rcases h with h1 | h2 | ⟨hne, htri⟩
    · exact Or.inr (Or.inl ⟨h1.2, h1.1⟩)
    · exact Or.inl ⟨h2.2, h2.1⟩
    · refine Or.inr (Or.inr ⟨hne.symm, ?_⟩)
      rcases htri with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨b, a⟩
      · exact Or.inr ⟨b, a⟩⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [dumbbellAdj] at h⟩

/-- Decidable adjacency for `dumbbellGraph`. -/
instance instDecidableRelDumbbellGraph : DecidableRel dumbbellGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (dumbbellAdj u v))

/-- `dumbbellGraph` is connected with `δ = 2` and `Δ = 3`, and `s(0, 3)` is a bridge. -/
theorem dumbbellGraph_properties :
    dumbbellGraph.Connected ∧
    (∀ v : Fin 6, 2 ≤ dumbbellGraph.degree v) ∧
    dumbbellGraph.maxDegree = 3 ∧
    dumbbellGraph.IsBridge s(0, 3) := by
  have hconn : dumbbellGraph.Connected := by
    have h01 : dumbbellGraph.Adj 0 1 := by decide
    have h02 : dumbbellGraph.Adj 0 2 := by decide
    have h03 : dumbbellGraph.Adj 0 3 := by decide
    have h34 : dumbbellGraph.Adj 3 4 := by decide
    have h35 : dumbbellGraph.Adj 3 5 := by decide
    have h0 : ∀ v : Fin 6, dumbbellGraph.Reachable 0 v := by
      intro v
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h02.reachable
      · exact h03.reachable
      · exact h03.reachable.trans h34.reachable
      · exact h03.reachable.trans h35.reachable
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  have hmin : ∀ v : Fin 6, 2 ≤ dumbbellGraph.degree v := fun v ↦ by fin_cases v <;> decide
  have hmax : dumbbellGraph.maxDegree = 3 := by decide
  have hbr : dumbbellGraph.IsBridge s(0, 3) := by
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨p⟩ := hreach
    have hclosed : ∀ a b : Fin 6, dumbbellGraph.Adj a b → s(a, b) ≠ s(0, 3) →
        a.val ≤ 2 → b.val ≤ 2 := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have hmem : (3 : Fin 6) ∈ ({v : Fin 6 | v.val ≤ 2}) :=
      walk_stays_in_closed_set {v : Fin 6 | v.val ≤ 2}
        (fun a b hab ha ↦ by
          rw [SimpleGraph.deleteEdges_adj] at hab
          exact hclosed a b hab.1 hab.2 ha)
        p (by decide)
    simp at hmem
  exact ⟨hconn, hmin, hmax, hbr⟩

/-- Tightness of Lemma 3.5 (`lm:dmax`): in every local threading of `dumbbellGraph` (`Δ = 3`), the
bridge `s(0, 3)` is visited at least `2 = Δ - 1` times, while visiting `s(0, 3)` twice and every
other edge once gives a perfect threading of length `8 = 2m - n`. -/
theorem dumbbell_max_visits_tight :
    (∀ x : Sym2 (Fin 6) → ℕ, IsLocalThreading dumbbellGraph x →
      dumbbellGraph.maxDegree - 1 ≤ x s(0, 3)) ∧
    IsPerfectLocalThreading dumbbellGraph (fun e ↦ if e = s(0, 3) then 2 else 1) ∧
    localLength dumbbellGraph (fun e ↦ if e = s(0, 3) then 2 else 1) = 8 := by
  obtain ⟨_, _, hmax, hbr⟩ := dumbbellGraph_properties
  have htight : ∀ x, IsLocalThreading dumbbellGraph x →
      dumbbellGraph.maxDegree - 1 ≤ x s(0, 3) := by
    intro x hx
    rw [hmax]
    exact two_le_of_isBridge_of_isLocalThreading dumbbellGraph x hx (by decide) hbr
  let x₀ : Sym2 (Fin 6) → ℕ := fun e ↦ if e = s(0, 3) then 2 else 1
  have hloc : IsLocalThreading dumbbellGraph x₀ :=
    { c1 := fun u v ↦ by fin_cases u <;> fin_cases v <;> decide
      c2 := fun v ↦ by
        fin_cases v
        · exact ⟨2, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨1, by decide⟩
      c3 := fun u v ↦ by fin_cases u <;> fin_cases v <;> decide
      c4 := fun v ↦ by fin_cases v <;> decide }
  have hm : dumbbellGraph.edgeFinset.card = 7 := by decide
  have hlen : localLength dumbbellGraph x₀ = 8 := by rw [localLength_eq]; decide
  have hperf : IsPerfectLocalThreading dumbbellGraph x₀ := by
    rw [isPerfectLocalThreading_iff]
    refine ⟨hloc, ?_⟩
    rw [hlen, hm, Fintype.card_fin]
  exact ⟨htight, hperf, hlen⟩

end DumbbellWitness

end Papers.arxiv_2309_10122
