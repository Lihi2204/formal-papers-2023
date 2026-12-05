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

public import Papers.arxiv_2309_10122.OptimalMatching
public import Papers.arxiv_2309_10122.CubicGraphs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Threading: Double Threading and Algorithm 2 (Maximum-Length Vertex-Disjoint Cycles)

Formalization of Section 5.2 of *Graph Threading*
(Demaine, Kirkpatrick, and Lin, `arXiv:2309.10122`):

- **Double threading ↔ `{0, 2}`-degree cycle edge sets ↔ vertex-disjoint cycles**
  (`IsCycleEdgeSet`, `singleEdges`, `isCycleEdgeSet_singleEdges_of_isDoubleLocalThreading`,
  `exists_isDoubleLocalThreading_of_isCycleEdgeSet`,
  `exists_vertexDisjointCycles_of_isCycleEdgeSet`,
  `exists_isDoubleLocalThreading_iff_exists_vertexDisjointCycles`): in any graph with `δ(G) ≥ 2`,
  double threadings of length `2m - L` correspond 1:1 to families of pairwise vertex-disjoint simple
  cycles of total length `L`, matching the Lemma 3.4 upper bound.
- **Algorithm 2 (`alg:vertex-disjoint-cycles`)** (`DoubleVert`, `doubleGraph`, `doubleWeight`,
  `doubleMatchingWeight`, `doubleMatchingEdges`, `doubleLocalOfMatching`): the auxiliary weighted
  graph `G'` built from `K_{d(v), d(v)}` gadgets `(D_v^-, D_v^+)` with one extra zero-weight edge
  in each `D_v^-` and unit-weight edges linking `D_u^+` to `D_v^+` along `uv ∈ E(G)`.
- **Correctness of Algorithm 2** (`isCycleEdgeSet_doubleMatchingEdges`,
  `doubleMatchingWeight_eq_card`, `exists_doubleMatching_of_isCycleEdgeSet`,
  `exists_doubleMatching_iff_exists_vertexDisjointCycles`,
  `exists_doubleMatching_iff_exists_doubleLocalThreading`,
  `isOptimalDoubleLocalThreading_of_maxWeight_doubleMatching`,
  `cubic_isOptimalLocalThreading_of_maxWeight_doubleMatching`): perfect matchings of weight `L` in
  `G'` correspond 1:1 to vertex-disjoint cycle families of total length `L`, and maximum-weight
  perfect matchings solve Double Threading (and hence Optimal Threading on cubic graphs).
  Exact vertex/edge counts of `G'` and de Caen's inequality appear in `DoubleThreadingSize.lean`.
-/

public section

namespace Papers.arxiv_2309_10122

section CycleEdgeSets

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A subset `S ⊆ E(G)` is a `{0, 2}`-degree cycle edge set if every vertex of `G` is incident to
either `0` or `2` edges of `S`. -/
def IsCycleEdgeSet (S : Finset (Sym2 V)) : Prop :=
  S ⊆ G.edgeFinset ∧
    ∀ v : V,
      ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card = 0 ∨
      ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card = 2

/-- The set of single-threaded edges of `G` under a threading `x`. -/
def singleEdges (x : Sym2 V → ℕ) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ x e = 1

/-- In any double local threading of a graph with `δ(G) ≥ 2`, the set of single-threaded edges is a
`{0, 2}`-degree cycle edge set, and `localLength G x = 2m - |singleEdges G x|`. -/
theorem isCycleEdgeSet_singleEdges_of_isDoubleLocalThreading
    (hmin : ∀ v : V, 2 ≤ G.degree v) (x : Sym2 V → ℕ) (hx : IsDoubleLocalThreading G x) :
    IsCycleEdgeSet G (singleEdges G x) ∧
      localLength G x + (singleEdges G x).card = 2 * G.edgeFinset.card ∧
      localLength G x = 2 * G.edgeFinset.card - (singleEdges G x).card := by
  obtain ⟨hloc, hle2⟩ := (isDoubleLocalThreading_iff G x).1 hx
  have hx12 : ∀ e ∈ G.edgeFinset, x e = 1 ∨ x e = 2 := by
    intro e he
    rcases e with ⟨u, v⟩
    have huv : G.Adj u v := (SimpleGraph.mem_edgeFinset).1 he
    have h1 : 1 ≤ x s(u, v) := hloc.c1 u v huv
    have h2 : x s(u, v) ≤ 2 := hle2 s(u, v) ((SimpleGraph.mem_edgeFinset).1 he)
    change x s(u, v) = 1 ∨ x s(u, v) = 2
    omega
  have hsub : singleEdges G x ⊆ G.edgeFinset := Finset.filter_subset _ _
  have hdeg : ∀ v : V,
      ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ singleEdges G x).card = 0 ∨
      ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ singleEdges G x).card = 2 := by
    intro v
    set S₁ := (G.neighborFinset v).filter fun u ↦ s(u, v) ∈ singleEdges G x
    set S₂ := (G.neighborFinset v).filter fun u ↦ s(u, v) ∉ singleEdges G x
    have hsum1 : ∑ u ∈ S₁, x s(u, v) = S₁.card := by
      have : ∀ u ∈ S₁, x s(u, v) = 1 := fun u hu ↦
        (Finset.mem_filter.1 (Finset.mem_filter.1 hu).2).2
      rw [Finset.sum_congr rfl this]; simp
    have hsum2 : ∑ u ∈ S₂, x s(u, v) = 2 * S₂.card := by
      have : ∀ u ∈ S₂, x s(u, v) = 2 := by
        intro u hu
        have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).1 (Finset.mem_filter.1 hu).1
        have he : s(u, v) ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).2 hadj.symm
        have hne1 : x s(u, v) ≠ 1 := fun h1 ↦
          (Finset.mem_filter.1 hu).2 (Finset.mem_filter.2 ⟨he, h1⟩)
        rcases hx12 s(u, v) he with h1 | h2
        · exact absurd h1 hne1
        · exact h2
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    have hsum_tot : ∑ u ∈ G.neighborFinset v, x s(u, v) = S₁.card + 2 * S₂.card := by
      rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
        (fun u ↦ s(u, v) ∈ singleEdges G x) (fun u ↦ x s(u, v)), hsum1, hsum2]
    have hcard_tot : S₁.card + S₂.card = G.degree v := by
      have h := Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
        (fun u ↦ s(u, v) ∈ singleEdges G x) (fun _ ↦ (1 : ℕ))
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using h
    have heven := hloc.c2 v
    have hc4 := hloc.c4 v
    have hdv := hmin v
    rcases heven with ⟨k, hk⟩
    omega
  have hlen_add : localLength G x + (singleEdges G x).card = 2 * G.edgeFinset.card := by
    rw [localLength_eq]
    have hsplit := (Finset.sum_filter_add_sum_filter_not G.edgeFinset
      (fun e ↦ x e = 1) x).symm
    have h1 : ∑ e ∈ G.edgeFinset.filter (fun e ↦ x e = 1), x e = (singleEdges G x).card := by
      have : ∀ e ∈ singleEdges G x, x e = 1 := fun e he ↦ (Finset.mem_filter.1 he).2
      change ∑ e ∈ singleEdges G x, x e = (singleEdges G x).card
      rw [Finset.sum_congr rfl this]; simp
    have h2 : ∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ x e = 1), x e =
        2 * (G.edgeFinset.filter (fun e ↦ ¬ x e = 1)).card := by
      have : ∀ e ∈ G.edgeFinset.filter (fun e ↦ ¬ x e = 1), x e = 2 := by
        intro e he
        rcases Finset.mem_filter.1 he with ⟨heG, hne1⟩
        rcases hx12 e heG with h1 | h2
        · exact absurd h1 hne1
        · exact h2
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    have hcard_tot : (singleEdges G x).card +
        (G.edgeFinset.filter (fun e ↦ ¬ x e = 1)).card = G.edgeFinset.card := by
      have h := Finset.sum_filter_add_sum_filter_not G.edgeFinset
        (fun e ↦ x e = 1) (fun _ ↦ (1 : ℕ))
      simpa [singleEdges] using h
    rw [hsplit, h1, h2]
    omega
  exact ⟨⟨hsub, hdeg⟩, hlen_add, by omega⟩

/-- Conversely, every `{0, 2}`-degree cycle edge set `S` in a graph with `δ(G) ≥ 2` induces a
double local threading assigning `1` to edges in `S` and `2` to edges outside `S`. -/
theorem exists_isDoubleLocalThreading_of_isCycleEdgeSet
    (hmin : ∀ v : V, 2 ≤ G.degree v) (S : Finset (Sym2 V)) (hS : IsCycleEdgeSet G S) :
    ∃ x : Sym2 V → ℕ,
      IsDoubleLocalThreading G x ∧
      singleEdges G x = S ∧
      localLength G x + S.card = 2 * G.edgeFinset.card ∧
      localLength G x = 2 * G.edgeFinset.card - S.card := by
  let x : Sym2 V → ℕ := fun e ↦ if e ∈ S then 1 else 2
  have hsum_v : ∀ v : V, ∑ u ∈ G.neighborFinset v, x s(u, v) +
      ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card = 2 * G.degree v := by
    intro v
    have hsplit := (Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
      (fun u ↦ s(u, v) ∈ S) (fun u ↦ x s(u, v))).symm
    have h1 : ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ S), x s(u, v) =
        ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card := by
      have : ∀ u ∈ (G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ S), x s(u, v) = 1 :=
        fun u hu ↦ by simp [x, (Finset.mem_filter.1 hu).2]
      rw [Finset.sum_congr rfl this]; simp
    have h2 : ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ s(u, v) ∉ S), x s(u, v) =
        2 * ((G.neighborFinset v).filter fun u ↦ s(u, v) ∉ S).card := by
      have : ∀ u ∈ (G.neighborFinset v).filter (fun u ↦ s(u, v) ∉ S), x s(u, v) = 2 :=
        fun u hu ↦ by simp [x, (Finset.mem_filter.1 hu).2]
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    have hcard_tot : ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card +
        ((G.neighborFinset v).filter fun u ↦ s(u, v) ∉ S).card = G.degree v := by
      have h := Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
        (fun u ↦ s(u, v) ∈ S) (fun _ ↦ (1 : ℕ))
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using h
    rw [hsplit, h1, h2]
    omega
  have hx_loc : IsLocalThreading G x :=
    { c1 := fun u v _ ↦ by dsimp [x]; split_ifs <;> omega
      c2 := fun v ↦ by
        have hsv := hsum_v v
        rcases hS.2 v with h0 | h2
        · exact ⟨G.degree v, by omega⟩
        · exact ⟨G.degree v - 1, by have := hmin v; omega⟩
      c3 := fun u v huv ↦ by
        have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 huv.symm
        have htot : x s(u, v) + ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) =
            ∑ w ∈ G.neighborFinset v, x s(w, v) :=
          Finset.add_sum_erase (G.neighborFinset v) (fun w ↦ x s(w, v)) hu
        have hsv := hsum_v v
        have hdv := hmin v
        rcases hS.2 v with h0 | h2
        · have hxle : x s(u, v) ≤ 2 := by dsimp [x]; split_ifs <;> omega
          omega
        · by_cases hmem : s(u, v) ∈ S
          · have hxu : x s(u, v) = 1 := by simp [x, hmem]
            omega
          · have hxu : x s(u, v) = 2 := by simp [x, hmem]
            have hd3 : 3 ≤ G.degree v := by
              have hcard_pos : 2 < (G.neighborFinset v).card := by
                have hss : (G.neighborFinset v).filter (fun w ↦ s(w, v) ∈ S) ⊂
                    G.neighborFinset v :=
                  Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun hEq ↦ by
                    have : u ∈ (G.neighborFinset v).filter (fun w ↦ s(w, v) ∈ S) :=
                      hEq.symm ▸ hu
                    exact hmem (Finset.mem_filter.1 this).2⟩
                have := Finset.card_lt_card hss
                omega
              rwa [SimpleGraph.card_neighborFinset_eq_degree] at hcard_pos
            omega
      c4 := fun v ↦ by
        have hsv := hsum_v v
        have hdv := hmin v
        rcases hS.2 v with h0 | h2 <;> omega }
  have hxD : IsDoubleLocalThreading G x :=
    (isDoubleLocalThreading_iff G x).2 ⟨hx_loc, fun e _ ↦ by dsimp [x]; split_ifs <;> omega⟩
  have hsingle : singleEdges G x = S := by
    ext e
    simp only [singleEdges, Finset.mem_filter, x]
    constructor
    · rintro ⟨_, h1⟩
      by_contra hne
      simp [hne] at h1
    · intro hmem
      exact ⟨hS.1 hmem, by simp [hmem]⟩
  obtain ⟨_, hadd, hsub⟩ := isCycleEdgeSet_singleEdges_of_isDoubleLocalThreading G hmin x hxD
  rw [hsingle] at hadd hsub
  exact ⟨x, hxD, hsingle, hadd, hsub⟩

/-- A graph walk that starts in a subset `A` and ends outside `A` contains an edge leaving `A`. -/
private lemma exists_step_leaving_set {W : Type*} {H : SimpleGraph W} {A : Set W}
    {u v : W} (p : H.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ a b : W, a ∈ A ∧ b ∉ A ∧ H.Adj a b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab rest ih =>
    by_cases hb : b ∈ A
    · exact ih hb hv
    · exact ⟨a, b, hu, hb, hab⟩

/-- Injective graph homomorphisms preserve `Walk.IsCycle`. -/
private lemma walk_isCycle_map_of_injective {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (f : H₁ →g H₂) (hf : Function.Injective f)
    {v : W₁} {p : H₁.Walk v v} (hp : p.IsCycle) : (p.map f).IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.edges_map]
    exact hp.isTrail.edges_nodup.map (Sym2.map.injective hf)
  · intro hnil
    exact hp.ne_nil (by cases p with | nil => rfl | cons _ _ => cases hnil)
  · cases p with
    | nil => exact absurd rfl hp.ne_nil
    | cons _ rest =>
      simpa [SimpleGraph.Walk.support_map] using hp.support_nodup.map hf

/-- Every `{0, 2}`-degree cycle edge set `S ⊆ E(G)` decomposes into a finite family of pairwise
vertex-disjoint simple cycles in `G` whose union of edge sets is `S` and whose total length is
`S.card`. -/
theorem exists_vertexDisjointCycles_of_isCycleEdgeSet (S : Finset (Sym2 V))
    (hS : IsCycleEdgeSet G S) :
    ∃ (k : ℕ) (start : Fin k → V) (cyc : (i : Fin k) → G.Walk (start i) (start i)),
      (∀ i, (cyc i).IsCycle) ∧
      (Pairwise fun i j ↦ Disjoint (cyc i).support.toFinset (cyc j).support.toFinset) ∧
      Finset.univ.biUnion (fun i ↦ (cyc i).edges.toFinset) = S ∧
      ∑ i : Fin k, (cyc i).length = S.card := by
  classical
  -- Subgraph `H_S ≤ G` spanned by the edge set `S`.
  let HS : SimpleGraph V :=
    { Adj := fun u v ↦ s(u, v) ∈ S
      symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun v h ↦ G.loopless.irrefl v ((SimpleGraph.mem_edgeFinset).1 (hS.1 h))⟩ }
  have hHS_le : HS ≤ G := fun u v h ↦ (SimpleGraph.mem_edgeFinset).1 (hS.1 h)
  have hHS_deg : ∀ v : V, HS.degree v = ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, HS]
    constructor
    · intro h
      have hG : G.Adj v u := hHS_le h
      exact ⟨hG, by rwa [Sym2.eq_swap]⟩
    · rintro ⟨_, h⟩
      rwa [Sym2.eq_swap]
  have hHS_deg02 : ∀ v : V, HS.degree v = 0 ∨ HS.degree v = 2 := by
    intro v; rw [hHS_deg v]; exact hS.2 v
  -- Active connected components of `HS` are those containing at least one degree-2 vertex.
  let ActiveComp := {C : HS.ConnectedComponent // ∃ v : V, v ∈ C.supp ∧ HS.degree v = 2}
  -- Every vertex in an active component has `HS`-degree `2`.
  have hactive_deg : ∀ (c : ActiveComp) (u : c.1.supp), HS.degree u.1 = 2 := by
    intro c u
    rcases c.2 with ⟨v₀, hv₀, hdv₀⟩
    by_cases huv : u.1 = v₀
    · rwa [huv]
    · have hreach : HS.Reachable u.1 v₀ := by
        have hv₀_eq : HS.connectedComponentMk v₀ = c.1 := hv₀
        have hu_eq : HS.connectedComponentMk u.1 = c.1 := u.2
        exact SimpleGraph.ConnectedComponent.exact (hu_eq.trans hv₀_eq.symm)
      obtain ⟨w⟩ := hreach
      obtain ⟨a, ha_adj⟩ : ∃ a : V, HS.Adj u.1 a := by
        cases w with
        | nil => exact absurd rfl huv
        | cons hadj _ => exact ⟨_, hadj⟩
      have hpos : 0 < HS.degree u.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.2 ⟨a, (SimpleGraph.mem_neighborFinset HS u.1 a).2 ha_adj⟩
      rcases hHS_deg02 u.1 with h0 | h2
      · omega
      · exact h2
  -- For each active component `c`, extract a simple cycle in `G` covering all vertices and edges
  -- of `c`.
  have hcomp_cycle : ∀ c : ActiveComp,
      ∃ (v : V) (p : G.Walk v v),
        p.IsCycle ∧
        (∀ u : V, u ∈ p.support ↔ u ∈ c.1.supp) ∧
        (∀ a b : V, s(a, b) ∈ p.edges ↔ HS.Adj a b ∧ a ∈ c.1.supp) := by
    intro c
    let K : SimpleGraph c.1.supp := HS.induce c.1.supp
    have hK_nonempty : Nonempty c.1.supp := by
      rcases c.2 with ⟨v₀, hv₀, _⟩
      exact ⟨⟨v₀, hv₀⟩⟩
    have hK_deg : ∀ u : c.1.supp, K.degree u = 2 := by
      intro u
      have hbij : (K.neighborFinset u).card = (HS.neighborFinset u.1).card := by
        refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
        · intro w hw
          exact (SimpleGraph.mem_neighborFinset HS u.1 w.1).2
            ((SimpleGraph.mem_neighborFinset K u w).1 hw)
        · intro w₁ _ w₂ _ hEq; exact Subtype.ext hEq
        · intro b hb
          have hadj : HS.Adj u.1 b := (SimpleGraph.mem_neighborFinset HS u.1 b).1 hb
          have hb_mem : b ∈ c.1.supp := by
            have hu_eq : HS.connectedComponentMk u.1 = c.1 := u.2
            have heq : HS.connectedComponentMk u.1 = HS.connectedComponentMk b :=
              SimpleGraph.ConnectedComponent.eq.2 hadj.reachable
            exact heq.symm.trans hu_eq
          exact ⟨⟨b, hb_mem⟩, (SimpleGraph.mem_neighborFinset K u ⟨b, hb_mem⟩).2 hadj, rfl⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij,
        SimpleGraph.card_neighborFinset_eq_degree, hactive_deg c u]
    obtain ⟨u₀, q, hq⟩ := exists_isCycle_of_minDegree_two K (fun u ↦ by rw [hK_deg u])
    -- Every edge incident to a vertex in `q.support` belongs to `q.edges`.
    have hall_inc : ∀ a b : c.1.supp, a ∈ q.support → K.Adj a b → s(a, b) ∈ q.edges := by
      intro a b ha hab
      have hfilt_card : ((K.neighborFinset a).filter fun z ↦ s(z, a) ∈ q.edges).card = 2 := by
        rw [card_incident_edges_isCycle K q hq a]
        simp [ha]
      have hEq : (K.neighborFinset a).filter (fun z ↦ s(z, a) ∈ q.edges) = K.neighborFinset a :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hK_deg a, hfilt_card])
      have hb_in : b ∈ (K.neighborFinset a).filter (fun z ↦ s(z, a) ∈ q.edges) := by
        rw [hEq]
        exact (SimpleGraph.mem_neighborFinset K a b).2 hab
      rw [Sym2.eq_swap]
      exact (Finset.mem_filter.1 hb_in).2
    -- Since `K` is connected, `q.support` contains every vertex of `c.1.supp`.
    have hK_conn : ∀ u w : c.1.supp, K.Reachable u w := by
      intro u w
      have hreach : HS.Reachable u.1 w.1 :=
        SimpleGraph.ConnectedComponent.exact (u.2.trans w.2.symm)
      obtain ⟨pw⟩ := hreach
      have hlift : ∀ {x y : V} (pw : HS.Walk x y) (hx : x ∈ c.1.supp),
          ∃ hy : y ∈ c.1.supp, K.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y pw
        induction pw with
        | nil => intro hx; exact ⟨hx, SimpleGraph.Reachable.refl _⟩
        | @cons x y z hxy rest ih =>
          intro hx
          have hy : y ∈ c.1.supp :=
            (SimpleGraph.ConnectedComponent.eq.2 hxy.reachable).symm.trans hx
          obtain ⟨hz, hrest⟩ := ih hy
          exact ⟨hz, SimpleGraph.Reachable.trans
            (SimpleGraph.Adj.reachable (show K.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)) hrest⟩
      obtain ⟨_, hr⟩ := hlift pw u.2
      exact hr
    have hall_verts : ∀ w : c.1.supp, w ∈ q.support := by
      intro w
      by_contra hw
      obtain ⟨pw⟩ := hK_conn u₀ w
      obtain ⟨a, b, ha, hb, hab⟩ :=
        exists_step_leaving_set (A := {z : c.1.supp | z ∈ q.support}) pw
          (SimpleGraph.Walk.start_mem_support q) hw
      have hmem := hall_inc a b ha hab
      exact hb (q.snd_mem_support_of_mem_edges hmem)
    -- Map `q` to `G` via the injective homomorphism `K →g HS →g G`.
    let f : K →g G :=
      (SimpleGraph.Hom.ofLE hHS_le).comp (SimpleGraph.Embedding.induce c.1.supp).toHom
    have hf_inj : Function.Injective f := Subtype.val_injective
    refine ⟨f u₀, q.map f, walk_isCycle_map_of_injective f hf_inj hq, ?_, ?_⟩
    · intro u
      rw [SimpleGraph.Walk.support_map, List.mem_map]
      constructor
      · rintro ⟨w, _, rfl⟩; exact w.2
      · intro hu; exact ⟨⟨u, hu⟩, hall_verts ⟨u, hu⟩, rfl⟩
    · intro a b
      rw [SimpleGraph.Walk.edges_map, List.mem_map]
      constructor
      · rintro ⟨e, he, hEq⟩
        rcases e with ⟨x, y⟩
        have hxy : K.Adj x y := q.adj_of_mem_edges he
        change s(f x, f y) = s(a, b) at hEq
        rcases Sym2.eq_iff.1 hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hxy, x.2⟩
        · exact ⟨hxy.symm, y.2⟩
      · rintro ⟨hab, ha⟩
        have hb : b ∈ c.1.supp :=
          (SimpleGraph.ConnectedComponent.eq.2 hab.reachable).symm.trans ha
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hall_inc ⟨a, ha⟩ ⟨b, hb⟩ (hall_verts _) hab, rfl⟩
  choose vComp cycComp hcycComp hsuppComp hedgesComp using hcomp_cycle
  let k := Fintype.card ActiveComp
  let eIdx : Fin k ≃ ActiveComp := (Fintype.equivFin ActiveComp).symm
  refine ⟨k, fun i ↦ vComp (eIdx i), fun i ↦ cycComp (eIdx i),
    fun i ↦ hcycComp (eIdx i), ?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    have h1 : u ∈ (eIdx i).1.supp := (hsuppComp (eIdx i) u).1 (List.mem_toFinset.1 hui)
    have h2 : u ∈ (eIdx j).1.supp := (hsuppComp (eIdx j) u).1 (List.mem_toFinset.1 huj)
    have hEq : (eIdx i).1 = (eIdx j).1 := h1.symm.trans h2
    exact hij (eIdx.injective (Subtype.ext hEq))
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    rcases e with ⟨a, b⟩
    constructor
    · rintro ⟨i, hi⟩
      exact ((hedgesComp (eIdx i) a b).1 hi).1
    · intro hab
      have hda_pos : 0 < HS.degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.2 ⟨b, (SimpleGraph.mem_neighborFinset HS a b).2 hab⟩
      have hda2 : HS.degree a = 2 := by
        rcases hHS_deg02 a with h0 | h2 <;> omega
      let c : ActiveComp := ⟨HS.connectedComponentMk a, ⟨a, rfl, hda2⟩⟩
      refine ⟨eIdx.symm c, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact (hedgesComp c a b).2 ⟨hab, rfl⟩
  · have hdisj_e : Pairwise fun i j : Fin k ↦
        Disjoint (cycComp (eIdx i)).edges.toFinset (cycComp (eIdx j)).edges.toFinset := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro e hei hej
      rcases e with ⟨a, b⟩
      have h1 : a ∈ (eIdx i).1.supp := ((hedgesComp (eIdx i) a b).1 (List.mem_toFinset.1 hei)).2
      have h2 : a ∈ (eIdx j).1.supp := ((hedgesComp (eIdx j) a b).1 (List.mem_toFinset.1 hej)).2
      exact hij (eIdx.injective (Subtype.ext (h1.symm.trans h2)))
    have hbiU_eq : Finset.univ.biUnion (fun i : Fin k ↦ (cycComp (eIdx i)).edges.toFinset) = S := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      rcases e with ⟨a, b⟩
      constructor
      · rintro ⟨i, hi⟩; exact ((hedgesComp (eIdx i) a b).1 hi).1
      · intro hab
        have hda_pos : 0 < HS.degree a := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.2 ⟨b, (SimpleGraph.mem_neighborFinset HS a b).2 hab⟩
        have hda2 : HS.degree a = 2 := by
          rcases hHS_deg02 a with h0 | h2 <;> omega
        let c : ActiveComp := ⟨HS.connectedComponentMk a, ⟨a, rfl, hda2⟩⟩
        refine ⟨eIdx.symm c, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact (hedgesComp c a b).2 ⟨hab, rfl⟩
    rw [← hbiU_eq, Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_e hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.toFinset_card_of_nodup (hcycComp (eIdx i)).isTrail.edges_nodup,
      SimpleGraph.Walk.length_edges]

/-- Section 5.2 (`main.tex:748`): a `{0, 2}`-degree cycle edge set of size `L` exists if and only if
a family of pairwise vertex-disjoint simple cycles of total length `L` exists. -/
theorem exists_isCycleEdgeSet_iff_exists_vertexDisjointCycles (L : ℕ) :
    (∃ S : Finset (Sym2 V), IsCycleEdgeSet G S ∧ S.card = L) ↔
    (∃ (k : ℕ) (start : Fin k → V) (cyc : (i : Fin k) → G.Walk (start i) (start i)),
      (∀ i, (cyc i).IsCycle) ∧
      (Pairwise fun i j ↦ Disjoint (cyc i).support.toFinset (cyc j).support.toFinset) ∧
      ∑ i : Fin k, (cyc i).length = L) := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨k, start, cyc, hcyc, hdisj, _, hsum⟩ :=
      exists_vertexDisjointCycles_of_isCycleEdgeSet G S hS
    exact ⟨k, start, cyc, hcyc, hdisj, hsum⟩
  · rintro ⟨k, start, cyc, hcyc, hdisj, hsum⟩
    let S : Finset (Sym2 V) := Finset.univ.biUnion fun i : Fin k ↦ (cyc i).edges.toFinset
    have hS_sub : S ⊆ G.edgeFinset := by
      intro e he
      rcases Finset.mem_biUnion.1 he with ⟨i, _, hi⟩
      exact (SimpleGraph.mem_edgeFinset).2 ((cyc i).edges_subset_edgeSet (List.mem_toFinset.1 hi))
    have hS_disj : Pairwise fun i j : Fin k ↦
        Disjoint (cyc i).edges.toFinset (cyc j).edges.toFinset := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro e hei hej
      rcases e with ⟨a, b⟩
      have ha1 : a ∈ (cyc i).support.toFinset :=
        List.mem_toFinset.2 ((cyc i).fst_mem_support_of_mem_edges (List.mem_toFinset.1 hei))
      have ha2 : a ∈ (cyc j).support.toFinset :=
        List.mem_toFinset.2 ((cyc j).fst_mem_support_of_mem_edges (List.mem_toFinset.1 hej))
      exact Finset.disjoint_left.1 (hdisj hij) ha1 ha2
    have hS_card : S.card = L := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hS_disj hij), ← hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [List.toFinset_card_of_nodup (hcyc i).isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
    have hS_deg : ∀ v : V,
        ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card = 0 ∨
        ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card = 2 := by
      intro v
      by_cases hv : ∃ i : Fin k, v ∈ (cyc i).support
      · rcases hv with ⟨i, hvi⟩
        right
        have huniq : ∀ j : Fin k, v ∈ (cyc j).support → j = i := by
          intro j hvj
          by_contra hji
          exact Finset.disjoint_left.1 (hdisj hji) (List.mem_toFinset.2 hvj)
            (List.mem_toFinset.2 hvi)
        have hfilt : (G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ S) =
            (G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ (cyc i).edges) := by
          ext u
          simp only [Finset.mem_filter, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
            List.mem_toFinset]
          constructor
          · rintro ⟨hu, j, hj⟩
            rw [huniq j ((cyc j).snd_mem_support_of_mem_edges hj)] at hj
            exact ⟨hu, hj⟩
          · rintro ⟨hu, hi⟩; exact ⟨hu, i, hi⟩
        rw [hfilt, card_incident_edges_isCycle G (cyc i) (hcyc i) v]
        simp [hvi]
      · push Not at hv
        left
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ hmem
        rcases Finset.mem_biUnion.1 hmem with ⟨i, _, hi⟩
        exact hv i ((cyc i).snd_mem_support_of_mem_edges (List.mem_toFinset.1 hi))
    exact ⟨S, ⟨hS_sub, hS_deg⟩, hS_card⟩

/-- Section 5.2 (`main.tex:748`): in any graph with `δ(G) ≥ 2`, double local threadings of length
`2m - L` correspond 1:1 to families of pairwise vertex-disjoint simple cycles of total length `L`,
matching the Lemma 3.4 upper bound. -/
theorem exists_isDoubleLocalThreading_iff_exists_vertexDisjointCycles
    (hmin : ∀ v : V, 2 ≤ G.degree v) (L : ℕ) :
    (∃ x : Sym2 V → ℕ,
      IsDoubleLocalThreading G x ∧ localLength G x + L = 2 * G.edgeFinset.card) ↔
    (∃ (k : ℕ) (start : Fin k → V) (cyc : (i : Fin k) → G.Walk (start i) (start i)),
      (∀ i, (cyc i).IsCycle) ∧
      (Pairwise fun i j ↦ Disjoint (cyc i).support.toFinset (cyc j).support.toFinset) ∧
      ∑ i : Fin k, (cyc i).length = L) := by
  rw [← exists_isCycleEdgeSet_iff_exists_vertexDisjointCycles G L]
  constructor
  · rintro ⟨x, hx, hlen⟩
    obtain ⟨hS, hadd, _⟩ := isCycleEdgeSet_singleEdges_of_isDoubleLocalThreading G hmin x hx
    exact ⟨singleEdges G x, hS, by omega⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨x, hx, _, hadd, _⟩ := exists_isDoubleLocalThreading_of_isCycleEdgeSet G hmin S hS
    exact ⟨x, hx, hadd⟩

end CycleEdgeSets

section DoubleGraphDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertex type of the auxiliary weighted graph `G'` in Algorithm 2 (`alg:vertex-disjoint-cycles`,
`main.tex:750–765`):
- `neg v i` represents the `i`-th vertex of `D_v^-` (`0 ≤ i < d(v)`);
- `pos v u h` represents the vertex of `D_v^+` associated with incident edge `vu ∈ E(G)`. -/
inductive DoubleVert : Type _
  | neg (v : V) (i : Fin (G.degree v))
  | pos (v u : V) (h : G.Adj v u)

/-- Explicit equivalence between `DoubleVert G` and its sigma-sum decomposition. -/
def doubleVertEquiv :
    DoubleVert G ≃
      ((v : V) × Fin (G.degree v)) ⊕
      ((v : V) × {u : V // G.Adj v u}) where
  toFun
    | .neg v i => Sum.inl ⟨v, i⟩
    | .pos v u h => Sum.inr ⟨v, ⟨u, h⟩⟩
  invFun
    | Sum.inl ⟨v, i⟩ => .neg v i
    | Sum.inr ⟨v, ⟨u, h⟩⟩ => .pos v u h
  left_inv
    | .neg _ _ => rfl
    | .pos _ _ _ => rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨_, ⟨_, _⟩⟩ => rfl

/-- Evaluation of `(doubleVertEquiv G).symm` on `Sum.inl`. -/
theorem doubleVertEquiv_symm_inl (v : V) (i : Fin (G.degree v)) :
    (doubleVertEquiv G).symm (Sum.inl ⟨v, i⟩) = .neg v i := by
  rfl

/-- Evaluation of `(doubleVertEquiv G).symm` on `Sum.inr`. -/
theorem doubleVertEquiv_symm_inr (v : V) (p : {u : V // G.Adj v u}) :
    (doubleVertEquiv G).symm (Sum.inr ⟨v, p⟩) = .pos v p.1 p.2 := by
  rfl

/-- Decidable equality on `DoubleVert G`. -/
instance instDecidableEqDoubleVert [DecidableEq V] : DecidableEq (DoubleVert G) :=
  (doubleVertEquiv G).decidableEq

/-- `Fintype` instance on `DoubleVert G`. -/
noncomputable instance instFintypeDoubleVert : Fintype (DoubleVert G) :=
  Fintype.ofEquiv _ (doubleVertEquiv G).symm

/-- Adjacency predicate of `G'` in Algorithm 2 (`main.tex:758–760`):
- Step 1(a): complete bipartite edges between `D_v^-` (`neg v i`) and `D_v^+` (`pos v u h`);
- Step 1(b): unit-weight edges linking `pos u v h` to `pos v u h.symm` for each `uv ∈ E(G)`;
- Step 1(c): one zero-weight edge in `D_v^-` connecting `neg v 0` and `neg v 1` (whenever
  `d(v) ≥ 2`). -/
def doubleGraphAdj : DoubleVert G → DoubleVert G → Prop
  | .neg v _, .pos v' _ _ => v = v'
  | .pos v' _ _, .neg v _ => v = v'
  | .neg v i, .neg v' j =>
      v = v' ∧ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
  | .pos v u _, .pos v' u' _ => v = u' ∧ u = v'

/-- The auxiliary graph `G'` of Algorithm 2 (`alg:vertex-disjoint-cycles`). -/
def doubleGraph : SimpleGraph (DoubleVert G) where
  Adj := doubleGraphAdj G
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> simp only [doubleGraphAdj] at h ⊢
    · rcases h with ⟨rfl, h1 | h2⟩
      · exact ⟨rfl, Or.inr ⟨h1.2, h1.1⟩⟩
      · exact ⟨rfl, Or.inl ⟨h2.2, h2.1⟩⟩
    · exact h
    · exact h
    · exact ⟨h.2.symm, h.1.symm⟩⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | neg v i =>
      simp only [doubleGraphAdj] at h
      rcases h.2 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega
    | pos v u huv =>
      simp only [doubleGraphAdj] at h
      exact G.ne_of_adj huv h.1⟩

/-- Adjacency between two `D_v^-` vertices in `G'`. -/
theorem doubleGraph_adj_neg_neg (v₁ v₂ : V) (i₁ : Fin (G.degree v₁)) (i₂ : Fin (G.degree v₂)) :
    (doubleGraph G).Adj (.neg v₁ i₁) (.neg v₂ i₂) ↔
      v₁ = v₂ ∧ ((i₁.val = 0 ∧ i₂.val = 1) ∨ (i₁.val = 1 ∧ i₂.val = 0)) := by
  rfl

/-- Adjacency between a `D_v^-` vertex and a `D_v^+` vertex in `G'`. -/
theorem doubleGraph_adj_neg_pos (v₁ v₂ u₂ : V) (i₁ : Fin (G.degree v₁)) (h₂ : G.Adj v₂ u₂) :
    (doubleGraph G).Adj (.neg v₁ i₁) (.pos v₂ u₂ h₂) ↔ v₁ = v₂ := by
  rfl

/-- Adjacency between two `D^+` vertices in `G'`. -/
theorem doubleGraph_adj_pos_pos (v₁ u₁ v₂ u₂ : V) (h₁ : G.Adj v₁ u₁) (h₂ : G.Adj v₂ u₂) :
    (doubleGraph G).Adj (.pos v₁ u₁ h₁) (.pos v₂ u₂ h₂) ↔ v₁ = u₂ ∧ u₁ = v₂ := by
  rfl

/-- Decidable adjacency for `doubleGraph G`. -/
instance instDecidableRelDoubleGraph [DecidableEq V] : DecidableRel (doubleGraph G).Adj := by
  intro a b
  cases a with
  | neg v₁ i₁ =>
    cases b with
    | neg v₂ i₂ =>
      exact decidable_of_iff
        (v₁ = v₂ ∧ ((i₁.val = 0 ∧ i₂.val = 1) ∨ (i₁.val = 1 ∧ i₂.val = 0)))
        (doubleGraph_adj_neg_neg G v₁ v₂ i₁ i₂).symm
    | pos v₂ u₂ h₂ =>
      exact decidable_of_iff (v₁ = v₂) (doubleGraph_adj_neg_pos G v₁ v₂ u₂ i₁ h₂).symm
  | pos v₁ u₁ h₁ =>
    cases b with
    | neg v₂ i₂ =>
      exact decidable_of_iff (v₂ = v₁)
        ((doubleGraph_adj_neg_pos G v₂ v₁ u₁ i₂ h₁).symm.trans ((doubleGraph G).adj_comm _ _))
    | pos v₂ u₂ h₂ =>
      exact decidable_of_iff (v₁ = u₂ ∧ u₁ = v₂)
        (doubleGraph_adj_pos_pos G v₁ u₁ v₂ u₂ h₁ h₂).symm

/-- Edge-weight function on `G'` (Algorithm 2, `main.tex:758–760`): unit weight `1` on Step 1(b)
edges between `D_u^+` and `D_v^+`, and weight `0` on all edges inside each gadget `G_v`. -/
def doubleWeight (e : Sym2 (DoubleVert G)) : ℝ :=
  Sym2.lift
    ⟨fun a b ↦
      match a, b with
      | .pos _ _ _, .pos _ _ _ => 1
      | _, _ => 0,
    fun a b ↦ by cases a <;> cases b <;> rfl⟩ e

/-- Weight of a Step 1(b) edge `(pos u v, pos v' u')` in `G'` is `1`. -/
theorem doubleWeight_pos_pos (v₁ u₁ v₂ u₂ : V) (h₁ : G.Adj v₁ u₁) (h₂ : G.Adj v₂ u₂) :
    doubleWeight G s(.pos v₁ u₁ h₁, .pos v₂ u₂ h₂) = 1 := by
  rfl

/-- Weight of a Step 1(a) edge `(neg v₁ i, pos v₂ u₂ h₂)` in `G'` is `0`. -/
theorem doubleWeight_neg_pos (v₁ v₂ u₂ : V) (i : Fin (G.degree v₁)) (h₂ : G.Adj v₂ u₂) :
    doubleWeight G s(.neg v₁ i, .pos v₂ u₂ h₂) = 0 := by
  rfl

/-- Weight of a Step 1(c) edge `(neg v₁ i₁, neg v₂ i₂)` in `G'` is `0`. -/
theorem doubleWeight_neg_neg (v₁ v₂ : V) (i₁ : Fin (G.degree v₁)) (i₂ : Fin (G.degree v₂)) :
    doubleWeight G s(.neg v₁ i₁, .neg v₂ i₂) = 0 := by
  rfl

/-- Total weight of a subgraph (matching) `M` in `G'`. -/
noncomputable def doubleMatchingWeight (M : (doubleGraph G).Subgraph) : ℝ := by
  classical
  exact ∑ e ∈ M.edgeSet.toFinset, doubleWeight G e

/-- Unfolding formula for `doubleMatchingWeight`. -/
theorem doubleMatchingWeight_eq (M : (doubleGraph G).Subgraph) [Fintype M.edgeSet] :
    doubleMatchingWeight G M = ∑ e ∈ M.edgeSet.toFinset, doubleWeight G e := by
  classical
  unfold doubleMatchingWeight
  congr 1
  ext e
  simp

/-- Step 3 of Algorithm 2 (`main.tex:763`): the edge set `S ⊆ E(G)` corresponding to the
unit-weight edges of a matching `M` in `G'`. -/
noncomputable def doubleMatchingEdges [DecidableEq V] (M : (doubleGraph G).Subgraph) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦
    ∃ u v : V, ∃ h : G.Adj u v, e = s(u, v) ∧ M.Adj (.pos u v h) (.pos v u h.symm)

/-- Membership criterion for `doubleMatchingEdges G M`. -/
theorem mem_doubleMatchingEdges_iff [DecidableEq V] (M : (doubleGraph G).Subgraph) (u v : V) :
    s(u, v) ∈ doubleMatchingEdges G M ↔
      ∃ h : G.Adj u v, M.Adj (.pos u v h) (.pos v u h.symm) := by
  classical
  unfold doubleMatchingEdges
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨_, a, b, hab, hEq, hM⟩
    rcases Sym2.eq_iff.1 hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab, hM⟩
    · exact ⟨hab.symm, hM.symm⟩
  · rintro ⟨h, hM⟩
    exact ⟨h, u, v, h, rfl, hM⟩

/-- The double threading induced by a matching `M` of `G'`: single-thread edges in
`doubleMatchingEdges G M` and double-thread all remaining edges of `G`. -/
noncomputable def doubleLocalOfMatching [DecidableEq V] (M : (doubleGraph G).Subgraph) :
    Sym2 V → ℕ := by
  classical
  exact fun e ↦ if e ∈ doubleMatchingEdges G M then 1 else 2

end DoubleGraphDefs

section DoubleGraphCorrectness

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Forward direction of Algorithm 2 (`main.tex:774`): every perfect matching `M` of `G'` extracts a
`{0, 2}`-degree cycle edge set `doubleMatchingEdges G M ⊆ E(G)`. -/
theorem isCycleEdgeSet_doubleMatchingEdges (M : (doubleGraph G).Subgraph)
    (hM : M.IsPerfectMatching) :
    IsCycleEdgeSet G (doubleMatchingEdges G M) := by
  classical
  have hsub : doubleMatchingEdges G M ⊆ G.edgeFinset := by
    intro e he
    unfold doubleMatchingEdges at he
    exact (Finset.mem_filter.1 he).1
  refine ⟨hsub, fun v ↦ ?_⟩
  have hmatch := (SimpleGraph.Subgraph.isPerfectMatching_iff).1 hM
  choose mate hmate_adj hmate_uniq using hmatch
  have hmate_inv : ∀ w : DoubleVert G, mate (mate w) = w := fun w ↦
    (hmate_uniq (mate w) w (hmate_adj w).symm).symm
  -- Partition `D_v^+` into vertices matched across Step 1(b) edges and vertices matched to `D_v^-`.
  let PosV := {u : V // G.Adj v u}
  let posOut : Finset PosV := Finset.univ.filter fun p ↦
    M.Adj (.pos v p.1 p.2) (.pos p.1 v p.2.symm)
  let posIn : Finset PosV := Finset.univ.filter fun p ↦
    ¬ M.Adj (.pos v p.1 p.2) (.pos p.1 v p.2.symm)
  -- The cardinality of `posOut` equals the `doubleMatchingEdges`-degree of `v`.
  have hposOut_eq : posOut.card =
      ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ doubleMatchingEdges G M).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      have hMadj := (Finset.mem_filter.1 hp).2
      refine Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset G v p.1).2 p.2, ?_⟩
      exact (mem_doubleMatchingEdges_iff G M p.1 v).2 ⟨p.2.symm, hMadj.symm⟩
    · intro p₁ _ p₂ _ hEq; exact Subtype.ext hEq
    · intro u hu
      rcases Finset.mem_filter.1 hu with ⟨hnu, hmem⟩
      have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).1 hnu
      obtain ⟨huv, hMadj⟩ := (mem_doubleMatchingEdges_iff G M u v).1 hmem
      exact ⟨⟨u, hvu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hMadj.symm⟩, rfl⟩
  -- Every `p ∈ posIn` must have its mate in `D_v^-`.
  have hposIn_mate : ∀ p ∈ posIn,
      ∃ i : Fin (G.degree v), mate (.pos v p.1 p.2) = .neg v i := by
    intro p hp
    have hnot := (Finset.mem_filter.1 hp).2
    have hadj : (doubleGraph G).Adj (.pos v p.1 p.2) (mate (.pos v p.1 p.2)) :=
      M.adj_sub (hmate_adj _)
    cases hm : mate (.pos v p.1 p.2) with
    | neg v' i =>
      rw [hm, (doubleGraph G).adj_comm, doubleGraph_adj_neg_pos] at hadj
      subst hadj
      exact ⟨i, rfl⟩
    | pos v' u' h' =>
      rw [hm, doubleGraph_adj_pos_pos] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      have : M.Adj (.pos v p.1 p.2) (.pos p.1 v p.2.symm) := by
        simpa [hm] using hmate_adj (.pos v p.1 p.2)
      exact absurd this hnot
  -- Conversely, classify `D_v^-` vertices by whether they match to `D_v^+` or to another `D_v^-`.
  let negToPos : Finset (Fin (G.degree v)) := Finset.univ.filter fun i ↦
    ∃ p : PosV, mate (.neg v i) = .pos v p.1 p.2
  have hcard_bij : posIn.card = negToPos.card := by
    have hto : ∀ p ∈ posIn, ∃ i ∈ negToPos, mate (.pos v p.1 p.2) = .neg v i := by
      intro p hp
      obtain ⟨i, hi⟩ := hposIn_mate p hp
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, p, ?_⟩, hi⟩
      rw [← hi, hmate_inv]
    choose f hf_mem hf_eq using hto
    refine Finset.card_bij (fun p hp ↦ f p hp) (fun p hp ↦ hf_mem p hp) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 : mate (.pos v p₁.1 p₁.2) = mate (.pos v p₂.1 p₂.2) := by
        rw [hf_eq p₁ hp₁, hf_eq p₂ hp₂, hEq]
      have h2 := congrArg mate h1
      rw [hmate_inv, hmate_inv] at h2
      have hval : p₁.1 = p₂.1 := by injection h2
      exact Subtype.ext hval
    · intro i hi
      rcases (Finset.mem_filter.1 hi).2 with ⟨p, hp_eq⟩
      have hp_in : p ∈ posIn := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hbad ↦ ?_⟩
        have hEq1 : mate (.pos v p.1 p.2) = .pos p.1 v p.2.symm :=
          (hmate_uniq _ _ hbad).symm
        have hEq2 : mate (.pos v p.1 p.2) = .neg v i := by rw [← hp_eq, hmate_inv]
        rw [hEq1] at hEq2
        cases hEq2
      refine ⟨p, hp_in, ?_⟩
      have hEq1 := hf_eq p hp_in
      have hEq2 : mate (.pos v p.1 p.2) = .neg v i := by rw [← hp_eq, hmate_inv]
      rw [hEq1] at hEq2
      cases hEq2
      rfl
  have hpos_tot : posOut.card + posIn.card = G.degree v := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset PosV)
      (fun p ↦ M.Adj (.pos v p.1 p.2) (.pos p.1 v p.2.symm)) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    have hcard_pos : Fintype.card PosV = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun p _ ↦ p.1)
        (fun p _ ↦ (SimpleGraph.mem_neighborFinset G v p.1).2 p.2)
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_
      intro u hu
      exact ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩
    rw [hcard_pos] at h
    exact h
  -- Now split on whether the unique Step 1(c) edge `{0, 1}` in `D_v^-` is in `M`.
  by_cases h2 : 2 ≤ G.degree v
  · let i0 : Fin (G.degree v) := ⟨0, by omega⟩
    let i1 : Fin (G.degree v) := ⟨1, by omega⟩
    have hneg_compl : ∀ i : Fin (G.degree v), i ∉ negToPos →
        (i = i0 ∨ i = i1) ∧ M.Adj (.neg v i0) (.neg v i1) := by
      intro i hi
      have hadj : (doubleGraph G).Adj (.neg v i) (mate (.neg v i)) := M.adj_sub (hmate_adj _)
      cases hm : mate (.neg v i) with
      | pos v' u' h' =>
        rw [hm, doubleGraph_adj_neg_pos] at hadj
        subst hadj
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨u', h'⟩, hm⟩) hi
      | neg v' j =>
        rw [hm, doubleGraph_adj_neg_neg] at hadj
        rcases hadj with ⟨rfl, ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩⟩
        · have hi_eq : i = i0 := Fin.ext hi0
          have hj_eq : j = i1 := Fin.ext hj1
          have hMadj : M.Adj (.neg v i0) (.neg v i1) := by
            have h0 := hmate_adj (.neg v i)
            rw [hm, hi_eq, hj_eq] at h0
            exact h0
          exact ⟨Or.inl hi_eq, hMadj⟩
        · have hi_eq : i = i1 := Fin.ext hi1
          have hj_eq : j = i0 := Fin.ext hj0
          have hMadj : M.Adj (.neg v i1) (.neg v i0) := by
            have h0 := hmate_adj (.neg v i)
            rw [hm, hi_eq, hj_eq] at h0
            exact h0
          exact ⟨Or.inr hi_eq, hMadj.symm⟩
    by_cases h01 : M.Adj (.neg v i0) (.neg v i1)
    · right
      have hneg_eq :
          negToPos = Finset.univ.filter (fun i : Fin (G.degree v) ↦ i ≠ i0 ∧ i ≠ i1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          have hne0 : i ≠ i0 := by
            rintro rfl
            rcases (Finset.mem_filter.1 hi).2 with ⟨p, hp⟩
            have hEq := (hmate_uniq (.neg v i0) (.neg v i1) h01).symm
            rw [hp] at hEq; cases hEq
          have hne1 : i ≠ i1 := by
            rintro rfl
            rcases (Finset.mem_filter.1 hi).2 with ⟨p, hp⟩
            have hEq := (hmate_uniq (.neg v i1) (.neg v i0) h01.symm).symm
            rw [hp] at hEq; cases hEq
          exact ⟨hne0, hne1⟩
        · rintro ⟨hne0, hne1⟩
          by_contra hi
          rcases (hneg_compl i hi).1 with rfl | rfl
          · exact hne0 rfl
          · exact hne1 rfl
      have hcard_neg : negToPos.card + 2 = G.degree v := by
        rw [hneg_eq]
        have hcomp : (Finset.univ.filter fun i : Fin (G.degree v) ↦ ¬ (i ≠ i0 ∧ i ≠ i1)) =
            {i0, i1} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not,
            Finset.mem_insert, Finset.mem_singleton]
        have hpair : ({i0, i1} : Finset (Fin (G.degree v))).card = 2 :=
          Finset.card_pair (fun hEq ↦ by have := congrArg Fin.val hEq; simp [i0, i1] at this)
        have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (G.degree v)))
          (fun i ↦ i ≠ i0 ∧ i ≠ i1) (fun _ ↦ (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
          Fintype.card_fin] at htot
        rw [hcomp, hpair] at htot
        exact htot
      omega
    · left
      have hneg_univ : negToPos = Finset.univ := by
        ext i
        simp only [Finset.mem_univ, iff_true]
        by_contra hi
        exact h01 (hneg_compl i hi).2
      have hcard_neg : negToPos.card = G.degree v := by
        rw [hneg_univ, Finset.card_univ, Fintype.card_fin]
      omega
  · -- When `G.degree v < 2`, no Step 1(c) edge exists in `D_v^-`, so `negToPos = univ`.
    left
    have hneg_univ : negToPos = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      have hadj : (doubleGraph G).Adj (.neg v i) (mate (.neg v i)) := M.adj_sub (hmate_adj _)
      cases hm : mate (.neg v i) with
      | pos v' u' h' =>
        rw [hm, doubleGraph_adj_neg_pos] at hadj
        subst hadj
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨u', h'⟩, hm⟩
      | neg v' j =>
        rw [hm, doubleGraph_adj_neg_neg] at hadj
        have hi := i.isLt
        have hj := j.isLt
        rcases hadj with ⟨rfl, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ <;> omega
    have hcard_neg : negToPos.card = G.degree v := by
      rw [hneg_univ, Finset.card_univ, Fintype.card_fin]
    omega

/-- The weight of any perfect matching `M` of `G'` equals the number of edges in
`doubleMatchingEdges G M`. -/
theorem doubleMatchingWeight_eq_card (M : (doubleGraph G).Subgraph)
    (hM : M.IsPerfectMatching) :
    doubleMatchingWeight G M = ((doubleMatchingEdges G M).card : ℝ) := by
  classical
  rw [doubleMatchingWeight_eq]
  have hmatch := (SimpleGraph.Subgraph.isPerfectMatching_iff).1 hM
  let cost : DoubleVert G → ℝ
    | .neg _ _ => 0
    | .pos u v h => if M.Adj (.pos u v h) (.pos v u h.symm) then (1 / 2 : ℝ) else 0
  have hdecomp : ∀ a b : DoubleVert G, M.Adj a b → doubleWeight G s(a, b) = cost a + cost b := by
    intro a b hab
    have hG := M.adj_sub hab
    cases a with
    | neg v₁ i₁ =>
      cases b with
      | neg v₂ i₂ =>
        rw [doubleWeight_neg_neg]; simp [cost]
      | pos v₂ u₂ h₂ =>
        rw [doubleWeight_neg_pos]
        have hnot : ¬ M.Adj (.pos v₂ u₂ h₂) (.pos u₂ v₂ h₂.symm) := by
          intro hbad
          rcases hmatch (.pos v₂ u₂ h₂) with ⟨_, _, huniq⟩
          have h1 := huniq (.neg v₁ i₁) hab.symm
          have h2 := huniq (.pos u₂ v₂ h₂.symm) hbad
          rw [← h1] at h2
          cases h2
        simp [cost, hnot]
    | pos v₁ u₁ h₁ =>
      cases b with
      | neg v₂ i₂ =>
        rw [Sym2.eq_swap, doubleWeight_neg_pos]
        have hnot : ¬ M.Adj (.pos v₁ u₁ h₁) (.pos u₁ v₁ h₁.symm) := by
          intro hbad
          rcases hmatch (.pos v₁ u₁ h₁) with ⟨_, _, huniq⟩
          have h1 := huniq (.neg v₂ i₂) hab
          have h2 := huniq (.pos u₁ v₁ h₁.symm) hbad
          rw [← h1] at h2
          cases h2
        simp [cost, hnot]
      | pos v₂ u₂ h₂ =>
        rw [doubleWeight_pos_pos]
        rw [doubleGraph_adj_pos_pos] at hG
        rcases hG with ⟨rfl, rfl⟩
        have hba : M.Adj (.pos u₁ v₁ h₂) (.pos v₁ u₁ h₁) := hab.symm
        simp only [cost, hab, hba, ↓reduceIte]
        ring
  rw [sum_edgeSet_eq_sum_verts_of_isPerfectMatching M hM (doubleWeight G) cost hdecomp]
  -- Evaluate `∑ w, cost w` via `doubleVertEquiv G`.
  rw [← (doubleVertEquiv G).symm.sum_comp]
  rw [Fintype.sum_sum_type]
  have hneg_zero :
      ∑ x : (v : V) × Fin (G.degree v), cost ((doubleVertEquiv G).symm (Sum.inl x)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ rfl
  rw [hneg_zero, zero_add, Fintype.sum_sigma]
  have hpos_sum : ∑ v : V, ∑ p : {u : V // G.Adj v u},
      cost ((doubleVertEquiv G).symm (Sum.inr ⟨v, p⟩)) =
      (1 / 2 : ℝ) * ∑ v : V,
        (((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ doubleMatchingEdges G M).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 : ∑ p : {u : V // G.Adj v u}, cost (.pos v p.1 p.2) =
        (1 / 2 : ℝ) * ((Finset.univ.filter fun p : {u : V // G.Adj v u} ↦
          M.Adj (.pos v p.1 p.2) (.pos p.1 v p.2.symm)).card : ℝ) := by
      simp only [cost, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : (Finset.univ.filter fun p : {u : V // G.Adj v u} ↦
          M.Adj (.pos v p.1 p.2) (.pos p.1 v p.2.symm)).card =
        ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ doubleMatchingEdges G M).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_
      · intro p hp
        refine Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset G v p.1).2 p.2, ?_⟩
        exact (mem_doubleMatchingEdges_iff G M p.1 v).2 ⟨p.2.symm, (Finset.mem_filter.1 hp).2.symm⟩
      · intro u hu
        rcases Finset.mem_filter.1 hu with ⟨hnu, hmem⟩
        have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).1 hnu
        obtain ⟨_, hMadj⟩ := (mem_doubleMatchingEdges_iff G M u v).1 hmem
        exact ⟨⟨u, hvu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hMadj.symm⟩, rfl⟩
    change ∑ p : {u : V // G.Adj v u}, cost (.pos v p.1 p.2) = _
    rw [h1, h2]
  rw [hpos_sum]
  -- Handshaking on `doubleMatchingEdges G M ⊆ G.edgeFinset`: `∑_v d_S(v) = 2 * |S|`.
  let S := doubleMatchingEdges G M
  have hS_sub : S ⊆ G.edgeFinset := by
    intro e he; unfold S doubleMatchingEdges at he; exact (Finset.mem_filter.1 he).1
  have hhand : ∑ v : V, ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card = 2 * S.card := by
    have h1 : ∀ v : V, ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card =
        ∑ e ∈ S, if v ∈ e then 1 else 0 := by
      intro v
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      refine Finset.card_bij (fun u _ ↦ s(u, v)) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).2, Sym2.mem_mk_right u v⟩
      · intro u₁ _ u₂ _ hEq
        rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨rfl, h2⟩
        · exact h1
        · exact h2
      · intro e he
        rcases Finset.mem_filter.1 he with ⟨heS, hve⟩
        rcases e with ⟨a, b⟩
        have hab : G.Adj a b := (SimpleGraph.mem_edgeFinset).1 (hS_sub heS)
        rcases Sym2.mem_iff.1 hve with rfl | rfl
        · refine ⟨b, Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset G v b).2 hab, ?_⟩,
            Sym2.eq_swap⟩
          rwa [Sym2.eq_swap]
        · exact ⟨a, Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset G v a).2 hab.symm, heS⟩,
            rfl⟩
    calc
      ∑ v : V, ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card
        = ∑ v : V, ∑ e ∈ S, if v ∈ e then 1 else 0 := Finset.sum_congr rfl fun v _ ↦ h1 v
      _ = ∑ e ∈ S, ∑ v : V, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ S, 2 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rcases e with ⟨a, b⟩
        have hne : a ≠ b := G.ne_of_adj ((SimpleGraph.mem_edgeFinset).1 (hS_sub he))
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hset : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b)) = {a, b} := by
          ext v; simp [Sym2.mem_iff]
        rw [hset, Finset.card_pair hne]
      _ = 2 * S.card := by simp [mul_comm]
  have hcast : (∑ v : V, (((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card : ℝ)) =
      (2 : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hhand
  rw [hcast]
  ring

/-- Backward direction of Algorithm 2 (`main.tex:774`): every `{0, 2}`-degree cycle edge set
`S ⊆ E(G)` arises as `doubleMatchingEdges G M` for a perfect matching `M` of `G'` (hence of weight
`S.card`). -/
theorem exists_doubleMatching_of_isCycleEdgeSet (S : Finset (Sym2 V))
    (hS : IsCycleEdgeSet G S) :
    ∃ M : (doubleGraph G).Subgraph,
      M.IsPerfectMatching ∧
      doubleMatchingEdges G M = S ∧
      doubleMatchingWeight G M = (S.card : ℝ) := by
  classical
  -- Helper per-vertex bijection between unused `D_v^+` stubs and available `D_v^-` vertices.
  have hbijs : ∀ v : V,
      ∃ f : DoubleVert G → DoubleVert G,
        (∀ w : DoubleVert G, f (f w) = w) ∧
        (∀ i : Fin (G.degree v), (doubleGraph G).Adj (.neg v i) (f (.neg v i)) ∧
          match f (.neg v i) with
          | .neg v' _ => v' = v
          | .pos v' u' _ => v' = v ∧ s(u', v) ∉ S) ∧
        (∀ (u : V) (h : G.Adj v u), s(u, v) ∉ S →
          (doubleGraph G).Adj (.pos v u h) (f (.pos v u h)) ∧
          match f (.pos v u h) with
          | .neg v' _ => v' = v
          | .pos _ _ _ => False) := by
    intro v
    let PosV := {u : V // G.Adj v u}
    let NotS := {p : PosV // s(p.1, v) ∉ S}
    have hcard_pos : Fintype.card PosV = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun p _ ↦ p.1)
        (fun p _ ↦ (SimpleGraph.mem_neighborFinset G v p.1).2 p.2)
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_
      intro u hu
      exact ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩
    have hcard_notS : Fintype.card NotS +
        ((G.neighborFinset v).filter fun u ↦ s(u, v) ∈ S).card = G.degree v := by
      have h1 : Fintype.card NotS =
          ((G.neighborFinset v).filter fun u ↦ s(u, v) ∉ S).card := by
        refine Finset.card_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_
        · intro p _
          exact Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset G v p.1.1).2 p.1.2, p.2⟩
        · intro p₁ _ p₂ _ hEq; exact Subtype.ext (Subtype.ext hEq)
        · intro u hu
          rcases Finset.mem_filter.1 hu with ⟨hnu, hns⟩
          exact ⟨⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hnu⟩, hns⟩, Finset.mem_univ _, rfl⟩
      rw [h1]
      have htot := Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
        (fun u ↦ s(u, v) ∈ S) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one,
        SimpleGraph.card_neighborFinset_eq_degree] at htot
      omega
    rcases hS.2 v with h0 | h2
    · -- Case (ii): `0` edges of `S` incident to `v`; pair all `D_v^-` with all `D_v^+`.
      have hall_notS : ∀ (u : V), G.Adj v u → s(u, v) ∉ S := by
        intro u hvu hmem
        have hpos : 0 < ((G.neighborFinset v).filter fun w ↦ s(w, v) ∈ S).card :=
          Finset.card_pos.2 ⟨u, Finset.mem_filter.2
            ⟨(SimpleGraph.mem_neighborFinset G v u).2 hvu, hmem⟩⟩
        omega
      let e : PosV ≃ Fin (G.degree v) := Fintype.equivOfCardEq (by rw [hcard_pos, Fintype.card_fin])
      let f : DoubleVert G → DoubleVert G
        | .neg v' i =>
          if hv : v' = v then
            let p := e.symm (hv ▸ i)
            .pos v p.1 p.2
          else .neg v' i
        | .pos v' u h =>
          if hv : v' = v then
            .neg v (e ⟨u, hv ▸ h⟩)
          else .pos v' u h
      refine ⟨f, ?_, ?_, ?_⟩
      · intro w
        cases w with
        | neg v' i =>
          by_cases hv : v' = v
          · subst hv; simp [f]
          · simp [f, hv]
        | pos v' u h =>
          by_cases hv : v' = v
          · subst hv; simp [f]
          · simp [f, hv]
      · intro i
        simp only [f, ↓reduceDIte]
        refine ⟨(doubleGraph_adj_neg_pos G v v (e.symm i).1 i (e.symm i).2).2 rfl, trivial,
          hall_notS _ (e.symm i).2⟩
      · intro u h _
        simp only [f, ↓reduceDIte]
        refine ⟨((doubleGraph G).adj_comm _ _).1
          ((doubleGraph_adj_neg_pos G v v u (e ⟨u, h⟩) h).2 rfl), trivial⟩
    · -- Case (i): `2` edges of `S` incident to `v`; match `neg v 0` with `neg v 1` and pair
      -- the remaining `d(v) - 2` vertices of `D_v^-` with `NotS`.
      have hdv2 : 2 ≤ G.degree v := by
        have hle := Finset.card_le_card
          (Finset.filter_subset (fun u ↦ s(u, v) ∈ S) (G.neighborFinset v))
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        omega
      let NegRem := {i : Fin (G.degree v) // 2 ≤ i.val}
      have hcard_rem : Fintype.card NegRem = G.degree v - 2 := by
        have h1 : Fintype.card NegRem =
            (Finset.univ.filter fun i : Fin (G.degree v) ↦ 2 ≤ i.val).card := by
          rw [Fintype.card_subtype]
        rw [h1]
        let f0 : Fin (G.degree v) := ⟨0, by omega⟩
        let f1 : Fin (G.degree v) := ⟨1, by omega⟩
        have hcomp : (Finset.univ.filter fun i : Fin (G.degree v) ↦ ¬ 2 ≤ i.val) = {f0, f1} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, f0, f1]
          omega
        have hpair : ({f0, f1} : Finset (Fin (G.degree v))).card = 2 :=
          Finset.card_pair (fun hEq ↦ by have := congrArg Fin.val hEq; simp [f0, f1] at this)
        have htot := Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Fin (G.degree v))) (fun i ↦ 2 ≤ i.val) (fun _ ↦ (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
          Fintype.card_fin] at htot
        rw [hcomp, hpair] at htot
        omega
      let e : NotS ≃ NegRem := Fintype.equivOfCardEq (by omega)
      let f : DoubleVert G → DoubleVert G
        | .neg v' i =>
          if hv : v' = v then
            let i' : Fin (G.degree v) := hv ▸ i
            if h0 : i'.val = 0 then .neg v ⟨1, by omega⟩
            else if h1 : i'.val = 1 then .neg v ⟨0, by omega⟩
            else
              let p := e.symm ⟨i', by omega⟩
              .pos v p.1.1 p.1.2
          else .neg v' i
        | .pos v' u h =>
          if hv : v' = v then
            if hs : s(u, v) ∈ S then .pos v' u h
            else .neg v (e ⟨⟨u, hv ▸ h⟩, hs⟩).1
          else .pos v' u h
      refine ⟨f, ?_, ?_, ?_⟩
      · intro w
        cases w with
        | neg v' i =>
          by_cases hv : v' = v
          · rcases hv with rfl
            dsimp only [f]
            by_cases h0 : i.val = 0
            · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
              simp [hi]
            · by_cases h1 : i.val = 1
              · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
                simp [hi]
              · have hge2 : 2 ≤ i.val := by omega
                have hns : s((e.symm ⟨i, hge2⟩).1.1, v') ∉ S := (e.symm ⟨i, hge2⟩).2
                simp only [↓reduceDIte, h0, h1, hns]
                have hEq : e ⟨⟨(e.symm ⟨i, hge2⟩).1.1, (e.symm ⟨i, hge2⟩).1.2⟩, hns⟩ =
                    ⟨i, hge2⟩ := e.apply_symm_apply ⟨i, hge2⟩
                rw [hEq]
          · simp [f, hv]
        | pos v' u h =>
          by_cases hv : v' = v
          · rcases hv with rfl
            by_cases hs : s(u, v') ∈ S
            · simp [f, hs]
            · dsimp only [f]
              simp only [↓reduceDIte, hs]
              have hge2 : 2 ≤ (e ⟨⟨u, h⟩, hs⟩).1.val := (e ⟨⟨u, h⟩, hs⟩).2
              have hne0 : (e ⟨⟨u, h⟩, hs⟩).1.val ≠ 0 := by omega
              have hne1 : (e ⟨⟨u, h⟩, hs⟩).1.val ≠ 1 := by omega
              simp only [hne0, hne1, ↓reduceDIte]
              have hEq : e.symm ⟨(e ⟨⟨u, h⟩, hs⟩).1, hge2⟩ = ⟨⟨u, h⟩, hs⟩ :=
                e.symm_apply_apply ⟨⟨u, h⟩, hs⟩
              simp only [hEq]
          · simp [f, hv]
      · intro i
        dsimp only [f]
        split_ifs with hv h0 h1
        · exact ⟨(doubleGraph_adj_neg_neg G v v i ⟨1, by omega⟩).2 ⟨rfl, Or.inl ⟨h0, rfl⟩⟩, rfl⟩
        · exact ⟨(doubleGraph_adj_neg_neg G v v i ⟨0, by omega⟩).2 ⟨rfl, Or.inr ⟨h1, rfl⟩⟩, rfl⟩
        · exact ⟨(doubleGraph_adj_neg_pos G v v _ i _).2 rfl, rfl, (e.symm ⟨i, by omega⟩).2⟩
        · exact absurd rfl hv
      · intro u h hns
        dsimp only [f]
        simp only [↓reduceDIte, hns]
        exact ⟨((doubleGraph G).adj_comm _ _).1
          ((doubleGraph_adj_neg_pos G v v u (e ⟨⟨u, h⟩, hns⟩).1 h).2 rfl), trivial⟩
  choose fv hfv_inv hfv_neg hfv_pos using hbijs
  -- Assemble global involution `mate` across all vertices `v : V`.
  let mate : DoubleVert G → DoubleVert G
    | .neg v i => fv v (.neg v i)
    | .pos v u h => if s(u, v) ∈ S then .pos u v h.symm else fv v (.pos v u h)
  have hmate_inv : ∀ w : DoubleVert G, mate (mate w) = w := by
    intro w
    cases w with
    | neg v i =>
      dsimp only [mate]
      have hspec := (hfv_neg v i).2
      cases hval : fv v (.neg v i) with
      | neg v' j =>
        rw [hval] at hspec
        dsimp only at hspec
        rcases hspec with rfl
        change fv v' (.neg v' j) = .neg v' i
        rw [← hval, hfv_inv v']
      | pos v' u' h' =>
        rw [hval] at hspec
        dsimp only at hspec
        rcases hspec with ⟨rfl, hns⟩
        change (if s(u', v') ∈ S then .pos u' v' h'.symm else fv v' (.pos v' u' h')) = .neg v' i
        simp only [hns, ↓reduceIte]
        rw [← hval, hfv_inv v']
    | pos v u h =>
      by_cases hmem : s(u, v) ∈ S
      · have hmem' : s(v, u) ∈ S := by rwa [Sym2.eq_swap]
        simp [mate, hmem, hmem']
      · dsimp only [mate]
        simp only [hmem, ↓reduceIte]
        have hspec := (hfv_pos v u h hmem).2
        cases hval : fv v (.pos v u h) with
        | neg v' j =>
          rw [hval] at hspec
          dsimp only at hspec
          rcases hspec with rfl
          change fv v' (.neg v' j) = .pos v' u h
          rw [← hval, hfv_inv v']
        | pos _ _ _ =>
          rw [hval] at hspec
          exact False.elim hspec
  have hmate_adj : ∀ w : DoubleVert G, (doubleGraph G).Adj w (mate w) := by
    intro w
    cases w with
    | neg v i => exact (hfv_neg v i).1
    | pos v u h =>
      by_cases hmem : s(u, v) ∈ S
      · simp only [mate, hmem, ↓reduceIte]
        exact (doubleGraph_adj_pos_pos G v u u v h h.symm).2 ⟨rfl, rfl⟩
      · simp only [mate, hmem, ↓reduceIte]
        exact (hfv_pos v u h hmem).1
  let M := subgraphOfInvolution (doubleGraph G) mate hmate_inv hmate_adj
  have hM : M.IsPerfectMatching :=
    subgraphOfInvolution_isPerfectMatching (doubleGraph G) mate hmate_inv hmate_adj
  have hME : doubleMatchingEdges G M = S := by
    ext e
    rcases e with ⟨u, v⟩
    rw [mem_doubleMatchingEdges_iff]
    constructor
    · rintro ⟨h, hMadj⟩
      rw [subgraphOfInvolution_adj_iff] at hMadj
      by_contra hns
      have hns' : s(v, u) ∉ S := by rwa [Sym2.eq_swap]
      dsimp only [mate] at hMadj
      simp only [hns', ↓reduceIte] at hMadj
      have hspec := (hfv_pos u v h hns').2
      rw [hMadj] at hspec
      exact False.elim hspec
    · intro hmem
      have h : G.Adj u v := (SimpleGraph.mem_edgeFinset).1 (hS.1 hmem)
      have hmem' : s(v, u) ∈ S := by rwa [Sym2.eq_swap]
      refine ⟨h, ?_⟩
      rw [subgraphOfInvolution_adj_iff]
      simp [mate, hmem']
  refine ⟨M, hM, hME, ?_⟩
  rw [doubleMatchingWeight_eq_card G M hM, hME]

omit [DecidableEq V] in
/-- Algorithm 2 always admits at least one perfect matching in `G'` (corresponding to `S = ∅`). -/
theorem exists_doubleGraph_perfectMatching :
    ∃ M : (doubleGraph G).Subgraph, M.IsPerfectMatching := by
  classical
  have hEmpty : IsCycleEdgeSet G ∅ := ⟨Finset.empty_subset _, fun _ ↦ Or.inl (by simp)⟩
  obtain ⟨M, hM, _, _⟩ := exists_doubleMatching_of_isCycleEdgeSet G ∅ hEmpty
  exact ⟨M, hM⟩

/-- **Algorithm 2 Correctness (Cycle Form, `main.tex:750–774`)**: `G'` has a perfect matching of
weight `L` if and only if `G` contains a family of pairwise vertex-disjoint simple cycles of total
length `L`. -/
theorem exists_doubleMatching_iff_exists_vertexDisjointCycles (L : ℕ) :
    (∃ M : (doubleGraph G).Subgraph,
      M.IsPerfectMatching ∧ doubleMatchingWeight G M = (L : ℝ)) ↔
    (∃ (k : ℕ) (start : Fin k → V) (cyc : (i : Fin k) → G.Walk (start i) (start i)),
      (∀ i, (cyc i).IsCycle) ∧
      (Pairwise fun i j ↦ Disjoint (cyc i).support.toFinset (cyc j).support.toFinset) ∧
      ∑ i : Fin k, (cyc i).length = L) := by
  rw [← exists_isCycleEdgeSet_iff_exists_vertexDisjointCycles G L]
  constructor
  · rintro ⟨M, hM, hW⟩
    have hcard : ((doubleMatchingEdges G M).card : ℝ) = (L : ℝ) := by
      rw [← doubleMatchingWeight_eq_card G M hM, hW]
    exact ⟨doubleMatchingEdges G M, isCycleEdgeSet_doubleMatchingEdges G M hM,
      Nat.cast_injective hcard⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨M, hM, _, hW⟩ := exists_doubleMatching_of_isCycleEdgeSet G S hS
    exact ⟨M, hM, hW⟩

/-- **Algorithm 2 Correctness (Double Threading Form, `main.tex:748–774`)**: in any graph with
`δ(G) ≥ 2`, `G'` has a perfect matching of weight `L` if and only if `G` admits a double local
threading of length `2m - L`. -/
theorem exists_doubleMatching_iff_exists_doubleLocalThreading
    (hmin : ∀ v : V, 2 ≤ G.degree v) (L : ℕ) :
    (∃ M : (doubleGraph G).Subgraph,
      M.IsPerfectMatching ∧ doubleMatchingWeight G M = (L : ℝ)) ↔
    (∃ x : Sym2 V → ℕ,
      IsDoubleLocalThreading G x ∧ localLength G x + L = 2 * G.edgeFinset.card) := by
  rw [exists_doubleMatching_iff_exists_vertexDisjointCycles G L,
    ← exists_isDoubleLocalThreading_iff_exists_vertexDisjointCycles G hmin L]

/-- **Algorithm 2 Optimality (`main.tex:762–764`)**: any maximum-weight perfect matching `M` of
`G'` yields an optimal double local threading `doubleLocalOfMatching G M` of `G`. -/
theorem isOptimalDoubleLocalThreading_of_maxWeight_doubleMatching
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (M : (doubleGraph G).Subgraph) (hM : M.IsPerfectMatching)
    (hmax : ∀ M' : (doubleGraph G).Subgraph, M'.IsPerfectMatching →
      doubleMatchingWeight G M' ≤ doubleMatchingWeight G M) :
    IsOptimalDoubleLocalThreading G (doubleLocalOfMatching G M) := by
  classical
  have hS : IsCycleEdgeSet G (doubleMatchingEdges G M) :=
    isCycleEdgeSet_doubleMatchingEdges G M hM
  obtain ⟨x, hxD, hsingle, hadd, _⟩ :=
    exists_isDoubleLocalThreading_of_isCycleEdgeSet G hmin (doubleMatchingEdges G M) hS
  -- Prove directly without assuming off-edge equality of `x` and `doubleLocalOfMatching G M`.
  have hEq_on_edge : ∀ e ∈ G.edgeFinset, doubleLocalOfMatching G M e = x e := by
    intro e he
    have h12 := (isDoubleLocalThreading_iff G x).1 hxD
    by_cases hmem : e ∈ doubleMatchingEdges G M
    · have : e ∈ singleEdges G x := hsingle.symm ▸ hmem
      have hx1 : x e = 1 := (Finset.mem_filter.1 this).2
      simp [doubleLocalOfMatching, hmem, hx1]
    · have hnot : e ∉ singleEdges G x := fun h ↦ hmem (hsingle ▸ h)
      have hne1 : x e ≠ 1 := fun h1 ↦ hnot (Finset.mem_filter.2 ⟨he, h1⟩)
      rcases e with ⟨a, b⟩
      have hab : G.Adj a b := (SimpleGraph.mem_edgeFinset).1 he
      have hge1 : 1 ≤ x s(a, b) := h12.1.c1 a b hab
      have hle2 : x s(a, b) ≤ 2 := h12.2 s(a, b) ((SimpleGraph.mem_edgeFinset).1 he)
      have hne1' : x s(a, b) ≠ 1 := hne1
      have hx2 : x s(a, b) = 2 := by omega
      simp [doubleLocalOfMatching, hmem, hx2]
  have hD_loc : IsDoubleLocalThreading G (doubleLocalOfMatching G M) := by
    obtain ⟨hloc, hle2⟩ := (isDoubleLocalThreading_iff G x).1 hxD
    have hsum_eq : ∀ v : V,
        ∑ u ∈ G.neighborFinset v, doubleLocalOfMatching G M s(u, v) =
        ∑ u ∈ G.neighborFinset v, x s(u, v) := by
      intro v
      refine Finset.sum_congr rfl fun u hu ↦
        hEq_on_edge s(u, v) ((SimpleGraph.mem_edgeFinset).2
          ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm)
    refine (isDoubleLocalThreading_iff G _).2 ⟨?_, ?_⟩
    · exact
        { c1 := fun u v huv ↦ by
            rw [hEq_on_edge s(u, v) ((SimpleGraph.mem_edgeFinset).2 huv)]; exact hloc.c1 u v huv
          c2 := fun v ↦ by rw [hsum_eq v]; exact hloc.c2 v
          c3 := fun u v huv ↦ by
            rw [hEq_on_edge s(u, v) ((SimpleGraph.mem_edgeFinset).2 huv)]
            have hser : ∑ w ∈ (G.neighborFinset v).erase u, doubleLocalOfMatching G M s(w, v) =
                ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) := by
              refine Finset.sum_congr rfl fun w hw ↦
                hEq_on_edge s(w, v) ((SimpleGraph.mem_edgeFinset).2
                  ((SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_of_mem_erase hw)).symm)
            rw [hser]
            exact hloc.c3 u v huv
          c4 := fun v ↦ by rw [hsum_eq v]; exact hloc.c4 v }
    · intro e he
      rw [hEq_on_edge e ((SimpleGraph.mem_edgeFinset).2 he)]
      exact hle2 e he
  have hlen_eq : localLength G (doubleLocalOfMatching G M) = localLength G x := by
    rw [localLength_eq, localLength_eq]
    exact Finset.sum_congr rfl fun e he ↦ hEq_on_edge e he
  refine (isOptimalDoubleLocalThreading_iff G _).2 ⟨hD_loc, fun y hyD ↦ ?_⟩
  obtain ⟨hSy, haddy, _⟩ := isCycleEdgeSet_singleEdges_of_isDoubleLocalThreading G hmin y hyD
  obtain ⟨M', hM', _, hWM'⟩ := exists_doubleMatching_of_isCycleEdgeSet G (singleEdges G y) hSy
  have hle_W : ((singleEdges G y).card : ℝ) ≤ ((doubleMatchingEdges G M).card : ℝ) := by
    rw [← hWM', ← doubleMatchingWeight_eq_card G M hM]
    exact hmax M' hM'
  have hle_nat : (singleEdges G y).card ≤ (doubleMatchingEdges G M).card := by
    exact_mod_cast hle_W
  omega

/-- Section 5.2 (`main.tex:748`): on a connected cubic graph, a maximum-weight perfect matching of
`G'` from Algorithm 2 also solves the general Optimal Threading problem. -/
theorem cubic_isOptimalLocalThreading_of_maxWeight_doubleMatching
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (M : (doubleGraph G).Subgraph) (hM : M.IsPerfectMatching)
    (hmax : ∀ M' : (doubleGraph G).Subgraph, M'.IsPerfectMatching →
      doubleMatchingWeight G M' ≤ doubleMatchingWeight G M) :
    IsOptimalLocalThreading G (doubleLocalOfMatching G M) := by
  exact (cubic_isOptimalDoubleLocalThreading_iff G hconn hreg _).1
    (isOptimalDoubleLocalThreading_of_maxWeight_doubleMatching G
      (cubic_minDegree_ge_two G hreg) M hM hmax)

end DoubleGraphCorrectness

end Papers.arxiv_2309_10122
