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

public import Papers.arxiv_2309_10122.MaxVisits
public import Papers.arxiv_2309_10122.PerfectMatching
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Tactic.Linarith

/-!
# Graph Threading: Cubic Graphs (Section 5.1)

Formalization of Section 5.1 (`sec:cubic-graphs`, `main.tex:742–745`) of *Graph Threading*
(Demaine, Kirkpatrick, and Lin, `arXiv:2309.10122`):

- **Optimal threadings are double threadings on cubic graphs** (`cubic_optimal_max_visits_le_two`,
  `cubic_isOptimalDoubleLocalThreading_iff`): by Lemma 3.5, every optimal threading of a connected
  cubic graph visits each edge at most twice, so Double Threading solves Optimal Threading on cubic
  graphs.
- **Perfect threadings ↔ perfect matchings on cubic graphs**
  (`cubic_perfectLocalThreading_unique_double`,
  `cubic_hasPerfectLocalThreading_iff_hasPerfectMatching`,
  `cubic_hasPerfectThreading_iff_hasPerfectMatching`): in a perfect threading of a cubic graph,
  constraint `(C*4)` forces exactly one double-threaded edge incident to every vertex, giving an
  exact correspondence with perfect matchings of `G`.
- **Errera's Theorem (1922)** (`exists_isPerfectMatching_of_cubic_bridges_on_path`,
  `exists_perfectThreading_of_cubic_bridges_on_path`): every finite connected cubic graph whose
  bridges all lie on a single simple path admits a perfect matching, hence a perfect threading
  (proved unconditionally from Tutte's theorem `SimpleGraph.tutte`).
- **Petersen's Theorem (1891)** (`exists_isPerfectMatching_of_bridgeless_cubic`,
  `exists_perfectThreading_of_bridgeless_cubic`): every finite connected bridgeless cubic graph
  admits a perfect matching, hence a perfect threading.
-/

public section

namespace Papers.arxiv_2309_10122

section CubicThreadings

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Any cubic graph (`G.IsRegularOfDegree 3`) has minimum degree at least `2`. -/
theorem cubic_minDegree_ge_two (hreg : G.IsRegularOfDegree 3) :
    ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
  rw [hreg v]; omega

omit [DecidableEq V] in
/-- Any nonempty cubic graph has maximum degree `3`. -/
theorem cubic_maxDegree_eq_three [Nonempty V] (hreg : G.IsRegularOfDegree 3) :
    G.maxDegree = 3 := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hv, hreg v]

/-- In a connected cubic graph, every optimal local threading visits each edge at most twice
(Section 5.1, `main.tex:744`). -/
theorem cubic_optimal_max_visits_le_two (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (x : Sym2 V → ℕ) (hx : IsOptimalLocalThreading G x) :
    ∀ e ∈ G.edgeSet, x e ≤ 2 := by
  have : Nonempty V := hconn.nonempty
  have hmax := optimal_max_visits_le G hconn (cubic_minDegree_ge_two G hreg) x hx
  rw [cubic_maxDegree_eq_three G hreg] at hmax
  exact hmax

/-- In a connected cubic graph, every optimal local threading is a double local threading
(Section 5.1–5.2). -/
theorem cubic_isDoubleLocalThreading_of_optimal (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3) (x : Sym2 V → ℕ) (hx : IsOptimalLocalThreading G x) :
    IsDoubleLocalThreading G x :=
  (isDoubleLocalThreading_iff G x).2
    ⟨((isOptimalLocalThreading_iff G x).1 hx).1, cubic_optimal_max_visits_le_two G hconn hreg x hx⟩

/-- On a connected cubic graph, a solution to Double Threading is equivalent to a solution to
Optimal Threading (`main.tex:748`). -/
theorem cubic_isOptimalDoubleLocalThreading_iff (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3) (x : Sym2 V → ℕ) :
    IsOptimalDoubleLocalThreading G x ↔ IsOptimalLocalThreading G x := by
  rw [isOptimalDoubleLocalThreading_iff, isOptimalLocalThreading_iff]
  constructor
  · rintro ⟨hxD, hminD⟩
    refine ⟨((isDoubleLocalThreading_iff G x).1 hxD).1, fun y hy ↦ ?_⟩
    obtain ⟨xOpt, hxOpt, _⟩ := exists_isOptimalLocalThreading G (cubic_minDegree_ge_two G hreg)
    have hxOptD := cubic_isDoubleLocalThreading_of_optimal G hconn hreg xOpt hxOpt
    have h1 := hminD xOpt hxOptD
    have h2 := ((isOptimalLocalThreading_iff G xOpt).1 hxOpt).2 y hy
    omega
  · intro hxOpt
    have hxOpt' : IsOptimalLocalThreading G x := (isOptimalLocalThreading_iff G x).2 hxOpt
    exact ⟨cubic_isDoubleLocalThreading_of_optimal G hconn hreg x hxOpt',
      fun y hyD ↦ hxOpt.2 y ((isDoubleLocalThreading_iff G y).1 hyD).1⟩

/-- In any perfect local threading of a cubic graph, every vertex `v` is incident to a unique
edge with visit count `2`, and its other two incident edges have visit count `1`
(`main.tex:744`). -/
theorem cubic_perfectLocalThreading_unique_double (hreg : G.IsRegularOfDegree 3)
    (x : Sym2 V → ℕ) (hx : IsPerfectLocalThreading G x) (v : V) :
    (∃! u : V, u ∈ G.neighborFinset v ∧ x s(u, v) = 2) ∧
    (∀ u ∈ G.neighborFinset v, x s(u, v) = 1 ∨ x s(u, v) = 2) := by
  have ⟨hc1, hc4s⟩ := (isPerfectLocalThreading_iff_c1_c4Star G
    (cubic_minDegree_ge_two G hreg) x).1 hx
  have hsum : ∑ u ∈ G.neighborFinset v, x s(u, v) = 4 := by
    have h := (satisfiesC4Star_iff G x).1 hc4s v
    rw [hreg v] at h
    omega
  have hge1 : ∀ u ∈ G.neighborFinset v, 1 ≤ x s(u, v) := fun u hu ↦
    hc1 u v ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  have hle2 : ∀ u ∈ G.neighborFinset v, x s(u, v) ≤ 2 := by
    intro u hu
    have htot : x s(u, v) + ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) = 4 := by
      rw [Finset.add_sum_erase (G.neighborFinset v) (fun w ↦ x s(w, v)) hu, hsum]
    have hrem : 2 ≤ ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) := by
      have hc : ((G.neighborFinset v).erase u).card = 2 := by
        rw [Finset.card_erase_of_mem hu, hcard]
      calc
        2 = ∑ _w ∈ (G.neighborFinset v).erase u, 1 := by simp [hc]
        _ ≤ ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) :=
          Finset.sum_le_sum fun w hw ↦ hge1 w (Finset.mem_of_mem_erase hw)
    omega
  have h12 : ∀ u ∈ G.neighborFinset v, x s(u, v) = 1 ∨ x s(u, v) = 2 := fun u hu ↦ by
    have := hge1 u hu; have := hle2 u hu; omega
  have hfilt_card : ((G.neighborFinset v).filter fun u ↦ x s(u, v) = 2).card = 1 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
      (fun u ↦ x s(u, v) = 2) (fun u ↦ x s(u, v))).symm
    have hA : ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ x s(u, v) = 2), x s(u, v) =
        2 * ((G.neighborFinset v).filter fun u ↦ x s(u, v) = 2).card := by
      have hcongr : ∀ u ∈ (G.neighborFinset v).filter (fun u ↦ x s(u, v) = 2), x s(u, v) = 2 :=
        fun u hu ↦ (Finset.mem_filter.1 hu).2
      rw [Finset.sum_congr rfl hcongr]; simp [mul_comm]
    have hB : ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ ¬ x s(u, v) = 2), x s(u, v) =
        ((G.neighborFinset v).filter fun u ↦ ¬ x s(u, v) = 2).card := by
      have hcongr : ∀ u ∈ (G.neighborFinset v).filter (fun u ↦ ¬ x s(u, v) = 2), x s(u, v) = 1 :=
        fun u hu ↦ by
          rcases h12 u (Finset.mem_filter.1 hu).1 with h1 | h2
          · exact h1
          · exact absurd h2 (Finset.mem_filter.1 hu).2
      rw [Finset.sum_congr rfl hcongr]; simp
    have htot_c : ((G.neighborFinset v).filter fun u ↦ x s(u, v) = 2).card +
        ((G.neighborFinset v).filter fun u ↦ ¬ x s(u, v) = 2).card = 3 := by
      have h := Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
        (fun u ↦ x s(u, v) = 2) (fun _ ↦ (1 : ℕ))
      simpa [hcard] using h
    rw [hsum, hA, hB] at hsplit
    omega
  obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.1 hfilt_card
  have hu₀_mem : u₀ ∈ (G.neighborFinset v).filter fun u ↦ x s(u, v) = 2 := by
    rw [hu₀_eq]; exact Finset.mem_singleton_self u₀
  refine ⟨⟨u₀, Finset.mem_filter.1 hu₀_mem, fun u hu ↦ ?_⟩, h12⟩
  have hm : u ∈ (G.neighborFinset v).filter fun u ↦ x s(u, v) = 2 := Finset.mem_filter.2 hu
  rw [hu₀_eq, Finset.mem_singleton] at hm
  exact hm

/-- **Section 5.1 (`main.tex:744`), local form**: A cubic graph `G` has a perfect local threading
if and only if `G` has a perfect matching (the double-threaded edges form the perfect matching). -/
theorem cubic_hasPerfectLocalThreading_iff_hasPerfectMatching (hreg : G.IsRegularOfDegree 3) :
    (∃ x : Sym2 V → ℕ, IsPerfectLocalThreading G x) ↔
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    let M : G.Subgraph :=
      { verts := Set.univ
        Adj := fun u v ↦ G.Adj u v ∧ x s(u, v) = 2
        adj_sub := fun h ↦ h.1
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩ }
    refine ⟨M, (SimpleGraph.Subgraph.isPerfectMatching_iff).2 fun v ↦ ?_⟩
    obtain ⟨⟨u₀, ⟨hu₀_nb, hu₀_val⟩, hu₀_uniq⟩, _⟩ :=
      cubic_perfectLocalThreading_unique_double G hreg x hx v
    refine ⟨u₀, ⟨(SimpleGraph.mem_neighborFinset G v u₀).1 hu₀_nb,
        by rw [Sym2.eq_swap]; exact hu₀_val⟩,
      fun u ⟨hvu, hval⟩ ↦ hu₀_uniq u
        ⟨(SimpleGraph.mem_neighborFinset G v u).2 hvu, by rw [Sym2.eq_swap]; exact hval⟩⟩
  · rintro ⟨M, hM⟩
    let x : Sym2 V → ℕ := fun e ↦ if e ∈ M.edgeSet then 2 else 1
    refine ⟨x, (isPerfectLocalThreading_iff_c1_c4Star G
      (cubic_minDegree_ge_two G hreg) x).2 ⟨fun _ _ _ ↦ by dsimp [x]; split_ifs <;> omega, ?_⟩⟩
    rw [satisfiesC4Star_iff]
    intro v
    obtain ⟨u₀, hmu₀, hu₀_uniq⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff).1 hM v
    have hu₀_nb : u₀ ∈ G.neighborFinset v :=
      (SimpleGraph.mem_neighborFinset G v u₀).2 (M.adj_sub hmu₀)
    have hsplit : x s(u₀, v) + ∑ w ∈ (G.neighborFinset v).erase u₀, x s(w, v) =
        ∑ w ∈ G.neighborFinset v, x s(w, v) :=
      Finset.add_sum_erase (G.neighborFinset v) (fun w ↦ x s(w, v)) hu₀_nb
    have hxu₀ : x s(u₀, v) = 2 := by
      have hm : s(u₀, v) ∈ M.edgeSet := hmu₀.symm
      simp [x, hm]
    have her : ∑ w ∈ (G.neighborFinset v).erase u₀, x s(w, v) = 2 := by
      have hcongr : ∀ w ∈ (G.neighborFinset v).erase u₀, x s(w, v) = 1 := by
        intro w hw
        have hne : w ≠ u₀ := (Finset.mem_erase.1 hw).1
        have hnot : s(w, v) ∉ M.edgeSet := fun hm ↦ hne (hu₀_uniq w hm.symm)
        simp [x, hnot]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem hu₀_nb,
        SimpleGraph.card_neighborFinset_eq_degree, hreg v]
      simp
    rw [hreg v]
    omega

omit [DecidableEq V] in
/-- **Section 5.1 (`main.tex:744`), global form**: A connected cubic graph `G` has a perfect graph
threading if and only if `G` has a perfect matching. -/
theorem cubic_hasPerfectThreading_iff_hasPerfectMatching
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3) :
    (∃ T : GraphThreading G, IsPerfectThreading G T) ↔
      ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [← cubic_hasPerfectLocalThreading_iff_hasPerfectMatching G hreg]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨walkEdgeCount T.walk, (isPerfectLocalThreading_iff G _).2 ⟨T.isLocalThreading G, ?_⟩⟩
    rw [T.localLength_walkEdgeCount G]
    exact (isPerfectThreading_iff G T).1 hT
  · rintro ⟨x, hx⟩
    rcases (isPerfectLocalThreading_iff G x).1 hx with ⟨hx_loc, hlen⟩
    obtain ⟨T, _, hTlen, _⟩ :=
      exists_graphThreading_of_isLocalThreading G hconn (cubic_minDegree_ge_two G hreg) x hx_loc
    exact ⟨T, (isPerfectThreading_iff G T).2 (hTlen.trans hlen)⟩

end CubicThreadings

section ErreraAndPetersen

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- Parity of cut-crossings along any walk: the number of edges of a walk `q : G.Walk u v`
crossing between `A` and `V \ A` is odd if and only if `u ∈ A` and `v ∈ A` have opposite truth
values. -/
private lemma odd_cut_crossings_walk [DecidableEq V] (A : Finset V) :
    ∀ {u v : V} (q : G.Walk u v),
      Odd (q.edges.filter fun e ↦ decide (∃ a ∈ A, ∃ b ∉ A, e = s(a, b))).length ↔
        (u ∈ A ↔ v ∉ A) := by
  intro u v q
  induction q with
  | nil => simp
  | @cons a b c hab q' ih =>
    rw [SimpleGraph.Walk.edges_cons, List.filter_cons]
    have hcross : (∃ x ∈ A, ∃ y ∉ A, s(a, b) = s(x, y)) ↔ (a ∈ A ↔ b ∉ A) := by
      constructor
      · rintro ⟨x, hxA, y, hyA, hEq⟩
        rcases Sym2.eq_iff.1 hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ ↦ hyA, fun _ ↦ hxA⟩
        · exact ⟨fun ha ↦ absurd ha hyA, fun hb ↦ absurd hxA hb⟩
      · intro hiff
        by_cases ha : a ∈ A
        · exact ⟨a, ha, b, hiff.1 ha, rfl⟩
        · have hb : b ∈ A := by by_contra hnb; exact ha (hiff.2 hnb)
          exact ⟨b, hb, a, ha, Sym2.eq_swap⟩
    by_cases h : ∃ x ∈ A, ∃ y ∉ A, s(a, b) = s(x, y)
    · have hdec : decide (∃ x ∈ A, ∃ y ∉ A, s(a, b) = s(x, y)) = true := decide_eq_true h
      simp only [hdec, ↓reduceIte, List.length_cons, Nat.odd_add_one, ih]
      have hab_iff := hcross.1 h
      tauto
    · have hdec : decide (∃ x ∈ A, ∃ y ∉ A, s(a, b) = s(x, y)) = false := decide_eq_false h
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, ih]
      have hab_not : ¬(a ∈ A ↔ b ∉ A) := mt hcross.2 h
      tauto

/-- **Errera's Theorem (1922) (`main.tex:744`)**: Every finite connected cubic graph whose bridges
all lie on a single simple path admits a perfect matching. -/
theorem exists_isPerfectMatching_of_cubic_bridges_on_path
    (hreg : G.IsRegularOfDegree 3) {s t : V} (p : G.Walk s t) (hp : p.IsPath)
    (hbr : ∀ e : Sym2 V, G.IsBridge e → e ∈ p.edges) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro S hviol
  -- `|V|` is even because `3|V| = 2|E|`.
  have hcardV_even : Even (Fintype.card V) := by
    have hhs := G.sum_degrees_eq_twice_card_edges
    have h3 : ∑ v : V, G.degree v = 3 * Fintype.card V := by
      have : ∑ v : V, G.degree v = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ ↦ hreg v
      rw [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [h3] at hhs
    exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩
  -- Let `H = (⊤.deleteVerts S).coe` and `O = H.oddComponents`.
  let Gdel : G.Subgraph := (⊤ : G.Subgraph).deleteVerts S
  let H : SimpleGraph Gdel.verts := Gdel.coe
  have hGdel_verts : ∀ v : V, v ∈ Gdel.verts ↔ v ∉ S := by
    intro v; simp [Gdel]
  have hH_adj : ∀ a b : Gdel.verts, H.Adj a b ↔ G.Adj a.1 b.1 := by
    intro a b
    change Gdel.Adj a.1 b.1 ↔ G.Adj a.1 b.1
    simp [Gdel, (hGdel_verts a.1).1 a.2, (hGdel_verts b.1).1 b.2]
  have hviol' : S.ncard < H.oddComponents.ncard := hviol
  -- Parity of `|O|` equals parity of `|S|`.
  have hparity : Odd H.oddComponents.ncard ↔ Odd S.ncard := by
    rw [SimpleGraph.odd_ncard_oddComponents]
    have hsum : Nat.card Gdel.verts + S.ncard = Fintype.card V := by
      rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card']
      have hcard_gdel : Fintype.card Gdel.verts = (Finset.univ.filter fun v : V ↦ v ∉ S).card := by
        rw [Fintype.card_subtype]
        congr 1; ext v; simp [hGdel_verts]
      have hcard_S : S.toFinset.card = (Finset.univ.filter fun v : V ↦ v ∈ S).card := by
        congr 1; ext v; simp
      rw [hcard_gdel, hcard_S]
      have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ S)
        (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at htot
      omega
    rcases hcardV_even with ⟨k, hk⟩
    constructor <;> intro h <;> rcases h with ⟨m, hm⟩
    · exact ⟨k - m - 1, by omega⟩
    · exact ⟨k - m - 1, by omega⟩
  -- Vertex set and cut edges for each connected component `C` of `H`.
  let VC (C : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v : V ↦ ∃ hv : v ∈ Gdel.verts, H.connectedComponentMk ⟨v, hv⟩ = C
  let Cut (C : H.ConnectedComponent) : Finset (V × V) :=
    ((VC C) ×ˢ S.toFinset).filter fun q ↦ G.Adj q.1 q.2
  have hVC_disj : ∀ C₁ C₂ : H.ConnectedComponent, C₁ ≠ C₂ → Disjoint (VC C₁) (VC C₂) := by
    intro C₁ C₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases (Finset.mem_filter.1 hv1).2 with ⟨h1, hc1⟩
    rcases (Finset.mem_filter.1 hv2).2 with ⟨_, hc2⟩
    exact hne (hc1.symm.trans hc2)
  have hVC_notS : ∀ (C : H.ConnectedComponent) (v : V), v ∈ VC C → v ∉ S := by
    intro C v hv
    rcases (Finset.mem_filter.1 hv).2 with ⟨h1, _⟩
    exact (hGdel_verts v).1 h1
  -- Every edge leaving `VC C` goes into `S`.
  have hVC_exit_S : ∀ (C : H.ConnectedComponent) (a : V), a ∈ VC C →
      ∀ b : V, G.Adj a b → b ∉ VC C → b ∈ S := by
    intro C a ha b hab hbnot
    by_contra hbS
    have hb_del : b ∈ Gdel.verts := (hGdel_verts b).2 hbS
    rcases (Finset.mem_filter.1 ha).2 with ⟨ha_del, haC⟩
    have hadjH : H.Adj ⟨a, ha_del⟩ ⟨b, hb_del⟩ := (hH_adj _ _).2 hab
    have hbC : H.connectedComponentMk ⟨b, hb_del⟩ = C := by
      rw [← haC]; exact (SimpleGraph.ConnectedComponent.eq.2 hadjH.reachable).symm
    exact hbnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb_del, hbC⟩)
  -- For every odd component `C ∈ H.oddComponents`, `Cut C` has odd cardinality.
  have hCut_odd : ∀ C ∈ H.oddComponents, Odd (Cut C).card := by
    intro C hC
    have hVC_odd : Odd (VC C).card := by
      have hodd : Odd C.supp.ncard := hC
      rw [Set.ncard_eq_toFinset_card'] at hodd
      have hcard_eq : (VC C).card = C.supp.toFinset.card := by
        refine Finset.card_bij
          (fun v hv ↦ ⟨v, (Finset.mem_filter.1 hv).2.1⟩)
          (fun v hv ↦ Set.mem_toFinset.2 (Finset.mem_filter.1 hv).2.2)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun v hv ↦ ⟨v.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, v.2, Set.mem_toFinset.1 hv⟩,
            rfl⟩)
      rwa [hcard_eq]
    let GC : SimpleGraph (VC C) := G.induce (VC C : Set V)
    have hdeg_split : ∀ a : VC C,
        G.degree a.1 = GC.degree a + ((G.neighborFinset a.1).filter (· ∉ VC C)).card := by
      intro a
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have htot : ((G.neighborFinset a.1).filter (· ∈ VC C)).card +
          ((G.neighborFinset a.1).filter (· ∉ VC C)).card = (G.neighborFinset a.1).card := by
        simpa using Finset.sum_filter_add_sum_filter_not (G.neighborFinset a.1) (· ∈ VC C)
          (fun _ ↦ (1 : ℕ))
      rw [← htot]
      congr 1
      refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.1 hw).2⟩)
        (fun w hw ↦ (SimpleGraph.mem_neighborFinset GC a ⟨w, (Finset.mem_filter.1 hw).2⟩).2
          ((SimpleGraph.mem_neighborFinset G a.1 w).1 (Finset.mem_filter.1 hw).1))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w hw ↦ ⟨w.1, Finset.mem_filter.2
          ⟨(SimpleGraph.mem_neighborFinset G a.1 w.1).2
            ((SimpleGraph.mem_neighborFinset GC a w).1 hw), w.2⟩, rfl⟩)
    have hcut_sum : ∑ a : VC C, ((G.neighborFinset a.1).filter (· ∉ VC C)).card = (Cut C).card := by
      rw [Finset.sum_coe_sort (VC C) (fun a ↦ ((G.neighborFinset a).filter (· ∉ VC C)).card)]
      have hbij : (Cut C).card = ∑ a ∈ VC C, (S.toFinset.filter fun b ↦ G.Adj a b).card := by
        simp only [Cut, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      rw [hbij]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      congr 1
      ext b
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Set.mem_toFinset]
      exact ⟨fun ⟨hab, hbnot⟩ ↦ ⟨hVC_exit_S C a ha b hab hbnot, hab⟩,
        fun ⟨hbS, hab⟩ ↦ ⟨hab, fun hbV ↦ hVC_notS C b hbV hbS⟩⟩
    have h3VC : 3 * (VC C).card = 2 * GC.edgeFinset.card + (Cut C).card := by
      have h1 : 3 * (VC C).card = ∑ a : VC C, G.degree a.1 := by
        have : ∑ a : VC C, G.degree a.1 = ∑ _a : VC C, 3 :=
          Finset.sum_congr rfl fun a _ ↦ hreg a.1
        rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
      have h2 : ∑ a : VC C, G.degree a.1 =
          (∑ a : VC C, GC.degree a) +
            ∑ a : VC C, ((G.neighborFinset a.1).filter (· ∉ VC C)).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ hdeg_split a
      rw [h1, h2, SimpleGraph.sum_degrees_eq_twice_card_edges GC, hcut_sum]
    rcases hVC_odd with ⟨m, hm⟩
    exact ⟨3 * m + 1 - GC.edgeFinset.card, by omega⟩
  -- Every odd component `C` with `(Cut C).card = 1` contains `s` or `t`.
  let O_fin : Finset H.ConnectedComponent := H.oddComponents.toFinset
  let O₁ : Finset H.ConnectedComponent := O_fin.filter fun C ↦ (Cut C).card = 1
  have hO₁_end : ∀ C ∈ O₁, s ∈ VC C ∨ t ∈ VC C := by
    intro C hC
    have hcut1 : (Cut C).card = 1 := (Finset.mem_filter.1 hC).2
    obtain ⟨⟨a, b⟩, hcut_eq⟩ := Finset.card_eq_one.1 hcut1
    have hab_mem : (a, b) ∈ Cut C := by rw [hcut_eq]; exact Finset.mem_singleton_self _
    have haVC : a ∈ VC C := (Finset.mem_product.1 (Finset.mem_filter.1 hab_mem).1).1
    have hbS : b ∈ S := Set.mem_toFinset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hab_mem).1).2
    have hbnotVC : b ∉ VC C := fun hm ↦ hVC_notS C b hm hbS
    have hab : G.Adj a b := (Finset.mem_filter.1 hab_mem).2
    -- Every edge of `G` crossing `(VC C, V \ VC C)` equals `s(a, b)`.
    have huniq_cross : ∀ x ∈ VC C, ∀ y ∉ VC C, G.Adj x y → x = a ∧ y = b := by
      intro x hx y hy hxy
      have hyS : y ∈ S := hVC_exit_S C x hx y hxy hy
      have hm : (x, y) ∈ Cut C := Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hx, Set.mem_toFinset.2 hyS⟩, hxy⟩
      rw [hcut_eq, Finset.mem_singleton] at hm
      exact Prod.mk.inj hm
    -- Thus `s(a, b)` is a bridge of `G`.
    have hbridge : G.IsBridge s(a, b) := by
      rw [SimpleGraph.isBridge_iff]
      intro hreach
      obtain ⟨q⟩ := hreach
      have hstay : ∀ {u v : V} (w : (G.deleteEdges {s(a, b)}).Walk u v), u ∈ VC C → v ∈ VC C := by
        intro u v w
        induction w with
        | nil => exact fun hu ↦ hu
        | @cons x y z hxy _ ih =>
          intro hx
          apply ih
          by_contra hy
          have hxyG : G.Adj x y := ((SimpleGraph.deleteEdges_adj ..).1 hxy).1
          have hne_e : s(x, y) ≠ s(a, b) := ((SimpleGraph.deleteEdges_adj ..).1 hxy).2
          obtain ⟨rfl, rfl⟩ := huniq_cross x hx y hy hxyG
          exact hne_e rfl
      exact hbnotVC (hstay q haVC)
    have he_in_p : s(a, b) ∈ p.edges := hbr s(a, b) hbridge
    -- The crossing edges of `p` across `VC C` consist solely of `s(a, b)` (length 1, odd).
    let pred : Sym2 V → Bool := fun e ↦ decide (∃ x ∈ VC C, ∃ y ∉ VC C, e = s(x, y))
    have hfilt_eq : ∀ e ∈ p.edges, pred e = true ↔ e = s(a, b) := by
      intro e he
      simp only [pred, decide_eq_true_eq]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        have hxy : G.Adj x y := p.edges_subset_edgeSet he
        obtain ⟨rfl, rfl⟩ := huniq_cross x hx y hy hxy
        rfl
      · rintro rfl
        exact ⟨a, haVC, b, hbnotVC, rfl⟩
    have hfilt_len : (p.edges.filter pred).length = 1 := by
      have hnodup : (p.edges.filter pred).Nodup := hp.isTrail.edges_nodup.filter pred
      have hmem_iff : ∀ e : Sym2 V, e ∈ p.edges.filter pred ↔ e = s(a, b) := by
        intro e
        rw [List.mem_filter]
        exact ⟨fun ⟨he, hp'⟩ ↦ (hfilt_eq e he).1 hp',
          fun hEq ↦ hEq ▸ ⟨he_in_p, (hfilt_eq s(a, b) he_in_p).2 rfl⟩⟩
      have htoFinset : (p.edges.filter pred).toFinset = {s(a, b)} := by
        ext e
        rw [List.mem_toFinset, hmem_iff, Finset.mem_singleton]
      rw [← List.toFinset_card_of_nodup hnodup, htoFinset, Finset.card_singleton]
    have hodd_p : Odd (p.edges.filter pred).length := by rw [hfilt_len]; exact ⟨0, rfl⟩
    have hiff := (odd_cut_crossings_walk G (VC C) p).1 hodd_p
    by_cases hs : s ∈ VC C
    · exact Or.inl hs
    · right; by_contra ht; exact hs (hiff.2 ht)
  have hO₁_le2 : O₁.card ≤ 2 := by
    have hle : O₁.card ≤ ({s, t} : Finset V).card := by
      refine Finset.card_le_card_of_injOn (fun C ↦ if s ∈ VC C then s else t) ?_ ?_
      · intro C _
        dsimp only
        split_ifs <;> simp
      · intro C₁ hC₁ C₂ hC₂ hEq
        dsimp only at hEq
        by_contra hne
        have hdisj := hVC_disj C₁ C₂ hne
        split_ifs at hEq with hs1 hs2 hs2
        · exact Finset.disjoint_left.1 hdisj hs1 hs2
        · rw [← hEq] at hO₁_end
          rcases hO₁_end C₂ hC₂ with h | h
          · exact hs2 h
          · exact Finset.disjoint_left.1 hdisj hs1 (hEq ▸ h)
        · rcases hO₁_end C₁ hC₁ with h | h
          · exact hs1 h
          · exact Finset.disjoint_left.1 hdisj (hEq.symm ▸ h) hs2
        · rcases hO₁_end C₁ hC₁ with h1 | h1
          · exact hs1 h1
          · rcases hO₁_end C₂ hC₂ with h2 | h2
            · exact hs2 h2
            · exact Finset.disjoint_left.1 hdisj h1 h2
    exact hle.trans (Finset.card_le_two)
  -- Double counting edges between odd components `O_fin` and `S`:
  -- `3 * O_fin.card - 2 * O₁.card ≤ ∑_{C ∈ O_fin} (Cut C).card ≤ 3 * S.ncard`.
  have hsum_lower : 3 * O_fin.card ≤ (∑ C ∈ O_fin, (Cut C).card) + 2 * O₁.card := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not O_fin (fun C ↦ (Cut C).card = 1)
      (fun C ↦ (Cut C).card)).symm
    have hge3 : ∀ C ∈ O_fin.filter (fun C ↦ ¬ (Cut C).card = 1), 3 ≤ (Cut C).card := by
      intro C hC
      have hodd := hCut_odd C (Set.mem_toFinset.1 (Finset.mem_filter.1 hC).1)
      have hne1 := (Finset.mem_filter.1 hC).2
      rcases hodd with ⟨m, hm⟩
      omega
    have hpart1 : ∑ C ∈ O₁, (Cut C).card = O₁.card := by
      have : ∀ C ∈ O₁, (Cut C).card = 1 := fun C hC ↦ (Finset.mem_filter.1 hC).2
      rw [Finset.sum_congr rfl this]; simp
    have hpart2 : 3 * (O_fin.filter (fun C ↦ ¬ (Cut C).card = 1)).card ≤
        ∑ C ∈ O_fin.filter (fun C ↦ ¬ (Cut C).card = 1), (Cut C).card := by
      calc
        3 * (O_fin.filter (fun C ↦ ¬ (Cut C).card = 1)).card
          = ∑ _C ∈ O_fin.filter (fun C ↦ ¬ (Cut C).card = 1), 3 := by simp [mul_comm]
        _ ≤ ∑ C ∈ O_fin.filter (fun C ↦ ¬ (Cut C).card = 1), (Cut C).card :=
            Finset.sum_le_sum hge3
    have hcard_tot : O₁.card + (O_fin.filter (fun C ↦ ¬ (Cut C).card = 1)).card = O_fin.card := by
      have h := Finset.sum_filter_add_sum_filter_not O_fin (fun C ↦ (Cut C).card = 1)
        (fun _ ↦ (1 : ℕ))
      simpa [O₁] using h
    change ∑ C ∈ O_fin, (Cut C).card =
      (∑ C ∈ O₁, (Cut C).card) +
        ∑ C ∈ O_fin.filter (fun C ↦ ¬ (Cut C).card = 1), (Cut C).card at hsplit
    omega
  have hsum_upper : ∑ C ∈ O_fin, (Cut C).card ≤ 3 * S.ncard := by
    have hdisj_cut : Pairwise fun C₁ C₂ : H.ConnectedComponent ↦ Disjoint (Cut C₁) (Cut C₂) := by
      intro C₁ C₂ hne
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact Finset.disjoint_left.1 (hVC_disj C₁ C₂ hne)
        (Finset.mem_product.1 (Finset.mem_filter.1 hq1).1).1
        (Finset.mem_product.1 (Finset.mem_filter.1 hq2).1).1
    have hbiU : (O_fin.biUnion Cut).card = ∑ C ∈ O_fin, (Cut C).card :=
      Finset.card_biUnion fun C₁ _ C₂ _ hne ↦ hdisj_cut hne
    rw [← hbiU]
    let AllInc : Finset (V × V) := (Finset.univ ×ˢ S.toFinset).filter fun q ↦ G.Adj q.1 q.2
    have hsub : O_fin.biUnion Cut ⊆ AllInc := by
      intro q hq
      rcases Finset.mem_biUnion.1 hq with ⟨C, _, hqC⟩
      exact Finset.mem_filter.2
        ⟨Finset.mem_product.2
          ⟨Finset.mem_univ _, (Finset.mem_product.1 (Finset.mem_filter.1 hqC).1).2⟩,
          (Finset.mem_filter.1 hqC).2⟩
    have hAll : AllInc.card = 3 * S.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      have h1 : AllInc.card = ∑ b ∈ S.toFinset, (G.neighborFinset b).card := by
        simp only [AllInc, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        ext a
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      rw [h1]
      have h2 : ∑ b ∈ S.toFinset, (G.neighborFinset b).card = ∑ _b ∈ S.toFinset, 3 :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg b]
      rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
    exact (Finset.card_le_card hsub).trans (le_of_eq hAll)
  have hOfin_card : O_fin.card = H.oddComponents.ncard := (Set.ncard_eq_toFinset_card' _).symm
  rw [hOfin_card] at hsum_lower
  -- Combining `3 * |O| ≤ 3 * |S| + 4`, `|S| < |O|`, and `Odd |O| ↔ Odd |S|` gives contradiction!
  have hle_succ : H.oddComponents.ncard ≤ S.ncard + 1 := by omega
  have hEq : H.oddComponents.ncard = S.ncard + 1 := by omega
  rw [hEq, Nat.odd_add_one] at hparity
  exact iff_not_self hparity.symm

/-- **Petersen's Theorem (1891) (`main.tex:744`)**: Every finite bridgeless cubic graph admits a
perfect matching. -/
theorem exists_isPerfectMatching_of_bridgeless_cubic
    (hreg : G.IsRegularOfDegree 3) (hbr : ∀ e : Sym2 V, ¬ G.IsBridge e) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    exact exists_isPerfectMatching_of_cubic_bridges_on_path G hreg
      (SimpleGraph.Walk.nil (u := v₀)) SimpleGraph.Walk.IsPath.nil
      (fun e he ↦ absurd he (hbr e))
  · refine ⟨⊥, (SimpleGraph.Subgraph.isPerfectMatching_iff).2 fun v ↦ False.elim (hne ⟨v⟩)⟩

/-- **Section 5.1 corollary (Errera's Theorem for Graph Threading)**: Every finite connected cubic
graph whose bridges all lie on a single simple path admits a perfect graph threading. -/
theorem exists_perfectThreading_of_cubic_bridges_on_path
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    {s t : V} (p : G.Walk s t) (hp : p.IsPath)
    (hbr : ∀ e : Sym2 V, G.IsBridge e → e ∈ p.edges) :
    ∃ T : GraphThreading G, IsPerfectThreading G T := by
  classical
  exact (cubic_hasPerfectThreading_iff_hasPerfectMatching G hconn hreg).2
    (exists_isPerfectMatching_of_cubic_bridges_on_path G hreg p hp hbr)

/-- **Section 5.1 corollary (Petersen's Theorem for Graph Threading)**: Every finite connected
bridgeless cubic graph admits a perfect graph threading. -/
theorem exists_perfectThreading_of_bridgeless_cubic
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e : Sym2 V, ¬ G.IsBridge e) :
    ∃ T : GraphThreading G, IsPerfectThreading G T := by
  classical
  exact (cubic_hasPerfectThreading_iff_hasPerfectMatching G hconn hreg).2
    (exists_isPerfectMatching_of_bridgeless_cubic G hreg hbr)

end ErreraAndPetersen

end Papers.arxiv_2309_10122
