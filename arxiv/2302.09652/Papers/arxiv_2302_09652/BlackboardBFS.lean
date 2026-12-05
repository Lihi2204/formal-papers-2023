module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09652.Defs
public import Papers.arxiv_2302_09652.WeightedSpanners

/-!
# Blackboard BFS and Synchronized Heavy-Frontier Multi-BFS

This module formalizes Appendix B (`adx:bfs`, `alg:bfs`, `thm:bfs`) of Chun Jiang Zhu
(`arXiv:2302.09652`, `main.tex`), together with the two-phase
building blocks (budget-based light-edge collection `bbLightCollect` and synchronized
heavy-frontier multi-BFS `bbMultiBFS`) used in `BlackboardAdditive.lean` for Theorems `thm:+2u`,
`cor:3u`, and `thm:+kub`.

It also includes compiling formalization-note witnesses explaining why literal `alg:bfs`
(`main.tex:756`) incurs `n * (s - 1)` marker bits on a path graph `P_n` (and fails to terminate
on disconnected graphs) and why literal `alg:+2` Phase 1 (`main.tex:804–812`) incurs `s * n`
marker bits, followed by repaired exact BFS protocols achieving:
* `O((D + 1) * s + n log n)` bits on graphs of eccentricity `D` (`thm_bfs_diameter`), and
* `O(s + n * √s * log n)` bits on arbitrary graphs (`thm_bfs_heavy_light`).

## Main definitions

* `Papers.arxiv_2302_09652.bbLightCollect`: Phase 1 budget-based light-edge collector.
* `Papers.arxiv_2302_09652.bbMultiBFS`: Synchronized Heavy-Frontier Multi-BFS protocol.
* `Papers.arxiv_2302_09652.algBFSHeavyLight`: Heavy-light exact BFS blackboard protocol.

## Main results

* `Papers.arxiv_2302_09652.literal_bfs_path_marker_cost`
* `Papers.arxiv_2302_09652.literal_bfs_disconnected_unreachable`
* `Papers.arxiv_2302_09652.literal_alg_plus2_phase1_marker_cost`
* `Papers.arxiv_2302_09652.bbLightCollect_correct`
* `Papers.arxiv_2302_09652.bbMultiBFS_correct`
* `Papers.arxiv_2302_09652.thm_bfs_diameter`
* `Papers.arxiv_2302_09652.thm_bfs_heavy_light`
-/

public section

namespace Papers.arxiv_2302_09652

open SimpleGraph BigOperators

/-! ### 1. Formalization-Note Counterexamples to Literal `alg:bfs` & `alg:+2` Phase 1 -/

section LiteralCounterexamples

/-- Path graph `P_n` on `Fin n` with edges `{i, i + 1}`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- **Formalization note witness (`alg:bfs`, `main.tex:756`)**: in literal `alg:bfs`, the
`for each site S_i` loop sits inside `while C ≠ V`. On the path graph `P_n` rooted at `0`
(with all edges placed at site `0`), each of the `n` BFS levels causes all `s - 1` idle sites
to send a completion marker, totaling `n * (s - 1)` marker bits (`Ω(n * s)` rather than
`O~(n + s)`). -/
theorem literal_bfs_path_marker_cost (n s : ℕ) :
    (∑ _d ∈ Finset.range n, (s - 1)) = n * (s - 1) := by
  simp

/-- **Formalization note witness (`alg:bfs`, `main.tex:756`)**: on a graph with an isolated vertex
(e.g. `⊥ : SimpleGraph (Fin 2)` rooted at `0`), the reachable set `C` from root `0` never
contains vertex `1`, so the literal loop condition `while C ≠ V` is permanently true. -/
theorem literal_bfs_disconnected_unreachable :
    ∃ (G : SimpleGraph (Fin 2)) (u v : Fin 2), ¬ G.Reachable u v := by
  refine ⟨⊥, 0, 1, fun h ↦ ?_⟩
  rcases h with ⟨w⟩
  cases w with
  | cons hadj _ => exact hadj

/-- **Formalization note witness (`alg:+2`, `main.tex:804–812`)**: in literal `alg:+2`, the inner
`for each vertex u` loop inside `for each site S_i` transmits a marker whenever vertex `u` is
not dumped by site `S_i`. When all vertices have high degree (e.g. `K_n` with `n - 1 > √(n+s)`),
all `s * n` `(site, vertex)` iterations emit a marker, costing `s * n` bits (`Ω(n * s)` rather
than `O~(s + n * √(n + s))`). -/
theorem literal_alg_plus2_phase1_marker_cost (n s : ℕ) :
    (∑ _i ∈ Finset.range s, ∑ _u ∈ Finset.range n, (1 : ℕ)) = s * n := by
  simp

end LiteralCounterexamples

/-! ### 2. Budget-Based Light-Graph Collection (Phase 1) -/

section LightCollection

/-- Find the first edge `(u, v)` of `Gj` that is not already in `H` and has `budget u > 0`
(so adding it can be charged to vertex `u`). -/
noncomputable def findLightEdge {n : ℕ} (H : SimpleGraph (Fin n)) (budget : Fin n → ℕ)
    (Gj : SimpleGraph (Fin n)) : Option (Fin n × Fin n) := by
  classical
  exact (allVertexPairs n).find? fun e ↦
    decide (Gj.Adj e.1 e.2 ∧ ¬ H.Adj e.1 e.2 ∧ 0 < budget e.1)

/-- Decrement `budget u` by `1`. -/
def decBudget {n : ℕ} (budget : Fin n → ℕ) (u : Fin n) : Fin n → ℕ :=
  Function.update budget u (budget u - 1)

private lemma sum_decBudget {n : ℕ} (budget : Fin n → ℕ) {u : Fin n} (hu : 0 < budget u) :
    (∑ v : Fin n, decBudget budget u v) + 1 = ∑ v : Fin n, budget v := by
  have h1 := Finset.add_sum_erase Finset.univ (decBudget budget u) (Finset.mem_univ u)
  have h2 := Finset.add_sum_erase Finset.univ budget (Finset.mem_univ u)
  have hrest : ∑ v ∈ Finset.univ.erase u, decBudget budget u v =
      ∑ v ∈ Finset.univ.erase u, budget v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp [decBudget, Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  have hu' : decBudget budget u u = budget u - 1 := by simp [decBudget]
  rw [← h1, ← h2, hrest, hu']
  omega

/-- Phase 1 blackboard protocol: in a single sweep over `sites : List (Fin s)`, each site
repeatedly broadcasts edges `(u, v)` not yet in `H` with `budget u > 0`, decrementing `budget u`
on each broadcast and sending a single `false` bit when done.
Works identically with or without edge duplication. -/
noncomputable def bbLightCollectLoop (n s : ℕ) :
    (sites : List (Fin s)) → (rem : ℕ) → SimpleGraph (Fin n) → (Fin n → ℕ) →
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n) × (Fin n → ℕ))
  | [], _, H, budget => .output (H, budget)
  | _ :: _, 0, H, budget => .output (H, budget)
  | j :: rest, rem + 1, H, budget =>
      .speak j
        (fun Gj ↦ (findLightEdge H budget Gj).isSome)
        (bbLightCollectLoop n s rest (rem + 1) H budget)
        (BlackboardProtocol.sendBits j (edgePairBits n)
          (fun Gj ↦
            match findLightEdge H budget Gj with
            | some uv => encodePair n uv
            | none => fun _ ↦ false)
          (fun bits ↦
            match decodePair n bits with
            | some uv =>
                bbLightCollectLoop n s (j :: rest) rem
                  (addSingleEdge H uv.1 uv.2) (decBudget budget uv.1)
            | none => .output (H, budget)))
termination_by sites rem _ _ => sites.length + rem

/-- Worst-case communication depth of `bbLightCollectLoop`: at most
`sites.length + rem * (1 + edgePairBits n)` bits. -/
theorem depth_bbLightCollectLoop_le (n s : ℕ) :
    ∀ (sites : List (Fin s)) (rem : ℕ) (H : SimpleGraph (Fin n)) (budget : Fin n → ℕ),
      (bbLightCollectLoop n s sites rem H budget).depth ≤
        sites.length + rem * (1 + edgePairBits n)
  | [], _, _, _ => by simp [bbLightCollectLoop]
  | _ :: _, 0, _, _ => by simp [bbLightCollectLoop]
  | j :: rest, rem + 1, H, budget => by
      rw [bbLightCollectLoop]
      simp only [BlackboardProtocol.depth, List.length_cons]
      have hfalse := depth_bbLightCollectLoop_le n s rest (rem + 1) H budget
      let cont : (Fin (edgePairBits n) → Bool) →
          BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n))
            (SimpleGraph (Fin n) × (Fin n → ℕ)) :=
        fun bits ↦
          match decodePair n bits with
          | some uv =>
              bbLightCollectLoop n s (j :: rest) rem
                (addSingleEdge H uv.1 uv.2) (decBudget budget uv.1)
          | none => .output (H, budget)
      have hcont : ∀ bits,
          (cont bits).depth ≤ (rest.length + 1) + rem * (1 + edgePairBits n) := by
        intro bits
        dsimp only [cont]
        cases decodePair n bits with
        | none => simp [BlackboardProtocol.depth_output]
        | some uv =>
            simpa [List.length_cons] using
              depth_bbLightCollectLoop_le n s (j :: rest) rem
                (addSingleEdge H uv.1 uv.2) (decBudget budget uv.1)
      have htrue := BlackboardProtocol.depth_sendBits_le (s := s)
        (X := fun _ ↦ SimpleGraph (Fin n)) j (edgePairBits n)
        (fun Gj ↦
          match findLightEdge H budget Gj with
          | some uv => encodePair n uv
          | none => fun _ ↦ false)
        cont hcont
      have hmul : (rem + 1) * (1 + edgePairBits n) =
          rem * (1 + edgePairBits n) + 1 + edgePairBits n := by ring
      dsimp only [cont] at htrue
      omega
termination_by sites rem _ _ => sites.length + rem

private noncomputable def classicalDeg {n : ℕ} (H : SimpleGraph (Fin n)) (u : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun w ↦ H.Adj u w).card

private lemma classicalDeg_eq_degree {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (u : Fin n) : classicalDeg H u = H.degree u := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold classicalDeg
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma classicalDeg_addSingleEdge_eq {n : ℕ} (H : SimpleGraph (Fin n))
    {u v : Fin n} (huv : u ≠ v) (hnot : ¬ H.Adj u v) :
    classicalDeg (addSingleEdge H u v) u = classicalDeg H u + 1 := by
  classical
  unfold classicalDeg
  have hnf : (Finset.univ.filter fun w ↦ (addSingleEdge H u v).Adj u w) =
      insert v (Finset.univ.filter fun w ↦ H.Adj u w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, addSingleEdge_adj]
    constructor
    · rintro (h | ⟨he, hne⟩)
      · exact Or.inr h
      · left
        rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd rfl hne
    · rintro (rfl | h)
      · exact Or.inr ⟨rfl, huv⟩
      · exact Or.inl h
  rw [hnf, Finset.card_insert_of_notMem]
  simp [hnot]

private lemma classicalDeg_addSingleEdge_mono {n : ℕ} (H : SimpleGraph (Fin n))
    (u v w : Fin n) : classicalDeg H w ≤ classicalDeg (addSingleEdge H u v) w := by
  classical
  unfold classicalDeg
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact le_addSingleEdge H u v hx

private lemma bbLightCollectLoop_props {n s : ℕ} (τ : ℕ) (D : DistributedGraph s (Fin n)) :
    ∀ (sites : List (Fin s)) (rem : ℕ) (H : SimpleGraph (Fin n)) (budget : Fin n → ℕ),
      H ≤ D.unionGraph →
      (∑ v : Fin n, budget v) < rem →
      (∀ v : Fin n, τ ≤ classicalDeg H v + budget v) →
      let res := (bbLightCollectLoop n s sites rem H budget).run D
      H ≤ res.1 ∧
        res.1 ≤ D.unionGraph ∧
        (∀ v : Fin n, res.2 v ≤ budget v) ∧
        (∀ v : Fin n, τ ≤ classicalDeg res.1 v + res.2 v) ∧
        (∀ j ∈ sites, ∀ u v : Fin n, (D j).Adj u v → ¬ res.1.Adj u v → res.2 u = 0)
  | [], _, H, budget, hHG, _, hdeg => by
      simp only [bbLightCollectLoop, BlackboardProtocol.run_output]
      exact ⟨le_rfl, hHG, fun _ ↦ le_rfl, hdeg, fun _ h ↦ by simp at h⟩
  | _ :: _, 0, _, _, _, hrem, _ => by omega
  | j :: rest, rem + 1, H, budget, hHG, hrem, hdeg => by
      classical
      rw [bbLightCollectLoop]
      simp only [BlackboardProtocol.run_speak]
      by_cases hsome : (findLightEdge H budget (D j)).isSome
      · simp only [hsome, ↓reduceIte, BlackboardProtocol.run_sendBits]
        obtain ⟨uv, hfind⟩ := Option.isSome_iff_exists.mp hsome
        simp only [hfind, decodePair_encodePair]
        have hpred : (D j).Adj uv.1 uv.2 ∧ ¬ H.Adj uv.1 uv.2 ∧ 0 < budget uv.1 := by
          have := List.find?_some hfind
          simpa [decide_eq_true_eq] using this
        have huv_ne : uv.1 ≠ uv.2 := (D j).ne_of_adj hpred.1
        set H' := addSingleEdge H uv.1 uv.2
        set budget' := decBudget budget uv.1
        have hHH' : H ≤ H' := le_addSingleEdge H uv.1 uv.2
        have hH'G : H' ≤ D.unionGraph :=
          addSingleEdge_le_iff.mpr ⟨hHG, fun _ ↦ (D.unionGraph_adj uv.1 uv.2).mpr ⟨j, hpred.1⟩⟩
        have hrem' : (∑ v : Fin n, budget' v) < rem := by
          have hs := sum_decBudget budget hpred.2.2
          dsimp only [budget']
          omega
        have hdeg' : ∀ v : Fin n, τ ≤ classicalDeg H' v + budget' v := by
          intro v
          by_cases hv : v = uv.1
          · subst hv
            have hinc := classicalDeg_addSingleEdge_eq H huv_ne hpred.2.1
            have hdec : budget' uv.1 = budget uv.1 - 1 := by simp [budget', decBudget]
            have h0 := hdeg uv.1
            dsimp only [H']
            omega
          · have hmono := classicalDeg_addSingleEdge_mono H uv.1 uv.2 v
            have hsame : budget' v = budget v := by simp [budget', decBudget, hv]
            have h0 := hdeg v
            dsimp only [H']
            omega
        have ih := bbLightCollectLoop_props τ D (j :: rest) rem H' budget' hH'G hrem' hdeg'
        have hble : ∀ v, budget' v ≤ budget v := fun v ↦ by
          by_cases hv : v = uv.1
          · subst hv; simp [budget', decBudget]
          · simp [budget', decBudget, hv]
        exact ⟨hHH'.trans ih.1, ih.2.1, fun v ↦ (ih.2.2.1 v).trans (hble v),
          ih.2.2.2.1, ih.2.2.2.2⟩
      · simp only [hsome, Bool.false_eq_true, ↓reduceIte]
        have hfind : findLightEdge H budget (D j) = none :=
          Option.not_isSome_iff_eq_none.mp hsome
        have ih := bbLightCollectLoop_props τ D rest (rem + 1) H budget hHG hrem hdeg
        refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_⟩
        intro j' hj' u v hadj hnot
        rw [List.mem_cons] at hj'
        rcases hj' with rfl | hrest
        · have hnot_H : ¬ H.Adj u v := fun h ↦ hnot (ih.1 h)
          have hnone := List.find?_eq_none.mp hfind (u, v) (mem_allVertexPairs u v)
          simp only [decide_eq_true_eq, not_and, not_lt, Nat.le_zero] at hnone
          have hb0 : budget u = 0 := hnone hadj hnot_H
          have hle := ih.2.2.1 u
          omega
        · exact ih.2.2.2.2 j' hrest u v hadj hnot
termination_by sites rem _ _ => sites.length + rem

/-- Phase 1 light-edge collector across all `s` sites with per-vertex budget `τ`. -/
noncomputable def bbLightCollect (n s τ : ℕ) :
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n) × (Fin n → ℕ)) :=
  bbLightCollectLoop n s (List.finRange s) (n * τ + 1) ⊥ (fun _ ↦ τ)

/-- Correctness and communication cost of `bbLightCollect`: depth is at most
`s + (n * τ + 1) * (1 + edgePairBits n)`, the output `H_pub` is a subgraph of `D.unionGraph`,
every vertex with `budget u = 0` has `H_pub.degree u ≥ τ` (hence `G.degree u ≥ τ`), and every
missing edge `(u, v)` of `D.unionGraph` has `budget u = 0` and `budget v = 0`. -/
theorem bbLightCollect_correct (n s τ : ℕ) :
    let P := bbLightCollect n s τ
    P.depth ≤ s + (n * τ + 1) * (1 + edgePairBits n) ∧
      ∀ D : DistributedGraph s (Fin n),
        let H := (P.run D).1
        let budget := (P.run D).2
        H ≤ D.unionGraph ∧
          (∀ u : Fin n, budget u = 0 → ∀ [DecidableRel H.Adj], τ ≤ H.degree u) ∧
          (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ H.Adj u v →
            budget u = 0 ∧ budget v = 0) := by
  intro P
  refine ⟨?_, fun D ↦ ?_⟩
  · simpa [P, bbLightCollect] using
      depth_bbLightCollectLoop_le n s (List.finRange s) (n * τ + 1) ⊥ (fun _ ↦ τ)
  · have hrem : (∑ _v : Fin n, τ) < n * τ + 1 := by simp
    have hdeg : ∀ v : Fin n, τ ≤ classicalDeg (⊥ : SimpleGraph (Fin n)) v + τ := fun _ ↦
      Nat.le_add_left τ _
    have hp := bbLightCollectLoop_props τ D (List.finRange s) (n * τ + 1) ⊥ (fun _ ↦ τ)
      bot_le hrem hdeg
    refine ⟨hp.2.1, fun u hu _ ↦ ?_, fun u v hadj hnot ↦ ?_⟩
    · have h0 : τ ≤ classicalDeg (P.run D).1 u + (P.run D).2 u := hp.2.2.2.1 u
      rw [hu, add_zero, classicalDeg_eq_degree] at h0
      exact h0
    · obtain ⟨j, hj⟩ := (D.unionGraph_adj u v).mp hadj
      exact ⟨hp.2.2.2.2 j (List.mem_finRange j) u v hj hnot,
        hp.2.2.2.2 j (List.mem_finRange j) v u hj.symm (fun h ↦ hnot h.symm)⟩

end LightCollection

/-! ### 3. Synchronized Heavy-Frontier Multi-BFS -/

section MultiBFS

/-- State of `k` simultaneous BFS trees on `Fin n`: for each tree `r : Fin k`, its partial
spanning forest `tree r`, discovered set `vis r`, current BFS frontier `front r`, and next
frontier `next r` being accumulated during the current heavy-layer sweep. -/
structure MultiBFSState (n k : ℕ) where
  /-- Partial BFS spanning forest for each root `r : Fin k`. -/
  tree : Fin k → SimpleGraph (Fin n)
  /-- Discovered vertex set for each root `r : Fin k`. -/
  vis : Fin k → Finset (Fin n)
  /-- Active BFS frontier for each root `r : Fin k`. -/
  front : Fin k → Finset (Fin n)
  /-- Next-level frontier being accumulated during the current sweep. -/
  next : Fin k → Finset (Fin n)

/-- Initial multi-BFS state for `k` roots `roots : Fin k → Fin n`. -/
def MultiBFSState.init {n k : ℕ} (roots : Fin k → Fin n) : MultiBFSState n k where
  tree := fun _ ↦ ⊥
  vis := fun r ↦ {roots r}
  front := fun r ↦ {roots r}
  next := fun _ ↦ ∅

/-- Record one newly discovered BFS tree edge `(v, w)` in tree `r`. -/
def MultiBFSState.addEdge {n k : ℕ} (st : MultiBFSState n k)
    (r : Fin k) (v w : Fin n) : MultiBFSState n k where
  tree := Function.update st.tree r (addSingleEdge (st.tree r) v w)
  vis := Function.update st.vis r (insert w (st.vis r))
  front := st.front
  next := Function.update st.next r (insert w (st.next r))

/-- Advance all frontiers from `next` and reset `next` to `∅`. -/
def MultiBFSState.advanceAll {n k : ℕ} (st : MultiBFSState n k) : MultiBFSState n k where
  tree := st.tree
  vis := st.vis
  front := st.next
  next := fun _ ↦ ∅

/-- Perform one local (zero-communication) BFS expansion step on a single tree using
already-public edges `H_pub`, provided its frontier `front` is nonempty and disjoint from
`heavy`. -/
noncomputable def expandSingleLocalStep {n : ℕ} (H_pub : SimpleGraph (Fin n))
    (T : SimpleGraph (Fin n)) (vis front : Finset (Fin n)) :
    SimpleGraph (Fin n) × Finset (Fin n) × Finset (Fin n) := by
  classical
  let newVerts : Finset (Fin n) :=
    Finset.univ.filter fun w ↦ w ∉ vis ∧ ∃ v ∈ front, H_pub.Adj v w
  let T' : SimpleGraph (Fin n) :=
    T ⊔ ⨆ w ∈ newVerts,
      if h : ∃ v ∈ front, H_pub.Adj v w then
        addSingleEdge ⊥ (Classical.choose h) w
      else ⊥
  exact (T', vis ∪ newVerts, newVerts)

/-- Repeatedly expand a single tree locally while its frontier is nonempty and disjoint from
`heavy` (at most `fuel` steps). -/
noncomputable def expandSingleLocal {n : ℕ} (H_pub : SimpleGraph (Fin n))
    (heavy : Finset (Fin n)) :
    ℕ → SimpleGraph (Fin n) × Finset (Fin n) × Finset (Fin n) →
    SimpleGraph (Fin n) × Finset (Fin n) × Finset (Fin n)
  | 0, x => x
  | fuel + 1, (T, vis, front) => by
      classical
      exact if front.Nonempty ∧ Disjoint front heavy then
        expandSingleLocal H_pub heavy fuel (expandSingleLocalStep H_pub T vis front)
      else (T, vis, front)

/-- Expand every tree `r : Fin k` locally (0 communication bits) until its frontier is either
empty or intersects `heavy`. -/
noncomputable def MultiBFSState.expandAllLocal {n k : ℕ} (H_pub : SimpleGraph (Fin n))
    (heavy : Finset (Fin n)) (st : MultiBFSState n k) : MultiBFSState n k where
  tree := fun r ↦ (expandSingleLocal H_pub heavy (n + 1) (st.tree r, st.vis r, st.front r)).1
  vis := fun r ↦ (expandSingleLocal H_pub heavy (n + 1) (st.tree r, st.vis r, st.front r)).2.1
  front := fun r ↦ (expandSingleLocal H_pub heavy (n + 1) (st.tree r, st.vis r, st.front r)).2.2
  next := fun _ ↦ ∅

/-- Invariant of a single partial BFS tree `(T, vis, front)` rooted at `root` in graph `G` at
level `d`:
1. `T ≤ G`,
2. `vis = {x | G.edist root x ≤ d}`,
3. `front = {x | G.edist root x = d}`,
4. Every `x ∈ vis` satisfies `T.edist root x = G.edist root x`. -/
def IsBFSLevel {n : ℕ} (G : SimpleGraph (Fin n)) (root : Fin n) (d : ℕ)
    (T : SimpleGraph (Fin n)) (vis front : Finset (Fin n)) : Prop :=
  T ≤ G ∧
    (∀ x, x ∈ vis ↔ G.edist root x ≤ (d : ℕ∞)) ∧
    (∀ x, x ∈ front ↔ G.edist root x = (d : ℕ∞)) ∧
    (∀ x, x ∈ vis → T.edist root x = G.edist root x)

private lemma exists_vert_at_dist_of_walk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (d : ℕ), d ≤ p.length →
      ∃ y : V, G.edist u y ≤ (d : ℕ∞) ∧ G.edist y v ≤ ((p.length - d : ℕ) : ℕ∞)
  | u, _, .nil, _, _ => ⟨u, by simp, by simp⟩
  | u, _, .cons hadj q, 0, _ =>
      ⟨u, by simp, by simpa using G.edist_le (.cons hadj q)⟩
  | u, _, .cons (v := c) hadj q, d + 1, hd => by
      have hd' : d ≤ q.length := by simp [Walk.length_cons] at hd; omega
      obtain ⟨y, hy1, hy2⟩ := exists_vert_at_dist_of_walk q d hd'
      refine ⟨y, ?_, ?_⟩
      · calc G.edist u y ≤ G.edist u c + G.edist c y := G.edist_triangle
          _ ≤ 1 + (d : ℕ∞) := add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le hy1
          _ = ((d + 1 : ℕ) : ℕ∞) := by simp [add_comm]
      · simpa [Walk.length_cons] using hy2

private lemma exists_pred_of_walk_length_succ {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {d : ℕ}, p.length = d + 1 →
      ∃ y : V, G.edist u y ≤ (d : ℕ∞) ∧ G.Adj y v
  | _, _, .nil, _, h => by simp at h
  | u, _, .cons hadj .nil, 0, _ => ⟨u, by simp, hadj⟩
  | _, _, .cons _ .nil, _ + 1, h => by simp at h
  | _, _, .cons _ (.cons _ _), 0, h => by simp at h
  | u, _, .cons (v := c) hadj (.cons hadj2 q), d + 1, h => by
      have hlen : (Walk.cons hadj2 q).length = d + 1 := by
        simp only [Walk.length_cons] at h ⊢; omega
      obtain ⟨y, hy1, hy2⟩ := exists_pred_of_walk_length_succ (.cons hadj2 q) hlen
      refine ⟨y, ?_, hy2⟩
      calc G.edist u y ≤ G.edist u c + G.edist c y := G.edist_triangle
        _ ≤ 1 + (d : ℕ∞) := add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le hy1
        _ = ((d + 1 : ℕ) : ℕ∞) := by simp [add_comm]

private lemma isBFSLevel_zero {n : ℕ} (G : SimpleGraph (Fin n)) (root : Fin n) :
    IsBFSLevel G root 0 ⊥ {root} {root} := by
  refine ⟨bot_le, ?_, ?_, ?_⟩
  · intro x
    simp only [Finset.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff]
    exact eq_comm
  · intro x
    simp only [Finset.mem_singleton, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff]
    exact eq_comm
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    simp

private lemma isBFSLevel_empty_front_complete {n : ℕ} {G : SimpleGraph (Fin n)} {root : Fin n}
    {d : ℕ} {T : SimpleGraph (Fin n)} {vis : Finset (Fin n)}
    (h : IsBFSLevel G root d T vis ∅) :
    ∀ x : Fin n, T.edist root x = G.edist root x := by
  intro x
  by_cases hreach : G.Reachable root x
  · have hle : G.edist root x ≤ (d : ℕ∞) := by
      by_contra hgt
      push Not at hgt
      obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      have hdist_gt : d < p.length := by
        rw [hp]
        rw [← hreach.coe_dist_eq_edist] at hgt
        exact Nat.cast_lt.mp hgt
      obtain ⟨y, h1, h2⟩ := exists_vert_at_dist_of_walk p d (le_of_lt hdist_gt)
      have hy_dist : G.edist root y = (d : ℕ∞) := by
        have htri : G.edist root x ≤ G.edist root y + G.edist y x := G.edist_triangle
        have hrx : G.edist root x = (p.length : ℕ∞) := by
          rw [hp, ← hreach.coe_dist_eq_edist]
        rw [hrx] at htri
        have hne_top : G.edist root y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) h1
        lift G.edist root y to ℕ using hne_top with a ha
        have hle_a : a ≤ d := Nat.cast_le.mp h1
        have htri2 : (p.length : ℕ∞) ≤ ((a + (p.length - d) : ℕ) : ℕ∞) := by
          rw [Nat.cast_add]; exact htri.trans (add_le_add le_rfl h2)
        have hnat : p.length ≤ a + (p.length - d) := Nat.cast_le.mp htri2
        have haeq : a = d := by omega
        rw [haeq]
      have hmem : y ∈ (∅ : Finset (Fin n)) := (h.2.2.1 y).mpr hy_dist
      simp at hmem
    exact h.2.2.2 x ((h.2.1 x).mpr hle)
  · have hGtop : G.edist root x = ⊤ :=
      not_not.mp fun hne ↦ hreach (SimpleGraph.edist_ne_top_iff_reachable.mp hne)
    have hTtop : T.edist root x = ⊤ :=
      not_not.mp fun hne ↦ hreach ((SimpleGraph.edist_ne_top_iff_reachable.mp hne).mono h.1)
    rw [hTtop, hGtop]

private lemma isBFSLevel_step {n : ℕ} {G : SimpleGraph (Fin n)} {root : Fin n} {d : ℕ}
    {T T' : SimpleGraph (Fin n)} {vis front next : Finset (Fin n)}
    (h : IsBFSLevel G root d T vis front)
    (hTT' : T ≤ T') (hT'G : T' ≤ G)
    (hnext_mem : ∀ w, w ∈ next ↔ w ∉ vis ∧ ∃ v ∈ front, G.Adj v w)
    (hnext_edge : ∀ w ∈ next, ∃ v ∈ front, T'.Adj v w) :
    IsBFSLevel G root (d + 1) T' (vis ∪ next) next := by
  have hnext_edist : ∀ w, w ∈ next ↔ G.edist root w = ((d + 1 : ℕ) : ℕ∞) := by
    intro w
    rw [hnext_mem w]
    constructor
    · rintro ⟨hnotvis, v, hvfront, hvw⟩
      have hvd : G.edist root v = (d : ℕ∞) := (h.2.2.1 v).mp hvfront
      have hle : G.edist root w ≤ ((d + 1 : ℕ) : ℕ∞) := by
        calc G.edist root w
            ≤ G.edist root v + G.edist v w := G.edist_triangle
          _ = (d : ℕ∞) + 1 := by rw [hvd, SimpleGraph.edist_eq_one_iff_adj.mpr hvw]
          _ = ((d + 1 : ℕ) : ℕ∞) := by simp
      have hgt : (d : ℕ∞) < G.edist root w := by
        by_contra hle'
        push Not at hle'
        exact hnotvis ((h.2.1 w).mpr hle')
      have hne_top : G.edist root w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
      lift G.edist root w to ℕ using hne_top with a ha
      have h1 : a ≤ d + 1 := Nat.cast_le.mp hle
      have h2 : d < a := Nat.cast_lt.mp hgt
      have haeq : a = d + 1 := by omega
      rw [haeq]
    · intro hed
      refine ⟨?_, ?_⟩
      · intro hvis
        have hle := (h.2.1 w).mp hvis
        rw [hed] at hle
        have hnat : d + 1 ≤ d := Nat.cast_le.mp hle
        omega
      · have hreach : G.Reachable root w :=
          SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hed]; exact ENat.natCast_ne_top _)
        obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
        have hplen : p.length = d + 1 := by
          rw [hp]
          have : (G.dist root w : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := by
            rw [hreach.coe_dist_eq_edist, hed]
          exact Nat.cast_injective this
        obtain ⟨v, h1, hv_adj⟩ := exists_pred_of_walk_length_succ p hplen
        have hv_ed : G.edist root v = (d : ℕ∞) := by
          have htri : G.edist root w ≤ G.edist root v + G.edist v w := G.edist_triangle
          rw [hed, SimpleGraph.edist_eq_one_iff_adj.mpr hv_adj] at htri
          have hne_top : G.edist root v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) h1
          lift G.edist root v to ℕ using hne_top with a ha
          have ha1 : a ≤ d := Nat.cast_le.mp h1
          have ha2 : d + 1 ≤ a + 1 := by
            have : ((d + 1 : ℕ) : ℕ∞) ≤ ((a + 1 : ℕ) : ℕ∞) := by simpa using htri
            exact Nat.cast_le.mp this
          have haeq : a = d := by omega
          rw [haeq]
        exact ⟨v, (h.2.2.1 v).mpr hv_ed, hv_adj⟩
  refine ⟨hT'G, ?_, hnext_edist, ?_⟩
  · intro x
    rw [Finset.mem_union, h.2.1 x, hnext_edist x]
    constructor
    · rintro (hle | heq)
      · exact hle.trans (by exact_mod_cast Nat.le_succ d)
      · exact heq.le
    · intro hle
      have hne_top : G.edist root x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
      lift G.edist root x to ℕ using hne_top with a ha
      have ha_le : a ≤ d + 1 := Nat.cast_le.mp hle
      rcases Nat.eq_or_lt_of_le ha_le with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl (by exact_mod_cast Nat.lt_succ_iff.mp hlt)
  · intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hvis | hnext
    · have hle : T'.edist root x ≤ G.edist root x := by
        calc T'.edist root x ≤ T.edist root x := SimpleGraph.edist_anti hTT'
          _ = G.edist root x := h.2.2.2 x hvis
      exact le_antisymm hle (SimpleGraph.edist_anti hT'G)
    · obtain ⟨v, hvfront, hvw⟩ := hnext_edge x hnext
      have hv_vis : v ∈ vis := (h.2.1 v).mpr ((h.2.2.1 v).mp hvfront).le
      have hvd : T.edist root v = (d : ℕ∞) := by
        rw [h.2.2.2 v hv_vis, (h.2.2.1 v).mp hvfront]
      have hle : T'.edist root x ≤ ((d + 1 : ℕ) : ℕ∞) := by
        calc T'.edist root x
            ≤ T'.edist root v + T'.edist v x := T'.edist_triangle
          _ ≤ T.edist root v + 1 := add_le_add (SimpleGraph.edist_anti hTT')
                (SimpleGraph.edist_eq_one_iff_adj.mpr hvw).le
          _ = ((d + 1 : ℕ) : ℕ∞) := by rw [hvd]; simp
      have hge : ((d + 1 : ℕ) : ℕ∞) ≤ T'.edist root x := by
        rw [← (hnext_edist x).mp hnext]
        exact SimpleGraph.edist_anti hT'G
      rw [(hnext_edist x).mp hnext]
      exact le_antisymm hle hge

private lemma isBFSLevel_expandSingleLocalStep {n : ℕ} {G H_pub : SimpleGraph (Fin n)}
    {heavy : Finset (Fin n)} (hHG : H_pub ≤ G)
    (hlight : ∀ u v, G.Adj u v → u ∉ heavy → H_pub.Adj u v)
    {root : Fin n} {d : ℕ} {T : SimpleGraph (Fin n)} {vis front : Finset (Fin n)}
    (h : IsBFSLevel G root d T vis front) (hdisj : Disjoint front heavy) :
    let res := expandSingleLocalStep H_pub T vis front
    IsBFSLevel G root (d + 1) res.1 res.2.1 res.2.2 := by
  classical
  dsimp only [expandSingleLocalStep]
  set newVerts : Finset (Fin n) :=
    Finset.univ.filter fun w ↦ w ∉ vis ∧ ∃ v ∈ front, H_pub.Adj v w
  set f : Fin n → SimpleGraph (Fin n) := fun w ↦
    if h : ∃ v ∈ front, H_pub.Adj v w then addSingleEdge ⊥ (Classical.choose h) w else ⊥
  set T' : SimpleGraph (Fin n) := T ⊔ ⨆ w ∈ newVerts, f w
  have hf_le : ∀ w, f w ≤ G := by
    intro w
    dsimp only [f]
    split_ifs with hex
    · exact addSingleEdge_le_iff.mpr ⟨bot_le, fun _ ↦ hHG (Classical.choose_spec hex).2⟩
    · exact bot_le
  have hT'_le : T' ≤ G := sup_le h.1 (iSup₂_le fun w _ ↦ hf_le w)
  refine isBFSLevel_step h le_sup_left hT'_le ?_ ?_
  · intro w
    simp only [newVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hnot, v, hv, hadj⟩; exact ⟨hnot, v, hv, hHG hadj⟩
    · rintro ⟨hnot, v, hv, hadj⟩
      exact ⟨hnot, v, hv, hlight v w hadj (Finset.disjoint_left.mp hdisj hv)⟩
  · intro w hw
    have hex : ∃ v ∈ front, H_pub.Adj v w :=
      ((Finset.mem_filter.mp hw).2).2
    refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, ?_⟩
    have hle : f w ≤ T' := (le_biSup f hw).trans le_sup_right
    refine hle ?_
    simp only [f, hex, ↓reduceDIte]
    exact adj_addSingleEdge ⊥ (H_pub.ne_of_adj (Classical.choose_spec hex).2)

private lemma isBFSLevel_expandSingleLocal {n : ℕ} {G H_pub : SimpleGraph (Fin n)}
    {heavy : Finset (Fin n)} (hHG : H_pub ≤ G)
    (hlight : ∀ u v, G.Adj u v → u ∉ heavy → H_pub.Adj u v)
    {root : Fin n} :
    ∀ (fuel d : ℕ) (T : SimpleGraph (Fin n)) (vis front : Finset (Fin n)),
      IsBFSLevel G root d T vis front →
      n - vis.card < fuel →
      let res := expandSingleLocal H_pub heavy fuel (T, vis, front)
      ∃ d' ≥ d, IsBFSLevel G root d' res.1 res.2.1 res.2.2 ∧
        (res.2.2 = ∅ ∨ ¬ Disjoint res.2.2 heavy)
  | 0, _, _, _, _, _, hfuel => by omega
  | fuel + 1, d, T, vis, front, h, hfuel => by
      classical
      rw [expandSingleLocal]
      by_cases hcond : front.Nonempty ∧ Disjoint front heavy
      · simp only [hcond]
        have hstep := isBFSLevel_expandSingleLocalStep hHG hlight h hcond.2
        set res1 := expandSingleLocalStep H_pub T vis front
        by_cases hne : res1.2.2.Nonempty
        · have hcard : vis.card < res1.2.1.card := by
            obtain ⟨w, hw⟩ := hne
            have hnot : w ∉ vis := by
              have hw' : w ∈ Finset.univ.filter
                  (fun w ↦ w ∉ vis ∧ ∃ v ∈ front, H_pub.Adj v w) := hw
              exact (Finset.mem_filter.mp hw').2.1
            have hsub : insert w vis ⊆ res1.2.1 := by
              intro x hx
              rw [Finset.mem_insert] at hx
              rcases hx with rfl | hx
              · exact Finset.mem_union_right _ hw
              · exact Finset.mem_union_left _ hx
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnot] at h1
            omega
          have hres1_le : res1.2.1.card ≤ n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ res1.2.1
          have hfuel' : n - res1.2.1.card < fuel := by omega
          obtain ⟨d', hd', hbfs', hterm⟩ :=
            isBFSLevel_expandSingleLocal hHG hlight fuel (d + 1) res1.1 res1.2.1 res1.2.2
              hstep hfuel'
          exact ⟨d', by omega, hbfs', hterm⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hstop : expandSingleLocal H_pub heavy fuel res1 = res1 := by
            cases fuel with
            | zero => rfl
            | succ fuel' =>
                rw [expandSingleLocal]
                dsimp only [res1] at hne ⊢
                simp only [hne, Finset.not_nonempty_empty, false_and, ↓reduceIte]
                rw [← hne]
          rw [hstop]
          exact ⟨d + 1, Nat.le_succ d, hstep, Or.inl hne⟩
      · simp only [hcond, ↓reduceIte]
        refine ⟨d, le_rfl, h, ?_⟩
        by_cases hne : front.Nonempty
        · exact Or.inr fun hd ↦ hcond ⟨hne, hd⟩
        · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- Counting lemma for heavy BFS layers: if every vertex `v ∈ heavy` has `G.degree v ≥ τ`,
then at most `3 * (n / (τ + 1))` distinct BFS levels from `root` can intersect `heavy`. -/
theorem card_heavy_bfs_levels_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (root : Fin n) (τ : ℕ) (heavy : Finset (Fin n))
    (hheavy : ∀ v ∈ heavy, τ ≤ G.degree v)
    (S : Finset ℕ)
    (hS : ∀ d ∈ S, ∃ v ∈ heavy, G.edist root v = (d : ℕ∞)) :
    S.card ≤ 3 * (n / (τ + 1)) := by
  classical
  have hclass : ∀ r : ℕ, (S.filter fun d ↦ d % 3 = r).card ≤ n / (τ + 1) := by
    intro r
    set Sr := S.filter fun d ↦ d % 3 = r
    let ball : ℕ → Finset (Fin n) := fun d ↦
      Finset.univ.filter fun w ↦
        G.edist root w = ((d - 1 : ℕ) : ℕ∞) ∨
        G.edist root w = (d : ℕ∞) ∨
        G.edist root w = ((d + 1 : ℕ) : ℕ∞)
    have hball_card : ∀ d ∈ Sr, τ + 1 ≤ (ball d).card := by
      intro d hd
      obtain ⟨v, hv_heavy, hv_ed⟩ := hS d (Finset.mem_filter.mp hd).1
      have hsub : insert v (G.neighborFinset v) ⊆ ball d := by
        intro w hw
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw_nb
        · exact Or.inr (Or.inl hv_ed)
        · have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw_nb
          have h1 : G.edist root w ≤ ((d + 1 : ℕ) : ℕ∞) := by
            calc G.edist root w ≤ G.edist root v + G.edist v w := G.edist_triangle
              _ = (d : ℕ∞) + 1 := by rw [hv_ed, SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
              _ = ((d + 1 : ℕ) : ℕ∞) := by simp
          have h2 : (d : ℕ∞) ≤ G.edist root w + 1 := by
            calc (d : ℕ∞) = G.edist root v := hv_ed.symm
              _ ≤ G.edist root w + G.edist w v := G.edist_triangle
              _ = G.edist root w + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm]
          have hne_top : G.edist root w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1
          lift G.edist root w to ℕ using hne_top with a ha
          have ha1 : a ≤ d + 1 := Nat.cast_le.mp h1
          have ha2 : d ≤ a + 1 := by
            have : (d : ℕ∞) ≤ ((a + 1 : ℕ) : ℕ∞) := by simpa using h2
            exact Nat.cast_le.mp this
          have hcases : a = d - 1 ∨ a = d ∨ a = d + 1 := by omega
          rcases hcases with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
        SimpleGraph.card_neighborFinset_eq_degree] at hcard
      have hdeg := hheavy v hv_heavy
      omega
    have hdisj : Set.PairwiseDisjoint (Sr : Set ℕ) ball := by
      intro d₁ hd₁ d₂ hd₂ hne
      have hr1 : d₁ % 3 = r := (Finset.mem_filter.mp hd₁).2
      have hr2 : d₂ % 3 = r := (Finset.mem_filter.mp hd₂).2
      change Disjoint (ball d₁) (ball d₂)
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      have hdiff : d₁ + 3 ≤ d₂ ∨ d₂ + 3 ≤ d₁ := by omega
      rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2 <;>
        (rw [h1] at h2; have := Nat.cast_injective h2; omega)
    have hsum : Sr.card * (τ + 1) ≤ n := by
      calc Sr.card * (τ + 1)
          = ∑ _d ∈ Sr, (τ + 1) := by simp
        _ ≤ ∑ d ∈ Sr, (ball d).card := Finset.sum_le_sum fun d hd ↦ hball_card d hd
        _ = (Sr.biUnion ball).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos τ)).mpr hsum
  have hpart : S ⊆ (S.filter fun d ↦ d % 3 = 0) ∪
      ((S.filter fun d ↦ d % 3 = 1) ∪ (S.filter fun d ↦ d % 3 = 2)) := by
    intro d hd
    have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, h⟩))
  have hle := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
  have hle2 := Finset.card_union_le (S.filter fun d ↦ d % 3 = 1) (S.filter fun d ↦ d % 3 = 2)
  have h0 := hclass 0
  have h1 := hclass 1
  have h2 := hclass 2
  omega

/-- Bits to encode a triple `(r, v, w) : Fin k × Fin n × Fin n`. -/
@[expose] def multiEdgeBits (k n : ℕ) : ℕ :=
  vertexBits k + edgePairBits n

/-- Encode a triple `(r, (v, w)) : Fin k × (Fin n × Fin n)` into `multiEdgeBits k n` bits. -/
def encodeTriple (k n : ℕ) (t : Fin k × (Fin n × Fin n)) : Fin (multiEdgeBits k n) → Bool :=
  fun idx ↦
    if h : idx.1 < vertexBits k then
      BlackboardProtocol.natToBits (vertexBits k) t.1.1 ⟨idx.1, h⟩
    else
      encodePair n t.2
        ⟨idx.1 - vertexBits k, by have := idx.2; unfold multiEdgeBits at this; omega⟩

/-- Decode `multiEdgeBits k n` bits into `Option (Fin k × (Fin n × Fin n))`. -/
def decodeTriple (k n : ℕ) (bits : Fin (multiEdgeBits k n) → Bool) :
    Option (Fin k × (Fin n × Fin n)) :=
  let rNat := BlackboardProtocol.bitsToNat fun j : Fin (vertexBits k) ↦
    bits ⟨j.1, by unfold multiEdgeBits; omega⟩
  if hr : rNat < k then
    match decodePair n (fun j : Fin (edgePairBits n) ↦
        bits ⟨vertexBits k + j.1, by unfold multiEdgeBits; omega⟩) with
    | some uv => some (⟨rNat, hr⟩, uv)
    | none => none
  else none

/-- Decoding a triple inverts encoding. -/
theorem decodeTriple_encodeTriple (k n : ℕ) (t : Fin k × (Fin n × Fin n)) :
    decodeTriple k n (encodeTriple k n t) = some t := by
  rcases t with ⟨r, uv⟩
  have hr : r.1 < 2 ^ vertexBits k := lt_trans r.2 (lt_two_pow_vertexBits k)
  have hfr : (fun j : Fin (vertexBits k) ↦
      encodeTriple k n (r, uv) ⟨j.1, by unfold multiEdgeBits; omega⟩) =
      BlackboardProtocol.natToBits (vertexBits k) r.1 := by
    funext j; simp [encodeTriple, j.2]
  have hfuv : (fun j : Fin (edgePairBits n) ↦
      encodeTriple k n (r, uv) ⟨vertexBits k + j.1, by unfold multiEdgeBits; omega⟩) =
      encodePair n uv := by
    funext j
    have hnlt : ¬ (vertexBits k + j.1 < vertexBits k) := by omega
    simp only [encodeTriple, hnlt, ↓reduceDIte]
    exact congrArg (encodePair n uv) (Fin.ext (by simp))
  have hr' : BlackboardProtocol.bitsToNat
      (fun j : Fin (vertexBits k) ↦
        encodeTriple k n (r, uv) ⟨j.1, by unfold multiEdgeBits; omega⟩) = r.1 := by
    rw [hfr]; exact BlackboardProtocol.bitsToNat_natToBits (vertexBits k) r.1 hr
  simp only [decodeTriple, hr', r.2, ↓reduceDIte, hfuv, decodePair_encodePair]

/-- Canonical list of all triples `(r, (v, w)) : Fin k × (Fin n × Fin n)`. -/
def allTriples (k n : ℕ) : List (Fin k × (Fin n × Fin n)) :=
  (List.finRange k).flatMap fun r ↦ (allVertexPairs n).map fun uv ↦ (r, uv)

private lemma mem_allTriples {k n : ℕ} (r : Fin k) (u v : Fin n) :
    (r, (u, v)) ∈ allTriples k n := by
  simp only [allTriples, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  exact ⟨r, (u, v), mem_allVertexPairs u v, rfl⟩

/-- Find the first triple `(r, (v, w))` where `v ∈ st.front r`, `w ∉ st.vis r`, and
`Gj.Adj v w`. -/
noncomputable def findFrontierEdge {n k : ℕ} (st : MultiBFSState n k)
    (Gj : SimpleGraph (Fin n)) : Option (Fin k × (Fin n × Fin n)) := by
  classical
  exact (allTriples k n).find? fun t ↦
    decide (t.2.1 ∈ st.front t.1 ∧ t.2.2 ∉ st.vis t.1 ∧ Gj.Adj t.2.1 t.2.2)

/-- Combined synchronized multi-BFS protocol: runs `sweepsLeft` heavy-layer sweeps (each sweeping
all `s` sites and interleaving zero-cost local light expansions) using a single global edge
budget `rem` across all sweeps and all `k` trees. -/
noncomputable def bbMultiBFSLoop (n s k : ℕ) (H_pub : SimpleGraph (Fin n))
    (heavy : Finset (Fin n)) :
    (sweepsLeft : ℕ) → (sites : List (Fin s)) → (rem : ℕ) → MultiBFSState n k →
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (Fin k → SimpleGraph (Fin n))
  | 0, [], _, st => .output (st.expandAllLocal H_pub heavy).tree
  | sweeps + 1, [], rem, st =>
      bbMultiBFSLoop n s k H_pub heavy sweeps (List.finRange s) rem
        ((st.advanceAll).expandAllLocal H_pub heavy)
  | _, _ :: _, 0, st => .output st.tree
  | sweeps, j :: rest, rem + 1, st =>
      .speak j
        (fun Gj ↦ (findFrontierEdge st Gj).isSome)
        (bbMultiBFSLoop n s k H_pub heavy sweeps rest (rem + 1) st)
        (BlackboardProtocol.sendBits j (multiEdgeBits k n)
          (fun Gj ↦
            match findFrontierEdge st Gj with
            | some t => encodeTriple k n t
            | none => fun _ ↦ false)
          (fun bits ↦
            match decodeTriple k n bits with
            | some (r, (v, w)) =>
                bbMultiBFSLoop n s k H_pub heavy sweeps (j :: rest) rem (st.addEdge r v w)
            | none => .output st.tree))
termination_by sweeps sites rem _ => (sweeps, sites.length + rem)

/-- Exact worst-case bit-depth bound for `bbMultiBFSLoop`:
`≤ sweepsLeft * s + sites.length + rem * (1 + multiEdgeBits k n)` bits. -/
theorem depth_bbMultiBFSLoop_le (n s k : ℕ) (H_pub : SimpleGraph (Fin n))
    (heavy : Finset (Fin n)) :
    ∀ (sweepsLeft : ℕ) (sites : List (Fin s)) (rem : ℕ) (st : MultiBFSState n k),
      (bbMultiBFSLoop n s k H_pub heavy sweepsLeft sites rem st).depth ≤
        sweepsLeft * s + sites.length + rem * (1 + multiEdgeBits k n)
  | 0, [], _, _ => by simp [bbMultiBFSLoop]
  | sweeps + 1, [], rem, st => by
      rw [bbMultiBFSLoop]
      have ih := depth_bbMultiBFSLoop_le n s k H_pub heavy sweeps (List.finRange s) rem
        ((st.advanceAll).expandAllLocal H_pub heavy)
      simp only [List.length_finRange, List.length_nil, add_zero] at ih ⊢
      have hmul : (sweeps + 1) * s = sweeps * s + s := by ring
      omega
  | _, _ :: _, 0, _ => by simp [bbMultiBFSLoop]
  | sweeps, j :: rest, rem + 1, st => by
      rw [bbMultiBFSLoop]
      simp only [BlackboardProtocol.depth_speak, List.length_cons]
      have hfalse := depth_bbMultiBFSLoop_le n s k H_pub heavy sweeps rest (rem + 1) st
      let cont : (Fin (multiEdgeBits k n) → Bool) →
          BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (Fin k → SimpleGraph (Fin n)) :=
        fun bits ↦
          match decodeTriple k n bits with
          | some (r, (v, w)) =>
              bbMultiBFSLoop n s k H_pub heavy sweeps (j :: rest) rem (st.addEdge r v w)
          | none => .output st.tree
      have hcont : ∀ bits,
          (cont bits).depth ≤
            sweeps * s + (rest.length + 1) + rem * (1 + multiEdgeBits k n) := by
        intro bits
        dsimp only [cont]
        cases decodeTriple k n bits with
        | none => simp [BlackboardProtocol.depth_output]
        | some t =>
            rcases t with ⟨r, ⟨v, w⟩⟩
            simpa [List.length_cons] using
              depth_bbMultiBFSLoop_le n s k H_pub heavy sweeps (j :: rest) rem (st.addEdge r v w)
      have htrue := BlackboardProtocol.depth_sendBits_le (s := s)
        (X := fun _ ↦ SimpleGraph (Fin n)) j (multiEdgeBits k n)
        (fun Gj ↦
          match findFrontierEdge st Gj with
          | some t => encodeTriple k n t
          | none => fun _ ↦ false)
        cont hcont
      have hmul : (rem + 1) * (1 + multiEdgeBits k n) =
          rem * (1 + multiEdgeBits k n) + 1 + multiEdgeBits k n := by ring
      dsimp only [cont] at htrue
      omega
termination_by sweeps sites rem _ => (sweeps, sites.length + rem)

/-- Unvisited-vertex potential across all `k` BFS trees. -/
def unvisitedPotential {n k : ℕ} (st : MultiBFSState n k) : ℕ :=
  ∑ r : Fin k, (n - (st.vis r).card)

private lemma unvisitedPotential_addEdge {n k : ℕ} (st : MultiBFSState n k)
    {r : Fin k} {v w : Fin n} (hw : w ∉ st.vis r) :
    unvisitedPotential (st.addEdge r v w) + 1 = unvisitedPotential st := by
  classical
  unfold unvisitedPotential MultiBFSState.addEdge
  dsimp only
  have h1 := Finset.add_sum_erase Finset.univ
    (fun r' : Fin k ↦ n - (Function.update st.vis r (insert w (st.vis r)) r').card)
    (Finset.mem_univ r)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun r' : Fin k ↦ n - (st.vis r').card) (Finset.mem_univ r)
  have hrest : ∑ r' ∈ Finset.univ.erase r,
      (n - (Function.update st.vis r (insert w (st.vis r)) r').card) =
      ∑ r' ∈ Finset.univ.erase r, (n - (st.vis r').card) := by
    refine Finset.sum_congr rfl fun r' hr' ↦ ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
  have hcard_lt : (st.vis r).card < n := by
    have hsub : insert w (st.vis r) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw, Finset.card_univ, Fintype.card_fin] at hle
    omega
  rw [← h1, ← h2, hrest]
  simp only [Function.update_self, Finset.card_insert_of_notMem hw]
  omega

private lemma vis_card_mono_expandSingleLocal {n : ℕ} (H_pub : SimpleGraph (Fin n))
    (heavy : Finset (Fin n)) :
    ∀ (fuel : ℕ) (T : SimpleGraph (Fin n)) (vis front : Finset (Fin n)),
      vis.card ≤ (expandSingleLocal H_pub heavy fuel (T, vis, front)).2.1.card
  | 0, _, _, _ => le_rfl
  | fuel + 1, T, vis, front => by
      classical
      rw [expandSingleLocal]
      split_ifs
      · have h1 : vis.card ≤ (expandSingleLocalStep H_pub T vis front).2.1.card := by
          dsimp only [expandSingleLocalStep]
          exact Finset.card_le_card Finset.subset_union_left
        exact h1.trans (vis_card_mono_expandSingleLocal H_pub heavy fuel _ _ _)
      · exact le_rfl

private lemma unvisitedPotential_expandAllLocal_le {n k : ℕ} (H_pub : SimpleGraph (Fin n))
    (heavy : Finset (Fin n)) (st : MultiBFSState n k) :
    unvisitedPotential (st.expandAllLocal H_pub heavy) ≤ unvisitedPotential st := by
  unfold unvisitedPotential MultiBFSState.expandAllLocal
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have h := vis_card_mono_expandSingleLocal H_pub heavy (n + 1) (st.tree r) (st.vis r) (st.front r)
  dsimp only
  omega

private def IsMidSweep {n s k : ℕ} (D : DistributedGraph s (Fin n))
    (roots : Fin k → Fin n) (sites : List (Fin s)) (d : Fin k → ℕ)
    (st : MultiBFSState n k) : Prop :=
  ∀ r : Fin k, ∃ (T0 : SimpleGraph (Fin n)) (vis0 : Finset (Fin n)),
    IsBFSLevel D.unionGraph (roots r) (d r) T0 vis0 (st.front r) ∧
    T0 ≤ st.tree r ∧
    st.tree r ≤ D.unionGraph ∧
    st.vis r = vis0 ∪ st.next r ∧
    Disjoint vis0 (st.next r) ∧
    (∀ w ∈ st.next r, ∃ v ∈ st.front r, (st.tree r).Adj v w) ∧
    (∀ j : Fin s, j ∉ sites → ∀ v ∈ st.front r, ∀ w : Fin n,
      (D j).Adj v w → w ∈ st.vis r)

private lemma bbMultiBFSLoop_props {n s k : ℕ} (D : DistributedGraph s (Fin n))
    (H_pub : SimpleGraph (Fin n)) (heavy : Finset (Fin n))
    (hHG : H_pub ≤ D.unionGraph)
    (hlight : ∀ u v, D.unionGraph.Adj u v → u ∉ heavy → H_pub.Adj u v)
    (roots : Fin k → Fin n)
    (maxHeavy : ℕ)
    (hmaxHeavy : ∀ r : Fin k, ∀ (S : Finset ℕ),
      (∀ d ∈ S, ∃ v ∈ heavy, D.unionGraph.edist (roots r) v = (d : ℕ∞)) →
      S.card ≤ maxHeavy) :
    ∀ (sweepsLeft : ℕ) (sites : List (Fin s)) (rem : ℕ) (st : MultiBFSState n k)
      (d : Fin k → ℕ) (seen : Fin k → Finset ℕ),
      IsMidSweep D roots sites d st →
      unvisitedPotential st < rem →
      (∀ r, ∀ lvl ∈ seen r, lvl < d r ∧ ∃ v ∈ heavy, D.unionGraph.edist (roots r) v = (lvl : ℕ∞)) →
      (∀ r, st.front r = ∅ ∨ ¬ Disjoint (st.front r) heavy) →
      (∀ r, (seen r).card + sweepsLeft ≥ maxHeavy + 1 ∨ st.front r = ∅) →
      let trees := (bbMultiBFSLoop n s k H_pub heavy sweepsLeft sites rem st).run D
      ∀ r : Fin k, trees r ≤ D.unionGraph ∧
        ∀ x : Fin n, (trees r).edist (roots r) x = D.unionGraph.edist (roots r) x
  | 0, [], _, st, d, seen, hmid, _, hseen, _, hbudget => by
      classical
      rw [bbMultiBFSLoop]
      simp only [BlackboardProtocol.run_output]
      intro r
      obtain ⟨T0, vis0, hbfs, hT0, hTG, _, _, _, _⟩ := hmid r
      have hfront_empty : st.front r = ∅ := by
        rcases hbudget r with hge | hempty
        · exfalso
          have hcard := hmaxHeavy r (seen r) fun lvl hlvl ↦ (hseen r lvl hlvl).2
          omega
        · exact hempty
      have hcompl := isBFSLevel_empty_front_complete (hfront_empty ▸ hbfs)
      have hexp_tree : (st.expandAllLocal H_pub heavy).tree r = st.tree r := by
        simp only [MultiBFSState.expandAllLocal]
        rw [expandSingleLocal]
        simp [hfront_empty]
      rw [hexp_tree]
      refine ⟨hTG, fun x ↦ ?_⟩
      exact le_antisymm ((SimpleGraph.edist_anti hT0).trans (hcompl x).le)
        (SimpleGraph.edist_anti hTG)
  | sweeps + 1, [], rem, st, d, seen, hmid, hrem, hseen, hfront_heavy, hbudget => by
      classical
      rw [bbMultiBFSLoop]
      have hadv : ∀ r : Fin k,
          IsBFSLevel D.unionGraph (roots r) (d r + 1)
            (st.advanceAll.tree r) (st.advanceAll.vis r) (st.advanceAll.front r) := by
        intro r
        obtain ⟨T0, vis0, hbfs, hT0, hTG, hvis, hdisj_vn, hnext_edge, hall⟩ := hmid r
        have hnext_mem :
            ∀ w, w ∈ st.next r ↔ w ∉ vis0 ∧ ∃ v ∈ st.front r, D.unionGraph.Adj v w := by
          intro w
          constructor
          · intro hw
            refine ⟨Finset.disjoint_right.mp hdisj_vn hw, ?_⟩
            obtain ⟨v, hv, hadj⟩ := hnext_edge w hw
            exact ⟨v, hv, hTG hadj⟩
          · rintro ⟨hnotvis, v, hv, hadj⟩
            obtain ⟨j, hj⟩ := (D.unionGraph_adj v w).mp hadj
            have hw_vis : w ∈ st.vis r := hall j (by simp) v hv w hj
            rw [hvis, Finset.mem_union] at hw_vis
            exact hw_vis.resolve_left hnotvis
        simpa only [MultiBFSState.advanceAll, hvis] using
          isBFSLevel_step hbfs hT0 hTG hnext_mem hnext_edge
      set st1 := st.advanceAll.expandAllLocal H_pub heavy
      have hexp : ∀ r : Fin k, ∃ d' ≥ d r + 1,
          IsBFSLevel D.unionGraph (roots r) d' (st1.tree r) (st1.vis r) (st1.front r) ∧
          (st1.front r = ∅ ∨ ¬ Disjoint (st1.front r) heavy) := by
        intro r
        have hfuel : n - (st.advanceAll.vis r).card < n + 1 := by omega
        exact isBFSLevel_expandSingleLocal hHG hlight (n + 1) (d r + 1)
          (st.advanceAll.tree r) (st.advanceAll.vis r) (st.advanceAll.front r) (hadv r) hfuel
      let d1 : Fin k → ℕ := fun r ↦ Classical.choose (hexp r)
      have hd1_ge : ∀ r, d r + 1 ≤ d1 r := fun r ↦ (Classical.choose_spec (hexp r)).1
      have hbfs1 : ∀ r, IsBFSLevel D.unionGraph (roots r) (d1 r)
          (st1.tree r) (st1.vis r) (st1.front r) := fun r ↦ (Classical.choose_spec (hexp r)).2.1
      have hfront1 : ∀ r, st1.front r = ∅ ∨ ¬ Disjoint (st1.front r) heavy :=
        fun r ↦ (Classical.choose_spec (hexp r)).2.2
      let seen1 : Fin k → Finset ℕ := fun r ↦
        if st.front r = ∅ then seen r else insert (d r) (seen r)
      have hseen1 : ∀ r, ∀ lvl ∈ seen1 r,
          lvl < d1 r ∧ ∃ v ∈ heavy, D.unionGraph.edist (roots r) v = (lvl : ℕ∞) := by
        intro r lvl hlvl
        dsimp only [seen1] at hlvl
        split_ifs at hlvl with hempty
        · obtain ⟨hlt, hex⟩ := hseen r lvl hlvl
          exact ⟨lt_of_lt_of_le hlt (by have := hd1_ge r; omega), hex⟩
        · rw [Finset.mem_insert] at hlvl
          rcases hlvl with rfl | hold
          · refine ⟨by have := hd1_ge r; omega, ?_⟩
            have hnd : ¬ Disjoint (st.front r) heavy := (hfront_heavy r).resolve_left hempty
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨v, hv_front, hv_heavy⟩ := hnd
            obtain ⟨_, _, hbfs, _⟩ := hmid r
            exact ⟨v, hv_heavy, (hbfs.2.2.1 v).mp hv_front⟩
          · obtain ⟨hlt, hex⟩ := hseen r lvl hold
            exact ⟨lt_of_lt_of_le hlt (by have := hd1_ge r; omega), hex⟩
      have hmid1 : IsMidSweep D roots (List.finRange s) d1 st1 := by
        intro r
        refine ⟨st1.tree r, st1.vis r, hbfs1 r, le_rfl, (hbfs1 r).1, ?_, ?_, ?_, ?_⟩
        · simp [st1, MultiBFSState.expandAllLocal]
        · simp [st1, MultiBFSState.expandAllLocal]
        · intro w hw; simp [st1, MultiBFSState.expandAllLocal] at hw
        · intro j hj; exact absurd (List.mem_finRange j) hj
      have hrem1 : unvisitedPotential st1 < rem := by
        have hle := unvisitedPotential_expandAllLocal_le H_pub heavy st.advanceAll
        have hsame : unvisitedPotential st.advanceAll = unvisitedPotential st := rfl
        dsimp only [st1]
        omega
      have hbudget1 : ∀ r, (seen1 r).card + sweeps ≥ maxHeavy + 1 ∨ st1.front r = ∅ := by
        intro r
        by_cases hempty : st.front r = ∅
        · right
          obtain ⟨_, _, _, _, _, _, _, hnext_edge, _⟩ := hmid r
          have hnext_empty : st.next r = ∅ := by
            ext w; simp only [Finset.notMem_empty, iff_false]
            intro hw
            obtain ⟨v, hv, _⟩ := hnext_edge w hw
            simp [hempty] at hv
          have h1 : st.advanceAll.front r = ∅ := hnext_empty
          simp only [st1, MultiBFSState.expandAllLocal]
          rw [expandSingleLocal]
          simp [h1]
        · left
          have hnot_mem : d r ∉ seen r := fun hmem ↦ (lt_irrefl (d r)) (hseen r (d r) hmem).1
          have hcard1 : (seen1 r).card = (seen r).card + 1 := by
            simp [seen1, hempty, Finset.card_insert_of_notMem hnot_mem]
          have h0 := (hbudget r).resolve_right hempty
          rw [hcard1]
          omega
      exact bbMultiBFSLoop_props D H_pub heavy hHG hlight roots maxHeavy hmaxHeavy
        sweeps (List.finRange s) rem st1 d1 seen1 hmid1 hrem1 hseen1 hfront1 hbudget1
  | _, _ :: _, 0, _, _, _, _, hrem, _, _, _ => by omega
  | sweeps, j :: rest, rem + 1, st, d, seen, hmid, hrem, hseen, hfront_heavy, hbudget => by
      classical
      rw [bbMultiBFSLoop]
      simp only [BlackboardProtocol.run_speak]
      by_cases hsome : (findFrontierEdge st (D j)).isSome
      · simp only [hsome, ↓reduceIte, BlackboardProtocol.run_sendBits]
        obtain ⟨⟨r0, ⟨v0, w0⟩⟩, hfind⟩ := Option.isSome_iff_exists.mp hsome
        simp only [hfind, decodeTriple_encodeTriple]
        have hpred : v0 ∈ st.front r0 ∧ w0 ∉ st.vis r0 ∧ (D j).Adj v0 w0 := by
          have := List.find?_some hfind
          simpa [decide_eq_true_eq] using this
        set st' := st.addEdge r0 v0 w0
        have hrem' : unvisitedPotential st' < rem := by
          have hs := unvisitedPotential_addEdge st (r := r0) (v := v0) (w := w0) hpred.2.1
          dsimp only [st']
          omega
        have hmid' : IsMidSweep D roots (j :: rest) d st' := by
          intro r
          obtain ⟨T0, vis0, hbfs, hT0, hTG, hvis, hdisj_vn, hnext_edge, hall⟩ := hmid r
          by_cases hrr : r = r0
          · subst hrr
            have hT0' : T0 ≤ st'.tree r := by
              simp only [st', MultiBFSState.addEdge, Function.update_self]
              exact hT0.trans (le_addSingleEdge _ _ _)
            have hTG' : st'.tree r ≤ D.unionGraph := by
              simp only [st', MultiBFSState.addEdge, Function.update_self]
              exact addSingleEdge_le_iff.mpr
                ⟨hTG, fun _ ↦ (D.unionGraph_adj v0 w0).mpr ⟨j, hpred.2.2⟩⟩
            have hw0_not_vis0 : w0 ∉ vis0 := fun h ↦
              hpred.2.1 (by rw [hvis]; exact Finset.mem_union_left _ h)
            refine ⟨T0, vis0, hbfs, hT0', hTG', ?_, ?_, ?_, ?_⟩
            · simp only [st', MultiBFSState.addEdge, Function.update_self, hvis,
                Finset.union_insert]
            · simp only [st', MultiBFSState.addEdge, Function.update_self,
                Finset.disjoint_insert_right]
              exact ⟨hw0_not_vis0, hdisj_vn⟩
            · intro w hw
              simp only [st', MultiBFSState.addEdge, Function.update_self,
                Finset.mem_insert] at hw ⊢
              rcases hw with rfl | hwon
              · exact ⟨v0, hpred.1, adj_addSingleEdge _ ((D j).ne_of_adj hpred.2.2)⟩
              · obtain ⟨v, hv, hadj⟩ := hnext_edge w hwon
                exact ⟨v, hv, le_addSingleEdge _ _ _ hadj⟩
            · intro j' hj' v hv w hadj
              simp only [st', MultiBFSState.addEdge, Function.update_self, Finset.mem_insert]
              exact Or.inr (hall j' hj' v hv w hadj)
          · refine ⟨T0, vis0, hbfs, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp only [st', MultiBFSState.addEdge, Function.update_of_ne hrr]
            · exact hT0
            · exact hTG
            · exact hvis
            · exact hdisj_vn
            · exact hnext_edge
            · exact hall
        exact bbMultiBFSLoop_props D H_pub heavy hHG hlight roots maxHeavy hmaxHeavy
          sweeps (j :: rest) rem st' d seen hmid' hrem' hseen hfront_heavy hbudget
      · simp only [hsome]
        have hfind : findFrontierEdge st (D j) = none :=
          Option.not_isSome_iff_eq_none.mp hsome
        have hmid' : IsMidSweep D roots rest d st := by
          intro r
          obtain ⟨T0, vis0, hbfs, hT0, hTG, hvis, hdisj_vn, hnext_edge, hall⟩ := hmid r
          refine ⟨T0, vis0, hbfs, hT0, hTG, hvis, hdisj_vn, hnext_edge, ?_⟩
          intro j' hj' v hv w hadj
          by_cases hjj : j' = j
          · subst hjj
            by_contra hnot
            have hnone := List.find?_eq_none.mp hfind (r, (v, w)) (mem_allTriples r v w)
            simp only [decide_eq_true_eq, not_and] at hnone
            exact hnone hv hnot hadj
          · exact hall j' (fun hm ↦ by
              rw [List.mem_cons] at hm
              rcases hm with rfl | hr
              · exact hjj rfl
              · exact hj' hr) v hv w hadj
        exact bbMultiBFSLoop_props D H_pub heavy hHG hlight roots maxHeavy hmaxHeavy
          sweeps rest (rem + 1) st d seen hmid' hrem hseen hfront_heavy hbudget
termination_by sweeps sites rem _ => (sweeps, sites.length + rem)

/-- Synchronized Heavy-Frontier Multi-BFS blackboard protocol for `k` roots `roots : Fin k → Fin n`
given Phase 1 output `(H_pub, heavy)` and heavy-layer cap `maxHeavy`. -/
noncomputable def bbMultiBFS (n s k maxHeavy : ℕ) (H_pub : SimpleGraph (Fin n))
    (heavy : Finset (Fin n)) (roots : Fin k → Fin n) :
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (Fin k → SimpleGraph (Fin n)) :=
  bbMultiBFSLoop n s k H_pub heavy (maxHeavy + 1) (List.finRange s) (k * n + 1)
    ((MultiBFSState.init roots).expandAllLocal H_pub heavy)

/-- Depth bound and exact BFS correctness of `bbMultiBFS`. -/
theorem bbMultiBFS_correct {n s k maxHeavy : ℕ} (H_pub : SimpleGraph (Fin n))
    (heavy : Finset (Fin n)) (roots : Fin k → Fin n) :
    let P := bbMultiBFS n s k maxHeavy H_pub heavy roots
    P.depth ≤ (maxHeavy + 2) * s + (k * n + 1) * (1 + multiEdgeBits k n) ∧
      ∀ D : DistributedGraph s (Fin n),
        H_pub ≤ D.unionGraph →
        (∀ u v, D.unionGraph.Adj u v → u ∉ heavy → H_pub.Adj u v) →
        (∀ r : Fin k, ∀ (S : Finset ℕ),
          (∀ d ∈ S, ∃ v ∈ heavy, D.unionGraph.edist (roots r) v = (d : ℕ∞)) →
          S.card ≤ maxHeavy) →
        ∀ r : Fin k, (P.run D) r ≤ D.unionGraph ∧
          ∀ x : Fin n, ((P.run D) r).edist (roots r) x = D.unionGraph.edist (roots r) x := by
  intro P
  refine ⟨?_, fun D hHG hlight hmaxHeavy ↦ ?_⟩
  · have hd := depth_bbMultiBFSLoop_le n s k H_pub heavy (maxHeavy + 1) (List.finRange s)
      (k * n + 1) ((MultiBFSState.init roots).expandAllLocal H_pub heavy)
    simp only [List.length_finRange] at hd
    have hmul : (maxHeavy + 2) * s = (maxHeavy + 1) * s + s := by ring
    change (bbMultiBFSLoop n s k H_pub heavy (maxHeavy + 1) (List.finRange s) (k * n + 1)
      ((MultiBFSState.init roots).expandAllLocal H_pub heavy)).depth ≤ _
    omega
  · set st0 := (MultiBFSState.init roots).expandAllLocal H_pub heavy
    have hexp : ∀ r : Fin k, ∃ d' ≥ 0,
        IsBFSLevel D.unionGraph (roots r) d' (st0.tree r) (st0.vis r) (st0.front r) ∧
        (st0.front r = ∅ ∨ ¬ Disjoint (st0.front r) heavy) := by
      intro r
      have hfuel : n - ({roots r} : Finset (Fin n)).card < n + 1 := by omega
      exact isBFSLevel_expandSingleLocal hHG hlight (n + 1) 0 ⊥ {roots r} {roots r}
        (isBFSLevel_zero D.unionGraph (roots r)) hfuel
    let d0 : Fin k → ℕ := fun r ↦ Classical.choose (hexp r)
    have hbfs0 : ∀ r, IsBFSLevel D.unionGraph (roots r) (d0 r)
        (st0.tree r) (st0.vis r) (st0.front r) := fun r ↦ (Classical.choose_spec (hexp r)).2.1
    have hfront0 : ∀ r, st0.front r = ∅ ∨ ¬ Disjoint (st0.front r) heavy :=
      fun r ↦ (Classical.choose_spec (hexp r)).2.2
    have hmid0 : IsMidSweep D roots (List.finRange s) d0 st0 := by
      intro r
      refine ⟨st0.tree r, st0.vis r, hbfs0 r, le_rfl, (hbfs0 r).1, ?_, ?_, ?_, ?_⟩
      · simp [st0, MultiBFSState.expandAllLocal]
      · simp [st0, MultiBFSState.expandAllLocal]
      · intro w hw; simp [st0, MultiBFSState.expandAllLocal] at hw
      · intro j hj; exact absurd (List.mem_finRange j) hj
    have hrem0 : unvisitedPotential st0 < k * n + 1 := by
      have hle : unvisitedPotential st0 ≤ k * n := by
        calc unvisitedPotential st0
            ≤ ∑ _r : Fin k, n := Finset.sum_le_sum fun r _ ↦ Nat.sub_le n _
          _ = k * n := by simp
      omega
    exact bbMultiBFSLoop_props D H_pub heavy hHG hlight roots maxHeavy hmaxHeavy
      (maxHeavy + 1) (List.finRange s) (k * n + 1) st0 d0 (fun _ ↦ ∅) hmid0 hrem0
      (fun _ _ h ↦ by simp at h) hfront0 (fun _ ↦ Or.inl (by simp))

/-- **Repaired Exact BFS Protocol (`alg:bfs`, `thm:bfs`, `main.tex:756`, `main.tex:783`) for bounded
eccentricity `D`**: exact BFS tree from root `root : Fin n` in at most
`(D + 3) * s + (n + 1) * (1 + multiEdgeBits 1 n)` bits (`O((D + 1) * s + n log n)` bits, hence
`O~(n + s)` for bounded diameter `D = O(1)`). -/
theorem thm_bfs_diameter {n s D_ecc : ℕ} (root : Fin n) :
    let P := (bbMultiBFS n s 1 (D_ecc + 1) ⊥ Finset.univ (fun _ ↦ root)).map (fun f ↦ f 0)
    P.depth ≤ (D_ecc + 3) * s + (n + 1) * (1 + multiEdgeBits 1 n) ∧
      ∀ D : DistributedGraph s (Fin n),
        (∀ v : Fin n, D.unionGraph.Reachable root v → D.unionGraph.dist root v ≤ D_ecc) →
        P.run D ≤ D.unionGraph ∧
          ∀ v : Fin n, (P.run D).edist root v = D.unionGraph.edist root v := by
  intro P
  have h := bbMultiBFS_correct (n := n) (s := s) (k := 1) (maxHeavy := D_ecc + 1)
    ⊥ Finset.univ (fun _ ↦ root)
  refine ⟨?_, fun D hecc ↦ ?_⟩
  · have hmap := BlackboardProtocol.depth_map_le (fun f : Fin 1 → SimpleGraph (Fin n) ↦ f 0)
      (bbMultiBFS n s 1 (D_ecc + 1) ⊥ Finset.univ (fun _ ↦ root))
    have h1 := h.1
    have ha : D_ecc + 1 + 2 = D_ecc + 3 := by omega
    have hb : 1 * n = n := one_mul n
    dsimp only [P]
    rw [ha, hb] at h1
    omega
  · have hrun := h.2 D bot_le (fun _ _ _ hu ↦ absurd (Finset.mem_univ _) hu)
      (fun _ S hS ↦ by
        have hsub : S ⊆ Finset.range (D_ecc + 1) := by
          intro d hd
          obtain ⟨v, _, hv⟩ := hS d hd
          have hreach : D.unionGraph.Reachable root v :=
            SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hv]; exact ENat.natCast_ne_top d)
          have hdeq : D.unionGraph.dist root v = d := by
            have : (D.unionGraph.dist root v : ℕ∞) = (d : ℕ∞) := by
              rw [hreach.coe_dist_eq_edist, hv]
            exact Nat.cast_injective this
          have hle := hecc v hreach
          rw [Finset.mem_range]
          omega
        exact (Finset.card_le_card hsub).trans (by simp)) 0
    simpa [P, BlackboardProtocol.run_map] using hrun

/-- **Heavy-Light Exact BFS Protocol (repaired `thm:bfs` for arbitrary graphs)**:
combines Phase 1 light-edge collection with threshold `τ` and heavy-frontier BFS, computing an
exact BFS tree on any `n`-vertex distributed graph (even high diameter / disconnected) in at most
`s + (n * τ + 1) * (1 + edgePairBits n) + (3 * (n / (τ + 1)) + 2) * s +
(n + 1) * (1 + multiEdgeBits 1 n)` bits (`O(s + n * √s * log n)` at `τ = Nat.sqrt s`). -/
noncomputable def algBFSHeavyLight (n s τ : ℕ) (root : Fin n) :
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)) :=
  (bbLightCollect n s τ).bind fun res ↦
    let heavy : Finset (Fin n) := Finset.univ.filter fun u ↦ res.2 u = 0
    (bbMultiBFS n s 1 (3 * (n / (τ + 1))) res.1 heavy (fun _ ↦ root)).map (fun f ↦ f 0)

/-- Correctness and communication bound of `algBFSHeavyLight`. -/
theorem thm_bfs_heavy_light {n s τ : ℕ} (root : Fin n) :
    let P := algBFSHeavyLight n s τ root
    P.depth ≤
        (s + (n * τ + 1) * (1 + edgePairBits n)) +
          ((3 * (n / (τ + 1)) + 2) * s + (n + 1) * (1 + multiEdgeBits 1 n)) ∧
      ∀ D : DistributedGraph s (Fin n),
        P.run D ≤ D.unionGraph ∧
          ∀ v : Fin n, (P.run D).edist root v = D.unionGraph.edist root v := by
  intro P
  have h1 := bbLightCollect_correct n s τ
  refine ⟨?_, fun D ↦ ?_⟩
  · have hbind := BlackboardProtocol.depth_bind_le (bbLightCollect n s τ)
      (fun res ↦
        let heavy : Finset (Fin n) := Finset.univ.filter fun u ↦ res.2 u = 0
        (bbMultiBFS n s 1 (3 * (n / (τ + 1))) res.1 heavy (fun _ ↦ root)).map (fun f ↦ f 0))
      (d := (3 * (n / (τ + 1)) + 2) * s + (n + 1) * (1 + multiEdgeBits 1 n))
      (fun res ↦ by
        dsimp only
        have hmap := BlackboardProtocol.depth_map_le (fun f : Fin 1 → SimpleGraph (Fin n) ↦ f 0)
          (bbMultiBFS n s 1 (3 * (n / (τ + 1))) res.1 (Finset.univ.filter fun u ↦ res.2 u = 0)
            (fun _ ↦ root))
        have h2 := (bbMultiBFS_correct (n := n) (s := s) (k := 1)
          (maxHeavy := 3 * (n / (τ + 1))) res.1 (Finset.univ.filter fun u ↦ res.2 u = 0)
          (fun _ ↦ root)).1
        have hb : 1 * n = n := one_mul n
        rw [hb] at h2
        omega)
    have hle := h1.1
    dsimp only [P, algBFSHeavyLight] at hbind ⊢
    omega
  · classical
    simp only [P, algBFSHeavyLight, BlackboardProtocol.run_bind, BlackboardProtocol.run_map]
    obtain ⟨hHG, hdeg, hmiss⟩ := h1.2 D
    set H_pub := ((bbLightCollect n s τ).run D).1
    set budget := ((bbLightCollect n s τ).run D).2
    set heavy : Finset (Fin n) := Finset.univ.filter fun u ↦ budget u = 0
    have hlight : ∀ u v, D.unionGraph.Adj u v → u ∉ heavy → H_pub.Adj u v := by
      intro u v hadj hu
      by_contra hnot
      have hb0 := (hmiss u v hadj hnot).1
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hb0⟩)
    have hheavy_deg : ∀ v ∈ heavy, τ ≤ D.unionGraph.degree v := by
      intro v hv
      have hb0 : budget v = 0 := (Finset.mem_filter.mp hv).2
      have hHdeg : τ ≤ H_pub.degree v := hdeg v hb0
      have hmono : H_pub.degree v ≤ D.unionGraph.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun w hw ↦ by
          simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hHG hw
      exact hHdeg.trans hmono
    have h2 := bbMultiBFS_correct (n := n) (s := s) (k := 1) (maxHeavy := 3 * (n / (τ + 1)))
      H_pub heavy (fun _ ↦ root)
    exact h2.2 D hHG hlight (fun _ S hS ↦
      card_heavy_bfs_levels_le D.unionGraph root τ heavy hheavy_deg S hS) 0

end MultiBFS

end Papers.arxiv_2302_09652
