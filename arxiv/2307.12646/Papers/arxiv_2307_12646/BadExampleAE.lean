module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Dawod Kahba, "A
   1.5-pproximation algorithms for activating 2 disjoint $st$-paths", arXiv:2307.12646,
   https://arxiv.org/abs/2307.12646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12646.Defs
public import Papers.arxiv_2307_12646.BellmanFord
import Papers.arxiv_2307_12646.Connectivity
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps

/-!
# Section 2: Algorithm 1 and the bad example for the Alqahtani–Erlebach algorithm

Formalizes Section 2 of Zeev Nutov and Dawod Kahba,
*A 1.5-approximation algorithm for activating 2 disjoint $st$-paths* (`arXiv:2307.12646`):

1. **Algorithm 1**: The directed-graph shortest-path reduction `alg1Digraph`
   for *Hamiltonian Min-Cost 2-EDP Augmentation*, together with exactness (`alg1_correct`).
2. **Alqahtani–Erlebach 0-1 Reduction (`aeDigraph`, lines 309–326)**: For a zero-cost Hamiltonian
   `st`-path `P = 0 - 1 - ⋯ - n` and `{0, 1}`-threshold non-`P` edges with `L_s = L_t = {0}`,
   constructs the weighted digraph `D_P` on `{v_0^in, v_0^out, v_1^in, v_1^out}` (`s = s_0^out`,
   `t = t_0^in`).
3. **Bad example (Fig. 2, lines 346–369)**: The 9-vertex instance
   `s - u - v - x - y - z - p - q - t` showing that the approximation ratio of the Alqahtani–
   Erlebach algorithm for *Activation 2-DP Augmentation* is at least `2`:
   - `aeBadAug` is valid with optimal activation cost `2` (`aeBadAug_opt_ge_two`,
     `aeBadSolB_feasible`, `aeBadSolB_cost`).
   - Every `s_0^out → t_0^in` walk in `D_P` has weight `≥ 4` (`aeBadDigraph_walkWeight_ge_four`).
   - Path (b) achieves minimum `D_P`-weight `4` and yields the optimal solution
     `{sx, uy, xz, yq, zt}` of activation cost `2` (`aeBadWalkB_spec`).
   - Path (c) ALSO achieves minimum `D_P`-weight `4` and yields a feasible solution
     `{sv, uy, xz, yq, pt}` of activation cost `4 = 2 * opt` (`aeBadWalkC_spec`,
     `aeBadExample_ratio_two`).

## Main definitions

* `alg1Digraph`: directed graph `D_P` of Algorithm 1.
* `aeNode`, `aeDigraph`: node encoding and edge-weighted digraph `D_P` of the Alqahtani–Erlebach
  0-1 reduction (§2, lines 309–326).
* `aeBadGraph`, `aeBadAug`, `aeBadNonPEdges`, `aeBadSolB`, `aeBadSolC`: the 9-vertex bad example
  of Fig. 2.

## Main results

* `alg1_correct`: equivalence between `0 → n` walks in `alg1Digraph` and 2-EDP augmenting subsets
  of a Hamiltonian path.
* `aeBadExample_ratio_two`: combined Section 2 theorem proving `opt = 2`, minimum `D_P`-weight `4`,
  and two minimum-weight `D_P`-paths yielding feasible solutions of costs `2` and `4 = 2 * opt`.
-/

public section

namespace Papers.arxiv_2307_12646

open Graph Graph.Walk

/-! ### Algorithm 1: Hamiltonian Min-Cost 2-EDP Augmentation -/

/-- Weighted digraph `D_P` of Algorithm 1:
- Hamiltonian path `P = 0 - 1 - ⋯ - n` is directed backward `(k + 1) → k` with weight `0`
  (tagged `edges.length`),
- every non-`P` edge `e = (u, v, w)` (`u < v`) is directed forward `u → v` with weight `w`
  (tagged with its index in `edges`). -/
def alg1Digraph (n : ℕ) (edges : List (ℕ × ℕ × ℕ)) : WDigraph where
  numVerts := n + 1
  edges :=
    ((List.range n).map fun k => ⟨k + 1, k, 0, edges.length⟩) ++
    (edges.zipIdx.map fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩)

/-- Underlying `ActivationInstance` with Hamiltonian path `0 - 1 - ⋯ - n` as the first `n` edges
followed by candidate non-`P` edges `edges`. -/
@[expose] def ham2EDPInstance (n : ℕ) (edges : List (ℕ × ℕ × ℕ)) : ActivationInstance where
  numVerts := n + 1
  edges :=
    ((List.range n).map fun k => ⟨k, k + 1, 0, 0⟩) ++
    (edges.map fun e => ⟨e.1, e.2.1, e.2.2, 0⟩)
  s := 0
  t := n

/-- Sum of ordinary weights of a subset `F` of non-`P` edges. -/
def edgeWeightSum (edges : List (ℕ × ℕ × ℕ)) (F : Finset (Fin edges.length)) : ℕ :=
  ∑ i ∈ F, (edges[i]).2.2

/-- Edge-index set in `ham2EDPInstance n edges` corresponding to `P ∪ F`. -/
def hamEdgeSet (n : ℕ) (edges : List (ℕ × ℕ × ℕ)) (F : Finset (Fin edges.length)) :
    Set (Fin (ham2EDPInstance n edges).edges.length) :=
  { i | i.val < n ∨ ∃ j ∈ F, i.val = n + j.val }

/-- Cut characterization for `P ∪ F` having two edge-disjoint `0`-`n` paths:
every cut `{0, ..., k} | {k+1, ..., n}` (`k < n`) is crossed by some edge `(u, v) ∈ F` with
`u ≤ k < v`. -/
def CoversAllCuts (n : ℕ) (edges : List (ℕ × ℕ × ℕ)) (F : Finset (Fin edges.length)) : Prop :=
  ∀ k < n, ∃ j ∈ F, (edges[j]).1 ≤ k ∧ k < (edges[j]).2.1

/-- Equivalence between `HasTwoEdgeDisjointPaths` in `P ∪ F` and `CoversAllCuts` for a
Hamiltonian path `P = 0 - 1 - ⋯ - n` and forward edges `u < v ≤ n`. -/
theorem hasTwoEdgeDisjointPaths_ham_iff {n : ℕ} (hn : 1 ≤ n)
    {edges : List (ℕ × ℕ × ℕ)} (hedges : ∀ e ∈ edges, e.1 < e.2.1 ∧ e.2.1 ≤ n)
    (F : Finset (Fin edges.length)) :
    HasTwoEdgeDisjointPaths ((ham2EDPInstance n edges).toGraph (hamEdgeSet n edges F))
      ⟨0, by simp [ham2EDPInstance]⟩ ⟨n, by simp [ham2EDPInstance]⟩ ↔
      CoversAllCuts n edges F := by
  set I := ham2EDPInstance n edges
  set G := I.toGraph (hamEdgeSet n edges F)
  have hnv : I.numVerts = n + 1 := rfl
  have hlen : I.edges.length = n + edges.length := by
    simp [I, ham2EDPInstance]
  have hgetP : ∀ k (hk : k < n),
      I.edges[k]'(by omega) = ⟨k, k + 1, 0, 0⟩ := by
    intro k hk
    simp only [I, ham2EDPInstance]
    rw [List.getElem_append_left (by simp [hk])]
    simp
  have hgetF : ∀ (j : Fin edges.length),
      I.edges[n + j.val]'(by omega) = ⟨(edges[j]).1, (edges[j]).2.1, (edges[j]).2.2, 0⟩ := by
    intro j
    simp only [I, ham2EDPInstance]
    rw [List.getElem_append_right (by simp)]
    simp
  have hP_link : ∀ k (hk : k < n),
      G.IsLink ⟨k, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
    intro k hk
    rw [ActivationInstance.toGraph_isLink_iff]
    refine ⟨Or.inl hk, Or.inl ?_⟩
    simp [hgetP k hk]
  have hP_reach_G : ∀ {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hab : a ≤ b),
      G.Reachable ⟨a, by omega⟩ ⟨b, by omega⟩ := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this
      exact Graph.Reachable.refl (by simp [G])
    | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'
        exact Graph.Reachable.refl (by simp [G])
      · exact (ih (by omega) (by omega)).trans (hP_link b (by omega)).reachable
  have hP_reach : ∀ {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hab : a ≤ b)
      (e : Fin I.edges.length), (∀ k, a ≤ k → k < b → e.val ≠ k) →
      (G.deleteEdges {e}).Reachable ⟨a, by omega⟩ ⟨b, by omega⟩ := by
    intro a b ha hb hab e hne
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this
      exact Graph.Reachable.refl (by simp [G])
    | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'
        exact Graph.Reachable.refl (by simp [G])
      · have h1 := ih (by omega) (by omega) (fun k hk1 hk2 => hne k hk1 (by omega))
        have hstep : (G.deleteEdges {e}).IsLink ⟨b, by omega⟩ ⟨b, by omega⟩ ⟨b + 1, by omega⟩ := by
          simp only [Graph.deleteEdges_isLink, Set.mem_singleton_iff]
          refine ⟨hP_link b (by omega), ?_⟩
          intro hEq
          exact hne b (by omega) (by omega) (congrArg Fin.val hEq).symm
        exact h1.trans hstep.reachable
  have h0ne : (⟨0, by omega⟩ : Fin I.numVerts) ≠ ⟨n, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [hasTwoEdgeDisjointPaths_iff_no_bridge h0ne]
  constructor
  · intro hno k hk
    have hreach := hno.2 ⟨k, by change k < I.edges.length; omega⟩
    rw [reachable_deleteEdges_iff_exists_walk] at hreach
    obtain ⟨-, w, havoid⟩ := hreach
    have hcross : ∀ {a b : Fin I.numVerts} (p : G.Walk a b),
        (∀ e ∈ p.edges, e ∉ ({⟨k, by omega⟩} : Set (Fin I.edges.length))) →
        a.val ≤ k → k < b.val →
        ∃ e : Fin I.edges.length, e ≠ ⟨k, by omega⟩ ∧ e ∈ hamEdgeSet n edges F ∧
          ∃ x y : Fin I.numVerts, G.IsLink e x y ∧ x.val ≤ k ∧ k < y.val := by
      intro a b p hp ha hb
      induction p with
      | @nil x => omega
      | @cons x z y e he p ih =>
        have hne : e ≠ ⟨k, by omega⟩ := by
          intro hEq; exact hp e (by simp) (by simp [hEq])
        by_cases hz : z.val ≤ k
        · exact ih (fun e' he' => hp e' (by simp [he'])) hz hb
        · rw [ActivationInstance.toGraph_isLink_iff] at he
          exact ⟨e, hne, he.1, x, z, (ActivationInstance.toGraph_isLink_iff _ _ _ _ _).2 he,
            ha, by omega⟩
    obtain ⟨e, hne, he_mem, x, y, hlink, hx, hy⟩ := hcross w havoid (Nat.zero_le k) hk
    rw [ActivationInstance.toGraph_isLink_iff] at hlink
    rcases he_mem with hlt_n | ⟨j, hjF, hj_eq⟩
    · exfalso
      have hge := hgetP e.val hlt_n
      have hlink2 := hlink.2
      change (x.val = (I.edges[e.val]'(by omega)).u ∧ y.val = (I.edges[e.val]'(by omega)).v) ∨
        (x.val = (I.edges[e.val]'(by omega)).v ∧ y.val = (I.edges[e.val]'(by omega)).u) at hlink2
      rw [hge] at hlink2
      dsimp only at hlink2
      have : e.val = k := by rcases hlink2 with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;> omega
      exact hne (Fin.ext this)
    · refine ⟨j, hjF, ?_⟩
      have hge := hgetF j
      have hlink2 := hlink.2
      change (x.val = (I.edges[e.val]'(by omega)).u ∧ y.val = (I.edges[e.val]'(by omega)).v) ∨
        (x.val = (I.edges[e.val]'(by omega)).v ∧ y.val = (I.edges[e.val]'(by omega)).u) at hlink2
      have he_eq : I.edges[e.val]'(by omega) = I.edges[n + j.val]'(by omega) := by congr 1
      rw [he_eq, hge] at hlink2
      dsimp only at hlink2
      have hv := hedges (edges[j]) (List.getElem_mem j.isLt)
      rcases hlink2 with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;> omega
  · intro hcov
    refine ⟨hP_reach_G (Nat.zero_le n) le_rfl (Nat.zero_le n), fun e => ?_⟩
    by_cases he : e.val < n
    · obtain ⟨j, hjF, hju, hjv⟩ := hcov e.val he
      have hv := hedges (edges[j]) (List.getElem_mem j.isLt)
      have h1 := hP_reach (a := 0) (b := (edges[j]).1) (Nat.zero_le n) (by omega)
        (Nat.zero_le _) e (fun k _ hk2 => by omega)
      have h2 := hP_reach (a := (edges[j]).2.1) (b := n) hv.2 le_rfl hv.2 e
        (fun k hk1 _ => by omega)
      have hmid : (G.deleteEdges {e}).IsLink
          ⟨n + j.val, by omega⟩
          ⟨(edges[j]).1, by omega⟩ ⟨(edges[j]).2.1, by omega⟩ := by
        simp only [Graph.deleteEdges_isLink, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rw [ActivationInstance.toGraph_isLink_iff]
          refine ⟨Or.inr ⟨j, hjF, rfl⟩, Or.inl ?_⟩
          have hge := hgetF j
          exact ⟨by change (edges[j]).1 = (I.edges[n + j.val]'(by omega)).u; rw [hge],
                 by change (edges[j]).2.1 = (I.edges[n + j.val]'(by omega)).v; rw [hge]⟩
        · intro hEq
          have := congrArg Fin.val hEq
          dsimp only at this
          omega
      exact (h1.trans hmid.reachable).trans h2
    · exact hP_reach (Nat.zero_le n) le_rfl (Nat.zero_le n) e (fun k _ hk2 => by omega)

/-- Correctness of Algorithm 1:
1. Every valid `0 → n` walk `l` in `alg1Digraph n edges` yields a subset `F` augmenting `P` to
   two edge-disjoint `0`-`n` paths with `edgeWeightSum edges F ≤ walkWeight l`.
2. Conversely, every `F` augmenting `P` to two edge-disjoint `0`-`n` paths yields a valid
   `0 → n` walk `l` in `alg1Digraph n edges` with `walkWeight l ≤ edgeWeightSum edges F`. -/
theorem alg1_correct {n : ℕ} (hn : 1 ≤ n) {edges : List (ℕ × ℕ × ℕ)}
    (hedges : ∀ e ∈ edges, e.1 < e.2.1 ∧ e.2.1 ≤ n) :
    (∀ l, (alg1Digraph n edges).IsDirWalk 0 n l →
      ∃ F : Finset (Fin edges.length),
        HasTwoEdgeDisjointPaths ((ham2EDPInstance n edges).toGraph (hamEdgeSet n edges F))
          ⟨0, by simp [ham2EDPInstance]⟩ ⟨n, by simp [ham2EDPInstance]⟩ ∧
        edgeWeightSum edges F ≤ (alg1Digraph n edges).walkWeight l) ∧
    (∀ F : Finset (Fin edges.length),
      HasTwoEdgeDisjointPaths ((ham2EDPInstance n edges).toGraph (hamEdgeSet n edges F))
        ⟨0, by simp [ham2EDPInstance]⟩ ⟨n, by simp [ham2EDPInstance]⟩ →
      ∃ l, (alg1Digraph n edges).IsDirWalk 0 n l ∧
        (alg1Digraph n edges).walkWeight l ≤ edgeWeightSum edges F) := by
  set D := alg1Digraph n edges
  have hD_len : D.edges.length = n + edges.length := by simp [D, alg1Digraph]
  have hD_back : ∀ k (hk : k < n),
      D.edges[k]'(by omega) = ⟨k + 1, k, 0, edges.length⟩ := by
    intro k hk
    simp only [D, alg1Digraph]
    rw [List.getElem_append_left (by simp [hk])]
    simp
  have hD_fwd : ∀ (j : Fin edges.length),
      D.edges[n + j.val]'(by omega) = ⟨(edges[j]).1, (edges[j]).2.1, (edges[j]).2.2, j.val⟩ := by
    intro j
    simp only [D, alg1Digraph]
    rw [List.getElem_append_right (by simp)]
    simp
  constructor
  · intro l hl
    let F : Finset (Fin edges.length) :=
      Finset.univ.filter fun j : Fin edges.length => n + j.val ∈ l
    refine ⟨F, (hasTwoEdgeDisjointPaths_ham_iff hn hedges F).2 ?_, ?_⟩
    · intro k hk
      have hcross : ∀ {a b : ℕ} (w : List ℕ), D.IsDirWalk a b w →
          a ≤ k → k < b →
          ∃ idx ∈ w, ∃ hidx : idx < D.edges.length,
            D.edges[idx].src ≤ k ∧ k < D.edges[idx].dst := by
        intro a b w hw ha hb
        induction w generalizing a with
        | nil => rcases WDigraph.isDirWalk_nil.1 hw with ⟨rfl, _⟩; omega
        | cons idx rest ih =>
          rcases WDigraph.isDirWalk_cons.1 hw with ⟨hidx, hsrc, -, -, hrest⟩
          by_cases hd : D.edges[idx].dst ≤ k
          · obtain ⟨i', hi', hi'_lt, hs', hd'⟩ := ih hrest hd
            exact ⟨i', List.mem_cons_of_mem _ hi', hi'_lt, hs', hd'⟩
          · exact ⟨idx, List.mem_cons_self, hidx, hsrc.symm ▸ ha, by omega⟩
      obtain ⟨idx, hidx_mem, hidx_lt, hsrc_le, hdst_gt⟩ := hcross l hl (Nat.zero_le k) hk
      by_cases hlt : idx < n
      · have hbe := hD_back idx hlt
        rw [hbe] at hsrc_le hdst_gt
        dsimp only at hsrc_le hdst_gt
        omega
      · let j : Fin edges.length := ⟨idx - n, by omega⟩
        have hj_eq : n + j.val = idx := by dsimp only [j]; omega
        have hfe := hD_fwd j
        have he_eq : D.edges[idx]'hidx_lt = D.edges[n + j.val]'(by omega) := by congr 1; omega
        rw [he_eq, hfe] at hsrc_le hdst_gt
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_eq.symm ▸ hidx_mem⟩, hsrc_le, hdst_gt⟩
    · unfold edgeWeightSum
      have hle : ∀ (S : Finset (Fin edges.length)) (w : List ℕ),
          (∀ j ∈ S, n + j.val ∈ w) →
          ∑ j ∈ S, (edges[j]).2.2 ≤ D.walkWeight w := by
        intro S w
        induction w generalizing S with
        | nil =>
          intro hS
          have : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun j hj => by simpa using hS j hj
          subst this; simp
        | cons idx rest ih =>
          intro hS
          rw [WDigraph.walkWeight_cons]
          by_cases hge : n ≤ idx ∧ idx < n + edges.length
          · let j0 : Fin edges.length := ⟨idx - n, by omega⟩
            have hj0 : n + j0.val = idx := by dsimp only [j0]; omega
            have hget : D.edges.getD idx defaultWEdge = D.edges[n + j0.val]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
              dsimp only [Option.getD_some]
              congr 1
              exact hj0.symm
            rw [hget, hD_fwd j0]
            have hrest_S : ∀ j ∈ S.erase j0, n + j.val ∈ rest := by
              intro j hj
              rcases Finset.mem_erase.1 hj with ⟨hne, hjS⟩
              rcases List.mem_cons.1 (hS j hjS) with heq | hmem
              · exfalso; apply hne; apply Fin.ext; omega
              · exact hmem
            have ih' := ih (S.erase j0) hrest_S
            by_cases hm : j0 ∈ S
            · rw [← Finset.add_sum_erase _ _ hm]
              exact Nat.add_le_add le_rfl ih'
            · rw [Finset.erase_eq_of_notMem hm] at ih'
              omega
          · have hrest_S : ∀ j ∈ S, n + j.val ∈ rest := by
              intro j hj
              rcases List.mem_cons.1 (hS j hj) with heq | hmem
              · exfalso; have := j.isLt; omega
              · exact hmem
            exact (ih S hrest_S).trans (Nat.le_add_left _ _)
      exact hle F l fun j hj => (Finset.mem_filter.1 hj).2
  · intro F h2edp
    have hcov := (hasTwoEdgeDisjointPaths_ham_iff hn hedges F).1 h2edp
    have hreach_back : ∀ {a b : ℕ} (ha : a ≤ n) (hab : b ≤ a),
        ∃ w, D.IsDirWalk a b w ∧ D.walkWeight w = 0 := by
      intro a b ha hab
      induction a with
      | zero =>
        have : b = 0 := by omega
        subst this
        exact ⟨[], WDigraph.isDirWalk_nil.2 ⟨rfl, by simp [D, alg1Digraph]⟩,
          WDigraph.walkWeight_nil D⟩
      | succ a ih =>
        by_cases hba : b = a + 1
        · subst hba
          exact ⟨[], WDigraph.isDirWalk_nil.2 ⟨rfl, by simp [D, alg1Digraph]; omega⟩,
            WDigraph.walkWeight_nil D⟩
        · obtain ⟨w, hw, hwt⟩ := ih (by omega) (by omega)
          have hget : D.edges.getD a defaultWEdge = D.edges[a]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          refine ⟨a :: w, WDigraph.isDirWalk_cons.2 ⟨by omega, by rw [hD_back a (by omega)],
            by rw [hD_back a (by omega)]; simp [D, alg1Digraph]; omega,
            by rw [hD_back a (by omega)]; simp [D, alg1Digraph]; omega,
            by rw [hD_back a (by omega)]; exact hw⟩, ?_⟩
          rw [WDigraph.walkWeight_cons, hget, hD_back a (by omega), hwt]
    suffices hgen : ∀ d (cur : ℕ), cur ≤ n → n - cur ≤ d →
        ∃ (w : List ℕ) (S : Finset (Fin edges.length)),
          S ⊆ F ∧ (∀ j ∈ S, cur < (edges[j]).2.1) ∧
          D.IsDirWalk cur n w ∧ D.walkWeight w ≤ edgeWeightSum edges S by
      obtain ⟨w, S, hSF, -, hw, hwt⟩ := hgen n 0 (Nat.zero_le n) (by omega)
      refine ⟨w, hw, hwt.trans ?_⟩
      exact Finset.sum_le_sum_of_subset hSF
    intro d
    induction d with
    | zero =>
      intro cur hcur hd
      have : cur = n := by omega
      subst this
      exact ⟨[], ∅, Finset.empty_subset _, by simp,
        WDigraph.isDirWalk_nil.2 ⟨rfl, by simp [D, alg1Digraph]⟩, by simp [edgeWeightSum]⟩
    | succ d ih =>
      intro cur hcur hd
      by_cases hdone : cur = n
      · subst hdone
        exact ⟨[], ∅, Finset.empty_subset _, by simp,
          WDigraph.isDirWalk_nil.2 ⟨rfl, by simp [D, alg1Digraph]⟩, by simp [edgeWeightSum]⟩
      · obtain ⟨j, hjF, hju, hjv⟩ := hcov cur (by omega)
        have hv := hedges (edges[j]) (List.getElem_mem j.isLt)
        obtain ⟨w_back, hwb, hwb_wt⟩ := hreach_back hcur hju
        obtain ⟨w_rest, S, hSF, hS_gt, hwr, hwr_wt⟩ := ih (edges[j]).2.1 hv.2 (by omega)
        have hj_not_mem : j ∉ S := fun hm => by have := hS_gt j hm; omega
        have hv1 : edges[j.val].1 < edges[j.val].2.1 ∧ edges[j.val].2.1 ≤ n := hv
        have hstep : D.IsDirWalk (edges[j]).1 (edges[j]).2.1 [n + j.val] :=
          WDigraph.isDirWalk_cons.2 ⟨by omega, by rw [hD_fwd j],
            by rw [hD_fwd j]; simp [D, alg1Digraph]; omega,
            by rw [hD_fwd j]; simp [D, alg1Digraph]; omega,
            WDigraph.isDirWalk_nil.2 ⟨by rw [hD_fwd j],
              by rw [hD_fwd j]; simp [D, alg1Digraph]; omega⟩⟩
        have hgetj : D.edges.getD (n + j.val) defaultWEdge = D.edges[n + j.val]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        refine ⟨w_back ++ [n + j.val] ++ w_rest, insert j S,
          Finset.insert_subset_iff.2 ⟨hjF, hSF⟩, ?_,
          (hwb.append hstep).append hwr, ?_⟩
        · intro j' hj'
          rcases Finset.mem_insert.1 hj' with rfl | hjS
          · exact hjv
          · exact Nat.lt_trans hjv (hS_gt j' hjS)
        · rw [D.walkWeight_append, D.walkWeight_append, hwb_wt, WDigraph.walkWeight_cons,
            WDigraph.walkWeight_nil, hgetj, hD_fwd j, edgeWeightSum,
            Finset.sum_insert hj_not_mem]
          dsimp only
          unfold edgeWeightSum at hwr_wt
          omega

/-! ### Alqahtani–Erlebach 0-1 Reduction (`aeDigraph`, §2 lines 309–326) -/

/-- Node index in the Alqahtani–Erlebach digraph `D_P` for vertex `v`, level `a ∈ {0, 1}`, and
orientation `isOut` (`false` = `v_a^in`, `true` = `v_a^out`). -/
@[expose] def aeNode (v a : ℕ) (isOut : Bool) : ℕ :=
  4 * v + 2 * a + if isOut then 1 else 0

/-- Edge-weighted directed graph `D_P` of the Alqahtani–Erlebach 0-1 reduction (§2, lines 309–326)
for a zero-cost Hamiltonian `0`-`n` path `P` and non-`P` edges `edges` with `L_0 = L_n = {0}` and
`L_v = {0, 1}` for `0 < v < n`. -/
def aeDigraph (n : ℕ) (edges : List ActivationEdge) : WDigraph :=
  let sent := edges.length
  let inOutEdges : List WDigraphEdge :=
    (List.range n).flatMap fun v =>
      if v == 0 then []
      else [⟨aeNode v 0 true, aeNode v 0 false, 0, sent⟩,
            ⟨aeNode v 1 true, aeNode v 1 false, 0, sent⟩]
  let backEdges : List WDigraphEdge :=
    (List.range n).flatMap fun k =>
      let as := if k == 0 then [0] else [0, 1]
      let bs := if k + 1 == n then [0] else [0, 1]
      as.flatMap fun a => bs.map fun b =>
        ⟨aeNode (k + 1) b false, aeNode k a true, a, sent⟩
  let fwdEdges : List WDigraphEdge :=
    edges.zipIdx.flatMap fun p =>
      let e := p.1
      let idx := p.2
      let as := if e.u == 0 then [0] else [0, 1]
      let bs := if e.v == n then [0] else [0, 1]
      as.flatMap fun a => bs.flatMap fun b =>
        if decide (e.costU ≤ a) && decide (e.costV ≤ b) then
          [⟨aeNode e.u a true, aeNode e.v b false, b, idx⟩]
        else []
  ⟨4 * (n + 1), inOutEdges ++ backEdges ++ fwdEdges⟩

/-- Potential-function lower bound: if `pot e.dst ≤ pot e.src + e.weight` holds for every edge
`e ∈ D.edges`, then `pot t ≤ pot s + D.walkWeight l` for every valid `s → t` walk `l`. -/
theorem walkWeight_ge_of_potential {D : WDigraph} (pot : ℕ → ℕ)
    (hpot : ∀ e ∈ D.edges, pot e.dst ≤ pot e.src + e.weight)
    {s t : ℕ} {l : List ℕ} (hl : D.IsDirWalk s t l) :
    pot t ≤ pot s + D.walkWeight l := by
  induction l generalizing s with
  | nil =>
    rcases WDigraph.isDirWalk_nil.1 hl with ⟨rfl, _⟩
    simp
  | cons idx rest ih =>
    rcases WDigraph.isDirWalk_cons.1 hl with ⟨hidx, hsrc, -, -, hrest⟩
    have he := hpot (D.edges[idx]'hidx) (List.getElem_mem hidx)
    have ih' := ih hrest
    have hget : D.edges.getD idx defaultWEdge = D.edges[idx] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    rw [WDigraph.walkWeight_cons, hget]
    rw [hsrc] at he
    omega

/-! ### The 9-vertex bad example (Fig. 2, lines 346–369) -/

/-- Non-`P` edges of the bad example (Fig. 2(a)):
`0=s, 1=u, 2=v, 3=x, 4=y, 5=z, 6=p, 7=q, 8=t`.
- Index 0: `uy = (1, 4, 0, 0)` (black)
- Index 1: `yq = (4, 7, 0, 0)` (black)
- Index 2: `sx = (0, 3, 0, 1)` (blue)
- Index 3: `xz = (3, 5, 1, 1)` (blue)
- Index 4: `zt = (5, 8, 1, 0)` (blue)
- Index 5: `sv = (0, 2, 0, 1)` (red)
- Index 6: `pt = (6, 8, 1, 0)` (red) -/
@[expose] def aeBadNonPEdges : List ActivationEdge :=
  [ ⟨1, 4, 0, 0⟩, ⟨4, 7, 0, 0⟩,
    ⟨0, 3, 0, 1⟩, ⟨3, 5, 1, 1⟩, ⟨5, 8, 1, 0⟩,
    ⟨0, 2, 0, 1⟩, ⟨6, 8, 1, 0⟩ ]

/-- Full activation multigraph of Fig. 2(a): edges `0..7` are the zero-cost Hamiltonian path
`s-u-v-x-y-z-p-q-t` and edges `8..14` are `aeBadNonPEdges`. -/
@[expose] def aeBadGraph : ActivationInstance where
  numVerts := 9
  edges :=
    [ ⟨0, 1, 0, 0⟩, ⟨1, 2, 0, 0⟩, ⟨2, 3, 0, 0⟩, ⟨3, 4, 0, 0⟩,
      ⟨4, 5, 0, 0⟩, ⟨5, 6, 0, 0⟩, ⟨6, 7, 0, 0⟩, ⟨7, 8, 0, 0⟩ ] ++ aeBadNonPEdges
  s := 0
  t := 8

/-- The *Activation 2-DP Augmentation* instance of Fig. 2(a). -/
abbrev aeBadAug : AugInstance where
  graph := aeBadGraph
  zeroEdges := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The Alqahtani–Erlebach digraph `D_P` on the bad example. -/
def aeBadDigraph : WDigraph := aeDigraph 8 aeBadNonPEdges

/-- Validity of `aeBadGraph`. -/
theorem aeBadGraph_valid : aeBadGraph.Valid := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro e he
  simp only [aeBadGraph, aeBadNonPEdges, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Validity of `aeBadAug`. -/
theorem aeBadAug_valid : aeBadAug.Valid := by
  refine ⟨aeBadGraph_valid, ?_, ?_⟩
  · intro idx hidx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
    rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hstep : ∀ k (hk : k < 8),
        (aeBadGraph.toGraph (aeBadAug.zeroSet : Set (Fin aeBadGraph.edges.length))).IsLink
          ⟨k, by simp [aeBadGraph, aeBadNonPEdges]; omega⟩
          ⟨k, by simp [aeBadGraph]; omega⟩
          ⟨k + 1, by simp [aeBadGraph]; omega⟩ := by
      intro k hk
      rw [ActivationInstance.toGraph_isLink_iff, Finset.mem_coe, AugInstance.mem_zeroSet]
      have hmem : k ∈ aeBadAug.zeroEdges := by
        interval_cases k <;> decide
      refine ⟨hmem, Or.inl ?_⟩
      interval_cases k <;> exact ⟨rfl, rfl⟩
    exact (((((((hstep 0 (by omega)).reachable.trans (hstep 1 (by omega)).reachable).trans
      (hstep 2 (by omega)).reachable).trans (hstep 3 (by omega)).reachable).trans
      (hstep 4 (by omega)).reachable).trans (hstep 5 (by omega)).reachable).trans
      (hstep 6 (by omega)).reachable).trans (hstep 7 (by omega)).reachable

/-- Optimal solution `F_b = {uy, yq, sx, xz, zt}` (indices `8, 9, 10, 11, 12`) from Fig. 2(b). -/
def aeBadSolB : Finset (Fin aeBadGraph.edges.length) :=
  aeBadGraph.edgeFinset [8, 9, 10, 11, 12]

/-- Suboptimal solution `F_c = {uy, yq, xz, sv, pt}` (indices `8, 9, 11, 13, 14`) from Fig. 2(c). -/
def aeBadSolC : Finset (Fin aeBadGraph.edges.length) :=
  aeBadGraph.edgeFinset [8, 9, 11, 13, 14]

/-- Every feasible solution `F` to `aeBadAug` has activation cost at least `2` (removing `y = 4`
disconnects `{0, 1, 2, 3}` from `{5, 6, 7, 8}` unless `xz` at index `11` is in `F`). -/
theorem aeBadAug_opt_ge_two {F : Finset (Fin aeBadGraph.edges.length)}
    (hF : aeBadAug.IsFeasible aeBadAug_valid F) : 2 ≤ aeBadGraph.actCost F := by
  have h2dp : HasTwoInternallyDisjointPaths
      (aeBadGraph.toGraph ((aeBadAug.zeroSet ∪ F : Finset (Fin aeBadGraph.edges.length)) :
        Set (Fin aeBadGraph.edges.length)))
      (aeBadGraph.srcFin aeBadGraph_valid) (aeBadGraph.dstFin aeBadGraph_valid) :=
    (AugInstance.isFeasible_iff aeBadAug aeBadAug_valid F).1 hF |>.2
  have hreach := HasTwoInternallyDisjointPaths.reachable_deleteVerts (by simp) h2dp
    (z := (⟨4, by decide⟩ : Fin aeBadGraph.numVerts)) (by decide) (by decide)
  rw [reachable_deleteVerts_iff_exists_walk] at hreach
  obtain ⟨w, -, havoid⟩ := hreach
  have hcross : ∀ {a b : Fin aeBadGraph.numVerts}
      (p : (aeBadGraph.toGraph
        ((aeBadAug.zeroSet ∪ F : Finset (Fin aeBadGraph.edges.length)) :
          Set (Fin aeBadGraph.edges.length))).Walk a b),
      (∀ v ∈ p.support, v ≠ (⟨4, by decide⟩ : Fin aeBadGraph.numVerts)) →
      a.val < 4 → 4 < b.val →
      (⟨11, by decide⟩ : Fin aeBadGraph.edges.length) ∈ F := by
    intro a b p hp ha hb
    induction p with
    | @nil x => omega
    | @cons x z y e he p ih =>
      have hx4 : x.val ≠ 4 := fun h => hp x (by simp) (Fin.ext h)
      have hz4 : z.val ≠ 4 := fun h => hp z (by simp) (Fin.ext h)
      by_cases hz : z.val < 4
      · exact ih (fun v hv => hp v (by simp [hv])) hz hb
      · rw [ActivationInstance.toGraph_isLink_iff] at he
        have hzgt : 4 < z.val := by omega
        have he11 : e = ⟨11, by decide⟩ := by
          fin_cases e <;>
            simp only [aeBadGraph, aeBadNonPEdges, List.cons_append, List.nil_append,
              Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at he <;>
            first | rfl | omega
        subst he11
        have hmemU : (⟨11, by decide⟩ : Fin aeBadGraph.edges.length) ∈ aeBadAug.zeroSet ∪ F := he.1
        rcases Finset.mem_union.1 hmemU with hz0 | hinF
        · rw [AugInstance.mem_zeroSet] at hz0
          simp at hz0
        · exact hinF
  have h11 : (⟨11, by decide⟩ : Fin aeBadGraph.edges.length) ∈ F :=
    hcross w (fun v hv hmem => havoid v hv hmem) (by decide) (by decide)
  have h3 : 1 ≤ aeBadGraph.levelAt F ⟨3, by decide⟩ :=
    aeBadGraph.costAt_le_levelAt h11 ⟨3, by decide⟩
  have h5 : 1 ≤ aeBadGraph.levelAt F ⟨5, by decide⟩ :=
    aeBadGraph.costAt_le_levelAt h11 ⟨5, by decide⟩
  rw [ActivationInstance.actCost_eq_sum]
  have hsub : ({⟨3, by decide⟩, ⟨5, by decide⟩} : Finset (Fin aeBadGraph.numVerts)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun v => aeBadGraph.levelAt F v)
  rw [Finset.sum_pair (by decide)] at hle
  omega

/-- Helper evaluating `aeBadGraph.levelAt (aeBadGraph.edgeFinset L) v` from a witness value. -/
private theorem aeBad_levelAt_eq {L : List ℕ} {v : Fin aeBadGraph.numVerts} {c : ℕ}
    (hle : ∀ i : Fin aeBadGraph.edges.length, i.val ∈ L →
      (aeBadGraph.edges[i]).costAt v.val ≤ c)
    (hge : c = 0 ∨ ∃ i : Fin aeBadGraph.edges.length,
      i.val ∈ L ∧ c ≤ (aeBadGraph.edges[i]).costAt v.val) :
    aeBadGraph.levelAt (aeBadGraph.edgeFinset L) v = c := by
  apply le_antisymm
  · rw [ActivationInstance.levelAt_le_iff]
    intro i hi
    exact hle i (ActivationInstance.mem_edgeFinset.1 hi)
  · rcases hge with rfl | ⟨i, hiL, hic⟩
    · exact Nat.zero_le _
    · exact hic.trans (aeBadGraph.costAt_le_levelAt (ActivationInstance.mem_edgeFinset.2 hiL) v)

/-- Solution `F_b = {uy, yq, sx, xz, zt}` is feasible for `aeBadAug`. -/
theorem aeBadSolB_feasible : aeBadAug.IsFeasible aeBadAug_valid aeBadSolB := by
  rw [AugInstance.isFeasible_iff]
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hiB hiZ
    rw [aeBadSolB, ActivationInstance.mem_edgeFinset] at hiB
    rw [AugInstance.mem_zeroSet] at hiZ
    fin_cases i <;> simp at hiB hiZ
  · set G := aeBadGraph.toGraph
      ((aeBadAug.zeroSet ∪ aeBadSolB : Finset (Fin aeBadGraph.edges.length)) :
        Set (Fin aeBadGraph.edges.length))
    have hlink : ∀ (e : Fin aeBadGraph.edges.length) (x y : Fin aeBadGraph.numVerts),
        (e.val ∈ aeBadAug.zeroEdges ∨ e.val ∈ ([8, 9, 10, 11, 12] : List ℕ)) →
        ((x.val = aeBadGraph.edges[e].u ∧ y.val = aeBadGraph.edges[e].v) ∨
         (x.val = aeBadGraph.edges[e].v ∧ y.val = aeBadGraph.edges[e].u)) →
        G.IsLink e x y := by
      intro e x y hm hxy
      rw [ActivationInstance.toGraph_isLink_iff]
      refine ⟨Finset.mem_coe.2 (Finset.mem_union.2 ?_), hxy⟩
      rcases hm with h1 | h2
      · exact Or.inl ((AugInstance.mem_zeroSet).2 h1)
      · exact Or.inr (ActivationInstance.mem_edgeFinset.2 h2)
    let p1 : G.Walk ⟨0, by decide⟩ ⟨8, by decide⟩ :=
      Graph.Walk.cons ⟨10, by decide⟩
        (hlink ⟨10, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩
          (Or.inr (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨11, by decide⟩
        (hlink ⟨11, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩
          (Or.inr (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨12, by decide⟩
        (hlink ⟨12, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩
          (Or.inr (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.nil
    let p2 : G.Walk ⟨0, by decide⟩ ⟨8, by decide⟩ :=
      Graph.Walk.cons ⟨0, by decide⟩
        (hlink ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
          (Or.inl (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨8, by decide⟩
        (hlink ⟨8, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩
          (Or.inr (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨9, by decide⟩
        (hlink ⟨9, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩
          (Or.inr (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨7, by decide⟩
        (hlink ⟨7, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩
          (Or.inl (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.nil
    have hsrc : aeBadGraph.srcFin aeBadGraph_valid = ⟨0, by decide⟩ := Fin.ext rfl
    have hdst : aeBadGraph.dstFin aeBadGraph_valid = ⟨8, by decide⟩ := Fin.ext rfl
    have hp1_sup : p1.support =
        [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩] := by
      simp [p1, Graph.Walk.support_cons, Graph.Walk.support_nil]
    have hp2_sup : p2.support =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] := by
      simp [p2, Graph.Walk.support_cons, Graph.Walk.support_nil]
    have hp1_ed : p1.edges = [⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩] := by
      simp [p1, Graph.Walk.edges_cons, Graph.Walk.edges_nil]
    have hp2_ed : p2.edges =
        [⟨0, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨7, by decide⟩] := by
      simp [p2, Graph.Walk.edges_cons, Graph.Walk.edges_nil]
    rw [hsrc, hdst, hasTwoInternallyDisjointPaths_iff]
    refine ⟨p1, p2, ?_, ?_, ?_, ?_⟩
    · rw [Graph.Walk.isPath_def, hp1_sup]; decide
    · rw [Graph.Walk.isPath_def, hp2_sup]; decide
    · rw [hp1_ed, hp2_ed]
      intro e h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;>
        rcases h2 with h | h | h | h <;> exact absurd h (by decide)
    · rw [Graph.Walk.internallyDisjoint_def, hp1_sup, hp2_sup]
      intro v hv1 hv2
      fin_cases v <;>
        first
        | exact Or.inl (by decide)
        | exact Or.inr (by decide)
        | exact absurd hv1 (by decide)
        | exact absurd hv2 (by decide)

/-- Solution `F_b` has activation cost `2`. -/
theorem aeBadSolB_cost : aeBadGraph.actCost aeBadSolB = 2 := by
  rw [ActivationInstance.actCost_eq_sum, aeBadSolB]
  have hval : ∀ v : Fin aeBadGraph.numVerts,
      aeBadGraph.levelAt (aeBadGraph.edgeFinset [8, 9, 10, 11, 12]) v =
        if v.val == 3 || v.val == 5 then 1 else 0 := by
    intro v
    fin_cases v
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide)
        (Or.inr ⟨⟨11, by decide⟩, by decide, by decide⟩)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide)
        (Or.inr ⟨⟨11, by decide⟩, by decide, by decide⟩)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
  simp only [hval]
  decide

/-- Solution `F_c = {uy, yq, xz, sv, pt}` is feasible for `aeBadAug`. -/
theorem aeBadSolC_feasible : aeBadAug.IsFeasible aeBadAug_valid aeBadSolC := by
  rw [AugInstance.isFeasible_iff]
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hiC hiZ
    rw [aeBadSolC, ActivationInstance.mem_edgeFinset] at hiC
    rw [AugInstance.mem_zeroSet] at hiZ
    fin_cases i <;> simp at hiC hiZ
  · set G := aeBadGraph.toGraph
      ((aeBadAug.zeroSet ∪ aeBadSolC : Finset (Fin aeBadGraph.edges.length)) :
        Set (Fin aeBadGraph.edges.length))
    have hlink : ∀ (e : Fin aeBadGraph.edges.length) (x y : Fin aeBadGraph.numVerts),
        (e.val ∈ aeBadAug.zeroEdges ∨ e.val ∈ ([8, 9, 11, 13, 14] : List ℕ)) →
        ((x.val = aeBadGraph.edges[e].u ∧ y.val = aeBadGraph.edges[e].v) ∨
         (x.val = aeBadGraph.edges[e].v ∧ y.val = aeBadGraph.edges[e].u)) →
        G.IsLink e x y := by
      intro e x y hm hxy
      rw [ActivationInstance.toGraph_isLink_iff]
      refine ⟨Finset.mem_coe.2 (Finset.mem_union.2 ?_), hxy⟩
      rcases hm with h1 | h2
      · exact Or.inl ((AugInstance.mem_zeroSet).2 h1)
      · exact Or.inr (ActivationInstance.mem_edgeFinset.2 h2)
    let p1 : G.Walk ⟨0, by decide⟩ ⟨8, by decide⟩ :=
      Graph.Walk.cons ⟨13, by decide⟩
        (hlink ⟨13, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
          (Or.inr (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨2, by decide⟩
        (hlink ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
          (Or.inl (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨11, by decide⟩
        (hlink ⟨11, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩
          (Or.inr (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨5, by decide⟩
        (hlink ⟨5, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩
          (Or.inl (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨14, by decide⟩
        (hlink ⟨14, by decide⟩ ⟨6, by decide⟩ ⟨8, by decide⟩
          (Or.inr (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.nil
    let p2 : G.Walk ⟨0, by decide⟩ ⟨8, by decide⟩ :=
      Graph.Walk.cons ⟨0, by decide⟩
        (hlink ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
          (Or.inl (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨8, by decide⟩
        (hlink ⟨8, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩
          (Or.inr (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨9, by decide⟩
        (hlink ⟨9, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩
          (Or.inr (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.cons ⟨7, by decide⟩
        (hlink ⟨7, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩
          (Or.inl (by decide)) (Or.inl ⟨rfl, rfl⟩)) <|
      Graph.Walk.nil
    have hsrc : aeBadGraph.srcFin aeBadGraph_valid = ⟨0, by decide⟩ := Fin.ext rfl
    have hdst : aeBadGraph.dstFin aeBadGraph_valid = ⟨8, by decide⟩ := Fin.ext rfl
    have hp1_sup : p1.support =
        [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩,
          ⟨8, by decide⟩] := by
      simp [p1, Graph.Walk.support_cons, Graph.Walk.support_nil]
    have hp2_sup : p2.support =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] := by
      simp [p2, Graph.Walk.support_cons, Graph.Walk.support_nil]
    have hp1_ed : p1.edges =
        [⟨13, by decide⟩, ⟨2, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨14, by decide⟩] := by
      simp [p1, Graph.Walk.edges_cons, Graph.Walk.edges_nil]
    have hp2_ed : p2.edges =
        [⟨0, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨7, by decide⟩] := by
      simp [p2, Graph.Walk.edges_cons, Graph.Walk.edges_nil]
    rw [hsrc, hdst, hasTwoInternallyDisjointPaths_iff]
    refine ⟨p1, p2, ?_, ?_, ?_, ?_⟩
    · rw [Graph.Walk.isPath_def, hp1_sup]; decide
    · rw [Graph.Walk.isPath_def, hp2_sup]; decide
    · rw [hp1_ed, hp2_ed]
      intro e h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h | h <;> exact absurd h (by decide)
    · rw [Graph.Walk.internallyDisjoint_def, hp1_sup, hp2_sup]
      intro v hv1 hv2
      fin_cases v <;>
        first
        | exact Or.inl (by decide)
        | exact Or.inr (by decide)
        | exact absurd hv1 (by decide)
        | exact absurd hv2 (by decide)

/-- Solution `F_c` has activation cost `4`. -/
theorem aeBadSolC_cost : aeBadGraph.actCost aeBadSolC = 4 := by
  rw [ActivationInstance.actCost_eq_sum, aeBadSolC]
  have hval : ∀ v : Fin aeBadGraph.numVerts,
      aeBadGraph.levelAt (aeBadGraph.edgeFinset [8, 9, 11, 13, 14]) v =
        if v.val == 2 || v.val == 3 || v.val == 5 || v.val == 6 then 1 else 0 := by
    intro v
    fin_cases v
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide)
        (Or.inr ⟨⟨13, by decide⟩, by decide, by decide⟩)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide)
        (Or.inr ⟨⟨11, by decide⟩, by decide, by decide⟩)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide)
        (Or.inr ⟨⟨11, by decide⟩, by decide, by decide⟩)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide)
        (Or.inr ⟨⟨14, by decide⟩, by decide, by decide⟩)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
    · exact aeBad_levelAt_eq
        (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide) (Or.inl rfl)
  simp only [hval]
  decide

/-- Dual shortest-path potential on `aeBadDigraph` certifying minimum `s_0^out → t_0^in` distance
`4`. -/
private def aeBadPot (node : ℕ) : ℕ :=
  let v := node / 4
  let rem := node % 4
  let a := rem / 2
  let isOut := rem % 2 == 1
  match v, a, isOut with
  | 0, _, _ => 0
  | 1, 0, _ => 1
  | 1, 1, _ => 2
  | 2, 0, _ => 1
  | 2, 1, false => 1
  | 2, 1, true => 2
  | 3, 0, _ => 1
  | 3, 1, false => 1
  | 3, 1, true => 2
  | 4, 0, false => 1
  | 4, 1, false => 2
  | 4, 0, true => 3
  | 4, 1, true => 4
  | 5, 0, _ => 3
  | 5, 1, false => 3
  | 5, 1, true => 4
  | 6, 0, _ => 3
  | 6, 1, _ => 4
  | 7, 0, false => 3
  | 7, 1, false => 4
  | 7, 0, true => 4
  | 7, 1, true => 5
  | _, _, _ => 4

/-- Every valid `s_0^out → t_0^in` directed walk in `aeBadDigraph` has weight at least `4`. -/
theorem aeBadDigraph_walkWeight_ge_four {l : List ℕ}
    (hl : aeBadDigraph.IsDirWalk (aeNode 0 0 true) (aeNode 8 0 false) l) :
    4 ≤ aeBadDigraph.walkWeight l := by
  have hall : aeBadDigraph.edges.all
      (fun e => decide (aeBadPot e.dst ≤ aeBadPot e.src + e.weight)) = true := by decide
  have hpot : ∀ e ∈ aeBadDigraph.edges, aeBadPot e.dst ≤ aeBadPot e.src + e.weight := by
    intro e he
    have := List.all_eq_true.1 hall e he
    simpa using this
  have hle := walkWeight_ge_of_potential aeBadPot hpot hl
  have h0 : aeBadPot (aeNode 0 0 true) = 0 := by decide
  have h8 : aeBadPot (aeNode 8 0 false) = 4 := by decide
  omega

/-- Helper finding the index of a concrete edge in `aeBadDigraph.edges`. -/
private def aeBadEdgeIdx (src dst wt tag : ℕ) : ℕ :=
  (aeBadDigraph.edges.findIdx? fun e =>
    e.src == src && e.dst == dst && e.weight == wt && e.tag == tag).getD 0

/-- Directed walk in `aeBadDigraph` for Path (b) (lines 353–357, Fig. 2(b)). -/
def aeBadWalkB : List ℕ :=
  [ aeBadEdgeIdx (aeNode 0 0 true)  (aeNode 3 1 false) 1 2,
    aeBadEdgeIdx (aeNode 3 1 false) (aeNode 2 0 true)  0 7,
    aeBadEdgeIdx (aeNode 2 0 true)  (aeNode 2 0 false) 0 7,
    aeBadEdgeIdx (aeNode 2 0 false) (aeNode 1 0 true)  0 7,
    aeBadEdgeIdx (aeNode 1 0 true)  (aeNode 4 0 false) 0 0,
    aeBadEdgeIdx (aeNode 4 0 false) (aeNode 3 1 true)  1 7,
    aeBadEdgeIdx (aeNode 3 1 true)  (aeNode 5 1 false) 1 3,
    aeBadEdgeIdx (aeNode 5 1 false) (aeNode 4 0 true)  0 7,
    aeBadEdgeIdx (aeNode 4 0 true)  (aeNode 7 0 false) 0 1,
    aeBadEdgeIdx (aeNode 7 0 false) (aeNode 6 0 true)  0 7,
    aeBadEdgeIdx (aeNode 6 0 true)  (aeNode 6 0 false) 0 7,
    aeBadEdgeIdx (aeNode 6 0 false) (aeNode 5 1 true)  1 7,
    aeBadEdgeIdx (aeNode 5 1 true)  (aeNode 8 0 false) 0 4 ]

/-- Directed walk in `aeBadDigraph` for Path (c) (lines 362–366, Fig. 2(c)). -/
def aeBadWalkC : List ℕ :=
  [ aeBadEdgeIdx (aeNode 0 0 true)  (aeNode 2 1 false) 1 5,
    aeBadEdgeIdx (aeNode 2 1 false) (aeNode 1 0 true)  0 7,
    aeBadEdgeIdx (aeNode 1 0 true)  (aeNode 4 0 false) 0 0,
    aeBadEdgeIdx (aeNode 4 0 false) (aeNode 3 1 true)  1 7,
    aeBadEdgeIdx (aeNode 3 1 true)  (aeNode 5 1 false) 1 3,
    aeBadEdgeIdx (aeNode 5 1 false) (aeNode 4 0 true)  0 7,
    aeBadEdgeIdx (aeNode 4 0 true)  (aeNode 7 0 false) 0 1,
    aeBadEdgeIdx (aeNode 7 0 false) (aeNode 6 1 true)  1 7,
    aeBadEdgeIdx (aeNode 6 1 true)  (aeNode 8 0 false) 0 6 ]

/-- Extract the subset of non-`P` edges (shifted by `+ 8` into `aeBadGraph.edges`) traversed by a
directed walk `l` in `aeBadDigraph`. -/
def aeBadWalkSolution (l : List ℕ) : Finset (Fin aeBadGraph.edges.length) :=
  let tags := l.map fun idx => ((aeBadDigraph.edges[idx]?).map (·.tag)).getD 7
  aeBadGraph.edgeFinset ((tags.filter fun tag => decide (tag < 7)).map (· + 8))

/-- Decidable check for `WDigraph.IsDirWalk`. -/
private def checkDirWalk (D : WDigraph) : ℕ → ℕ → List ℕ → Bool
  | s, t, [] => s == t && decide (s < D.numVerts)
  | s, t, idx :: rest =>
      if h : idx < D.edges.length then
        let e := D.edges[idx]'h
        e.src == s && decide (e.src < D.numVerts) && decide (e.dst < D.numVerts) &&
          checkDirWalk D e.dst t rest
      else false

private theorem isDirWalk_of_checkDirWalk {D : WDigraph} {s t : ℕ} {l : List ℕ}
    (h : checkDirWalk D s t l = true) : D.IsDirWalk s t l := by
  induction l generalizing s with
  | nil =>
    simp only [checkDirWalk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact WDigraph.isDirWalk_nil.2 h
  | cons idx rest ih =>
    unfold checkDirWalk at h
    split_ifs at h with hidx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact WDigraph.isDirWalk_cons.2 ⟨hidx, h.1.1.1, h.1.1.2, h.1.2, ih h.2⟩

/-- Pure weight evaluator avoiding opaque `defaultWEdge`. -/
private def calcWalkWeight (D : WDigraph) : List ℕ → ℕ
  | [] => 0
  | idx :: rest => ((D.edges[idx]?).map (·.weight)).getD 0 + calcWalkWeight D rest

private theorem walkWeight_eq_calcWalkWeight {D : WDigraph} {s t : ℕ} {l : List ℕ}
    (hl : D.IsDirWalk s t l) : D.walkWeight l = calcWalkWeight D l := by
  induction l generalizing s with
  | nil => simp [calcWalkWeight]
  | cons idx rest ih =>
    rcases WDigraph.isDirWalk_cons.1 hl with ⟨hidx, -, -, -, hrest⟩
    rw [WDigraph.walkWeight_cons, calcWalkWeight, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx, ih hrest]
    rfl

/-- Path (b) is a valid `s_0^out → t_0^in` walk in `aeBadDigraph` of minimum weight `4` whose
extracted edge set equals `aeBadSolB` (cost `2`). -/
theorem aeBadWalkB_spec :
    aeBadDigraph.IsDirWalk (aeNode 0 0 true) (aeNode 8 0 false) aeBadWalkB ∧
    aeBadDigraph.walkWeight aeBadWalkB = 4 ∧
    aeBadWalkSolution aeBadWalkB = aeBadSolB := by
  have hw : aeBadDigraph.IsDirWalk (aeNode 0 0 true) (aeNode 8 0 false) aeBadWalkB :=
    isDirWalk_of_checkDirWalk (by decide)
  refine ⟨hw, ?_, ?_⟩
  · rw [walkWeight_eq_calcWalkWeight hw]; decide
  · ext i
    rw [aeBadWalkSolution, aeBadSolB, ActivationInstance.mem_edgeFinset,
      ActivationInstance.mem_edgeFinset]
    fin_cases i <;> decide

/-- Path (c) is a valid `s_0^out → t_0^in` walk in `aeBadDigraph` of minimum weight `4` whose
extracted edge set equals `aeBadSolC` (cost `4`). -/
theorem aeBadWalkC_spec :
    aeBadDigraph.IsDirWalk (aeNode 0 0 true) (aeNode 8 0 false) aeBadWalkC ∧
    aeBadDigraph.walkWeight aeBadWalkC = 4 ∧
    aeBadWalkSolution aeBadWalkC = aeBadSolC := by
  have hw : aeBadDigraph.IsDirWalk (aeNode 0 0 true) (aeNode 8 0 false) aeBadWalkC :=
    isDirWalk_of_checkDirWalk (by decide)
  refine ⟨hw, ?_, ?_⟩
  · rw [walkWeight_eq_calcWalkWeight hw]; decide
  · ext i
    rw [aeBadWalkSolution, aeBadSolC, ActivationInstance.mem_edgeFinset,
      ActivationInstance.mem_edgeFinset]
    fin_cases i <;> decide

/-- Combined Section 2 result (`\label{s:AE}`, Fig. 2 `\label{f:01}`):
On the valid 9-vertex *Activation 2-DP Augmentation* instance `aeBadAug`:
1. The optimal activation cost is `2` (`aeBadSolB` is feasible of cost `2` and every feasible `F`
   has `actCost F ≥ 2`).
2. Both `aeBadWalkB` and `aeBadWalkC` are minimum-weight `s_0^out → t_0^in` walks in `aeBadDigraph`
   (achieving the exact lower bound `4`).
3. `aeBadWalkB` yields the optimal solution `aeBadSolB` of cost `2`, while `aeBadWalkC` yields the
   feasible solution `aeBadSolC` of cost `4 = 2 * 2`, establishing that the Alqahtani–Erlebach
   algorithm has approximation ratio at least `2`. -/
theorem aeBadExample_ratio_two :
    aeBadAug.IsFeasible aeBadAug_valid aeBadSolB ∧
    aeBadAug.IsFeasible aeBadAug_valid aeBadSolC ∧
    (∀ F, aeBadAug.IsFeasible aeBadAug_valid F → 2 ≤ aeBadGraph.actCost F) ∧
    (∀ l, aeBadDigraph.IsDirWalk (aeNode 0 0 true) (aeNode 8 0 false) l →
      4 ≤ aeBadDigraph.walkWeight l) ∧
    aeBadDigraph.IsDirWalk (aeNode 0 0 true) (aeNode 8 0 false) aeBadWalkB ∧
    aeBadDigraph.walkWeight aeBadWalkB = 4 ∧
    aeBadDigraph.IsDirWalk (aeNode 0 0 true) (aeNode 8 0 false) aeBadWalkC ∧
    aeBadDigraph.walkWeight aeBadWalkC = 4 ∧
    aeBadGraph.actCost (aeBadWalkSolution aeBadWalkB) = 2 ∧
    aeBadGraph.actCost (aeBadWalkSolution aeBadWalkC) =
      2 * aeBadGraph.actCost (aeBadWalkSolution aeBadWalkB) := by
  refine ⟨aeBadSolB_feasible, aeBadSolC_feasible, fun _ hF => aeBadAug_opt_ge_two hF,
    fun _ hl => aeBadDigraph_walkWeight_ge_four hl,
    aeBadWalkB_spec.1, aeBadWalkB_spec.2.1,
    aeBadWalkC_spec.1, aeBadWalkC_spec.2.1, ?_, ?_⟩
  · rw [aeBadWalkB_spec.2.2, aeBadSolB_cost]
  · rw [aeBadWalkB_spec.2.2, aeBadWalkC_spec.2.2, aeBadSolB_cost, aeBadSolC_cost]

end Papers.arxiv_2307_12646
