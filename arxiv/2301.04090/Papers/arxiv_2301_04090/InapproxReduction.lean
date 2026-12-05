module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirou Qiu, Chen Chen, Madhav V. Marathe, S.
   S. Ravi, Daniel J. Rosenkrantz, Richard E. Stearns, Anil Vullikanti, "Finding Nontrivial
   Minimum Fixed Points in Discrete Dynamical Systems", arXiv:2301.04090,
   https://arxiv.org/abs/2301.04090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Papers.arxiv_2301_04090.InapproxAbstract
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Positivity

/-!
# Encoded MVC-to-`NMIN-FPE` Graph Construction and Isomorphism (Theorem 4.1)

This module constructs the encoded bipartite `SyDSInstance` reduction `mvcToSyDS t M` from any
`Cslib.Complexity.VertexCoverInstance`, connects arbitrary input graphs via a hub-and-pendant
gadget (`connectEdges`, `connectSimpleGraph`) preserving vertex cover existence
(`mem_VertexCover_iff_connectSimpleGraph`), and proves an exact graph-and-threshold isomorphism
(`mvcToSyDS_equiv`) to the abstract reduction `inapproxSyDS` from `InapproxAbstract`.
-/

public section

namespace Papers.arxiv_2301_04090

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Connecting Arbitrary Graphs While Preserving Vertex Cover -/

/-- Original edges of `G` indexed over `0 .. n - 1` with `i < j`. -/
@[expose]
def connectOrigEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  (List.range G.distinctVertices.length).flatMap fun i =>
    ((List.range G.distinctVertices.length).filter fun j =>
      decide (i < j) &&
        G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).map fun j => (i, j)

/-- Hub edges connecting each original vertex `i < n` to hub `n`. -/
@[expose]
def connectHubEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  (List.range G.distinctVertices.length).map fun i => (i, G.distinctVertices.length)

/-- Canonical connected edge list `G'` on `n + 2` vertices obtained from `G` by indexing
`G.distinctVertices` as `0 .. n - 1`, adding hub `n` adjacent to `0 .. n - 1` and pendant
`n + 1`. -/
@[expose]
def connectEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  connectOrigEdges G ++ connectHubEdges G ++
    [(G.distinctVertices.length, G.distinctVertices.length + 1)]

/-- Membership characterization for `connectEdges G`. -/
theorem mem_connectEdges_iff (G : Cslib.Complexity.Graph) (p : ℕ × ℕ) :
    p ∈ connectEdges G ↔
      (p.1 < p.2 ∧ p.2 < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0)) ∨
      (p.1 < G.distinctVertices.length ∧ p.2 = G.distinctVertices.length) ∨
      (p.1 = G.distinctVertices.length ∧ p.2 = G.distinctVertices.length + 1) := by
  simp only [connectEdges, connectOrigEdges, connectHubEdges, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Cslib.Complexity.Graph.adjBool_eq_true_iff, List.mem_singleton]
  rcases p with ⟨a, b⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ((⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨hij, hj, hadj⟩
    · exact Or.inr (Or.inl ⟨hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨hab, hb, hadj⟩ | ⟨ha, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨a, by omega, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨a, ha, rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl⟩

/-- Simple graph on `Fin (G.distinctVertices.length + 2)` defined by `connectEdges G`. -/
@[expose]
def connectSimpleGraph (G : Cslib.Complexity.Graph) :
    SimpleGraph (Fin (G.distinctVertices.length + 2)) where
  Adj a b := (a.1, b.1) ∈ connectEdges G ∨ (b.1, a.1) ∈ connectEdges G
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    have hlt : ∀ e ∈ connectEdges G, e.1 < e.2 := by
      intro e he
      rcases (mem_connectEdges_iff G e).1 he with ⟨h1, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rcases h with h | h <;> exact Nat.lt_irrefl _ (hlt _ h)⟩

instance instDecidableRelConnectSimpleGraph (G : Cslib.Complexity.Graph) :
    DecidableRel (connectSimpleGraph G).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Properties of `connectEdges G`: `i < j < n + 2`, `Nodup`, and `(n, n + 1)` is included. -/
theorem connectEdges_spec (G : Cslib.Complexity.Graph) :
    (∀ e ∈ connectEdges G, e.1 < e.2 ∧ e.2 < G.distinctVertices.length + 2) ∧
    (connectEdges G).Nodup ∧
    (G.distinctVertices.length, G.distinctVertices.length + 1) ∈ connectEdges G := by
  have hlt : ∀ e ∈ connectEdges G, e.1 < e.2 ∧ e.2 < G.distinctVertices.length + 2 := by
    intro e he
    rcases (mem_connectEdges_iff G e).1 he with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hnd_orig : (connectOrigEdges G).Nodup := by
    unfold connectOrigEdges
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_range.filter _).map (fun _ _ h => by injection h), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab e he₁ he₂
    simp only [List.mem_map, List.mem_filter, List.mem_range, List.getElem_range] at he₁ he₂
    obtain ⟨j₁, _, rfl⟩ := he₁
    obtain ⟨j₂, _, h⟩ := he₂
    injection h with h1 _
    omega
  have hnd_hub : (connectHubEdges G).Nodup := by
    unfold connectHubEdges
    exact List.nodup_range.map fun _ _ h => by injection h
  have hdisj1 : ∀ e ∈ connectOrigEdges G, e ∉ connectHubEdges G := by
    intro e he₁ he₂
    simp only [connectOrigEdges, connectHubEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range] at he₁ he₂
    obtain ⟨_, _, j, ⟨hj, _⟩, rfl⟩ := he₁
    obtain ⟨_, _, h⟩ := he₂
    injection h with _ h2
    omega
  have hnd12 : (connectOrigEdges G ++ connectHubEdges G).Nodup :=
    List.nodup_append.2 ⟨hnd_orig, hnd_hub, fun a ha b hb hab => hdisj1 a ha (hab ▸ hb)⟩
  have hnd : (connectEdges G).Nodup := by
    unfold connectEdges
    refine List.nodup_append.2 ⟨hnd12, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    subst hab
    simp only [List.mem_append, connectOrigEdges, connectHubEdges, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_range] at ha
    rcases ha with ⟨i, hi, j, ⟨hj, _⟩, h⟩ | ⟨i, hi, h⟩
    · injection h with h1 _; omega
    · injection h with h1 _; omega
  refine ⟨hlt, hnd, (mem_connectEdges_iff G _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

/-- `connectSimpleGraph G` is always connected. -/
theorem connectSimpleGraph_connected (G : Cslib.Complexity.Graph) :
    (connectSimpleGraph G).Connected := by
  let hub : Fin (G.distinctVertices.length + 2) := ⟨G.distinctVertices.length, by omega⟩
  have htoHub : ∀ v : Fin (G.distinctVertices.length + 2),
      (connectSimpleGraph G).Reachable v hub := by
    intro ⟨i, hi⟩
    by_cases hlt : i < G.distinctVertices.length
    · exact SimpleGraph.Adj.reachable (Or.inl ((mem_connectEdges_iff G _).2
        (Or.inr (Or.inl ⟨hlt, rfl⟩))))
    · by_cases heq : i = G.distinctVertices.length
      · subst heq; exact SimpleGraph.Reachable.refl _
      · have h1 : i = G.distinctVertices.length + 1 := by omega
        subst h1
        exact SimpleGraph.Adj.reachable (Or.inr ((mem_connectEdges_iff G _).2
          (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  exact ⟨fun u v => (htoHub u).trans (htoHub v).symm⟩

/-- `connectSimpleGraph G` always has at least one edge. -/
theorem connectSimpleGraph_nonempty_edgeFinset (G : Cslib.Complexity.Graph) :
    Nonempty {e // e ∈ (connectSimpleGraph G).edgeFinset} := by
  have hadj : (connectSimpleGraph G).Adj ⟨G.distinctVertices.length, by omega⟩
      ⟨G.distinctVertices.length + 1, by omega⟩ :=
    Or.inl ((mem_connectEdges_iff G _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  exact ⟨⟨s(⟨G.distinctVertices.length, by omega⟩, ⟨G.distinctVertices.length + 1, by omega⟩),
    SimpleGraph.mem_edgeFinset.2 hadj⟩⟩

/-- Adjacency in `connectSimpleGraph G` among original vertices `i, j < n` matches `G`. -/
private theorem connectSimpleGraph_adj_orig (G : Cslib.Complexity.Graph)
    (i j : Fin G.distinctVertices.length) :
    (connectSimpleGraph G).Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ↔
      G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j) := by
  have h1 : (i.1, j.1) ∈ connectEdges G ↔
      i.1 < j.1 ∧ G.toSimpleGraph.Adj (G.distinctVertices.getD i.1 0)
        (G.distinctVertices.getD j.1 0) := by
    rw [mem_connectEdges_iff]
    constructor
    · rintro (⟨h1, _, h3⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
      · exact ⟨h1, h3⟩
      · omega
      · omega
    · rintro ⟨h1, h3⟩
      exact Or.inl ⟨h1, j.2, h3⟩
  have h2 : (j.1, i.1) ∈ connectEdges G ↔
      j.1 < i.1 ∧ G.toSimpleGraph.Adj (G.distinctVertices.getD j.1 0)
        (G.distinctVertices.getD i.1 0) := by
    rw [mem_connectEdges_iff]
    constructor
    · rintro (⟨h1, _, h3⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
      · exact ⟨h1, h3⟩
      · omega
      · omega
    · rintro ⟨h1, h3⟩
      exact Or.inl ⟨h1, i.2, h3⟩
  dsimp only [connectSimpleGraph]
  rw [h1, h2, Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.vertexEquiv_apply,
    Cslib.Complexity.Graph.vertexEquiv_apply]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact h.symm
  · intro h
    have hne : i.1 ≠ j.1 := by
      intro heq
      have := h.ne
      rw [heq] at this
      exact this rfl
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr ⟨hgt, h.symm⟩

/-- `VertexCover` equivalence through `connectSimpleGraph`: for `k ≤ n`, `(G, k) ∈ VertexCover`
iff `connectSimpleGraph G` has a vertex cover of size at most `k + 1`. -/
theorem mem_VertexCover_iff_connectSimpleGraph {M : VertexCoverInstance}
    (hk : M.k ≤ M.graph.distinctVertices.length) :
    M ∈ VertexCover ↔
      ∃ S : Finset (Fin (M.graph.distinctVertices.length + 2)),
        (connectSimpleGraph M.graph).IsVertexCover (S : Set _) ∧ S.card ≤ M.k + 1 := by
  obtain ⟨G, k⟩ := M
  dsimp only at hk ⊢
  have hk' : k ≤ G.vertices.toFinset.card := by rwa [← G.length_distinctVertices]
  rw [mem_VertexCover_iff_exists_card_le_mk]
  simp only [hk', true_and]
  let emb : Fin G.distinctVertices.length ↪ Fin (G.distinctVertices.length + 2) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  constructor
  · rintro ⟨S, hSV, hS, hcard⟩
    let T : Finset (Fin (G.distinctVertices.length + 2)) :=
      insert ⟨G.distinctVertices.length, by omega⟩
        ((Finset.univ.filter fun i : Fin G.distinctVertices.length =>
          (G.vertexEquiv i : ℕ) ∈ S).map emb)
    refine ⟨T, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a.1 = G.distinctVertices.length
      · left; exact Finset.mem_coe.2 (Finset.mem_insert.2 (Or.inl (Fin.ext ha)))
      · by_cases hb : b.1 = G.distinctVertices.length
        · right; exact Finset.mem_coe.2 (Finset.mem_insert.2 (Or.inl (Fin.ext hb)))
        · have hlt_ab : a.1 < G.distinctVertices.length ∧ b.1 < G.distinctVertices.length := by
            rcases hab with h | h
            · rcases (mem_connectEdges_iff G _).1 h with ⟨h1, h2, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact ⟨by omega, h2⟩
              · exact absurd h2 hb
              · exact absurd h1 ha
            · rcases (mem_connectEdges_iff G _).1 h with ⟨h1, h2, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact ⟨h2, by omega⟩
              · exact absurd h2 ha
              · exact absurd h1 hb
          have hadjG := (connectSimpleGraph_adj_orig G ⟨a.1, hlt_ab.1⟩ ⟨b.1, hlt_ab.2⟩).1 hab
          rw [Cslib.Complexity.Graph.induced_adj] at hadjG
          rcases hS _ (G.vertexEquiv ⟨a.1, hlt_ab.1⟩).2 _
              (G.vertexEquiv ⟨b.1, hlt_ab.2⟩).2 hadjG with h1 | h2
          · left
            refine Finset.mem_coe.2 (Finset.mem_insert.2 (Or.inr ?_))
            exact Finset.mem_map.2 ⟨⟨a.1, hlt_ab.1⟩, by simp [h1], Fin.ext rfl⟩
          · right
            refine Finset.mem_coe.2 (Finset.mem_insert.2 (Or.inr ?_))
            exact Finset.mem_map.2 ⟨⟨b.1, hlt_ab.2⟩, by simp [h2], Fin.ext rfl⟩
    · have hnotin : (⟨G.distinctVertices.length, by omega⟩ :
          Fin (G.distinctVertices.length + 2)) ∉
          ((Finset.univ.filter fun i : Fin G.distinctVertices.length =>
            (G.vertexEquiv i : ℕ) ∈ S).map emb) := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and]
        intro i _ heq
        have hval : i.1 = G.distinctVertices.length := congrArg Fin.val heq
        omega
      have hTcard : T.card =
          (Finset.univ.filter fun i : Fin G.distinctVertices.length =>
            (G.vertexEquiv i : ℕ) ∈ S).card + 1 := by
        dsimp only [T]
        rw [Finset.card_insert_of_notMem hnotin, Finset.card_map]
      have hleS : (Finset.univ.filter fun i : Fin G.distinctVertices.length =>
            (G.vertexEquiv i : ℕ) ∈ S).card ≤ S.card := by
        calc (Finset.univ.filter fun i : Fin G.distinctVertices.length =>
                (G.vertexEquiv i : ℕ) ∈ S).card
            = ((Finset.univ.filter fun i : Fin G.distinctVertices.length =>
                (G.vertexEquiv i : ℕ) ∈ S).image fun i => (G.vertexEquiv i : ℕ)).card :=
              (Finset.card_image_of_injective _ fun _ _ h =>
                G.vertexEquiv.injective (Subtype.ext h)).symm
          _ ≤ S.card := Finset.card_le_card fun v hv => by
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
              obtain ⟨i, hi, rfl⟩ := hv
              exact hi
      omega
  · rintro ⟨T, hT, hTcard⟩
    by_cases hhub : (⟨G.distinctVertices.length, by omega⟩ :
        Fin (G.distinctVertices.length + 2)) ∈ T
    · let S : Finset ℕ :=
        (Finset.univ.filter fun i : Fin G.distinctVertices.length => emb i ∈ T).image
          fun i => (G.vertexEquiv i : ℕ)
      refine ⟨S, ?_, ?_, ?_⟩
      · intro v hv
        simp only [S, Finset.mem_image] at hv
        obtain ⟨i, _, rfl⟩ := hv
        exact (G.vertexEquiv i).2
      · intro u hu v hv huv
        let iu := G.vertexEquiv.symm ⟨u, hu⟩
        let iv := G.vertexEquiv.symm ⟨v, hv⟩
        have hadj' : (connectSimpleGraph G).Adj (emb iu) (emb iv) := by
          change (connectSimpleGraph G).Adj ⟨iu.1, by omega⟩ ⟨iv.1, by omega⟩
          rw [connectSimpleGraph_adj_orig, Cslib.Complexity.Graph.induced_adj]
          simpa [iu, iv] using huv
        rcases hT hadj' with h1 | h2
        · left
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨iu, h1, by simp [iu]⟩
        · right
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨iv, h2, by simp [iv]⟩
      · have hcardS : S.card =
            (Finset.univ.filter fun i : Fin G.distinctVertices.length => emb i ∈ T).card :=
          Finset.card_image_of_injective _ fun _ _ h => G.vertexEquiv.injective (Subtype.ext h)
        have hsub : insert (⟨G.distinctVertices.length, by omega⟩ :
              Fin (G.distinctVertices.length + 2))
            ((Finset.univ.filter fun i : Fin G.distinctVertices.length => emb i ∈ T).map emb) ⊆
            T := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and] at ha
          rcases ha with rfl | ⟨i, hi, rfl⟩
          · exact hhub
          · exact hi
        have hnotin : (⟨G.distinctVertices.length, by omega⟩ :
              Fin (G.distinctVertices.length + 2)) ∉
            ((Finset.univ.filter fun i : Fin G.distinctVertices.length => emb i ∈ T).map emb) := by
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_and]
          intro i _ heq
          have hval : i.1 = G.distinctVertices.length := congrArg Fin.val heq
          omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotin, Finset.card_map] at hle
        omega
    · have hall : ∀ i : Fin G.distinctVertices.length, emb i ∈ T := by
        intro i
        have hadj : (connectSimpleGraph G).Adj (emb i) ⟨G.distinctVertices.length, by omega⟩ :=
          Or.inl ((mem_connectEdges_iff G _).2 (Or.inr (Or.inl ⟨i.2, rfl⟩)))
        exact (hT hadj).resolve_right hhub
      have hpendant : (⟨G.distinctVertices.length + 1, by omega⟩ :
          Fin (G.distinctVertices.length + 2)) ∈ T := by
        have hadj : (connectSimpleGraph G).Adj ⟨G.distinctVertices.length, by omega⟩
            ⟨G.distinctVertices.length + 1, by omega⟩ :=
          Or.inl ((mem_connectEdges_iff G _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        exact (hT hadj).resolve_left hhub
      have hsub : insert (⟨G.distinctVertices.length + 1, by omega⟩ :
            Fin (G.distinctVertices.length + 2)) (Finset.univ.map emb) ⊆ T := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and] at ha
        rcases ha with rfl | ⟨i, rfl⟩
        · exact hpendant
        · exact hall i
      have hnotin : (⟨G.distinctVertices.length + 1, by omega⟩ :
            Fin (G.distinctVertices.length + 2)) ∉ (Finset.univ.map emb) := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
        intro i heq
        have hval : i.1 = G.distinctVertices.length + 1 := congrArg Fin.val heq
        omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotin, Finset.card_map, Finset.card_univ,
        Fintype.card_fin] at hle
      have hn_le_k : G.distinctVertices.length ≤ k := by omega
      exact ⟨G.vertices.toFinset, fun _ hv => List.mem_toFinset.1 hv,
        fun u hu _ _ _ => Or.inl (List.mem_toFinset.2 hu), by
          rw [← G.length_distinctVertices]; exact hn_le_k⟩

/-! ### Encoded Bipartite SyDS Construction and Isomorphism -/

/-- The scaling parameter `α = m' + n' + 1` of the encoded MVC reduction (`main.tex:347`). -/
@[expose]
def mvcAlpha (G : Cslib.Complexity.Graph) : ℕ :=
  (connectEdges G).length + (G.distinctVertices.length + 2) + 1

/-- The path length `β = α ^ t` of the encoded MVC reduction (`main.tex:347`). -/
@[expose]
def mvcBeta (t : ℕ) (G : Cslib.Complexity.Graph) : ℕ :=
  (mvcAlpha G) ^ t

/-- The encoded bipartite `SyDSInstance` built from a `VertexCoverInstance` and exponent `t`
(`main.tex:349-358`). -/
@[expose]
def mvcToSyDS (t : ℕ) (M : VertexCoverInstance) : SyDSInstance :=
  let n' := M.graph.distinctVertices.length + 2
  let es := connectEdges M.graph
  let m' := es.length
  let β := mvcBeta t M.graph
  let wIdx := n' + m'
  let zIdx := n' + m' + 1
  let rBase := n' + m' + 2
  let totalN := rBase + β
  let e12 := (List.range m').flatMap fun idx =>
    let e := es.getD idx (0, 0)
    [(e.1, n' + idx), (e.2, n' + idx), (n' + idx, zIdx)]
  let e3 := (List.range n').map fun i => (i, wIdx)
  let e4 := (List.range (β - 1)).map fun j => (rBase + j, rBase + j + 1)
  let e5 := if 0 < β then [(wIdx, rBase)] else []
  let xThresh := (List.range n').map fun i =>
    (es.countP fun e => decide (e.1 = i) || decide (e.2 = i)) + 1
  let yThresh := List.replicate m' 3
  let rThresh := List.replicate β 1
  ⟨⟨List.range totalN, e12 ++ e3 ++ e4 ++ e5⟩,
    xThresh ++ yThresh ++ [M.k + 2, m' + 1] ++ rThresh⟩

/-- Bijection between `Fin (connectEdges G).length` and edges of `connectSimpleGraph G`. -/
noncomputable def connectEdgeEquiv (G : Cslib.Complexity.Graph) :
    Fin (connectEdges G).length ≃ {e // e ∈ (connectSimpleGraph G).edgeFinset} :=
  let hspec := connectEdges_spec G
  let toE : Fin (connectEdges G).length → {e // e ∈ (connectSimpleGraph G).edgeFinset} :=
    fun idx =>
      let e := (connectEdges G)[idx.1]
      have hmem : e ∈ connectEdges G := List.getElem_mem idx.2
      have hbounds := hspec.1 e hmem
      ⟨s(⟨e.1, by omega⟩, ⟨e.2, hbounds.2⟩), SimpleGraph.mem_edgeFinset.2 (Or.inl hmem)⟩
  Equiv.ofBijective toE ⟨by
    intro a b hab
    have h1 := congrArg Subtype.val hab
    dsimp only [toE] at h1
    rw [Sym2.eq_iff] at h1
    have ha := hspec.1 _ (List.getElem_mem a.2)
    have hb := hspec.1 _ (List.getElem_mem b.2)
    rcases h1 with ⟨h11, h12⟩ | ⟨h11, h12⟩
    · have hp : (connectEdges G)[a.1] = (connectEdges G)[b.1] :=
        Prod.ext (congrArg Fin.val h11) (congrArg Fin.val h12)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hspec.2.1).1 hp)
    · have h11' := congrArg Fin.val h11
      have h12' := congrArg Fin.val h12
      dsimp only at h11' h12'
      omega,
    by
    rintro ⟨e, he⟩
    obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun u v => ⟨u, v, rfl⟩) e
    have hadj := SimpleGraph.mem_edgeFinset.1 he
    rcases hadj with h | h
    · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h
      refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
      dsimp only [toE]
      simp [hget]
    · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h
      refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
      dsimp only [toE]
      simp [hget, Sym2.eq_swap]⟩

/-- Card of `(connectSimpleGraph G).edgeFinset` equals `(connectEdges G).length`. -/
theorem card_connectSimpleGraph_edgeFinset (G : Cslib.Complexity.Graph) :
    (connectSimpleGraph G).edgeFinset.card = (connectEdges G).length := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (connectEdgeEquiv G), Fintype.card_fin]

/-- Degree of vertex `i` in `connectSimpleGraph G` equals counting incident pairs in
`connectEdges G`. -/
private theorem connectSimpleGraph_degree_eq (G : Cslib.Complexity.Graph)
    (i : Fin (G.distinctVertices.length + 2)) :
    (connectSimpleGraph G).degree i =
      (connectEdges G).countP fun e => decide (e.1 = i.1) || decide (e.2 = i.1) := by
  have hspec := connectEdges_spec G
  rw [← SimpleGraph.card_neighborFinset_eq_degree, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hspec.2.1.filter _)]
  refine Finset.card_bij
    (fun j hj =>
      let e : {e // e ∈ (connectSimpleGraph G).edgeFinset} :=
        ⟨s(i, j),
          SimpleGraph.mem_edgeFinset.2 ((connectSimpleGraph G).mem_neighborFinset i j |>.1 hj)⟩
      (connectEdges G)[((connectEdgeEquiv G).symm e).1]) ?_ ?_ ?_
  · intro j hj
    let e : {e // e ∈ (connectSimpleGraph G).edgeFinset} :=
      ⟨s(i, j),
        SimpleGraph.mem_edgeFinset.2 ((connectSimpleGraph G).mem_neighborFinset i j |>.1 hj)⟩
    let idx := (connectEdgeEquiv G).symm e
    have hidx : connectEdgeEquiv G idx = e := (connectEdgeEquiv G).apply_symm_apply e
    have hmem : (connectEdges G)[idx.1] ∈ connectEdges G := List.getElem_mem idx.2
    simp only [List.mem_toFinset, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨hmem, ?_⟩
    have hmem_e : i ∈ (connectEdgeEquiv G idx).1 := by rw [hidx]; simp [e]
    change i ∈ s(⟨((connectEdges G)[idx.1]).1, _⟩, ⟨((connectEdges G)[idx.1]).2, _⟩) at hmem_e
    rw [Sym2.mem_iff] at hmem_e
    rcases hmem_e with h1 | h2
    · exact Or.inl (congrArg Fin.val h1).symm
    · exact Or.inr (congrArg Fin.val h2).symm
  · intro j₁ hj₁ j₂ hj₂ h
    have hinj := (List.Nodup.getElem_inj_iff hspec.2.1).1 h
    have heq := (connectEdgeEquiv G).symm.injective (Fin.ext hinj)
    have hsym := congrArg Subtype.val heq
    dsimp only at hsym
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 ((connectSimpleGraph G).ne_of_adj
        ((connectSimpleGraph G).mem_neighborFinset i j₂ |>.1 hj₂))
  · intro p hp
    simp only [List.mem_toFinset, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hp
    have hbounds := hspec.1 p hp.1
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp.1
    have hp1 : ((connectEdges G)[idx]).1 = p.1 := congrArg Prod.fst hget
    have hp2 : ((connectEdges G)[idx]).2 = p.2 := congrArg Prod.snd hget
    rcases hp.2 with h1 | h2
    · have hadj : (connectSimpleGraph G).Adj i ⟨p.2, hbounds.2⟩ :=
        Or.inl (by change (i.1, p.2) ∈ connectEdges G; rw [← h1]; exact hp.1)
      refine ⟨⟨p.2, hbounds.2⟩, (connectSimpleGraph G).mem_neighborFinset i _ |>.2 hadj, ?_⟩
      have heq : connectEdgeEquiv G ⟨idx, hidx⟩ =
          ⟨s(i, ⟨p.2, hbounds.2⟩), SimpleGraph.mem_edgeFinset.2 hadj⟩ := by
        apply Subtype.ext
        change s(⟨((connectEdges G)[idx]).1, _⟩, ⟨((connectEdges G)[idx]).2, _⟩) =
          s(i, ⟨p.2, hbounds.2⟩)
        rw [Sym2.eq_iff]
        exact Or.inl ⟨Fin.ext (hp1.trans h1), Fin.ext hp2⟩
      have hsymm : (connectEdgeEquiv G).symm
          ⟨s(i, ⟨p.2, hbounds.2⟩), SimpleGraph.mem_edgeFinset.2 hadj⟩ = ⟨idx, hidx⟩ := by
        rw [← heq, Equiv.symm_apply_apply]
      calc (connectEdges G)[((connectEdgeEquiv G).symm
              ⟨s(i, ⟨p.2, hbounds.2⟩), SimpleGraph.mem_edgeFinset.2 hadj⟩).1]
          = (connectEdges G)[idx] := by congr 1; exact congrArg Fin.val hsymm
        _ = p := hget
    · have hadj : (connectSimpleGraph G).Adj i ⟨p.1, by omega⟩ :=
        Or.inr (by change (p.1, i.1) ∈ connectEdges G; rw [← h2]; exact hp.1)
      refine ⟨⟨p.1, by omega⟩, (connectSimpleGraph G).mem_neighborFinset i _ |>.2 hadj, ?_⟩
      have heq : connectEdgeEquiv G ⟨idx, hidx⟩ =
          ⟨s(i, ⟨p.1, by omega⟩), SimpleGraph.mem_edgeFinset.2 hadj⟩ := by
        apply Subtype.ext
        change s(⟨((connectEdges G)[idx]).1, _⟩, ⟨((connectEdges G)[idx]).2, _⟩) =
          s(i, ⟨p.1, by omega⟩)
        rw [Sym2.eq_iff]
        exact Or.inr ⟨Fin.ext hp1, Fin.ext (hp2.trans h2)⟩
      have hsymm : (connectEdgeEquiv G).symm
          ⟨s(i, ⟨p.1, by omega⟩), SimpleGraph.mem_edgeFinset.2 hadj⟩ = ⟨idx, hidx⟩ := by
        rw [← heq, Equiv.symm_apply_apply]
      calc (connectEdges G)[((connectEdgeEquiv G).symm
              ⟨s(i, ⟨p.1, by omega⟩), SimpleGraph.mem_edgeFinset.2 hadj⟩).1]
          = (connectEdges G)[idx] := by congr 1; exact congrArg Fin.val hsymm
        _ = p := hget

/-- Exact graph-and-threshold isomorphism between `(mvcToSyDS t M).toThreshSyDS` and
`inapproxSyDS (connectSimpleGraph M.graph) (mvcBeta t M.graph) (M.k + 1)`. -/
theorem mvcToSyDS_equiv (t : ℕ) (M : VertexCoverInstance) :
    ∃ e : {v // v ∈ (mvcToSyDS t M).graph.vertices} ≃
        InapproxVertex (connectSimpleGraph M.graph) (mvcBeta t M.graph),
      (∀ u v, (mvcToSyDS t M).toThreshSyDS.graph.Adj u v ↔
        (inapproxSyDS (connectSimpleGraph M.graph) (mvcBeta t M.graph) (M.k + 1)).graph.Adj
          (e u) (e v)) ∧
      (∀ v, (mvcToSyDS t M).toThreshSyDS.threshold v =
        (inapproxSyDS (connectSimpleGraph M.graph) (mvcBeta t M.graph) (M.k + 1)).threshold
          (e v)) := by
  obtain ⟨G, k⟩ := M
  dsimp only
  let n' := G.distinctVertices.length + 2
  let es := connectEdges G
  let m' := es.length
  let β := mvcBeta t G
  let wIdx := n' + m'
  let zIdx := n' + m' + 1
  let rBase := n' + m' + 2
  let totalN := rBase + β
  have hspec := connectEdges_spec G
  have hβpos : 0 < mvcBeta t G := by
    unfold mvcBeta mvcAlpha
    positivity
  have hv_mem : ∀ v : ℕ, v ∈ (mvcToSyDS t ⟨G, k⟩).graph.vertices ↔ v < totalN := fun v => by
    simp [mvcToSyDS, List.mem_range, totalN, rBase, n', es, m', β]
  let toF : {v // v ∈ (mvcToSyDS t ⟨G, k⟩).graph.vertices} →
      InapproxVertex (connectSimpleGraph G) β := fun ⟨v, hv⟩ =>
    have hv' : v < totalN := (hv_mem v).1 hv
    if h1 : v < n' then .x ⟨v, h1⟩
    else if h2 : v < n' + m' then
      .y (connectEdgeEquiv G ⟨v - n', by dsimp only [m', es] at h2; omega⟩)
    else if h3 : v = wIdx then .w
    else if h4 : v = zIdx then .z
    else .r ⟨v - rBase, by dsimp only [totalN, rBase, wIdx, zIdx] at *; omega⟩
  let invF : InapproxVertex (connectSimpleGraph G) β →
      {v // v ∈ (mvcToSyDS t ⟨G, k⟩).graph.vertices}
    | .x u => ⟨u.1, (hv_mem _).2 (by dsimp only [totalN, rBase, n']; omega)⟩
    | .y e => ⟨n' + ((connectEdgeEquiv G).symm e).1,
        (hv_mem _).2 (by
          have := ((connectEdgeEquiv G).symm e).2
          dsimp only [totalN, rBase, m', es] at *; omega)⟩
    | .w => ⟨wIdx, (hv_mem _).2 (by dsimp only [totalN, rBase, wIdx]; omega)⟩
    | .z => ⟨zIdx, (hv_mem _).2 (by dsimp only [totalN, rBase, zIdx]; omega)⟩
    | .r i => ⟨rBase + i.1, (hv_mem _).2 (by dsimp only [totalN, rBase]; omega)⟩
  let eqv : {v // v ∈ (mvcToSyDS t ⟨G, k⟩).graph.vertices} ≃
      InapproxVertex (connectSimpleGraph G) β :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨v, hv⟩ => by
        have hv' : v < totalN := (hv_mem v).1 hv
        apply Subtype.ext
        dsimp only [toF]
        split_ifs with h1 h2 h3 h4
        · rfl
        · dsimp only [invF]; rw [Equiv.symm_apply_apply]; simp only []; omega
        · dsimp only [invF]; omega
        · dsimp only [invF]; omega
        · dsimp only [invF]; dsimp only [totalN, rBase, wIdx, zIdx] at *; omega
      right_inv := fun a => by
        cases a with
        | x u =>
          dsimp only [invF, toF]
          split_ifs <;> try (exfalso; dsimp only [n'] at *; omega)
          rfl
        | y e =>
          dsimp only [invF, toF]
          have hlt := ((connectEdgeEquiv G).symm e).2
          have hnot1 : ¬(n' + ((connectEdgeEquiv G).symm e).1 < n') := by omega
          have h2 : n' + ((connectEdgeEquiv G).symm e).1 < n' + m' := by
            dsimp only [m', es]; omega
          simp only [hnot1, h2, ↓reduceDIte]
          congr 1
          have hsub : (⟨n' + ((connectEdgeEquiv G).symm e).1 - n', by omega⟩ :
              Fin (connectEdges G).length) = (connectEdgeEquiv G).symm e :=
            Fin.ext (by simp only []; omega)
          rw [hsub, Equiv.apply_symm_apply]
        | w =>
          dsimp only [invF, toF]
          split_ifs <;> try (exfalso; dsimp only [wIdx] at *; omega)
          rfl
        | z =>
          dsimp only [invF, toF]
          split_ifs <;> try (exfalso; dsimp only [wIdx, zIdx] at *; omega)
          rfl
        | r i =>
          dsimp only [invF, toF]
          split_ifs <;> try (exfalso; dsimp only [wIdx, zIdx, rBase] at *; omega)
          congr 1; exact Fin.ext (by simp only []; omega) }
  -- One-way directed edge characterization for `invF a`, `invF b`.
  let dirRel : InapproxVertex (connectSimpleGraph G) β →
      InapproxVertex (connectSimpleGraph G) β → Prop
    | .x u, .y e => u ∈ e.1
    | .y _, .z => True
    | .x _, .w => True
    | .w, .r i => i.1 = 0
    | .r i, .r j => i.1 + 1 = j.1
    | _, _ => False
  have hedge_iff : ∀ p q : ℕ,
      (p, q) ∈ (mvcToSyDS t ⟨G, k⟩).graph.edges ↔
        (∃ idx : Fin m',
          (p = (es[idx.1]).1 ∧ q = n' + idx.1) ∨
          (p = (es[idx.1]).2 ∧ q = n' + idx.1) ∨
          (p = n' + idx.1 ∧ q = zIdx)) ∨
        (p < n' ∧ q = wIdx) ∨
        (∃ j : ℕ, j < β - 1 ∧ p = rBase + j ∧ q = rBase + j + 1) ∨
        (p = wIdx ∧ q = rBase) := by
    intro p q
    simp only [mvcToSyDS, hβpos, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (((⟨idx, hidx, h⟩ | ⟨i, hi, rfl, rfl⟩) | ⟨j, hj, rfl, rfl⟩) | ⟨rfl, rfl⟩)
      · left; refine ⟨⟨idx, hidx⟩, ?_⟩; rwa [List.getD_eq_getElem _ _ hidx] at h
      · exact Or.inr (Or.inl ⟨hi, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rintro (⟨⟨idx, hidx⟩, h⟩ | ⟨hp, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left; left; left; refine ⟨idx, hidx, ?_⟩; rwa [List.getD_eq_getElem _ _ hidx]
      · left; left; right; exact ⟨p, hp, rfl, rfl⟩
      · left; right; exact ⟨j, hj, rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
  have hmem_edge : ∀ a b : InapproxVertex (connectSimpleGraph G) β,
      ((invF a).1, (invF b).1) ∈ (mvcToSyDS t ⟨G, k⟩).graph.edges ↔ dirRel a b := by
    intro a b
    rw [hedge_iff]
    cases a with
    | x u =>
      cases b with
      | y e =>
        dsimp only [invF, dirRel]
        set idx := (connectEdgeEquiv G).symm e
        have he_eq : connectEdgeEquiv G idx = e := (connectEdgeEquiv G).apply_symm_apply e
        constructor
        · rintro (⟨idx', ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, h2⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩)
          · have hidx' : idx' = idx := Fin.ext (by omega)
            subst hidx'
            rw [← he_eq]
            change u ∈ s(⟨(es[idx.1]).1, _⟩, ⟨(es[idx.1]).2, _⟩)
            rw [Sym2.mem_iff]
            exact Or.inl (Fin.ext h1)
          · have hidx' : idx' = idx := Fin.ext (by omega)
            subst hidx'
            rw [← he_eq]
            change u ∈ s(⟨(es[idx.1]).1, _⟩, ⟨(es[idx.1]).2, _⟩)
            rw [Sym2.mem_iff]
            exact Or.inr (Fin.ext h1)
          · dsimp only [zIdx, n', m'] at *; omega
          · have := idx.2; dsimp only [wIdx, m', es] at *; omega
          · dsimp only [rBase, n'] at *; omega
          · dsimp only [wIdx, n'] at *; omega
        · intro hu
          rw [← he_eq] at hu
          change u ∈ s(⟨(es[idx.1]).1, _⟩, ⟨(es[idx.1]).2, _⟩) at hu
          rw [Sym2.mem_iff] at hu
          left; refine ⟨idx, ?_⟩
          rcases hu with h1 | h2
          · exact Or.inl ⟨congrArg Fin.val h1, rfl⟩
          · exact Or.inr (Or.inl ⟨congrArg Fin.val h2, rfl⟩)
      | w =>
        dsimp only [invF, dirRel]
        exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl ⟨u.2, rfl⟩)⟩
      | x u' =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, h2⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩)
        all_goals dsimp only [wIdx, zIdx, rBase, n'] at *; omega
      | z =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, h2⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩)
        all_goals try (have := idx.2)
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
      | r i =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, h2⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩)
        all_goals dsimp only [wIdx, zIdx, rBase, n'] at *; omega
    | y e =>
      have hidx := ((connectEdgeEquiv G).symm e).2
      cases b with
      | z =>
        dsimp only [invF, dirRel]
        exact ⟨fun _ => trivial,
          fun _ => Or.inl ⟨(connectEdgeEquiv G).symm e, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩
      | x u =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩)
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
      | y e' =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩)
        all_goals try (have := hspec.1 _ (List.getElem_mem idx.2))
        all_goals have := ((connectEdgeEquiv G).symm e').2
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
      | w =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩)
        all_goals try (have := idx.2)
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
      | r i =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩)
        all_goals try (have := idx.2)
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
    | w =>
      cases b with
      | r i =>
        dsimp only [invF, dirRel]
        constructor
        · rintro (⟨idx, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, h2⟩)
          · have := hspec.1 _ (List.getElem_mem idx.2); dsimp only [wIdx, n', es] at *; omega
          · have := hspec.1 _ (List.getElem_mem idx.2); dsimp only [wIdx, n', es] at *; omega
          · have := idx.2; dsimp only [wIdx, m', es] at *; omega
          · dsimp only [wIdx] at *; omega
          · dsimp only [wIdx, rBase] at *; omega
          · omega
        · intro hi0; exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
      | x u =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, h2⟩)
        all_goals dsimp only [wIdx, zIdx, rBase, n'] at *; omega
      | y e =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, h2⟩)
        all_goals try (have := hspec.1 _ (List.getElem_mem idx.2))
        all_goals have := ((connectEdgeEquiv G).symm e).2
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
      | w =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, h2⟩)
        all_goals try (have := idx.2)
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
      | z =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, h2⟩)
        all_goals try (have := idx.2)
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
    | z =>
      cases b
      all_goals
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩)
        all_goals try (have := hspec.1 _ (List.getElem_mem idx.2))
        all_goals try (have := idx.2)
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
    | r i =>
      cases b with
      | r j =>
        dsimp only [invF, dirRel]
        constructor
        · rintro (⟨idx, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨h1, _⟩ | ⟨s, _, h1, h2⟩ | ⟨h1, _⟩)
          · have := hspec.1 _ (List.getElem_mem idx.2); dsimp only [rBase, n', es] at *; omega
          · have := hspec.1 _ (List.getElem_mem idx.2); dsimp only [rBase, n', es] at *; omega
          · have := idx.2; dsimp only [rBase, m', es] at *; omega
          · dsimp only [rBase] at *; omega
          · omega
          · dsimp only [wIdx, rBase] at *; omega
        · intro hij; exact Or.inr (Or.inr (Or.inl ⟨i.1, by omega, rfl, by omega⟩))
      | x u =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, _, _, h2⟩ | ⟨h1, _⟩)
        all_goals dsimp only [wIdx, zIdx, rBase, n'] at *; omega
      | y e =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, _, _, h2⟩ | ⟨h1, _⟩)
        all_goals try (have := hspec.1 _ (List.getElem_mem idx.2))
        all_goals have := ((connectEdgeEquiv G).symm e).2
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
      | w =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨h1, _⟩ | ⟨_, _, _, h2⟩ | ⟨h1, _⟩)
        all_goals try (have := idx.2)
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
      | z =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro (⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨h1, _⟩ | ⟨_, _, _, h2⟩ | ⟨h1, _⟩)
        all_goals try (have := idx.2)
        all_goals dsimp only [wIdx, zIdx, rBase, n', m', es] at *; omega
  have hdir_symm : ∀ a b : InapproxVertex (connectSimpleGraph G) β,
      (dirRel a b ∨ dirRel b a) ↔ (inapproxGraph (connectSimpleGraph G) β).Adj a b := by
    intro a b
    cases a <;> cases b <;> simp [-Subtype.exists, dirRel, inapproxGraph_adj_iff]
  have hne_of_dir : ∀ a b : InapproxVertex (connectSimpleGraph G) β,
      dirRel a b → (invF a).1 ≠ (invF b).1 := by
    intro a b h
    cases a with
    | x _ =>
      cases b with
      | y _ => dsimp only [invF, n']; omega
      | w => dsimp only [invF, wIdx, n']; omega
      | _ => exact False.elim h
    | y e =>
      cases b with
      | z =>
        have := ((connectEdgeEquiv G).symm e).2
        dsimp only [invF, zIdx, m', es] at *; omega
      | _ => exact False.elim h
    | w =>
      cases b with
      | r _ => dsimp only [invF, wIdx, rBase]; omega
      | _ => exact False.elim h
    | z => exact False.elim h
    | r _ =>
      cases b with
      | r _ => dsimp only [dirRel, invF] at h ⊢; omega
      | _ => exact False.elim h
  refine ⟨eqv, ?_, ?_⟩
  · have hdir : ∀ a b : InapproxVertex (connectSimpleGraph G) β,
        (mvcToSyDS t ⟨G, k⟩).graph.toSimpleGraph.Adj (invF a).1 (invF b).1 ↔
          (inapproxGraph (connectSimpleGraph G) β).Adj a b := by
      intro a b
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj, hmem_edge, hmem_edge, ← hdir_symm]
      exact ⟨fun h => h.2,
        fun h => ⟨h.elim (hne_of_dir a b) (fun h' => (hne_of_dir b a h').symm), h⟩⟩
    intro u v
    have hu : invF (eqv u) = u := eqv.left_inv u
    have hv : invF (eqv v) = v := eqv.left_inv v
    have := hdir (eqv u) (eqv v)
    rw [hu, hv] at this
    exact this
  · have hthr : ∀ a : InapproxVertex (connectSimpleGraph G) β,
        (mvcToSyDS t ⟨G, k⟩).threshOf (invF a).1 =
          (inapproxSyDS (connectSimpleGraph G) β (k + 1)).threshold a := by
      have hidxOf : ∀ v < totalN, (List.range totalN).idxOf v = v := fun v hv => by
        have h := List.nodup_range.idxOf_getElem (i := v) (by simpa using hv)
        simpa using h
      intro a
      rw [SyDSInstance.threshOf_eq_colorOf]
      simp only [colorOf, mvcToSyDS]
      have hlt : (invF a).1 < totalN := (hv_mem (invF a).1).1 (invF a).2
      rw [hidxOf (invF a).1 hlt]
      cases a with
      | x u =>
        rw [inapproxSyDS_threshold_x]
        dsimp only [invF]
        have hu : u.1 < n' := u.2
        rw [List.getD_eq_getElem _ _ (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate, List.length_cons, List.length_nil]
              dsimp only [n'] at hu; omega),
          List.getElem_append_left (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate, List.length_cons, List.length_nil]
              dsimp only [n'] at hu; omega),
          List.getElem_append_left (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate]
              dsimp only [n'] at hu; omega),
          List.getElem_append_left (by
              simp only [List.length_map, List.length_range]
              exact hu)]
        simp only [List.getElem_map, List.getElem_range]
        rw [connectSimpleGraph_degree_eq]
      | y e =>
        rw [inapproxSyDS_threshold_y]
        dsimp only [invF]
        have hidx := ((connectEdgeEquiv G).symm e).2
        rw [List.getD_eq_getElem _ _ (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate, List.length_cons, List.length_nil]
              dsimp only [n']; omega),
          List.getElem_append_left (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate, List.length_cons, List.length_nil]
              dsimp only [n']; omega),
          List.getElem_append_left (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate]
              dsimp only [n']; omega),
          List.getElem_append_right (by
              simp only [List.length_map, List.length_range]
              dsimp only [n']; omega)]
        simp
      | w =>
        rw [inapproxSyDS_threshold_w]
        dsimp only [invF]
        rw [List.getD_eq_getElem _ _ (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate, List.length_cons, List.length_nil]
              dsimp only [wIdx, n', m', es]; omega),
          List.getElem_append_left (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate, List.length_cons, List.length_nil]
              dsimp only [wIdx, n', m', es]; omega),
          List.getElem_append_right (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate]
              dsimp only [wIdx, n', m', es]; omega)]
        have hsub : wIdx - (G.distinctVertices.length + 2 + (connectEdges G).length) = 0 := by
          dsimp only [wIdx, n', m', es]; omega
        simp [hsub]
      | z =>
        rw [inapproxSyDS_threshold_z]
        dsimp only [invF]
        rw [List.getD_eq_getElem _ _ (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate, List.length_cons, List.length_nil]
              dsimp only [zIdx, n', m', es]; omega),
          List.getElem_append_left (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate, List.length_cons, List.length_nil]
              dsimp only [zIdx, n', m', es]; omega),
          List.getElem_append_right (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate]
              dsimp only [zIdx, n', m', es]; omega)]
        have hsub : zIdx - (G.distinctVertices.length + 2 + (connectEdges G).length) = 1 := by
          dsimp only [zIdx, n', m', es]; omega
        simp only [List.length_append, List.length_map, List.length_range, List.length_replicate,
          hsub, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [card_connectSimpleGraph_edgeFinset]
      | r i =>
        rw [inapproxSyDS_threshold_r]
        dsimp only [invF]
        rw [List.getD_eq_getElem _ _ (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate, List.length_cons, List.length_nil]
              dsimp only [rBase, n', m', es, β] at *; omega),
          List.getElem_append_right (by
              simp only [List.length_append, List.length_map, List.length_range,
                List.length_replicate, List.length_cons, List.length_nil]
              dsimp only [rBase, n', m', es]; omega)]
        simp
    intro v
    have hv : invF (eqv v) = v := eqv.left_inv v
    have := hthr (eqv v)
    rw [hv] at this
    exact this

/-- Vertex count of `mvcToSyDS t M` equals `mvcAlpha M.graph + mvcBeta t M.graph + 1`. -/
theorem numVertices_mvcToSyDS (t : ℕ) (M : VertexCoverInstance) :
    (mvcToSyDS t M).numVertices = mvcAlpha M.graph + mvcBeta t M.graph + 1 := by
  rw [SyDSInstance.numVertices_eq, Cslib.Complexity.Graph.length_distinctVertices,
    ← Cslib.Complexity.Graph.card_vertexSubtype]
  obtain ⟨e, _, _⟩ := mvcToSyDS_equiv t M
  rw [Fintype.card_congr e, card_inapproxVertex, Fintype.card_fin,
    card_connectSimpleGraph_edgeFinset]
  dsimp only [mvcAlpha, mvcBeta]
  omega

/-- `mvcToSyDS t M` always has a bipartite induced graph. -/
theorem mvcToSyDS_isBipartite (t : ℕ) (M : VertexCoverInstance) :
    (mvcToSyDS t M).graph.induced.IsBipartite := by
  obtain ⟨e, hadj, _⟩ := mvcToSyDS_equiv t M
  exact SimpleGraph.isBipartite_of_equiv e hadj (inapproxGraph_isBipartite _ _)

/-- `mvcAlpha G` is at least `2` for every graph `G`. -/
theorem two_le_mvcAlpha (G : Cslib.Complexity.Graph) : 2 ≤ mvcAlpha G := by
  dsimp only [mvcAlpha]; omega

/-- `mvcBeta t G = (mvcAlpha G) ^ t`. -/
theorem mvcBeta_eq_pow (t : ℕ) (G : Cslib.Complexity.Graph) :
    mvcBeta t G = (mvcAlpha G) ^ t := rfl

/-- `mvcBeta t G ≥ 1` for all `t` and `G`. -/
theorem one_le_mvcBeta (t : ℕ) (G : Cslib.Complexity.Graph) : 1 ≤ mvcBeta t G := by
  rw [mvcBeta_eq_pow]
  exact Nat.one_le_pow _ _ (by have := two_le_mvcAlpha G; omega)

/-- `mvcAlpha G < mvcBeta 3 G` for every graph `G`. -/
theorem mvcAlpha_lt_mvcBeta_three (G : Cslib.Complexity.Graph) :
    mvcAlpha G < mvcBeta 3 G := by
  rw [mvcBeta_eq_pow]
  have hα := two_le_mvcAlpha G
  have : (mvcAlpha G) ^ 1 < (mvcAlpha G) ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
  simpa using this

/-- Vertex-cover fixed point size is bounded above by `mvcAlpha G`. -/
theorem card_connectEdges_add_le_mvcAlpha {G : Cslib.Complexity.Graph} {k : ℕ}
    (hk : k ≤ G.distinctVertices.length) :
    (connectEdges G).length + (k + 1) + 1 ≤ mvcAlpha G := by
  dsimp only [mvcAlpha]; omega

/-! ### Polynomial-Time Computability of `mvcToSyDS` -/

private theorem computableInPolyTime_powConst_unary (t : ℕ) :
    ComputableInPolyTime (fun a : ℕ => a ^ t) encUnary encUnary := by
  induction t with
  | zero => exact ComputableInPolyTime.const 1
  | succ t ih =>
    have heq : (fun a : ℕ => a ^ (t + 1)) = fun a => a ^ t * a := funext fun a => pow_succ a t
    rw [heq]
    exact ComputableInPolyTime.unary_mul.comp (ih.prod ComputableInPolyTime.id')

/-- `connectEdges` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_connectEdges :
    ComputableInPolyTime connectEdges encGraph (encList (encPair encNat encNat)) := by
  unfold connectEdges connectOrigEdges connectHubEdges
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have horig : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          ((List.range G.distinctVertices.length).filter fun j =>
            decide (i < j) &&
              G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).map
            fun j => (i, j))
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (encB := encPair encNat encNat) (by fun_prop) ?_
    have hfilt : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          (List.range p.1.distinctVertices.length).filter fun j =>
            decide (p.2 < j) &&
              p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
        (encPair encGraph encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (encA := encUnary) (by fun_prop) ?_
      have hlt : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
          (encPair (encPair encGraph encUnary) encUnary) encBool := by fun_prop
      have hu : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0)
          (encPair (encPair encGraph encUnary) encUnary) encNat := by fun_prop
      have hv : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0)
          (encPair (encPair encGraph encUnary) encUnary) encNat := by fun_prop
      exact ComputableInPolyTime.bool_and' hlt
        (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp (by fun_prop) hu hv)
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encPair encNat encNat)
      hfilt ?_
    exact (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).prod
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hhub : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).map fun i => (i, G.distinctVertices.length))
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encPair encNat encNat)
      (by fun_prop) ?_
    exact (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).prod
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hpend : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        [(G.distinctVertices.length, G.distinctVertices.length + 1)])
      encGraph (encList (encPair encNat encNat)) := by
    have hp : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph =>
          (G.distinctVertices.length, G.distinctVertices.length + 1))
        encGraph (encPair encNat encNat) :=
      (ComputableInPolyTime.unary_to_binary.comp hn).prod
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add.comp (hn.prod (.const 1))))
    exact ComputableInPolyTime.cons' hp (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' horig hhub) hpend

/-- `mvcAlpha` (in unary) is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mvcAlpha :
    ComputableInPolyTime mvcAlpha encGraph encUnary := by
  unfold mvcAlpha
  fun_prop

/-- `mvcBeta t` (in unary) is computable in polynomial time for any fixed `t : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_mvcBeta (t : ℕ) :
    ComputableInPolyTime (mvcBeta t) encGraph encUnary :=
  (computableInPolyTime_powConst_unary t).comp computableInPolyTime_mvcAlpha

/-- For any fixed `t : ℕ`, `mvcToSyDS t` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mvcToSyDS (t : ℕ) :
    ComputableInPolyTime (mvcToSyDS t) encVertexCoverInstance encSyDS := by
  unfold mvcToSyDS
  have hn : ComputableInPolyTime (fun M : VertexCoverInstance => M.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by fun_prop
  have hn' : ComputableInPolyTime
      (fun M : VertexCoverInstance => M.graph.distinctVertices.length + 2)
      encVertexCoverInstance encUnary :=
    ComputableInPolyTime.unary_add' hn (.const 2)
  have hes : ComputableInPolyTime (fun M : VertexCoverInstance => connectEdges M.graph)
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    computableInPolyTime_connectEdges.comp (by fun_prop)
  have hm' : ComputableInPolyTime (fun M : VertexCoverInstance => (connectEdges M.graph).length)
      encVertexCoverInstance encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hes
  have hβ : ComputableInPolyTime (fun M : VertexCoverInstance => mvcBeta t M.graph)
      encVertexCoverInstance encUnary :=
    (computableInPolyTime_mvcBeta t).comp (by fun_prop)
  have hw : ComputableInPolyTime
      (fun M : VertexCoverInstance =>
        M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length)
      encVertexCoverInstance encUnary :=
    ComputableInPolyTime.unary_add' hn' hm'
  have hz : ComputableInPolyTime
      (fun M : VertexCoverInstance =>
        M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length + 1)
      encVertexCoverInstance encUnary :=
    ComputableInPolyTime.unary_add' hw (.const 1)
  have hrBase : ComputableInPolyTime
      (fun M : VertexCoverInstance =>
        M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length + 2)
      encVertexCoverInstance encUnary :=
    ComputableInPolyTime.unary_add' hw (.const 2)
  have htotal : ComputableInPolyTime
      (fun M : VertexCoverInstance =>
        M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length + 2 +
          mvcBeta t M.graph)
      encVertexCoverInstance encUnary :=
    ComputableInPolyTime.unary_add' hrBase hβ
  have hverts : ComputableInPolyTime
      (fun M : VertexCoverInstance =>
        List.range (M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length + 2 +
          mvcBeta t M.graph))
      encVertexCoverInstance (encList encNat) := by
    have h1 : ComputableInPolyTime
        (fun M : VertexCoverInstance =>
          (List.range (M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length + 2 +
            mvcBeta t M.graph)).map id)
        encVertexCoverInstance (encList encNat) :=
      ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
        (ComputableInPolyTime.range.comp htotal)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    simpa only [List.map_id] using h1
  have he12 : ComputableInPolyTime
      (fun M : VertexCoverInstance =>
        (List.range (connectEdges M.graph).length).flatMap fun idx =>
          let e := (connectEdges M.graph).getD idx (0, 0)
          [(e.1, M.graph.distinctVertices.length + 2 + idx),
            (e.2, M.graph.distinctVertices.length + 2 + idx),
            (M.graph.distinctVertices.length + 2 + idx,
              M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length + 1)])
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (encB := encPair encNat encNat) (ComputableInPolyTime.range.comp hm') ?_
    have heget : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ => (connectEdges p.1.graph).getD p.2 (0, 0))
        (encPair encVertexCoverInstance encUnary) (encPair encNat encNat) :=
      ComputableInPolyTime.listGetDWithInput (hes.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) (0, 0)
    have hye : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ => p.1.graph.distinctVertices.length + 2 + p.2)
        (encPair encVertexCoverInstance encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp
          ((hn'.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
    have hz' : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ =>
          p.1.graph.distinctVertices.length + 2 + (connectEdges p.1.graph).length + 1)
        (encPair encVertexCoverInstance encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hz.comp (ComputableInPolyTime.fst _ _))
    have hp1 := ((ComputableInPolyTime.fst _ _).comp heget).prod hye
    have hp2 := ((ComputableInPolyTime.snd _ _).comp heget).prod hye
    have hp3 := hye.prod hz'
    exact ComputableInPolyTime.cons' hp1
      (ComputableInPolyTime.cons' hp2
        (ComputableInPolyTime.cons' hp3 (ComputableInPolyTime.const [])))
  have he3 : ComputableInPolyTime
      (fun M : VertexCoverInstance =>
        (List.range (M.graph.distinctVertices.length + 2)).map fun i =>
          (i, M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length))
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encPair encNat encNat)
      (ComputableInPolyTime.range.comp hn') ?_
    exact (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod
      (ComputableInPolyTime.unary_to_binary.comp (hw.comp (ComputableInPolyTime.fst _ _)))
  have he4 : ComputableInPolyTime
      (fun M : VertexCoverInstance =>
        (List.range (mvcBeta t M.graph - 1)).map fun j =>
          (M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length + 2 + j,
            M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length + 2 + j + 1))
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encPair encNat encNat)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_sub.comp (hβ.prod (.const 1)))) ?_
    have hl : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ =>
          p.1.graph.distinctVertices.length + 2 + (connectEdges p.1.graph).length + 2 + p.2)
        (encPair encVertexCoverInstance encUnary) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((hrBase.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    exact (ComputableInPolyTime.unary_to_binary.comp hl).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp (hl.prod (.const 1))))
  have he5 : ComputableInPolyTime
      (fun M : VertexCoverInstance =>
        if 0 < mvcBeta t M.graph then
          [(M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length,
            M.graph.distinctVertices.length + 2 + (connectEdges M.graph).length + 2)]
        else [])
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    have hcond : ComputableInPolyTime
        (fun M : VertexCoverInstance => decide (0 < mvcBeta t M.graph))
        encVertexCoverInstance encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hβ)
    have hpair := (ComputableInPolyTime.unary_to_binary.comp hw).prod
      (ComputableInPolyTime.unary_to_binary.comp hrBase)
    exact ComputableInPolyTime.ite_decide hcond
      (ComputableInPolyTime.cons' hpair (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  have hedges := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' he12 he3) he4) he5
  have hxT : ComputableInPolyTime
      (fun M : VertexCoverInstance =>
        (List.range (M.graph.distinctVertices.length + 2)).map fun i =>
          ((connectEdges M.graph).countP fun e => decide (e.1 = i) || decide (e.2 = i)) + 1)
      encVertexCoverInstance (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
      (ComputableInPolyTime.range.comp hn') ?_
    have hcnt : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ =>
          (connectEdges p.1.graph).countP fun e => decide (e.1 = p.2) || decide (e.2 = p.2))
        (encPair encVertexCoverInstance encUnary) encUnary := by
      refine ComputableInPolyTime.countPWithInput (encA := encPair encNat encNat)
        (hes.comp (ComputableInPolyTime.fst _ _)) ?_
      have hi : ComputableInPolyTime
          (fun q : (VertexCoverInstance × ℕ) × (ℕ × ℕ) => q.1.2)
          (encPair (encPair encVertexCoverInstance encUnary) (encPair encNat encNat)) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      exact ComputableInPolyTime.bool_or'
        ((by fun_prop : ComputableInPolyTime _ _ encNat).decide_eq' hi)
        ((by fun_prop : ComputableInPolyTime _ _ encNat).decide_eq' hi)
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp (hcnt.prod (.const 1)))
  have hyT : ComputableInPolyTime
      (fun M : VertexCoverInstance => List.replicate (connectEdges M.graph).length 3)
      encVertexCoverInstance (encList encNat) :=
    ComputableInPolyTime.replicate hm' (.const 3)
  have hrT : ComputableInPolyTime
      (fun M : VertexCoverInstance => List.replicate (mvcBeta t M.graph) 1)
      encVertexCoverInstance (encList encNat) :=
    ComputableInPolyTime.replicate hβ (.const 1)
  have hwzT : ComputableInPolyTime
      (fun M : VertexCoverInstance => [M.k + 2, (connectEdges M.graph).length + 1])
      encVertexCoverInstance (encList encNat) := by
    have hk2 : ComputableInPolyTime (fun M : VertexCoverInstance => M.k + 2)
        encVertexCoverInstance encNat :=
      ComputableInPolyTime.binary_add' (by fun_prop) (.const 2)
    have hm1 : ComputableInPolyTime
        (fun M : VertexCoverInstance => (connectEdges M.graph).length + 1)
        encVertexCoverInstance encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp (hm'.prod (.const 1)))
    exact ComputableInPolyTime.cons' hk2
      (ComputableInPolyTime.cons' hm1 (ComputableInPolyTime.const []))
  have hthresh := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hxT hyT) hwzT) hrT
  exact encSyDS_mk_polyTime (encGraph_mk_polyTime hverts hedges) hthresh

end Papers.arxiv_2301_04090
