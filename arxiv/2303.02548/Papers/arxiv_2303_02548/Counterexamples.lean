module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Dynamic cycles in edge-colored multigraphs", arXiv:2303.02548,
   https://arxiv.org/abs/2303.02548, DOI: https://doi.org/10.1007/s00373-024-02868-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02548.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Counterexamples Without a Loopless Complete Multipartite Color Graph

This module constructs explicit finite multigraph and color-graph counterexamples on `Graph` and
`LoopedGraph` demonstrating the failure of the verbatim statements in the paper when `H` is not a
loopless complete multipartite graph, even when every auxiliary graph `G_u` (`auxGraph G H c u`)
is complete `k_u`-partite (`2 ≤ k_u` or `3 ≤ k_u`) and `G` is loopless, finite, and nonempty.

## Main declarations

* **Counterexample 1 (`ceObs1LoopH`, `ceObs1LoopG`, `ceObs1LoopC`)**: A looped `2`-vertex color
  graph `ceObs1LoopH` (with `0 ~ 1` and self-loop `0 ~ 0`, no loop at `1`) and a `2`-edge banana
  `ceObs1LoopG` whose auxiliary graphs are complete bipartite (`K_2`), where the two parallel edges
  between `0` and `1` lie in distinct parts of `auxGraph ... 0`, yet `E_{0,1}` is not a dynamic
  edge set under the verbatim neighborhood-incomparability definition.
* **Counterexample 2 (`ceH6`, `ceG7`, `ceC7`)**: A loopless `6`-vertex color graph `ceH6` and a
  `7`-vertex complete biparallel multigraph `ceG7` (`[ceG7.Loopless]`) with `auxGraph ... u`
  complete bipartite (`k_u = 2`) for every vertex `u`, `IsDynamicEdgeSet ceG7 ceH6 ceC7 u v` for all
  `u ≠ v`, `dynamicDegree = 6` everywhere, and `dynamicGraph = ⊤` (connected), refuting the
  forward implication of verbatim `Observation 1` as well as the verbatim `k_u ≥ 2` walk/path/
  cycle/Ore/Dirac/Euler statements (every dynamic `H`-cycle has length `≤ 4`, every dynamic
  `H`-path has length `≤ 5`, and no closed dynamic `H`-trail is spanning).
* **Counterexample 3 (`ceH12`, `ceG10`, `ceC10`)**: A loopless `12`-vertex color graph `ceH12` and
  a `10`-vertex complete biparallel multigraph `ceG10` (`[ceG10.Loopless]`) with `auxGraph ... u`
  complete `3`-partite (`k_u = 3`) for every vertex `u` and `dynamicDegree = 9` everywhere
  (`d + d = 18 ≥ 11 = n + 1`, `2 * d ≥ 11`), where every dynamic `H`-cycle has length `≤ 5` and
  every dynamic `H`-path has length `≤ 6`, refuting the verbatim `k_u ≥ 3` Ore, Dirac, and
  path/cycle theorems.
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2303_02548

/-! ### Shared Complete Biparallel Multigraph & Dynamic-Walk Helpers -/

section SharedHelpers

/-- Complete loopless multigraph on `Fin n` with two parallel edges between every pair of distinct
vertices, indexed by ordered pairs `p.1 < p.2` and a lane `Fin 2`. -/
@[expose]
def completeBiparallelGraph (n : ℕ) :
    Graph (Fin n) ({p : Fin n × Fin n // p.1 < p.2} × Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (u = e.1.1.1 ∧ v = e.1.1.2) ∨ (u = e.1.1.2 ∧ v = e.1.1.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨e.1.1.1, e.1.1.2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
theorem vertexSet_completeBiparallelGraph (n : ℕ) :
    V(completeBiparallelGraph n) = Set.univ := rfl

@[simp]
theorem edgeSet_completeBiparallelGraph (n : ℕ) :
    E(completeBiparallelGraph n) = Set.univ := rfl

theorem isLink_completeBiparallelGraph_iff (n : ℕ)
    (e : {p : Fin n × Fin n // p.1 < p.2} × Fin 2) (u v : Fin n) :
    (completeBiparallelGraph n).IsLink e u v ↔
      (u = e.1.1.1 ∧ v = e.1.1.2) ∨ (u = e.1.1.2 ∧ v = e.1.1.1) := Iff.rfl

instance instLooplessCompleteBiparallelGraph (n : ℕ) :
    (completeBiparallelGraph n).Loopless where
  not_isLoopAt e u hu := by
    rw [← Graph.isLink_self_iff, isLink_completeBiparallelGraph_iff] at hu
    rcases hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact absurd (h₁.symm.trans h₂) (ne_of_lt e.1.2)
    · exact absurd (h₁.symm.trans h₂) (ne_of_gt e.1.2)

/-- Ordered vertex-pair key associated with distinct vertices `u ≠ v : Fin n`. -/
@[expose]
def biparallelPair {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    {p : Fin n × Fin n // p.1 < p.2} :=
  if h : u < v then ⟨(u, v), h⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp h) huv.symm⟩

theorem isLink_biparallelPair {n : ℕ} {u v : Fin n} (huv : u ≠ v) (b : Fin 2) :
    (completeBiparallelGraph n).IsLink (biparallelPair huv, b) u v := by
  by_cases h : u < v <;> simp [biparallelPair, h, isLink_completeBiparallelGraph_iff]

theorem inc_biparallelPair_left {n : ℕ} {u v : Fin n} (huv : u ≠ v) (b : Fin 2) :
    (completeBiparallelGraph n).Inc (biparallelPair huv, b) u :=
  ⟨v, isLink_biparallelPair huv b⟩

private lemma dynamicWalk_support_getElem_length {V E : Type*} {G : Graph V E} :
    ∀ {u v : V} (W : DynamicWalk G u v),
      W.support[W.length]'(by rw [W.length_support]; omega) = v
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ rest => by simpa using dynamicWalk_support_getElem_length rest

private lemma dynamicWalk_tail_support_perm_dropLast {V E : Type*} {G : Graph V E} {u : V}
    (W : DynamicWalk G u u) : W.support.tail.Perm W.support.dropLast := by
  cases W with
  | nil => rfl
  | cons _ _ _ rest =>
    rw [DynamicWalk.support_cons, List.tail_cons,
      List.dropLast_cons_of_ne_nil rest.support_ne_nil]
    have hget : rest.support.getLast rest.support_ne_nil = u := by
      have hlen : rest.support.length = rest.length + 1 := rest.length_support
      rw [List.getLast_eq_getElem]
      have hidx : rest.support.length - 1 = rest.length := by omega
      simp only [hidx]
      exact dynamicWalk_support_getElem_length rest
    have heq : rest.support.dropLast ++ [u] = rest.support := by
      simpa only [hget] using List.dropLast_append_getLast rest.support_ne_nil
    exact (List.Perm.of_eq heq.symm).trans List.perm_append_comm

private lemma dynamicWalk_mem_support_dropLast_of_not_nil {V E : Type*} {G : Graph V E}
    {u : V} (W : DynamicWalk G u u) (hne : ¬ W.Nil) {x : V} (hx : x ∈ W.support) :
    x ∈ W.support.dropLast := by
  rw [← (dynamicWalk_tail_support_perm_dropLast W).mem_iff]
  cases W with
  | nil => exact (hne .nil).elim
  | cons _ _ _ rest =>
    rw [DynamicWalk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx_rest
    · simp only [DynamicWalk.support_cons, List.tail_cons]
      exact rest.end_mem_support
    · simpa using hx_rest

private lemma dynamicWalk_firstEdge_isLink {V E : Type*} {G : Graph V E} {u v : V}
    (W : DynamicWalk G u v) (hlen : 1 ≤ W.length) :
    ∃ e ∈ W.firstEdge?,
      G.IsLink e.1 u (W.support[1]'(by rw [W.length_support]; omega)) := by
  cases W with
  | nil => simp at hlen
  | cons es hne hlink rest =>
    refine ⟨⟨es.head hne, (hlink _ (List.head_mem hne)).edge_mem⟩, ?_, ?_⟩
    · rw [DynamicWalk.firstEdge?_cons_eq]; rfl
    · cases rest <;> simpa using hlink _ (List.head_mem hne)

private lemma dynamicWalk_lastEdge_isLink {V E : Type*} {G : Graph V E} :
    ∀ {u v : V} (W : DynamicWalk G u v) (hlen : 1 ≤ W.length),
      ∃ e ∈ W.lastEdge?,
        G.IsLink e.1 (W.support[W.length - 1]'(by rw [W.length_support]; omega)) v
  | _, _, .nil, hlen => by simp at hlen
  | _, v, .cons es hne hlink .nil, _ => by
    refine ⟨⟨es.getLast hne, (hlink _ (List.getLast_mem hne)).edge_mem⟩, ?_,
      hlink _ (List.getLast_mem hne)⟩
    rw [DynamicWalk.lastEdge?_cons_nil]
    rfl
  | u, v, .cons es hne hlink (.cons es' hne' hlink' rest'), _ => by
    have hrest_ne : ¬ (DynamicWalk.cons es' hne' hlink' rest').Nil :=
      DynamicWalk.not_nil_cons _ _ _ _
    have hrest_len : 1 ≤ (DynamicWalk.cons es' hne' hlink' rest').length := by simp
    obtain ⟨e, he, hlink_e⟩ :=
      dynamicWalk_lastEdge_isLink (DynamicWalk.cons es' hne' hlink' rest') hrest_len
    refine ⟨e, ?_, ?_⟩
    · rwa [DynamicWalk.lastEdge?_cons_of_not_nil hne hlink hrest_ne]
    · have hlen_eq :
          (DynamicWalk.cons es hne hlink (DynamicWalk.cons es' hne' hlink' rest')).length - 1 =
            (DynamicWalk.cons es' hne' hlink' rest').length - 1 + 1 := by
        simp
      simpa [hlen_eq] using hlink_e

private lemma isDynamicHWalk_step_pair {V E C : Type*} {G : Graph V E}
    {H : LoopedGraph C} {c : E(G) → C} :
    ∀ {u v : V} (W : DynamicWalk G u v), W.IsDynamicHWalk H c →
      ∀ (i : ℕ) (hi : i + 2 < W.support.length),
        ∃ e₁ e₂ : E(G),
          G.IsLink e₁.1 (W.support[i]'(by omega)) (W.support[i + 1]'(by omega)) ∧
          G.IsLink e₂.1 (W.support[i + 1]'(by omega)) (W.support[i + 2]'hi) ∧
          H.Adj (c e₁) (c e₂)
  | _, _, .nil, _, i, hi => by simp at hi
  | u, _, .cons es₁ hne₁ hlink₁ rest, hW, 0, hi => by
    rw [DynamicWalk.isDynamicHWalk_cons] at hW
    cases rest with
    | nil => simp at hi
    | cons es₂ hne₂ hlink₂ rest' =>
      let e₁ : E(G) := ⟨es₁.getLast hne₁, (hlink₁ _ (List.getLast_mem hne₁)).edge_mem⟩
      let e₂ : E(G) := ⟨es₂.head hne₂, (hlink₂ _ (List.head_mem hne₂)).edge_mem⟩
      have he₂ : e₂ ∈ (DynamicWalk.cons es₂ hne₂ hlink₂ rest').firstEdge? := by
        rw [DynamicWalk.firstEdge?_cons_eq]; rfl
      refine ⟨e₁, e₂, ?_, ?_, hW.2 e₂ he₂⟩
      · simpa using hlink₁ _ (List.getLast_mem hne₁)
      · cases rest' <;> simpa using hlink₂ _ (List.head_mem hne₂)
  | _, _, .cons es₁ hne₁ hlink₁ rest, hW, i + 1, hi => by
    rw [DynamicWalk.isDynamicHWalk_cons] at hW
    have hi' : i + 2 < rest.support.length := by simpa using hi
    simpa using isDynamicHWalk_step_pair rest hW.1 i hi'

private lemma isClosedDynamicHWalk_wrap_pair {V E C : Type*} {G : Graph V E}
    {H : LoopedGraph C} {c : E(G) → C} {u : V}
    (W : DynamicWalk G u u) (hW : W.IsClosedDynamicHWalk H c) (hlen : 2 ≤ W.length) :
    ∃ e_last e_first : E(G),
      G.IsLink e_last.1 (W.support[W.length - 1]'(by rw [W.length_support]; omega)) u ∧
      G.IsLink e_first.1 u (W.support[1]'(by rw [W.length_support]; omega)) ∧
      H.Adj (c e_last) (c e_first) := by
  rw [DynamicWalk.isClosedDynamicHWalk_def] at hW
  obtain ⟨e_last, he_last, hlink_last⟩ := dynamicWalk_lastEdge_isLink W (by omega)
  obtain ⟨e_first, he_first, hlink_first⟩ := dynamicWalk_firstEdge_isLink W (by omega)
  exact ⟨e_last, e_first, hlink_last, hlink_first, hW.2.2 e_last he_last e_first he_first⟩

private lemma isClosedDynamicHWalk_cyclic_pair {V E C : Type*} {G : Graph V E}
    {H : LoopedGraph C} {c : E(G) → C} {u : V}
    (W : DynamicWalk G u u) (hW : W.IsClosedDynamicHWalk H c) (hlen : 2 ≤ W.length) :
    ∀ i : Fin W.length,
      have : NeZero W.length := ⟨by omega⟩
      ∃ e₁ e₂ : E(G),
        G.IsLink e₁.1 (W.support[i.1]'(by rw [W.length_support]; exact Nat.lt_succ_of_lt i.isLt))
          (W.support[(i + 1).1]'(by
            rw [W.length_support]; exact Nat.lt_succ_of_lt (Fin.isLt _))) ∧
        G.IsLink e₂.1
          (W.support[(i + 1).1]'(by
            rw [W.length_support]; exact Nat.lt_succ_of_lt (Fin.isLt _)))
          (W.support[(i + 2).1]'(by
            rw [W.length_support]; exact Nat.lt_succ_of_lt (Fin.isLt _))) ∧
        H.Adj (c e₁) (c e₂) := by
  have : NeZero W.length := ⟨by omega⟩
  have hwalk : W.IsDynamicHWalk H c :=
    ((DynamicWalk.isClosedDynamicHWalk_def H c W).mp hW).2.1
  intro i
  have hsuplen : W.support.length = W.length + 1 := W.length_support
  have hlast_eq : W.support[W.length]'(by omega) = u := dynamicWalk_support_getElem_length W
  have hzero_eq : W.support[0]'(by omega) = u := by cases W <;> rfl
  have hk1 : 1 < W.length := by omega
  by_cases hi2 : i.1 + 2 < W.length
  · have h1 : (i + 1).1 = i.1 + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt (by omega : i.1 + 1 < W.length)]
    have h2 : (i + 2).1 = i.1 + 2 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt hi2]
    obtain ⟨e₁, e₂, h₁, h₂, hadj⟩ := isDynamicHWalk_step_pair W hwalk i.1 (by omega)
    refine ⟨e₁, e₂, ?_, ?_, hadj⟩ <;> simp only [h1, h2] <;> assumption
  · by_cases hi1 : i.1 + 2 = W.length
    · have h1 : (i + 1).1 = i.1 + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt (by omega : i.1 + 1 < W.length)]
      have h2 : (i + 2).1 = 0 := by
        simp [Fin.val_add, hi1]
      obtain ⟨e₁, e₂, h₁, h₂, hadj⟩ := isDynamicHWalk_step_pair W hwalk i.1 (by omega)
      refine ⟨e₁, e₂, ?_, ?_, hadj⟩
      · simpa only [h1] using h₁
      · simpa only [h1, h2, hzero_eq, ← hlast_eq, ← hi1] using h₂
    · have hik : i.1 = W.length - 1 := by omega
      have h1 : (i + 1).1 = 0 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt hk1, hik, Nat.sub_add_cancel (by omega : 1 ≤ W.length)]
      have h2 : (i + 2).1 = 1 := by
        by_cases hlen2 : W.length = 2
        · have hik1 : i.1 = 1 := by omega
          simp [Fin.val_add, hik1, hlen2]
        · have hlt2 : 2 < W.length := by omega
          rw [Fin.val_add, hik]
          change (W.length - 1 + 2 % W.length) % W.length = 1
          rw [Nat.mod_eq_of_lt hlt2]
          have heq : W.length - 1 + 2 = W.length + 1 := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hk1]
      obtain ⟨el, ef, hl, hf, hadj⟩ := isClosedDynamicHWalk_wrap_pair W hW hlen
      refine ⟨el, ef, ?_, ?_, hadj⟩
      · simpa only [hik, h1, hzero_eq] using hl
      · simpa only [h1, h2, hzero_eq] using hf

/-- Sequence selecting the first edge of each parallel-edge block in a `DynamicWalk`. -/
private def dynamicWalkStepEdges {V E : Type*} {G : Graph V E} :
    ∀ {u v : V}, DynamicWalk G u v → List E
  | _, _, .nil => []
  | _, _, .cons es hne _ rest => es.head hne :: dynamicWalkStepEdges rest

private lemma dynamicWalkStepEdges_length {V E : Type*} {G : Graph V E} :
    ∀ {u v : V} (W : DynamicWalk G u v), (dynamicWalkStepEdges W).length = W.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ rest => by
    simp [dynamicWalkStepEdges, dynamicWalkStepEdges_length rest]

private lemma dynamicWalkStepEdges_sublist_edges {V E : Type*} {G : Graph V E} :
    ∀ {u v : V} (W : DynamicWalk G u v), List.Sublist (dynamicWalkStepEdges W) W.edges
  | _, _, .nil => List.Sublist.refl []
  | _, _, .cons es hne _ rest => by
    rw [dynamicWalkStepEdges, DynamicWalk.edges_cons]
    have hhead : List.Sublist [es.head hne] es := List.singleton_sublist.mpr (List.head_mem hne)
    simpa only [List.singleton_append] using hhead.append (dynamicWalkStepEdges_sublist_edges rest)

private lemma dynamicWalkStepEdges_isLink {V E : Type*} {G : Graph V E} :
    ∀ {u v : V} (W : DynamicWalk G u v) (i : ℕ) (hi : i < W.length),
      G.IsLink ((dynamicWalkStepEdges W)[i]'(by rw [dynamicWalkStepEdges_length]; exact hi))
        (W.support[i]'(by rw [W.length_support]; omega))
        (W.support[i + 1]'(by rw [W.length_support]; omega))
  | _, _, .nil, _, hi => by simp at hi
  | u, _, .cons es hne hlink rest, 0, _ => by
    cases rest <;> simpa [dynamicWalkStepEdges] using hlink _ (List.head_mem hne)
  | _, _, .cons es hne hlink rest, i + 1, hi => by
    simpa [dynamicWalkStepEdges] using dynamicWalkStepEdges_isLink rest i (by simpa using hi)

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma fin_two_eq_one_add_one {k : ℕ} [NeZero k] : (2 : Fin k) = 1 + 1 := by
  apply Fin.ext
  simp [Fin.val_add]

end SharedHelpers

/-! ### Counterexample 1: Looped `H` Refuting Verbatim Observation 1 (`⇐`) -/

section Counterexample1

/-- Two-vertex looped graph with `0 ~ 1` and a self-loop at `0` (`0 ~ 0`), but no loop at `1`. -/
@[expose]
def ceObs1LoopH : LoopedGraph (Fin 2) where
  Adj x y := ¬ (x = 1 ∧ y = 1)
  symm := ⟨fun _ _ h ⟨hy, hx⟩ ↦ h ⟨hx, hy⟩⟩

@[simp]
theorem ceObs1LoopH_adj_iff (x y : Fin 2) :
    ceObs1LoopH.Adj x y ↔ ¬ (x = 1 ∧ y = 1) := Iff.rfl

theorem ceObs1LoopH_adj_00 : ceObs1LoopH.Adj 0 0 := by simp

theorem ceObs1LoopH_adj_01 : ceObs1LoopH.Adj 0 1 := by simp

theorem ceObs1LoopH_not_adj_11 : ¬ ceObs1LoopH.Adj 1 1 := by simp

/-- Banana multigraph on `Fin 2` with two parallel edges `0, 1` both linking `0` and `1`. -/
@[expose]
def ceObs1LoopG : Graph (Fin 2) (Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink _ u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink _ := ⟨fun _ ↦ ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

instance instLooplessCeObs1LoopG : ceObs1LoopG.Loopless where
  not_isLoopAt e u hu := by
    rw [← Graph.isLink_self_iff] at hu
    rcases hu with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> exact absurd (h0.symm.trans h1) (by decide)

theorem ceObs1LoopG_vertexSet_nonempty : V(ceObs1LoopG).Nonempty := ⟨0, Set.mem_univ 0⟩

/-- Edge coloring of `ceObs1LoopG` mapping edge `0 ↦ 0` and edge `1 ↦ 1`. -/
@[expose]
def ceObs1LoopC : E(ceObs1LoopG) → Fin 2 := fun e ↦ e.1

/-- First parallel edge of `ceObs1LoopG` (color `0`). -/
@[expose]
def ceObs1LoopE0 : E(ceObs1LoopG) := ⟨0, Set.mem_univ _⟩

/-- Second parallel edge of `ceObs1LoopG` (color `1`). -/
@[expose]
def ceObs1LoopE1 : E(ceObs1LoopG) := ⟨1, Set.mem_univ _⟩

theorem ceObs1LoopE0_isLink : ceObs1LoopG.IsLink ceObs1LoopE0.1 0 1 := Or.inl ⟨rfl, rfl⟩

theorem ceObs1LoopE1_isLink : ceObs1LoopG.IsLink ceObs1LoopE1.1 0 1 := Or.inl ⟨rfl, rfl⟩

@[simp]
theorem ceObs1LoopC_e0 : ceObs1LoopC ceObs1LoopE0 = 0 := rfl

@[simp]
theorem ceObs1LoopC_e1 : ceObs1LoopC ceObs1LoopE1 = 1 := rfl

/-- For every vertex `u : Fin 2`, the auxiliary graph `auxGraph ceObs1LoopG ... u` is complete
bipartite (`K_2`). -/
theorem ceObs1Loop_auxGraph_isCompleteKPartite (u : Fin 2) :
    IsCompleteKPartite (auxGraph ceObs1LoopG ceObs1LoopH ceObs1LoopC u) 2 := by
  rw [isCompleteKPartite_def]
  refine ⟨fun a ↦ ceObs1LoopC a.1, fun i ↦ ?_, fun a b ↦ ?_⟩
  · have hinc : ceObs1LoopG.Inc i u := by
      fin_cases u
      · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    exact ⟨⟨⟨i, Set.mem_univ _⟩, hinc⟩, rfl⟩
  · rw [auxGraph_adj, ceObs1LoopH_adj_iff]
    constructor
    · rintro ⟨hne, -⟩ heq
      exact hne (Subtype.ext (Subtype.ext heq))
    · intro hne
      refine ⟨fun h ↦ hne (congrArg (fun x ↦ ceObs1LoopC x.1) h), ?_⟩
      rintro ⟨ha, hb⟩
      exact hne (ha.trans hb.symm)

/-- Under every complete `2`-partition of `auxGraph ... 0`, the two parallel edges `ceObs1LoopE0`
and `ceObs1LoopE1` lie in distinct parts. -/
theorem ceObs1Loop_edges_in_different_parts
    (P : {e : E(ceObs1LoopG) // ceObs1LoopG.Inc e.1 0} → Fin 2)
    (hP : ∀ a b, (auxGraph ceObs1LoopG ceObs1LoopH ceObs1LoopC 0).Adj a b ↔ P a ≠ P b) :
    P ⟨ceObs1LoopE0, ceObs1LoopE0_isLink.inc_left⟩ ≠
      P ⟨ceObs1LoopE1, ceObs1LoopE1_isLink.inc_left⟩ := by
  rw [← hP, auxGraph_adj, ceObs1LoopH_adj_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact absurd (congrArg (fun x ↦ x.1.1) h) (by decide)
  · simp [ceObs1LoopC_e0]

/-- When the color graph `H` has a self-loop, `E_{0,1}` fails to be a dynamic edge set even
though `ceObs1LoopE0` and `ceObs1LoopE1` lie in different parts of the complete bipartite auxiliary
graph `auxGraph ... 0`. -/
theorem ceObs1Loop_not_isDynamicEdgeSet :
    ¬ IsDynamicEdgeSet ceObs1LoopG ceObs1LoopH ceObs1LoopC 0 1 := by
  rw [isDynamicEdgeSet_def]
  rintro ⟨e, f, -, -, hne, hn1, hn2⟩
  have hsub : loopedNeighborSet ceObs1LoopH 1 ⊆ loopedNeighborSet ceObs1LoopH 0 := by
    intro y hy
    rw [mem_loopedNeighborSet, ceObs1LoopH_adj_iff] at hy ⊢
    rintro ⟨h0, -⟩
    exact absurd h0 (by decide)
  rcases fin_two_cases e.1 with he0 | he1 <;>
    rcases fin_two_cases f.1 with hf0 | hf1
  · exact hne (by simp [ceObs1LoopC, he0, hf0])
  · exact hn2 (by simpa [ceObs1LoopC, he0, hf1] using hsub)
  · exact hn1 (by simpa [ceObs1LoopC, he1, hf0] using hsub)
  · exact hne (by simp [ceObs1LoopC, he1, hf1])

end Counterexample1

/-! ### Counterexample 2: Loopless `H` Refuting Verbatim Observation 1 (`⇒`) and `k_u ≥ 2` -/

section Counterexample2

/-- Decidable adjacency function for `ceH6` (`{0-2, 1-3, 0-4, 1-4, 2-4, 0-5, 1-5, 3-5}`). -/
@[expose] def ceH6Adj (x y : Fin 6) : Bool :=
  (x == 0 && (y == 2 || y == 4 || y == 5)) ||
  (x == 1 && (y == 3 || y == 4 || y == 5)) ||
  (x == 2 && (y == 0 || y == 4)) ||
  (x == 3 && (y == 1 || y == 5)) ||
  (x == 4 && (y == 0 || y == 1 || y == 2)) ||
  (x == 5 && (y == 0 || y == 1 || y == 3))

/-- Loopless `6`-vertex color graph with symmetric edges `{0-2, 1-3, 0-4, 1-4, 2-4, 0-5, 1-5,
3-5}`: `{0, 1}` and `{4, 5}` form a `K_{2,2}` core whose pairs have incomparable neighborhoods
via degree-2 vertices `2` and `3`. -/
@[expose] def ceH6 : LoopedGraph (Fin 6) where
  Adj x y := ceH6Adj x y = true
  symm := ⟨fun x y h ↦ by revert x y h; decide⟩

instance instDecidableRelCeH6Adj : DecidableRel ceH6.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (ceH6Adj x y = true))

theorem ceH6_loopSet_eq_empty : ceH6.loopSet = ∅ := by
  ext x
  rw [LoopedGraph.mem_loopSet, mem_empty_iff_false, iff_false]
  fin_cases x <;> decide

/-- `7`-vertex complete biparallel multigraph (`A = {0..4}`, `B = {5, 6}`). -/
abbrev ceG7 : Graph (Fin 7) ({p : Fin 7 × Fin 7 // p.1 < p.2} × Fin 2) :=
  completeBiparallelGraph 7

theorem ceG7_vertexSet_nonempty : V(ceG7).Nonempty := ⟨0, Set.mem_univ 0⟩

/-- Partition predicate `x < 5` separating `A = {0..4}` (`true`) from `B = {5, 6}` (`false`). -/
@[expose] def side7 (x : Fin 7) : Bool := decide (x.val < 5)

/-- `ceH6`-coloring of `ceG7`: intra-side (`S`) edges receive `{0, 1}` and cross (`X`) edges
receive `{4, 5}`. -/
@[expose] def ceC7 : E(ceG7) → Fin 6 := fun e ↦
  if side7 e.1.1.1.1 = side7 e.1.1.1.2 then
    if e.1.2 = 0 then 0 else 1
  else
    if e.1.2 = 0 then 4 else 5

private lemma ceC7_of_isLink_same {e : E(ceG7)} {u v : Fin 7} (h : ceG7.IsLink e.1 u v)
    (hs : side7 u = side7 v) : ceC7 e = 0 ∨ ceC7 e = 1 := by
  rw [isLink_completeBiparallelGraph_iff] at h
  have hs' : side7 e.1.1.1.1 = side7 e.1.1.1.2 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs
    · exact hs.symm
  simp only [ceC7, hs', ↓reduceIte]
  rcases fin_two_cases e.1.2 with h0 | h0 <;> simp [h0]

private lemma ceC7_of_isLink_diff {e : E(ceG7)} {u v : Fin 7} (h : ceG7.IsLink e.1 u v)
    (hs : side7 u ≠ side7 v) : ceC7 e = 4 ∨ ceC7 e = 5 := by
  rw [isLink_completeBiparallelGraph_iff] at h
  have hs' : side7 e.1.1.1.1 ≠ side7 e.1.1.1.2 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs
    · exact hs.symm
  simp only [ceC7, hs', ↓reduceIte]
  rcases fin_two_cases e.1.2 with h0 | h0 <;> simp [h0]

private lemma ceC7_mem_range (e : E(ceG7)) :
    ceC7 e = 0 ∨ ceC7 e = 1 ∨ ceC7 e = 4 ∨ ceC7 e = 5 := by
  by_cases hs : side7 e.1.1.1.1 = side7 e.1.1.1.2
  · simp only [ceC7, hs, ↓reduceIte]
    rcases fin_two_cases e.1.2 with h0 | h0 <;> simp [h0]
  · simp only [ceC7, hs, ↓reduceIte]
    rcases fin_two_cases e.1.2 with h0 | h0 <;> simp [h0]

private lemma ceH6_adj_iff_part7 {a b : Fin 6}
    (ha : a = 0 ∨ a = 1 ∨ a = 4 ∨ a = 5)
    (hb : b = 0 ∨ b = 1 ∨ b = 4 ∨ b = 5) :
    ceH6.Adj a b ↔
      (if a = 0 ∨ a = 1 then (0 : Fin 2) else 1) ≠
        (if b = 0 ∨ b = 1 then 0 else 1) := by
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> decide

/-- Every auxiliary graph `auxGraph ceG7 ceH6 ceC7 u` is complete bipartite (`k_u = 2`). -/
theorem ceG7_auxGraph_isCompleteKPartite (u : Fin 7) :
    IsCompleteKPartite (auxGraph ceG7 ceH6 ceC7 u) 2 := by
  rw [isCompleteKPartite_def]
  let P : {e : E(ceG7) // ceG7.Inc e.1 u} → Fin 2 := fun a ↦
    if ceC7 a.1 = 0 ∨ ceC7 a.1 = 1 then 0 else 1
  refine ⟨P, fun i ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases i
    · let v : Fin 7 := if side7 u then (if u = 0 then 1 else 0) else (if u = 5 then 6 else 5)
      have huv : u ≠ v := by fin_cases u <;> decide
      let e0 : E(ceG7) := ⟨(biparallelPair huv, 0), Set.mem_univ _⟩
      refine ⟨⟨e0, inc_biparallelPair_left huv 0⟩, ?_⟩
      have hs : side7 u = side7 v := by fin_cases u <;> rfl
      rcases ceC7_of_isLink_same (e := e0) (isLink_biparallelPair huv 0) hs with h0 | h0 <;>
        simp [P, h0]
    · let v : Fin 7 := if side7 u then 5 else 0
      have huv : u ≠ v := by fin_cases u <;> decide
      let e0 : E(ceG7) := ⟨(biparallelPair huv, 0), Set.mem_univ _⟩
      refine ⟨⟨e0, inc_biparallelPair_left huv 0⟩, ?_⟩
      have hs : side7 u ≠ side7 v := by fin_cases u <;> decide
      rcases ceC7_of_isLink_diff (e := e0) (isLink_biparallelPair huv 0) hs with h4 | h4 <;>
        simp [P, h4]
  · rw [auxGraph_adj, ceH6_adj_iff_part7 (ceC7_mem_range a.1) (ceC7_mem_range b.1)]
    exact ⟨fun h ↦ h.2, fun hne ↦ ⟨fun heq ↦ hne (congrArg P heq), hne⟩⟩

/-- Every pair of distinct vertices in `ceG7` forms a dynamic edge set under `(ceH6, ceC7)`. -/
theorem ceG7_isDynamicEdgeSet (u v : Fin 7) (huv : u ≠ v) :
    IsDynamicEdgeSet ceG7 ceH6 ceC7 u v := by
  rw [isDynamicEdgeSet_def]
  let e0 : E(ceG7) := ⟨(biparallelPair huv, 0), Set.mem_univ _⟩
  let e1 : E(ceG7) := ⟨(biparallelPair huv, 1), Set.mem_univ _⟩
  have he0 : ceG7.IsLink e0.1 u v := isLink_biparallelPair huv 0
  have he1 : ceG7.IsLink e1.1 u v := isLink_biparallelPair huv 1
  have hcol0 : ceC7 e0 = if side7 u = side7 v then 0 else 4 := by
    by_cases hlt : u < v <;> simp [e0, ceC7, biparallelPair, hlt, eq_comm]
  have hcol1 : ceC7 e1 = if side7 u = side7 v then 1 else 5 := by
    by_cases hlt : u < v <;> simp [e1, ceC7, biparallelPair, hlt, eq_comm]
  refine ⟨e0, e1, he0, he1, ?_⟩
  by_cases hs : side7 u = side7 v <;> simp only [hcol0, hcol1, hs, ↓reduceIte]
  · have h20 : (2 : Fin 6) ∈ loopedNeighborSet ceH6 0 := by rw [mem_loopedNeighborSet]; decide
    have h21 : (2 : Fin 6) ∉ loopedNeighborSet ceH6 1 := by rw [mem_loopedNeighborSet]; decide
    have h31 : (3 : Fin 6) ∈ loopedNeighborSet ceH6 1 := by rw [mem_loopedNeighborSet]; decide
    have h30 : (3 : Fin 6) ∉ loopedNeighborSet ceH6 0 := by rw [mem_loopedNeighborSet]; decide
    exact ⟨fun heq ↦ h21 (heq ▸ h20), fun hsub ↦ h21 (hsub h20), fun hsub ↦ h30 (hsub h31)⟩
  · have h24 : (2 : Fin 6) ∈ loopedNeighborSet ceH6 4 := by rw [mem_loopedNeighborSet]; decide
    have h25 : (2 : Fin 6) ∉ loopedNeighborSet ceH6 5 := by rw [mem_loopedNeighborSet]; decide
    have h35 : (3 : Fin 6) ∈ loopedNeighborSet ceH6 5 := by rw [mem_loopedNeighborSet]; decide
    have h34 : (3 : Fin 6) ∉ loopedNeighborSet ceH6 4 := by rw [mem_loopedNeighborSet]; decide
    exact ⟨fun heq ↦ h25 (heq ▸ h24), fun hsub ↦ h25 (hsub h24), fun hsub ↦ h34 (hsub h35)⟩

/-- Every vertex of `ceG7` has dynamic degree `6`. -/
theorem ceG7_dynamicDegree (u : Fin 7) :
    dynamicDegree ceG7 ceH6 ceC7 u = 6 := by
  rw [dynamicDegree_def]
  have heq : dynamicNeighbors ceG7 ceH6 ceC7 u =
      ((Finset.univ.erase u : Finset (Fin 7)) : Set (Fin 7)) := by
    ext v
    rw [mem_dynamicNeighbors, Finset.mem_coe, Finset.mem_erase, and_iff_left (Finset.mem_univ v)]
    constructor
    · intro h hvu
      subst hvu
      exact isDynamicEdgeSet_not_self ceH6 ceC7 v h
    · intro hne
      exact ceG7_isDynamicEdgeSet u v hne.symm
  rw [heq, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    Fintype.card_fin]

/-- The dynamic graph of `(ceG7, ceH6, ceC7)` is the complete graph `K_7`. -/
theorem ceG7_dynamicGraph_eq_top : dynamicGraph ceG7 ceH6 ceC7 = ⊤ := by
  ext u v
  rw [dynamicGraph_adj, SimpleGraph.top_adj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ceG7_isDynamicEdgeSet u.1 v.1 (Subtype.coe_ne_coe.mpr h)⟩⟩

/-- The dynamic graph of `(ceG7, ceH6, ceC7)` is connected. -/
theorem ceG7_dynamicGraph_connected : (dynamicGraph ceG7 ceH6 ceC7).Connected := by
  rw [ceG7_dynamicGraph_eq_top]
  have : Nonempty V(ceG7) := ⟨⟨0, Set.mem_univ 0⟩⟩
  exact SimpleGraph.connected_top

/-- When `H` is loopless but not complete multipartite, `E_{0,1}` is a dynamic edge set, yet under
every `2`-partition `P` of `auxGraph ceG7 ceH6 ceC7 0`, every two edges in `E_{0,1}` lie in the
same part. -/
theorem ceG7_refutes_obs1_mp :
    IsDynamicEdgeSet ceG7 ceH6 ceC7 0 1 ∧
      ∀ (P : {e : E(ceG7) // ceG7.Inc e.1 0} → Fin 2),
        (Function.Surjective P ∧
          ∀ a b, (auxGraph ceG7 ceH6 ceC7 0).Adj a b ↔ P a ≠ P b) →
        ∀ (e f : E(ceG7)) (he : ceG7.IsLink e.1 0 1) (hf : ceG7.IsLink f.1 0 1),
          P ⟨e, he.inc_left⟩ = P ⟨f, hf.inc_left⟩ := by
  refine ⟨ceG7_isDynamicEdgeSet 0 1 (by decide), fun P ⟨_, hP⟩ e f he hf ↦ ?_⟩
  by_contra hne
  have hadj : (auxGraph ceG7 ceH6 ceC7 0).Adj ⟨e, he.inc_left⟩ ⟨f, hf.inc_left⟩ :=
    (hP _ _).mpr hne
  rw [auxGraph_adj] at hadj
  have hs01 : side7 0 = side7 1 := rfl
  rcases ceC7_of_isLink_same he hs01 with ha | ha <;>
    rcases ceC7_of_isLink_same hf hs01 with hb | hb <;>
    exact absurd hadj.2 (by rw [ha, hb]; decide)

/-- Witness path `(0, 1, 2)` in `dynamicGraph ceG7 ceH6 ceC7`, refuting the walk and path
realization claims when paired with `ceG7_not_exists_isHWalk_012`. -/
@[expose] def ceG7DynPath012 :
    (dynamicGraph ceG7 ceH6 ceC7).Walk ⟨0, Set.mem_univ 0⟩ ⟨2, Set.mem_univ 2⟩ :=
  .cons (v := ⟨1, Set.mem_univ 1⟩)
    ((dynamicGraph_adj ceG7 ceH6 ceC7 _ _).mpr
      ⟨by decide, ceG7_isDynamicEdgeSet 0 1 (by decide)⟩)
    (.cons (v := ⟨2, Set.mem_univ 2⟩)
      ((dynamicGraph_adj ceG7 ceH6 ceC7 _ _).mpr
        ⟨by decide, ceG7_isDynamicEdgeSet 1 2 (by decide)⟩)
      .nil)

theorem ceG7_dynPath012_isPath : ceG7DynPath012.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  decide

theorem ceG7_dynPath012_support :
    ceG7DynPath012.support =
      [⟨0, Set.mem_univ 0⟩, ⟨1, Set.mem_univ 1⟩, ⟨2, Set.mem_univ 2⟩] := rfl

private lemma ceH6_adj_ceC7_iff (e₁ e₂ : E(ceG7))
    {u w z : Fin 7} (h₁ : ceG7.IsLink e₁.1 u w) (h₂ : ceG7.IsLink e₂.1 w z)
    (hadj : ceH6.Adj (ceC7 e₁) (ceC7 e₂)) :
    side7 u ≠ side7 z := by
  by_cases hs₁ : side7 u = side7 w <;> by_cases hs₂ : side7 w = side7 z
  · rcases ceC7_of_isLink_same h₁ hs₁ with h1 | h1 <;>
      rcases ceC7_of_isLink_same h₂ hs₂ with h2 | h2 <;>
      exact absurd hadj (by rw [h1, h2]; decide)
  · exact fun heq ↦ hs₂ (hs₁.symm.trans heq)
  · exact fun heq ↦ hs₁ (heq.trans hs₂.symm)
  · rcases ceC7_of_isLink_diff h₁ hs₁ with h1 | h1 <;>
      rcases ceC7_of_isLink_diff h₂ hs₂ with h2 | h2 <;>
      exact absurd hadj (by rw [h1, h2]; decide)

/-- **Refutation of the verbatim walk/path realization proposition and corollary**: although `(0, 1,
2)` is a path in `dynamicGraph ceG7 ceH6 ceC7`, no `H`-walk (nor even any dynamic `H`-walk) in
`ceG7` has vertex support `[0, 1, 2]`. -/
theorem ceG7_not_exists_isHWalk_012 :
    (¬ ∃ p : ceG7.Walk 0 2, p.support = [0, 1, 2] ∧ isHWalk p ceH6 ceC7) ∧
      (¬ ∃ W : DynamicWalk ceG7 0 2,
        W.support = [0, 1, 2] ∧ W.IsDynamicHWalk ceH6 ceC7) := by
  have hdyn : ¬ ∃ W : DynamicWalk ceG7 0 2,
      W.support = [0, 1, 2] ∧ W.IsDynamicHWalk ceH6 ceC7 := by
    rintro ⟨W, hsupp, hW⟩
    have hi : 0 + 2 < W.support.length := by rw [hsupp]; decide
    obtain ⟨e₁, e₂, h₁, h₂, hadj⟩ := isDynamicHWalk_step_pair W hW 0 hi
    simp only [hsupp, List.getElem_cons_zero, List.getElem_cons_succ] at h₁ h₂
    exact ceH6_adj_ceC7_iff e₁ e₂ h₁ h₂ hadj rfl
  refine ⟨fun ⟨p, hsupp, hp⟩ ↦ hdyn ⟨DynamicWalk.ofWalk p, ?_, ?_⟩, hdyn⟩
  · rw [DynamicWalk.support_ofWalk]; exact hsupp
  · exact (isDynamicHWalk_ofWalk_iff p ceH6 ceC7).mpr hp

private lemma side7_false_eq_five_or_six {x : Fin 7} (hx : side7 x = false) :
    x = 5 ∨ x = 6 := by
  fin_cases x <;> simp_all [side7]

private lemma bool_three_cycle_absurd {a b c : Bool}
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) : False := by
  revert a b c h1 h2 h3; decide

private lemma bool_five_cycle_absurd {a b c d e : Bool}
    (h1 : a ≠ c) (h2 : c ≠ e) (h3 : b ≠ d) (h4 : d ≠ a) (h5 : e ≠ b) : False := by
  revert a b c d e h1 h2 h3 h4 h5; decide

private lemma bool_beq_ne_step {a b c : Bool} (hac : a ≠ c) : (a == b) ≠ (b == c) := by
  revert a b c hac; decide

private lemma ceG7_three_distinct_pairs_absurd {f : ℕ → Fin 7}
    (hinj : ∀ {i j}, i < 7 → j < 7 → f i = f j → i = j)
    (h1 : side7 (f 0) ≠ side7 (f 2))
    (h2 : side7 (f 1) ≠ side7 (f 3))
    (h3 : side7 (f 4) ≠ side7 (f 6)) : False := by
  let p1 := if side7 (f 0) = false then 0 else 2
  let p2 := if side7 (f 1) = false then 1 else 3
  let p3 := if side7 (f 4) = false then 4 else 6
  have hp1_lt : p1 < 7 := by dsimp [p1]; split_ifs <;> omega
  have hp2_lt : p2 < 7 := by dsimp [p2]; split_ifs <;> omega
  have hp3_lt : p3 < 7 := by dsimp [p3]; split_ifs <;> omega
  have hpick : ∀ {a b : ℕ}, side7 (f a) ≠ side7 (f b) →
      side7 (f (if side7 (f a) = false then a else b)) = false := by
    intro a b hab
    split_ifs with h
    · exact h
    · cases hb : side7 (f b)
      · rfl
      · exact absurd ((Bool.eq_true_of_not_eq_false h).trans hb.symm) hab
  have hp1_val := side7_false_eq_five_or_six (hpick h1)
  have hp2_val := side7_false_eq_five_or_six (hpick h2)
  have hp3_val := side7_false_eq_five_or_six (hpick h3)
  have h12 : f p1 ≠ f p2 := fun h ↦ by
    have := hinj hp1_lt hp2_lt h; dsimp [p1, p2] at this; split_ifs at this <;> omega
  have h13 : f p1 ≠ f p3 := fun h ↦ by
    have := hinj hp1_lt hp3_lt h; dsimp [p1, p3] at this; split_ifs at this <;> omega
  have h23 : f p2 ≠ f p3 := fun h ↦ by
    have := hinj hp2_lt hp3_lt h; dsimp [p2, p3] at this; split_ifs at this <;> omega
  dsimp [p1, p2, p3] at h12 h13 h23
  rcases hp1_val with ha | ha <;> rcases hp2_val with hb | hb <;> rcases hp3_val with hc | hc <;>
    first
    | exact absurd (ha.trans hb.symm) h12
    | exact absurd (ha.trans hc.symm) h13
    | exact absurd (hb.trans hc.symm) h23

private lemma ceG7_side7_ne_step {u v : Fin 7} (W : DynamicWalk ceG7 u v)
    (hW : W.IsDynamicHWalk ceH6 ceC7) (i : ℕ) (hi : i + 2 < W.support.length) :
    side7 (W.support[i]'(by omega)) ≠ side7 (W.support[i + 2]'hi) := by
  obtain ⟨e₁, e₂, h₁, h₂, hadj⟩ := isDynamicHWalk_step_pair W hW i hi
  exact ceH6_adj_ceC7_iff e₁ e₂ h₁ h₂ hadj

/-- Every dynamic `H`-cycle in `(ceG7, ceH6, ceC7)` has length at most `4`. -/
theorem ceG7_isDynamicHCycle_length_le_four {u : Fin 7} (W : DynamicWalk ceG7 u u)
    (hW : W.IsDynamicHCycle ceH6 ceC7) : W.length ≤ 4 := by
  rw [DynamicWalk.isDynamicHCycle_def] at hW
  rcases hW with ⟨hclosed, _, htail⟩
  have hwalk : W.IsDynamicHWalk ceH6 ceC7 :=
    ((DynamicWalk.isClosedDynamicHWalk_def _ _ _).mp hclosed).2.1
  by_contra hgt
  have hge5 : 5 ≤ W.length := by omega
  have hlen : W.support.length = W.length + 1 := W.length_support
  have htail_len : W.support.tail.length = W.length := by cases W <;> simp
  have htail_get : ∀ j (hj : j < W.length),
      W.support.tail[j]'(by omega) = W.support[j + 1]'(by omega) := by
    intro j hj; cases W with | nil => simp at hj | cons => rfl
  have hzero : W.support[0]'(by omega) = u := by cases W <;> rfl
  have hlast : W.support[W.length]'(by omega) = u := dynamicWalk_support_getElem_length W
  by_cases h5 : W.length = 5
  · have h02 := ceG7_side7_ne_step W hwalk 0 (by omega)
    have h24 := ceG7_side7_ne_step W hwalk 2 (by omega)
    have h13 := ceG7_side7_ne_step W hwalk 1 (by omega)
    have h35 := ceG7_side7_ne_step W hwalk 3 (by omega)
    obtain ⟨el, ef, hl, hf, hadj⟩ := isClosedDynamicHWalk_wrap_pair W hclosed (by omega)
    have h41 : side7 (W.support[4]'(by omega)) ≠ side7 (W.support[1]'(by omega)) := by
      have hl' : ceG7.IsLink el.1 (W.support[4]'(by omega)) u := by simpa [h5] using hl
      exact ceH6_adj_ceC7_iff el ef hl' hf hadj
    have h50 : W.support[5]'(by omega) = W.support[0]'(by omega) := by
      simpa [h5] using hlast.trans hzero.symm
    rw [h50] at h35
    exact bool_five_cycle_absurd h02 h24 h13 h35 h41
  · by_cases h6 : W.length = 6
    · have h02 := ceG7_side7_ne_step W hwalk 0 (by omega)
      have h24 := ceG7_side7_ne_step W hwalk 2 (by omega)
      have h46 := ceG7_side7_ne_step W hwalk 4 (by omega)
      have h60 : W.support[6]'(by omega) = W.support[0]'(by omega) := by
        simpa [h6] using hlast.trans hzero.symm
      rw [h60] at h46
      exact bool_three_cycle_absurd h02 h24 h46
    · have hge7 : 7 ≤ W.length := by omega
      let f : ℕ → Fin 7 := fun i ↦ if hi : i < W.length then W.support.tail[i]'(by omega) else 0
      have hf_eq : ∀ i (hi : i < 7), f i = W.support[i + 1]'(by omega) := by
        intro i hi
        have hiW : i < W.length := by omega
        simp only [f, hiW, ↓reduceDIte]
        exact htail_get i hiW
      refine ceG7_three_distinct_pairs_absurd (f := f) (fun {i j} hi hj heq ↦ ?_) ?_ ?_ ?_
      · have hiW : i < W.length := by omega
        have hjW : j < W.length := by omega
        simp only [f, hiW, hjW, ↓reduceDIte] at heq
        exact (List.Nodup.getElem_inj_iff htail).mp heq
      · simpa only [hf_eq 0 (by omega), hf_eq 2 (by omega)] using
          ceG7_side7_ne_step W hwalk 1 (by omega)
      · simpa only [hf_eq 1 (by omega), hf_eq 3 (by omega)] using
          ceG7_side7_ne_step W hwalk 2 (by omega)
      · simpa only [hf_eq 4 (by omega), hf_eq 6 (by omega)] using
          ceG7_side7_ne_step W hwalk 5 (by omega)

/-- **Refutation of the verbatim `k_u ≥ 2` dynamic cycle, Ore(a), and Dirac theorems**:
no dynamic `H`-cycle in `(ceG7, ceH6, ceC7)` has length `≥ 7` or spans all `7` vertices, even
though `δ_{dym}(u) = 6` everywhere and `dynamicGraph = ⊤`. -/
theorem ceG7_not_exists_spanning_dynamicHCycle :
    (¬ ∃ (u : Fin 7) (W : DynamicWalk ceG7 u u),
      W.IsDynamicHCycle ceH6 ceC7 ∧ 7 ≤ W.length) ∧
    (¬ ∃ (u : Fin 7) (W : DynamicWalk ceG7 u u),
      W.IsDynamicHCycle ceH6 ceC7 ∧ W.IsSpanning) := by
  have h7 : ¬ ∃ (u : Fin 7) (W : DynamicWalk ceG7 u u),
      W.IsDynamicHCycle ceH6 ceC7 ∧ 7 ≤ W.length := by
    rintro ⟨u, W, hW, hlen⟩
    have := ceG7_isDynamicHCycle_length_le_four W hW
    omega
  refine ⟨h7, fun ⟨u, W, hW, hspan⟩ ↦ h7 ⟨u, W, hW, ?_⟩⟩
  rw [DynamicWalk.isSpanning_def] at hspan
  have hsub : (Finset.univ : Finset (Fin 7)) ⊆ W.support.tail.toFinset := by
    intro x _
    rw [List.mem_toFinset]
    have hx : x ∈ W.support := hspan x (Set.mem_univ x)
    have hne : ¬ W.Nil := fun hnil ↦
      ((DynamicWalk.isClosedDynamicHWalk_def _ _ _).mp
        ((DynamicWalk.isDynamicHCycle_def _ _ _).mp hW).1).1 hnil.eq_nil
    rw [(dynamicWalk_tail_support_perm_dropLast W).mem_iff]
    exact dynamicWalk_mem_support_dropLast_of_not_nil W hne hx
  have hcard : 7 ≤ W.support.tail.toFinset.card := by
    simpa using Finset.card_le_card hsub
  have hlen_tail : W.support.tail.length = W.length := by cases W <;> simp
  exact hcard.trans (W.support.tail.toFinset_card_le.trans (le_of_eq hlen_tail))

/-- **Refutation of the verbatim dynamic Euler theorem**: `(dynamicGraph ceG7 ceH6 ceC7)` is
connected and `dynamicDegree u = 2 * 3` for all `u`, yet no closed dynamic `H`-trail is spanning. -/
theorem ceG7_not_exists_spanning_dynamicHTrail :
    ¬ ∃ (u : Fin 7) (W : DynamicWalk ceG7 u u),
      W.IsClosedDynamicHWalk ceH6 ceC7 ∧ W.IsDynamicHTrail ceH6 ceC7 ∧ W.IsSpanning := by
  rintro ⟨u, W, hclosed, htrail, hspan⟩
  rw [DynamicWalk.isDynamicHTrail_def] at htrail
  rw [DynamicWalk.isSpanning_def] at hspan
  have hne : ¬ W.Nil := fun hnil ↦
    ((DynamicWalk.isClosedDynamicHWalk_def _ _ _).mp hclosed).1 hnil.eq_nil
  have hge7 : 7 ≤ W.length := by
    have hsub : (Finset.univ : Finset (Fin 7)) ⊆ W.support.dropLast.toFinset := by
      intro x _
      rw [List.mem_toFinset]
      exact dynamicWalk_mem_support_dropLast_of_not_nil W hne (hspan x (Set.mem_univ x))
    have hcard : 7 ≤ W.support.dropLast.toFinset.card := by
      simpa using Finset.card_le_card hsub
    have hlen_dl : W.support.dropLast.length = W.length := by
      rw [List.length_dropLast, W.length_support]; omega
    exact hcard.trans (W.support.dropLast.toFinset_card_le.trans (le_of_eq hlen_dl))
  let k := W.length
  have : NeZero k := ⟨by omega⟩
  let x : Fin k → Fin 7 := fun i ↦ W.support[i.1]'(by have := W.length_support; omega)
  let y : Fin k → Fin 7 := fun i ↦ x (i + 1)
  let e : Fin k → {p : Fin 7 × Fin 7 // p.1 < p.2} × Fin 2 := fun i ↦
    (dynamicWalkStepEdges W)[i.1]'(by rw [dynamicWalkStepEdges_length]; exact i.2)
  have he_inj : Function.Injective e := by
    intro i j hij
    have hnodup : (dynamicWalkStepEdges W).Nodup :=
      (dynamicWalkStepEdges_sublist_edges W).nodup htrail.1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  have hlink : ∀ i : Fin k, ceG7.IsLink (e i) (x i) (y i) := by
    intro i
    have hstep := dynamicWalkStepEdges_isLink W i.1 i.2
    have hk1 : 1 < k := by omega
    by_cases hi : i.1 + 1 < k
    · have h1 : (i + 1).1 = i.1 + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hi]
      simpa [y, x, e, h1] using hstep
    · have hik : i.1 + 1 = k := by omega
      have h1 : (i + 1).1 = 0 := by simp [Fin.val_add, Nat.mod_eq_of_lt hk1, hik]
      have hlast : W.support[i.1 + 1]'(by have := W.length_support; omega) =
          W.support[0]'(by have := W.length_support; omega) := by
        have hget : W.support[k]'(by have := W.length_support; omega) = u :=
          dynamicWalk_support_getElem_length W
        have h0 : W.support[0]'(by have := W.length_support; omega) = u := by cases W <;> rfl
        simp only [hik, hget, h0]
      simpa [y, x, e, h1, ← hlast] using hstep
  have halt : ∀ i : Fin k,
      (side7 (x i) == side7 (y i)) ≠ (side7 (x (i + 1)) == side7 (y (i + 1))) := by
    intro i
    obtain ⟨e₁, e₂, h₁, h₂, hadj⟩ := isClosedDynamicHWalk_cyclic_pair W hclosed (by omega) i
    have hne_side : side7 (x i) ≠ side7 (x (i + 2)) :=
      ceH6_adj_ceC7_iff e₁ e₂ h₁ h₂ hadj
    change (side7 (x i) == side7 (x (i + 1))) ≠ (side7 (x (i + 1)) == side7 (x (i + 1 + 1)))
    rw [add_assoc, ← fin_two_eq_one_add_one]
    exact bool_beq_ne_step hne_side
  let S_A : Finset (Fin k) := Finset.univ.filter fun i ↦ side7 (x i) = true
  let S_B : Finset (Fin k) := Finset.univ.filter fun j ↦
    side7 (x j) = false ∧ side7 (y j) = false
  have hSB_le : S_B.card ≤ 2 := by
    let g : Fin k → Fin 2 := fun j ↦ (e j).2
    have hg_inj : ∀ j₁ ∈ S_B, ∀ j₂ ∈ S_B, g j₁ = g j₂ → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ hgeq
      rw [Finset.mem_filter] at hj₁ hj₂
      have hpair : ∀ j, side7 (x j) = false → side7 (y j) = false →
          (e j).1.1 = (5, 6) := by
        intro j hxj hyj
        have hne_xy : x j ≠ y j := (hlink j).ne
        have hxj' := side7_false_eq_five_or_six hxj
        have hyj' := side7_false_eq_five_or_six hyj
        have hlk := (isLink_completeBiparallelGraph_iff 7 (e j) (x j) (y j)).mp (hlink j)
        have hlt : (e j).1.1.1 < (e j).1.1.2 := (e j).1.2
        rcases hxj' with hx5 | hx6 <;> rcases hyj' with hy5 | hy6
        · exact absurd (hx5.trans hy5.symm) hne_xy
        · rw [hx5, hy6] at hlk
          rcases hlk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext h1.symm h2.symm
          · rw [← h1, ← h2] at hlt; exact absurd hlt (by decide)
        · rw [hx6, hy5] at hlk
          rcases hlk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2] at hlt; exact absurd hlt (by decide)
          · exact Prod.ext h2.symm h1.symm
        · exact absurd (hx6.trans hy6.symm) hne_xy
      have hp1 := hpair j₁ hj₁.2.1 hj₁.2.2
      have hp2 := hpair j₂ hj₂.2.1 hj₂.2.2
      exact he_inj (Prod.ext (Subtype.ext (hp1.trans hp2.symm)) hgeq)
    calc S_B.card ≤ (Finset.univ : Finset (Fin 2)).card :=
          Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hg_inj
      _ = 2 := by simp
  have hSA_sub : S_A ⊆ S_B.biUnion (fun j ↦ {j - 1, j + 2}) := by
    intro i hi
    have hxi : side7 (x i) = true := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_biUnion]
    have hbool_t : ∀ {b : Bool}, false ≠ b → b = true := fun {b} hb ↦ by
      cases b with | false => exact absurd rfl hb | true => rfl
    have hbool_f : ∀ {b : Bool}, true ≠ b → b = false := fun {b} hb ↦ by
      cases b with | false => rfl | true => exact absurd rfl hb
    by_cases hyi : side7 (y i) = false
    · refine ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi, ?_⟩, ?_⟩
      · have halt_i := halt i
        have hxy_f : (side7 (x i) == side7 (y i)) = false := by simp [hxi, hyi]
        rw [hxy_f] at halt_i
        have hnext := hbool_t halt_i
        rw [hyi] at hnext
        cases h : side7 (y (i + 1)) <;> simp_all
      · exact Finset.mem_insert.mpr (Or.inl (by abel))
    · have hyi_t : side7 (y i) = true := Bool.eq_true_of_not_eq_false hyi
      have halt_1 := halt (i - 1)
      have h1_y : y (i - 1) = x i := by simp [y, sub_add_cancel]
      have hxy_t : (side7 (x i) == side7 (y i)) = true := by simp [hxi, hyi_t]
      rw [sub_add_cancel i 1, hxy_t] at halt_1
      have hprev := hbool_f halt_1.symm
      rw [h1_y, hxi] at hprev
      have hxm1 : side7 (x (i - 1)) = false := by cases h : side7 (x (i - 1)) <;> simp_all
      have halt_2 := halt (i - 2)
      have hij2 : (i - 2 + 1 : Fin k) = i - 1 := by
        rw [fin_two_eq_one_add_one, sub_add_eq_sub_sub, sub_add_cancel]
      have h2_y : y (i - 2) = x (i - 1) := by dsimp [y]; rw [hij2]
      rw [hij2] at halt_2
      have hprev_y : (side7 (x (i - 1)) == side7 (y (i - 1))) = false := by
        simp [h1_y, hxi, hxm1]
      rw [hprev_y] at halt_2
      have h2t := hbool_t halt_2.symm
      have hym2 : side7 (y (i - 2)) = false := by rw [h2_y, hxm1]
      rw [hym2] at h2t
      have hxm2 : side7 (x (i - 2)) = false := by cases h : side7 (x (i - 2)) <;> simp_all
      refine ⟨i - 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxm2, hym2⟩, ?_⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by abel)))
  have hSA_le : S_A.card ≤ 4 := by
    calc S_A.card ≤ (S_B.biUnion (fun j ↦ {j - 1, j + 2})).card := Finset.card_le_card hSA_sub
      _ ≤ ∑ j ∈ S_B, ({j - 1, j + 2} : Finset (Fin k)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ S_B, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
      _ = 2 * S_B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * 2 := Nat.mul_le_mul_left 2 hSB_le
      _ = 4 := rfl
  have hA_sub : (Finset.univ.filter fun a : Fin 7 ↦ side7 a = true) ⊆ S_A.image x := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have ha_supp : a ∈ W.support.dropLast :=
      dynamicWalk_mem_support_dropLast_of_not_nil W hne (hspan a (Set.mem_univ a))
    rw [List.mem_iff_getElem] at ha_supp
    obtain ⟨m, hm, hget⟩ := ha_supp
    have hmlt : m < k := by
      have hdl : W.support.dropLast.length = k := by
        rw [List.length_dropLast, W.length_support]; omega
      omega
    have hx_eq : x ⟨m, hmlt⟩ = a := by rw [← hget, List.getElem_dropLast]
    rw [Finset.mem_image]
    exact ⟨⟨m, hmlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_eq ▸ ha.2⟩, hx_eq⟩
  have hA_card : (Finset.univ.filter fun a : Fin 7 ↦ side7 a = true).card = 5 := by decide
  have hge5 : 5 ≤ S_A.card := by
    calc 5 = (Finset.univ.filter fun a : Fin 7 ↦ side7 a = true).card := hA_card.symm
      _ ≤ (S_A.image x).card := Finset.card_le_card hA_sub
      _ ≤ S_A.card := Finset.card_image_le
  omega

/-- Every dynamic `H`-path in `(ceG7, ceH6, ceC7)` has length at most `5`. -/
theorem ceG7_isDynamicHPath_length_le_five {u v : Fin 7} (W : DynamicWalk ceG7 u v)
    (hW : W.IsDynamicHPath ceH6 ceC7) : W.length ≤ 5 := by
  rw [DynamicWalk.isDynamicHPath_def] at hW
  rcases hW with ⟨hnodup, _, hwalk⟩
  by_contra hgt
  have hge6 : 6 ≤ W.length := by omega
  have hlen : W.support.length = W.length + 1 := W.length_support
  let f : ℕ → Fin 7 := fun i ↦ if hi : i < W.support.length then W.support[i] else 0
  have hf_eq : ∀ i (hi : i < 7), f i = W.support[i]'(by omega) := by
    intro i hi
    have hiW : i < W.support.length := by omega
    simp only [f, hiW, ↓reduceDIte]
  refine ceG7_three_distinct_pairs_absurd (f := f) (fun {i j} hi hj heq ↦ ?_) ?_ ?_ ?_
  · have hiW : i < W.support.length := by omega
    have hjW : j < W.support.length := by omega
    simp only [f, hiW, hjW, ↓reduceDIte] at heq
    exact (List.Nodup.getElem_inj_iff hnodup).mp heq
  · simpa only [hf_eq 0 (by omega), hf_eq 2 (by omega)] using
      ceG7_side7_ne_step W hwalk 0 (by omega)
  · simpa only [hf_eq 1 (by omega), hf_eq 3 (by omega)] using
      ceG7_side7_ne_step W hwalk 1 (by omega)
  · simpa only [hf_eq 4 (by omega), hf_eq 6 (by omega)] using
      ceG7_side7_ne_step W hwalk 4 (by omega)

/-- **Refutation of the verbatim `k_u ≥ 2` Hamiltonian path and Hamiltonian-connected path
theorems**: no `H`-path (nor even any dynamic `H`-path) in `(ceG7, ceH6, ceC7)` spans all `7`
vertices. -/
theorem ceG7_not_exists_spanning_isHPath :
    (¬ ∃ (u v : Fin 7) (W : DynamicWalk ceG7 u v),
      W.IsDynamicHPath ceH6 ceC7 ∧ W.IsSpanning) ∧
    (¬ ∃ (u v : Fin 7) (p : ceG7.Walk u v),
      isHPath p ceH6 ceC7 ∧ ∀ x : Fin 7, x ∈ p.support) := by
  have hdyn : ¬ ∃ (u v : Fin 7) (W : DynamicWalk ceG7 u v),
      W.IsDynamicHPath ceH6 ceC7 ∧ W.IsSpanning := by
    rintro ⟨u, v, W, hW, hspan⟩
    rw [DynamicWalk.isSpanning_def] at hspan
    have hsub : (Finset.univ : Finset (Fin 7)) ⊆ W.support.toFinset := by
      intro x _; rw [List.mem_toFinset]; exact hspan x (Set.mem_univ x)
    have hcard1 : 7 ≤ W.support.toFinset.card := by simpa using Finset.card_le_card hsub
    have hcard : 7 ≤ W.support.length := hcard1.trans W.support.toFinset_card_le
    have hlen_le := ceG7_isDynamicHPath_length_le_five W hW
    have := W.length_support
    omega
  refine ⟨hdyn, fun ⟨u, v, p, hp, hspan⟩ ↦ hdyn ⟨u, v, DynamicWalk.ofWalk p, ?_, ?_⟩⟩
  · exact (isHPath_to_dynamic hp).1
  · rw [DynamicWalk.isSpanning_def]
    intro x _
    simpa using hspan x

end Counterexample2

/-! ### Counterexample 3: Loopless `H` Refuting Verbatim `k_u ≥ 3` Section 3 Statements -/

section Counterexample3

/-- Decidable adjacency predicate for `ceH12`. -/
@[expose] def ceH12Adj (x y : Fin 12) : Bool :=
  (x.val < 6 && y.val < 6 && x.val / 2 != y.val / 2) ||
  (x.val < 6 && y.val == x.val + 6) ||
  (y.val < 6 && x.val == y.val + 6)

/-- Loopless `12`-vertex color graph consisting of a complete `3`-partite core `{0,1} ⊔ {2,3}
⊔ {4,5}` together with six private degree-1 leaves `{0~6, 1~7, 2~8, 3~9, 4~10, 5~11}` making
every pair `(2i, 2i+1)` have incomparable neighborhoods. -/
@[expose] def ceH12 : LoopedGraph (Fin 12) where
  Adj x y := ceH12Adj x y = true
  symm := ⟨fun x y h ↦ by
    simp only [ceH12Adj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq, beq_iff_eq] at h ⊢
    rcases h with (⟨⟨hx, hy⟩, hdiv⟩ | ⟨hx, hy⟩) | ⟨hy, hx⟩
    · exact Or.inl (Or.inl ⟨⟨hy, hx⟩, Ne.symm hdiv⟩)
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inl (Or.inr ⟨hy, hx⟩)⟩

instance instDecidableRelCeH12Adj : DecidableRel ceH12.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (ceH12Adj x y = true))

theorem ceH12_loopSet_eq_empty : ceH12.loopSet = ∅ := by
  ext x
  rw [LoopedGraph.mem_loopSet, mem_empty_iff_false, iff_false]
  fin_cases x <;> decide

/-- `10`-vertex complete biparallel multigraph (`A = {0..6}`, `B = {7, 8, 9}`). -/
abbrev ceG10 : Graph (Fin 10) ({p : Fin 10 × Fin 10 // p.1 < p.2} × Fin 2) :=
  completeBiparallelGraph 10

theorem ceG10_vertexSet_nonempty : V(ceG10).Nonempty := ⟨0, Set.mem_univ 0⟩

/-- Part assignment (`Fin 3`) for pairs of vertices in `ceG10`: `0` on `A × A`, `A × {9}`, and
`{7, 8}`; `1` on `A × {7}` and `{8, 9}`; `2` on `A × {8}` and `{7, 9}`. -/
@[expose] def cePart10 (x y : Fin 10) : Fin 3 :=
  if x.val < 7 ∧ y.val < 7 then 0
  else if (x.val < 7 ∧ y = 7) ∨ (y.val < 7 ∧ x = 7) then 1
  else if (x.val < 7 ∧ y = 8) ∨ (y.val < 7 ∧ x = 8) then 2
  else if (x.val < 7 ∧ y = 9) ∨ (y.val < 7 ∧ x = 9) then 0
  else if (x = 7 ∧ y = 8) ∨ (x = 8 ∧ y = 7) then 0
  else if (x = 7 ∧ y = 9) ∨ (x = 9 ∧ y = 7) then 2
  else 1

private lemma fin10_ge_seven (x : Fin 10) (hx : ¬ x.val < 7) :
    x = 7 ∨ x = 8 ∨ x = 9 := by
  fin_cases x <;> simp_all

theorem cePart10_symm (x y : Fin 10) : cePart10 x y = cePart10 y x := by
  by_cases hx : x.val < 7 <;> by_cases hy : y.val < 7
  · simp [cePart10, hx, hy]
  · rcases fin10_ge_seven y hy with rfl | rfl | rfl <;> simp [cePart10, hx]
  · rcases fin10_ge_seven x hx with rfl | rfl | rfl <;> simp [cePart10, hy]
  · rcases fin10_ge_seven x hx with rfl | rfl | rfl <;>
      rcases fin10_ge_seven y hy with rfl | rfl | rfl <;> decide

/-- `ceH12`-coloring of `ceG10`: edges of part `i : Fin 3` receive colors `2*i` and `2*i + 1`. -/
@[expose] def ceC10 : E(ceG10) → Fin 12 := fun e ↦
  ⟨2 * (cePart10 e.1.1.1.1 e.1.1.1.2).val + e.1.2.val, by
    have h1 : (cePart10 e.1.1.1.1 e.1.1.1.2).val < 3 := Fin.isLt _
    have h2 : e.1.2.val < 2 := Fin.isLt _
    omega⟩

private lemma ceC10_val_lt_six (e : E(ceG10)) : (ceC10 e).val < 6 := by
  simp only [ceC10]
  have h1 : (cePart10 e.1.1.1.1 e.1.1.1.2).val < 3 := Fin.isLt _
  have h2 : e.1.2.val < 2 := Fin.isLt _
  omega

private lemma ceC10_div_two_eq_cePart10 {e : E(ceG10)} {u v : Fin 10}
    (h : ceG10.IsLink e.1 u v) :
    (ceC10 e).val / 2 = (cePart10 u v).val := by
  rw [isLink_completeBiparallelGraph_iff] at h
  have hp : cePart10 e.1.1.1.1 e.1.1.1.2 = cePart10 u v := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact cePart10_symm _ _
  simp only [ceC10, hp]
  have h2 : e.1.2.val < 2 := Fin.isLt _
  omega

private lemma ceG10_pick_partner (u : Fin 10) (i : Fin 3) :
    ∃ v : Fin 10, u ≠ v ∧ cePart10 u v = i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  by_cases hu : u.val < 7
  · rcases hi with rfl | rfl | rfl
    · refine ⟨if u = 0 then 1 else 0, ?_, ?_⟩ <;> split_ifs <;> simp_all [cePart10]
    · exact ⟨7, fun h ↦ by simp [h] at hu, by simp [cePart10, hu]⟩
    · exact ⟨8, fun h ↦ by simp [h] at hu, by simp [cePart10, hu]⟩
  · rcases fin10_ge_seven u hu with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨9, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨9, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩

/-- Every auxiliary graph `auxGraph ceG10 ceH12 ceC10 u` is complete `3`-partite (`k_u = 3`). -/
theorem ceG10_auxGraph_isCompleteKPartite (u : Fin 10) :
    IsCompleteKPartite (auxGraph ceG10 ceH12 ceC10 u) 3 := by
  rw [isCompleteKPartite_def]
  let P : {e : E(ceG10) // ceG10.Inc e.1 u} → Fin 3 := fun a ↦
    ⟨(ceC10 a.1).val / 2, by have := ceC10_val_lt_six a.1; omega⟩
  refine ⟨P, fun i ↦ ?_, fun a b ↦ ?_⟩
  · obtain ⟨v, huv, hp⟩ := ceG10_pick_partner u i
    let e0 : E(ceG10) := ⟨(biparallelPair huv, 0), Set.mem_univ _⟩
    refine ⟨⟨e0, inc_biparallelPair_left huv 0⟩, Fin.ext ?_⟩
    change (ceC10 e0).val / 2 = i.val
    rw [ceC10_div_two_eq_cePart10 (e := e0) (isLink_biparallelPair huv 0), hp]
  · rw [auxGraph_adj]
    have ha6 := ceC10_val_lt_six a.1
    have hb6 := ceC10_val_lt_six b.1
    have hadj_iff : ceH12.Adj (ceC10 a.1) (ceC10 b.1) ↔ P a ≠ P b := by
      change ceH12Adj (ceC10 a.1) (ceC10 b.1) = true ↔ P a ≠ P b
      simp only [ceH12Adj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        bne_iff_ne, ne_eq, beq_iff_eq, P, Fin.ext_iff]
      constructor
      · rintro ((⟨⟨_, _⟩, hdiv⟩ | ⟨_, heq⟩) | ⟨_, heq⟩)
        · exact hdiv
        · omega
        · omega
      · intro hdiv
        exact Or.inl (Or.inl ⟨⟨ha6, hb6⟩, hdiv⟩)
    rw [hadj_iff]
    exact ⟨fun h ↦ h.2, fun hne ↦ ⟨fun heq ↦ hne (congrArg P heq), hne⟩⟩

private lemma ceH12_leaf_incomp (p : Fin 3) :
    (∃ y : Fin 12, ceH12.Adj ⟨2 * p.val, by omega⟩ y ∧
      ¬ ceH12.Adj ⟨2 * p.val + 1, by omega⟩ y) ∧
    (∃ y : Fin 12, ceH12.Adj ⟨2 * p.val + 1, by omega⟩ y ∧
      ¬ ceH12.Adj ⟨2 * p.val, by omega⟩ y) := by
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by fin_cases p <;> simp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨6, by decide, by decide⟩, ⟨7, by decide, by decide⟩⟩
  · exact ⟨⟨8, by decide, by decide⟩, ⟨9, by decide, by decide⟩⟩
  · exact ⟨⟨10, by decide, by decide⟩, ⟨11, by decide, by decide⟩⟩

/-- Every pair of distinct vertices in `ceG10` forms a dynamic edge set under `(ceH12, ceC10)`. -/
theorem ceG10_isDynamicEdgeSet (u v : Fin 10) (huv : u ≠ v) :
    IsDynamicEdgeSet ceG10 ceH12 ceC10 u v := by
  rw [isDynamicEdgeSet_def]
  let e0 : E(ceG10) := ⟨(biparallelPair huv, 0), Set.mem_univ _⟩
  let e1 : E(ceG10) := ⟨(biparallelPair huv, 1), Set.mem_univ _⟩
  have he0 : ceG10.IsLink e0.1 u v := isLink_biparallelPair huv 0
  have he1 : ceG10.IsLink e1.1 u v := isLink_biparallelPair huv 1
  have hc0 : ceC10 e0 = ⟨2 * (cePart10 u v).val, by have := (cePart10 u v).isLt; omega⟩ := by
    refine Fin.ext ?_
    by_cases hlt : u < v <;> simp [ceC10, e0, biparallelPair, hlt, cePart10_symm]
  have hc1 : ceC10 e1 = ⟨2 * (cePart10 u v).val + 1, by
      have := (cePart10 u v).isLt; omega⟩ := by
    refine Fin.ext ?_
    by_cases hlt : u < v <;> simp [ceC10, e1, biparallelPair, hlt, cePart10_symm]
  refine ⟨e0, e1, he0, he1, ?_⟩
  obtain ⟨⟨y0, hy0_in, hy0_out⟩, ⟨y1, hy1_in, hy1_out⟩⟩ := ceH12_leaf_incomp (cePart10 u v)
  rw [hc0, hc1]
  have hmem := mem_loopedNeighborSet ceH12
  refine ⟨fun heq ↦ hy0_out ((hmem _ _).mp ?_),
    fun hsub ↦ hy0_out ((hmem _ _).mp (hsub ((hmem _ _).mpr hy0_in))),
    fun hsub ↦ hy1_out ((hmem _ _).mp (hsub ((hmem _ _).mpr hy1_in)))⟩
  rw [← heq]; exact (hmem _ _).mpr hy0_in

/-- Every vertex of `ceG10` has dynamic degree `9`. -/
theorem ceG10_dynamicDegree (u : Fin 10) :
    dynamicDegree ceG10 ceH12 ceC10 u = 9 := by
  rw [dynamicDegree_def]
  have heq : dynamicNeighbors ceG10 ceH12 ceC10 u =
      ((Finset.univ.erase u : Finset (Fin 10)) : Set (Fin 10)) := by
    ext v
    rw [mem_dynamicNeighbors, Finset.mem_coe, Finset.mem_erase, and_iff_left (Finset.mem_univ v)]
    exact ⟨fun h hvu ↦ isDynamicEdgeSet_not_self ceH12 ceC10 u (hvu ▸ h),
      fun hne ↦ ceG10_isDynamicEdgeSet u v hne.symm⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    Fintype.card_fin]

/-- Dynamic Ore/Dirac sum and degree bounds satisfied by `(ceG10, ceH12, ceC10)`. -/
theorem ceG10_dynamic_ore_dirac_bounds :
    (∀ u v : Fin 10, u ≠ v →
      dynamicDegree ceG10 ceH12 ceC10 u + dynamicDegree ceG10 ceH12 ceC10 v = 18) ∧
    (∀ x : Fin 10, 11 ≤ 2 * dynamicDegree ceG10 ceH12 ceC10 x) := by
  refine ⟨fun u v _ ↦ by simp [ceG10_dynamicDegree], fun x ↦ by simp [ceG10_dynamicDegree]⟩

private lemma ceH12_adj_ceC10_ne_part (e₁ e₂ : E(ceG10))
    {u w z : Fin 10} (h₁ : ceG10.IsLink e₁.1 u w) (h₂ : ceG10.IsLink e₂.1 w z)
    (hadj : ceH12.Adj (ceC10 e₁) (ceC10 e₂)) :
    cePart10 u w ≠ cePart10 w z := by
  have hc1 := ceC10_val_lt_six e₁
  have hc2 := ceC10_val_lt_six e₂
  change ceH12Adj (ceC10 e₁) (ceC10 e₂) = true at hadj
  simp only [ceH12Adj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq, beq_iff_eq] at hadj
  have hdiv : (ceC10 e₁).val / 2 ≠ (ceC10 e₂).val / 2 := by
    rcases hadj with (⟨⟨_, _⟩, h⟩ | ⟨_, heq⟩) | ⟨_, heq⟩
    · exact h
    · omega
    · omega
  rw [ceC10_div_two_eq_cePart10 h₁, ceC10_div_two_eq_cePart10 h₂] at hdiv
  exact fun h ↦ hdiv (congrArg Fin.val h)

private lemma cePart10_lt_seven_eq_zero_or_seven_eight (a z : Fin 10) (ha : a.val < 7)
    (hz : cePart10 a z ≠ 0) : z = 7 ∨ z = 8 := by
  fin_cases z <;> simp_all [cePart10]

private lemma ceG10_SB_card_le_three {n : ℕ} (x : Fin n → Fin 10)
    (hx_inj : Function.Injective x) :
    (Finset.univ.filter fun i : Fin n ↦ 7 ≤ (x i).val).card ≤ 3 := by
  let B : Finset (Fin 10) := {7, 8, 9}
  have hB_card : B.card ≤ 3 := by decide
  have hmap : ∀ i ∈ (Finset.univ.filter fun i : Fin n ↦ 7 ≤ (x i).val), x i ∈ B := by
    intro i hi
    have hge7 : 7 ≤ (x i).val := (Finset.mem_filter.mp hi).2
    have hlt10 : (x i).val < 10 := (x i).isLt
    rcases (by omega : (x i).val = 7 ∨ (x i).val = 8 ∨ (x i).val = 9) with h | h | h <;>
      simp [B, Fin.ext_iff, h]
  exact (Finset.card_le_card_of_injOn x hmap fun _ _ _ _ h ↦ hx_inj h).trans hB_card

private lemma ceG10_cycle_adj_to_b_card_le_one {k : ℕ} [NeZero k] (x : Fin k → Fin 10)
    (hx_inj : Function.Injective x)
    (hpart_at : ∀ i : Fin k, cePart10 (x (i - 1)) (x i) ≠ cePart10 (x i) (x (i + 1)))
    (b : Fin 10) (c0 : Fin 3) (hb : ∀ a : Fin 10, a.val < 7 → cePart10 a b = c0) :
    ((Finset.univ.filter fun i : Fin k ↦ (x i).val < 7).filter
      fun i ↦ x (i - 1) = b ∨ x (i + 1) = b).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i₁ hi₁ i₂ hi₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  have hex : ∀ i, (x (i - 1) = b ∨ x (i + 1) = b) →
      ∃ j : Fin k, x j = b ∧ (i = j + 1 ∨ i = j - 1) := by
    rintro i (h | h)
    · exact ⟨i - 1, h, Or.inl (by abel)⟩
    · exact ⟨i + 1, h, Or.inr (by abel)⟩
  obtain ⟨j₁, hj₁, hij₁⟩ := hex i₁ hi₁.2
  obtain ⟨j₂, hj₂, hij₂⟩ := hex i₂ hi₂.2
  have hj_eq : j₁ = j₂ := hx_inj (hj₁.trans hj₂.symm)
  subst hj_eq
  rcases hij₁ with rfl | rfl <;> rcases hij₂ with rfl | rfl
  · rfl
  · exfalso; have hp := hpart_at j₁
    rw [hj₁, hb _ hi₂.1, cePart10_symm, hb _ hi₁.1] at hp; exact hp rfl
  · exfalso; have hp := hpart_at j₁
    rw [hj₁, hb _ hi₁.1, cePart10_symm, hb _ hi₂.1] at hp; exact hp rfl
  · rfl

/-- Every dynamic `H`-cycle in `(ceG10, ceH12, ceC10)` has length at most `5`. -/
theorem ceG10_isDynamicHCycle_length_le_five {u : Fin 10} (W : DynamicWalk ceG10 u u)
    (hW : W.IsDynamicHCycle ceH12 ceC10) : W.length ≤ 5 := by
  rw [DynamicWalk.isDynamicHCycle_def] at hW
  rcases hW with ⟨hclosed, _, htail⟩
  by_cases hlen : W.length ≤ 1
  · omega
  have hge2 : 2 ≤ W.length := by omega
  let k := W.length
  have : NeZero k := ⟨by omega⟩
  have hdl_nodup : W.support.dropLast.Nodup :=
    (dynamicWalk_tail_support_perm_dropLast W).nodup_iff.mp htail
  have hdl_len : W.support.dropLast.length = k := by
    rw [List.length_dropLast, W.length_support]; omega
  let x : Fin k → Fin 10 := fun i ↦ W.support[i.1]'(by have := W.length_support; omega)
  have hx_inj : Function.Injective x := by
    intro i j hij
    have heq' : W.support.dropLast[i.1]'(by omega) = W.support.dropLast[j.1]'(by omega) := by
      simpa only [List.getElem_dropLast] using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hdl_nodup).mp heq')
  have hpart_at : ∀ i : Fin k, cePart10 (x (i - 1)) (x i) ≠ cePart10 (x i) (x (i + 1)) := by
    intro i
    obtain ⟨e₁, e₂, h₁, h₂, hadj⟩ := isClosedDynamicHWalk_cyclic_pair W hclosed hge2 (i - 1)
    have h1 : i - 1 + 1 = i := sub_add_cancel i 1
    have h2 : i - 1 + 2 = i + 1 := by
      rw [fin_two_eq_one_add_one, ← add_assoc, sub_add_cancel]
    simp only [h1, h2] at h₁ h₂
    exact ceH12_adj_ceC10_ne_part e₁ e₂ h₁ h₂ hadj
  let S_A : Finset (Fin k) := Finset.univ.filter fun i ↦ (x i).val < 7
  let S_7 : Finset (Fin k) := S_A.filter fun i ↦ x (i - 1) = 7 ∨ x (i + 1) = 7
  let S_8 : Finset (Fin k) := S_A.filter fun i ↦ x (i - 1) = 8 ∨ x (i + 1) = 8
  have hSA_sub : S_A ⊆ S_7 ∪ S_8 := by
    intro i hi
    have hxi : (x i).val < 7 := (Finset.mem_filter.mp hi).2
    have hcond : cePart10 (x (i - 1)) (x i) ≠ 0 ∨ cePart10 (x i) (x (i + 1)) ≠ 0 := by
      by_contra hboth; push Not at hboth; exact hpart_at i (hboth.1.trans hboth.2.symm)
    rcases hcond with hp | hp
    · rw [cePart10_symm] at hp
      rcases cePart10_lt_seven_eq_zero_or_seven_eight (x i) (x (i - 1)) hxi hp with h7 | h8
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi, Or.inl h7⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, Or.inl h8⟩))
    · rcases cePart10_lt_seven_eq_zero_or_seven_eight (x i) (x (i + 1)) hxi hp with h7 | h8
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi, Or.inr h7⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, Or.inr h8⟩))
  have hS7_le : S_7.card ≤ 1 := ceG10_cycle_adj_to_b_card_le_one x hx_inj hpart_at 7 1
    (fun a ha ↦ by simp [cePart10, ha])
  have hS8_le : S_8.card ≤ 1 := ceG10_cycle_adj_to_b_card_le_one x hx_inj hpart_at 8 2
    (fun a ha ↦ by simp [cePart10, ha])
  have hSA_le : S_A.card ≤ 2 :=
    (Finset.card_le_card hSA_sub).trans (Finset.card_union_le S_7 S_8) |>.trans (by omega)
  let S_B : Finset (Fin k) := Finset.univ.filter fun i ↦ 7 ≤ (x i).val
  have hSB_le : S_B.card ≤ 3 := ceG10_SB_card_le_three x hx_inj
  have huniv_sub : (Finset.univ : Finset (Fin k)) ⊆ S_A ∪ S_B := by
    intro i _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : (x i).val < 7
    · exact Or.inl ⟨Finset.mem_univ _, h⟩
    · exact Or.inr ⟨Finset.mem_univ _, by omega⟩
  have hcard_k : k ≤ S_A.card + S_B.card := by
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ ≤ (S_A ∪ S_B).card := Finset.card_le_card huniv_sub
      _ ≤ S_A.card + S_B.card := Finset.card_union_le S_A S_B
  omega

/-- Every `H`-cycle in `(ceG10, ceH12, ceC10)` has length at most `5`, and no `H`-cycle is
spanning or reaches length `d + 1 = 10`. -/
theorem ceG10_isHCycle_length_le_five {u : Fin 10} (C : ceG10.Walk u u)
    (hC : isHCycle C ceH12 ceC10) : C.length ≤ 5 := by
  have := ceG10_isDynamicHCycle_length_le_five (DynamicWalk.ofWalk C) (isHCycle_to_dynamic hC).1
  simpa using this

private lemma ceG10_path_adj_to_b_card_le_one {m : ℕ} (x : Fin m → Fin 10)
    (hx_inj : Function.Injective x)
    (hpart_int : ∀ i : ℕ, (hi0 : 0 < i) → (him : i + 1 < m) →
      cePart10 (x ⟨i - 1, by omega⟩) (x ⟨i, by omega⟩) ≠
        cePart10 (x ⟨i, by omega⟩) (x ⟨i + 1, him⟩))
    (b : Fin 10) (c0 : Fin 3) (hb : ∀ a : Fin 10, a.val < 7 → cePart10 a b = c0) :
    ((Finset.univ.filter fun i : Fin m ↦ 0 < i.1 ∧ i.1 + 1 < m ∧ (x i).val < 7).filter
      fun i ↦ (∃ _ : 0 < i.1, x ⟨i.1 - 1, by omega⟩ = b) ∨
        (∃ hm' : i.1 + 1 < m, x ⟨i.1 + 1, hm'⟩ = b)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i₁ hi₁ i₂ hi₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  have hex : ∀ i : Fin m,
      ((∃ _ : 0 < i.1, x ⟨i.1 - 1, by omega⟩ = b) ∨
        (∃ hm' : i.1 + 1 < m, x ⟨i.1 + 1, hm'⟩ = b)) →
      ∃ j : Fin m, x j = b ∧ (i.1 = j.1 + 1 ∨ i.1 + 1 = j.1) := by
    rintro i (⟨h0, h⟩ | ⟨hm', h⟩)
    · exact ⟨⟨i.1 - 1, by omega⟩, h, Or.inl (by simp; omega)⟩
    · exact ⟨⟨i.1 + 1, hm'⟩, h, Or.inr rfl⟩
  obtain ⟨j₁, hj₁, hij₁⟩ := hex i₁ hi₁.2
  obtain ⟨j₂, hj₂, hij₂⟩ := hex i₂ hi₂.2
  have hj_eq : j₁ = j₂ := hx_inj (hj₁.trans hj₂.symm)
  rw [← hj_eq] at hij₂
  rcases hij₁ with h1 | h1 <;> rcases hij₂ with h2 | h2
  · exact Fin.ext (h1.trans h2.symm)
  · exfalso
    obtain ⟨hj0, hjm⟩ : 0 < j₁.1 ∧ j₁.1 + 1 < m := by omega
    have hidx1 : (⟨j₁.1 + 1, hjm⟩ : Fin m) = i₁ := Fin.ext h1.symm
    have hidx2 : (⟨j₁.1 - 1, by omega⟩ : Fin m) = i₂ := Fin.ext (by simp; omega)
    have hp := hpart_int j₁.1 hj0 hjm
    change cePart10 (x ⟨j₁.1 - 1, _⟩) (x j₁) ≠ cePart10 (x j₁) (x ⟨j₁.1 + 1, hjm⟩) at hp
    rw [hj₁, hidx2, hidx1, hb _ hi₂.1.2.2, cePart10_symm, hb _ hi₁.1.2.2] at hp; exact hp rfl
  · exfalso
    obtain ⟨hj0, hjm⟩ : 0 < j₁.1 ∧ j₁.1 + 1 < m := by omega
    have hidx1 : (⟨j₁.1 - 1, by omega⟩ : Fin m) = i₁ := Fin.ext (by simp; omega)
    have hidx2 : (⟨j₁.1 + 1, hjm⟩ : Fin m) = i₂ := Fin.ext h2.symm
    have hp := hpart_int j₁.1 hj0 hjm
    change cePart10 (x ⟨j₁.1 - 1, _⟩) (x j₁) ≠ cePart10 (x j₁) (x ⟨j₁.1 + 1, hjm⟩) at hp
    rw [hj₁, hidx1, hidx2, hb _ hi₁.1.2.2, cePart10_symm, hb _ hi₂.1.2.2] at hp; exact hp rfl
  · exact Fin.ext (by omega)

/-- Every dynamic `H`-path in `(ceG10, ceH12, ceC10)` has length at most `6`. -/
theorem ceG10_isDynamicHPath_length_le_six {u v : Fin 10} (W : DynamicWalk ceG10 u v)
    (hW : W.IsDynamicHPath ceH12 ceC10) : W.length ≤ 6 := by
  rw [DynamicWalk.isDynamicHPath_def] at hW
  rcases hW with ⟨hnodup, _, hwalk⟩
  by_cases hlen : W.length ≤ 1
  · omega
  let m := W.support.length
  have hm : m = W.length + 1 := W.length_support
  have hge3 : 3 ≤ m := by omega
  let x : Fin m → Fin 10 := fun i ↦ W.support[i.1]
  have hx_inj : Function.Injective x := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  have hpart_int : ∀ i : ℕ, (hi0 : 0 < i) → (him : i + 1 < m) →
      cePart10 (x ⟨i - 1, by omega⟩) (x ⟨i, by omega⟩) ≠
        cePart10 (x ⟨i, by omega⟩) (x ⟨i + 1, him⟩) := by
    intro i hi0 him
    obtain ⟨e₁, e₂, h₁, h₂, hadj⟩ := isDynamicHWalk_step_pair W hwalk (i - 1) (by omega)
    have ha : i - 1 + 1 = i := by omega
    have hb : i - 1 + 2 = i + 1 := by omega
    simp only [ha, hb] at h₁ h₂
    exact ceH12_adj_ceC10_ne_part e₁ e₂ h₁ h₂ hadj
  let S_int : Finset (Fin m) := Finset.univ.filter fun i ↦
    0 < i.1 ∧ i.1 + 1 < m ∧ (x i).val < 7
  let S_7 : Finset (Fin m) := S_int.filter fun i ↦
    (∃ _ : 0 < i.1, x ⟨i.1 - 1, by omega⟩ = 7) ∨
      (∃ hm' : i.1 + 1 < m, x ⟨i.1 + 1, hm'⟩ = 7)
  let S_8 : Finset (Fin m) := S_int.filter fun i ↦
    (∃ _ : 0 < i.1, x ⟨i.1 - 1, by omega⟩ = 8) ∨
      (∃ hm' : i.1 + 1 < m, x ⟨i.1 + 1, hm'⟩ = 8)
  have hSint_sub : S_int ⊆ S_7 ∪ S_8 := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hi0, him, hxi⟩
    have hcond : cePart10 (x ⟨i.1 - 1, by omega⟩) (x i) ≠ 0 ∨
        cePart10 (x i) (x ⟨i.1 + 1, him⟩) ≠ 0 := by
      by_contra hboth; push Not at hboth; exact hpart_int i.1 hi0 him (hboth.1.trans hboth.2.symm)
    rcases hcond with hp | hp
    · rw [cePart10_symm] at hp
      rcases cePart10_lt_seven_eq_zero_or_seven_eight (x i) _ hxi hp with h7 | h8
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi, Or.inl ⟨hi0, h7⟩⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, Or.inl ⟨hi0, h8⟩⟩))
    · rcases cePart10_lt_seven_eq_zero_or_seven_eight (x i) _ hxi hp with h7 | h8
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi, Or.inr ⟨him, h7⟩⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, Or.inr ⟨him, h8⟩⟩))
  have hS7_le : S_7.card ≤ 1 := ceG10_path_adj_to_b_card_le_one x hx_inj hpart_int 7 1
    (fun a ha ↦ by simp [cePart10, ha])
  have hS8_le : S_8.card ≤ 1 := ceG10_path_adj_to_b_card_le_one x hx_inj hpart_int 8 2
    (fun a ha ↦ by simp [cePart10, ha])
  have hSint_le : S_int.card ≤ 2 :=
    (Finset.card_le_card hSint_sub).trans (Finset.card_union_le S_7 S_8) |>.trans (by omega)
  let S_end : Finset (Fin m) := {⟨0, by omega⟩, ⟨m - 1, by omega⟩}
  have hSend_le : S_end.card ≤ 2 := Finset.card_le_two
  let S_B : Finset (Fin m) := Finset.univ.filter fun i ↦ 7 ≤ (x i).val
  have hSB_le : S_B.card ≤ 3 := ceG10_SB_card_le_three x hx_inj
  have huniv_sub : (Finset.univ : Finset (Fin m)) ⊆ S_int ∪ (S_end ∪ S_B) := by
    intro i _
    have hi_lt : i.1 < m := i.isLt
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hi0 : i.1 = 0
    · exact Or.inr (Or.inl (Finset.mem_insert.mpr (Or.inl (Fin.ext hi0))))
    · by_cases him : i.1 + 1 = m
      · exact Or.inr (Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (Fin.ext (by dsimp; omega))))))
      · by_cases hlt : (x i).val < 7
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, hlt⟩)
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
  have hm_le : m ≤ S_int.card + (S_end.card + S_B.card) := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ ≤ (S_int ∪ (S_end ∪ S_B)).card := Finset.card_le_card huniv_sub
      _ ≤ S_int.card + (S_end ∪ S_B).card := Finset.card_union_le _ _
      _ ≤ S_int.card + (S_end.card + S_B.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
  omega

/-- Every `H`-path in `(ceG10, ceH12, ceC10)` has length at most `6`. -/
theorem ceG10_isHPath_length_le_six {u v : Fin 10} (p : ceG10.Walk u v)
    (hp : isHPath p ceH12 ceC10) : p.length ≤ 6 := by
  have := ceG10_isDynamicHPath_length_le_six (DynamicWalk.ofWalk p) (isHPath_to_dynamic hp).1
  simpa using this

/-- **Refutation of the verbatim `k_u ≥ 3` cycle, path, Ore(b), and Dirac theorems**:
`(ceG10, ceH12, ceC10)` satisfies `k_u = 3` and `δ_{dym}(u) = 9` everywhere (`d + d = 18 ≥ 11`,
`2 * d ≥ 11`), yet admits neither a spanning/`(d + 1)`-long `H`-cycle nor an `H`-path of length
`min (2 * 9) 10 = 10`. -/
theorem ceG10_refutes_k3_theorems :
    (¬ ∃ (u : Fin 10) (C : ceG10.Walk u u),
      isHCycle C ceH12 ceC10 ∧ ∀ x : Fin 10, x ∈ C.support) ∧
    (¬ ∃ (u : Fin 10) (C : ceG10.Walk u u),
      isHCycle C ceH12 ceC10 ∧ 9 + 1 ≤ C.length) ∧
    (¬ ∃ (u v : Fin 10) (p : ceG10.Walk u v),
      isHPath p ceH12 ceC10 ∧ min (2 * 9) 10 ≤ p.length) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, C, hC, hspan⟩
    have hlen := ceG10_isHCycle_length_le_five C hC
    have hsub : (Finset.univ : Finset (Fin 10)) ⊆ C.support.toFinset := by
      intro x _; rw [List.mem_toFinset]; exact hspan x
    have hcard1 : 10 ≤ C.support.toFinset.card := by simpa using Finset.card_le_card hsub
    have hcard : 10 ≤ C.support.length := hcard1.trans C.support.toFinset_card_le
    have := C.length_support
    omega
  · rintro ⟨u, C, hC, hlen⟩
    have := ceG10_isHCycle_length_le_five C hC
    omega
  · rintro ⟨u, v, p, hp, hlen⟩
    have := ceG10_isHPath_length_le_six p hp
    omega

end Counterexample3

end Papers.arxiv_2303_02548
