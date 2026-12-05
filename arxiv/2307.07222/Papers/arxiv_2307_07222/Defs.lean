module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Orientation
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Fault-Tolerant Reachability Labeling in Planar Digraphs

This module defines the foundational notions used throughout our formalization of
Chechik--Mozes--Weimann, *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*
(`arXiv:2307.07222`):

## Main definitions

* `Papers.arxiv_2307_07222.ReachableIn`: directed reachability inside an induced vertex subset
  `S : Set V`.
* `Papers.arxiv_2307_07222.FTReachable`: single-vertex fault-tolerant reachability (`s` reaches
  `t` in `G \ {f}`), bridged directly to `TauCeti`'s `Digraph.induce` and `ReachableAvoiding`.
* `Papers.arxiv_2307_07222.revDigraph`: edge-reversed digraph `G^rev`.
* `Papers.arxiv_2307_07222.DirectedPath`: simple directed paths in `G` with canonical vertex
  indexing and path order, together with `firstReach` ($\mathsf{first}_H(v, P)$) and `lastReach`
  ($\mathsf{last}_H(v, P)$).
* `Papers.arxiv_2307_07222.OptLe` and `Papers.arxiv_2307_07222.optMin`: ordered comparisons and
  minimums on `Option ℕ` path indices.
* `Papers.arxiv_2307_07222.IsDirectedPlanar`: topological planarity of the underlying undirected
  graph `G.toSimpleGraphInclusive`.

## Main results

* `Papers.arxiv_2307_07222.ftReachable_iff_reachableAvoiding`: equivalence with `TauCeti`'s
  `ReachableAvoiding`.
* `Papers.arxiv_2307_07222.reachableIn_split_first` and `reachableIn_split_last`: decomposition
  of a walk crossing a separator/boundary set at its first or last boundary vertex.
* `Papers.arxiv_2307_07222.DirectedPath.firstReach_le_lastReach_iff`: Thorup path-crossing
  characterization $\mathsf{first}_S(s, P) \le_P \mathsf{last}_S(t, P)$.
* `Papers.arxiv_2307_07222.DirectedPath.firstReach_avoid_eq_of_ne`: Section 3.1 invariance
  ($\mathsf{first}_G(s, P) \neq \mathsf{first}_G(f, P) \implies
  \mathsf{first}_{G \setminus \{f\}}(s, P) = \mathsf{first}_G(s, P)$).

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open Relation

section Reachability

variable {V : Type*}

/-- A directed graph `G` is planar if its underlying undirected graph `G.toSimpleGraphInclusive`
admits a topological planar drawing in `ℂ`. -/
def IsDirectedPlanar (G : Digraph V) : Prop :=
  G.toSimpleGraphInclusive.IsTopologicallyPlanar

lemma isDirectedPlanar_iff {G : Digraph V} :
    IsDirectedPlanar G ↔ G.toSimpleGraphInclusive.IsTopologicallyPlanar :=
  Iff.rfl

/-- Reversal of all directed edges in `G`. -/
def revDigraph (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

@[simp]
lemma revDigraph_adj (G : Digraph V) (u v : V) : (revDigraph G).Adj u v ↔ G.Adj v u :=
  Iff.rfl

@[simp]
lemma revDigraph_revDigraph (G : Digraph V) : revDigraph (revDigraph G) = G := by
  ext u v; rfl

lemma revDigraph_toSimpleGraphInclusive (G : Digraph V) :
    (revDigraph G).toSimpleGraphInclusive = G.toSimpleGraphInclusive := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, revDigraph_adj]
  tauto

lemma isDirectedPlanar_revDigraph_iff {G : Digraph V} :
    IsDirectedPlanar (revDigraph G) ↔ IsDirectedPlanar G := by
  rw [isDirectedPlanar_iff, isDirectedPlanar_iff, revDigraph_toSimpleGraphInclusive]

/-- Reachability from `s` to `t` inside the vertex-induced subgraph `G[S]`. -/
def ReachableIn (G : Digraph V) (S : Set V) (s t : V) : Prop :=
  ∃ (hs : s ∈ S) (ht : t ∈ S), ReflTransGen (G.induce S).Adj ⟨s, hs⟩ ⟨t, ht⟩

/-- Single-vertex fault-tolerant reachability: `t` is reachable from `s` in `G \ {f}`. -/
def FTReachable (G : Digraph V) (s t f : V) : Prop :=
  ReachableIn G ({f}ᶜ : Set V) s t

lemma ftReachable_iff {G : Digraph V} {s t f : V} :
    FTReachable G s t f ↔ ReachableIn G ({f}ᶜ : Set V) s t := Iff.rfl

lemma reachableIn_iff_exists_arrowWalk {G : Digraph V} {S : Set V} {s t : V} :
    ReachableIn G S s t ↔
      ∃ p : TauCeti.ArrowWalk G.AdjHom s t, ∀ v ∈ p.vertices, v ∈ S := by
  constructor
  · rintro ⟨hs, ht, h⟩
    exact (Digraph.reflTransGen_induce_iff (D := G) (S := S) (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)).mp h
  · rintro ⟨p, hp⟩
    have hhead : p.vertices.head? = some s := by
      have := (Digraph.arrowWalkEquiv G s t p).2.2.1
      rwa [Digraph.arrowWalkEquiv_apply_coe] at this
    have hlast : p.vertices.getLast? = some t := by
      have := (Digraph.arrowWalkEquiv G s t p).2.2.2
      rwa [Digraph.arrowWalkEquiv_apply_coe] at this
    have hs : s ∈ S := hp s (List.mem_of_head? hhead)
    have ht : t ∈ S := hp t (List.mem_of_getLast? hlast)
    refine ⟨hs, ht, ?_⟩
    exact (Digraph.reflTransGen_induce_iff (D := G) (S := S) (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)).mpr
      ⟨p, hp⟩

lemma ftReachable_iff_reachableAvoiding {G : Digraph V} {s t f : V} :
    FTReachable G s t f ↔ s ≠ f ∧ t ≠ f ∧ TauCeti.ReachableAvoiding G.AdjHom ({f} : Set V) s t := by
  constructor
  · rintro ⟨hs, ht, h⟩
    have hsf : s ≠ f := hs
    have htf : t ≠ f := ht
    refine ⟨hsf, htf, ?_⟩
    exact (Digraph.reflTransGen_induce_compl_iff (D := G) (X := {f})
      (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)).mp h
  · rintro ⟨hs, ht, h⟩
    refine ⟨hs, ht, ?_⟩
    exact (Digraph.reflTransGen_induce_compl_iff (D := G) (X := {f})
      (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)).mpr h

lemma reachableIn_univ_iff {G : Digraph V} {s t : V} :
    ReachableIn G Set.univ s t ↔ ReflTransGen G.Adj s t := by
  rw [reachableIn_iff_exists_arrowWalk, ← Digraph.nonempty_arrowWalk_iff_reflTransGen]
  exact ⟨fun ⟨p, _⟩ ↦ ⟨p⟩, fun ⟨p⟩ ↦ ⟨p, fun _ _ ↦ trivial⟩⟩

lemma reachableIn_refl {G : Digraph V} {S : Set V} {v : V} (hv : v ∈ S) :
    ReachableIn G S v v :=
  ⟨hv, hv, ReflTransGen.refl⟩

lemma reachableIn_single {G : Digraph V} {S : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v) : ReachableIn G S u v :=
  ⟨hu, hv, ReflTransGen.single ((Digraph.induce_adj).mpr hadj)⟩

lemma ReachableIn.trans {G : Digraph V} {S : Set V} {u v w : V}
    (h1 : ReachableIn G S u v) (h2 : ReachableIn G S v w) : ReachableIn G S u w := by
  rcases h1 with ⟨hu, hv, p1⟩
  rcases h2 with ⟨_, hw, p2⟩
  exact ⟨hu, hw, p1.trans p2⟩

lemma ReachableIn.mono_set {G : Digraph V} {S T : Set V} (hST : S ⊆ T) {u v : V}
    (h : ReachableIn G S u v) : ReachableIn G T u v := by
  rw [reachableIn_iff_exists_arrowWalk] at h ⊢
  rcases h with ⟨p, hp⟩
  exact ⟨p, fun x hx ↦ hST (hp x hx)⟩

lemma ReachableIn.mono_graph {G H : Digraph V} (hGH : G ≤ H) {S : Set V} {u v : V}
    (h : ReachableIn G S u v) : ReachableIn H S u v := by
  rcases h with ⟨hu, hv, p⟩
  refine ⟨hu, hv, ?_⟩
  generalize hx : (⟨u, hu⟩ : S) = x at p
  generalize hy : (⟨v, hv⟩ : S) = y at p
  clear hx hy
  induction p with
  | refl => exact ReflTransGen.refl
  | tail _ hab ih =>
    exact ih.tail ((Digraph.induce_adj).mpr (hGH ((Digraph.induce_adj).mp hab)))

lemma ReachableIn.left_mem {G : Digraph V} {S : Set V} {u v : V}
    (h : ReachableIn G S u v) : u ∈ S := h.1

lemma ReachableIn.right_mem {G : Digraph V} {S : Set V} {u v : V}
    (h : ReachableIn G S u v) : v ∈ S := h.2.1

/-- Induction principle for `ReachableIn G S s t` along directed steps inside `S`. -/
lemma ReachableIn.induction {G : Digraph V} {S : Set V} {s : V}
    {motive : ∀ v, v ∈ S → Prop}
    (refl : ∀ hs : s ∈ S, motive s hs)
    (tail : ∀ {u v} (hu : u ∈ S) (hv : v ∈ S),
      ReachableIn G S s u → G.Adj u v → motive u hu → motive v hv)
    {t : V} (h : ReachableIn G S s t) : motive t h.right_mem := by
  rcases h with ⟨hs, ht, hp⟩
  have haux : ∀ y : S, ReflTransGen (G.induce S).Adj ⟨s, hs⟩ y → motive y.1 y.2 := by
    intro y hy
    induction hy with
    | refl => exact refl hs
    | @tail a b hab hstep ih =>
      exact tail a.2 b.2 ⟨hs, a.2, hab⟩ ((Digraph.induce_adj).mp hstep) ih
  exact haux ⟨t, ht⟩ hp

lemma reachableIn_revDigraph_iff {G : Digraph V} {S : Set V} {s t : V} :
    ReachableIn (revDigraph G) S s t ↔ ReachableIn G S t s := by
  have hrev : ∀ (D : Digraph V) (x y : S),
      ReflTransGen ((revDigraph D).induce S).Adj x y → ReflTransGen (D.induce S).Adj y x := by
    intro D x y h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hab ih =>
      have h' : (revDigraph D).Adj _ _ := (Digraph.induce_adj).mp hab
      exact ReflTransGen.head ((Digraph.induce_adj).mpr h') ih
  constructor
  · rintro ⟨hs, ht, h⟩
    exact ⟨ht, hs, hrev G ⟨s, hs⟩ ⟨t, ht⟩ h⟩
  · rintro ⟨ht, hs, h⟩
    have h' : ReflTransGen ((revDigraph (revDigraph G)).induce S).Adj ⟨t, ht⟩ ⟨s, hs⟩ := by
      simpa using h
    exact ⟨hs, ht, hrev (revDigraph G) ⟨t, ht⟩ ⟨s, hs⟩ h'⟩

lemma ftReachable_revDigraph_iff {G : Digraph V} {s t f : V} :
    FTReachable (revDigraph G) s t f ↔ FTReachable G t s f :=
  reachableIn_revDigraph_iff

/-- A list-based characterization of `ReachableIn G S s t`. -/
lemma reachableIn_iff_exists_list {G : Digraph V} {S : Set V} {s t : V} :
    ReachableIn G S s t ↔
      ∃ l : List V, l.IsChain G.Adj ∧ l.head? = some s ∧ l.getLast? = some t ∧
        ∀ v ∈ l, v ∈ S := by
  rw [reachableIn_iff_exists_arrowWalk]
  constructor
  · rintro ⟨p, hp⟩
    have hhead : p.vertices.head? = some s := by
      have := (Digraph.arrowWalkEquiv G s t p).2.2.1
      rwa [Digraph.arrowWalkEquiv_apply_coe] at this
    have hlast : p.vertices.getLast? = some t := by
      have := (Digraph.arrowWalkEquiv G s t p).2.2.2
      rwa [Digraph.arrowWalkEquiv_apply_coe] at this
    exact ⟨p.vertices, Digraph.isChain_vertices p, hhead, hlast, hp⟩
  · rintro ⟨l, hch, hh, hl, hS⟩
    let p := (Digraph.arrowWalkEquiv G s t).symm ⟨l, hch, hh, hl⟩
    refine ⟨p, ?_⟩
    simpa [p, Digraph.vertices_arrowWalkEquiv_symm_apply] using hS

/-- Any walk in `G[S]` can be shortened to a `Nodup` (simple) directed path in `G[S]`. -/
lemma reachableIn_iff_exists_simple_list {G : Digraph V} {S : Set V} {s t : V} :
    ReachableIn G S s t ↔
      ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.head? = some s ∧ l.getLast? = some t ∧
        ∀ v ∈ l, v ∈ S := by
  classical
  constructor
  · intro h
    rw [reachableIn_iff_exists_list] at h
    have hex : ∃ n : ℕ, ∃ l : List V, l.length = n ∧ l.IsChain G.Adj ∧ l.head? = some s ∧
        l.getLast? = some t ∧ ∀ v ∈ l, v ∈ S := by
      rcases h with ⟨l, h1, h2, h3, h4⟩
      exact ⟨l.length, l, rfl, h1, h2, h3, h4⟩
    obtain ⟨l, hlen, hch, hh, hl, hS⟩ := Nat.find_spec hex
    refine ⟨l, ?_, hch, hh, hl, hS⟩
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hlt : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    suffices ∀ a b : Fin l.length, a.val < b.val → l[a.val] = l[b.val] → False by
      rcases hlt with h1 | h2
      · exact this i j h1 hij
      · exact this j i h2 hij.symm
    intro a b hab heq
    let l' := l.take a.val ++ l.drop b.val
    have ha_lt : a.val < l.length := a.isLt
    have hb_lt : b.val < l.length := b.isLt
    have hl'_len : l'.length < Nat.find hex := by
      rw [← hlen]
      simp only [l', List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left (Nat.le_of_lt ha_lt)]
      omega
    have hl'_sub : ∀ v ∈ l', v ∈ l := by
      intro v hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · exact List.mem_of_mem_take hv1
      · exact List.mem_of_mem_drop hv2
    have hdrop_ne : l.drop b.val ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil] at this
      omega
    have hdrop_head : (l.drop b.val).head? = some l[b.val] := by
      rw [List.head?_drop, List.getElem?_eq_getElem hb_lt]
    have hl'_head : l'.head? = some s := by
      by_cases ha0 : a.val = 0
      · simp only [l', ha0, List.take_zero, List.nil_append, hdrop_head]
        rw [← heq]
        have h0 : l.head? = some l[0] := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        rw [← hh, h0]
        congr 1; simp [ha0]
      · have htake_ne : l.take a.val ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [List.length_take, List.length_nil,
            Nat.min_eq_left (Nat.le_of_lt ha_lt)] at this
          omega
        rw [List.head?_append_of_ne_nil _ htake_ne]
        rw [List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega)]
        rw [← List.head?_eq_getElem?, hh]
    have hl'_last : l'.getLast? = some t := by
      rw [List.getLast?_append_of_ne_nil _ hdrop_ne]
      rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun h' ↦ by omega), hl]
    have hl'_chain : l'.IsChain G.Adj := by
      rw [List.isChain_iff_getElem] at hch ⊢
      intro k hk
      have hlen_take : (l.take a.val).length = a.val := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt ha_lt)]
      by_cases hk1 : k + 1 < a.val
      · have h1 : l'[k] = l[k] := by
          simp only [l', List.getElem_append_left (by omega : k < (l.take a.val).length),
            List.getElem_take]
        have h2 : l'[k + 1] = l[k + 1] := by
          simp only [l', List.getElem_append_left (by omega : k + 1 < (l.take a.val).length),
            List.getElem_take]
        rw [h1, h2]
        exact hch k (by omega)
      · by_cases hk2 : k + 1 = a.val
        · have h1 : l'[k] = l[k] := by
            simp only [l', List.getElem_append_left (by omega : k < (l.take a.val).length),
              List.getElem_take]
          have h2 : l'[k + 1] = l[b.val] := by
            have hle : (l.take a.val).length ≤ k + 1 := by omega
            calc l'[k + 1] = (l.drop b.val)[k + 1 - (l.take a.val).length]'(by
                    simp only [l', List.length_append] at hk; omega) :=
                  List.getElem_append_right hle
              _ = l[b.val + (k + 1 - (l.take a.val).length)]'(by omega) := List.getElem_drop
              _ = l[b.val] := by congr 1; omega
          rw [h1, h2, ← heq]
          simpa [hk2] using hch k (by omega)
        · have hl'_len_eq : l'.length = a.val + (l.length - b.val) := by
            simp only [l', List.length_append, hlen_take, List.length_drop]
          have hbk1 : b.val + (k - a.val) < l.length := by omega
          have hbk2 : b.val + (k + 1 - a.val) < l.length := by omega
          have h1 : l'[k] = l[b.val + (k - a.val)]'hbk1 := by
            simp only [l', List.getElem_append_right (by omega : (l.take a.val).length ≤ k),
              hlen_take, List.getElem_drop]
          have h2 : l'[k + 1] = l[b.val + (k + 1 - a.val)]'hbk2 := by
            simp only [l', List.getElem_append_right (by omega : (l.take a.val).length ≤ k + 1),
              hlen_take, List.getElem_drop]
          rw [h1, h2]
          have hidx : b.val + (k + 1 - a.val) = b.val + (k - a.val) + 1 := by omega
          simpa [hidx] using hch (b.val + (k - a.val)) (by omega)
    exact Nat.find_min hex hl'_len ⟨l', rfl, hl'_chain, hl'_head, hl'_last,
      fun v hv ↦ hS v (hl'_sub v hv)⟩
  · rintro ⟨l, _, hch, hh, hl, hS⟩
    exact reachableIn_iff_exists_list.mpr ⟨l, hch, hh, hl, hS⟩

/-- Splitting a walk in `G[S]` at its **first** vertex in a target set `B`: if `s` reaches `t` in
`G[S]` and `t ∈ B`, there is `b ∈ S ∩ B` such that `s` reaches `b` via vertices in `(S \ B) ∪ {b}`
and `b` reaches `t` in `G[S]`. -/
lemma reachableIn_split_first {G : Digraph V} {S B : Set V} {s t : V}
    (h : ReachableIn G S s t) (htB : t ∈ B) :
    ∃ b ∈ S ∩ B, ReachableIn G ((S \ B) ∪ {b}) s b ∧ ReachableIn G S b t := by
  classical
  rw [reachableIn_iff_exists_list] at h
  rcases h with ⟨l, hch, hh, hl, hS⟩
  have hne : l ≠ [] := by intro h0; simp [h0] at hh
  have hex : ∃ i : ℕ, ∃ hi : i < l.length, l[i]'hi ∈ B := by
    refine ⟨l.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one, ?_⟩
    have hlast : l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one) = t := by
      have := List.getLast?_eq_getElem? (l := l)
      rw [hl, List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one)]
        at this
      exact Option.some.inj this.symm
    rwa [hlast]
  let i₀ := Nat.find hex
  obtain ⟨hi₀, hbB⟩ := Nat.find_spec hex
  have hi₀_lt : i₀ < l.length := hi₀
  let b := l[i₀]'hi₀_lt
  have hbS : b ∈ S := hS b (List.getElem_mem hi₀_lt)
  refine ⟨b, ⟨hbS, hbB⟩, ?_, ?_⟩
  · rw [reachableIn_iff_exists_list]
    let l₁ := l.take (i₀ + 1)
    have hl₁_len : l₁.length = i₀ + 1 := by
      simp only [l₁, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi₀_lt)]
    refine ⟨l₁, ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_iff_getElem] at hch ⊢
      intro k hk
      simp only [l₁, List.getElem_take]
      exact hch k (by omega)
    · rw [List.head?_take, ite_eq_right_iff.mpr (fun h' ↦ by omega), hh]
    · rw [List.getLast?_eq_getElem?, hl₁_len, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega)]
      simp [l₁, b]
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      rw [hl₁_len] at hk
      simp only [l₁, List.getElem_take]
      by_cases hki : k = i₀
      · right; simp [b, hki]
      · left
        refine ⟨hS _ (List.getElem_mem (by omega)), ?_⟩
        intro hmem
        exact Nat.find_min hex (by omega : k < Nat.find hex) ⟨by omega, hmem⟩
  · rw [reachableIn_iff_exists_list]
    let l₂ := l.drop i₀
    refine ⟨l₂, ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_iff_getElem] at hch ⊢
      intro k hk
      simp only [l₂, List.getElem_drop]
      have hk' : i₀ + k + 1 < l.length := by
        simp only [l₂, List.length_drop] at hk; omega
      simpa [Nat.add_assoc] using hch (i₀ + k) hk'
    · rw [List.head?_drop, List.getElem?_eq_getElem hi₀_lt]
    · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun h' ↦ by omega), hl]
    · intro v hv
      exact hS v (List.mem_of_mem_drop hv)

/-- Splitting a walk in `G[S]` at its **last** vertex in a set `B` (dual of
`reachableIn_split_first`). -/
lemma reachableIn_split_last {G : Digraph V} {S B : Set V} {s t : V}
    (h : ReachableIn G S s t) (hsB : s ∈ B) :
    ∃ b ∈ S ∩ B, ReachableIn G S s b ∧ ReachableIn G ((S \ B) ∪ {b}) b t := by
  have hrev : ReachableIn (revDigraph G) S t s := reachableIn_revDigraph_iff.mpr h
  obtain ⟨b, hb, h1, h2⟩ := reachableIn_split_first hrev hsB
  exact ⟨b, hb, reachableIn_revDigraph_iff.mp h2, reachableIn_revDigraph_iff.mp h1⟩

/-- If a walk in `G[S]` starts in `A` and ends outside `A`, and no edge of `G` leaves `A \ B`
to `Aᶜ`, then the walk must visit `A ∩ B` (and its first hit of `B` is reached inside
`(A \ B) ∪ {b}`). -/
lemma reachableIn_exit_boundary {G : Digraph V} {S A B : Set V} {s t : V}
    (h : ReachableIn G S s t) (hsA : s ∈ A) (htA : t ∉ A)
    (hsep : ∀ u v, u ∈ A \ B → v ∉ A → ¬ G.Adj u v) :
    ∃ b ∈ S ∩ (A ∩ B), ReachableIn G (S ∩ ((A \ B) ∪ {b})) s b ∧ ReachableIn G S b t := by
  classical
  have hwalk := reachableIn_iff_exists_list.mp h
  rcases hwalk with ⟨l, hch, hh, hl, hS⟩
  have hne : l ≠ [] := by intro h0; simp [h0] at hh
  have hex : ∃ i : ℕ, ∃ hi : i < l.length, l[i]'hi ∉ A := by
    refine ⟨l.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one, ?_⟩
    have hlast : l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one) = t := by
      have := List.getLast?_eq_getElem? (l := l)
      rw [hl, List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one)]
        at this
      exact Option.some.inj this.symm
    rwa [hlast]
  let j := Nat.find hex
  obtain ⟨hj, hj_notA⟩ := Nat.find_spec hex
  have hj_lt : j < l.length := hj
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have h0' : l[0]'(by omega) = s := by
      have := List.head?_eq_getElem? (l := l)
      rw [hh, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    have hmem : l[j]'hj_lt ∈ A := by
      have heq : l[j]'hj_lt = l[0]'(by omega) := by congr 1
      rw [heq, h0']; exact hsA
    exact hj_notA hmem
  have hj_prev_A : l[j - 1]'(by omega) ∈ A := by
    by_contra hnot
    exact Nat.find_min hex (by omega : j - 1 < Nat.find hex) ⟨by omega, hnot⟩
  have hadj : G.Adj (l[j - 1]'(by omega)) (l[j]'hj_lt) := by
    rw [List.isChain_iff_getElem] at hch
    have := hch (j - 1) (by omega)
    simpa [Nat.sub_add_cancel hj_pos] using this
  have hj_prev_B : l[j - 1]'(by omega) ∈ B := by
    by_contra hnotB
    exact hsep _ _ ⟨hj_prev_A, hnotB⟩ hj_notA hadj
  let lpre := l.take j
  have hlpre_len : lpre.length = j := by
    simp only [lpre, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj_lt)]
  have hpre : ReachableIn G (S ∩ A) s (l[j - 1]'(by omega)) := by
    rw [reachableIn_iff_exists_list]
    refine ⟨lpre, ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_iff_getElem] at hch ⊢
      intro k hk
      simp only [lpre, List.getElem_take]
      exact hch k (by omega)
    · rw [List.head?_take, ite_eq_right_iff.mpr (fun h' ↦ by omega), hh]
    · rw [List.getLast?_eq_getElem?, hlpre_len, List.getElem?_eq_getElem (by omega)]
      simp [lpre]
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      rw [hlpre_len] at hk
      simp only [lpre, List.getElem_take]
      refine ⟨hS _ (List.getElem_mem (by omega)), ?_⟩
      by_contra hnot
      exact Nat.find_min hex (by omega : k < Nat.find hex) ⟨by omega, hnot⟩
  have hsuf : ReachableIn G S (l[j - 1]'(by omega)) t := by
    rw [reachableIn_iff_exists_list]
    refine ⟨l.drop (j - 1), ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_iff_getElem] at hch ⊢
      intro k hk
      simp only [List.getElem_drop]
      have hk' : j - 1 + k + 1 < l.length := by
        simp only [List.length_drop] at hk; omega
      simpa [Nat.add_assoc] using hch (j - 1 + k) hk'
    · rw [List.head?_drop, List.getElem?_eq_getElem (by omega)]
    · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun h' ↦ by omega), hl]
    · intro v hv
      exact hS v (List.mem_of_mem_drop hv)
  obtain ⟨b, ⟨⟨hbS, hbA⟩, hbB⟩, h1, h2⟩ := reachableIn_split_first hpre hj_prev_B
  refine ⟨b, ⟨hbS, hbA, hbB⟩, ?_, (h2.mono_set Set.inter_subset_left).trans hsuf⟩
  refine h1.mono_set ?_
  intro x hx
  rcases hx with ⟨⟨hxS, hxA⟩, hxB⟩ | rfl
  · exact ⟨hxS, Or.inl ⟨hxA, hxB⟩⟩
  · exact ⟨hbS, Or.inr rfl⟩

/-- Dual of `reachableIn_exit_boundary`: entering `A` from outside `A` through boundary `B`. -/
lemma reachableIn_enter_boundary {G : Digraph V} {S A B : Set V} {s t : V}
    (h : ReachableIn G S s t) (hsA : s ∉ A) (htA : t ∈ A)
    (hsep : ∀ u v, u ∉ A → v ∈ A \ B → ¬ G.Adj u v) :
    ∃ b ∈ S ∩ (A ∩ B), ReachableIn G S s b ∧ ReachableIn G (S ∩ ((A \ B) ∪ {b})) b t := by
  have hrev : ReachableIn (revDigraph G) S t s := reachableIn_revDigraph_iff.mpr h
  obtain ⟨b, hb, h1, h2⟩ := reachableIn_exit_boundary hrev htA hsA (fun u v hu hv hadj ↦
    hsep v u hv hu hadj)
  exact ⟨b, hb, reachableIn_revDigraph_iff.mp h2, reachableIn_revDigraph_iff.mp h1⟩

end Reachability

section OptionOrder

/-- `OptLe a b` holds when both `a` and `b` are `some i`, `some j` with `i ≤ j`. -/
def OptLe (a b : Option ℕ) : Prop :=
  ∃ i j, a = some i ∧ b = some j ∧ i ≤ j

lemma OptLe_iff {a b : Option ℕ} : OptLe a b ↔ ∃ i j, a = some i ∧ b = some j ∧ i ≤ j := by
  rfl

/-- Decidable Boolean check for `OptLe`. -/
def optLeBool (a b : Option ℕ) : Bool :=
  match a, b with
  | some i, some j => decide (i ≤ j)
  | _, _ => false

@[simp]
lemma optLeBool_none_left (b : Option ℕ) : optLeBool none b = false := by rfl

@[simp]
lemma optLeBool_none_right (a : Option ℕ) : optLeBool a none = false := by
  cases a <;> rfl

@[simp]
lemma optLeBool_some_some (i j : ℕ) : optLeBool (some i) (some j) = decide (i ≤ j) := by rfl

lemma optLeBool_eq_true_iff {a b : Option ℕ} : optLeBool a b = true ↔ OptLe a b := by
  cases a <;> cases b <;> simp [optLeBool, OptLe]

/-- Minimum of two optional path indices, treating `none` as `+∞`. -/
def optMin (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, y => y
  | x, none => x
  | some i, some j => some (min i j)

@[simp]
lemma optMin_none_left (b : Option ℕ) : optMin none b = b := by
  simp [optMin]

@[simp]
lemma optMin_none_right (a : Option ℕ) : optMin a none = a := by
  cases a <;> simp [optMin]

@[simp]
lemma optMin_some_some (i j : ℕ) : optMin (some i) (some j) = some (min i j) := by
  simp [optMin]

lemma optMin_eq_none_iff {a b : Option ℕ} : optMin a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [optMin]

lemma optMin_comm (a b : Option ℕ) : optMin a b = optMin b a := by
  cases a <;> cases b <;> simp [optMin, min_comm]

lemma optMin_assoc (a b c : Option ℕ) : optMin (optMin a b) c = optMin a (optMin b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMin, min_assoc]

/-- Maximum of two optional path indices, treating `none` as `-∞`. -/
def optMax (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, y => y
  | x, none => x
  | some i, some j => some (max i j)

@[simp]
lemma optMax_none_left (b : Option ℕ) : optMax none b = b := by
  simp [optMax]

@[simp]
lemma optMax_none_right (a : Option ℕ) : optMax a none = a := by
  cases a <;> simp [optMax]

@[simp]
lemma optMax_some_some (i j : ℕ) : optMax (some i) (some j) = some (max i j) := by
  simp [optMax]

/-- Minimum over a list of optional indices (`none` = `+∞`). -/
def optMinList (l : List (Option ℕ)) : Option ℕ :=
  l.foldl optMin none

lemma optMinList_eq_none_iff {l : List (Option ℕ)} :
    optMinList l = none ↔ ∀ x ∈ l, x = none := by
  suffices ∀ acc, l.foldl optMin acc = none ↔ acc = none ∧ ∀ x ∈ l, x = none by
    simpa [optMinList] using this none
  induction l with
  | nil => intro acc; simp
  | cons a tl ih =>
    intro acc
    simp only [List.foldl_cons, ih, optMin_eq_none_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

lemma optMinList_le_of_mem {l : List (Option ℕ)} {k i : ℕ}
    (hmin : optMinList l = some k) (hmem : some i ∈ l) : k ≤ i := by
  have haux : ∀ (xs : List (Option ℕ)) (acc : Option ℕ), xs.foldl optMin acc = some k →
      (∀ a, acc = some a → k ≤ a) ∧ (∀ j, some j ∈ xs → k ≤ j) := by
    intro xs
    induction xs with
    | nil =>
      intro acc h
      exact ⟨fun a ha ↦ by rw [List.foldl_nil, ha] at h; exact le_of_eq (Option.some.inj h).symm,
        fun _ hmem ↦ by simp at hmem⟩
    | cons x tl ih =>
      intro acc h
      rw [List.foldl_cons] at h
      have ⟨hacc, htl⟩ := ih (optMin acc x) h
      refine ⟨fun a ha ↦ ?_, fun j hj ↦ ?_⟩
      · cases x with
        | none => exact hacc a (by simp [ha])
        | some m => exact le_trans (hacc (min a m) (by simp [ha])) (min_le_left _ _)
      · rcases List.mem_cons.mp hj with rfl | hj'
        · cases acc with
          | none => exact hacc j rfl
          | some a => exact le_trans (hacc (min a j) rfl) (min_le_right _ _)
        · exact htl j hj'
  exact (haux l none hmin).2 i hmem

lemma exists_mem_of_optMinList_eq_some {l : List (Option ℕ)} {k : ℕ}
    (hmin : optMinList l = some k) : some k ∈ l := by
  have haux : ∀ (xs : List (Option ℕ)) (acc : Option ℕ),
      xs.foldl optMin acc = some k → acc = some k ∨ some k ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc h; left; simpa using h
    | cons x tl ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih (optMin acc x) h with h1 | h2
      · cases acc with
        | none => right; simp only [optMin_none_left] at h1; rw [h1]; exact List.mem_cons_self ..
        | some a =>
          cases x with
          | none => left; simpa using h1
          | some m =>
            simp only [optMin_some_some, Option.some.injEq] at h1
            rcases min_choice a m with hmin' | hmin'
            · left; rw [← h1, hmin']
            · right; rw [← h1, hmin']; exact List.mem_cons_self ..
      · right; exact List.mem_cons_of_mem _ h2
  rcases haux l none hmin with h | h
  · simp at h
  · exact h

end OptionOrder

section DirectedPaths

variable {V : Type*}

/-- A simple directed path in a digraph `G`. -/
@[ext]
structure DirectedPath (G : Digraph V) where
  /-- Sequence of distinct vertices along the directed path. -/
  verts : List V
  nodup : verts.Nodup
  chain : verts.IsChain G.Adj

namespace DirectedPath

variable {G : Digraph V}

/-- The vertex set of a directed path. -/
def vertSet (P : DirectedPath G) : Set V :=
  {v | v ∈ P.verts}

lemma mem_vertSet_iff {P : DirectedPath G} {v : V} : v ∈ P.vertSet ↔ v ∈ P.verts :=
  Iff.rfl

/-- Number of vertices on `P`. -/
def length (P : DirectedPath G) : ℕ :=
  P.verts.length

lemma length_eq (P : DirectedPath G) : P.length = P.verts.length := by rfl

/-- Reachability along the directed path from index `i` to index `j` (`i ≤ j`), staying within the
subpath `P[i..j]`. -/
lemma reachableIn_subpath (P : DirectedPath G) {i j : ℕ}
    (hij : i ≤ j) (hj : j < P.verts.length) :
    ReachableIn G {v | ∃ k, ∃ hk : k < P.verts.length, i ≤ k ∧ k ≤ j ∧ P.verts[k]'hk = v}
      (P.verts[i]'(Nat.lt_of_le_of_lt hij hj)) (P.verts[j]'hj) := by
  have hch := List.isChain_iff_getElem.mp P.chain
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0
    exact reachableIn_refl (S := {v | ∃ k, ∃ hk : k < P.verts.length,
      0 ≤ k ∧ k ≤ 0 ∧ P.verts[k]'hk = v}) ⟨0, hj, le_rfl, le_rfl, rfl⟩
  | succ j ih =>
    by_cases hij' : i ≤ j
    · have h1 := ih hij' (Nat.lt_of_succ_lt hj)
      have h1' : ReachableIn G
          {v | ∃ k, ∃ hk : k < P.verts.length, i ≤ k ∧ k ≤ j + 1 ∧ P.verts[k]'hk = v}
          (P.verts[i]'(Nat.lt_of_le_of_lt hij hj)) (P.verts[j]'(Nat.lt_of_succ_lt hj)) :=
        h1.mono_set (fun _ hv ↦ by
          rcases hv with ⟨k, hk, h1, h2, hv⟩
          exact ⟨k, hk, h1, Nat.le_succ_of_le h2, hv⟩)
      have hadj : G.Adj (P.verts[j]'(Nat.lt_of_succ_lt hj)) (P.verts[j + 1]'hj) := hch j hj
      exact h1'.trans (reachableIn_single
        (S := {v | ∃ k, ∃ hk : k < P.verts.length, i ≤ k ∧ k ≤ j + 1 ∧ P.verts[k]'hk = v})
        ⟨j, Nat.lt_of_succ_lt hj, hij', Nat.le_succ j, rfl⟩
        ⟨j + 1, hj, hij, le_rfl, rfl⟩ hadj)
    · have heq : i = j + 1 := by omega
      subst heq
      exact reachableIn_refl (S := {v | ∃ k, ∃ hk : k < P.verts.length,
        (j + 1) ≤ k ∧ k ≤ j + 1 ∧ P.verts[k]'hk = v}) ⟨j + 1, hj, le_rfl, le_rfl, rfl⟩

/-- Reachability along `P` from index `i` to index `j` (`i ≤ j`) inside any set `S` containing
`P[i..j]`. -/
lemma reachableIn_of_le (P : DirectedPath G) {S : Set V} {i j : ℕ}
    (hij : i ≤ j) (hj : j < P.verts.length)
    (hsub : ∀ k, ∀ hk : k < P.verts.length, i ≤ k → k ≤ j → P.verts[k]'hk ∈ S) :
    ReachableIn G S (P.verts[i]'(Nat.lt_of_le_of_lt hij hj)) (P.verts[j]'hj) :=
  (P.reachableIn_subpath hij hj).mono_set (fun _ hv ↦ by
    rcases hv with ⟨k, hk, h1, h2, hv⟩
    exact hv ▸ hsub k hk h1 h2)

/-- Reversing a directed path yields a directed path in `revDigraph G`. -/
def reverse (P : DirectedPath G) : DirectedPath (revDigraph G) where
  verts := P.verts.reverse
  nodup := List.nodup_reverse.mpr P.nodup
  chain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_reverse] at hi
    simp only [List.getElem_reverse, revDigraph_adj]
    have hch := List.isChain_iff_getElem.mp P.chain (P.verts.length - 1 - (i + 1)) (by omega)
    have hidx : P.verts.length - 1 - (i + 1) + 1 = P.verts.length - 1 - i := by omega
    simpa [hidx] using hch

lemma verts_reverse (P : DirectedPath G) : P.reverse.verts = P.verts.reverse := by rfl

/-- Restricting a directed path to the contiguous index slice `[a, b)`. -/
def slice (P : DirectedPath G) (a b : ℕ) : DirectedPath G where
  verts := (P.verts.drop a).take (b - a)
  nodup := (P.nodup.sublist (List.drop_sublist a P.verts)).sublist (List.take_sublist _ _)
  chain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_take, List.length_drop] at hi
    simp only [List.getElem_take, List.getElem_drop]
    have hch := List.isChain_iff_getElem.mp P.chain (a + i) (by omega)
    simpa [Nat.add_assoc] using hch

lemma verts_slice (P : DirectedPath G) (a b : ℕ) :
    (P.slice a b).verts = (P.verts.drop a).take (b - a) := by rfl

/-- Index of the first vertex of `P` reachable from `v` inside `G[S]` ($\mathsf{first}_S(v, P)$),
or `none` if no vertex of `P` is reachable from `v` in `G[S]`. -/
noncomputable def firstReach (P : DirectedPath G) (S : Set V) (v : V) : Option ℕ := by
  classical
  exact if h : ∃ i : ℕ, ∃ hi : i < P.verts.length, ReachableIn G S v (P.verts[i]'hi) then
    some (Nat.find h)
  else
    none

/-- Index of the last vertex of `P` that can reach `v` inside `G[S]` ($\mathsf{last}_S(v, P)$),
or `none` if no vertex of `P` can reach `v` in `G[S]`. -/
noncomputable def lastReach (P : DirectedPath G) (S : Set V) (v : V) : Option ℕ := by
  classical
  exact if h : ∃ k : ℕ, ∃ hk : P.verts.length - 1 - k < P.verts.length,
      ReachableIn G S (P.verts[P.verts.length - 1 - k]'hk) v then
    some (P.verts.length - 1 - Nat.find h)
  else
    none

lemma firstReach_eq_some_iff {P : DirectedPath G} {S : Set V} {v : V} {i : ℕ} :
    P.firstReach S v = some i ↔
      ∃ hi : i < P.verts.length, ReachableIn G S v (P.verts[i]'hi) ∧
        ∀ j, ∀ hj : j < P.verts.length, ReachableIn G S v (P.verts[j]'hj) → i ≤ j := by
  classical
  unfold firstReach
  split_ifs with h
  · constructor
    · intro heq
      have hfind := Option.some.inj heq
      subst hfind
      obtain ⟨hi, hr⟩ := Nat.find_spec h
      exact ⟨hi, hr, fun j hj hrj ↦ Nat.find_min' h ⟨hj, hrj⟩⟩
    · rintro ⟨hi, hr, hmin⟩
      congr 1
      apply le_antisymm
      · exact Nat.find_min' h ⟨hi, hr⟩
      · obtain ⟨hi', hr'⟩ := Nat.find_spec h
        exact hmin _ hi' hr'
  · constructor
    · intro h'; simp at h'
    · rintro ⟨hi, hr, _⟩
      exact (h ⟨i, hi, hr⟩).elim

lemma firstReach_eq_none_iff {P : DirectedPath G} {S : Set V} {v : V} :
    P.firstReach S v = none ↔
      ∀ i, ∀ hi : i < P.verts.length, ¬ ReachableIn G S v (P.verts[i]'hi) := by
  classical
  unfold firstReach
  split_ifs with h
  · constructor
    · intro h'; simp at h'
    · intro hall; exfalso; rcases h with ⟨i, hi, hr⟩; exact hall i hi hr
  · constructor
    · intro _ i hi hr; exact h ⟨i, hi, hr⟩
    · intro _; rfl

lemma lastReach_eq_some_iff {P : DirectedPath G} {S : Set V} {v : V} {i : ℕ} :
    P.lastReach S v = some i ↔
      ∃ hi : i < P.verts.length, ReachableIn G S (P.verts[i]'hi) v ∧
        ∀ j, ∀ hj : j < P.verts.length, ReachableIn G S (P.verts[j]'hj) v → j ≤ i := by
  classical
  unfold lastReach
  split_ifs with h
  · constructor
    · intro heq
      have hfind := Option.some.inj heq
      subst hfind
      obtain ⟨hi, hr⟩ := Nat.find_spec h
      refine ⟨hi, hr, fun j hj hrj ↦ ?_⟩
      have hle : Nat.find h ≤ P.verts.length - 1 - j := by
        refine Nat.find_min' h ⟨by omega, ?_⟩
        have heq' : P.verts.length - 1 - (P.verts.length - 1 - j) = j := by omega
        simpa [heq'] using hrj
      omega
    · rintro ⟨hi, hr, hmax⟩
      congr 1
      obtain ⟨hi', hr'⟩ := Nat.find_spec h
      have h1 : P.verts.length - 1 - Nat.find h ≤ i := hmax _ hi' hr'
      have h2 : Nat.find h ≤ P.verts.length - 1 - i := by
        refine Nat.find_min' h ⟨by omega, ?_⟩
        have heq' : P.verts.length - 1 - (P.verts.length - 1 - i) = i := by omega
        simpa [heq'] using hr
      omega
  · constructor
    · intro h'; simp at h'
    · rintro ⟨hi, hr, _⟩
      exfalso
      refine h ⟨P.verts.length - 1 - i, by omega, ?_⟩
      have heq' : P.verts.length - 1 - (P.verts.length - 1 - i) = i := by omega
      simpa [heq'] using hr

lemma lastReach_eq_none_iff {P : DirectedPath G} {S : Set V} {v : V} :
    P.lastReach S v = none ↔
      ∀ i, ∀ hi : i < P.verts.length, ¬ ReachableIn G S (P.verts[i]'hi) v := by
  classical
  unfold lastReach
  split_ifs with h
  · constructor
    · intro h'; simp at h'
    · intro hall; exfalso; rcases h with ⟨k, hk, hr⟩; exact hall _ hk hr
  · constructor
    · intro _ i hi hr
      refine h ⟨P.verts.length - 1 - i, by omega, ?_⟩
      have heq' : P.verts.length - 1 - (P.verts.length - 1 - i) = i := by omega
      simpa [heq'] using hr
    · intro _; rfl

/-- Fundamental Thorup path-crossing characterization: when `P ⊆ S`, `s` reaches `t` in `G[S]`
through some vertex of `P` if and only if $\mathsf{first}_S(s, P) \le_P \mathsf{last}_S(t, P)$. -/
theorem firstReach_le_lastReach_iff {P : DirectedPath G} {S : Set V}
    (hPS : P.vertSet ⊆ S) {s t : V} :
    OptLe (P.firstReach S s) (P.lastReach S t) ↔
      ∃ x ∈ P.vertSet, ReachableIn G S s x ∧ ReachableIn G S x t := by
  constructor
  · rintro ⟨i, j, hi, hj, hij⟩
    obtain ⟨hi_lt, hsi, _⟩ := firstReach_eq_some_iff.mp hi
    obtain ⟨hj_lt, hjt, _⟩ := lastReach_eq_some_iff.mp hj
    have hpath : ReachableIn G S (P.verts[i]'hi_lt) (P.verts[j]'hj_lt) :=
      P.reachableIn_of_le hij hj_lt (fun k hk _ _ ↦ hPS (List.getElem_mem hk))
    exact ⟨P.verts[i]'hi_lt, List.getElem_mem hi_lt, hsi, hpath.trans hjt⟩
  · rintro ⟨x, hx, hsx, hxt⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hf : (P.firstReach S s).isSome := by
      cases h : P.firstReach S s with
      | none => exact ((firstReach_eq_none_iff.mp h) k hk hsx).elim
      | some _ => rfl
    have hl : (P.lastReach S t).isSome := by
      cases h : P.lastReach S t with
      | none => exact ((lastReach_eq_none_iff.mp h) k hk hxt).elim
      | some _ => rfl
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hf
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hl
    have h1 := (firstReach_eq_some_iff.mp hi).2.2 k hk hsx
    have h2 := (lastReach_eq_some_iff.mp hj).2.2 k hk hxt
    exact ⟨i, j, hi, hj, le_trans h1 h2⟩

/-- Generalization of `firstReach_le_lastReach_iff` with two possibly different subgraphs `S₁, S₂`
whose intersection with `P` is all of `P` (used in Section 3.1 with `S₁ = G \ {f}` and
`S₂ = H`). -/
theorem firstReach_le_lastReach_two_sets_iff {P : DirectedPath G} {S₁ S₂ : Set V}
    (hPS₂ : P.vertSet ⊆ S₂) {s t : V} :
    OptLe (P.firstReach S₁ s) (P.lastReach S₂ t) ↔
      ∃ x ∈ P.vertSet, ReachableIn G S₁ s x ∧ ReachableIn G S₂ x t := by
  constructor
  · rintro ⟨i, j, hi, hj, hij⟩
    obtain ⟨hi_lt, hsi, _⟩ := firstReach_eq_some_iff.mp hi
    obtain ⟨hj_lt, hjt, _⟩ := lastReach_eq_some_iff.mp hj
    have hpath : ReachableIn G S₂ (P.verts[i]'hi_lt) (P.verts[j]'hj_lt) :=
      P.reachableIn_of_le hij hj_lt (fun k hk _ _ ↦ hPS₂ (List.getElem_mem hk))
    exact ⟨P.verts[i]'hi_lt, List.getElem_mem hi_lt, hsi, hpath.trans hjt⟩
  · rintro ⟨x, hx, hsx, hxt⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hf : (P.firstReach S₁ s).isSome := by
      cases h : P.firstReach S₁ s with
      | none => exact ((firstReach_eq_none_iff.mp h) k hk hsx).elim
      | some _ => rfl
    have hl : (P.lastReach S₂ t).isSome := by
      cases h : P.lastReach S₂ t with
      | none => exact ((lastReach_eq_none_iff.mp h) k hk hxt).elim
      | some _ => rfl
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hf
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hl
    have h1 := (firstReach_eq_some_iff.mp hi).2.2 k hk hsx
    have h2 := (lastReach_eq_some_iff.mp hj).2.2 k hk hxt
    exact ⟨i, j, hi, hj, le_trans h1 h2⟩

/-- Monotonicity of `firstReach` under reachability: if `u` reaches `v` in `G[S]` and `v` reaches
`P` at index `j`, then `firstReach S u` exists and is `≤ j`. -/
lemma firstReach_le_of_reachableIn {P : DirectedPath G} {S : Set V} {u v : V} {j : ℕ}
    (huv : ReachableIn G S u v) (hv : P.firstReach S v = some j) :
    ∃ i, P.firstReach S u = some i ∧ i ≤ j := by
  obtain ⟨hj_lt, hvj, _⟩ := firstReach_eq_some_iff.mp hv
  have huj : ReachableIn G S u (P.verts[j]'hj_lt) := huv.trans hvj
  cases hu : P.firstReach S u with
  | none => exact ((firstReach_eq_none_iff.mp hu) j hj_lt huj).elim
  | some i => exact ⟨i, rfl, (firstReach_eq_some_iff.mp hu).2.2 j hj_lt huj⟩

/-- Section 3.1 invariance (`main.tex` L259): if `first_G(s, P) ≠ first_G(f, P)`, then no
shortest-index path from `s` to `first_G(s, P)` can visit `f`, so
`first_{G \ {f}}(s, P) = first_G(s, P)`. -/
theorem firstReach_avoid_eq_of_ne {P : DirectedPath G} {s f : V}
    (hne : P.firstReach Set.univ s ≠ P.firstReach Set.univ f) :
    P.firstReach ({f}ᶜ : Set V) s = P.firstReach Set.univ s := by
  cases hs : P.firstReach Set.univ s with
  | none =>
    rw [firstReach_eq_none_iff] at hs ⊢
    intro i hi hr
    exact hs i hi (hr.mono_set (Set.subset_univ _))
  | some i =>
    rw [firstReach_eq_some_iff]
    obtain ⟨hi_lt, hsi, hmin⟩ := firstReach_eq_some_iff.mp hs
    refine ⟨hi_lt, ?_, fun j hj hrj ↦ hmin j hj (hrj.mono_set (Set.subset_univ _))⟩
    obtain ⟨l, hch, hh, hl, _⟩ := reachableIn_iff_exists_list.mp hsi
    rw [reachableIn_iff_exists_list]
    refine ⟨l, hch, hh, hl, fun v hv hvf ↦ ?_⟩
    have hveq : v = f := hvf
    subst hveq
    obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem hv
    have hsf : ReachableIn G Set.univ s v := by
      rw [reachableIn_iff_exists_list]
      refine ⟨l.take (k + 1), ?_, ?_, ?_, fun _ _ ↦ trivial⟩
      · rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm
        simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hk)] at hm
        simp only [List.getElem_take]
        exact hch m (by omega)
      · rw [List.head?_take, ite_eq_right_iff.mpr (fun h' ↦ by omega), hh]
      · have hlen : (l.take (k + 1)).length = k + 1 := by
          rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
        rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by omega : k < (l.take (k + 1)).length),
          List.getElem_take, hlk]
    have hfi : ReachableIn G Set.univ v (P.verts[i]'hi_lt) := by
      rw [reachableIn_iff_exists_list]
      refine ⟨l.drop k, ?_, ?_, ?_, fun _ _ ↦ trivial⟩
      · rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm
        simp only [List.length_drop] at hm
        simp only [List.getElem_drop]
        simpa [Nat.add_assoc] using hch (k + m) (by omega)
      · rw [List.head?_drop, List.getElem?_eq_getElem hk, hlk]
      · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun h' ↦ by omega), hl]
    cases hf : P.firstReach Set.univ v with
    | none => exact (firstReach_eq_none_iff.mp hf) i hi_lt hfi
    | some j =>
      have hji : j ≤ i := (firstReach_eq_some_iff.mp hf).2.2 i hi_lt hfi
      obtain ⟨i', hi', hi'j⟩ := firstReach_le_of_reachableIn hsf hf
      rw [hs] at hi'
      have hii' : i = i' := Option.some.inj hi'
      have hij : i ≤ j := hii' ▸ hi'j
      have heq : i = j := le_antisymm hij hji
      exact hne (by rw [hs, hf, heq])

/-- Relating `lastReach` on `P` in `G` to `firstReach` on `P.reverse` in `revDigraph G`. -/
lemma lastReach_eq_map_firstReach_reverse (P : DirectedPath G) (S : Set V) (v : V) :
    P.lastReach S v = (P.reverse.firstReach S v).map (fun k ↦ P.verts.length - 1 - k) := by
  cases h : P.reverse.firstReach S v with
  | none =>
    simp only [Option.map_none]
    rw [firstReach_eq_none_iff] at h
    rw [lastReach_eq_none_iff]
    intro i hi hr
    have hrev : ReachableIn (revDigraph G) S v (P.reverse.verts[P.verts.length - 1 - i]'(by
        simp [reverse]; omega)) := by
      simp only [reverse, List.getElem_reverse]
      have hidx : P.verts.length - 1 - (P.verts.length - 1 - i) = i := by omega
      simpa [hidx] using reachableIn_revDigraph_iff.mpr hr
    exact h (P.verts.length - 1 - i) (by simp [reverse]; omega) hrev
  | some k =>
    simp only [Option.map_some]
    obtain ⟨hk_lt, hvk, hmin⟩ := firstReach_eq_some_iff.mp h
    simp only [reverse, List.length_reverse] at hk_lt
    rw [lastReach_eq_some_iff]
    refine ⟨by omega, ?_, fun j hj hrj ↦ ?_⟩
    · have := reachableIn_revDigraph_iff.mp hvk
      simpa [reverse, List.getElem_reverse] using this
    · have hrev : ReachableIn (revDigraph G) S v (P.reverse.verts[P.verts.length - 1 - j]'(by
          simp [reverse]; omega)) := by
        simp only [reverse, List.getElem_reverse]
        have hidx : P.verts.length - 1 - (P.verts.length - 1 - j) = j := by omega
        simpa [hidx] using reachableIn_revDigraph_iff.mpr hrj
      have hle := hmin (P.verts.length - 1 - j) (by simp [reverse]; omega) hrev
      omega

end DirectedPath

end DirectedPaths

section LabelingSpec

/-- Universal encoding of three vertex labels `(L_s, L_t, L_f)` as a single bitstring via
`CslibFrontier`'s canonical `encPair` and `encBits`. -/
def encThreeLabels : (List Bool × List Bool × List Bool) ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)

lemma encThreeLabels_eq :
    encThreeLabels =
      Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
  rfl

/-- A universal fault-tolerant reachability labeling scheme for directed planar graphs with
polylogarithmic label size and polylogarithmic query time (both on a deterministic multi-tape
Turing machine and, via `Cslib.WordRAM`, on a Word RAM). -/
structure PolylogFTReachabilityScheme where
  /-- Universal decoder taking the bitstring labels of `(s, t, f)`. -/
  decode : List Bool × List Bool × List Bool → Bool
  /-- Polylogarithmic label-size multiplicative constant. -/
  sizeConst : ℕ
  /-- Polylogarithmic label-size exponent on `Nat.log 2 |V| + 2`. -/
  sizeExp : ℕ
  /-- The universal decoder runs in polynomial time in the bit-length of the 3 labels
  (hence polylogarithmic time in `|V|` whenever labels have polylogarithmic length). -/
  decode_polyTime :
    Turing.MultiTapeTM.ComputableInPolyTime decode encThreeLabels Turing.MultiTapeTM.encBool
  /-- Every finite directed planar graph admits a vertex labeling of polylogarithmic bit-length
  whose triples decode exactly to fault-tolerant reachability `FTReachable G s t f`. -/
  exists_labeling :
    ∀ {V : Type} [Fintype V] (G : Digraph V),
      IsDirectedPlanar G →
      ∃ label : V → List Bool,
        (∀ v : V, (label v).length ≤ sizeConst * (Nat.log 2 (Fintype.card V) + 2) ^ sizeExp) ∧
        (∀ s t f : V, decode (label s, label t, label f) = true ↔ FTReachable G s t f)

end LabelingSpec

end Papers.arxiv_2307_07222
