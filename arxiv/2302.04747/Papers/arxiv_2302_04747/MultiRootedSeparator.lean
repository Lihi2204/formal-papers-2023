module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.DirectedSeparator

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Multi-Rooted Structured Planar Separator (Lemma 12, Parts (a)–(b))

This module formalizes the structural core of Lemma 12 of Friggstad and Mousavi
(`arXiv:2302.04747`): given a planar MR-DST instance `I` and pairwise vertex-disjoint shortest-path
arborescences `A_r` covering all vertices of `I.graph`, there exists a multi-rooted partial
arborescence `T = F ∪ (⋃_{r ∈ usedRoots} T_r)` such that:

* **(a)** Every active component `T_r` is a sub-arborescence of `A_r` rooted at `r` spanned by at
  most four marked vertices (hence a union of at most four shortest dipaths from `r`, with cost at
  most `4 · max_v d(R, v)`).
* **(b)** Every weakly connected component of `G \ V(T)` contains at most `|X| / 2` terminals.

Part (c) (merged solution feasibility and exact cost) is attached in `Subinstances.lean` via
Lemma 11.

## Main results

* `Papers.arxiv_2302_04747.exists_spanningTree_extending_arborescences`: extends a spanning
  family of pairwise vertex-disjoint partial arborescences in a weakly connected graph to an
  undirected `SpanningTree`.
* `Papers.arxiv_2302_04747.multiRooted_structured_separator_core`: Lemma 12 parts (a) and (b),
  including full handling of weakly disconnected planar instances.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph
open scoped List

/-! ### Undirected Walk Splitting and Reversal Lemmas -/

/-- The two endpoints of a dart match the two endpoints of its underlying edge. -/
private theorem dart_endpoints {G : Graph} (d : Dart G) :
    (d.vertex = (G.edges[d.1]).1 ∧ d.reverse.vertex = (G.edges[d.1]).2) ∨
    (d.vertex = (G.edges[d.1]).2 ∧ d.reverse.vertex = (G.edges[d.1]).1) := by
  have hve := Dart.edge_eq_vertices (G := G) d.1
  rcases d with ⟨e, _ | _⟩
  · exact Or.inl ⟨(congrArg Prod.fst hve).symm, (congrArg Prod.snd hve).symm⟩
  · exact Or.inr ⟨(congrArg Prod.snd hve).symm, (congrArg Prod.fst hve).symm⟩

/-- Local exposed reversal of an undirected walk. -/
private def revUWalk {G : Graph} (p : List (Dart G)) : List (Dart G) :=
  (p.map Dart.reverse).reverse

/-- Double reversal of an undirected walk is the identity. -/
private theorem revUWalk_revUWalk {G : Graph} (p : List (Dart G)) :
    revUWalk (revUWalk p) = p := by
  simp only [revUWalk, List.map_reverse, List.reverse_reverse, List.map_map]
  have hid : (Dart.reverse (G := G) ∘ Dart.reverse) = id := by
    funext d; exact Dart.reverse_reverse d
  rw [hid, List.map_id]

/-- Reversing a concatenated undirected walk reverses and swaps the two parts. -/
private theorem revUWalk_append {G : Graph} (p q : List (Dart G)) :
    revUWalk (p ++ q) = revUWalk q ++ revUWalk p := by
  simp [revUWalk, List.map_append, List.reverse_append]

/-- Reversing an undirected walk reverses its endpoints. -/
private theorem IsUWalk.toRevUWalk {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUWalk G F u v p) :
    IsUWalk G F v u (revUWalk p) := by
  induction p generalizing u with
  | nil => rw [isUWalk_nil] at hp; subst hp; simp [revUWalk]
  | cons d ds ih =>
    rw [isUWalk_cons] at hp
    rcases hp with ⟨hd, hsrc, hrest⟩
    have hrev_cons : revUWalk (d :: ds) = revUWalk ds ++ [d.reverse] := by simp [revUWalk]
    rw [hrev_cons]
    refine (ih hrest).append ?_
    rw [isUWalk_cons, isUWalk_nil]
    exact ⟨hd, rfl, by simpa [Dart.reverse_reverse] using hsrc⟩

/-- Vertices of a concatenated undirected walk: `uwalkVertices G u (p ++ q)`. -/
private theorem uwalkVertices_append_eq {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p q : List (Dart G)} (hp : IsUWalk G F u v p) :
    uwalkVertices G u (p ++ q) = (uwalkVertices G u p).dropLast ++ uwalkVertices G v q := by
  induction p generalizing u with
  | nil => rw [isUWalk_nil] at hp; subst hp; simp
  | cons d ds ih =>
    rw [isUWalk_cons] at hp
    have hne : uwalkVertices G d.reverse.vertex ds ≠ [] := by cases ds <;> simp
    simp only [List.cons_append, uwalkVertices_cons, List.dropLast_cons_of_ne_nil hne]
    exact congrArg (u :: ·) (ih hp.2.2)

/-- Vertices of a reversed undirected walk equal the reversed vertex list. -/
private theorem uwalkVertices_revUWalk {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUWalk G F u v p) :
    uwalkVertices G v (revUWalk p) = (uwalkVertices G u p).reverse := by
  induction p generalizing u with
  | nil => rw [isUWalk_nil] at hp; subst hp; simp [revUWalk]
  | cons d ds ih =>
    rw [isUWalk_cons] at hp
    rcases hp with ⟨hd, hsrc, hrest⟩
    have hrev_cons : revUWalk (d :: ds) = revUWalk ds ++ [d.reverse] := by simp [revUWalk]
    rw [hrev_cons, uwalkVertices_append_eq hrest.toRevUWalk, ih hrest]
    have hne_rev : (uwalkVertices G d.reverse.vertex ds).reverse ≠ [] := by cases ds <;> simp
    have hgl : (uwalkVertices G d.reverse.vertex ds).reverse.getLast hne_rev =
        d.reverse.vertex := by
      have hstart : (uwalkVertices G d.reverse.vertex ds).head? = some d.reverse.vertex := by
        cases ds <;> simp
      have hlast_rev : (uwalkVertices G d.reverse.vertex ds).reverse.getLast? =
          some d.reverse.vertex := by rw [List.getLast?_reverse]; exact hstart
      rw [List.getLast?_eq_some_getLast hne_rev] at hlast_rev
      exact Option.some.inj hlast_rev
    have hdecomp := List.dropLast_append_getLast hne_rev
    rw [hgl] at hdecomp
    simp only [uwalkVertices_cons, uwalkVertices_nil, Dart.reverse_reverse, hsrc, List.reverse_cons]
    calc (uwalkVertices G d.reverse.vertex ds).reverse.dropLast ++ [d.reverse.vertex, u]
        = ((uwalkVertices G d.reverse.vertex ds).reverse.dropLast ++ [d.reverse.vertex]) ++
            [u] := by simp
      _ = (uwalkVertices G d.reverse.vertex ds).reverse ++ [u] := by rw [hdecomp]

/-- Reversing a simple undirected path gives a simple undirected path. -/
private theorem IsUPath.toRevUWalk {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUPath G F u v p) :
    IsUPath G F v u (revUWalk p) :=
  IsUPath.mk hp.isUWalk.toRevUWalk
    (by rw [uwalkVertices_revUWalk hp.isUWalk]; exact List.nodup_reverse.mpr hp.nodup_vertices)

/-- Monotonicity of `IsUWalk` with respect to the allowed edge set. -/
private theorem IsUWalk.mono {G : Graph} {F₁ F₂ : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hsub : F₁ ⊆ F₂) (hp : IsUWalk G F₁ u v p) : IsUWalk G F₂ u v p := by
  induction p generalizing u with
  | nil => rw [isUWalk_nil] at hp ⊢; exact hp
  | cons d ds ih =>
    rw [isUWalk_cons] at hp ⊢
    exact ⟨hsub hp.1, hp.2.1, ih hp.2.2⟩

/-- Splitting a simple undirected path at its first vertex in a target set `S`. -/
private theorem split_isUPath_first {G : Graph} {F : Finset (Fin G.edges.length)} {s t : ℕ}
    {p : List (Dart G)} (hp : IsUPath G F s t p) {S : Finset ℕ}
    (hinter : ∃ x ∈ uwalkVertices G s p, x ∈ S) :
    ∃ (a : ℕ) (p₁ p₂ : List (Dart G)),
      a ∈ S ∧ p = p₁ ++ p₂ ∧ IsUPath G F s a p₁ ∧ IsUPath G F a t p₂ ∧
      ∀ x ∈ uwalkVertices G s p₁, x ∈ S → x = a := by
  induction p generalizing s with
  | nil =>
    obtain ⟨x, hxm, hxS⟩ := hinter
    simp only [uwalkVertices_nil, List.mem_singleton] at hxm
    subst hxm
    exact ⟨x, [], [], hxS, rfl, IsUPath.mk (by simp) (by simp), hp,
      fun y hy _ => by simpa using hy⟩
  | cons d ds ih =>
    by_cases hsS : s ∈ S
    · exact ⟨s, [], d :: ds, hsS, rfl, IsUPath.mk (by simp) (by simp), hp,
        fun y hy _ => by simpa using hy⟩
    · have hw := hp.isUWalk; rw [isUWalk_cons] at hw
      rcases hw with ⟨hd, hsrc, hrest⟩
      have hnd := hp.nodup_vertices; rw [uwalkVertices_cons, List.nodup_cons] at hnd
      have hinter' : ∃ x ∈ uwalkVertices G d.reverse.vertex ds, x ∈ S := by
        obtain ⟨x, hxm, hxS⟩ := hinter; rw [uwalkVertices_cons] at hxm
        rcases List.mem_cons.mp hxm with rfl | hxm'
        · exact (hsS hxS).elim
        · exact ⟨x, hxm', hxS⟩
      obtain ⟨a, q₁, q₂, haS, hds, hq₁, hq₂, hfirst⟩ := ih (IsUPath.mk hrest hnd.2) hinter'
      have hs_not_q₁ : s ∉ uwalkVertices G d.reverse.vertex q₁ := by
        intro hmem; apply hnd.1
        rw [hds, uwalkVertices_append_eq hq₁.isUWalk, List.mem_append]
        by_cases hlast : s = a
        · subst hlast; exact Or.inr (start_mem_uwalkVertices G _ _)
        · have hne_q₁ : uwalkVertices G d.reverse.vertex q₁ ≠ [] := by cases q₁ <;> simp
          have hgl : (uwalkVertices G d.reverse.vertex q₁).getLast hne_q₁ = a := by
            have hgl? : (uwalkVertices G d.reverse.vertex q₁).getLast? = some a := by
              rw [← List.head?_reverse, ← uwalkVertices_revUWalk hq₁.isUWalk]
              cases revUWalk q₁ <;> simp
            rw [List.getLast?_eq_some_getLast hne_q₁] at hgl?
            exact Option.some.inj hgl?
          have hdec := List.dropLast_append_getLast hne_q₁
          rw [← hdec, List.mem_append, List.mem_singleton, hgl] at hmem
          exact Or.inl (hmem.resolve_right hlast)
      refine ⟨a, d :: q₁, q₂, haS, by simp [hds],
        IsUPath.mk (by rw [isUWalk_cons]; exact ⟨hd, hsrc, hq₁.isUWalk⟩)
          (by rw [uwalkVertices_cons]; exact List.nodup_cons.mpr ⟨hs_not_q₁, hq₁.nodup_vertices⟩),
        hq₂, ?_⟩
      intro x hx hxS
      rw [uwalkVertices_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (hsS hxS).elim
      · exact hfirst x hx' hxS

/-- Splitting a simple undirected path at both its first and last vertices in `S`. -/
private theorem split_isUPath_first_last {G : Graph} {F : Finset (Fin G.edges.length)} {s t : ℕ}
    {p : List (Dart G)} (hp : IsUPath G F s t p) {S : Finset ℕ}
    (hinter : ∃ x ∈ uwalkVertices G s p, x ∈ S) :
    ∃ (a b : ℕ) (p₁ p₂ p₃ : List (Dart G)),
      a ∈ S ∧ b ∈ S ∧ p = p₁ ++ p₂ ++ p₃ ∧
      IsUPath G F s a p₁ ∧ IsUPath G F a b p₂ ∧ IsUPath G F b t p₃ ∧
      (∀ x ∈ uwalkVertices G s p₁, x ∈ S → x = a) ∧
      (∀ x ∈ uwalkVertices G b p₃, x ∈ S → x = b) := by
  obtain ⟨a, p₁, prest, haS, hp_eq, hp₁, hprest, hfirst⟩ := split_isUPath_first hp hinter
  have hinter_rev : ∃ x ∈ uwalkVertices G t (revUWalk prest), x ∈ S := by
    refine ⟨a, ?_, haS⟩
    rw [uwalkVertices_revUWalk hprest.isUWalk, List.mem_reverse]
    exact start_mem_uwalkVertices G _ _
  obtain ⟨b, q₁, q₂, hbS, hrev_eq, hq₁, hq₂, hlast_rev⟩ :=
    split_isUPath_first hprest.toRevUWalk hinter_rev
  let p₂ := revUWalk q₂
  let p₃ := revUWalk q₁
  have hprest_eq : prest = p₂ ++ p₃ := by
    calc prest = revUWalk (revUWalk prest) := (revUWalk_revUWalk prest).symm
      _ = revUWalk (q₁ ++ q₂) := by rw [hrev_eq]
      _ = p₂ ++ p₃ := revUWalk_append q₁ q₂
  refine ⟨a, b, p₁, p₂, p₃, haS, hbS, by rw [hp_eq, hprest_eq, List.append_assoc],
    hp₁, hq₂.toRevUWalk, hq₁.toRevUWalk, hfirst, ?_⟩
  intro x hx hxS
  have hx' : x ∈ uwalkVertices G t q₁ := by
    have hq₁_eq : q₁ = revUWalk p₃ := (revUWalk_revUWalk q₁).symm
    rw [hq₁_eq, uwalkVertices_revUWalk hq₁.toRevUWalk.isUWalk, List.mem_reverse]
    exact hx
  exact hlast_rev x hx' hxS

/-! ### Extending Spanning Disjoint Arborescences to a Spanning Tree -/

/-- Every edge of `Aedges` stays within a single component `(A r hr).verts`, so weak reachability
using only `Aedges` preserves membership in `(A r hr).verts`. -/
private theorem weaklyReachable_arbUnion_same_comp {G : Graph} {roots : Finset ℕ}
    (A : ∀ r ∈ roots, PartialArborescence G r)
    (hdisj : ∀ r₁ (h₁ : r₁ ∈ roots) r₂ (h₂ : r₂ ∈ roots), r₁ ≠ r₂ →
      Disjoint (A r₁ h₁).verts (A r₂ h₂).verts)
    {r : ℕ} (hr : r ∈ roots) {u v : ℕ}
    (hu : u ∈ (A r hr).verts)
    (hreach : WeaklyReachable G (roots.attach.biUnion fun x => (A x.1 x.2).edges) u v) :
    v ∈ (A r hr).verts := by
  rw [weaklyReachable_iff] at hreach
  induction hreach with
  | refl => exact hu
  | @tail y z _ hyz ih =>
    rw [weakAdj_iff] at hyz
    rcases hyz with ⟨e, he, hdir⟩
    obtain ⟨⟨r', hr'⟩, -, her'⟩ := Finset.mem_biUnion.mp he
    have he_in := (A r' hr').edges_in e her'
    have hyr' : y ∈ (A r' hr').verts := by
      rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ he_in.1
      · exact h2 ▸ he_in.2
    have hzr' : z ∈ (A r' hr').verts := by
      rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ he_in.2
      · exact h1 ▸ he_in.1
    have hreq : r' = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj r' hr' r hr hne) hyr' ih
    subst hreq
    exact hzr'

/-- Extending a spanning family of pairwise vertex-disjoint partial arborescences in a weakly
connected graph `G` to an undirected `SpanningTree G r₁` by adding `roots.card - 1` connecting
edges `F'` disjoint from `⋃ E(A_r)`. -/
theorem exists_spanningTree_extending_arborescences {G : Graph} (hG : ValidGraph G)
    {roots : Finset ℕ} (hroots_sub : ∀ r ∈ roots, r ∈ G.vertices)
    (A : ∀ r ∈ roots, PartialArborescence G r)
    (hdisj : ∀ r₁ (h₁ : r₁ ∈ roots) r₂ (h₂ : r₂ ∈ roots), r₁ ≠ r₂ →
      Disjoint (A r₁ h₁).verts (A r₂ h₂).verts)
    (hcov : ∀ v ∈ G.vertices, ∃ r, ∃ hr : r ∈ roots, v ∈ (A r hr).verts)
    {r₁ : ℕ} (hr₁ : r₁ ∈ roots)
    (hconn : ∀ v ∈ G.vertices, WeaklyReachable G Finset.univ r₁ v) :
    ∃ (F' : Finset (Fin G.edges.length)) (T' : SpanningTree G r₁),
      Disjoint F' (roots.attach.biUnion fun x => (A x.1 x.2).edges) ∧
      T'.edges = F' ∪ (roots.attach.biUnion fun x => (A x.1 x.2).edges) := by
  classical
  let Aedges : Finset (Fin G.edges.length) := roots.attach.biUnion fun x => (A x.1 x.2).edges
  -- Cardinality identity: `Aedges.card + roots.card = (vertexFinset G).card`.
  have hAedges_card : Aedges.card + roots.card = (vertexFinset G).card := by
    have hE_disj : Set.PairwiseDisjoint (roots.attach : Set {r // r ∈ roots})
        (fun x => (A x.1 x.2).edges) := by
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e hex hey
      have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      exact Finset.disjoint_left.mp (hdisj x.1 x.2 y.1 y.2 hne)
        ((A x.1 x.2).edges_in e hex).1 ((A y.1 y.2).edges_in e hey).1
    have hV_disj : Set.PairwiseDisjoint (roots.attach : Set {r // r ∈ roots})
        (fun x => (A x.1 x.2).verts) := by
      intro x _ y _ hxy
      exact hdisj x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h))
    have hV_eq : roots.attach.biUnion (fun x => (A x.1 x.2).verts) = vertexFinset G := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, mem_vertexFinset]
      exact ⟨fun ⟨r, hr, hvr⟩ => (A r hr).verts_sub v hvr, fun hv => hcov v hv⟩
    have hE_sum : Aedges.card = ∑ x ∈ roots.attach, (A x.1 x.2).edges.card :=
      Finset.card_biUnion hE_disj
    have hV_sum : (vertexFinset G).card = ∑ x ∈ roots.attach, (A x.1 x.2).verts.card := by
      rw [← hV_eq]; exact Finset.card_biUnion hV_disj
    have hroot_sum : roots.card = ∑ _x ∈ roots.attach, (1 : ℕ) := by
      simp
    rw [hE_sum, hV_sum, hroot_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => (A x.1 x.2).card_edges_add_one
  -- Invariant: `m` components remaining (`1 ≤ m ≤ roots.card`) using `roots.card - m` extra edges.
  have hstep : ∀ k : ℕ, k < roots.card →
      ∃ (F' : Finset (Fin G.edges.length)) (R : Finset ℕ),
        Disjoint F' Aedges ∧ F'.card = k ∧ R ⊆ roots ∧ R.card + k = roots.card ∧
        (∀ r ∈ roots, ∃ r' ∈ R, WeaklyReachable G (F' ∪ Aedges) r' r) ∧
        (∀ a ∈ R, ∀ b ∈ R, WeaklyReachable G (F' ∪ Aedges) a b → a = b) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, roots, Finset.disjoint_empty_left _, rfl, Finset.Subset.refl _, by simp,
        fun r hr => ⟨r, hr, WeaklyReachable.refl _ _ _⟩, ?_⟩
      intro a ha b hb hab
      rw [Finset.empty_union] at hab
      have hbA : b ∈ (A a ha).verts :=
        weaklyReachable_arbUnion_same_comp A hdisj ha (A a ha).root_mem hab
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj a ha b hb hne) hbA (A b hb).root_mem
    | succ k ih =>
      intro hk
      obtain ⟨F', R, hdisjF, hFcard, hRsub, hRcard, hRcov, hRuniq⟩ := ih (by omega)
      have hRge2 : 2 ≤ R.card := by omega
      obtain ⟨r₀, hr₀R, r₂, hr₂R, hr₀₂⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
      let E' := F' ∪ Aedges
      let C : Finset ℕ := (vertexFinset G).filter fun v => WeaklyReachable G E' r₀ v
      have hr₀C : r₀ ∈ C := Finset.mem_filter.mpr
        ⟨mem_vertexFinset.mpr (hroots_sub r₀ (hRsub hr₀R)), WeaklyReachable.refl _ _ _⟩
      have hr₂NotC : r₂ ∉ C := fun h => hr₀₂ (hRuniq r₀ hr₀R r₂ hr₂R (Finset.mem_filter.mp h).2)
      -- Since `G` is weakly connected, find an edge crossing between `C` and `V \ C`.
      have hcross : ∃ e : Fin G.edges.length,
          ((G.edges[e]).1 ∈ C ∧ (G.edges[e]).2 ∉ C) ∨
          ((G.edges[e]).1 ∉ C ∧ (G.edges[e]).2 ∈ C) := by
        have hpath : WeaklyReachable G Finset.univ r₀ r₂ :=
          (hconn r₀ (hroots_sub r₀ (hRsub hr₀R))).symm.trans
            (hconn r₂ (hroots_sub r₂ (hRsub hr₂R)))
        rw [weaklyReachable_iff] at hpath
        have hfind : ∀ {x y : ℕ}, Relation.ReflTransGen (WeakAdj G Finset.univ) x y →
            x ∈ C → y ∉ C →
            ∃ e : Fin G.edges.length,
              ((G.edges[e]).1 ∈ C ∧ (G.edges[e]).2 ∉ C) ∨
              ((G.edges[e]).1 ∉ C ∧ (G.edges[e]).2 ∈ C) := by
          intro x y hxy hxC hyNotC
          induction hxy with
          | refl => exact (hyNotC hxC).elim
          | @tail a b _ hab ihw =>
            by_cases haC : a ∈ C
            · rw [weakAdj_iff] at hab
              rcases hab with ⟨e, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact ⟨e, Or.inl ⟨h1.symm ▸ haC, h2.symm ▸ hyNotC⟩⟩
              · exact ⟨e, Or.inr ⟨h1.symm ▸ hyNotC, h2.symm ▸ haC⟩⟩
            · exact ihw haC
        exact hfind hpath hr₀C hr₂NotC
      obtain ⟨e, he_cross⟩ := hcross
      have heNotE' : e ∉ E' := by
        intro heE'
        have hadj : WeaklyReachable G E' (G.edges[e]).1 (G.edges[e]).2 := by
          rw [weaklyReachable_iff]
          exact Relation.ReflTransGen.single
            (by rw [weakAdj_iff]; exact ⟨e, heE', Or.inl ⟨rfl, rfl⟩⟩)
        rcases he_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (Finset.mem_filter.mpr
            ⟨mem_vertexFinset.mpr (hG.endpoints_mem e).2, (Finset.mem_filter.mp h1).2.trans hadj⟩)
        · exact h1 (Finset.mem_filter.mpr
            ⟨mem_vertexFinset.mpr (hG.endpoints_mem e).1,
              (Finset.mem_filter.mp h2).2.trans hadj.symm⟩)
      have heNotF' : e ∉ F' := fun h => heNotE' (Finset.mem_union_left _ h)
      have heNotA : e ∉ Aedges := fun h => heNotE' (Finset.mem_union_right _ h)
      -- Let `wIn ∈ C` and `wOut ∉ C` be the two endpoints of `e`.
      let wIn : ℕ := if (G.edges[e]).1 ∈ C then (G.edges[e]).1 else (G.edges[e]).2
      let wOut : ℕ := if (G.edges[e]).1 ∈ C then (G.edges[e]).2 else (G.edges[e]).1
      have hwInC : wIn ∈ C := by
        dsimp only [wIn]
        split_ifs with h
        · exact h
        · rcases he_cross with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (h h1).elim
          · exact h2
      have hwOutNotC : wOut ∉ C := by
        dsimp only [wOut]
        split_ifs with h
        · rcases he_cross with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact (h1 h).elim
        · exact h
      have hwOutV : wOut ∈ G.vertices := by
        dsimp only [wOut]; split_ifs
        · exact (hG.endpoints_mem e).2
        · exact (hG.endpoints_mem e).1
      have hreach_e : WeaklyReachable G (insert e E') wIn wOut := by
        rw [weaklyReachable_iff]
        refine Relation.ReflTransGen.single ?_
        rw [weakAdj_iff]
        refine ⟨e, Finset.mem_insert_self e E', ?_⟩
        dsimp only [wIn, wOut]
        split_ifs
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      -- Find the representative `rOut ∈ R` of `wOut`.
      obtain ⟨r_w, hr_w, hwOutA⟩ := hcov wOut hwOutV
      obtain ⟨rOut, hrOutR, hrOut_rw⟩ := hRcov r_w hr_w
      have hrw_wOut : WeaklyReachable G E' r_w wOut :=
        ((A r_w hr_w).weaklyReachable hwOutA).mono
          (fun x hx => Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨r_w, hr_w⟩, Finset.mem_attach _ _, hx⟩))
      have hrOut_wOut : WeaklyReachable G E' rOut wOut := hrOut_rw.trans hrw_wOut
      have hrOut_ne : rOut ≠ r₀ := by
        intro heq
        subst heq
        exact hwOutNotC (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hwOutV, hrOut_wOut⟩)
      have hE_eq : insert e F' ∪ Aedges = insert e E' := by simp [E']
      have hmono : ∀ {x y : ℕ}, WeaklyReachable G E' x y → WeaklyReachable G (insert e E') x y :=
        fun h => h.mono (Finset.subset_insert e E')
      have hr₀_rOut : WeaklyReachable G (insert e E') r₀ rOut :=
        (hmono (Finset.mem_filter.mp hwInC).2).trans
          (hreach_e.trans (hmono hrOut_wOut).symm)
      -- Classification of reachability in `insert e E'`: either already in `E'`, or via `e`.
      have hclass : ∀ x y : ℕ, WeaklyReachable G (insert e E') x y →
          WeaklyReachable G E' x y ∨
            ((WeaklyReachable G E' r₀ x ∨ WeaklyReachable G E' rOut x) ∧
             (WeaklyReachable G E' r₀ y ∨ WeaklyReachable G E' rOut y)) := by
        intro x y hxy
        rw [weaklyReachable_iff] at hxy
        induction hxy with
        | refl => exact Or.inl (WeaklyReachable.refl _ _ _)
        | @tail a b _ hab ihw =>
          rw [weakAdj_iff] at hab
          rcases hab with ⟨e', he', hdir⟩
          have hr₀_wIn : WeaklyReachable G E' r₀ wIn := (Finset.mem_filter.mp hwInC).2
          rcases Finset.mem_insert.mp he' with rfl | he'E'
          · have hab_in : (a = wIn ∧ b = wOut) ∨ (a = wOut ∧ b = wIn) := by
              dsimp only [wIn, wOut]
              rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · split_ifs
                · exact Or.inl ⟨h1.symm, h2.symm⟩
                · exact Or.inr ⟨h1.symm, h2.symm⟩
              · split_ifs
                · exact Or.inr ⟨h2.symm, h1.symm⟩
                · exact Or.inl ⟨h2.symm, h1.symm⟩
            have ha_end : WeaklyReachable G E' r₀ a ∨ WeaklyReachable G E' rOut a := by
              rcases hab_in with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inl hr₀_wIn
              · exact Or.inr hrOut_wOut
            have hb_end : WeaklyReachable G E' r₀ b ∨ WeaklyReachable G E' rOut b := by
              rcases hab_in with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact Or.inr hrOut_wOut
              · exact Or.inl hr₀_wIn
            rcases ihw with hxa | ⟨hx_end, _⟩
            · refine Or.inr ⟨?_, hb_end⟩
              rcases ha_end with h | h
              · exact Or.inl (h.trans hxa.symm)
              · exact Or.inr (h.trans hxa.symm)
            · exact Or.inr ⟨hx_end, hb_end⟩
          · have habE' : WeaklyReachable G E' a b := by
              rw [weaklyReachable_iff]
              exact Relation.ReflTransGen.single (by rw [weakAdj_iff]; exact ⟨e', he'E', hdir⟩)
            rcases ihw with hxa | ⟨hx_end, ha_end⟩
            · exact Or.inl (hxa.trans habE')
            · refine Or.inr ⟨hx_end, ?_⟩
              rcases ha_end with h | h
              · exact Or.inl (h.trans habE')
              · exact Or.inr (h.trans habE')
      refine ⟨insert e F', R.erase rOut,
        Finset.disjoint_insert_left.mpr ⟨heNotA, hdisjF⟩,
        by rw [Finset.card_insert_of_notMem heNotF', hFcard],
        (Finset.erase_subset rOut R).trans hRsub,
        by rw [Finset.card_erase_of_mem hrOutR]; omega,
        ?_, ?_⟩
      · intro r hr
        obtain ⟨r', hr'R, hr'_r⟩ := hRcov r hr
        rw [hE_eq]
        by_cases hrr' : r' = rOut
        · subst hrr'
          exact ⟨r₀, Finset.mem_erase.mpr ⟨hrOut_ne.symm, hr₀R⟩, hr₀_rOut.trans (hmono hr'_r)⟩
        · exact ⟨r', Finset.mem_erase.mpr ⟨hrr', hr'R⟩, hmono hr'_r⟩
      · intro a ha b hb hab
        rw [hE_eq] at hab
        rcases Finset.mem_erase.mp ha with ⟨haOut, haR⟩
        rcases Finset.mem_erase.mp hb with ⟨hbOut, hbR⟩
        rcases hclass a b hab with habE' | ⟨ha_end, hb_end⟩
        · exact hRuniq a haR b hbR habE'
        · have ha₀ : WeaklyReachable G E' r₀ a := ha_end.resolve_right fun h =>
            haOut (hRuniq rOut hrOutR a haR h).symm
          have hb₀ : WeaklyReachable G E' r₀ b := hb_end.resolve_right fun h =>
            hbOut (hRuniq rOut hrOutR b hbR h).symm
          exact hRuniq a haR b hbR (ha₀.symm.trans hb₀)
  have hpos : 0 < roots.card := Finset.card_pos.mpr ⟨r₁, hr₁⟩
  obtain ⟨F', R, hdisjF, hFcard, hRsub, hRcard, hRcov, -⟩ := hstep (roots.card - 1) (by omega)
  have hR1 : R.card = 1 := by omega
  obtain ⟨rStar, hrStar⟩ := Finset.card_eq_one.mp hR1
  have hall_reach : ∀ v ∈ G.vertices, WeaklyReachable G (F' ∪ Aedges) r₁ v := by
    have hr₁_star : WeaklyReachable G (F' ∪ Aedges) rStar r₁ := by
      obtain ⟨r', hr'R, hr'₁⟩ := hRcov r₁ hr₁
      rw [hrStar, Finset.mem_singleton] at hr'R
      exact hr'R ▸ hr'₁
    intro v hv
    obtain ⟨r, hr, hvA⟩ := hcov v hv
    obtain ⟨r', hr'R, hr'_r⟩ := hRcov r hr
    rw [hrStar, Finset.mem_singleton] at hr'R
    subst hr'R
    have hrv : WeaklyReachable G (F' ∪ Aedges) r v :=
      ((A r hr).weaklyReachable hvA).mono
        (fun x hx => Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, hx⟩))
    exact hr₁_star.symm.trans (hr'_r.trans hrv)
  have hcard_eq : (F' ∪ Aedges).card + 1 = (vertexFinset G).card := by
    rw [Finset.card_union_of_disjoint hdisjF, hFcard]
    omega
  exact ⟨F', SpanningTree.of_card_edges_add_one hG (hroots_sub r₁ hr₁) hall_reach hcard_eq,
    hdisjF, SpanningTree.of_card_edges_add_one_edges hG (hroots_sub r₁ hr₁) hall_reach hcard_eq⟩

/-! ### Contiguity and Unique-Entry Properties in a Multi-Rooted Spanning Tree -/

/-- Any simple `T'`-path between two vertices `a, b` of an arborescence `A_r` stays completely
inside `(A_r).subArborescence {a, b}` (both its vertices and its edges). -/
theorem tree_subpath_in_arborescence {G : Graph} {r₁ r : ℕ}
    (T' : SpanningTree G r₁) (B : PartialArborescence G r) (hBsub : B.edges ⊆ T'.edges)
    {a b : ℕ} (ha : a ∈ B.verts) (hb : b ∈ B.verts)
    {q : List (Dart G)} (hq : IsUPath G T'.edges a b q) :
    let hM : ∀ m ∈ ({a, b} : Finset ℕ), m ∈ B.verts := fun m hm => by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact ha
      · rw [Finset.mem_singleton.mp hm']; exact hb
    (∀ x ∈ uwalkVertices G a q, x ∈ (B.subArborescence {a, b} hM).verts) ∧
    (∀ d ∈ q, d.1 ∈ (B.subArborescence {a, b} hM).edges) := by
  intro hM
  let Bsub := B.subArborescence {a, b} hM
  have ha_sub : a ∈ Bsub.verts := by
    rw [B.subArborescence_verts]
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨⟨a, Finset.mem_insert_self a {b}⟩, Finset.mem_attach _ _,
        List.mem_toFinset.mpr (B.dipath_isDipath a ha).isDiwalk.end_mem_diwalkVertices⟩)
  have hb_sub : b ∈ Bsub.verts := by
    rw [B.subArborescence_verts]
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩, Finset.mem_attach _ _,
        List.mem_toFinset.mpr (B.dipath_isDipath b hb).isDiwalk.end_mem_diwalkVertices⟩)
  have hpa : IsUWalk G Bsub.edges r a (diwalkToUWalk (Bsub.dipath a ha_sub)) :=
    (Bsub.dipath_isDipath a ha_sub).isDiwalk.toUWalk.1
  have hpb : IsUWalk G Bsub.edges r b (diwalkToUWalk (Bsub.dipath b hb_sub)) :=
    (Bsub.dipath_isDipath b hb_sub).isDiwalk.toUWalk.1
  have hw_ab : IsUWalk G Bsub.edges a b
      (reverseUWalk (diwalkToUWalk (Bsub.dipath a ha_sub)) ++
        diwalkToUWalk (Bsub.dipath b hb_sub)) :=
    hpa.reverse.append hpb
  obtain ⟨q', hq'sub, -, -⟩ := exists_isUPath_of_isUWalk hw_ab
  have hEsub : Bsub.edges ⊆ T'.edges := (B.subArborescence_subset {a, b} hM).2.trans hBsub
  have hq'T : IsUPath G T'.edges a b q' :=
    IsUPath.mk (hq'sub.isUWalk.mono hEsub) hq'sub.nodup_vertices
  have hind := T'.pathEdgeInd_eq hq hq'T
  have hv_eq : (uwalkVertices G a q).toFinset = (uwalkVertices G a q').toFinset := by
    rw [T'.uwalkVertices_eq_treePathVerts (B.verts_sub a ha) (B.verts_sub b hb) hq,
      T'.uwalkVertices_eq_treePathVerts (B.verts_sub a ha) (B.verts_sub b hb) hq'T]
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx' : x ∈ uwalkVertices G a q' := by
      have hm := List.mem_toFinset.mpr hx
      rw [hv_eq] at hm
      exact List.mem_toFinset.mp hm
    have hwalk_verts : ∀ {u v : ℕ} {l : List (Dart G)},
        IsUWalk G Bsub.edges u v l → u ∈ Bsub.verts →
        ∀ y ∈ uwalkVertices G u l, y ∈ Bsub.verts := by
      intro u v l hl hu y hy
      induction l generalizing u with
      | nil =>
        simp only [uwalkVertices_nil, List.mem_singleton] at hy
        exact hy ▸ hu
      | cons d ds ih =>
        rw [isUWalk_cons] at hl
        rw [uwalkVertices_cons] at hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hu
        · have hd_in := Bsub.edges_in d.1 hl.1
          have hnext : d.reverse.vertex ∈ Bsub.verts := by
            rcases dart_endpoints d with ⟨_, h2⟩ | ⟨_, h1⟩
            · exact h2.symm ▸ hd_in.2
            · exact h1.symm ▸ hd_in.1
          exact ih hl.2.2 hnext hy'
    exact hwalk_verts hq'sub.isUWalk ha_sub x hx'
  · intro d hd
    have h1 : pathEdgeInd q d.1 = true := by
      simp only [pathEdgeInd_apply, decide_eq_true_eq, List.mem_map]
      exact ⟨d, hd, rfl⟩
    rw [hind] at h1
    simp only [pathEdgeInd_apply, decide_eq_true_eq, List.mem_map] at h1
    obtain ⟨d', hd'q', heq⟩ := h1
    exact heq ▸ hq'sub.isUWalk.mem_edges hd'q'

/-- Unique-entry-vertex lemma: in a spanning tree `T'` extending `B`, any two simple `T'`-paths
from `r₁` whose only vertices in `B.verts` are their endpoints `a₁` and `a₂` satisfy `a₁ = a₂`. -/
theorem unique_entry_vertex {G : Graph} {r₁ r : ℕ}
    (T' : SpanningTree G r₁) (B : PartialArborescence G r) (hBsub : B.edges ⊆ T'.edges)
    {a₁ a₂ : ℕ} (ha₁ : a₁ ∈ B.verts) (ha₂ : a₂ ∈ B.verts)
    {p₁ p₂ : List (Dart G)}
    (hp₁ : IsUPath G T'.edges r₁ a₁ p₁) (hp₂ : IsUPath G T'.edges r₁ a₂ p₂)
    (hfirst₁ : ∀ x ∈ uwalkVertices G r₁ p₁, x ∈ B.verts → x = a₁)
    (hfirst₂ : ∀ x ∈ uwalkVertices G r₁ p₂, x ∈ B.verts → x = a₂) :
    a₁ = a₂ := by
  obtain ⟨q, hq⟩ := T'.exists_isUPath (B.verts_sub a₁ ha₁) (B.verts_sub a₂ ha₂)
  have hq_in : ∀ x ∈ uwalkVertices G a₁ q, x ∈ B.verts := fun x hx =>
    (B.subArborescence_subset {a₁, a₂} _).1
      ((tree_subpath_in_arborescence T' B hBsub ha₁ ha₂ hq).1 x hx)
  -- `p₁ ++ q` is a simple path from `r₁` to `a₂` in `T'`.
  have hconcat_nd : (uwalkVertices G r₁ (p₁ ++ q)).Nodup := by
    rw [uwalkVertices_append_eq hp₁.isUWalk, List.nodup_append]
    refine ⟨hp₁.nodup_vertices.sublist (List.dropLast_sublist _), hq.nodup_vertices, ?_⟩
    intro x hx₁ y hy₂ hxy
    subst hxy
    have hxB : x ∈ B.verts := hq_in x hy₂
    have hx_p₁ : x ∈ uwalkVertices G r₁ p₁ := (List.dropLast_sublist _).subset hx₁
    have hxa₁ : x = a₁ := hfirst₁ x hx_p₁ hxB
    subst hxa₁
    have hne : uwalkVertices G r₁ p₁ ≠ [] := by cases p₁ <;> simp
    have hgl : (uwalkVertices G r₁ p₁).getLast hne = x := by
      have hgl? : (uwalkVertices G r₁ p₁).getLast? = some x := by
        rw [← List.head?_reverse, ← uwalkVertices_revUWalk hp₁.isUWalk]
        cases revUWalk p₁ <;> simp
      rw [List.getLast?_eq_some_getLast hne] at hgl?
      exact Option.some.inj hgl?
    have hdecomp := List.dropLast_append_getLast hne
    rw [hgl] at hdecomp
    have hnd := hp₁.nodup_vertices
    rw [← hdecomp, List.nodup_append] at hnd
    exact hnd.2.2 x hx₁ x List.mem_cons_self rfl
  have hconcat : IsUPath G T'.edges r₁ a₂ (p₁ ++ q) :=
    IsUPath.mk (hp₁.isUWalk.append hq.isUWalk) hconcat_nd
  have hv_eq : (uwalkVertices G r₁ (p₁ ++ q)).toFinset = (uwalkVertices G r₁ p₂).toFinset := by
    rw [T'.uwalkVertices_eq_treePathVerts T'.root_mem (B.verts_sub a₂ ha₂) hconcat,
      T'.uwalkVertices_eq_treePathVerts T'.root_mem (B.verts_sub a₂ ha₂) hp₂]
  have ha₁_in_concat : a₁ ∈ uwalkVertices G r₁ (p₁ ++ q) := by
    rw [uwalkVertices_append_eq hp₁.isUWalk, List.mem_append]
    exact Or.inr (start_mem_uwalkVertices G _ _)
  have ha₁_in_p₂ : a₁ ∈ uwalkVertices G r₁ p₂ := by
    have hm := List.mem_toFinset.mpr ha₁_in_concat
    rw [hv_eq] at hm
    exact List.mem_toFinset.mp hm
  exact hfirst₂ a₁ ha₁_in_p₂ ha₁

/-! ### Lifting Partial Arborescences Across Induced Subgraphs -/

/-- Lift a partial arborescence `B` of `G` whose vertices lie in `K` to `inducedGraph G K`. -/
@[expose] noncomputable def liftArbToInduced {G : Graph} {K : Finset ℕ} {r : ℕ}
    (B : PartialArborescence G r) (hBK : B.verts ⊆ K)
    (eMap : Fin (inducedGraph G K).edges.length ≃
      {e : Fin G.edges.length // (G.edges[e]).1 ∈ K ∧ (G.edges[e]).2 ∈ K})
    (heMap : ∀ j, (inducedGraph G K).edges[j] = G.edges[(eMap j).1]) :
    PartialArborescence (inducedGraph G K) r where
  verts := B.verts
  edges := B.edges.attach.image fun x =>
    eMap.symm ⟨x.1, hBK (B.edges_in x.1 x.2).1, hBK (B.edges_in x.1 x.2).2⟩
  verts_sub v hv := Finset.mem_toList.mpr (hBK hv)
  root_mem := B.root_mem
  edges_in j hj := by
    obtain ⟨⟨e, he⟩, -, rfl⟩ := Finset.mem_image.mp hj
    rw [heMap]; simp only [Equiv.apply_symm_apply]; exact B.edges_in e he
  root_indeg_zero j hj := by
    obtain ⟨⟨e, he⟩, -, rfl⟩ := Finset.mem_image.mp hj
    rw [heMap]; simp only [Equiv.apply_symm_apply]; exact B.root_indeg_zero e he
  indeg_one v hv hvr := by
    obtain ⟨e₀, ⟨he₀, he₀t⟩, huniq⟩ := B.indeg_one v hv hvr
    let j₀ := eMap.symm ⟨e₀, hBK (B.edges_in e₀ he₀).1, hBK (B.edges_in e₀ he₀).2⟩
    refine ⟨j₀, ⟨Finset.mem_image.mpr ⟨⟨e₀, he₀⟩, Finset.mem_attach _ _, rfl⟩,
      by rw [heMap]; simpa [j₀] using he₀t⟩, ?_⟩
    intro j ⟨hj, hjt⟩
    obtain ⟨⟨e, he⟩, -, rfl⟩ := Finset.mem_image.mp hj
    rw [heMap] at hjt; simp only [Equiv.apply_symm_apply] at hjt
    have hee₀ : e = e₀ := huniq e ⟨he, hjt⟩
    subst hee₀; rfl
  reachable v hv := by
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp (B.reachable v hv)
    have hlift : ∀ {u w : ℕ} {l : List (Fin G.edges.length)},
        IsDiwalk G B.edges u w l →
        ∃ lK : List (Fin (inducedGraph G K).edges.length),
          IsDiwalk (inducedGraph G K)
            (B.edges.attach.image fun x =>
              eMap.symm ⟨x.1, hBK (B.edges_in x.1 x.2).1, hBK (B.edges_in x.1 x.2).2⟩)
            u w lK := by
      intro u w l hl
      induction l generalizing u with
      | nil => rw [isDiwalk_nil] at hl; exact ⟨[], by rw [isDiwalk_nil]; exact hl⟩
      | cons e es ih =>
        rw [isDiwalk_cons] at hl
        obtain ⟨lK, hlK⟩ := ih hl.2.2
        let j := eMap.symm ⟨e, hBK (B.edges_in e hl.1).1, hBK (B.edges_in e hl.1).2⟩
        have hj_eq : (inducedGraph G K).edges[j] = G.edges[e] := by rw [heMap]; simp [j]
        refine ⟨j :: lK, ?_⟩
        rw [isDiwalk_cons]
        exact ⟨Finset.mem_image.mpr ⟨⟨e, hl.1⟩, Finset.mem_attach _ _, rfl⟩,
          by rw [hj_eq]; exact hl.2.1, by rw [hj_eq]; exact hlK⟩
    obtain ⟨lK, hlK⟩ := hlift hp.isDiwalk
    exact Reachable.of_isDiwalk hlK

/-- `subArborescence` of `liftArbToInduced` has the same vertices as `B.subArborescence`, and
its edges map bijectively via `eMap` onto `(B.subArborescence M hM).edges`. -/
theorem liftArbToInduced_subArborescence {G : Graph} {K : Finset ℕ} {r : ℕ}
    (B : PartialArborescence G r) (hBK : B.verts ⊆ K)
    (eMap : Fin (inducedGraph G K).edges.length ≃
      {e : Fin G.edges.length // (G.edges[e]).1 ∈ K ∧ (G.edges[e]).2 ∈ K})
    (heMap : ∀ j, (inducedGraph G K).edges[j] = G.edges[(eMap j).1])
    (M : Finset ℕ) (hM : ∀ m ∈ M, m ∈ B.verts) :
    ((liftArbToInduced B hBK eMap heMap).subArborescence M hM).verts =
      (B.subArborescence M hM).verts ∧
    (((liftArbToInduced B hBK eMap heMap).subArborescence M hM).edges.image fun j =>
      (eMap j).1) = (B.subArborescence M hM).edges := by
  have hdip_eq : ∀ (m : ℕ) (hm : m ∈ B.verts),
      ((liftArbToInduced B hBK eMap heMap).dipath m hm).map (fun j => (eMap j).1) =
        B.dipath m hm ∧
      diwalkVertices (inducedGraph G K) r ((liftArbToInduced B hBK eMap heMap).dipath m hm) =
        diwalkVertices G r (B.dipath m hm) := by
    intro m hm
    have hdipK := (liftArbToInduced B hBK eMap heMap).dipath_isDipath m hm
    have hproj : ∀ {u w : ℕ} {l : List (Fin (inducedGraph G K).edges.length)},
        IsDiwalk (inducedGraph G K) (liftArbToInduced B hBK eMap heMap).edges u w l →
        IsDiwalk G B.edges u w (l.map fun j => (eMap j).1) ∧
          diwalkVertices (inducedGraph G K) u l =
            diwalkVertices G u (l.map fun j => (eMap j).1) := by
      intro u w l hl
      induction l generalizing u with
      | nil => rw [isDiwalk_nil] at hl; exact ⟨by simp [hl], by simp⟩
      | cons j js ih =>
        rw [isDiwalk_cons] at hl; rcases hl with ⟨hj, hsrc, hrest⟩
        have hje : (eMap j).1 ∈ B.edges := by
          obtain ⟨⟨e, he⟩, -, rfl⟩ := Finset.mem_image.mp hj; simpa using he
        have heq := heMap j
        obtain ⟨hw, hv⟩ := ih hrest
        exact ⟨by rw [List.map_cons, isDiwalk_cons]; exact ⟨hje, heq ▸ hsrc, heq ▸ hw⟩,
          by simp only [List.map_cons, diwalkVertices_cons]; exact congrArg (u :: ·) (heq ▸ hv)⟩
    obtain ⟨hw, hv⟩ := hproj hdipK.isDiwalk
    have hdipG : IsDipath G B.edges r m
        (((liftArbToInduced B hBK eMap heMap).dipath m hm).map fun j => (eMap j).1) :=
      IsDipath.mk hw (hv ▸ hdipK.nodup_vertices)
    have heq_p := B.dipath_eq_of_isDipath hm hdipG
    exact ⟨heq_p, hv.trans (congrArg (diwalkVertices G r) heq_p)⟩
  have hM' : ∀ m ∈ M, m ∈ (liftArbToInduced B hBK eMap heMap).verts := hM
  constructor
  · change ((liftArbToInduced B hBK eMap heMap).subArborescence M hM').verts = _
    rw [PartialArborescence.subArborescence_verts, PartialArborescence.subArborescence_verts]
    congr 1
    exact Finset.biUnion_congr rfl fun m _ => congrArg List.toFinset (hdip_eq m.1 (hM m.1 m.2)).2
  · change (((liftArbToInduced B hBK eMap heMap).subArborescence M hM').edges.image fun j =>
        (eMap j).1) = _
    rw [PartialArborescence.subArborescence_edges, PartialArborescence.subArborescence_edges]
    ext e
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      List.mem_toFinset]
    constructor
    · rintro ⟨j, ⟨m, hm, hjm⟩, rfl⟩
      exact ⟨m, hm, (hdip_eq m (hM m hm)).1 ▸ List.mem_map_of_mem hjm⟩
    · rintro ⟨m, hm, hem⟩
      rw [← (hdip_eq m (hM m hm)).1, List.mem_map] at hem
      obtain ⟨j, hjm, rfl⟩ := hem; exact ⟨j, ⟨m, hm, hjm⟩, rfl⟩

/-- Lifting acyclicity from an induced subgraph `inducedGraph G K` back to `G` via `eMap`. -/
theorem acyclic_of_induced_acyclic {G : Graph} {K : Finset ℕ}
    (eMap : Fin (inducedGraph G K).edges.length ≃
      {e : Fin G.edges.length // (G.edges[e]).1 ∈ K ∧ (G.edges[e]).2 ∈ K})
    (heMap : ∀ j, (inducedGraph G K).edges[j] = G.edges[(eMap j).1])
    {EK : Finset (Fin (inducedGraph G K).edges.length)}
    (hacyc : ∀ xK : Fin (inducedGraph G K).edges.length → Bool,
      (∀ j, xK j = true → j ∈ EK) → (inducedGraph G K).VertexEven xK → xK = fun _ => false)
    {E : Finset (Fin G.edges.length)} (hEsub : E ⊆ EK.image (fun j => (eMap j).1)) :
    ∀ x : Fin G.edges.length → Bool,
      (∀ e, x e = true → e ∈ E) → G.VertexEven x → x = fun _ => false := by
  intro x hsupp heven
  let xK : Fin (inducedGraph G K).edges.length → Bool := fun j => x (eMap j).1
  have hsuppK : ∀ j, xK j = true → j ∈ EK := by
    intro j hj
    obtain ⟨j', hj'EK, heq⟩ := Finset.mem_image.mp (hEsub (hsupp _ hj))
    have hjeq : j' = j := eMap.injective (Subtype.ext heq)
    exact hjeq ▸ hj'EK
  have hevenK : (inducedGraph G K).VertexEven xK := by
    intro v
    have hpar : (inducedGraph G K).vertexParity xK v = G.vertexParity x v := by
      unfold Graph.vertexParity
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hne_mem : ∀ e : Fin G.edges.length,
          (∑ b : Bool, if Dart.vertex (G := G) (e, b) = v then x e else (0 : Bool)) ≠ 0 →
          ∃ j : Fin (inducedGraph G K).edges.length, (eMap j).1 = e := by
        intro e hne
        cases hxe : x e
        · exfalso; apply hne
          rw [Fintype.sum_bool, hxe]
          change ((if Dart.vertex (G := G) (e, true) = v then false else false) ^^
              (if Dart.vertex (G := G) (e, false) = v then false else false)) = false
          split_ifs <;> rfl
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hEsub (hsupp e hxe))
          exact ⟨j, rfl⟩
      have hterm_eq : ∀ j : Fin (inducedGraph G K).edges.length,
          (∑ b : Bool,
            if Dart.vertex (G := inducedGraph G K) (j, b) = v then xK j else (0 : Bool)) =
          (∑ b : Bool,
            if Dart.vertex (G := G) ((eMap j).1, b) = v then x (eMap j).1 else (0 : Bool)) := by
        intro j
        have hve := Dart.edge_eq_vertices (G := G) (eMap j).1
        have hveK := Dart.edge_eq_vertices (G := inducedGraph G K) j
        rw [heMap j, hve] at hveK
        have h1 : Dart.vertex (G := inducedGraph G K) (j, false) =
            Dart.vertex (G := G) ((eMap j).1, false) := (congrArg Prod.fst hveK).symm
        have h2 : Dart.vertex (G := inducedGraph G K) (j, true) =
            Dart.vertex (G := G) ((eMap j).1, true) := (congrArg Prod.snd hveK).symm
        rw [Fintype.sum_bool, Fintype.sum_bool]; simp [xK, h1, h2]
      refine Finset.sum_bij_ne_zero (fun j _ _ => (eMap j).1) (fun _ _ _ => Finset.mem_univ _)
        (fun j₁ _ _ j₂ _ _ heq => eMap.injective (Subtype.ext heq)) ?_ (fun j _ _ => hterm_eq j)
      intro e _ hne
      obtain ⟨j, rfl⟩ := hne_mem e hne
      exact ⟨j, Finset.mem_univ _, fun hz => hne ((hterm_eq j).symm.trans hz), rfl⟩
    rw [hpar, heven v]
  have hxK0 := hacyc xK hsuppK hevenK
  funext e
  cases hxe : x e
  · rfl
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hEsub (hsupp e hxe))
    exact False.elim (absurd (hxe.symm.trans (congrFun hxK0 j)) (by decide))

/-- Lifting weak reachability inside a weakly-connected-component-closed set `K` to
`inducedGraph G K`. -/
theorem weaklyReachable_induced_of_closed {G : Graph} (hG : ValidGraph G) {K : Finset ℕ}
    (hK_closed : ∀ {a b : ℕ}, a ∈ K → WeaklyReachable G Finset.univ a b →
      b ∈ G.vertices → b ∈ K)
    (eMap : Fin (inducedGraph G K).edges.length ≃
      {e : Fin G.edges.length // (G.edges[e]).1 ∈ K ∧ (G.edges[e]).2 ∈ K})
    (heMap : ∀ j, (inducedGraph G K).edges[j] = G.edges[(eMap j).1])
    {EG : Finset (Fin G.edges.length)} {EK : Finset (Fin (inducedGraph G K).edges.length)}
    (hmap : ∀ (e : Fin G.edges.length) (h1 : (G.edges[e]).1 ∈ K) (h2 : (G.edges[e]).2 ∈ K),
      e ∈ EG → eMap.symm ⟨e, h1, h2⟩ ∈ EK)
    {x y : ℕ} (hxK : x ∈ K) (hxy : WeaklyReachable G EG x y) :
    WeaklyReachable (inducedGraph G K) EK x y := by
  rw [weaklyReachable_iff] at hxy ⊢
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hxa hab ih =>
    have haK : a ∈ K := by
      rw [weakAdj_iff] at hab
      rcases hab with ⟨e, -, hdir⟩
      have haV : a ∈ G.vertices := by
        rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ (hG.endpoints_mem e).1
        · exact h2 ▸ (hG.endpoints_mem e).2
      have hxa' : WeaklyReachable G EG x a := by rw [weaklyReachable_iff]; exact hxa
      exact hK_closed hxK (hxa'.mono (Finset.subset_univ _)) haV
    refine ih.trans (Relation.ReflTransGen.single ?_)
    rw [weakAdj_iff] at hab ⊢
    rcases hab with ⟨e, heEG, hdir⟩
    have hbK : b ∈ K := by
      have hbV : b ∈ G.vertices := by
        rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ (hG.endpoints_mem e).2
        · exact h1 ▸ (hG.endpoints_mem e).1
      have hab_r : WeaklyReachable G Finset.univ a b := by
        rw [weaklyReachable_iff]
        exact Relation.ReflTransGen.single
          (by rw [weakAdj_iff]; exact ⟨e, Finset.mem_univ _, hdir⟩)
      exact hK_closed haK hab_r hbV
    have he1K : (G.edges[e]).1 ∈ K := by
      rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1.symm ▸ haK; exact h1.symm ▸ hbK]
    have he2K : (G.edges[e]).2 ∈ K := by
      rcases hdir with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2.symm ▸ hbK; exact h2.symm ▸ haK]
    let j := eMap.symm ⟨e, he1K, he2K⟩
    have hj_eq : (inducedGraph G K).edges[j] = G.edges[e] := by rw [heMap]; simp [j]
    exact ⟨j, hmap e he1K he2K heEG, by rwa [hj_eq]⟩

/-! ### Lemma 12 (Parts (a)–(b)): Multi-Rooted Structured Planar Separator -/

/-- **Lemma 12 (Parts (a)–(b))**:
Given a planar MR-DST instance `I` and pairwise vertex-disjoint shortest-path arborescences `A_r`
covering all vertices of `I.graph`, there exists a multi-rooted partial arborescence
`T = F ∪ (⋃_{r ∈ usedRoots} T_r)` such that:
* **(a)** For every active root `r ∈ T.usedRoots`, there is a marked vertex subset
  `M_r ⊆ (A r hr).verts` with `M_r.card ≤ 4` such that `T.comp r` equals
  `(A r hr).subArborescence M_r` (hence is a union of at most `4` shortest dipaths from `r` in
  `A_r`).
* **(b)** `T.verts` is a half-weight separator for terminal indicator weights (every weakly
  connected component of `I.graph \ T.verts` contains at most `|I.terminals| / 2` terminals). -/
theorem multiRooted_structured_separator_core (I : MRDSTInstance) (hP : IsPlanar I.graph)
    (A : ∀ r ∈ I.roots, PartialArborescence I.graph r)
    (hA_disj : ∀ r₁ (h₁ : r₁ ∈ I.roots) r₂ (h₂ : r₂ ∈ I.roots), r₁ ≠ r₂ →
      Disjoint (A r₁ h₁).verts (A r₂ h₂).verts)
    (hA_cov : ∀ v ∈ I.graph.vertices, ∃ r, ∃ hr : r ∈ I.roots, v ∈ (A r hr).verts) :
    ∃ T : MultiRootedPartialArborescence I.graph I.roots,
      (∀ r (hr : r ∈ T.usedRoots),
        ∃ (M : Finset ℕ) (hM : ∀ m ∈ M, m ∈ (A r (T.usedRoots_sub hr)).verts),
          M.card ≤ 4 ∧
          (T.comp r hr).verts = ((A r (T.usedRoots_sub hr)).subArborescence M hM).verts ∧
          (T.comp r hr).edges = ((A r (T.usedRoots_sub hr)).subArborescence M hM).edges) ∧
      IsHalfWeightSeparator I.graph (fun v => if v ∈ I.terminals then (1 : ℝ) else 0) T.verts := by
  classical
  let w : ℕ → ℝ := fun v => if v ∈ I.terminals then (1 : ℝ) else 0
  have hw : ∀ v, 0 ≤ w v := fun v => by dsimp only [w]; split_ifs <;> norm_num
  -- Case split on whether any weakly connected component of `I.graph` has weight `> |X| / 2`.
  by_cases hheavy : ∃ u₀ ∈ vertexFinset I.graph,
      (∑ v ∈ vertexFinset I.graph, w v) / 2 <
        ∑ v ∈ (vertexFinset I.graph).filter (fun v => WeaklyReachable I.graph Finset.univ u₀ v),
          w v
  · -- Case B: Unique heavy weakly connected component `K`.
    obtain ⟨u₀, hu₀V, hu₀_heavy⟩ := hheavy
    let K : Finset ℕ :=
      (vertexFinset I.graph).filter fun v => WeaklyReachable I.graph Finset.univ u₀ v
    have hK_sub : ∀ v ∈ K, v ∈ I.graph.vertices := fun v hv =>
      mem_vertexFinset.mp (Finset.mem_filter.mp hv).1
    have hK_closed : ∀ {a b : ℕ}, a ∈ K → WeaklyReachable I.graph Finset.univ a b →
        b ∈ I.graph.vertices → b ∈ K := fun ha hab hbV =>
      Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hbV, (Finset.mem_filter.mp ha).2.trans hab⟩
    let GK : Graph := inducedGraph I.graph K
    have hVK : ValidGraph GK := validGraph_inducedGraph I.graph K
    have hPK : IsPlanar GK := isPlanar_inducedGraph I.valid hP K
    have hGK_verts : ∀ v, v ∈ GK.vertices ↔ v ∈ K := fun v => Finset.mem_toList
    obtain ⟨eMap, heMap⟩ := exists_list_filter_equiv I.graph.edges
      (fun e => decide (e.1 ∈ K ∧ e.2 ∈ K))
    let eMap' : Fin GK.edges.length ≃
        {e : Fin I.graph.edges.length // (I.graph.edges[e]).1 ∈ K ∧ (I.graph.edges[e]).2 ∈ K} :=
      eMap.trans (Equiv.subtypeEquivRight fun _ => by simp)
    have heMap' : ∀ j, GK.edges[j] = I.graph.edges[(eMap' j).1] := fun j => heMap j
    -- Active roots inside `K`.
    let rootsK : Finset ℕ := I.roots.filter (· ∈ K)
    have hrootsK_sub : ∀ r ∈ rootsK, r ∈ GK.vertices := fun r hr =>
      (hGK_verts r).mpr (Finset.mem_filter.mp hr).2
    have hA_in_K : ∀ r (hr : r ∈ rootsK), (A r (Finset.mem_filter.mp hr).1).verts ⊆ K := by
      intro r hr v hv
      have hrK : r ∈ K := (Finset.mem_filter.mp hr).2
      have hrv : WeaklyReachable I.graph Finset.univ r v :=
        ((A r (Finset.mem_filter.mp hr).1).weaklyReachable hv).mono (Finset.subset_univ _)
      exact hK_closed hrK hrv ((A r (Finset.mem_filter.mp hr).1).verts_sub v hv)
    -- `rootsK` is nonempty because `u₀ ∈ K` is covered by some `A r₁`.
    have hu₀K : u₀ ∈ K := Finset.mem_filter.mpr ⟨hu₀V, WeaklyReachable.refl _ _ _⟩
    obtain ⟨r₁, hr₁I, hu₀A₁⟩ := hA_cov u₀ (mem_vertexFinset.mp hu₀V)
    have hr₁K : r₁ ∈ K := hK_closed hu₀K
      (((A r₁ hr₁I).weaklyReachable hu₀A₁).mono (Finset.subset_univ _)).symm
      (I.roots_sub r₁ hr₁I)
    have hr₁ : r₁ ∈ rootsK := Finset.mem_filter.mpr ⟨hr₁I, hr₁K⟩
    -- Lift each `A r` (`r ∈ rootsK`) to `GK`.
    let AK : ∀ r ∈ rootsK, PartialArborescence GK r := fun r hr =>
      liftArbToInduced (A r (Finset.mem_filter.mp hr).1) (hA_in_K r hr) eMap' heMap'
    have hAK_disj : ∀ r₁ (h₁ : r₁ ∈ rootsK) r₂ (h₂ : r₂ ∈ rootsK), r₁ ≠ r₂ →
        Disjoint (AK r₁ h₁).verts (AK r₂ h₂).verts := fun a ha b hb hne =>
      hA_disj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
    have hAK_cov : ∀ v ∈ GK.vertices, ∃ r, ∃ hr : r ∈ rootsK, v ∈ (AK r hr).verts := by
      intro v hv
      have hvK : v ∈ K := (hGK_verts v).mp hv
      obtain ⟨r, hrI, hvA⟩ := hA_cov v (hK_sub v hvK)
      have hrK : r ∈ K := hK_closed hvK
        (((A r hrI).weaklyReachable hvA).mono (Finset.subset_univ _)).symm (I.roots_sub r hrI)
      exact ⟨r, Finset.mem_filter.mpr ⟨hrI, hrK⟩, hvA⟩
    -- `GK` is weakly connected.
    have hGK_conn : ∀ v ∈ GK.vertices, WeaklyReachable GK Finset.univ r₁ v := fun v hv =>
      weaklyReachable_induced_of_closed I.valid hK_closed eMap' heMap'
        (fun _ _ _ _ => Finset.mem_univ _) hr₁K
        ((Finset.mem_filter.mp hr₁K).2.symm.trans (Finset.mem_filter.mp ((hGK_verts v).mp hv)).2)
    -- Extend `AK` to a spanning tree `T'` of `GK` rooted at `r₁`.
    obtain ⟨F', T', hdisjF', hT'edges⟩ :=
      exists_spanningTree_extending_arborescences hVK hrootsK_sub AK hAK_disj hAK_cov hr₁ hGK_conn
    let AKedges : Finset (Fin GK.edges.length) := rootsK.attach.biUnion fun x => (AK x.1 x.2).edges
    have hAKsubT' : ∀ r (hr : r ∈ rootsK), (AK r hr).edges ⊆ T'.edges := fun r hr e he => by
      rw [hT'edges]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, he⟩)
    -- Apply Theorem 3 on `(GK, T', w)`.
    obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, hsepK⟩ := thorup_planar_separator hVK hPK T' hw
    obtain ⟨P₁, hP₁⟩ := T'.exists_isUPath T'.root_mem hv₁
    obtain ⟨P₂, hP₂⟩ := T'.exists_isUPath T'.root_mem hv₂
    obtain ⟨P₃, hP₃⟩ := T'.exists_isUPath T'.root_mem hv₃
    let S_tree : Finset ℕ :=
      treePathVerts T' r₁ v₁ ∪ treePathVerts T' r₁ v₂ ∪ treePathVerts T' r₁ v₃
    have hP₁_verts : (uwalkVertices GK r₁ P₁).toFinset = treePathVerts T' r₁ v₁ :=
      T'.uwalkVertices_eq_treePathVerts T'.root_mem hv₁ hP₁
    have hP₂_verts : (uwalkVertices GK r₁ P₂).toFinset = treePathVerts T' r₁ v₂ :=
      T'.uwalkVertices_eq_treePathVerts T'.root_mem hv₂ hP₂
    have hP₃_verts : (uwalkVertices GK r₁ P₃).toFinset = treePathVerts T' r₁ v₃ :=
      T'.uwalkVertices_eq_treePathVerts T'.root_mem hv₃ hP₃
    -- For each `r ∈ rootsK` and path `P_j`, define its entry and exit vertices in `AK r`.
    let hits (r : ℕ) (hr : r ∈ rootsK) (P : List (Dart GK)) : Prop :=
      ∃ x ∈ uwalkVertices GK r₁ P, x ∈ (AK r hr).verts
    let entryOf (r : ℕ) (hr : r ∈ rootsK) {v : ℕ} (P : List (Dart GK))
        (hP : IsUPath GK T'.edges r₁ v P) (hh : hits r hr P) : ℕ :=
      Classical.choose (split_isUPath_first_last hP hh)
    let exitOf (r : ℕ) (hr : r ∈ rootsK) {v : ℕ} (P : List (Dart GK))
        (hP : IsUPath GK T'.edges r₁ v P) (hh : hits r hr P) : ℕ :=
      Classical.choose (Classical.choose_spec (split_isUPath_first_last hP hh))
    have hsplit_spec : ∀ (r : ℕ) (hr : r ∈ rootsK) {v : ℕ} (P : List (Dart GK))
        (hP : IsUPath GK T'.edges r₁ v P) (hh : hits r hr P),
        ∃ p₁ p₂ p₃ : List (Dart GK),
          entryOf r hr P hP hh ∈ (AK r hr).verts ∧ exitOf r hr P hP hh ∈ (AK r hr).verts ∧
          P = p₁ ++ p₂ ++ p₃ ∧
          IsUPath GK T'.edges r₁ (entryOf r hr P hP hh) p₁ ∧
          IsUPath GK T'.edges (entryOf r hr P hP hh) (exitOf r hr P hP hh) p₂ ∧
          IsUPath GK T'.edges (exitOf r hr P hP hh) v p₃ ∧
          (∀ x ∈ uwalkVertices GK r₁ p₁, x ∈ (AK r hr).verts → x = entryOf r hr P hP hh) ∧
          (∀ x ∈ uwalkVertices GK (exitOf r hr P hP hh) p₃, x ∈ (AK r hr).verts →
            x = exitOf r hr P hP hh) := fun r hr _ P hP hh =>
      Classical.choose_spec (Classical.choose_spec (split_isUPath_first_last hP hh))
    let optSet (P : Prop) [Decidable P] (f : P → ℕ) : Finset ℕ :=
      if h : P then {f h} else ∅
    have optSet_card : ∀ (P : Prop) [Decidable P] (f : P → ℕ), (optSet P f).card ≤ 1 := by
      intro P _ f; dsimp only [optSet]; split_ifs <;> simp
    have mem_optSet : ∀ {P : Prop} [Decidable P] {f : P → ℕ} {x : ℕ},
        x ∈ optSet P f → ∃ h : P, x = f h := by
      intro P _ f x hx
      dsimp only [optSet] at hx
      split_ifs at hx with h
      · exact ⟨h, Finset.mem_singleton.mp hx⟩
      · exact (Finset.notMem_empty _ hx).elim
    -- Marked vertices in `AK r`: at most 1 entry vertex + at most 3 exit vertices => card ≤ 4!
    let Aset (r : ℕ) (hr : r ∈ rootsK) : Finset ℕ :=
      optSet (hits r hr P₁) (entryOf r hr P₁ hP₁) ∪
      optSet (hits r hr P₂) (entryOf r hr P₂ hP₂) ∪
      optSet (hits r hr P₃) (entryOf r hr P₃ hP₃)
    let Bset (r : ℕ) (hr : r ∈ rootsK) : Finset ℕ :=
      optSet (hits r hr P₁) (exitOf r hr P₁ hP₁) ∪
      optSet (hits r hr P₂) (exitOf r hr P₂ hP₂) ∪
      optSet (hits r hr P₃) (exitOf r hr P₃ hP₃)
    let Mset (r : ℕ) (hr : r ∈ rootsK) : Finset ℕ := Aset r hr ∪ Bset r hr
    have hMset_sub : ∀ r (hr : r ∈ rootsK), ∀ m ∈ Mset r hr, m ∈ (AK r hr).verts := by
      intro r hr m hm
      simp only [Mset, Aset, Bset, Finset.mem_union] at hm
      rcases hm with ((h | h) | h) | ((h | h) | h)
      · obtain ⟨hh, rfl⟩ := mem_optSet h
        obtain ⟨_, _, _, ha, _⟩ := hsplit_spec r hr P₁ hP₁ hh; exact ha
      · obtain ⟨hh, rfl⟩ := mem_optSet h
        obtain ⟨_, _, _, ha, _⟩ := hsplit_spec r hr P₂ hP₂ hh; exact ha
      · obtain ⟨hh, rfl⟩ := mem_optSet h
        obtain ⟨_, _, _, ha, _⟩ := hsplit_spec r hr P₃ hP₃ hh; exact ha
      · obtain ⟨hh, rfl⟩ := mem_optSet h
        obtain ⟨_, _, _, _, hb, _⟩ := hsplit_spec r hr P₁ hP₁ hh; exact hb
      · obtain ⟨hh, rfl⟩ := mem_optSet h
        obtain ⟨_, _, _, _, hb, _⟩ := hsplit_spec r hr P₂ hP₂ hh; exact hb
      · obtain ⟨hh, rfl⟩ := mem_optSet h
        obtain ⟨_, _, _, _, hb, _⟩ := hsplit_spec r hr P₃ hP₃ hh; exact hb
    have hMset_card : ∀ r (hr : r ∈ rootsK), (Mset r hr).card ≤ 4 := by
      intro r hr
      have hA_card : (Aset r hr).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        have hpath_of : ∀ z ∈ Aset r hr,
            ∃ p : List (Dart GK), z ∈ (AK r hr).verts ∧ IsUPath GK T'.edges r₁ z p ∧
              ∀ w ∈ uwalkVertices GK r₁ p, w ∈ (AK r hr).verts → w = z := by
          intro z hz
          simp only [Aset, Finset.mem_union] at hz
          rcases hz with (h | h) | h
          · obtain ⟨hh, rfl⟩ := mem_optSet h
            obtain ⟨p₁, _, _, ha, _, _, hp₁, _, _, hf, _⟩ := hsplit_spec r hr P₁ hP₁ hh
            exact ⟨p₁, ha, hp₁, hf⟩
          · obtain ⟨hh, rfl⟩ := mem_optSet h
            obtain ⟨p₁, _, _, ha, _, _, hp₁, _, _, hf, _⟩ := hsplit_spec r hr P₂ hP₂ hh
            exact ⟨p₁, ha, hp₁, hf⟩
          · obtain ⟨hh, rfl⟩ := mem_optSet h
            obtain ⟨p₁, _, _, ha, _, _, hp₁, _, _, hf, _⟩ := hsplit_spec r hr P₃ hP₃ hh
            exact ⟨p₁, ha, hp₁, hf⟩
        obtain ⟨px, hxA, hpx, hfx⟩ := hpath_of x hx
        obtain ⟨py, hyA, hpy, hfy⟩ := hpath_of y hy
        exact unique_entry_vertex T' (AK r hr) (hAKsubT' r hr) hxA hyA hpx hpy hfx hfy
      have hB_card : (Bset r hr).card ≤ 3 := by
        have h1 := optSet_card (hits r hr P₁) (exitOf r hr P₁ hP₁)
        have h2 := optSet_card (hits r hr P₂) (exitOf r hr P₂ hP₂)
        have h3 := optSet_card (hits r hr P₃) (exitOf r hr P₃ hP₃)
        have hu1 := Finset.card_union_le
          (optSet (hits r hr P₁) (exitOf r hr P₁ hP₁) ∪
            optSet (hits r hr P₂) (exitOf r hr P₂ hP₂))
          (optSet (hits r hr P₃) (exitOf r hr P₃ hP₃))
        have hu2 := Finset.card_union_le
          (optSet (hits r hr P₁) (exitOf r hr P₁ hP₁))
          (optSet (hits r hr P₂) (exitOf r hr P₂ hP₂))
        dsimp only [Bset]; omega
      calc (Mset r hr).card ≤ (Aset r hr).card + (Bset r hr).card := Finset.card_union_le _ _
        _ ≤ 1 + 3 := Nat.add_le_add hA_card hB_card
        _ = 4 := rfl
    -- Active roots `U ⊆ rootsK`: those whose `AK r` intersects `S_tree`.
    let U : Finset ℕ := rootsK.filter fun r =>
      ∃ hr : r ∈ rootsK, hits r hr P₁ ∨ hits r hr P₂ ∨ hits r hr P₃
    have hU_sub_rootsK : U ⊆ rootsK := Finset.filter_subset _ _
    have hU_sub_roots : U ⊆ I.roots := hU_sub_rootsK.trans (Finset.filter_subset _ _)
    have hr₁U : r₁ ∈ U := Finset.mem_filter.mpr
      ⟨hr₁, hr₁, Or.inl ⟨r₁, start_mem_uwalkVertices GK _ _, (AK r₁ hr₁).root_mem⟩⟩
    -- Define the sub-arborescences `TK r` (in `GK`) and `TG r` (in `I.graph`).
    let TK : ∀ r ∈ U, PartialArborescence GK r := fun r hr =>
      (AK r (hU_sub_rootsK hr)).subArborescence (Mset r (hU_sub_rootsK hr))
        (hMset_sub r (hU_sub_rootsK hr))
    let TG : ∀ r ∈ U, PartialArborescence I.graph r := fun r hr =>
      (A r (hU_sub_roots hr)).subArborescence (Mset r (hU_sub_rootsK hr))
        (hMset_sub r (hU_sub_rootsK hr))
    have hTK_TG : ∀ r (hr : r ∈ U),
        (TK r hr).verts = (TG r hr).verts ∧
        ((TK r hr).edges.image fun j => (eMap' j).1) = (TG r hr).edges := fun r hr =>
      liftArbToInduced_subArborescence (A r (hU_sub_roots hr))
        (hA_in_K r (hU_sub_rootsK hr)) eMap' heMap'
        (Mset r (hU_sub_rootsK hr)) (hMset_sub r (hU_sub_rootsK hr))
    let TKverts : Finset ℕ := U.attach.biUnion fun x => (TK x.1 x.2).verts
    let TKedges : Finset (Fin GK.edges.length) := U.attach.biUnion fun x => (TK x.1 x.2).edges
    let PedgesK : Finset (Fin GK.edges.length) :=
      (P₁.map Prod.fst).toFinset ∪ (P₂.map Prod.fst).toFinset ∪ (P₃.map Prod.fst).toFinset
    let FK : Finset (Fin GK.edges.length) := PedgesK \ AKedges
    -- Key property: every vertex on `P_j` lies in `TKverts`, and every dart of `P_j` lies in
    -- `FK ∪ TKedges`.
    have hsingle : ∀ {v : ℕ} (P : List (Dart GK)) (hP : IsUPath GK T'.edges r₁ v P)
        (hdP : ∀ d ∈ P, d.1 ∈ PedgesK)
        (hmark : ∀ r (hr : r ∈ rootsK) (hh : hits r hr P),
          r ∈ U ∧ entryOf r hr P hP hh ∈ Mset r hr ∧ exitOf r hr P hP hh ∈ Mset r hr),
        (∀ x ∈ uwalkVertices GK r₁ P, x ∈ TKverts) ∧
        (∀ d ∈ P, d.1 ∈ FK ∪ TKedges) := by
      intro v P hP hdP hmark
      have hvert_in : ∀ x ∈ uwalkVertices GK r₁ P, x ∈ TKverts := by
        intro x hx
        have hxV : x ∈ GK.vertices := by
          have hwalk_v : ∀ {u w : ℕ} {l : List (Dart GK)}, IsUWalk GK T'.edges u w l →
              u ∈ GK.vertices → ∀ y ∈ uwalkVertices GK u l, y ∈ GK.vertices := by
            intro u w l hl hu y hy
            induction l generalizing u with
            | nil => simp only [uwalkVertices_nil, List.mem_singleton] at hy; exact hy ▸ hu
            | cons d ds ih =>
              rw [isUWalk_cons] at hl
              rw [uwalkVertices_cons] at hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hu
              · have hdV : d.reverse.vertex ∈ GK.vertices := by
                  rcases dart_endpoints d with ⟨_, h2⟩ | ⟨_, h1⟩
                  · exact h2.symm ▸ (hVK.endpoints_mem d.1).2
                  · exact h1.symm ▸ (hVK.endpoints_mem d.1).1
                exact ih hl.2.2 hdV hy'
          exact hwalk_v hP.isUWalk T'.root_mem x hx
        obtain ⟨r, hrK, hxA⟩ := hAK_cov x hxV
        have hh : hits r hrK P := ⟨x, hx, hxA⟩
        obtain ⟨hrU, haM, hbM⟩ := hmark r hrK hh
        obtain ⟨p₁, p₂, p₃, haA, hbA, hPeq, hp₁, hp₂, hp₃, hfirst, hlast⟩ :=
          hsplit_spec r hrK P hP hh
        have hx_p₂ : x ∈ uwalkVertices GK (entryOf r hrK P hP hh) p₂ := by
          rw [hPeq] at hx
          rcases (hp₁.isUWalk.append hp₂.isUWalk).mem_uwalkVertices_append hx with h12 | h3
          · rcases hp₁.isUWalk.mem_uwalkVertices_append h12 with h1 | h2
            · exact (hfirst x h1 hxA) ▸ start_mem_uwalkVertices GK _ _
            · exact h2
          · exact (hlast x h3 hxA) ▸ hp₂.isUWalk.end_mem_uwalkVertices
        have hx_sub2 := (tree_subpath_in_arborescence T' (AK r hrK) (hAKsubT' r hrK)
          haA hbA hp₂).1 x hx_p₂
        have hM2 : ∀ m ∈ ({entryOf r hrK P hP hh, exitOf r hrK P hP hh} : Finset ℕ),
            m ∈ (AK r hrK).verts := fun m hm => by
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact haA
          · rw [Finset.mem_singleton.mp hm']; exact hbA
        have hsub_verts : ∀ y ∈ ((AK r hrK).subArborescence
            {entryOf r hrK P hP hh, exitOf r hrK P hP hh} hM2).verts, y ∈ (TK r hrU).verts := by
          intro y hy
          rw [PartialArborescence.subArborescence_verts] at hy ⊢
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact Finset.mem_insert_self y _
          · obtain ⟨⟨m, hm⟩, -, hym⟩ := Finset.mem_biUnion.mp hy'
            have hmM : m ∈ Mset r hrK := by
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · exact haM
              · rw [Finset.mem_singleton.mp hm']; exact hbM
            exact Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨⟨m, hmM⟩, Finset.mem_attach _ _, hym⟩)
        exact Finset.mem_biUnion.mpr ⟨⟨r, hrU⟩, Finset.mem_attach _ _, hsub_verts x hx_sub2⟩
      refine ⟨hvert_in, ?_⟩
      intro d hd
      by_cases hdA : d.1 ∈ AKedges
      · refine Finset.mem_union_right _ ?_
        obtain ⟨⟨r, hrK⟩, -, hdr⟩ := Finset.mem_biUnion.mp hdA
        have hd_verts := hP.isUWalk.dart_vertices_mem hd
        have hd_inA : d.vertex ∈ (AK r hrK).verts ∧ d.reverse.vertex ∈ (AK r hrK).verts := by
          have hin := (AK r hrK).edges_in d.1 hdr
          rcases dart_endpoints d with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.symm ▸ hin.1, h2.symm ▸ hin.2⟩
          · exact ⟨h1.symm ▸ hin.2, h2.symm ▸ hin.1⟩
        have hh : hits r hrK P := ⟨d.vertex, hd_verts.1, hd_inA.1⟩
        obtain ⟨hrU, haM, hbM⟩ := hmark r hrK hh
        obtain ⟨p₁, p₂, p₃, haA, hbA, hPeq, hp₁, hp₂, hp₃, hfirst, hlast⟩ :=
          hsplit_spec r hrK P hP hh
        have hd_ne : d.vertex ≠ d.reverse.vertex := by
          have hstep : ∀ {u w : ℕ} {l : List (Dart GK)},
              IsUPath GK T'.edges u w l → d ∈ l → d.vertex ≠ d.reverse.vertex := by
            intro u w l hl hdl
            induction l generalizing u with
            | nil => cases hdl
            | cons a as ih =>
              have hw := hl.isUWalk
              rw [isUWalk_cons] at hw
              have hnd := hl.nodup_vertices
              rw [uwalkVertices_cons, List.nodup_cons] at hnd
              rcases List.mem_cons.mp hdl with rfl | hdl'
              · intro heq
                exact hnd.1 (hw.2.1 ▸ heq ▸ start_mem_uwalkVertices GK _ _)
              · exact ih (IsUPath.mk hw.2.2 hnd.2) hdl'
          exact hstep hP hd
        have hd_in_p₂ : d ∈ p₂ := by
          rw [hPeq, List.mem_append, List.mem_append] at hd
          rcases hd with (hd1 | hd2) | hd3
          · exfalso
            have h1 := hp₁.isUWalk.dart_vertices_mem hd1
            exact hd_ne ((hfirst _ h1.1 hd_inA.1).trans (hfirst _ h1.2 hd_inA.2).symm)
          · exact hd2
          · exfalso
            have h3 := hp₃.isUWalk.dart_vertices_mem hd3
            exact hd_ne ((hlast _ h3.1 hd_inA.1).trans (hlast _ h3.2 hd_inA.2).symm)
        have hd_sub2 := (tree_subpath_in_arborescence T' (AK r hrK) (hAKsubT' r hrK)
          haA hbA hp₂).2 d hd_in_p₂
        have hM2 : ∀ m ∈ ({entryOf r hrK P hP hh, exitOf r hrK P hP hh} : Finset ℕ),
            m ∈ (AK r hrK).verts := fun m hm => by
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact haA
          · rw [Finset.mem_singleton.mp hm']; exact hbA
        have hsub_edges : ∀ e ∈ ((AK r hrK).subArborescence
            {entryOf r hrK P hP hh, exitOf r hrK P hP hh} hM2).edges, e ∈ (TK r hrU).edges := by
          intro e he
          rw [PartialArborescence.subArborescence_edges] at he ⊢
          obtain ⟨⟨m, hm⟩, -, hem⟩ := Finset.mem_biUnion.mp he
          have hmM : m ∈ Mset r hrK := by
            rcases Finset.mem_insert.mp hm with rfl | hm'
            · exact haM
            · rw [Finset.mem_singleton.mp hm']; exact hbM
          exact Finset.mem_biUnion.mpr ⟨⟨m, hmM⟩, Finset.mem_attach _ _, hem⟩
        exact Finset.mem_biUnion.mpr ⟨⟨r, hrU⟩, Finset.mem_attach _ _, hsub_edges d.1 hd_sub2⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hdP d hd, hdA⟩)
    have hP₁_cov := hsingle P₁ hP₁
      (fun d hd => Finset.mem_union_left _ (Finset.mem_union_left _
        (List.mem_toFinset.mpr (List.mem_map_of_mem hd))))
      (fun r hr hh => ⟨Finset.mem_filter.mpr ⟨hr, hr, Or.inl hh⟩,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (by simp [optSet, hh]))),
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (by simp [optSet, hh])))⟩)
    have hP₂_cov := hsingle P₂ hP₂
      (fun d hd => Finset.mem_union_left _ (Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map_of_mem hd))))
      (fun r hr hh => ⟨Finset.mem_filter.mpr ⟨hr, hr, Or.inr (Or.inl hh)⟩,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (by simp [optSet, hh]))),
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (by simp [optSet, hh])))⟩)
    have hP₃_cov := hsingle P₃ hP₃
      (fun d hd => Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hd)))
      (fun r hr hh => ⟨Finset.mem_filter.mpr ⟨hr, hr, Or.inr (Or.inr hh)⟩,
        Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [optSet, hh])),
        Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [optSet, hh]))⟩)
    have hStree_sub : S_tree ⊆ TKverts := by
      intro x hx
      simp only [S_tree, Finset.mem_union, ← hP₁_verts, ← hP₂_verts, ← hP₃_verts,
        List.mem_toFinset] at hx
      rcases hx with (h1 | h2) | h3
      · exact hP₁_cov.1 x h1
      · exact hP₂_cov.1 x h2
      · exact hP₃_cov.1 x h3
    have hFK_in : ∀ j ∈ FK, (GK.edges[j]).1 ∈ TKverts ∧ (GK.edges[j]).2 ∈ TKverts := by
      intro j hj
      have hjP : j ∈ PedgesK := (Finset.mem_sdiff.mp hj).1
      have hfrom : ∀ {v : ℕ} (P : List (Dart GK)), IsUPath GK T'.edges r₁ v P →
          (∀ x ∈ uwalkVertices GK r₁ P, x ∈ TKverts) → j ∈ P.map Prod.fst →
          (GK.edges[j]).1 ∈ TKverts ∧ (GK.edges[j]).2 ∈ TKverts := by
        intro v P hP hcovP hmem
        obtain ⟨d, hdP, rfl⟩ := List.mem_map.mp hmem
        have hv := hP.isUWalk.dart_vertices_mem hdP
        rcases dart_endpoints d with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hcovP _ hv.1, h2 ▸ hcovP _ hv.2⟩
        · exact ⟨h2 ▸ hcovP _ hv.2, h1 ▸ hcovP _ hv.1⟩
      simp only [PedgesK, Finset.mem_union, List.mem_toFinset] at hjP
      rcases hjP with (h1 | h2) | h3
      · exact hfrom P₁ hP₁ hP₁_cov.1 h1
      · exact hfrom P₂ hP₂ hP₂_cov.1 h2
      · exact hfrom P₃ hP₃ hP₃_cov.1 h3
    -- Weak connectivity of `FK ∪ TKedges` on `TKverts`.
    have hwalk_reach : ∀ {E : Finset (Fin GK.edges.length)} {a b : ℕ} {l : List (Dart GK)},
        IsUWalk GK E a b l → ∀ x ∈ uwalkVertices GK a l, WeaklyReachable GK E a x := by
      intro E a b l hl x hx
      induction l generalizing a with
      | nil =>
        simp only [uwalkVertices_nil, List.mem_singleton] at hx
        subst hx; exact WeaklyReachable.refl _ _ _
      | cons d ds ih =>
        rw [isUWalk_cons] at hl; rw [uwalkVertices_cons] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact WeaklyReachable.refl _ _ _
        · have hstep : WeaklyReachable GK E a d.reverse.vertex := by
            rw [weaklyReachable_iff]
            refine Relation.ReflTransGen.single (by
              rw [weakAdj_iff]; refine ⟨d.1, hl.1, ?_⟩
              rcases dart_endpoints d with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1.symm.trans hl.2.1, h2.symm⟩
              · exact Or.inr ⟨h2.symm, h1.symm.trans hl.2.1⟩)
          exact hstep.trans (ih hl.2.2 hx')
    have hwalk_relabel : ∀ {v : ℕ} {P : List (Dart GK)},
        IsUWalk GK T'.edges r₁ v P → (∀ d ∈ P, d.1 ∈ FK ∪ TKedges) →
        IsUWalk GK (FK ∪ TKedges) r₁ v P := by
      intro v P
      have hgen : ∀ {a : ℕ} {l : List (Dart GK)},
          IsUWalk GK T'.edges a v l → (∀ d ∈ l, d.1 ∈ FK ∪ TKedges) →
          IsUWalk GK (FK ∪ TKedges) a v l := by
        intro a l hl hle
        induction l generalizing a with
        | nil => rw [isUWalk_nil] at hl ⊢; exact hl
        | cons d ds ih =>
          rw [isUWalk_cons] at hl ⊢
          exact ⟨hle d List.mem_cons_self, hl.2.1,
            ih hl.2.2 fun x hx => hle x (List.mem_cons_of_mem d hx)⟩
      exact hgen
    have hTK_conn : ∀ v ∈ TKverts, WeaklyReachable GK (FK ∪ TKedges) r₁ v := by
      have hfrom_hit : ∀ {r : ℕ} (hrU : r ∈ U) {v : ℕ} (hvTK : v ∈ (TK r hrU).verts)
          {w : ℕ} (P : List (Dart GK)) (hP : IsUPath GK T'.edges r₁ w P)
          (hcovP : (∀ x ∈ uwalkVertices GK r₁ P, x ∈ TKverts) ∧
            (∀ d ∈ P, d.1 ∈ FK ∪ TKedges)),
          hits r (hU_sub_rootsK hrU) P → WeaklyReachable GK (FK ∪ TKedges) r₁ v := by
        intro r hrU v hvTK w P hP hcovP ⟨x, hxP, hxA⟩
        have hx_in_TK : x ∈ (TK r hrU).verts := by
          obtain ⟨⟨r', hr'U⟩, -, hxr'⟩ := Finset.mem_biUnion.mp (hcovP.1 x hxP)
          have hxr'A : x ∈ (AK r' (hU_sub_rootsK hr'U)).verts :=
            ((AK r' (hU_sub_rootsK hr'U)).subArborescence_subset _ _).1 hxr'
          have hreq : r' = r := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (hAK_disj r' (hU_sub_rootsK hr'U) r (hU_sub_rootsK hrU) hne) hxr'A hxA
          subst hreq; exact hxr'
        have hr₁_x : WeaklyReachable GK (FK ∪ TKedges) r₁ x :=
          hwalk_reach (hwalk_relabel hP.isUWalk hcovP.2) x hxP
        have hsubE : (TK r hrU).edges ⊆ FK ∪ TKedges := fun e he =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨r, hrU⟩, Finset.mem_attach _ _, he⟩)
        exact hr₁_x.trans ((((TK r hrU).weaklyReachable hx_in_TK).mono hsubE).symm.trans
          (((TK r hrU).weaklyReachable hvTK).mono hsubE))
      intro v hv
      obtain ⟨⟨r, hrU⟩, -, hvTK⟩ := Finset.mem_biUnion.mp hv
      rcases (Finset.mem_filter.mp hrU).2 with ⟨_, (hh1 | hh2 | hh3)⟩
      · exact hfrom_hit hrU hvTK P₁ hP₁ hP₁_cov hh1
      · exact hfrom_hit hrU hvTK P₂ hP₂ hP₂_cov hh2
      · exact hfrom_hit hrU hvTK P₃ hP₃ hP₃_cov hh3
    have hFKTK_sub_T' : FK ∪ TKedges ⊆ T'.edges := by
      intro j hj
      rcases Finset.mem_union.mp hj with hjF | hjT
      · have hjP := (Finset.mem_sdiff.mp hjF).1
        simp only [PedgesK, Finset.mem_union, List.mem_toFinset, List.mem_map] at hjP
        rcases hjP with (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
        · exact hP₁.isUWalk.mem_edges hd
        · exact hP₂.isUWalk.mem_edges hd
        · exact hP₃.isUWalk.mem_edges hd
      · obtain ⟨⟨r, hrU⟩, -, hjr⟩ := Finset.mem_biUnion.mp hjT
        exact hAKsubT' r (hU_sub_rootsK hrU)
          (((AK r (hU_sub_rootsK hrU)).subArborescence_subset _ _).2 hjr)
    -- Map `FK` back to `I.graph` and assemble `T : MultiRootedPartialArborescence I.graph I.roots`.
    let FG : Finset (Fin I.graph.edges.length) := FK.image fun j => (eMap' j).1
    have hverts_eq : U.attach.biUnion (fun x => (TG x.1 x.2).verts) = TKverts := by
      refine Finset.biUnion_congr rfl fun x _ => (hTK_TG x.1 x.2).1.symm
    have hedges_eq : FG ∪ U.attach.biUnion (fun x => (TG x.1 x.2).edges) =
        (FK ∪ TKedges).image (fun j => (eMap' j).1) := by
      rw [Finset.image_union]
      congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_image, TKedges]
      constructor
      · rintro ⟨r, hrU, he⟩
        rw [← (hTK_TG r hrU).2] at he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        exact ⟨j, ⟨r, hrU, hj⟩, rfl⟩
      · rintro ⟨j, ⟨r, hrU, hj⟩, rfl⟩
        refine ⟨r, hrU, ?_⟩
        rw [← (hTK_TG r hrU).2]
        exact Finset.mem_image_of_mem _ hj
    let T : MultiRootedPartialArborescence I.graph I.roots :=
      { usedRoots := U
        usedRoots_sub := hU_sub_roots
        usedRoots_nonempty := ⟨r₁, hr₁U⟩
        comp := TG
        pairwise_disjoint := fun r₁ h₁ r₂ h₂ hne =>
          (hA_disj r₁ (hU_sub_roots h₁) r₂ (hU_sub_roots h₂) hne).mono
            ((A r₁ (hU_sub_roots h₁)).subArborescence_subset _ _).1
            ((A r₂ (hU_sub_roots h₂)).subArborescence_subset _ _).1
        extraEdges := FG
        extraEdges_disjoint := fun r hrU => by
          rw [Finset.disjoint_left]
          intro e heF heT
          obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp heF
          rw [← (hTK_TG r hrU).2] at heT
          obtain ⟨j', hj'T, heq⟩ := Finset.mem_image.mp heT
          have hjeq : j' = j := eMap'.injective (Subtype.ext heq)
          subst hjeq
          exact (Finset.mem_sdiff.mp hjF).2
            (Finset.mem_biUnion.mpr ⟨⟨r, hU_sub_rootsK hrU⟩, Finset.mem_attach _ _,
              ((AK r (hU_sub_rootsK hrU)).subArborescence_subset _ _).2 hj'T⟩)
        extraEdges_in := fun e he => by
          obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp he
          rw [hverts_eq, ← heMap' j]
          exact hFK_in j hjF
        weakly_connected := fun u hu v hv => by
          rw [hverts_eq] at hu hv
          rw [hedges_eq]
          have hK_uv : WeaklyReachable GK (FK ∪ TKedges) u v :=
            (hTK_conn u hu).symm.trans (hTK_conn v hv)
          clear hv
          rw [weaklyReachable_iff] at hK_uv ⊢
          induction hK_uv with
          | refl => exact Relation.ReflTransGen.refl
          | @tail a b _ hab ih =>
            refine ih.trans (Relation.ReflTransGen.single ?_)
            rw [weakAdj_iff] at hab ⊢
            rcases hab with ⟨j, hj, hdir⟩
            exact ⟨(eMap' j).1, Finset.mem_image_of_mem _ hj, by rwa [← heMap' j]⟩
        acyclic := by
          rw [hedges_eq]
          exact acyclic_of_induced_acyclic eMap' heMap'
            (fun xK hsupp heven => T'.acyclic xK (fun j hj => hFKTK_sub_T' (hsupp j hj)) heven)
            (Finset.Subset.refl _) }
    have hTverts_eq : T.verts = TKverts := by
      ext v; rw [T.mem_verts_iff, ← hverts_eq]
      simp [T]
    refine ⟨T, ?_, ?_⟩
    · intro r hrU
      exact ⟨Mset r (hU_sub_rootsK hrU), hMset_sub r (hU_sub_rootsK hrU),
        hMset_card r (hU_sub_rootsK hrU), rfl, rfl⟩
    · rw [isHalfWeightSeparator_iff]
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨huV, huNotT⟩
      let Gdel : Finset (Fin I.graph.edges.length) :=
        Finset.univ.filter fun e => (I.graph.edges[e]).1 ∉ T.verts ∧ (I.graph.edges[e]).2 ∉ T.verts
      let Cu : Finset ℕ :=
        (vertexFinset I.graph \ T.verts).filter fun v => WeaklyReachable I.graph Gdel u v
      change ∑ v ∈ Cu, w v ≤ (∑ v ∈ vertexFinset I.graph, w v) / 2
      by_cases huK : u ∈ K
      · -- `u ∈ K`: component in `I.graph \ T.verts` embeds into component in `GK \ S_tree`.
        let GKdel : Finset (Fin GK.edges.length) :=
          Finset.univ.filter fun j => (GK.edges[j]).1 ∉ S_tree ∧ (GK.edges[j]).2 ∉ S_tree
        have huGK : u ∈ vertexFinset GK \ S_tree :=
          Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr ((hGK_verts u).mpr huK),
            fun h => huNotT (hTverts_eq ▸ hStree_sub h)⟩
        have hsep_u := (isHalfWeightSeparator_iff GK w S_tree).mp hsepK u huGK
        have hCu_sub : Cu ⊆ (vertexFinset GK \ S_tree).filter
            (fun v => WeaklyReachable GK GKdel u v) := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvS, huv⟩
          rcases Finset.mem_sdiff.mp hvS with ⟨hvV, hvNotT⟩
          have hvK : v ∈ K := hK_closed huK (huv.mono (Finset.subset_univ _))
            (mem_vertexFinset.mp hvV)
          have huvK : WeaklyReachable GK GKdel u v :=
            weaklyReachable_induced_of_closed I.valid hK_closed eMap' heMap'
              (fun e h1 h2 heGdel => by
                have hj_eq : GK.edges[eMap'.symm ⟨e, h1, h2⟩] = I.graph.edges[e] := by
                  rw [heMap']; simp
                have he_notT := (Finset.mem_filter.mp heGdel).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by rw [hj_eq]; exact fun h => he_notT.1 (hTverts_eq ▸ hStree_sub h),
                  by rw [hj_eq]; exact fun h => he_notT.2 (hTverts_eq ▸ hStree_sub h)⟩)
              huK huv
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr ((hGK_verts v).mpr hvK),
              fun h => hvNotT (hTverts_eq ▸ hStree_sub h)⟩, huvK⟩
        have hsum_le1 := Finset.sum_le_sum_of_subset_of_nonneg hCu_sub (fun x _ _ => hw x)
        have hGK_sub_G : vertexFinset GK ⊆ vertexFinset I.graph := by
          intro x hx
          exact mem_vertexFinset.mpr (hK_sub x ((hGK_verts x).mp (mem_vertexFinset.mp hx)))
        have hsum_le2 := Finset.sum_le_sum_of_subset_of_nonneg hGK_sub_G (fun x _ _ => hw x)
        linarith
      · -- `u ∉ K`: `Cu` is disjoint from `K`, so `w(Cu) ≤ w(V) - w(K) < w(V) / 2`.
        have hdisj_CuK : Disjoint Cu K := by
          rw [Finset.disjoint_left]
          intro v hvCu hvK
          have huv := (Finset.mem_filter.mp hvCu).2.mono (Finset.subset_univ _)
          exact huK (hK_closed hvK huv.symm (mem_vertexFinset.mp huV))
        have hunion_sub : Cu ∪ K ⊆ vertexFinset I.graph := by
          intro v hv
          rcases Finset.mem_union.mp hv with hvCu | hvK
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvCu).1).1
          · exact mem_vertexFinset.mpr (hK_sub v hvK)
        have hsum_union : ∑ v ∈ Cu, w v + ∑ v ∈ K, w v ≤ ∑ v ∈ vertexFinset I.graph, w v := by
          rw [← Finset.sum_union hdisj_CuK]
          exact Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun x _ _ => hw x)
        linarith
  · -- Case A: Every weakly connected component of `I.graph` already has weight `≤ |X| / 2`.
    push Not at hheavy
    obtain ⟨r₀, hr₀⟩ := I.roots_nonempty
    let T := MultiRootedPartialArborescence.singleton I.graph I.roots r₀ hr₀ (I.roots_sub r₀ hr₀)
    refine ⟨T, ?_, ?_⟩
    · intro r hr
      refine ⟨∅, fun m hm => (Finset.notMem_empty m hm).elim, by simp, ?_, ?_⟩
      · rw [(MultiRootedPartialArborescence.singleton_comp_eq
            I.graph I.roots r₀ hr₀ (I.roots_sub r₀ hr₀) r hr).1,
          PartialArborescence.subArborescence_verts]
        simp
      · rw [(MultiRootedPartialArborescence.singleton_comp_eq
            I.graph I.roots r₀ hr₀ (I.roots_sub r₀ hr₀) r hr).2,
          PartialArborescence.subArborescence_edges]
        simp
    · rw [isHalfWeightSeparator_iff]
      intro u hu
      have huV : u ∈ vertexFinset I.graph := (Finset.mem_sdiff.mp hu).1
      refine le_trans ?_ (hheavy u huV)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hw v)
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, huv⟩
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hvS).1, huv.mono (Finset.subset_univ _)⟩

end Papers.arxiv_2302_04747
