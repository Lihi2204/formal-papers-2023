/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxin Ma, Hongliang Lu, "A
   characterization on orientations of graphs avoiding given lists on out-degrees",
   arXiv:2310.15650, https://arxiv.org/abs/2310.15650v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15650/README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Graph.Orientation.ListAvoiding
public import Mathlib.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Orientation.Indegree

/-!
# Definitions for List-Avoiding Orientations and Parity Traces

This module formalizes the core definitions from Xinxin Ma and Hongliang Lu, *A characterization on
orientations of graphs avoiding given lists on out-degrees* (`arXiv:2310.15650v1`), on finite
loopless multigraphs `G : Graph α β`:

* `IsHOrientation`, `HasHOrientation`, `IsFeasibleAt`: `H`-orientations and vertex feasibility.
* `IsDense`: dense pairs `(G, H)` with connected `G`, nonempty `H v ⊆ [0, d_G(v)]`, and no two
  consecutive missing integers in `[0, d_G(v)]`.
* `feasibleOutDegrees`: the feasible outdegree set `D^+_{G,H}(u)` when all vertices `v ≠ u` are
  feasible.
* `IsOddSet`, `IsEvenSet`, `HasFixedParity`, `V1Init`, `V2Init`: fixed-parity lists and vertices.
* `ParityTrace`: recursive parity-trace sequences `(x_1, ..., x_k)` of non-fixed-parity vertices
  together with per-step parity choices and final partition `(V¹, V²)`.
* `modEq_two_ncard_of_forall_outdegree_parity`, `not_modEq_two_ncard_of_mismatch_at`: parity
  handshaking identities modulo `2`.
* `akbariConjecture`: alias to `Graph.ForbiddenOutDegreeConjecture` for Conjecture `\label{AK}`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15650v1`):

* Section 1 (`L77-79`, `L92-97`): `IsHOrientation`, `HasHOrientation`, `IsDense`.
* Conjecture `\label{AK}` (`L83-87`): `akbariConjecture`, `akbariConjecture_iff_upstream`.
* Section 1 (`L100-123`): `IsOddSet`, `IsEvenSet`, `HasFixedParity`, `V1Init`,
  `V2Init`, `ParityTrace`, `ParityTrace.V1`, `ParityTrace.V2`.
* Section 2 (`L131-132`, `L162-165`, `L177`): `IsFeasibleAt`, `feasibleOutDegrees`,
  `edgeCountInduced`, `incEdgeCount`.
* Sections 2–3 (`L220-225`, `L238`, `L291-292`): `modEq_two_ncard_of_forall_outdegree_parity`,
  `not_modEq_two_ncard_of_mismatch_at`.

## Formalization Notes

None.
-/

public section

open Finset Set
open scoped Graph

namespace Papers.arxiv_2310_15650

universe u v

section CoreDefs

variable {α : Type u} {β : Type v}

/-- Vertex `v` is feasible in orientation `o` with respect to outdegree lists `H` if
`o.outdegree v ∈ H v`. -/
def IsFeasibleAt (G : Graph α β) [Fintype E(G)] (o : G.Orientation) (H : V(G) → Set ℕ)
    (v : V(G)) : Prop :=
  o.outdegree v ∈ H v

/-- Unfolding characterization of `IsFeasibleAt`. -/
theorem isFeasibleAt_def (G : Graph α β) [Fintype E(G)] (o : G.Orientation) (H : V(G) → Set ℕ)
    (v : V(G)) : IsFeasibleAt G o H v ↔ o.outdegree v ∈ H v :=
  Iff.rfl

/-- An orientation `o` is an `H`-orientation if every vertex `v ∈ V(G)` is feasible under `o`. -/
def IsHOrientation (G : Graph α β) [Fintype E(G)] (o : G.Orientation) (H : V(G) → Set ℕ) : Prop :=
  ∀ v : V(G), o.outdegree v ∈ H v

/-- Unfolding characterization of `IsHOrientation`. -/
theorem isHOrientation_def (G : Graph α β) [Fintype E(G)] (o : G.Orientation) (H : V(G) → Set ℕ) :
    IsHOrientation G o H ↔ ∀ v : V(G), o.outdegree v ∈ H v :=
  Iff.rfl

/-- Simp characterization of `IsHOrientation` via `IsFeasibleAt`. -/
@[simp]
theorem isHOrientation_iff_forall_isFeasibleAt (G : Graph α β) [Fintype E(G)]
    (o : G.Orientation) (H : V(G) → Set ℕ) :
    IsHOrientation G o H ↔ ∀ v : V(G), IsFeasibleAt G o H v :=
  Iff.rfl

/-- Existence of an `H`-orientation on `G`. -/
def HasHOrientation (G : Graph α β) [Fintype E(G)] (H : V(G) → Set ℕ) : Prop :=
  ∃ o : G.Orientation, IsHOrientation G o H

/-- Unfolding characterization of `HasHOrientation`. -/
theorem hasHOrientation_def (G : Graph α β) [Fintype E(G)] (H : V(G) → Set ℕ) :
    HasHOrientation G H ↔ ∃ o : G.Orientation, IsHOrientation G o H :=
  Iff.rfl

/-- Connection to upstream `Graph.Orientation.IsAvoiding`: `o` is an `H`-orientation iff it
avoids `F` where `F v = {k ≤ G.degree v.1 | k ∉ H v}`. -/
theorem isHOrientation_iff_isAvoiding (G : Graph α β) [Fintype E(G)] (o : G.Orientation)
    (H : V(G) → Set ℕ) (F : V(G) → Finset ℕ)
    (hF : ∀ v : V(G), ∀ k ≤ G.degree v.1, k ∈ F v ↔ k ∉ H v) :
    IsHOrientation G o H ↔ o.IsAvoiding F := by
  rw [isHOrientation_def, Graph.Orientation.isAvoiding_def]
  refine forall_congr' fun v ↦ ?_
  have hle : o.outdegree v ≤ G.degree v.1 := by
    have hsum := o.indegree_add_outdegree_eq_degree v
    omega
  constructor
  · intro hvmem hFv
    exact ((hF v _ hle).mp hFv) hvmem
  · intro hnFv
    by_contra hnout
    exact hnFv ((hF v _ hle).mpr hnout)

/-- A pair `(G, H)` is dense if `G` is connected, `H v` is a nonempty subset of `[0, d_G(v)]` for
each vertex `v`, and `i ∉ H v → i + 1 ∈ H v` holds for all `i + 1 ≤ d_G(v)`. -/
structure IsDense (G : Graph α β) (H : V(G) → Set ℕ) : Prop where
  /-- The underlying multigraph `G` is connected. -/
  connected : G.Connected
  /-- Every list `H v` is nonempty (reflecting standing bounds `min H(v) ≥ 0`, `max H(v) ≤ d_G(v)`).
  -/
  nonempty : ∀ v : V(G), (H v).Nonempty
  /-- Every list `H v` is contained in `[0, G.degree v]`. -/
  subset_Icc : ∀ v : V(G), H v ⊆ Set.Icc 0 (G.degree v.1)
  /-- No two consecutive integers in `[0, G.degree v]` are both omitted from `H v`. -/
  step_mem : ∀ v : V(G), ∀ i : ℕ, i + 1 ≤ G.degree v.1 → i ∉ H v → i + 1 ∈ H v

/-- Unfolding characterization of `IsDense`. -/
theorem isDense_iff (G : Graph α β) (H : V(G) → Set ℕ) :
    IsDense G H ↔
      G.Connected ∧ (∀ v : V(G), (H v).Nonempty) ∧ (∀ v : V(G), H v ⊆ Set.Icc 0 (G.degree v.1)) ∧
        ∀ v : V(G), ∀ i : ℕ, i + 1 ≤ G.degree v.1 → i ∉ H v → i + 1 ∈ H v :=
  ⟨fun h ↦ ⟨h.connected, h.nonempty, h.subset_Icc, h.step_mem⟩,
    fun ⟨hc, hne, hsub, hstep⟩ ↦ ⟨hc, hne, hsub, hstep⟩⟩

/-- Backward density property: if `i ∈ [1, d_G(v)]` is omitted from `H v`, then `i - 1 ∈ H v`. -/
theorem IsDense.pred_mem {G : Graph α β} {H : V(G) → Set ℕ} (hH : IsDense G H)
    {v : V(G)} {i : ℕ} (hi0 : 0 < i) (hid : i ≤ G.degree v.1) (hiH : i ∉ H v) :
    i - 1 ∈ H v := by
  by_contra hprev
  have h1 : (i - 1) + 1 ≤ G.degree v.1 := by omega
  have h2 := hH.step_mem v (i - 1) h1 hprev
  have h3 : i - 1 + 1 = i := by omega
  rw [h3] at h2
  exact hiH h2

/-- General step property when an endpoint `k ≤ d` differs by `± 1` from a missing integer
`j ≤ d`. -/
theorem mem_of_notMem_of_abs_eq_one {d : ℕ} {S : Set ℕ}
    (hstep : ∀ i : ℕ, i + 1 ≤ d → i ∉ S → i + 1 ∈ S)
    {j k : ℕ} (hj_le : j ≤ d) (hk_le : k ≤ d) (hj : j ∉ S)
    (hdiff : (j + 1 = k) ∨ (k + 1 = j)) : k ∈ S := by
  rcases hdiff with rfl | rfl
  · exact hstep j hk_le hj
  · by_contra hkS
    exact hj (hstep k hj_le hkS)

/-- The set `D^+_{G,H}(u)` of outdegrees achievable at `u` among orientations feasible at every
vertex `v ≠ u`. -/
def feasibleOutDegrees (G : Graph α β) [Fintype E(G)] (H : V(G) → Set ℕ) (u : V(G)) : Set ℕ :=
  {k : ℕ | ∃ o : G.Orientation, o.outdegree u = k ∧ ∀ v : V(G), v ≠ u → o.outdegree v ∈ H v}

/-- Membership characterization for `feasibleOutDegrees`. -/
@[simp]
theorem mem_feasibleOutDegrees (G : Graph α β) [Fintype E(G)] {H : V(G) → Set ℕ}
    {u : V(G)} {k : ℕ} :
    k ∈ feasibleOutDegrees G H u ↔
      ∃ o : G.Orientation, o.outdegree u = k ∧ ∀ v : V(G), v ≠ u → o.outdegree v ∈ H v :=
  Iff.rfl

/-- Every element of `feasibleOutDegrees G H u` is at most `G.degree u`. -/
theorem feasibleOutDegrees_subset_Icc (G : Graph α β) [Fintype E(G)] (H : V(G) → Set ℕ)
    (u : V(G)) : feasibleOutDegrees G H u ⊆ Set.Icc 0 (G.degree u.1) := by
  rintro k ⟨o, rfl, _⟩
  refine ⟨Nat.zero_le _, ?_⟩
  have hsum := o.indegree_add_outdegree_eq_degree u
  omega

/-- A set of natural numbers is *odd* if it is nonempty and consists solely of odd numbers. -/
def IsOddSet (S : Set ℕ) : Prop :=
  S.Nonempty ∧ ∀ n ∈ S, Odd n

/-- Unfolding characterization of `IsOddSet`. -/
theorem isOddSet_def (S : Set ℕ) : IsOddSet S ↔ S.Nonempty ∧ ∀ n ∈ S, Odd n :=
  Iff.rfl

/-- A set of natural numbers is *even* if it is nonempty and consists solely of even numbers. -/
def IsEvenSet (S : Set ℕ) : Prop :=
  S.Nonempty ∧ ∀ n ∈ S, Even n

/-- Unfolding characterization of `IsEvenSet`. -/
theorem isEvenSet_def (S : Set ℕ) : IsEvenSet S ↔ S.Nonempty ∧ ∀ n ∈ S, Even n :=
  Iff.rfl

/-- `IsOddSet` and `IsEvenSet` are mutually exclusive. -/
theorem IsOddSet.not_isEvenSet {S : Set ℕ} (h : IsOddSet S) : ¬ IsEvenSet S := by
  intro heven
  obtain ⟨x, hx⟩ := h.1
  exact (Nat.not_even_iff_odd.mpr (h.2 x hx)) (heven.2 x hx)

/-- `IsEvenSet` and `IsOddSet` are mutually exclusive. -/
theorem IsEvenSet.not_isOddSet {S : Set ℕ} (h : IsEvenSet S) : ¬ IsOddSet S :=
  fun hodd ↦ hodd.not_isEvenSet h

/-- A set of natural numbers has *fixed parity* if it is odd or even. -/
def HasFixedParity (S : Set ℕ) : Prop :=
  IsOddSet S ∨ IsEvenSet S

/-- Unfolding characterization of `HasFixedParity`. -/
theorem hasFixedParity_def (S : Set ℕ) : HasFixedParity S ↔ IsOddSet S ∨ IsEvenSet S :=
  Iff.rfl

/-- Initial odd-vertex set `V^1_0`. -/
def V1Init (G : Graph α β) (H : V(G) → Set ℕ) : Set V(G) :=
  {x : V(G) | IsOddSet (H x)}

/-- Initial even-vertex set `V^2_0`. -/
def V2Init (G : Graph α β) (H : V(G) → Set ℕ) : Set V(G) :=
  {x : V(G) | IsEvenSet (H x)}

@[simp]
theorem mem_V1Init {G : Graph α β} {H : V(G) → Set ℕ} {x : V(G)} :
    x ∈ V1Init G H ↔ IsOddSet (H x) :=
  Iff.rfl

@[simp]
theorem mem_V2Init {G : Graph α β} {H : V(G) → Set ℕ} {x : V(G)} :
    x ∈ V2Init G H ↔ IsEvenSet (H x) :=
  Iff.rfl

/-- `V1Init G H` and `V2Init G H` are always disjoint. -/
theorem disjoint_V1Init_V2Init (G : Graph α β) (H : V(G) → Set ℕ) :
    Disjoint (V1Init G H) (V2Init G H) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hx1.not_isEvenSet hx2

/-- A vertex belongs to `V1Init G H ∪ V2Init G H` iff `H x` has fixed parity. -/
theorem mem_V1Init_union_V2Init_iff {G : Graph α β} {H : V(G) → Set ℕ} {x : V(G)} :
    x ∈ V1Init G H ∪ V2Init G H ↔ HasFixedParity (H x) :=
  Iff.rfl

/-- If `H v` satisfies the dense step condition and has fixed parity, then `H v` contains all
integers in `[0, d_G(v)]` of that parity. -/
theorem dense_eq_all_odd_or_even_of_hasFixedParity {d : ℕ} {S : Set ℕ}
    (hne : S.Nonempty) (hsub : S ⊆ Set.Icc 0 d)
    (hstep : ∀ i : ℕ, i + 1 ≤ d → i ∉ S → i + 1 ∈ S)
    (hpar : HasFixedParity S) :
    (S = {k ∈ Set.Icc 0 d | Odd k}) ∨ (S = {k ∈ Set.Icc 0 d | Even k}) := by
  rcases hpar with hodd | heven
  · refine Or.inl ?_
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and]
    refine ⟨fun hk ↦ ⟨(hsub hk).2, hodd.2 k hk⟩, fun ⟨hkd, hkodd⟩ ↦ ?_⟩
    by_contra hkS
    by_cases hk0 : k = 0
    · subst hk0; exact Nat.not_odd_zero hkodd
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      by_cases hprev : k - 1 ∈ S
      · exact Nat.not_even_iff_odd.mpr (hodd.2 (k - 1) hprev) (Nat.Odd.sub_odd hkodd odd_one)
      · exact hkS (by simpa [Nat.sub_add_cancel hkpos] using hstep (k - 1) (by omega) hprev)
  · refine Or.inr ?_
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and]
    refine ⟨fun hk ↦ ⟨(hsub hk).2, heven.2 k hk⟩, fun ⟨hkd, hkeven⟩ ↦ ?_⟩
    by_contra hkS
    by_cases hkd_lt : k < d
    · have hnext := hstep k hkd_lt hkS
      rcases hkeven with ⟨m, rfl⟩
      exact (Nat.not_even_iff_odd.mpr ⟨m, by omega⟩) (heven.2 (m + m + 1) hnext)
    · have hkd_eq : k = d := by omega
      subst hkd_eq
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨y, hy⟩ := hne
        have hy0 : y = 0 := Nat.le_zero.mp (hsub hy).2
        subst hy0
        exact hkS hy
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        by_cases hprev : k - 1 ∈ S
        · have hodd : Odd (k - 1) := by
            rcases hkeven with ⟨m, hm⟩
            refine ⟨m - 1, ?_⟩
            omega
          exact (Nat.not_even_iff_odd.mpr hodd) (heven.2 (k - 1) hprev)
        · exact hkS (by simpa [Nat.sub_add_cancel hkpos] using hstep (k - 1) (by omega) hprev)

/-- Number of edges `e(S) = |E(G[S])|` with both endpoints in `S`. -/
noncomputable def edgeCountInduced (G : Graph α β) (S : Set α) : ℕ :=
  E(G.induce S).ncard

/-- Unfolding characterization of `edgeCountInduced`. -/
theorem edgeCountInduced_def (G : Graph α β) (S : Set α) :
    edgeCountInduced G S = E(G.induce S).ncard := (rfl)

/-- Number of edges `d_G(x, S)` in `G` joining `x` to a vertex in `S`. -/
noncomputable def incEdgeCount (G : Graph α β) (x : α) (S : Set α) : ℕ :=
  {e : β | ∃ y ∈ S, G.IsLink e x y}.ncard

/-- Unfolding characterization of `incEdgeCount`. -/
theorem incEdgeCount_def (G : Graph α β) (x : α) (S : Set α) :
    incEdgeCount G x S = {e : β | ∃ y ∈ S, G.IsLink e x y}.ncard := (rfl)

/-- The set of actual vertices of `G` lying in a connected component `C` of `G - x`. -/
def compVerts (G : Graph α β) (x : α) (C : (G.deleteVerts {x}).ConnectedComponent) : Set V(G) :=
  {v : V(G) | v.1 ∈ V(C.1)}

@[simp]
theorem mem_compVerts {G : Graph α β} {x : α} {C : (G.deleteVerts {x}).ConnectedComponent}
    {v : V(G)} : v ∈ compVerts G x C ↔ v.1 ∈ V(C.1) :=
  Iff.rfl

/-- A component `C` of `G - x` is covered by `V1 ∪ V2` if every vertex of `C` lies in `V1 ∪ V2`. -/
def CompInUnion (G : Graph α β) (V1 V2 : Set V(G)) (x : α)
    (C : (G.deleteVerts {x}).ConnectedComponent) : Prop :=
  compVerts G x C ⊆ V1 ∪ V2

/-- Unfolding characterization of `CompInUnion`. -/
theorem compInUnion_def (G : Graph α β) (V1 V2 : Set V(G)) (x : α)
    (C : (G.deleteVerts {x}).ConnectedComponent) :
    CompInUnion G V1 V2 x C ↔ compVerts G x C ⊆ V1 ∪ V2 :=
  Iff.rfl

/-- Lower bound `l_i` for vertex `x` relative to partial partition `(V1, V2)`: number of components
`C ⊆ V1 ∪ V2` of `G - x` with `|C ∩ V1| + e(C) ≢ d_G(x, C) [MOD 2]`. -/
noncomputable def lowerCount (G : Graph α β) (V1 V2 : Set V(G)) (x : V(G)) : ℕ :=
  Nat.card {C : (G.deleteVerts {x.1}).ConnectedComponent //
    CompInUnion G V1 V2 x.1 C ∧
      ¬ ((compVerts G x.1 C ∩ V1).ncard + edgeCountInduced G V(C.1) ≡
        incEdgeCount G x.1 V(C.1) [MOD 2])}

/-- Unfolding characterization of `lowerCount`. -/
theorem lowerCount_def (G : Graph α β) (V1 V2 : Set V(G)) (x : V(G)) :
    lowerCount G V1 V2 x =
      Nat.card {C : (G.deleteVerts {x.1}).ConnectedComponent //
        CompInUnion G V1 V2 x.1 C ∧
          ¬ ((compVerts G x.1 C ∩ V1).ncard + edgeCountInduced G V(C.1) ≡
            incEdgeCount G x.1 V(C.1) [MOD 2])} := (rfl)

/-- Upper deficit `t_i` for vertex `x` relative to partial partition `(V1, V2)`: number of
components `C ⊆ V1 ∪ V2` of `G - x` with `|C ∩ V1| ≢ e(C) [MOD 2]`. -/
noncomputable def upperDrop (G : Graph α β) (V1 V2 : Set V(G)) (x : V(G)) : ℕ :=
  Nat.card {C : (G.deleteVerts {x.1}).ConnectedComponent //
    CompInUnion G V1 V2 x.1 C ∧
      ¬ ((compVerts G x.1 C ∩ V1).ncard ≡ edgeCountInduced G V(C.1) [MOD 2])}

/-- Unfolding characterization of `upperDrop`. -/
theorem upperDrop_def (G : Graph α β) (V1 V2 : Set V(G)) (x : V(G)) :
    upperDrop G V1 V2 x =
      Nat.card {C : (G.deleteVerts {x.1}).ConnectedComponent //
        CompInUnion G V1 V2 x.1 C ∧
          ¬ ((compVerts G x.1 C ∩ V1).ncard ≡ edgeCountInduced G V(C.1) [MOD 2])} := (rfl)

/-- Upper bound `u_i = d_G(x) - t_i` in the parity-trace definition. -/
noncomputable def upperBound (G : Graph α β) (V1 V2 : Set V(G)) (x : V(G)) : ℕ :=
  G.degree x.1 - upperDrop G V1 V2 x

/-- Unfolding characterization of `upperBound`. -/
theorem upperBound_def (G : Graph α β) (V1 V2 : Set V(G)) (x : V(G)) :
    upperBound G V1 V2 x = G.degree x.1 - upperDrop G V1 V2 x := (rfl)

/-- Accumulate `(V^1_i, V^2_i)` along a sequence of `(vertex, isOdd)` parity assignments starting
from `(V1₀, V2₀)`. -/
def traceSets {γ : Type*} (V1₀ V2₀ : Set γ) (steps : List (γ × Bool)) : Set γ × Set γ :=
  steps.foldl
    (fun p sb ↦ if sb.2 then (insert sb.1 p.1, p.2) else (p.1, insert sb.1 p.2))
    (V1₀, V2₀)

@[simp]
theorem traceSets_nil {γ : Type*} (V1₀ V2₀ : Set γ) :
    traceSets V1₀ V2₀ [] = (V1₀, V2₀) := (rfl)

/-- Cons unfolding for `traceSets`. -/
theorem traceSets_cons {γ : Type*} (V1₀ V2₀ : Set γ) (s : γ × Bool) (rest : List (γ × Bool)) :
    traceSets V1₀ V2₀ (s :: rest) =
      traceSets (if s.2 then insert s.1 V1₀ else V1₀)
        (if s.2 then V2₀ else insert s.1 V2₀) rest := by
  cases hb : s.2 <;> simp [traceSets, hb]

/-- Append composition law for `traceSets`. -/
theorem traceSets_append {γ : Type*} (V1₀ V2₀ : Set γ) (s₁ s₂ : List (γ × Bool)) :
    traceSets V1₀ V2₀ (s₁ ++ s₂) =
      traceSets (traceSets V1₀ V2₀ s₁).1 (traceSets V1₀ V2₀ s₁).2 s₂ := by
  simp [traceSets, List.foldl_append]

@[simp]
theorem traceSets_concat {γ : Type*} (V1₀ V2₀ : Set γ) (s : List (γ × Bool)) (x : γ) (b : Bool) :
    traceSets V1₀ V2₀ (s ++ [(x, b)]) =
      let p := traceSets V1₀ V2₀ s
      if b then (insert x p.1, p.2) else (p.1, insert x p.2) := by
  rw [traceSets_append]
  cases b <;> rfl

/-- Membership invariance of `traceSets`: the union `(traceSets V1₀ V2₀ s).1 ∪ .2` equals
`V1₀ ∪ V2₀ ∪ {x | x ∈ s.map Prod.fst}`. -/
theorem traceSets_union_eq {γ : Type*} (V1₀ V2₀ : Set γ) (s : List (γ × Bool)) :
    (traceSets V1₀ V2₀ s).1 ∪ (traceSets V1₀ V2₀ s).2 =
      V1₀ ∪ V2₀ ∪ {x | x ∈ s.map Prod.fst} := by
  induction s generalizing V1₀ V2₀ with
  | nil => simp [traceSets]
  | @cons hd tl ih =>
    rw [traceSets_cons, ih]
    ext x
    cases hb : hd.2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons,
        Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq] <;>
      tauto

/-- Disjointness preservation under `traceSets` when vertices in `s` are distinct and outside
`V1₀ ∪ V2₀`. -/
theorem traceSets_disjoint {γ : Type*} (V1₀ V2₀ : Set γ) (s : List (γ × Bool))
    (hdisj : Disjoint V1₀ V2₀) (hnodup : (s.map Prod.fst).Nodup)
    (hfresh : ∀ x ∈ s.map Prod.fst, x ∉ V1₀ ∪ V2₀) :
    Disjoint (traceSets V1₀ V2₀ s).1 (traceSets V1₀ V2₀ s).2 := by
  induction s generalizing V1₀ V2₀ with
  | nil => simpa [traceSets]
  | @cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [traceSets_cons]
    refine ih _ _ ?_ hnodup.2 ?_
    · have hhd : hd.1 ∉ V1₀ ∪ V2₀ := hfresh hd.1 (by simp)
      cases hb : hd.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Set.disjoint_insert_right.mpr ⟨fun h1 ↦ hhd (Or.inl h1), hdisj⟩
      · exact Set.disjoint_insert_left.mpr ⟨fun h2 ↦ hhd (Or.inr h2), hdisj⟩
    · intro x hx
      have hx' : x ∈ (hd :: tl).map Prod.fst := by simp [hx]
      have hne : x ≠ hd.1 := fun heq ↦ hnodup.1 (heq ▸ hx)
      have hnot := hfresh x hx'
      cases hb : hd.2
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_union, Set.mem_insert_iff,
          hne, false_or, not_or]
        exact ⟨fun h1 ↦ hnot (Or.inl h1), fun h2 ↦ hnot (Or.inr h2)⟩
      · simp only [↓reduceIte, Set.mem_union, Set.mem_insert_iff, hne, false_or, not_or]
        exact ⟨fun h1 ↦ hnot (Or.inl h1), fun h2 ↦ hnot (Or.inr h2)⟩

/-- If `v ∈ V1₀`, then `v` remains in `(traceSets V1₀ V2₀ s).1`. -/
theorem subset_traceSets_fst {γ : Type*} (V1₀ V2₀ : Set γ) (s : List (γ × Bool)) :
    V1₀ ⊆ (traceSets V1₀ V2₀ s).1 := by
  induction s generalizing V1₀ V2₀ with
  | nil => exact Subset.rfl
  | @cons hd tl ih =>
    rw [traceSets_cons]
    cases hb : hd.2
    · exact ih V1₀ (insert hd.1 V2₀)
    · exact (Set.subset_insert _ _).trans (ih _ _)

/-- If `v ∈ V2₀`, then `v` remains in `(traceSets V1₀ V2₀ s).2`. -/
theorem subset_traceSets_snd {γ : Type*} (V1₀ V2₀ : Set γ) (s : List (γ × Bool)) :
    V2₀ ⊆ (traceSets V1₀ V2₀ s).2 := by
  induction s generalizing V1₀ V2₀ with
  | nil => exact Subset.rfl
  | @cons hd tl ih =>
    rw [traceSets_cons]
    cases hb : hd.2
    · exact (Set.subset_insert _ _).trans (ih _ _)
    · exact ih (insert hd.1 V1₀) V2₀

/-- A *parity trace* of `(G, H)` is an ordering `(x_1, ..., x_k)` of `V(G) \ (V^1_0 ∪ V^2_0)`
together with per-step parity choices `b_i : Bool` (`true` for odd / `V^1_i`, `false` for even /
`V^2_i`) such that at every step `i`, all elements in `[l_i, u_i] ∩ H(x_i)` share the chosen
parity `b_i` (when `[l_i, u_i] ∩ H(x_i) = ∅`, either choice is permitted). -/
structure ParityTrace (G : Graph α β) (H : V(G) → Set ℕ) where
  /-- Ordered list of `(x_i, isOdd_i)` steps. -/
  steps : List (V(G) × Bool)
  /-- Each non-fixed-parity vertex appears at most once. -/
  nodup_vertices : (steps.map Prod.fst).Nodup
  /-- The trace orders precisely `V(G) \ (V^1_0 ∪ V^2_0)`. -/
  covers_unfixed : ∀ v : V(G), v ∈ steps.map Prod.fst ↔ v ∉ V1Init G H ∪ V2Init G H
  /-- Parity condition `\label{parity}` at each step `i`. -/
  step_parity : ∀ (i : ℕ) (hi : i < steps.length),
    let prev := traceSets (V1Init G H) (V2Init G H) (steps.take i)
    let l := lowerCount G prev.1 prev.2 steps[i].1
    let u := upperBound G prev.1 prev.2 steps[i].1
    ∀ m ∈ Set.Icc l u ∩ H steps[i].1, if steps[i].2 then Odd m else Even m

/-- The final odd-assigned vertex set `V^1 = V^1_k` of a parity trace. -/
def ParityTrace.V1 {G : Graph α β} {H : V(G) → Set ℕ} (T : ParityTrace G H) : Set V(G) :=
  (traceSets (V1Init G H) (V2Init G H) T.steps).1

/-- The final even-assigned vertex set `V^2 = V^2_k` of a parity trace. -/
def ParityTrace.V2 {G : Graph α β} {H : V(G) → Set ℕ} (T : ParityTrace G H) : Set V(G) :=
  (traceSets (V1Init G H) (V2Init G H) T.steps).2

/-- Unfolding characterization of `ParityTrace.V1`. -/
theorem ParityTrace.V1_def {G : Graph α β} {H : V(G) → Set ℕ} (T : ParityTrace G H) :
    T.V1 = (traceSets (V1Init G H) (V2Init G H) T.steps).1 := (rfl)

/-- Unfolding characterization of `ParityTrace.V2`. -/
theorem ParityTrace.V2_def {G : Graph α β} {H : V(G) → Set ℕ} (T : ParityTrace G H) :
    T.V2 = (traceSets (V1Init G H) (V2Init G H) T.steps).2 := (rfl)

/-- `T.V1` and `T.V2` partition `V(G)`: their union is `Set.univ`. -/
theorem ParityTrace.V1_union_V2 {G : Graph α β} {H : V(G) → Set ℕ} (T : ParityTrace G H) :
    T.V1 ∪ T.V2 = Set.univ := by
  rw [V1_def, V2_def, traceSets_union_eq]
  ext v
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases hv : v ∈ V1Init G H ∪ V2Init G H
  · exact Or.inl hv
  · exact Or.inr ((T.covers_unfixed v).mpr hv)

/-- `T.V1` and `T.V2` are disjoint. -/
theorem ParityTrace.disjoint_V1_V2 {G : Graph α β} {H : V(G) → Set ℕ} (T : ParityTrace G H) :
    Disjoint T.V1 T.V2 :=
  traceSets_disjoint (V1Init G H) (V2Init G H) T.steps
    (disjoint_V1Init_V2Init G H) T.nodup_vertices (fun v hv ↦ (T.covers_unfixed v).mp hv)

/-- **Akbari et al. (2020) Generalized Forbidden Outdegree Conjecture**: alias for
the canonical upstream predicate `Graph.ForbiddenOutDegreeConjecture` in
`PaperLib.Combinatorics.Graph.Orientation.ListAvoiding`. -/
abbrev akbariConjecture : Prop :=
  Graph.ForbiddenOutDegreeConjecture.{u, v}

/-- Characterization of `akbariConjecture` in terms of `Graph.ForbiddenOutDegreeConjecture`. -/
theorem akbariConjecture_iff_upstream :
    akbariConjecture.{u, v} ↔ Graph.ForbiddenOutDegreeConjecture.{u, v} :=
  Iff.rfl

end CoreDefs

section ParityCounting

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- If every vertex `x` has `Odd (o.outdegree x) ↔ x ∈ V1`, then `|V1| ≡ e(G) [MOD 2]`. -/
theorem modEq_two_ncard_of_forall_outdegree_parity (G : Graph α β) [Fintype E(G)] [Finite V(G)]
    (o : G.Orientation) (V1 : Set V(G))
    (hpar : ∀ x : V(G), Odd (o.outdegree x) ↔ x ∈ V1) :
    V1.ncard ≡ E(G).ncard [MOD 2] := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have hsum := o.sum_outdegree
  have hE : E(G).ncard = Fintype.card E(G) := (Set.fintypeCard_eq_ncard E(G)).symm
  have hV1 : V1.ncard = (Finset.univ.filter (· ∈ V1)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  have hpar_mod : ∀ x : V(G), o.outdegree x % 2 = if x ∈ V1 then 1 else 0 := by
    intro x
    by_cases hx : x ∈ V1
    · simp only [hx, ↓reduceIte]
      exact Nat.odd_iff.mp ((hpar x).mpr hx)
    · simp only [hx, ↓reduceIte]
      exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp (fun hodd ↦ hx ((hpar x).mp hodd)))
  have hsum_mod : (∑ x : V(G), o.outdegree x) % 2 =
      (∑ x : V(G), if x ∈ V1 then 1 else 0) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hpar_mod x]
    by_cases hx : x ∈ V1 <;> simp [hx]
  have hcard_sum : (Finset.univ.filter (· ∈ V1)).card =
      ∑ x : V(G), if x ∈ V1 then 1 else 0 := by
    rw [Finset.card_filter]
  rw [Nat.ModEq, hV1, hE, ← hsum, hsum_mod, hcard_sum]

/-- If `Odd (o.outdegree x) ↔ x ∈ V1` holds at all `x ≠ v` and fails at `v`, then
`|V1| ≢ e(G) [MOD 2]`. -/
theorem not_modEq_two_ncard_of_mismatch_at (G : Graph α β) [Fintype E(G)] [Finite V(G)]
    (o : G.Orientation) (V1 : Set V(G)) (v : V(G))
    (hpar : ∀ x : V(G), x ≠ v → (Odd (o.outdegree x) ↔ x ∈ V1))
    (hmis : ¬ (Odd (o.outdegree v) ↔ v ∈ V1)) :
    ¬ (V1.ncard ≡ E(G).ncard [MOD 2]) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have hsum := o.sum_outdegree
  have hE : E(G).ncard = Fintype.card E(G) := (Set.fintypeCard_eq_ncard E(G)).symm
  have hV1 : V1.ncard = (Finset.univ.filter (· ∈ V1)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  have hcard_sum : (Finset.univ.filter (· ∈ V1)).card =
      ∑ x : V(G), if x ∈ V1 then 1 else 0 := by
    rw [Finset.card_filter]
  have hpar_mod : ∀ x : V(G), x ≠ v → o.outdegree x % 2 = if x ∈ V1 then 1 else 0 := by
    intro x hxv
    by_cases hx : x ∈ V1
    · simp only [hx, ↓reduceIte]
      exact Nat.odd_iff.mp ((hpar x hxv).mpr hx)
    · simp only [hx, ↓reduceIte]
      exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp (fun hodd ↦ hx ((hpar x hxv).mp hodd)))
  have hmis_mod : o.outdegree v % 2 ≠ if v ∈ V1 then 1 else 0 := by
    by_cases hv : v ∈ V1
    · simp only [hv, ↓reduceIte]
      have hne : ¬ Odd (o.outdegree v) := fun hodd ↦ hmis (iff_of_true hodd hv)
      have heven := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hne)
      omega
    · simp only [hv, ↓reduceIte]
      have hodd : Odd (o.outdegree v) := by
        by_contra hev
        exact hmis (iff_of_false hev hv)
      have hm := Nat.odd_iff.mp hodd
      omega
  have hsplit_o : ∑ x : V(G), o.outdegree x =
      o.outdegree v + ∑ x ∈ Finset.univ.erase v, o.outdegree x :=
    (Finset.add_sum_erase Finset.univ (fun x ↦ o.outdegree x) (Finset.mem_univ v)).symm
  have hsplit_f : (∑ x : V(G), if x ∈ V1 then 1 else 0) =
      (if v ∈ V1 then 1 else 0) +
        ∑ x ∈ Finset.univ.erase v, if x ∈ V1 then 1 else 0 :=
    (Finset.add_sum_erase Finset.univ (fun x ↦ if x ∈ V1 then 1 else 0)
      (Finset.mem_univ v)).symm
  have herase_mod : (∑ x ∈ Finset.univ.erase v, o.outdegree x) % 2 =
      (∑ x ∈ Finset.univ.erase v, if x ∈ V1 then 1 else 0) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hpar_mod x (Finset.ne_of_mem_erase hx)]
    by_cases hmem : x ∈ V1 <;> simp [hmem]
  intro hmod
  rw [Nat.ModEq, hV1, hE, ← hsum, hcard_sum, hsplit_o, hsplit_f] at hmod
  rw [Nat.add_mod (if v ∈ V1 then 1 else 0), Nat.add_mod (o.outdegree v), herase_mod] at hmod
  have hlt1 : o.outdegree v % 2 < 2 := Nat.mod_lt _ (by omega)
  have hlt2 : (if v ∈ V1 then 1 else 0) < 2 := by by_cases hv : v ∈ V1 <;> simp [hv]
  omega

end ParityCounting

end Papers.arxiv_2310_15650
