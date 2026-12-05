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

public import Papers.arxiv_2307_07222.DipathTree

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

/-!
# Thorup Layering Reduction to Bounded-Dipath Planar Digraphs (Section 2, Preliminaries)

This module formalizes Thorup's alternating forward/backward layering reduction
(`[Thorup04, Lemma 2.2]`, cited in `main.tex` line 156): every finite weakly connected directed
planar graph $G$ is covered by overlapping 3-layer planar minors $H_0, H_1, \dots$ such that:

* every vertex of $G$ belongs to at most two graphs $H_m$,
* each $H_m$ is a planar directed graph (`IsDirectedPlanar H_m`) admitting a `DipathSpanningTree`,
* fault-tolerant reachability in $G \setminus \{f\}$ reduces exactly to fault-tolerant (or
  non-faulty) reachability in a unique $H_m$ determined solely by the layer index of $s$.

## Main definitions

* `Papers.arxiv_2307_07222.thorupLayerSet`: alternating forward/backward reachability layers
  $U_0 \subseteq U_1 \subseteq U_2 \subseteq \dots$ from a root vertex $r$.
* `Papers.arxiv_2307_07222.ThorupSliceVert` and `Papers.arxiv_2307_07222.thorupSliceDigraph`:
  the contracted 3-layer planar digraph $H_m$.
* `Papers.arxiv_2307_07222.thorupPrimarySlice`: the unique slice index `m` governing all
  directed paths starting from `s`.

## Main results

* `Papers.arxiv_2307_07222.thorupSliceDigraph_isDirectedPlanar`: each 3-layer slice $H_m$ is
  planar.
* `Papers.arxiv_2307_07222.thorupSliceDigraph_exists_dipathSpanningTree`: each $H_m$ admits a
  `DipathSpanningTree`.
* `Papers.arxiv_2307_07222.ftReachable_iff_thorupSlice_zero` and
  `Papers.arxiv_2307_07222.ftReachable_iff_thorupSlice_succ`: exact preservation of
  fault-tolerant reachability in the 3-layer decomposition.

## References

* Mikkel Thorup, *"Compact oracles for reachability and approximate distances in planar digraphs"*,
  Journal of the ACM **51**(6) (2004), 993--1024, Lemma 2.2.
* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open Relation SimpleGraph

section AlternatingLayers

variable {V : Type*}

/-- Cumulative alternating forward/backward reachability layers $U_k$ from a root `r` in `G`
(`[Thorup04, Lemma 2.2]`):
* $U_0 = \{r\}$,
* $U_{2m+1} = \{v \mid \exists u \in U_{2m},\; u \leadsto_G v\}$ (forward closure),
* $U_{2m+2} = \{v \mid \exists u \in U_{2m+1},\; v \leadsto_G u\}$ (backward closure). -/
def thorupLayerSet (G : Digraph V) (r : V) : ℕ → Set V
  | 0 => {r}
  | k + 1 =>
    if Even k then
      {v : V | ∃ u ∈ thorupLayerSet G r k, ReflTransGen G.Adj u v}
    else
      {v : V | ∃ u ∈ thorupLayerSet G r k, ReflTransGen G.Adj v u}

lemma thorupLayerSet_mono (G : Digraph V) (r : V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    thorupLayerSet G r k₁ ⊆ thorupLayerSet G r k₂ := by
  induction hk with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
    intro v hv
    have hv' := ih hv
    simp only [thorupLayerSet]
    split_ifs <;> exact ⟨v, hv', ReflTransGen.refl⟩

lemma root_mem_thorupLayerSet (G : Digraph V) (r : V) (k : ℕ) : r ∈ thorupLayerSet G r k :=
  thorupLayerSet_mono G r (Nat.zero_le k) (Set.mem_singleton r)

/-- No directed edge of `G` leaves an odd cumulative layer $U_{2m+1}$. -/
lemma thorupLayerSet_odd_out_closed (G : Digraph V) (r : V) (m : ℕ) {u v : V}
    (hu : u ∈ thorupLayerSet G r (2 * m + 1)) (hadj : G.Adj u v) :
    v ∈ thorupLayerSet G r (2 * m + 1) := by
  simp only [thorupLayerSet, even_two, Even.mul_right, ↓reduceIte, Set.mem_ofPred_eq] at hu ⊢
  rcases hu with ⟨w, hw, hwu⟩
  exact ⟨w, hw, hwu.tail hadj⟩

/-- No directed edge of `G` enters a positive even cumulative layer $U_{2m+2}$ from outside. -/
lemma thorupLayerSet_even_in_closed (G : Digraph V) (r : V) (m : ℕ) {u v : V}
    (hv : v ∈ thorupLayerSet G r (2 * m + 2)) (hadj : G.Adj u v) :
    u ∈ thorupLayerSet G r (2 * m + 2) := by
  have hodd : ¬ Even (2 * m + 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
  simp only [thorupLayerSet, hodd, ↓reduceIte, Set.mem_ofPred_eq] at hv ⊢
  rcases hv with ⟨w, hw, hvw⟩
  exact ⟨w, hw, ReflTransGen.head hadj hvw⟩

/-- Every directed walk starting in $U_{2m+1}$ stays inside $U_{2m+1}$. -/
lemma mem_thorupLayerSet_odd_of_reflTransGen (G : Digraph V) (r : V) (m : ℕ) {u v : V}
    (hu : u ∈ thorupLayerSet G r (2 * m + 1)) (h : ReflTransGen G.Adj u v) :
    v ∈ thorupLayerSet G r (2 * m + 1) := by
  induction h with
  | refl => exact hu
  | tail _ hab ih => exact thorupLayerSet_odd_out_closed G r m ih hab

/-- Every directed walk ending in $U_{2m+2}$ must start in $U_{2m+2}$. -/
lemma mem_thorupLayerSet_even_of_reflTransGen (G : Digraph V) (r : V) (m : ℕ) {u v : V}
    (hv : v ∈ thorupLayerSet G r (2 * m + 2)) (h : ReflTransGen G.Adj u v) :
    u ∈ thorupLayerSet G r (2 * m + 2) := by
  refine ReflTransGen.head_induction_on h hv ?_
  intro a b hab _ ih
  exact thorupLayerSet_even_in_closed G r m ih hab

/-- Every cumulative layer $U_k$ induces a weakly connected subgraph of `G.toSimpleGraphInclusive`.
-/
lemma thorupLayerSet_connected (G : Digraph V) (r : V) (k : ℕ) :
    (G.toSimpleGraphInclusive.induce (thorupLayerSet G r k)).Connected := by
  induction k with
  | zero =>
    have : Nonempty (thorupLayerSet G r 0) := ⟨⟨r, Set.mem_singleton r⟩⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hx : x.1 = r := x.2
    have hy : y.1 = r := y.2
    have heq : x = y := Subtype.ext (hx.trans hy.symm)
    rw [heq]
  | succ k ih =>
    have hr : r ∈ thorupLayerSet G r (k + 1) := root_mem_thorupLayerSet G r (k + 1)
    have hreach_r : ∀ x : thorupLayerSet G r (k + 1),
        (G.toSimpleGraphInclusive.induce (thorupLayerSet G r (k + 1))).Reachable x ⟨r, hr⟩ := by
      intro ⟨v, hv⟩
      have hsub_reach : ∀ u : thorupLayerSet G r k,
          (G.toSimpleGraphInclusive.induce (thorupLayerSet G r (k + 1))).Reachable
            ⟨u.1, thorupLayerSet_mono G r (Nat.le_succ k) u.2⟩ ⟨r, hr⟩ := by
        intro u
        have hru := ih.preconnected u ⟨r, root_mem_thorupLayerSet G r k⟩
        let f : (G.toSimpleGraphInclusive.induce (thorupLayerSet G r k)) →g
            (G.toSimpleGraphInclusive.induce (thorupLayerSet G r (k + 1))) :=
          { toFun := fun z ↦ ⟨z.1, thorupLayerSet_mono G r (Nat.le_succ k) z.2⟩
            map_rel' := fun hadj ↦ hadj }
        exact hru.map f
      simp only [thorupLayerSet] at hv
      split_ifs at hv with hev
      · rcases hv with ⟨u, hu, huv⟩
        have hstep : ∀ w, ReflTransGen G.Adj u w →
            ∃ hw : w ∈ thorupLayerSet G r (k + 1),
              (G.toSimpleGraphInclusive.induce (thorupLayerSet G r (k + 1))).Reachable
                ⟨w, hw⟩ ⟨u, thorupLayerSet_mono G r (Nat.le_succ k) hu⟩ := by
          intro w hpath
          induction hpath with
          | refl => exact ⟨thorupLayerSet_mono G r (Nat.le_succ k) hu, Reachable.refl _⟩
          | @tail a b hpath' hab ihp =>
            obtain ⟨ha, hra⟩ := ihp
            have hb : b ∈ thorupLayerSet G r (k + 1) := by
              simp only [thorupLayerSet, hev, ↓reduceIte, Set.mem_ofPred_eq]
              exact ⟨u, hu, hpath'.tail hab⟩
            refine ⟨hb, ?_⟩
            by_cases hba : b = a
            · subst hba; exact hra
            · have hadj : (G.toSimpleGraphInclusive.induce (thorupLayerSet G r (k + 1))).Adj
                  ⟨b, hb⟩ ⟨a, ha⟩ := by
                simp only [SimpleGraph.induce_adj, Digraph.toSimpleGraphInclusive,
                  SimpleGraph.fromRel_adj]
                exact ⟨hba, Or.inr hab⟩
              exact hadj.reachable.trans hra
        obtain ⟨_, hvu⟩ := hstep v huv
        exact hvu.trans (hsub_reach ⟨u, hu⟩)
      · rcases hv with ⟨u, hu, hvu⟩
        have hstep : ∀ w, ReflTransGen G.Adj w u →
            ∃ hw : w ∈ thorupLayerSet G r (k + 1),
              (G.toSimpleGraphInclusive.induce (thorupLayerSet G r (k + 1))).Reachable
                ⟨w, hw⟩ ⟨u, thorupLayerSet_mono G r (Nat.le_succ k) hu⟩ := by
          intro w hpath
          refine ReflTransGen.head_induction_on hpath
            ⟨thorupLayerSet_mono G r (Nat.le_succ k) hu, Reachable.refl _⟩ ?_
          intro a b hab hpath' ihp
          obtain ⟨hb, hrb⟩ := ihp
          have ha : a ∈ thorupLayerSet G r (k + 1) := by
            simp only [thorupLayerSet, hev, ↓reduceIte, Set.mem_ofPred_eq]
            exact ⟨u, hu, ReflTransGen.head hab hpath'⟩
          refine ⟨ha, ?_⟩
          by_cases hab_eq : a = b
          · subst hab_eq; exact hrb
          · have hadj : (G.toSimpleGraphInclusive.induce (thorupLayerSet G r (k + 1))).Adj
                ⟨a, ha⟩ ⟨b, hb⟩ := by
              simp only [SimpleGraph.induce_adj, Digraph.toSimpleGraphInclusive,
                SimpleGraph.fromRel_adj]
              exact ⟨hab_eq, Or.inl hab⟩
            exact hadj.reachable.trans hrb
        obtain ⟨_, hvu'⟩ := hstep v hvu
        exact hvu'.trans (hsub_reach ⟨u, hu⟩)
    have : Nonempty (thorupLayerSet G r (k + 1)) := ⟨⟨r, hr⟩⟩
    exact SimpleGraph.Connected.mk fun x y ↦ (hreach_r x).trans (hreach_r y).symm

/-- Every vertex of a finite weakly connected digraph belongs to $U_{2|V|}$. -/
lemma mem_thorupLayerSet_two_mul_card [Fintype V] {G : Digraph V}
    (hconn : G.toSimpleGraphInclusive.Connected) (r v : V) :
    v ∈ thorupLayerSet G r (2 * Fintype.card V) := by
  classical
  have hstep : ∀ k, thorupLayerSet G r (2 * k) ≠ Set.univ →
      (thorupLayerSet G r (2 * k)).toFinset.card <
        (thorupLayerSet G r (2 * (k + 1))).toFinset.card := by
    intro k hne
    have hnotall : ∃ x : V, x ∉ thorupLayerSet G r (2 * k) := by
      by_contra hall; push Not at hall
      exact hne (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨x, hx⟩ := hnotall
    obtain ⟨w⟩ := hconn.preconnected r x
    have hex : ∃ i, ∃ hi : i < w.support.length, w.support[i]'hi ∉ thorupLayerSet G r (2 * k) := by
      refine ⟨w.support.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil (Walk.support_ne_nil w))
        zero_lt_one, ?_⟩
      have hlast := Walk.getLast_support w
      rw [List.getLast_eq_getElem] at hlast
      rwa [hlast]
    let j := Nat.find hex
    obtain ⟨hj, hj_out⟩ := Nat.find_spec hex
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : Nat.find hex = 0 := by omega
      have hhead := Walk.head_support w
      rw [List.head_eq_getElem_zero] at hhead
      simp only [hj0] at hj_out
      rw [hhead] at hj_out
      exact hj_out (root_mem_thorupLayerSet G r (2 * k))
    have hj_in : w.support[j - 1]'(by omega) ∈ thorupLayerSet G r (2 * k) := by
      by_contra hnot
      exact Nat.find_min hex (by omega : j - 1 < j) ⟨by omega, hnot⟩
    have hadj_undir : G.toSimpleGraphInclusive.Adj
        (w.support[j - 1]'(by omega)) (w.support[j]'hj) := by
      have hch := List.isChain_iff_getElem.mp w.isChain_adj_support (j - 1) (by omega)
      simpa [Nat.sub_add_cancel hj_pos] using hch
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj_undir
    have hj_in_next : w.support[j]'hj ∈ thorupLayerSet G r (2 * (k + 1)) := by
      rcases hadj_undir.2 with hfwd | hrev
      · have h1 : w.support[j]'hj ∈ thorupLayerSet G r (2 * k + 1) := by
          simp only [thorupLayerSet, even_two, Even.mul_right, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨_, hj_in, ReflTransGen.single hfwd⟩
        exact thorupLayerSet_mono G r (by omega) h1
      · have hodd : ¬ Even (2 * k + 1) := by
          rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
        simp only [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, thorupLayerSet, hodd,
          ↓reduceIte, Set.mem_ofPred_eq]
        exact ⟨_, thorupLayerSet_mono G r (show 2 * k ≤ 2 * k + 1 by omega) hj_in,
          ReflTransGen.single hrev⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ Set.mem_toFinset.mpr (thorupLayerSet_mono G r (by omega)
      (Set.mem_toFinset.mp hz)), fun heq ↦ hj_out ?_⟩
    have hmem : w.support[j]'hj ∈ (thorupLayerSet G r (2 * (k + 1))).toFinset :=
      Set.mem_toFinset.mpr hj_in_next
    rw [← heq] at hmem
    exact Set.mem_toFinset.mp hmem
  have hcard_ge : ∀ k, thorupLayerSet G r (2 * k) = Set.univ ∨
      k + 1 ≤ (thorupLayerSet G r (2 * k)).toFinset.card := by
    intro k
    induction k with
    | zero =>
      right
      have hr : r ∈ (thorupLayerSet G r 0).toFinset := Set.mem_toFinset.mpr (Set.mem_singleton r)
      exact Finset.one_le_card.mpr ⟨r, hr⟩
    | succ k ih =>
      rcases ih with huniv | hge
      · left
        exact Set.eq_univ_iff_forall.mpr fun x ↦
          thorupLayerSet_mono G r (by omega) (huniv ▸ Set.mem_univ x)
      · by_cases hne : thorupLayerSet G r (2 * k) = Set.univ
        · left
          exact Set.eq_univ_iff_forall.mpr fun x ↦
            thorupLayerSet_mono G r (by omega) (hne ▸ Set.mem_univ x)
        · right
          have := hstep k hne
          omega
  rcases hcard_ge (Fintype.card V) with huniv | hge
  · exact huniv ▸ Set.mem_univ v
  · exfalso
    have := Finset.card_le_univ (thorupLayerSet G r (2 * Fintype.card V)).toFinset
    omega

/-- The layer index of a vertex `v` in a finite weakly connected digraph `G` rooted at `r`. -/
noncomputable def thorupLayerIdx [Fintype V] {G : Digraph V}
    (hconn : G.toSimpleGraphInclusive.Connected) (r v : V) : ℕ := by
  classical
  exact Nat.find (⟨2 * Fintype.card V, mem_thorupLayerSet_two_mul_card hconn r v⟩ :
    ∃ k, v ∈ thorupLayerSet G r k)

lemma mem_thorupLayerSet_of_layerIdx_le [Fintype V] {G : Digraph V}
    (hconn : G.toSimpleGraphInclusive.Connected) (r v : V) {k : ℕ}
    (hk : thorupLayerIdx hconn r v ≤ k) : v ∈ thorupLayerSet G r k := by
  classical
  exact thorupLayerSet_mono G r hk (Nat.find_spec (⟨2 * Fintype.card V,
    mem_thorupLayerSet_two_mul_card hconn r v⟩ : ∃ m, v ∈ thorupLayerSet G r m))

lemma thorupLayerIdx_le_iff [Fintype V] {G : Digraph V}
    (hconn : G.toSimpleGraphInclusive.Connected) (r v : V) (k : ℕ) :
    thorupLayerIdx hconn r v ≤ k ↔ v ∈ thorupLayerSet G r k := by
  classical
  exact ⟨mem_thorupLayerSet_of_layerIdx_le hconn r v, fun hv ↦ Nat.find_min' _ hv⟩

/-- Vertex type of the `m`-th overlapping 3-layer slice $H_m$:
* for `m = 0`, vertices in $U_3$ (layers `0, 1, 2, 3`),
* for `m ≥ 1`, `Option {v // v ∈ U_{2m+3} \ U_{2m}}`, where `none` is the contracted super-source
  representing $U_{2m}$. -/
abbrev ThorupSliceVert (G : Digraph V) (r : V) : ℕ → Type _
  | 0 => {v : V // v ∈ thorupLayerSet G r 3}
  | m + 1 => Option {v : V // v ∈ thorupLayerSet G r (2 * (m + 1) + 3) \
      thorupLayerSet G r (2 * (m + 1))}

/-- The `m`-th overlapping 3-layer digraph $H_m$:
* for `m = 0`: `G.induce U_3`,
* for `m ≥ 1`: induced on `U_{2m+3} \ U_{2m}` with contracted source-only vertex `none`
  representing `U_{2m}` (zero incoming edges to `none`). -/
def thorupSliceDigraph (G : Digraph V) (r : V) : ∀ m : ℕ, Digraph (ThorupSliceVert G r m)
  | 0 => G.induce (thorupLayerSet G r 3)
  | m + 1 =>
    { Adj := fun x y ↦
        match x, y with
        | some u, some v => G.Adj u.1 v.1
        | none, some v => ∃ u ∈ thorupLayerSet G r (2 * (m + 1)), G.Adj u v.1
        | _, none => False }

/-- Every 3-layer slice digraph `thorupSliceDigraph G r m` is planar whenever `G` is planar. -/
theorem thorupSliceDigraph_isDirectedPlanar [Finite V] {G : Digraph V}
    (hpl : IsDirectedPlanar G) (r : V) (m : ℕ) :
    IsDirectedPlanar (thorupSliceDigraph G r m) := by
  rw [isDirectedPlanar_iff] at hpl ⊢
  cases m with
  | zero =>
    have hsub : (thorupSliceDigraph G r 0).toSimpleGraphInclusive =
        G.toSimpleGraphInclusive.induce (thorupLayerSet G r 3) := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [thorupSliceDigraph, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
        SimpleGraph.induce_adj, Digraph.induce_adj, ne_eq, Subtype.mk.injEq]
    rw [hsub]
    exact hpl.induce _
  | succ m =>
    let U := thorupLayerSet G r (2 * (m + 1))
    let B : ThorupSliceVert G r (m + 1) → Set V := fun x ↦
      match x with
      | none => U
      | some v => {v.1}
    have hmod : SimpleGraph.IsMinorModel
        (thorupSliceDigraph G r (m + 1)).toSimpleGraphInclusive G.toSimpleGraphInclusive B := by
      rw [SimpleGraph.isMinorModel_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (_ | v)
        · exact ⟨r, root_mem_thorupLayerSet G r _⟩
        · exact ⟨v.1, Set.mem_singleton _⟩
      · rintro (_ | v)
        · exact thorupLayerSet_connected G r (2 * (m + 1))
        · have : Nonempty (B (some v)) := ⟨⟨v.1, Set.mem_singleton _⟩⟩
          refine SimpleGraph.Connected.mk fun x y ↦ ?_
          have heq : x = y := Subtype.ext (x.2.trans y.2.symm)
          rw [heq]
      · rintro (_ | u) (_ | v) hne
        · exact (hne rfl).elim
        · exact Set.disjoint_singleton_right.mpr v.2.2
        · exact Set.disjoint_singleton_left.mpr u.2.2
        · apply Set.disjoint_singleton.mpr
          intro heq
          exact hne (congrArg some (Subtype.ext heq))
      · intro x y hadj0
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj0
        rcases hadj0 with ⟨hne, hadj⟩
        cases x with
        | none =>
          cases y with
          | none => exact (hne rfl).elim
          | some v =>
            rcases hadj with ⟨w, hw, hdir⟩ | hfalse
            · refine ⟨w, hw, v.1, Set.mem_singleton _, ?_⟩
              simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
              exact ⟨fun h ↦ v.2.2 (h ▸ hw), Or.inl hdir⟩
            · exact hfalse.elim
        | some u =>
          cases y with
          | none =>
            rcases hadj with hfalse | ⟨w, hw, hdir⟩
            · exact hfalse.elim
            · refine ⟨u.1, Set.mem_singleton _, w, hw, ?_⟩
              simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
              exact ⟨fun h ↦ u.2.2 (h.symm ▸ hw), Or.inr hdir⟩
          | some v =>
            rcases hadj with h1 | h2
            · refine ⟨u.1, Set.mem_singleton _, v.1, Set.mem_singleton _, ?_⟩
              simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
              exact ⟨fun h ↦ hne (congrArg some (Subtype.ext h)), Or.inl h1⟩
            · refine ⟨u.1, Set.mem_singleton _, v.1, Set.mem_singleton _, ?_⟩
              simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
              exact ⟨fun h ↦ hne (congrArg some (Subtype.ext h)), Or.inr h2⟩
    exact isTopologicallyPlanar_of_isMinor ⟨B, hmod⟩ hpl

/-- Helper: lift a nonempty `G.Adj`-chain `l` from `s` to `t` via a map `φ` preserving edges and
membership into `ReachableIn H S0 (φ s _) (φ t _)`. -/
private lemma lift_chain_reachableIn {W : Type*} {H : Digraph W}
    {P : V → Prop} {S0 : Set W} (φ : ∀ x, P x → W)
    {l : List V} {s t : V} (hs : P s) (ht : P t)
    (hh : l.head? = some s) (hl : l.getLast? = some t)
    (hP : ∀ i, ∀ hi : i < l.length, P (l[i]'hi))
    (hS : ∀ i, ∀ hi : i < l.length, φ (l[i]'hi) (hP i hi) ∈ S0)
    (hadj : ∀ i, ∀ hi : i + 1 < l.length,
      H.Adj (φ (l[i]'(by omega)) (hP i (by omega))) (φ (l[i + 1]'hi) (hP (i + 1) hi))) :
    ReachableIn H S0 (φ s hs) (φ t ht) := by
  have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
  have hwalk : ∀ i, ∀ hi : i < l.length,
      ReachableIn H S0 (φ (l[0]'hlen) (hP 0 hlen)) (φ (l[i]'hi) (hP i hi)) := by
    intro i
    induction i with
    | zero => intro hi; exact reachableIn_refl (hS 0 hi)
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (reachableIn_single (hS j (by omega)) (hS (j + 1) hj) (hadj j hj))
  have h0 : l[0]'hlen = s := by
    have := List.head?_eq_getElem? (l := l)
    rw [hh, List.getElem?_eq_getElem hlen] at this
    exact Option.some.inj this.symm
  have hlast : l[l.length - 1]'(Nat.sub_lt hlen zero_lt_one) = t := by
    have := List.getLast?_eq_getElem? (l := l)
    rw [hl, List.getElem?_eq_getElem (Nat.sub_lt hlen zero_lt_one)] at this
    exact Option.some.inj this.symm
  have hw := hwalk (l.length - 1) (Nat.sub_lt hlen zero_lt_one)
  have hsrc : φ (l[0]'hlen) (hP 0 hlen) = φ s hs := by subst h0; rfl
  have hdst : φ (l[l.length - 1]'(Nat.sub_lt hlen zero_lt_one)) (hP _ _) = φ t ht := by
    subst hlast; rfl
  rwa [hsrc, hdst] at hw

/-- Every 3-layer slice digraph `thorupSliceDigraph G r m` admits a `DipathSpanningTree`. -/
theorem thorupSliceDigraph_exists_dipathSpanningTree (G : Digraph V) (r : V) (m : ℕ) :
    Nonempty (DipathSpanningTree (thorupSliceDigraph G r m)) := by
  classical
  cases m with
  | zero =>
    let r0 : ThorupSliceVert G r 0 := ⟨r, root_mem_thorupLayerSet G r 3⟩
    let S1 : Set (ThorupSliceVert G r 0) := {x | x.1 ∈ thorupLayerSet G r 1}
    let S2 : Set (ThorupSliceVert G r 0) := {x | x.1 ∈ thorupLayerSet G r 2}
    refine exists_dipathSpanningTree_of_threeLayers (thorupSliceDigraph G r 0) r0 S1 S2 ?_ ?_ ?_
    · rintro ⟨v, hv3⟩ hv
      change v ∈ thorupLayerSet G r 1 at hv
      have hv1 : ∃ u ∈ thorupLayerSet G r 0, ReflTransGen G.Adj u v := by
        simpa [thorupLayerSet] using hv
      rcases hv1 with ⟨u, hu0, huv⟩
      have hur : u = r := hu0
      subst u
      induction huv with
      | refl =>
        exact reachableIn_refl (root_mem_thorupLayerSet G r 1)
      | @tail a b hab hbc ih =>
        have ha1 : a ∈ thorupLayerSet G r 1 := by
          simp only [thorupLayerSet, Even.zero, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨r, Set.mem_singleton r, hab⟩
        have ha3 : a ∈ thorupLayerSet G r 3 := thorupLayerSet_mono G r (by omega) ha1
        exact (ih ha3 ha1).trans (reachableIn_single ha1 hv ((Digraph.induce_adj).mpr hbc))
    · rintro ⟨v, hv3⟩ hv
      change v ∈ thorupLayerSet G r 2 at hv
      have hodd1 : ¬ Even 1 := by simp
      have hv2 : ∃ u ∈ thorupLayerSet G r 1, ReflTransGen G.Adj v u := by
        simpa [thorupLayerSet, hodd1] using hv
      rcases hv2 with ⟨u, hu1, hvu⟩
      have hu3 : u ∈ thorupLayerSet G r 3 := thorupLayerSet_mono G r (by omega) hu1
      refine ⟨⟨u, hu3⟩, hu1, ?_⟩
      revert hv3 hv
      refine ReflTransGen.head_induction_on hvu ?_ ?_
      · intro _ _; exact reachableIn_refl (thorupLayerSet_mono G r (show 1 ≤ 2 by omega) hu1)
      · intro a b hab hbu ih ha3 ha2
        have hb2 : b ∈ thorupLayerSet G r 2 := by
          simp only [thorupLayerSet, hodd1, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨u, hu1, hbu⟩
        have hb3 : b ∈ thorupLayerSet G r 3 := thorupLayerSet_mono G r (by omega) hb2
        exact (reachableIn_single (G := thorupSliceDigraph G r 0) (S := S2)
          (u := ⟨a, ha3⟩) (v := ⟨b, hb3⟩) ha2 hb2 ((Digraph.induce_adj).mpr hab)).trans
          (ih hb3 hb2)
    · rintro ⟨v, hv3⟩
      have hv3' : ∃ u ∈ thorupLayerSet G r 2, ReflTransGen G.Adj u v := by
        simpa [thorupLayerSet, even_two] using hv3
      rcases hv3' with ⟨u, hu2, huv⟩
      have hu3 : u ∈ thorupLayerSet G r 3 := thorupLayerSet_mono G r (by omega) hu2
      refine ⟨⟨u, hu3⟩, hu2, ?_⟩
      induction huv with
      | refl => exact reachableIn_refl trivial
      | @tail a b hab hbc ih =>
        have ha3 : a ∈ thorupLayerSet G r 3 := by
          simp only [thorupLayerSet, even_two, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨u, hu2, hab⟩
        exact (ih ha3).trans (reachableIn_single trivial trivial ((Digraph.induce_adj).mpr hbc))
  | succ m =>
    let k := m + 1
    let H := thorupSliceDigraph G r k
    let Band := thorupLayerSet G r (2 * k + 3) \ thorupLayerSet G r (2 * k)
    let S1 : Set (ThorupSliceVert G r k) :=
      {x | match x with | none => True | some v => v.1 ∈ thorupLayerSet G r (2 * k + 1)}
    let S2 : Set (ThorupSliceVert G r k) :=
      {x | match x with | none => True | some v => v.1 ∈ thorupLayerSet G r (2 * k + 2)}
    refine exists_dipathSpanningTree_of_threeLayers H none S1 S2 ?_ ?_ ?_
    · rintro (_ | v) hv
      · exact reachableIn_refl trivial
      · have hv1 : v.1 ∈ thorupLayerSet G r (2 * k + 1) := hv
        have hex : ∃ u ∈ thorupLayerSet G r (2 * k), ReflTransGen G.Adj u v.1 := by
          simpa [thorupLayerSet, even_two, Even.mul_right] using hv1
        rcases hex with ⟨u, hu, huv⟩
        obtain ⟨b, ⟨_, hbU⟩, _, hbv⟩ := reachableIn_split_last
          (reachableIn_univ_iff.mpr huv) (B := thorupLayerSet G r (2 * k)) hu
        obtain ⟨l, hnodup, hch, hh, hl, hS⟩ := reachableIn_iff_exists_simple_list.mp hbv
        have hlen2 : 2 ≤ l.length := by
          cases l with
          | nil => simp at hh
          | cons a tl =>
            cases tl with
            | nil =>
              simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
              exact (v.2.2 (hl ▸ hh ▸ hbU)).elim
            | cons _ _ => simp
        have hl0 : l[0]'(by omega) = b := by
          have := List.head?_eq_getElem? (l := l)
          rw [hh, List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this.symm
        have hl_tail_notU : ∀ i, ∀ hi : i < l.length, 0 < i →
            l[i]'hi ∉ thorupLayerSet G r (2 * k) := by
          intro i hi hipos
          rcases hS (l[i]'hi) (List.getElem_mem hi) with ⟨_, hnot⟩ | heq
          · exact hnot
          · exfalso
            have hfin := (List.nodup_iff_injective_getElem.mp hnodup)
              (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, by omega⟩) (heq.trans hl0.symm)
            have : i = 0 := congrArg Fin.val hfin
            omega
        have hl_in_U1 : ∀ i, ∀ hi : i < l.length, l[i]'hi ∈ thorupLayerSet G r (2 * k + 1) := by
          intro i hi
          induction i with
          | zero => rw [hl0]; exact thorupLayerSet_mono G r (by omega) hbU
          | succ j ih =>
            exact thorupLayerSet_odd_out_closed G r k (ih (by omega))
              (List.isChain_iff_getElem.mp hch j hi)
        have h1_band : l[1]'(by omega) ∈ Band :=
          ⟨thorupLayerSet_mono G r (by omega) (hl_in_U1 1 (by omega)),
            hl_tail_notU 1 (by omega) (by omega)⟩
        have hstep1 : ReachableIn H S1 none (some ⟨l[1]'(by omega), h1_band⟩) := by
          have hadj01 : G.Adj b (l[1]'(by omega)) := by
            simpa [hl0] using List.isChain_iff_getElem.mp hch 0 (by omega)
          exact reachableIn_single trivial (hl_in_U1 1 (by omega)) ⟨b, hbU, hadj01⟩
        have htail : ReachableIn H S1 (some ⟨l[1]'(by omega), h1_band⟩) (some v) := by
          refine lift_chain_reachableIn (H := H) (P := (· ∈ Band)) (S0 := S1)
            (fun x hx ↦ some ⟨x, hx⟩) (l := l.drop 1) h1_band v.2 ?_ ?_ ?_ ?_ ?_
          · rw [List.head?_drop, List.getElem?_eq_getElem (by omega)]
          · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl]
          · intro i hi
            simp only [List.length_drop] at hi
            simp only [List.getElem_drop]
            exact ⟨thorupLayerSet_mono G r (by omega) (hl_in_U1 (1 + i) (by omega)),
              hl_tail_notU (1 + i) (by omega) (by omega)⟩
          · intro i hi
            simp only [List.length_drop] at hi
            simp only [List.getElem_drop]
            exact hl_in_U1 (1 + i) (by omega)
          · intro i hi
            simp only [List.length_drop] at hi
            simp only [List.getElem_drop]
            simpa [H, thorupSliceDigraph, Nat.add_assoc] using
              List.isChain_iff_getElem.mp hch (1 + i) (by omega)
        exact hstep1.trans htail
    · rintro (_ | v) hv
      · exact ⟨none, trivial, reachableIn_refl trivial⟩
      · have hv2 : v.1 ∈ thorupLayerSet G r (2 * k + 2) := hv
        have hodd : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
        have hex : ∃ u ∈ thorupLayerSet G r (2 * k + 1), ReflTransGen G.Adj v.1 u := by
          simpa [show 2 * k + 2 = (2 * k + 1) + 1 by omega, thorupLayerSet, hodd] using hv2
        rcases hex with ⟨u, hu1, hvu⟩
        obtain ⟨b, ⟨_, hb1⟩, hvb, _⟩ := reachableIn_split_first
          (reachableIn_univ_iff.mpr hvu) (B := thorupLayerSet G r (2 * k + 1)) hu1
        obtain ⟨l, _, hch, hh, hl, _⟩ := reachableIn_iff_exists_simple_list.mp hvb
        have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
        have hl_notU : ∀ i, ∀ hi : i < l.length, l[i]'hi ∉ thorupLayerSet G r (2 * k) := by
          intro i hi
          induction i with
          | zero =>
            have h0 : l[0]'hi = v.1 := by
              have := List.head?_eq_getElem? (l := l)
              rw [hh, List.getElem?_eq_getElem hi] at this
              exact Option.some.inj this.symm
            rw [h0]; exact v.2.2
          | succ j ih =>
            intro hmem
            exact ih (by omega) (thorupLayerSet_even_in_closed G r m hmem
              (List.isChain_iff_getElem.mp hch j hi))
        have hl_in_U2 : ∀ i, ∀ hi : i < l.length, l[i]'hi ∈ thorupLayerSet G r (2 * k + 2) := by
          intro i hi
          have hreach_b : ReflTransGen G.Adj (l[i]'hi) b := by
            have hd : ReachableIn G Set.univ (l[i]'hi) b := by
              rw [reachableIn_iff_exists_list]
              refine ⟨l.drop i, ?_, ?_, ?_, fun _ _ ↦ trivial⟩
              · rw [List.isChain_iff_getElem] at hch ⊢
                intro t ht
                simp only [List.length_drop] at ht
                simp only [List.getElem_drop]
                simpa [Nat.add_assoc] using hch (i + t) (by omega)
              · rw [List.head?_drop, List.getElem?_eq_getElem hi]
              · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl]
            exact reachableIn_univ_iff.mp hd
          simp only [thorupLayerSet, hodd, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨b, hb1, hreach_b⟩
        have hb_notU : b ∉ thorupLayerSet G r (2 * k) := by
          have hlast := List.getLast?_eq_getElem? (l := l)
          rw [hl, List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one)]
            at hlast
          rw [← Option.some.inj hlast.symm]
          exact hl_notU (l.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one)
        have hb_band : b ∈ Band := ⟨thorupLayerSet_mono G r (by omega) hb1, hb_notU⟩
        refine ⟨some ⟨b, hb_band⟩, hb1, ?_⟩
        exact lift_chain_reachableIn (H := H) (P := (· ∈ Band)) (S0 := S2)
          (fun x hx ↦ some ⟨x, hx⟩) v.2 hb_band hh hl
          (fun i hi ↦ ⟨thorupLayerSet_mono G r (by omega) (hl_in_U2 i hi), hl_notU i hi⟩)
          (fun i hi ↦ hl_in_U2 i hi)
          (fun i hi ↦ List.isChain_iff_getElem.mp hch i hi)
    · rintro (_ | v)
      · exact ⟨none, trivial, reachableIn_refl trivial⟩
      · by_cases hv2 : v.1 ∈ thorupLayerSet G r (2 * k + 2)
        · exact ⟨some v, hv2, reachableIn_refl trivial⟩
        · have hv3 : v.1 ∈ thorupLayerSet G r (2 * k + 3) := v.2.1
          have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
          have hex : ∃ u ∈ thorupLayerSet G r (2 * k + 2), ReflTransGen G.Adj u v.1 := by
            simpa [show 2 * k + 3 = (2 * k + 2) + 1 by omega, thorupLayerSet, hev] using hv3
          rcases hex with ⟨u, hu2, huv⟩
          obtain ⟨b, ⟨_, hb2⟩, _, hbv⟩ := reachableIn_split_last
            (reachableIn_univ_iff.mpr huv) (B := thorupLayerSet G r (2 * k + 2)) hu2
          obtain ⟨l, _, hch, hh, hl, hS⟩ := reachableIn_iff_exists_simple_list.mp hbv
          have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
          have hb_not1 : b ∉ thorupLayerSet G r (2 * k + 1) := by
            intro hb1
            have hv1 := mem_thorupLayerSet_odd_of_reflTransGen G r k hb1
              (reachableIn_univ_iff.mp (hbv.mono_set (Set.subset_univ _)))
            exact hv2 (thorupLayerSet_mono G r (by omega) hv1)
          have hb_notU : b ∉ thorupLayerSet G r (2 * k) := fun hbU ↦
            hb_not1 (thorupLayerSet_mono G r (by omega) hbU)
          have hl0_eq : l[0]'(List.length_pos_of_ne_nil hne) = b := by
            have := List.head?_eq_getElem? (l := l)
            rw [hh, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne)] at this
            exact Option.some.inj this.symm
          have hl_notU : ∀ i, ∀ hi : i < l.length, l[i]'hi ∉ thorupLayerSet G r (2 * k) := by
            intro i hi
            rcases hS (l[i]'hi) (List.getElem_mem hi) with ⟨_, hnot2⟩ | heq
            · exact fun hU ↦ hnot2 (thorupLayerSet_mono G r (by omega) hU)
            · exact heq ▸ hb_notU
          have hl_in_U3 : ∀ i, ∀ hi : i < l.length, l[i]'hi ∈ thorupLayerSet G r (2 * k + 3) := by
            intro i hi
            induction i with
            | zero => rw [hl0_eq]; exact thorupLayerSet_mono G r (by omega) hb2
            | succ j ih =>
              exact thorupLayerSet_odd_out_closed G r (k + 1) (ih (by omega))
                (List.isChain_iff_getElem.mp hch j hi)
          have hb_band : b ∈ Band := ⟨thorupLayerSet_mono G r (by omega) hb2, hb_notU⟩
          refine ⟨some ⟨b, hb_band⟩, hb2, ?_⟩
          exact lift_chain_reachableIn (H := H) (P := (· ∈ Band)) (S0 := Set.univ)
            (fun x hx ↦ some ⟨x, hx⟩) hb_band v.2 hh hl
            (fun i hi ↦ ⟨hl_in_U3 i hi, hl_notU i hi⟩)
            (fun _ _ ↦ trivial)
            (fun i hi ↦ List.isChain_iff_getElem.mp hch i hi)

/-- The unique 3-layer slice index `m` governing all paths starting at `s`:
`0` if `layer(s) ≤ 3`, and `(layer(s) - 1) / 2` otherwise. -/
noncomputable def thorupPrimarySlice [Fintype V] {G : Digraph V}
    (hconn : G.toSimpleGraphInclusive.Connected) (r s : V) : ℕ :=
  let d := thorupLayerIdx hconn r s
  if d ≤ 3 then 0 else (d - 1) / 2

lemma thorupPrimarySlice_eq [Fintype V] {G : Digraph V}
    (hconn : G.toSimpleGraphInclusive.Connected) (r s : V) :
    thorupPrimarySlice hconn r s =
      if thorupLayerIdx hconn r s ≤ 3 then 0 else (thorupLayerIdx hconn r s - 1) / 2 := by
  rfl

/-- Every vertex belongs to at most two slices `m` (namely `0` when `d ≤ 3`, or `(d - 1)/2` and
`(d - 3)/2` when `d ≥ 4`). -/
lemma thorupSlice_mem_bounds [Fintype V] {G : Digraph V}
    (hconn : G.toSimpleGraphInclusive.Connected) (r v : V) (m : ℕ) :
    (m = 0 ∧ v ∈ thorupLayerSet G r 3) ∨
    (1 ≤ m ∧ v ∈ thorupLayerSet G r (2 * m + 3) \ thorupLayerSet G r (2 * m)) →
    m = 0 ∨ m = (thorupLayerIdx hconn r v - 1) / 2 ∨ m = (thorupLayerIdx hconn r v - 3) / 2 := by
  intro h
  set d := thorupLayerIdx hconn r v
  rcases h with ⟨rfl, _⟩ | ⟨hm1, hv1, hv2⟩
  · exact Or.inl rfl
  · have hle : d ≤ 2 * m + 3 := (thorupLayerIdx_le_iff hconn r v _).mpr hv1
    have hgt : ¬ d ≤ 2 * m := fun h' ↦ hv2 ((thorupLayerIdx_le_iff hconn r v _).mp h')
    by_cases hcase : d ≤ 2 * m + 2
    · right; left; omega
    · right; right; omega

private lemma chain_mem_of_closed {G : Digraph V} {P : V → Prop} {l : List V} {s t : V}
    (hch : l.IsChain G.Adj) (hh : l.head? = some s) (hl : l.getLast? = some t)
    (hs : P s) (hstep : ∀ u v, P u → G.Adj u v → P v) :
    (∀ i, ∀ hi : i < l.length, P (l[i]'hi)) ∧ P t := by
  have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
  have hall : ∀ i, ∀ hi : i < l.length, P (l[i]'hi) := by
    intro i hi
    induction i with
    | zero =>
      have h0 : l[0]'hi = s := by
        have := List.head?_eq_getElem? (l := l)
        rw [hh, List.getElem?_eq_getElem hi] at this
        exact Option.some.inj this.symm
      rwa [h0]
    | succ j ih => exact hstep _ _ (ih (by omega)) (List.isChain_iff_getElem.mp hch j hi)
  have ht : P t := by
    have hlast : l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one) = t := by
      have := List.getLast?_eq_getElem? (l := l)
      rw [hl, List.getElem?_eq_getElem
        (Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one)] at this
      exact Option.some.inj this.symm
    rw [← hlast]; exact hall _ _
  exact ⟨hall, ht⟩

/-- **Exact fault-tolerant reachability reduction to slice `m = 0` (`[Thorup04, Lemma 2.2]`)**:
if `s ∈ U_3`, then `FTReachable G s t f` holds iff `t ∈ U_3` and `s` reaches `t` in `H_0 \ {f}`
(or in `H_0` if `f ∉ U_3`). -/
theorem ftReachable_iff_thorupSlice_zero {G : Digraph V} (r s t f : V)
    (hs : s ∈ thorupLayerSet G r 3) :
    FTReachable G s t f ↔
      ∃ ht : t ∈ thorupLayerSet G r 3,
        let _ := Classical.propDecidable (f ∈ thorupLayerSet G r 3)
        if hf : f ∈ thorupLayerSet G r 3 then
          FTReachable (thorupSliceDigraph G r 0) ⟨s, hs⟩ ⟨t, ht⟩ ⟨f, hf⟩
        else
          ReachableIn (thorupSliceDigraph G r 0) Set.univ ⟨s, hs⟩ ⟨t, ht⟩ := by
  constructor
  · intro h
    rw [ftReachable_iff] at h
    obtain ⟨l, hch, hh, hl, hS⟩ := reachableIn_iff_exists_list.mp h
    obtain ⟨hl_U3, ht⟩ := chain_mem_of_closed hch hh hl hs
      (fun _ _ hu hadj ↦ thorupLayerSet_odd_out_closed G r 1 hu hadj)
    refine ⟨ht, ?_⟩
    dsimp only
    split_ifs with hf
    · rw [ftReachable_iff]
      exact lift_chain_reachableIn (H := thorupSliceDigraph G r 0)
        (P := (· ∈ thorupLayerSet G r 3)) (S0 := ({⟨f, hf⟩}ᶜ : Set (ThorupSliceVert G r 0)))
        (fun x hx ↦ ⟨x, hx⟩) hs ht hh hl hl_U3
        (fun i hi heq ↦ hS _ (List.getElem_mem hi)
          (Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp heq))))
        (fun i hi ↦ (Digraph.induce_adj).mpr (List.isChain_iff_getElem.mp hch i hi))
    · exact lift_chain_reachableIn (H := thorupSliceDigraph G r 0)
        (P := (· ∈ thorupLayerSet G r 3)) (S0 := Set.univ)
        (fun x hx ↦ ⟨x, hx⟩) hs ht hh hl hl_U3
        (fun _ _ ↦ trivial)
        (fun i hi ↦ (Digraph.induce_adj).mpr (List.isChain_iff_getElem.mp hch i hi))
  · rintro ⟨ht, h⟩
    dsimp only at h
    split_ifs at h with hf
    · rw [ftReachable_iff] at h ⊢
      refine h.induction (motive := fun y _ ↦ ReachableIn G ({f}ᶜ : Set V) s y.1) ?_ ?_
      · intro hs'
        exact reachableIn_refl (fun heq ↦ hs' (Subtype.ext heq))
      · intro u v hu hv _ hadj ih
        exact ih.trans (reachableIn_single (fun heq ↦ hu (Subtype.ext heq))
          (fun heq ↦ hv (Subtype.ext heq)) ((Digraph.induce_adj).mp hadj))
    · rw [ftReachable_iff]
      refine h.induction (motive := fun y _ ↦ ReachableIn G ({f}ᶜ : Set V) s y.1) ?_ ?_
      · intro _
        exact reachableIn_refl (fun heq ↦ hf (heq ▸ hs))
      · intro u v _ _ _ hadj ih
        exact ih.trans (reachableIn_single (fun heq ↦ hf (heq ▸ u.2))
          (fun heq ↦ hf (heq ▸ v.2)) ((Digraph.induce_adj).mp hadj))

/-- **Exact fault-tolerant reachability reduction to slice `m + 1` (`[Thorup04, Lemma 2.2]`)**:
if `s ∈ U_{2(m+1)+3} \ U_{2(m+1)}`, then `FTReachable G s t f` holds iff
`t ∈ U_{2(m+1)+3} \ U_{2(m+1)}` and `some s` reaches `some t` in `H_{m+1} \ {some f}`
(or in `H_{m+1}` if `f` is outside the band). -/
theorem ftReachable_iff_thorupSlice_succ {G : Digraph V} (r s t f : V) (m : ℕ)
    (hs : s ∈ thorupLayerSet G r (2 * (m + 1) + 3) \ thorupLayerSet G r (2 * (m + 1))) :
    FTReachable G s t f ↔
      ∃ ht : t ∈ thorupLayerSet G r (2 * (m + 1) + 3) \ thorupLayerSet G r (2 * (m + 1)),
        let _ := Classical.propDecidable
          (f ∈ thorupLayerSet G r (2 * (m + 1) + 3) \ thorupLayerSet G r (2 * (m + 1)))
        if hf : f ∈ thorupLayerSet G r (2 * (m + 1) + 3) \ thorupLayerSet G r (2 * (m + 1)) then
          FTReachable (thorupSliceDigraph G r (m + 1)) (some ⟨s, hs⟩) (some ⟨t, ht⟩) (some ⟨f, hf⟩)
        else
          ReachableIn (thorupSliceDigraph G r (m + 1)) Set.univ (some ⟨s, hs⟩) (some ⟨t, ht⟩) := by
  let k := m + 1
  let Band := thorupLayerSet G r (2 * k + 3) \ thorupLayerSet G r (2 * k)
  constructor
  · intro h
    rw [ftReachable_iff] at h
    obtain ⟨l, hch, hh, hl, hS⟩ := reachableIn_iff_exists_list.mp h
    obtain ⟨hl_band, ht⟩ := chain_mem_of_closed (P := (· ∈ Band)) hch hh hl hs
      (fun _ _ ⟨hj1, hj2⟩ hadj ↦ ⟨thorupLayerSet_odd_out_closed G r (k + 1) hj1 hadj,
        fun hmem ↦ hj2 (thorupLayerSet_even_in_closed G r m hmem hadj)⟩)
    refine ⟨ht, ?_⟩
    dsimp only
    split_ifs with hf
    · rw [ftReachable_iff]
      exact lift_chain_reachableIn (H := thorupSliceDigraph G r k)
        (P := (· ∈ Band)) (S0 := ({some ⟨f, hf⟩}ᶜ : Set (ThorupSliceVert G r k)))
        (fun x hx ↦ some ⟨x, hx⟩) hs ht hh hl hl_band
        (fun i hi heq ↦ hS _ (List.getElem_mem hi)
          (Set.mem_singleton_iff.mpr
            (congrArg Subtype.val (Option.some.inj (Set.mem_singleton_iff.mp heq)))))
        (fun i hi ↦ List.isChain_iff_getElem.mp hch i hi)
    · exact lift_chain_reachableIn (H := thorupSliceDigraph G r k)
        (P := (· ∈ Band)) (S0 := Set.univ)
        (fun x hx ↦ some ⟨x, hx⟩) hs ht hh hl hl_band
        (fun _ _ ↦ trivial)
        (fun i hi ↦ List.isChain_iff_getElem.mp hch i hi)
  · rintro ⟨ht, h⟩
    have hno_none : ∀ (S0 : Set (ThorupSliceVert G r k)) (a b : ThorupSliceVert G r k),
        ReachableIn (thorupSliceDigraph G r k) S0 a b → a ≠ none →
        ∃ (ua ub : {v : V // v ∈ Band}), a = some ua ∧ b = some ub ∧
          ReachableIn G {v | ∃ hv : v ∈ Band, (some ⟨v, hv⟩ : ThorupSliceVert G r k) ∈ S0}
            ua.1 ub.1 := by
      intro S0 a b hab hane
      refine hab.induction
        (motive := fun q _ ↦
          ∃ (ua uq : {v : V // v ∈ Band}), a = some ua ∧ q = some uq ∧
            ReachableIn G {v | ∃ hv : v ∈ Band, (some ⟨v, hv⟩ : ThorupSliceVert G r k) ∈ S0}
              ua.1 uq.1)
        ?_ ?_
      · intro ha
        cases hae : a with
        | none => exact (hane hae).elim
        | some ua => exact ⟨ua, ua, rfl, rfl, reachableIn_refl ⟨ua.2, hae ▸ ha⟩⟩
      · intro q₁ q₂ hq1 hq2 _ hadj ih
        obtain ⟨ua, uq₁, ha_eq, hq1_eq, hr⟩ := ih
        cases hq2x : q₂ with
        | none =>
          rw [hq1_eq, hq2x] at hadj
          exact hadj.elim
        | some uq₂ =>
          rw [hq1_eq, hq2x] at hadj
          exact ⟨ua, uq₂, ha_eq, rfl,
            hr.trans (reachableIn_single ⟨uq₁.2, hq1_eq ▸ hq1⟩ ⟨uq₂.2, hq2x ▸ hq2⟩ hadj)⟩
    dsimp only at h
    split_ifs at h with hf
    · rw [ftReachable_iff] at h ⊢
      obtain ⟨ua, ub, ha_eq, hb_eq, hr⟩ := hno_none _ _ _ h (Option.some_ne_none _)
      have hua : ua = ⟨s, hs⟩ := Option.some.inj ha_eq.symm
      have hub : ub = ⟨t, ht⟩ := Option.some.inj hb_eq.symm
      rw [hua, hub] at hr
      refine hr.mono_set ?_
      rintro v ⟨hv, hvne⟩ heq
      apply hvne
      rw [Set.mem_singleton_iff] at heq ⊢
      congr 1; exact Subtype.ext heq
    · rw [ftReachable_iff]
      obtain ⟨ua, ub, ha_eq, hb_eq, hr⟩ := hno_none _ _ _ h (Option.some_ne_none _)
      have hua : ua = ⟨s, hs⟩ := Option.some.inj ha_eq.symm
      have hub : ub = ⟨t, ht⟩ := Option.some.inj hb_eq.symm
      rw [hua, hub] at hr
      refine hr.mono_set ?_
      rintro v ⟨hv, _⟩ heq
      rw [Set.mem_singleton_iff] at heq; subst heq; exact hf hv

/-- Exact non-faulty reachability reduction to slice `m = 0`: if `s ∈ U_3`, then
`ReachableIn G Set.univ s t` iff `t ∈ U_3` and `⟨s, hs⟩` reaches `⟨t, ht⟩` in `H_0`. -/
theorem reachableIn_univ_iff_thorupSlice_zero {G : Digraph V} (r s t : V)
    (hs : s ∈ thorupLayerSet G r 3) :
    ReachableIn G Set.univ s t ↔
      ∃ ht : t ∈ thorupLayerSet G r 3,
        ReachableIn (thorupSliceDigraph G r 0) Set.univ ⟨s, hs⟩ ⟨t, ht⟩ := by
  constructor
  · intro h
    obtain ⟨l, hch, hh, hl, _⟩ := reachableIn_iff_exists_list.mp h
    obtain ⟨hl_U3, ht⟩ := chain_mem_of_closed hch hh hl hs
      (fun _ _ hu hadj ↦ thorupLayerSet_odd_out_closed G r 1 hu hadj)
    exact ⟨ht, lift_chain_reachableIn (H := thorupSliceDigraph G r 0)
      (P := (· ∈ thorupLayerSet G r 3)) (S0 := Set.univ) (fun x hx ↦ ⟨x, hx⟩) hs ht hh hl hl_U3
      (fun _ _ ↦ trivial)
      (fun i hi ↦ (Digraph.induce_adj).mpr (List.isChain_iff_getElem.mp hch i hi))⟩
  · rintro ⟨ht, h⟩
    refine h.induction (motive := fun y _ ↦ ReachableIn G Set.univ s y.1)
      (fun _ ↦ reachableIn_refl trivial)
      (fun {u v} _ _ _ hadj ih ↦ ih.trans (reachableIn_single trivial trivial
        ((Digraph.induce_adj).mp hadj)))

/-- Exact non-faulty reachability reduction to slice `m + 1`: if `s ∈ U_{2(m+1)+3} \ U_{2(m+1)}`,
then `ReachableIn G Set.univ s t` iff `t` lies in the same band and `some s` reaches `some t` in
`H_{m+1}`. -/
theorem reachableIn_univ_iff_thorupSlice_succ {G : Digraph V} (r s t : V) (m : ℕ)
    (hs : s ∈ thorupLayerSet G r (2 * (m + 1) + 3) \ thorupLayerSet G r (2 * (m + 1))) :
    ReachableIn G Set.univ s t ↔
      ∃ ht : t ∈ thorupLayerSet G r (2 * (m + 1) + 3) \ thorupLayerSet G r (2 * (m + 1)),
        ReachableIn (thorupSliceDigraph G r (m + 1)) Set.univ (some ⟨s, hs⟩) (some ⟨t, ht⟩) := by
  let k := m + 1
  let Band := thorupLayerSet G r (2 * k + 3) \ thorupLayerSet G r (2 * k)
  constructor
  · intro h
    obtain ⟨l, hch, hh, hl, _⟩ := reachableIn_iff_exists_list.mp h
    obtain ⟨hl_band, ht⟩ := chain_mem_of_closed (P := (· ∈ Band)) hch hh hl hs
      (fun _ _ ⟨hj1, hj2⟩ hadj ↦ ⟨thorupLayerSet_odd_out_closed G r (k + 1) hj1 hadj,
        fun hmem ↦ hj2 (thorupLayerSet_even_in_closed G r m hmem hadj)⟩)
    exact ⟨ht, lift_chain_reachableIn (H := thorupSliceDigraph G r k)
      (P := (· ∈ Band)) (S0 := Set.univ) (fun x hx ↦ some ⟨x, hx⟩) hs ht hh hl hl_band
      (fun _ _ ↦ trivial) (fun i hi ↦ List.isChain_iff_getElem.mp hch i hi)⟩
  · rintro ⟨ht, h⟩
    have hno : ∀ (a b : ThorupSliceVert G r k),
        ReachableIn (thorupSliceDigraph G r k) Set.univ a b → a ≠ none →
        ∃ (ua ub : {v : V // v ∈ Band}), a = some ua ∧ b = some ub ∧
          ReachableIn G Set.univ ua.1 ub.1 := by
      intro a b hab hane
      refine hab.induction
        (motive := fun q _ ↦ ∃ (ua uq : {v : V // v ∈ Band}),
          a = some ua ∧ q = some uq ∧ ReachableIn G Set.univ ua.1 uq.1)
        (fun _ ↦ by
          cases hae : a with
          | none => exact (hane hae).elim
          | some ua => exact ⟨ua, ua, rfl, rfl, reachableIn_refl trivial⟩)
        (fun {q₁ q₂} _ _ _ hadj ih ↦ by
          obtain ⟨ua, uq₁, ha_eq, hq1_eq, hr⟩ := ih
          cases hq2x : q₂ with
          | none => rw [hq1_eq, hq2x] at hadj; exact hadj.elim
          | some uq₂ =>
            rw [hq1_eq, hq2x] at hadj
            exact ⟨ua, uq₂, ha_eq, rfl, hr.trans (reachableIn_single trivial trivial hadj)⟩)
    obtain ⟨ua, ub, ha_eq, hb_eq, hr⟩ := hno _ _ h (Option.some_ne_none _)
    rcases Option.some.inj ha_eq.symm with rfl
    rcases Option.some.inj hb_eq.symm with rfl
    exact hr

end AlternatingLayers

end Papers.arxiv_2307_07222
