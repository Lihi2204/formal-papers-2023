module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fabian, Patrick Morris, Tibor Szabó,
   "Slow graph bootstrap percolation II: Accelerating properties", arXiv:2311.18786,
   https://arxiv.org/abs/2311.18786. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Structural
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Linear Bootstrap Percolation Lower Bounds for `δ(H) ≥ 2` and `Δ(H) ≥ 3`

This module formalizes the linear running-time lower bound for $H$-bootstrap percolation when $H$
is a connected finite graph with minimum degree at least $2$ and maximum degree at least $3$,
together with its bipartite refinement:

1. **Layered host graph**: `SimpleGraph.layeredGraph` constructs the bipartite layered graph on
   `Fin ℓ × (Fin r → ZMod d)` whose adjacent layers differ in at most the coordinate `j % r`,
   together with `SimpleGraph.layeredGraph_isBipartite`.
2. **Component freeness**: `SimpleGraph.layeredGraph_free_of_connectedComponent_deleteEdge` proves
   that for every connected graph `H` with `2 ≤ H.minDegree` and `3 ≤ H.maxDegree`, every edge
   `s(a, b)` of `H`, and every connected component `C` of `H.deleteEdges {s(a, b)}`, the induced
   component graph is free in `layeredGraph (H.minDegree - 1) (Fintype.card W - 1) ℓ`.
3. **Growing complete bipartite graphs**: `SimpleGraph.growing_complete_bipartite_graph` is the
   bipartite analogue of `SimpleGraph.growing_clique` for bipartite targets `H` with
   `1 ≤ H.minDegree`.
4. **Linear running-time lower bounds**:
   `SimpleGraph.isBigO_id_maxBootstrapTime_of_minDegree_two_maxDegree_three` proves
   `M_H(n) = Ω(n)` (i.e. `n = O(M_H(n))`), and
   `SimpleGraph.exists_isBipartite_linear_bootstrapTime` proves that when `H` is additionally
   bipartite, there exist bipartite `n`-vertex starting graphs achieving `τ_H(G) = Ω(n)`.

## Main declarations

- `SimpleGraph.layeredGraph`, `SimpleGraph.layeredGraph_def`, `SimpleGraph.layeredGraph_adj`,
  `SimpleGraph.layeredGraph_isBipartite`
- `SimpleGraph.layeredGraph_free_of_connectedComponent_deleteEdge`
- `SimpleGraph.growing_complete_bipartite_graph`
- `SimpleGraph.isBigO_id_maxBootstrapTime_of_minDegree_two_maxDegree_three`
- `SimpleGraph.exists_isBipartite_linear_bootstrapTime`

## Source correspondence

Corresponds to `Paper_II.tex` Section `sec:min2max3`:
Claim `clm:min2max3_free`, Claim `clm:growing_complete_bipartite_graph`, and Theorem
`thm:23bound` (both the general `M_H(n) = Ω(n)` statement and the `moreover` bipartite starting
graph statement).

## Formalization Notes

- Claim `clm:growing_complete_bipartite_graph` in `Paper_II.tex`
  omits three hypotheses used implicitly in its proof: `1 ≤ H.minDegree` (just as in
  `lem:growing_clique`), `H.IsBipartite`, and initial completeness between the first `r` vertices
  and the next `r` vertices of the ordering. All three are stated explicitly in
  `SimpleGraph.growing_complete_bipartite_graph`.
- In the `δ ≥ 3` induction of Claim `clm:min2max3_free`, vertices in intermediate layers
  `j₀ < k < j₁` must be shown to have at least one neighbour in layer `k - 1`; this follows
  because at most two vertices of `H - e` have degree `< δ` (already exhausted by layers `j₀` and
  `j₁`), so intermediate vertices have degree `≥ δ = d + 1` while at most `d` neighbours can lie
  in layer `k + 1`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. The Layered Host Graph -/

section LayeredGraph

/-- The layered graph on `Fin ℓ × (Fin r → ZMod d)`: two vertices in consecutive layers `j` and
`j + 1` are adjacent iff their vector coordinates agree on every index `i : Fin r` with
`i.1 ≠ j % r`. -/
def layeredGraph (d r ℓ : ℕ) : SimpleGraph (Fin ℓ × (Fin r → ZMod d)) where
  Adj u v :=
    (u.1.1 + 1 = v.1.1 ∧ ∀ i : Fin r, i.1 ≠ u.1.1 % r → u.2 i = v.2 i) ∨
    (v.1.1 + 1 = u.1.1 ∧ ∀ i : Fin r, i.1 ≠ v.1.1 % r → v.2 i = u.2 i)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

/-- Definitional expansion of `SimpleGraph.layeredGraph`. -/
lemma layeredGraph_def (d r ℓ : ℕ) :
    layeredGraph d r ℓ =
      { Adj := fun u v ↦
          (u.1.1 + 1 = v.1.1 ∧ ∀ i : Fin r, i.1 ≠ u.1.1 % r → u.2 i = v.2 i) ∨
          (v.1.1 + 1 = u.1.1 ∧ ∀ i : Fin r, i.1 ≠ v.1.1 % r → v.2 i = u.2 i)
        symm := (layeredGraph d r ℓ).symm
        loopless := (layeredGraph d r ℓ).loopless } := rfl

/-- Adjacency characterization of `SimpleGraph.layeredGraph`. -/
@[simp, grind =] theorem layeredGraph_adj {d r ℓ : ℕ} {u v : Fin ℓ × (Fin r → ZMod d)} :
    (layeredGraph d r ℓ).Adj u v ↔
      (u.1.1 + 1 = v.1.1 ∧ ∀ i : Fin r, i.1 ≠ u.1.1 % r → u.2 i = v.2 i) ∨
      (v.1.1 + 1 = u.1.1 ∧ ∀ i : Fin r, i.1 ≠ v.1.1 % r → v.2 i = u.2 i) := Iff.rfl

/-- Every layered graph `layeredGraph d r ℓ` is bipartite (2-colored by layer parity). -/
theorem layeredGraph_isBipartite (d r ℓ : ℕ) : (layeredGraph d r ℓ).IsBipartite := by
  refine ⟨Coloring.mk (fun u ↦ (⟨u.1.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2)) ?_⟩
  intro u v huv heq
  have hval := congrArg Fin.val heq; dsimp only at hval
  rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma layeredGraph_one_isAcyclic (r ℓ : ℕ) : (layeredGraph 1 r ℓ).IsAcyclic := by
  let f : layeredGraph 1 r ℓ →g pathGraph ℓ :=
    ⟨Prod.fst, fun {u v} huv ↦ by
      rw [pathGraph_adj]; rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [.inl h1, .inr h1]⟩
  exact (isAcyclic_pathGraph ℓ).comap f fun u v huv ↦ Prod.ext huv (Subsingleton.elim _ _)

end LayeredGraph

/-! ### 2. Component Freeness in the Layered Graph -/

section MinTwoMaxThreeFree

private lemma card_verts_ge_four_of_three_le_maxDegree {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hΔ : 3 ≤ H.maxDegree) :
    4 ≤ Fintype.card W := by
  have : Nonempty W := by by_contra! h; have := H.maxDegree_of_subsingleton; omega
  obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
  have hlt := H.degree_lt_card_verts w; omega

private lemma degree_induce_connectedComponent_deleteEdge {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {a b : W} (hab : H.Adj a b)
    (C : (H.deleteEdges {s(a, b)}).ConnectedComponent) [Fintype C.supp]
    [DecidableRel ((H.deleteEdges {s(a, b)}).induce C.supp).Adj] (u : C.supp) :
    ((H.deleteEdges {s(a, b)}).induce C.supp).degree u =
      if u.1 = a ∨ u.1 = b then H.degree u.1 - 1 else H.degree u.1 := by
  classical
  let H' := H.deleteEdges {s(a, b)}
  let C_G := H'.induce C.supp
  have hcard_eq : C_G.degree u = H'.degree u.1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ by
      rw [mem_neighborFinset] at hv ⊢; exact hv)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
    rw [mem_neighborFinset] at hw
    have hwC : w ∈ C.supp := C.mem_supp_of_adj_mem_supp u.2 hw
    exact ⟨⟨w, hwC⟩, (C_G.mem_neighborFinset u ⟨w, hwC⟩).mpr hw, rfl⟩
  rw [hcard_eq, ← card_neighborFinset_eq_degree]
  by_cases hu : u.1 = a ∨ u.1 = b
  · simp only [hu, ↓reduceIte]; rcases hu with hua | hub
    · have hnbr : H'.neighborFinset u.1 = (H.neighborFinset u.1).erase b := by
        ext x; simp only [mem_neighborFinset, Finset.mem_erase, deleteEdges_adj,
          Set.mem_singleton_iff, H', hua]
        refine ⟨fun ⟨hax, hne⟩ ↦ ⟨fun hxb ↦ hne (by simp [hxb]), hax⟩,
          fun ⟨hxb, hax⟩ ↦ ⟨hax, fun heq ↦ ?_⟩⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩; exacts [hxb rfl, hab.ne rfl]
      rw [hnbr, Finset.card_erase_of_mem (by rw [mem_neighborFinset, hua]; exact hab),
        card_neighborFinset_eq_degree]
    · have hnbr : H'.neighborFinset u.1 = (H.neighborFinset u.1).erase a := by
        ext x; simp only [mem_neighborFinset, Finset.mem_erase, deleteEdges_adj,
          Set.mem_singleton_iff, H', hub]
        refine ⟨fun ⟨hbx, hne⟩ ↦ ⟨fun hxa ↦ hne (by simp [hxa, Sym2.eq_swap]), hbx⟩,
          fun ⟨hxa, hbx⟩ ↦ ⟨hbx, fun heq ↦ ?_⟩⟩
        rcases Sym2.eq_iff.mp heq with ⟨hba, _⟩ | ⟨_, rfl⟩; exacts [hab.ne hba.symm, hxa rfl]
      rw [hnbr, Finset.card_erase_of_mem (by rw [mem_neighborFinset, hub]; exact hab.symm),
        card_neighborFinset_eq_degree]
  · simp only [hu, ↓reduceIte]
    have hnbr : H'.neighborFinset u.1 = H.neighborFinset u.1 := by
      ext x; simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, H',
        and_iff_left_iff_imp]
      intro _ heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      exacts [hu (.inl h1), hu (.inr h1)]
    rw [hnbr, card_neighborFinset_eq_degree]

private lemma mem_supp_of_walk {W : Type*} {H : SimpleGraph W} {a b : W}
    {C : (H.deleteEdges {s(a, b)}).ConnectedComponent}
    (ha : a ∈ C.supp) (hb : b ∈ C.supp) {u v : W} (p : H.Walk u v) (hv : v ∈ C.supp) :
    u ∈ C.supp := by
  induction p with
  | nil => exact hv
  | @cons x y _ hxy _ ih =>
    by_cases heq : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [ha, hb]
    · exact C.mem_supp_of_adj_mem_supp (ih hv)
        (deleteEdges_adj.mpr ⟨hxy.symm, by simpa [Sym2.eq_swap] using heq⟩)

private lemma not_isAcyclic_induce_connectedComponent_deleteEdge {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (hδ : 2 ≤ H.minDegree)
    (hΔ : 3 ≤ H.maxDegree) {a b : W} (hab : H.Adj a b)
    (C : (H.deleteEdges {s(a, b)}).ConnectedComponent) :
    ¬ ((H.deleteEdges {s(a, b)}).induce C.supp).IsAcyclic := by
  classical
  have : Nonempty W := hconn.nonempty
  intro hacyc
  let H' := H.deleteEdges {s(a, b)}; let C_G := H'.induce C.supp
  have htree : C_G.IsTree := ⟨C.connected_toSimpleGraph, hacyc⟩
  have hdeg_ge : ∀ u : C.supp, H.minDegree - 1 ≤ C_G.degree u := fun u ↦ by
    rw [degree_induce_connectedComponent_deleteEdge hab C u]
    have := H.minDegree_le_degree u.1; split_ifs <;> omega
  have : Nontrivial C.supp := by
    obtain ⟨w, hw⟩ := C.nonempty_supp
    obtain ⟨v, hv⟩ := (C_G.degree_pos_iff_exists_adj ⟨w, hw⟩).mp (by have := hdeg_ge ⟨w, hw⟩; omega)
    exact ⟨⟨⟨w, hw⟩, v, hv.ne⟩⟩
  obtain ⟨u, v, huv_ne, hdu, hdv⟩ := htree.exists_ne_and_degree_eq_one
  have hδ2 : H.minDegree = 2 := by have := hdeg_ge u; omega
  have hab_of_deg1 : ∀ x : C.supp, C_G.degree x = 1 → x.1 = a ∨ x.1 = b := fun x hdx ↦ by
    by_contra hnot
    have h1 : C_G.degree x = H.degree x.1 := by
      rw [degree_induce_connectedComponent_deleteEdge hab C x]; simp only [hnot, ↓reduceIte]
    have := H.minDegree_le_degree x.1; omega
  have hu_ab := hab_of_deg1 u hdu; have hv_ab := hab_of_deg1 v hdv
  have haC : a ∈ C.supp := by
    rcases hu_ab with hua | hub
    · have := u.2; rwa [hua] at this
    · rcases hv_ab with hva | hvb
      · have := v.2; rwa [hva] at this
      · exact absurd (Subtype.ext (hub.trans hvb.symm)) huv_ne
  have hbC : b ∈ C.supp := by
    rcases hu_ab with hua | hub
    · rcases hv_ab with hva | hvb
      · exact absurd (Subtype.ext (hua.trans hva.symm)) huv_ne
      · have := v.2; rwa [hvb] at this
    · have := u.2; rwa [hub] at this
  have hall : ∀ w : W, w ∈ C.supp := fun w ↦
    let ⟨p⟩ := hconn w a; mem_supp_of_walk haC hbC p haC
  let eW : C.supp ≃ W := ⟨Subtype.val, fun w ↦ ⟨w, hall w⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_C : ∑ x : C.supp, C_G.degree x + 2 = 2 * Fintype.card W := by
    have h1 := C_G.sum_degrees_eq_twice_card_edges
    have h2 := htree.card_edgeFinset
    have h3 : Fintype.card C.supp = Fintype.card W := Fintype.card_congr eW
    omega
  have hsum_H : ∑ w : W, H.degree w = ∑ x : C.supp, C_G.degree x + 2 := by
    rw [Fintype.sum_equiv eW _ (fun w ↦ if w = a ∨ w = b then H.degree w - 1 else H.degree w)
      fun x ↦ degree_induce_connectedComponent_deleteEdge hab C x]
    have hadd : ∀ w : W, H.degree w =
        (if w = a ∨ w = b then H.degree w - 1 else H.degree w) +
          (if w = a ∨ w = b then 1 else 0) := fun w ↦ by
      have := H.minDegree_le_degree w; split_ifs <;> omega
    calc ∑ w : W, H.degree w
        = (∑ w : W, if w = a ∨ w = b then H.degree w - 1 else H.degree w) +
            ∑ w : W, (if w = a ∨ w = b then 1 else 0) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ hadd w
      _ = (∑ w : W, if w = a ∨ w = b then H.degree w - 1 else H.degree w) + 2 := by
          congr 1; rw [Finset.sum_boole]
          have hfilt : (Finset.univ.filter fun w : W ↦ w = a ∨ w = b) = {a, b} := by ext w; simp
          rw [hfilt, Finset.card_pair hab.ne]; rfl
  obtain ⟨w₀, hw₀⟩ := H.exists_maximal_degree_vertex
  have hsum_ge : 2 * Fintype.card W + 1 ≤ ∑ w : W, H.degree w := by
    calc 2 * Fintype.card W + 1
        = ∑ w : W, (2 + if w = w₀ then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            mul_comm, Finset.sum_ite_eq' Finset.univ w₀]; simp
      _ ≤ ∑ w : W, H.degree w := Finset.sum_le_sum fun w _ ↦ by
          have := H.minDegree_le_degree w; split_ifs with h; · subst h; omega
          · omega
  omega

private lemma walk_exists_layer {U : Type*} {G : SimpleGraph U} (f : U → ℕ)
    (hstep : ∀ x y : U, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
    {u v : U} (p : G.Walk u v) : ∀ {k : ℕ}, f u ≤ k → k ≤ f v → ∃ w : U, f w = k := by
  induction p with
  | @nil x => intro k h1 h2; exact ⟨x, by omega⟩
  | @cons x y _ hxy _ ih =>
    intro k h1 h2
    by_cases hkx : k = f x
    · exact ⟨x, hkx.symm⟩
    · have := hstep x y hxy; exact ih (by omega) h2

private lemma card_neighbors_in_layer_le {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {d r ℓ : ℕ} [NeZero d] (hr : 0 < r)
    (φ : G.Copy (layeredGraph d r ℓ)) (u : U) (t : ℕ) :
    (G.neighborFinset u ∩ Finset.univ.filter fun w ↦ (φ w).1.1 = t).card ≤ d := by
  classical
  let m : ℕ := min (φ u).1.1 t
  let idx : Fin r := ⟨m % r, Nat.mod_lt _ hr⟩
  have hcoord_eq : ∀ {w : U}, G.Adj u w → (φ w).1.1 = t → ∀ i : Fin r, i ≠ idx →
      (φ u).2 i = (φ w).2 i := fun {w} huw hwt i hi ↦ by
    have hadj : (layeredGraph d r ℓ).Adj (φ u) (φ w) := φ.toHom.map_adj huw
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hm : m = (φ u).1.1 := by dsimp only [m]; omega
      exact h2 i fun h ↦ hi (Fin.ext (by dsimp only [idx]; rw [hm, h]))
    · have hm : m = t := by dsimp only [m]; omega
      exact (h2 i fun h ↦ hi (Fin.ext (by dsimp only [idx]; rw [hm, ← hwt, h]))).symm
  have hinj : Set.InjOn (fun w : U ↦ (φ w).2 idx)
      ↑(G.neighborFinset u ∩ Finset.univ.filter fun w ↦ (φ w).1.1 = t) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset, Finset.mem_filter] at hw₁ hw₂
    apply φ.injective
    refine Prod.ext (Fin.ext (hw₁.2.2.trans hw₂.2.2.symm)) (funext fun i ↦ ?_)
    by_cases hi : i = idx
    · exact hi ▸ heq
    · exact (hcoord_eq hw₁.1 hw₁.2.2 i hi).symm.trans (hcoord_eq hw₂.1 hw₂.2.2 i hi)
  calc (G.neighborFinset u ∩ Finset.univ.filter fun w ↦ (φ w).1.1 = t).card
      = ((G.neighborFinset u ∩ Finset.univ.filter fun w ↦ (φ w).1.1 = t).image
          (fun w ↦ (φ w).2 idx)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = d := by rw [Finset.card_univ, ZMod.card]

private lemma layeredGraph_free_of_three_le_minDegree {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hδ3 : 3 ≤ H.minDegree) (hΔ : 3 ≤ H.maxDegree)
    {a b : W} (hab : H.Adj a b) (C : (H.deleteEdges {s(a, b)}).ConnectedComponent) (ℓ : ℕ) :
    ((H.deleteEdges {s(a, b)}).induce C.supp).Free
      (layeredGraph (H.minDegree - 1) (Fintype.card W - 1) ℓ) := by
  classical
  let H' := H.deleteEdges {s(a, b)}; let C_G := H'.induce C.supp
  let d : ℕ := H.minDegree - 1; let r : ℕ := Fintype.card W - 1
  have hr_pos : 0 < r := by have := card_verts_ge_four_of_three_le_maxDegree hΔ; omega
  have hd2 : 2 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  rintro ⟨φ⟩
  have hstep : ∀ x y : C.supp, C_G.Adj x y →
      (φ x).1.1 + 1 = (φ y).1.1 ∨ (φ y).1.1 + 1 = (φ x).1.1 := fun x y hxy ↦ by
    have hadj : (layeredGraph d r ℓ).Adj (φ x) (φ y) := φ.toHom.map_adj hxy
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [.inl h1, .inr h1]
  have hdeg_ge : ∀ u : C.supp, d ≤ C_G.degree u := fun u ↦ by
    rw [degree_induce_connectedComponent_deleteEdge hab C u]
    have := H.minDegree_le_degree u.1; split_ifs <;> omega
  let layers : Finset ℕ := Finset.univ.image fun u : C.supp ↦ (φ u).1.1
  have hlayers_ne : layers.Nonempty := by
    obtain ⟨w, hw⟩ := C.nonempty_supp
    exact ⟨(φ ⟨w, hw⟩).1.1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let j₀ : ℕ := layers.min' hlayers_ne; let j₁ : ℕ := layers.max' hlayers_ne
  have hj_bounds : ∀ u : C.supp, j₀ ≤ (φ u).1.1 ∧ (φ u).1.1 ≤ j₁ := fun u ↦
    ⟨Finset.min'_le layers _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
     Finset.le_max' layers _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩
  let L : ℕ → Finset C.supp := fun k ↦ Finset.univ.filter fun u ↦ (φ u).1.1 = k
  have hL0_ne : (L j₀).Nonempty := by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.min'_mem layers hlayers_ne)
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have hL1_ne : (L j₁).Nonempty := by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.max'_mem layers hlayers_ne)
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have hj_diff : j₁ - j₀ ≤ r := by
    have hsub : Finset.Icc j₀ j₁ ⊆ layers := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      obtain ⟨u₀, hu₀⟩ := hL0_ne; obtain ⟨u₁, hu₁⟩ := hL1_ne
      obtain ⟨p⟩ := C.connected_toSimpleGraph u₀ u₁
      obtain ⟨w, hw⟩ := walk_exists_layer (fun x ↦ (φ x).1.1) hstep p (k := k)
        (by rw [(Finset.mem_filter.mp hu₀).2]; exact hk.1)
        (by rw [(Finset.mem_filter.mp hu₁).2]; exact hk.2)
      exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩
    have hcard_C : Fintype.card C.supp ≤ Fintype.card W :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h1
    have h2 : layers.card ≤ Fintype.card C.supp := Finset.card_image_le
    have hj01 : j₀ ≤ j₁ := (hj_bounds hL0_ne.choose).1.trans (hj_bounds hL0_ne.choose).2
    omega
  have hj_lt : j₀ < j₁ := by
    obtain ⟨u₀, hu₀⟩ := hL0_ne
    obtain ⟨v, hv⟩ := (C_G.degree_pos_iff_exists_adj u₀).mp (by have := hdeg_ge u₀; omega)
    have := (Finset.mem_filter.mp hu₀).2; have := hstep u₀ v hv; have := hj_bounds v; omega
  have hdeg_ext : ∀ u ∈ L j₀ ∪ L j₁, C_G.degree u ≤ d := fun u hu ↦ by
    rcases Finset.mem_union.mp hu with hu0 | hu1
    · have h0 := (Finset.mem_filter.mp hu0).2
      have hsub : C_G.neighborFinset u ⊆ C_G.neighborFinset u ∩ L (j₀ + 1) := fun w hw ↦
        Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ w, by
          have := hstep u w ((C_G.mem_neighborFinset u w).mp hw); have := hj_bounds w; omega⟩⟩
      exact (C_G.card_neighborFinset_eq_degree u ▸ Finset.card_le_card hsub).trans
        (card_neighbors_in_layer_le hr_pos φ u (j₀ + 1))
    · have h1 := (Finset.mem_filter.mp hu1).2
      have hsub : C_G.neighborFinset u ⊆ C_G.neighborFinset u ∩ L (j₁ - 1) := fun w hw ↦
        Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ w, by
          have := hstep u w ((C_G.mem_neighborFinset u w).mp hw); have := hj_bounds w; omega⟩⟩
      exact (C_G.card_neighborFinset_eq_degree u ▸ Finset.card_le_card hsub).trans
        (card_neighbors_in_layer_le hr_pos φ u (j₁ - 1))
  have hext_ab : ∀ u ∈ L j₀ ∪ L j₁, u.1 ∈ ({a, b} : Finset W) := fun u hu ↦ by
    have hle := hdeg_ext u hu; by_contra hnot
    have hnot' : ¬ (u.1 = a ∨ u.1 = b) := by simpa using hnot
    have hdu : C_G.degree u = H.degree u.1 := by
      rw [degree_induce_connectedComponent_deleteEdge hab C u]; simp only [hnot', ↓reduceIte]
    have := H.minDegree_le_degree u.1; omega
  have hdisj : Disjoint (L j₀) (L j₁) := Finset.disjoint_left.mpr fun u hu0 hu1 ↦ by
    have := (Finset.mem_filter.mp hu0).2; have := (Finset.mem_filter.mp hu1).2; omega
  have hcard_union : (L j₀ ∪ L j₁).card = 2 := by
    have hge : 2 ≤ (L j₀ ∪ L j₁).card := by
      rw [Finset.card_union_of_disjoint hdisj]
      have := hL0_ne.card_pos; have := hL1_ne.card_pos; omega
    have hle : (L j₀ ∪ L j₁).card ≤ 2 := by
      calc (L j₀ ∪ L j₁).card
          = ((L j₀ ∪ L j₁).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ({a, b} : Finset W).card := Finset.card_le_card fun w hw ↦ by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact hext_ab u hu
        _ = 2 := Finset.card_pair hab.ne
    omega
  have hL0_card : (L j₀).card = 1 := by
    rw [Finset.card_union_of_disjoint hdisj] at hcard_union
    have := hL0_ne.card_pos; have := hL1_ne.card_pos; omega
  have himg_eq : (L j₀ ∪ L j₁).image Subtype.val = {a, b} :=
    Finset.eq_of_subset_of_card_le
      (fun w hw ↦ by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact hext_ab u hu)
      (by rw [Finset.card_image_of_injective _ Subtype.val_injective, hcard_union,
          Finset.card_pair hab.ne])
  have hdeg_mid : ∀ u : C.supp, j₀ < (φ u).1.1 → (φ u).1.1 < j₁ → d + 1 ≤ C_G.degree u := by
    intro u hgt hlt
    have hnot_mem : u ∉ L j₀ ∪ L j₁ := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, L]; omega
    have hnot_ab : ¬ (u.1 = a ∨ u.1 = b) := fun hab' ↦ by
      have hmem : u.1 ∈ ({a, b} : Finset W) := by simpa using hab'
      rw [← himg_eq, Finset.mem_image] at hmem
      obtain ⟨v, hv, hvu⟩ := hmem; exact hnot_mem (Subtype.ext hvu ▸ hv)
    have hdu : C_G.degree u = H.degree u.1 := by
      rw [degree_induce_connectedComponent_deleteEdge hab C u]; simp only [hnot_ab, ↓reduceIte]
    have := H.minDegree_le_degree u.1; omega
  obtain ⟨u₀, hu₀_mem⟩ := hL0_ne
  let x₀ : Fin r → ZMod d := (φ u₀).2
  have hcoord_fix : ∀ t : ℕ, t ≤ j₁ - j₀ - 1 →
      ∀ u ∈ L (j₀ + t), ∀ i : Fin r, (∀ m, j₀ ≤ m → m < j₀ + t → i.1 ≠ m % r) →
        (φ u).2 i = x₀ i := fun t ↦ by
    induction t with
    | zero =>
      intro _ u hu i _
      have heq : u = u₀ := Finset.card_le_one.mp hL0_card.le u (by simpa using hu) u₀ hu₀_mem
      rw [heq]
    | succ t ih =>
      intro ht v hv i hi
      have hv_layer : (φ v).1.1 = j₀ + (t + 1) := (Finset.mem_filter.mp hv).2
      have hdeg_v : d + 1 ≤ C_G.degree v := hdeg_mid v (by omega) (by omega)
      have hsub : C_G.neighborFinset v ⊆
          (C_G.neighborFinset v ∩ L (j₀ + t)) ∪ (C_G.neighborFinset v ∩ L (j₀ + t + 2)) := by
        intro w hw
        rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
        rcases hstep v w ((C_G.mem_neighborFinset v w).mp hw) with h1 | h1
        · exact .inr ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩⟩
        · exact .inl ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩⟩
      have hup_le : (C_G.neighborFinset v ∩ L (j₀ + t + 2)).card ≤ d :=
        card_neighbors_in_layer_le hr_pos φ v (j₀ + t + 2)
      have hdown_pos : 0 < (C_G.neighborFinset v ∩ L (j₀ + t)).card := by
        have h1 : C_G.degree v ≤ (C_G.neighborFinset v ∩ L (j₀ + t)).card +
            (C_G.neighborFinset v ∩ L (j₀ + t + 2)).card := by
          rw [← card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hdown_pos
      rw [Finset.mem_inter, mem_neighborFinset] at hu
      have hu_layer : (φ u).1.1 = j₀ + t := (Finset.mem_filter.mp hu.2).2
      have hEq : (φ u).2 i = (φ v).2 i := by
        have hadj : (layeredGraph d r ℓ).Adj (φ u) (φ v) := φ.toHom.map_adj hu.1.symm
        rcases hadj with ⟨_, hcoord⟩ | ⟨h1, _⟩
        · exact hcoord i (by rw [hu_layer]; exact hi (j₀ + t) (by omega) (by omega))
        · omega
      rw [← hEq]; exact ih (by omega) u hu.2 i fun m hm1 hm2 ↦ hi m hm1 (by omega)
  obtain ⟨v₁, hv₁⟩ := hL1_ne
  have hv₁_layer : (φ v₁).1.1 = j₁ := (Finset.mem_filter.mp hv₁).2
  obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp
    (by rw [card_neighborFinset_eq_degree]; have := hdeg_ge v₁; omega :
      1 < (C_G.neighborFinset v₁).card)
  rw [mem_neighborFinset] at hu₁ hu₂
  let k : ℕ := j₁ - 1
  have hu₁_layer : (φ u₁).1.1 = k := by have := hstep v₁ u₁ hu₁; have := hj_bounds u₁; omega
  have hu₂_layer : (φ u₂).1.1 = k := by have := hstep v₁ u₂ hu₂; have := hj_bounds u₂; omega
  have hφ_eq : φ u₁ = φ u₂ := by
    refine Prod.ext (Fin.ext (hu₁_layer.trans hu₂_layer.symm)) (funext fun i ↦ ?_)
    by_cases hi : i.1 = k % r
    · have hno : ∀ m, j₀ ≤ m → m < j₀ + (j₁ - j₀ - 1) → i.1 ≠ m % r := fun m hm1 hm2 heq ↦ by
        have hkm : m < k := by omega
        have hmod : m % r = k % r := heq.symm.trans hi
        have hdm := Nat.div_add_mod m r; have hdk := Nat.div_add_mod k r
        have hq : m / r + 1 ≤ k / r := by nlinarith
        have hle : r + m ≤ k := by nlinarith
        omega
      have hu₁_mem : u₁ ∈ L (j₀ + (j₁ - j₀ - 1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, by omega⟩
      have hu₂_mem : u₂ ∈ L (j₀ + (j₁ - j₀ - 1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, by omega⟩
      exact (hcoord_fix (j₁ - j₀ - 1) le_rfl u₁ hu₁_mem i hno).trans
        (hcoord_fix (j₁ - j₀ - 1) le_rfl u₂ hu₂_mem i hno).symm
    · have h1 : (φ u₁).2 i = (φ v₁).2 i := by
        have hadj : (layeredGraph d r ℓ).Adj (φ u₁) (φ v₁) := φ.toHom.map_adj hu₁.symm
        rcases hadj with ⟨_, hcoord⟩ | ⟨h2, _⟩
        · exact hcoord i (by rw [hu₁_layer]; exact hi)
        · omega
      have h2 : (φ u₂).2 i = (φ v₁).2 i := by
        have hadj : (layeredGraph d r ℓ).Adj (φ u₂) (φ v₁) := φ.toHom.map_adj hu₂.symm
        rcases hadj with ⟨_, hcoord⟩ | ⟨h3, _⟩
        · exact hcoord i (by rw [hu₂_layer]; exact hi)
        · omega
      exact h1.trans h2.symm
  exact hu12 (φ.injective hφ_eq)

/-- For any connected finite graph `H` with `2 ≤ H.minDegree` and `3 ≤ H.maxDegree`, any edge
`s(a, b)` of `H`, and any connected component `C` of `H.deleteEdges {s(a, b)}`, the induced graph
of `C` is free in `layeredGraph (H.minDegree - 1) (Fintype.card W - 1) ℓ`. -/
theorem layeredGraph_free_of_connectedComponent_deleteEdge
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hδ : 2 ≤ H.minDegree) (hΔ : 3 ≤ H.maxDegree)
    {a b : W} (hab : H.Adj a b)
    (C : (H.deleteEdges {s(a, b)}).ConnectedComponent) (ℓ : ℕ) :
    ((H.deleteEdges {s(a, b)}).induce C.supp).Free
      (layeredGraph (H.minDegree - 1) (Fintype.card W - 1) ℓ) := by
  rcases Nat.eq_or_lt_of_le hδ with hδ2 | hδ3
  · rintro ⟨φ⟩
    have hd1 : H.minDegree - 1 = 1 := by omega
    rw [hd1] at φ
    exact not_isAcyclic_induce_connectedComponent_deleteEdge hconn hδ hΔ hab C
      ((layeredGraph_one_isAcyclic (Fintype.card W - 1) ℓ).comap φ.toHom φ.injective)
  · exact layeredGraph_free_of_three_le_minDegree hδ3 hΔ hab C ℓ

end MinTwoMaxThreeFree

/-! ### 3. Growing Complete Bipartite Graphs -/

section GrowingCompleteBipartite

private lemma growing_complete_bipartite_step {V W : Type*} [DecidableEq V] [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hδ : 1 ≤ H.minDegree) (hbipH : H.IsBipartite)
    {G K : SimpleGraph V} [DecidableRel G.Adj] (hGK : G ≤ K) {A B : Finset V} (hAB : Disjoint A B)
    (hA : Fintype.card W - 1 ≤ A.card) (hB : Fintype.card W - 1 ≤ B.card)
    (hcb : K.IsCompleteBetween (A : Set V) (B : Set V)) {z : V} (hzA : z ∉ A) (hzB : z ∉ B)
    (hdeg : H.minDegree - 1 ≤ (B.filter fun y ↦ G.Adj y z).card) :
    (K.bootstrapStep H).IsCompleteBetween ((insert z A : Finset V) : Set V) (B : Set V) := by
  classical
  have : Nonempty W := by by_contra! h; have := H.minDegree_of_subsingleton; omega
  obtain ⟨c⟩ := hbipH
  obtain ⟨w₀, hw₀⟩ := H.exists_minimal_degree_vertex
  obtain ⟨b₀, hb₀⟩ := (H.degree_pos_iff_exists_adj w₀).mp (by omega : 0 < H.degree w₀)
  let P : Finset W := Finset.univ.filter fun w ↦ c w = c w₀
  let Q : Finset W := Finset.univ.filter fun w ↦ c w ≠ c w₀
  have hPQ_disj : Disjoint P Q := Finset.disjoint_left.mpr fun w hwP hwQ ↦
    (Finset.mem_filter.mp hwQ).2 (Finset.mem_filter.mp hwP).2
  have hfin2 : ∀ a b d : Fin 2, a ≠ b → a = d ∨ b = d := by decide
  have hPQ_adj : ∀ {x y : W}, H.Adj x y → (x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P) := fun {x y} hxy ↦ by
    have hne : c x ≠ c y := c.valid hxy
    rcases hfin2 (c x) (c y) (c w₀) hne with hx | hy
    · exact .inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ hne.symm⟩⟩
    · exact .inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  have hw₀P : w₀ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hNsubQ : H.neighborFinset w₀ ⊆ Q := fun w hw ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c.valid ((H.mem_neighborFinset w₀ w).mp hw)).symm⟩
  intro u hu y₀ hy₀
  rw [Finset.coe_insert, Set.mem_insert_iff] at hu
  rcases hu with rfl | huA
  · by_cases hadj : K.Adj u y₀; · exact le_bootstrapStep _ _ hadj
    rw [bootstrapStep_adj]
    obtain ⟨Bnbr, hBnbr_sub, hBnbr_card⟩ := Finset.exists_subset_card_eq hdeg
    have hy₀_not_nbr : y₀ ∉ Bnbr := fun h ↦ hadj (hGK (Finset.mem_filter.mp (hBnbr_sub h)).2.symm)
    let Nw₀ : Finset W := (H.neighborFinset w₀).erase b₀
    have hNw₀_card : Nw₀.card = H.minDegree - 1 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset w₀ b₀).mpr hb₀),
        card_neighborFinset_eq_degree, hw₀]
    let eNbr : Nw₀ ≃ Bnbr := Fintype.equivOfCardEq (by simp [hNw₀_card, hBnbr_card])
    let Qrem : Finset W := Q \ H.neighborFinset w₀
    let Bused : Finset V := insert y₀ Bnbr
    have hBused_sub : Bused ⊆ B :=
      Finset.insert_subset_iff.mpr ⟨hy₀, hBnbr_sub.trans (Finset.filter_subset _ _)⟩
    have hBused_card : Bused.card = H.minDegree := by
      rw [Finset.card_insert_of_notMem hy₀_not_nbr, hBnbr_card]; omega
    have hQ_le : Q.card ≤ Fintype.card W - 1 := by
      have hsub : Q ⊆ Finset.univ.erase w₀ := fun w hw ↦
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hw).2 (h ▸ rfl), Finset.mem_univ _⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hQrem_le : Qrem.card ≤ (B \ Bused).card := by
      rw [Finset.card_sdiff_of_subset hNsubQ, card_neighborFinset_eq_degree, ← hw₀,
        Finset.card_sdiff_of_subset hBused_sub, hBused_card]; omega
    obtain ⟨Brem, hBrem_sub, hBrem_card⟩ := Finset.exists_subset_card_eq hQrem_le
    let eBrem : Qrem ≃ Brem := Fintype.equivOfCardEq (by simp [hBrem_card])
    let Prem : Finset W := P.erase w₀
    have hPrem_le : Prem.card ≤ A.card := by
      have hsub : Prem ⊆ Finset.univ.erase w₀ := fun w hw ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, Finset.mem_univ _⟩
      exact (Finset.card_le_card hsub).trans (by simpa using hA)
    obtain ⟨Arem, hArem_sub, hArem_card⟩ := Finset.exists_subset_card_eq hPrem_le
    let eArem : Prem ≃ Arem := Fintype.equivOfCardEq (by simp [hArem_card])
    have hmem_Qrem : ∀ {w : W}, w ∈ Q → w ≠ b₀ → w ∉ Nw₀ → w ∈ Qrem := fun hwQ hwb hwnw ↦
      Finset.mem_sdiff.mpr ⟨hwQ, fun hmem ↦ hwnw (Finset.mem_erase.mpr ⟨hwb, hmem⟩)⟩
    let φFun : W → V := fun w ↦
      if hw : w = w₀ then u
      else if hP : w ∈ P then (eArem ⟨w, Finset.mem_erase.mpr ⟨hw, hP⟩⟩).1
      else if hb : w = b₀ then y₀
      else if hnw : w ∈ Nw₀ then (eNbr ⟨w, hnw⟩).1
      else (eBrem ⟨w, hmem_Qrem (by
        simp only [Q, P, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP) hb hnw⟩).1
    have hφ_w₀ : φFun w₀ = u := by simp [φFun]
    have hφ_Prem : ∀ {w : W} (hw : w ∈ Prem), φFun w = (eArem ⟨w, hw⟩).1 := fun {w} hw ↦ by
      have h1 := (Finset.mem_erase.mp hw).1; have h2 := (Finset.mem_erase.mp hw).2
      change (if h : w = w₀ then _ else if hP : w ∈ P then (eArem ⟨w, _⟩).1 else _) = _
      simp only [h1, h2, ↓reduceDIte]
    have hφ_b₀ : φFun b₀ = y₀ := by
      have h1 : b₀ ≠ w₀ := hb₀.ne'
      have h2 : b₀ ∉ P := fun h ↦
        Finset.disjoint_left.mp hPQ_disj h (hNsubQ ((H.mem_neighborFinset w₀ b₀).mpr hb₀))
      change (if h : b₀ = w₀ then _ else if hP : b₀ ∈ P then _
        else if hb : b₀ = b₀ then y₀ else _) = _
      simp only [h1, h2, ↓reduceDIte]
    have hφ_Nw₀ : ∀ {w : W} (hw : w ∈ Nw₀), φFun w = (eNbr ⟨w, hw⟩).1 := fun {w} hw ↦ by
      have hQ : w ∈ Q := hNsubQ (Finset.mem_erase.mp hw).2
      have h1 : w ≠ w₀ := fun h ↦ Finset.disjoint_left.mp hPQ_disj (h ▸ hw₀P) hQ
      have h2 : w ∉ P := fun h ↦ Finset.disjoint_left.mp hPQ_disj h hQ
      have h3 : w ≠ b₀ := (Finset.mem_erase.mp hw).1
      change (if h : w = w₀ then _ else if hP : w ∈ P then _ else if hb : w = b₀ then _
        else if hnw : w ∈ Nw₀ then (eNbr ⟨w, hnw⟩).1 else _) = _
      simp only [h1, h2, h3, hw, ↓reduceDIte]
    have hφ_Qrem : ∀ {w : W} (hw : w ∈ Qrem), φFun w = (eBrem ⟨w, hw⟩).1 := fun {w} hw ↦ by
      have hQ := (Finset.mem_sdiff.mp hw).1; have hnotN := (Finset.mem_sdiff.mp hw).2
      have h1 : w ≠ w₀ := fun h ↦ Finset.disjoint_left.mp hPQ_disj (h ▸ hw₀P) hQ
      have h2 : w ∉ P := fun h ↦ Finset.disjoint_left.mp hPQ_disj h hQ
      have h3 : w ≠ b₀ := fun h ↦ hnotN (h ▸ (H.mem_neighborFinset w₀ b₀).mpr hb₀)
      have h4 : w ∉ Nw₀ := fun h ↦ hnotN (Finset.mem_erase.mp h).2
      change (if h : w = w₀ then _ else if hP : w ∈ P then _ else if hb : w = b₀ then _
        else if hnw : w ∈ Nw₀ then _ else (eBrem ⟨w, _⟩).1) = _
      simp only [h1, h2, h3, h4, ↓reduceDIte]
    have hφ_mem_A : ∀ {w : W}, w ∈ Prem → φFun w ∈ A := fun hw ↦ by
      rw [hφ_Prem hw]; exact hArem_sub (eArem ⟨_, hw⟩).2
    have hφ_mem_B : ∀ {w : W}, w ∈ Q → φFun w ∈ B := fun {w} hw ↦ by
      by_cases hb : w = b₀; · rw [hb, hφ_b₀]; exact hy₀
      by_cases hnw : w ∈ Nw₀
      · rw [hφ_Nw₀ hnw]; exact (Finset.mem_filter.mp (hBnbr_sub (eNbr ⟨w, hnw⟩).2)).1
      · rw [hφ_Qrem (hmem_Qrem hw hb hnw)]
        exact (Finset.mem_sdiff.mp (hBrem_sub (eBrem ⟨w, _⟩).2)).1
    have hBrem_not : ∀ {w : W} (hw : w ∈ Qrem), (eBrem ⟨w, hw⟩).1 ∉ Bused :=
      fun hw ↦ (Finset.mem_sdiff.mp (hBrem_sub (eBrem ⟨_, hw⟩).2)).2
    have hφ_inj : Function.Injective φFun := fun w₁ w₂ heq ↦ by
      have hQ_or : ∀ w : W, w = w₀ ∨ w ∈ Prem ∨ w ∈ Q := fun w ↦ by
        by_cases h1 : w = w₀; · exact .inl h1
        by_cases h2 : w ∈ P; · exact .inr (.inl (Finset.mem_erase.mpr ⟨h1, h2⟩))
        exact .inr (.inr (by
          simp only [Q, P, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢; exact h2))
      rcases hQ_or w₁ with rfl | h1A | h1Q <;> rcases hQ_or w₂ with rfl | h2A | h2Q
      · rfl
      · exact absurd (by rw [← hφ_w₀, heq]; exact hφ_mem_A h2A) hzA
      · exact absurd (by rw [← hφ_w₀, heq]; exact hφ_mem_B h2Q) hzB
      · exact absurd (by rw [← hφ_w₀, ← heq]; exact hφ_mem_A h1A) hzA
      · rw [hφ_Prem h1A, hφ_Prem h2A] at heq
        exact congrArg Subtype.val (eArem.injective (Subtype.ext heq))
      · exact absurd (hφ_mem_B h2Q) (Finset.disjoint_left.mp hAB (heq ▸ hφ_mem_A h1A))
      · exact absurd (by rw [← hφ_w₀, ← heq]; exact hφ_mem_B h1Q) hzB
      · exact absurd (heq.symm ▸ hφ_mem_B h1Q) (Finset.disjoint_left.mp hAB (hφ_mem_A h2A))
      · by_cases hb₁ : w₁ = b₀ <;> by_cases hb₂ : w₂ = b₀
        · exact hb₁.trans hb₂.symm
        · rw [hb₁, hφ_b₀] at heq; by_cases hnw₂ : w₂ ∈ Nw₀
          · rw [hφ_Nw₀ hnw₂] at heq
            exact absurd (by rw [heq]; exact (eNbr ⟨w₂, hnw₂⟩).2) hy₀_not_nbr
          · rw [hφ_Qrem (hmem_Qrem h2Q hb₂ hnw₂)] at heq
            exact absurd (by rw [← heq]; exact Finset.mem_insert_self y₀ Bnbr) (hBrem_not _)
        · rw [hb₂, hφ_b₀] at heq; by_cases hnw₁ : w₁ ∈ Nw₀
          · rw [hφ_Nw₀ hnw₁] at heq
            exact absurd (by rw [← heq]; exact (eNbr ⟨w₁, hnw₁⟩).2) hy₀_not_nbr
          · rw [hφ_Qrem (hmem_Qrem h1Q hb₁ hnw₁)] at heq
            exact absurd (by rw [heq]; exact Finset.mem_insert_self y₀ Bnbr) (hBrem_not _)
        · by_cases hnw₁ : w₁ ∈ Nw₀ <;> by_cases hnw₂ : w₂ ∈ Nw₀
          · rw [hφ_Nw₀ hnw₁, hφ_Nw₀ hnw₂] at heq
            exact congrArg Subtype.val (eNbr.injective (Subtype.ext heq))
          · rw [hφ_Nw₀ hnw₁, hφ_Qrem (hmem_Qrem h2Q hb₂ hnw₂)] at heq
            exact absurd (by rw [← heq]; exact Finset.mem_insert_of_mem (eNbr ⟨w₁, hnw₁⟩).2)
              (hBrem_not _)
          · rw [hφ_Qrem (hmem_Qrem h1Q hb₁ hnw₁), hφ_Nw₀ hnw₂] at heq
            exact absurd (by rw [heq]; exact Finset.mem_insert_of_mem (eNbr ⟨w₂, hnw₂⟩).2)
              (hBrem_not _)
          · rw [hφ_Qrem (hmem_Qrem h1Q hb₁ hnw₁), hφ_Qrem (hmem_Qrem h2Q hb₂ hnw₂)] at heq
            exact congrArg Subtype.val (eBrem.injective (Subtype.ext heq))
    refine .inr ⟨w₀, b₀, hb₀, ⟨φFun, hφ_inj⟩, hφ_w₀, hφ_b₀, fun x y hxy hne_e ↦ ?_⟩
    dsimp only [Function.Embedding.coeFn_mk]
    have haux : ∀ {p q : W}, p ∈ P → q ∈ Q → H.Adj p q → s(p, q) ≠ s(w₀, b₀) →
        K.Adj (φFun p) (φFun q) := fun {p q} hpP hqQ hpq hne' ↦ by
      by_cases hp : p = w₀
      · rw [hp] at hpq hne' ⊢
        have hqnw : q ∈ Nw₀ := Finset.mem_erase.mpr
          ⟨fun hqb ↦ hne' (by simp [hqb]), (H.mem_neighborFinset w₀ q).mpr hpq⟩
        rw [hφ_w₀, hφ_Nw₀ hqnw]
        exact hGK (Finset.mem_filter.mp (hBnbr_sub (eNbr ⟨q, hqnw⟩).2)).2.symm
      · exact hcb (Finset.mem_coe.mpr (hφ_mem_A (Finset.mem_erase.mpr ⟨hp, hpP⟩)))
          (Finset.mem_coe.mpr (hφ_mem_B hqQ))
    rcases hPQ_adj hxy with ⟨hxP, hyQ⟩ | ⟨hxQ, hyP⟩
    · exact haux hxP hyQ hxy hne_e
    · exact (haux hyP hxQ hxy.symm (by simpa [Sym2.eq_swap] using hne_e)).symm
  · exact le_bootstrapStep _ _ (hcb huA hy₀)

/-- Bipartite growing-complete-bipartite-graph lemma: for a bipartite finite graph `H` with
`1 ≤ H.minDegree` and `r = Fintype.card W - 1`, if `v : Fin n ≃ V` orders the vertices so that
the first `r` vertices lie in `X`, the next `r` vertices lie in `Y` (with `Disjoint X Y`), `G` is
complete between these two initial blocks, and every subsequent vertex `v k` (`2 * r ≤ k`) lies in
`X` (resp. `Y`) with at least `H.minDegree - 1` earlier `G`-neighbours in `Y` (resp. `X`), then at
time `i` the graph `G.bootstrapIter H i` is complete between the `X`- and `Y`-parts of the first
`min (2 * r + i) n` vertices; in particular, `G.bootstrapIter H (n - 2 * r)` is complete between
`X` and `Y`. -/
theorem growing_complete_bipartite_graph
    {V W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hδ : 1 ≤ H.minDegree) (hbipH : H.IsBipartite) {n : ℕ} (v : Fin n ≃ V)
    (hn : 2 * (Fintype.card W - 1) ≤ n) {G : SimpleGraph V} {X Y : Set V}
    (hXY : Disjoint X Y)
    (hX₀ : v '' {k : Fin n | k.1 < Fintype.card W - 1} ⊆ X)
    (hY₀ : v '' {k : Fin n | Fintype.card W - 1 ≤ k.1 ∧ k.1 < 2 * (Fintype.card W - 1)} ⊆ Y)
    (hcb₀ : G.IsCompleteBetween
      (v '' {k : Fin n | k.1 < Fintype.card W - 1})
      (v '' {k : Fin n | Fintype.card W - 1 ≤ k.1 ∧ k.1 < 2 * (Fintype.card W - 1)}))
    (hdeg : ∀ k : Fin n, 2 * (Fintype.card W - 1) ≤ k.1 →
      (v k ∈ X ∧
        H.minDegree - 1 ≤ {j : Fin n | j.1 < k.1 ∧ v j ∈ Y ∧ G.Adj (v j) (v k)}.ncard) ∨
      (v k ∈ Y ∧
        H.minDegree - 1 ≤ {j : Fin n | j.1 < k.1 ∧ v j ∈ X ∧ G.Adj (v j) (v k)}.ncard)) :
    (∀ i : ℕ, (G.bootstrapIter H i).IsCompleteBetween
        (X ∩ v '' {k : Fin n | k.1 < min (2 * (Fintype.card W - 1) + i) n})
        (Y ∩ v '' {k : Fin n | k.1 < min (2 * (Fintype.card W - 1) + i) n})) ∧
      (G.bootstrapIter H (n - 2 * (Fintype.card W - 1))).IsCompleteBetween X Y := by
  classical
  set r : ℕ := Fintype.card W - 1
  have hcb : ∀ i : ℕ, (G.bootstrapIter H i).IsCompleteBetween
      (X ∩ v '' {k : Fin n | k.1 < min (2 * r + i) n})
      (Y ∩ v '' {k : Fin n | k.1 < min (2 * r + i) n}) := fun i ↦ by
    induction i with
    | zero =>
      rw [Nat.add_zero, min_eq_left hn, bootstrapIter_zero]
      intro x hx y hy
      obtain ⟨kx, hkx, rfl⟩ := hx.2; obtain ⟨ky, hky, rfl⟩ := hy.2
      rw [Set.mem_ofPred_eq] at hkx hky
      have hkx_lt : kx.1 < r := by
        by_contra! hge; exact Set.disjoint_left.mp hXY hx.1 (hY₀ ⟨kx, ⟨hge, hkx⟩, rfl⟩)
      have hky_ge : r ≤ ky.1 := by
        by_contra! hlt; exact Set.disjoint_left.mp hXY (hX₀ ⟨ky, hlt, rfl⟩) hy.1
      exact hcb₀ ⟨kx, hkx_lt, rfl⟩ ⟨ky, ⟨hky_ge, hky⟩, rfl⟩
    | succ i ih =>
      by_cases hni : n ≤ 2 * r + i
      · rw [show min (2 * r + (i + 1)) n = min (2 * r + i) n by omega, bootstrapIter_succ]
        exact fun x hx y hy ↦ le_bootstrapStep _ _ (ih hx hy)
      have hm_lt : 2 * r + i < n := Nat.lt_of_not_ge hni
      set m : ℕ := 2 * r + i
      rw [min_eq_left hm_lt.le] at ih
      rw [show 2 * r + (i + 1) = m + 1 by omega, min_eq_left hm_lt, bootstrapIter_succ]
      let Sfin : Finset V := (Finset.univ.filter fun k : Fin n ↦ k.1 < m).image v
      let A : Finset V := Sfin.filter fun x ↦ x ∈ X
      let B : Finset V := Sfin.filter fun x ↦ x ∈ Y
      have hA_coe : (A : Set V) = X ∩ v '' {k : Fin n | k.1 < m} := by
        ext x; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, A, Sfin]; tauto
      have hB_coe : (B : Set V) = Y ∩ v '' {k : Fin n | k.1 < m} := by
        ext x; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, B, Sfin]; tauto
      have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
        Set.disjoint_left.mp hXY (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
      have hA_card : r ≤ A.card := by
        let A₀ : Finset V := (Finset.univ.filter fun k : Fin n ↦ k.1 < r).image v
        have hsub : A₀ ⊆ A := fun x hx ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          have hkr : k.1 < r := (Finset.mem_filter.mp hk).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), hX₀ ⟨k, hkr, rfl⟩⟩
        have hA₀_card : A₀.card = r := by
          rw [Finset.card_image_of_injective _ v.injective]
          exact (Finset.card_bij (fun k _ ↦ k.1)
            (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
            (fun _ _ _ _ h ↦ Fin.ext h) fun q hq ↦ ⟨⟨q, by have := Finset.mem_range.mp hq; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hq⟩, rfl⟩).trans
            (Finset.card_range r)
        exact hA₀_card ▸ Finset.card_le_card hsub
      have hB_card : r ≤ B.card := by
        let B₀ : Finset V := (Finset.univ.filter fun k : Fin n ↦ r ≤ k.1 ∧ k.1 < 2 * r).image v
        have hsub : B₀ ⊆ B := fun x hx ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          have hkr := (Finset.mem_filter.mp hk).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), hY₀ ⟨k, hkr, rfl⟩⟩
        have hB₀_card : B₀.card = r := by
          rw [Finset.card_image_of_injective _ v.injective]
          exact (Finset.card_bij (fun k _ ↦ k.1 - r)
            (fun _ hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
            (fun k₁ hk₁ k₂ hk₂ h ↦ Fin.ext (by
              have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2; omega))
            fun q hq ↦ ⟨⟨r + q, by have := Finset.mem_range.mp hq; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := Finset.mem_range.mp hq; dsimp only; omega⟩, by dsimp only; omega⟩).trans
            (Finset.card_range r)
        exact hB₀_card ▸ Finset.card_le_card hsub
      let k₀ : Fin n := ⟨m, hm_lt⟩; let z : V := v k₀
      have hzS : z ∉ Sfin := fun h ↦ by
        obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp h
        have hval := congrArg Fin.val (v.injective heq)
        have := (Finset.mem_filter.mp hk).2; dsimp only [k₀] at hval; omega
      have hzA : z ∉ A := fun h ↦ hzS (Finset.mem_filter.mp h).1
      have hzB : z ∉ B := fun h ↦ hzS (Finset.mem_filter.mp h).1
      have hset_eq : v '' {k : Fin n | k.1 < m + 1} = insert z (v '' {k : Fin n | k.1 < m}) := by
        ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, z, k₀]; constructor
        · rintro ⟨k, hk, rfl⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          exacts [.inr ⟨k, hlt, rfl⟩, .inl (congrArg v (Fin.ext heq))]
        · rintro (rfl | ⟨k, hk, rfl⟩)
          exacts [⟨⟨m, hm_lt⟩, Nat.lt_succ_self _, rfl⟩, ⟨k, Nat.lt_succ_of_lt hk, rfl⟩]
      have hdeg_bridge : ∀ (S : Set V) (T : Finset V),
          (T : Set V) = S ∩ v '' {k : Fin n | k.1 < m} →
          H.minDegree - 1 ≤ {j : Fin n | j.1 < m ∧ v j ∈ S ∧ G.Adj (v j) z}.ncard →
          H.minDegree - 1 ≤ (T.filter fun y ↦ G.Adj y z).card := fun S T hT hle ↦ by
        let N : Finset (Fin n) := Finset.univ.filter fun j ↦ j.1 < m ∧ v j ∈ S ∧ G.Adj (v j) z
        have hNle : H.minDegree - 1 ≤ N.card := by
          have hcoe : (N : Set (Fin n)) = {j : Fin n | j.1 < m ∧ v j ∈ S ∧ G.Adj (v j) z} := by
            ext j; simp [N]
          rwa [← Set.ncard_coe_finset, hcoe]
        have himg : N.image v = T.filter fun y ↦ G.Adj y z := by
          ext y; rw [Finset.mem_image, Finset.mem_filter, ← Finset.mem_coe, hT]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
            Set.mem_image, Set.mem_ofPred_eq, N]; constructor
          · rintro ⟨j, ⟨hjm, hjS, hjG⟩, rfl⟩; exact ⟨⟨hjS, j, hjm, rfl⟩, hjG⟩
          · rintro ⟨⟨hyS, j, hjm, rfl⟩, hyG⟩; exact ⟨j, ⟨hjm, hyS, hyG⟩, rfl⟩
        rwa [← himg, Finset.card_image_of_injective _ v.injective]
      rcases hdeg k₀ (Nat.le_add_right (2 * r) i) with ⟨hzX, hdegB⟩ | ⟨hzY, hdegA⟩
      · have hstep := growing_complete_bipartite_step hδ hbipH (G.le_bootstrapIter H i)
          hAB_disj hA_card hB_card (by rwa [hA_coe, hB_coe]) hzA hzB (hdeg_bridge Y B hB_coe hdegB)
        rw [hset_eq, Set.inter_insert_of_mem hzX, Set.inter_insert_of_notMem
          (Set.disjoint_left.mp hXY hzX), ← hA_coe, ← hB_coe, ← Finset.coe_insert]
        exact hstep
      · have hstep := (growing_complete_bipartite_step hδ hbipH (G.le_bootstrapIter H i)
          hAB_disj.symm hB_card hA_card (by rwa [hA_coe, hB_coe, isCompleteBetween_comm])
          hzB hzA (hdeg_bridge X A hA_coe hdegA)).symm
        rw [hset_eq, Set.inter_insert_of_notMem (Set.disjoint_right.mp hXY hzY),
          Set.inter_insert_of_mem hzY, ← hA_coe, ← hB_coe, ← Finset.coe_insert]
        exact hstep
  refine ⟨hcb, ?_⟩
  have hspec := hcb (n - 2 * r)
  have huniv : v '' {k : Fin n | k.1 < n} = Set.univ := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨v.symm x, (v.symm x).2, by simp⟩
  rwa [show min (2 * r + (n - 2 * r)) n = n by omega, huniv, Set.inter_univ, Set.inter_univ]
    at hspec

end GrowingCompleteBipartite

/-! ### 4. Shared Layer-Delay Running-Time Lower Bound -/

section LayeredTimeLowerBound

private def HasNewEdgeFrom {A W : Type*} {d r ℓ : ℕ}
    (G : SimpleGraph (A ⊕ (Fin ℓ × (Fin r → ZMod d)))) (H : SimpleGraph W) (j t : ℕ) : Prop :=
  ∃ (u : Fin ℓ × (Fin r → ZMod d)) (w : A ⊕ (Fin ℓ × (Fin r → ZMod d))),
    j ≤ u.1.1 ∧ (G.bootstrapIter H t).Adj (.inr u) w ∧ ¬ G.Adj (.inr u) w

private lemma walk_layers_stay_in_layeredGraph {A W : Type*} {d r ℓ : ℕ}
    {G : SimpleGraph (A ⊕ (Fin ℓ × (Fin r → ZMod d)))} {H : SimpleGraph W} {a b : W} {s j : ℕ}
    {φ : W ↪ A ⊕ (Fin ℓ × (Fin r → ZMod d))}
    (hφ : ∀ ⦃x y : W⦄, H.Adj x y → s(x, y) ≠ s(a, b) → (G.bootstrapIter H s).Adj (φ x) (φ y))
    (hs : ∀ (u : Fin ℓ × (Fin r → ZMod d)) (w : A ⊕ (Fin ℓ × (Fin r → ZMod d))),
      j - r ≤ u.1.1 → (G.bootstrapIter H s).Adj (.inr u) w →
        ∃ v : Fin ℓ × (Fin r → ZMod d), w = .inr v ∧ (layeredGraph d r ℓ).Adj u v)
    {x y : W} (q : (H.deleteEdges {s(a, b)}).Walk x y) :
    ∀ u_x : Fin ℓ × (Fin r → ZMod d), φ x = .inr u_x → j - r + q.length ≤ u_x.1.1 →
      ∃ u_y : Fin ℓ × (Fin r → ZMod d), φ y = .inr u_y ∧ u_x.1.1 - q.length ≤ u_y.1.1 := by
  induction q with
  | nil => intro u_x hux _; exact ⟨u_x, hux, le_rfl⟩
  | @cons x z _ hxz _ ih =>
    intro u_x hux hlen; rw [Walk.length_cons] at hlen ⊢
    have hxz' := deleteEdges_adj.mp hxz
    have hadj_s : (G.bootstrapIter H s).Adj (.inr u_x) (φ z) := by
      rw [← hux]; exact hφ hxz'.1 (by simpa using hxz'.2)
    obtain ⟨u_z, huz, hlay⟩ := hs u_x (φ z) (by omega) hadj_s
    have huz_ge : u_x.1.1 - 1 ≤ u_z.1.1 := by rcases hlay with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    obtain ⟨u_y, huy, hge⟩ := ih u_z huz (by omega)
    exact ⟨u_y, huy, by omega⟩

private lemma layered_bootstrapTime_lower_bound {A W : Type*} [Finite A] [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (hδ : 2 ≤ H.minDegree)
    (hΔ : 3 ≤ H.maxDegree) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {G : SimpleGraph (A ⊕ (Fin ℓ × (Fin (Fintype.card W - 1) → ZMod (H.minDegree - 1))))}
    (hagree : ∀ (u : Fin ℓ × (Fin (Fintype.card W - 1) → ZMod (H.minDegree - 1)))
      (w : A ⊕ (Fin ℓ × (Fin (Fintype.card W - 1) → ZMod (H.minDegree - 1)))),
      1 ≤ u.1.1 → (G.Adj (.inr u) w ↔
        ∃ v, w = .inr v ∧ (layeredGraph (H.minDegree - 1) (Fintype.card W - 1) ℓ).Adj u v))
    (hevent : ∀ j : ℕ, 1 ≤ j → j < ℓ → ∃ t : ℕ, HasNewEdgeFrom G H j t) :
    ℓ - 1 ≤ (Fintype.card W - 1) * G.bootstrapTime H := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have : NeZero (H.minDegree - 1) := ⟨by omega⟩
  have : Fintype (A ⊕ (Fin ℓ × (Fin (Fintype.card W - 1) → ZMod (H.minDegree - 1)))) :=
    inferInstance
  have hr_pos : 0 < Fintype.card W - 1 := by
    have := card_verts_ge_four_of_three_le_maxDegree hΔ; omega
  let firstTime : ∀ j : ℕ, 1 ≤ j → j < ℓ → ℕ := fun j hj1 hj2 ↦ Nat.find (hevent j hj1 hj2)
  have hfirst_spec : ∀ j hj1 hj2, HasNewEdgeFrom G H j (firstTime j hj1 hj2) :=
    fun j hj1 hj2 ↦ Nat.find_spec (hevent j hj1 hj2)
  have hfirst_min : ∀ j hj1 hj2 t, t < firstTime j hj1 hj2 → ¬ HasNewEdgeFrom G H j t :=
    fun j hj1 hj2 t ht ↦ Nat.find_min (hevent j hj1 hj2) ht
  have hfirst_pos : ∀ j hj1 hj2, 1 ≤ firstTime j hj1 hj2 := fun j hj1 hj2 ↦ by
    by_contra! h0; have hspec := hfirst_spec j hj1 hj2
    rw [Nat.lt_one_iff.mp h0] at hspec; obtain ⟨_, _, -, hadj, hnot⟩ := hspec; exact hnot hadj
  have hfirst_le_time : ∀ j hj1 hj2, firstTime j hj1 hj2 ≤ G.bootstrapTime H := fun j hj1 hj2 ↦ by
    by_contra! hlt
    obtain ⟨u, w, hu, hadj, hnot⟩ := hfirst_spec j hj1 hj2
    rw [bootstrapIter_eq_of_bootstrapTime_le hlt.le] at hadj
    exact hfirst_min j hj1 hj2 (G.bootstrapTime H) hlt ⟨u, w, hu, hadj, hnot⟩
  have hfirst_step : ∀ j (hj1 : (Fintype.card W - 1) + 1 ≤ j) (hj2 : j < ℓ),
      firstTime (j - (Fintype.card W - 1)) (by omega) (by omega) < firstTime j (by omega) hj2 := by
    intro j hj1 hj2; by_contra! hle
    let t₂ : ℕ := firstTime j (by omega) hj2
    have ht₂_pos : 1 ≤ t₂ := hfirst_pos j (by omega) hj2
    let s : ℕ := t₂ - 1
    have hno_s : ¬ HasNewEdgeFrom G H (j - (Fintype.card W - 1)) s :=
      hfirst_min (j - (Fintype.card W - 1)) (by omega) (by omega) s (by omega)
    have hs_agree : ∀ (u : Fin ℓ × (Fin (Fintype.card W - 1) → ZMod (H.minDegree - 1)))
        (w : A ⊕ (Fin ℓ × (Fin (Fintype.card W - 1) → ZMod (H.minDegree - 1)))),
        j - (Fintype.card W - 1) ≤ u.1.1 → (G.bootstrapIter H s).Adj (.inr u) w →
          ∃ v, w = .inr v ∧ (layeredGraph (H.minDegree - 1) (Fintype.card W - 1) ℓ).Adj u v :=
      fun u w hu hadj ↦ (hagree u w (by omega)).mp
        (by by_contra hnot; exact hno_s ⟨u, w, hu, hadj, hnot⟩)
    obtain ⟨u₀, w₀, hu₀, hadj1, hnotG⟩ : HasNewEdgeFrom G H j (s + 1) := by
      rw [show s + 1 = t₂ by omega]; exact hfirst_spec j (by omega) hj2
    have hnot_s : ¬ (G.bootstrapIter H s).Adj (.inr u₀) w₀ := fun h ↦
      hno_s ⟨u₀, w₀, by omega, h, hnotG⟩
    rw [bootstrapIter_succ, bootstrapStep_adj] at hadj1
    rcases hadj1 with h | ⟨a, b, hab, φ, ha, -, hφ⟩; · exact absurd h hnot_s
    let H' := H.deleteEdges {s(a, b)}; let C : H'.ConnectedComponent := H'.connectedComponentMk a
    have hrange : ∀ x : C.supp, ∃ u : Fin ℓ × (Fin (Fintype.card W - 1) → ZMod (H.minDegree - 1)),
        φ x.1 = .inr u ∧ j - (Fintype.card W - 1) ≤ u.1.1 := fun x ↦ by
      obtain ⟨p, hp⟩ := (C.reachable_of_mem_supp ((C.mem_supp_iff a).mpr rfl) x.2).exists_isPath
      have hplen : p.length ≤ Fintype.card W - 1 := by
        have hlen := hp.support_nodup.length_le_card; rw [Walk.length_support] at hlen; omega
      obtain ⟨u_x, hux, hge⟩ := walk_layers_stay_in_layeredGraph hφ hs_agree p u₀ ha (by omega)
      exact ⟨u_x, hux, by omega⟩
    choose ψFun hψFun using hrange
    have hψ_inj : Function.Injective ψFun := fun x y hxy ↦
      Subtype.ext (φ.injective ((hψFun x).1.trans ((congrArg Sum.inr hxy).trans (hψFun y).1.symm)))
    let ψ : (H'.induce C.supp).Copy (layeredGraph (H.minDegree - 1) (Fintype.card W - 1) ℓ) :=
      ⟨⟨ψFun, fun {x y} hxy ↦ by
        have hxy' := deleteEdges_adj.mp hxy
        have hadj_s : (G.bootstrapIter H s).Adj (.inr (ψFun x)) (.inr (ψFun y)) := by
          rw [← (hψFun x).1, ← (hψFun y).1]; exact hφ hxy'.1 (by simpa using hxy'.2)
        obtain ⟨v, hv, hlay⟩ := hs_agree (ψFun x) (.inr (ψFun y)) (hψFun x).2 hadj_s
        exact Sum.inr.inj hv ▸ hlay⟩, hψ_inj⟩
    exact layeredGraph_free_of_connectedComponent_deleteEdge hconn hδ hΔ hab C ℓ ⟨ψ⟩
  have hchain : ∀ k : ℕ, (hk : 1 + k * (Fintype.card W - 1) < ℓ) →
      k + 1 ≤ firstTime (1 + k * (Fintype.card W - 1)) (by omega) hk := fun k ↦ by
    induction k with
    | zero => intro hk; simpa using hfirst_pos 1 le_rfl (by simpa using hk)
    | succ k ih =>
      intro hk
      have hk' : 1 + k * (Fintype.card W - 1) < ℓ := by nlinarith
      have h1 := ih hk'
      have h2 := hfirst_step (1 + (k + 1) * (Fintype.card W - 1)) (by nlinarith) hk
      have hsub : 1 + (k + 1) * (Fintype.card W - 1) - (Fintype.card W - 1) =
          1 + k * (Fintype.card W - 1) := by
        rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.add_sub_cancel]
      have h2' : firstTime (1 + k * (Fintype.card W - 1)) (by omega) hk' <
          firstTime (1 + (k + 1) * (Fintype.card W - 1)) (by omega) hk := by
        simpa only [hsub] using h2
      omega
  have hk_lt : 1 + ((ℓ - 2) / (Fintype.card W - 1)) * (Fintype.card W - 1) < ℓ := by
    have hdm := Nat.div_mul_le_self (ℓ - 2) (Fintype.card W - 1); omega
  have htime_ge : (ℓ - 2) / (Fintype.card W - 1) + 1 ≤ G.bootstrapTime H :=
    (hchain _ hk_lt).trans (hfirst_le_time _ (by omega) hk_lt)
  have hdiv : ℓ - 1 ≤ (Fintype.card W - 1) * ((ℓ - 2) / (Fintype.card W - 1) + 1) := by
    have hdm := Nat.div_add_mod (ℓ - 2) (Fintype.card W - 1)
    have hmod := Nat.mod_lt (ℓ - 2) hr_pos
    have hexp : (Fintype.card W - 1) * ((ℓ - 2) / (Fintype.card W - 1) + 1) =
        (Fintype.card W - 1) * ((ℓ - 2) / (Fintype.card W - 1)) + (Fintype.card W - 1) := by ring
    omega
  exact hdiv.trans (Nat.mul_le_mul_left (Fintype.card W - 1) htime_ge)

end LayeredTimeLowerBound

/-! ### 5. Main Theorems: General and Bipartite Linear Lower Bounds -/

section MainTheorems

private lemma nat_linear_of_div_bound {n a D r T : ℕ} (hD : 0 < D) (ha : 2 * a + 4 * D ≤ n)
    (hlow : (n - a) / D - 1 ≤ r * T) : n ≤ 2 * D * r * T := by
  have hℓ : 2 ≤ (n - a) / D := by rw [Nat.le_div_iff_mul_le hD]; omega
  have hdm := Nat.div_add_mod (n - a) D
  have hmod := Nat.mod_lt (n - a) hD
  have hmul : D * ((n - a) / D) = D * ((n - a) / D - 1) + D := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (by nlinarith)]
  have h1 : 2 * D * ((n - a) / D - 1) = D * ((n - a) / D - 1) + D * ((n - a) / D - 1) := by ring
  have h2 : n ≤ 2 * D * ((n - a) / D - 1) := by omega
  calc n ≤ 2 * D * ((n - a) / D - 1) := h2
    _ ≤ 2 * D * (r * T) := Nat.mul_le_mul_left (2 * D) hlow
    _ = 2 * D * r * T := by ring

private lemma exists_prev_layer_inj {d r ℓ : ℕ} (hr : 0 < r)
    (eRight : Fin ℓ × (Fin r → ZMod d) ≃ Fin (ℓ * d ^ r))
    (hmono : ∀ p q : Fin ℓ × (Fin r → ZMod d), p.1.1 < q.1.1 → (eRight p).1 < (eRight q).1)
    {p : Fin ℓ × (Fin r → ZMod d)} (hp : 0 < p.1.1) :
    ∃ f : ZMod d → Fin ℓ × (Fin r → ZMod d), Function.Injective f ∧
      ∀ c : ZMod d, (f c).1.1 + 1 = p.1.1 ∧ (eRight (f c)).1 < (eRight p).1 ∧
        (layeredGraph d r ℓ).Adj (f c) p := by
  classical
  let pprev : Fin ℓ := ⟨p.1.1 - 1, by omega⟩
  let coord : Fin r := ⟨pprev.1 % r, Nat.mod_lt _ hr⟩
  let f : ZMod d → Fin ℓ × (Fin r → ZMod d) := fun c ↦ (pprev, Function.update p.2 coord c)
  refine ⟨f, fun c₁ c₂ heq ↦ ?_, fun c ↦ ⟨by dsimp only [f, pprev]; omega,
    hmono (f c) p (by dsimp only [f, pprev]; omega),
    .inl ⟨by dsimp only [f, pprev]; omega, fun i hi ↦
      Function.update_of_ne (a := i) (a' := coord) (fun h ↦ hi (congrArg Fin.val h)) c p.2⟩⟩⟩
  have h2 := congrFun (congrArg Prod.snd heq) coord; simpa [f] using h2

private def cliqueLayeredGraph (d r ℓ : ℕ) :
    SimpleGraph (Fin r ⊕ (Fin ℓ × (Fin r → ZMod d))) where
  Adj u v := match u, v with
    | .inl i, .inl j => i ≠ j
    | .inl _, .inr p => p.1.1 = 0
    | .inr p, .inl _ => p.1.1 = 0
    | .inr p, .inr q => (layeredGraph d r ℓ).Adj p q
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl i => exact h rfl
    | inr p => exact (layeredGraph d r ℓ).loopless.irrefl p h⟩

private lemma cliqueLayeredGraph_bootstrapTime_lower_bound {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (hδ : 2 ≤ H.minDegree)
    (hΔ : 3 ≤ H.maxDegree) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ℓ - 1 ≤ (Fintype.card W - 1) *
      (cliqueLayeredGraph (H.minDegree - 1) (Fintype.card W - 1) ℓ).bootstrapTime H := by
  classical
  let d : ℕ := H.minDegree - 1; let r : ℕ := Fintype.card W - 1
  have : NeZero d := ⟨by omega⟩
  have hr_pos : 0 < r := by have := card_verts_ge_four_of_three_le_maxDegree hΔ; omega
  have hd_le_r : d ≤ r := by
    obtain ⟨w⟩ := hconn.nonempty
    have := H.minDegree_le_degree w; have := H.degree_lt_card_verts w; omega
  let D : ℕ := d ^ r
  have hD_pos : 0 < D := Nat.pos_of_ne_zero (pow_ne_zero r (by omega))
  let eVec : (Fin r → ZMod d) ≃ Fin D := Fintype.equivFinOfCardEq (by simp [ZMod.card, D])
  let eRight : Fin ℓ × (Fin r → ZMod d) ≃ Fin (ℓ * D) :=
    (Equiv.prodCongr (.refl _) eVec).trans finProdFinEquiv
  let v : Fin (r + ℓ * D) ≃ Fin r ⊕ (Fin ℓ × (Fin r → ZMod d)) :=
    ((Equiv.sumCongr (.refl _) eRight).trans finSumFinEquiv).symm
  have heRight_mono : ∀ p q : Fin ℓ × (Fin r → ZMod d), p.1.1 < q.1.1 →
      (eRight p).1 < (eRight q).1 := fun p q hpq ↦ by
    change (eVec p.2).1 + D * p.1.1 < (eVec q.2).1 + D * q.1.1
    have hlt1 := (eVec p.2).2; nlinarith
  have hv_inl : ∀ i : Fin r, (v.symm (.inl i)).1 = i.1 := fun _ ↦ rfl
  have hv_inr : ∀ p : Fin ℓ × (Fin r → ZMod d), (v.symm (.inr p)).1 = r + (eRight p).1 :=
    fun _ ↦ rfl
  let G := cliqueLayeredGraph d r ℓ
  have htop : G.bootstrapIter H (r + ℓ * D - r) = ⊤ := by
    have hn : Fintype.card W ≤ r + ℓ * D := by
      have h1 := card_verts_ge_four_of_three_le_maxDegree hΔ
      have h2 : 1 ≤ ℓ * D := Nat.mul_pos (by omega) hD_pos; omega
    have hgrow := growing_clique (G := G) (H := H) (by omega) v hn ?_ ?_
    · exact hgrow.2
    · intro x hx y hy hxy
      obtain ⟨kx, hkx, rfl⟩ := hx; obtain ⟨ky, hky, rfl⟩ := hy
      rw [Set.mem_ofPred_eq] at hkx hky
      cases hvx : v kx with
      | inr p =>
        have h1 := congrArg Fin.val (v.symm_apply_apply kx); rw [hvx, hv_inr] at h1; omega
      | inl i =>
        cases hvy : v ky with
        | inr q =>
          have h1 := congrArg Fin.val (v.symm_apply_apply ky); rw [hvy, hv_inr] at h1; omega
        | inl j => exact fun hij ↦ hxy (hvx.trans ((congrArg Sum.inl hij).trans hvy.symm))
    · intro k hk
      cases hvk : v k with
      | inl i =>
        have h1 := congrArg Fin.val (v.symm_apply_apply k); rw [hvk, hv_inl] at h1; omega
      | inr p =>
        rcases Nat.eq_zero_or_pos p.1.1 with hp0 | hp_pos
        · let f : Fin r → Fin (r + ℓ * D) := fun i ↦ v.symm (.inl i)
          have hfinj : Function.Injective f := v.symm.injective.comp Sum.inl_injective
          have hsub : Set.range f ⊆ {j : Fin (r + ℓ * D) | j.1 < k.1 ∧ G.Adj (v j) (.inr p)} := by
            rintro _ ⟨i, rfl⟩; refine ⟨by dsimp only [f]; rw [hv_inl]; omega, ?_⟩
            dsimp only [f]; rw [v.apply_symm_apply]; exact hp0
          calc d ≤ r := hd_le_r
            _ = (Set.range f).ncard := by
                rw [Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]
            _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
        · obtain ⟨g, hginj, hgspec⟩ := exists_prev_layer_inj hr_pos eRight heRight_mono hp_pos
          let f : ZMod d → Fin (r + ℓ * D) := fun c ↦ v.symm (.inr (g c))
          have hfinj : Function.Injective f :=
            v.symm.injective.comp (Sum.inr_injective.comp hginj)
          have hkval : k.1 = r + (eRight p).1 := by
            have h1 := congrArg Fin.val (v.symm_apply_apply k)
            rw [hvk, hv_inr] at h1; exact h1.symm
          have hsub : Set.range f ⊆ {j : Fin (r + ℓ * D) | j.1 < k.1 ∧ G.Adj (v j) (.inr p)} := by
            rintro _ ⟨c, rfl⟩
            refine ⟨?_, ?_⟩
            · dsimp only [f]; rw [hv_inr, hkval]; exact Nat.add_lt_add_left (hgspec c).2.1 r
            · dsimp only [f]; rw [v.apply_symm_apply]; exact (hgspec c).2.2
          calc d = Fintype.card (ZMod d) := (ZMod.card d).symm
            _ = (Set.range f).ncard := by
                rw [Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card]
            _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  refine layered_bootstrapTime_lower_bound hconn hδ hΔ hℓ (G := G) ?_ ?_
  · intro u w hu; cases w with
    | inl i =>
      exact ⟨fun h ↦ by change u.1.1 = 0 at h; omega, fun ⟨_, h, _⟩ ↦ absurd h (by simp)⟩
    | inr q => exact ⟨fun h ↦ ⟨q, rfl, h⟩, fun ⟨_, hv', hlay⟩ ↦ Sum.inr.inj hv' ▸ hlay⟩
  · intro j hj1 hj2
    refine ⟨r + ℓ * D - r, (⟨j, hj2⟩, fun _ ↦ 0), .inl ⟨0, hr_pos⟩, le_rfl, ?_, ?_⟩
    · rw [htop]; exact Sum.inr_ne_inl
    · change ¬ j = 0; omega

/-- If `H` is a connected finite graph with `2 ≤ H.minDegree` and `3 ≤ H.maxDegree`, then
`maxBootstrapTime H n` grows at least linearly in `n`, i.e., `n = O(maxBootstrapTime H n)`. -/
theorem isBigO_id_maxBootstrapTime_of_minDegree_two_maxDegree_three
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hδ : 2 ≤ H.minDegree) (hΔ : 3 ≤ H.maxDegree) :
    (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (maxBootstrapTime H n : ℝ) := by
  let d : ℕ := H.minDegree - 1; let r : ℕ := Fintype.card W - 1
  have : NeZero d := ⟨by omega⟩
  let D : ℕ := d ^ r
  have hD_pos : 0 < D := Nat.pos_of_ne_zero (pow_ne_zero r (by omega))
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * D * r : ℝ), Filter.eventually_atTop.mpr ⟨2 * r + 4 * D, fun n hn ↦ ?_⟩⟩
  let ℓ : ℕ := (n - r) / D
  have hℓ : 2 ≤ ℓ := by rw [Nat.le_div_iff_mul_le hD_pos]; omega
  have hn'_le : r + ℓ * D ≤ n := by
    have hdm : ℓ * D ≤ n - r := Nat.div_mul_le_self (n - r) D; omega
  have hcard : Nat.card (Fin r ⊕ (Fin ℓ × (Fin r → ZMod d))) = r + ℓ * D := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hG_le : (cliqueLayeredGraph d r ℓ).bootstrapTime H ≤ maxBootstrapTime H n :=
    (bootstrapTime_le_maxBootstrapTime_of_card hcard _ H).trans
      (maxBootstrapTime_mono_of_two_le_minDegree hδ hn'_le)
  have hlow := (cliqueLayeredGraph_bootstrapTime_lower_bound hconn hδ hΔ hℓ).trans
    (Nat.mul_le_mul_left r hG_le)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast nat_linear_of_div_bound hD_pos hn hlow

private def bipLayeredGraph (d r ℓ : ℕ) :
    SimpleGraph ((Fin r ⊕ Fin r) ⊕ (Fin ℓ × (Fin r → ZMod d))) where
  Adj u v := match u, v with
    | .inl (.inl _), .inl (.inr _) => True
    | .inl (.inr _), .inl (.inl _) => True
    | .inl (.inr _), .inr p => p.1.1 = 0
    | .inr p, .inl (.inr _) => p.1.1 = 0
    | .inr p, .inr q => (layeredGraph d r ℓ).Adj p q
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with (i | i) | p <;> rcases v with (j | j) | q
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases u with (i | i) | p; exacts [h, h, (layeredGraph d r ℓ).loopless.irrefl p h]⟩

private def bipLeftSet (d r ℓ : ℕ) :
    Set ((Fin r ⊕ Fin r) ⊕ (Fin ℓ × (Fin r → ZMod d))) :=
  {u | match u with | .inl (.inl _) => True | .inr p => p.1.1 % 2 = 0 | _ => False}

private def bipRightSet (d r ℓ : ℕ) :
    Set ((Fin r ⊕ Fin r) ⊕ (Fin ℓ × (Fin r → ZMod d))) :=
  {u | match u with | .inl (.inr _) => True | .inr p => p.1.1 % 2 = 1 | _ => False}

private lemma bipLayeredGraph_isBipartiteWith (d r ℓ : ℕ) :
    (bipLayeredGraph d r ℓ).IsBipartiteWith (bipLeftSet d r ℓ) (bipRightSet d r ℓ) where
  disjoint := Set.disjoint_left.mpr fun u huL huR ↦ by
    rcases u with (i | i) | p
    exacts [huR, huL, by change p.1.1 % 2 = 0 at huL; change p.1.1 % 2 = 1 at huR; omega]
  mem_of_adj u v h := by
    rcases u with (i | i) | p <;> rcases v with (j | j) | q
    · exact False.elim h
    · exact .inl ⟨trivial, trivial⟩
    · exact False.elim h
    · exact .inr ⟨trivial, trivial⟩
    · exact False.elim h
    · change q.1.1 = 0 at h; exact .inr ⟨trivial, by change q.1.1 % 2 = 0; omega⟩
    · exact False.elim h
    · change p.1.1 = 0 at h; exact .inl ⟨by change p.1.1 % 2 = 0; omega, trivial⟩
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases Nat.mod_two_eq_zero_or_one p.1.1 with hp | hp
      · exact .inl ⟨hp, by change q.1.1 % 2 = 1; omega⟩
      · exact .inr ⟨hp, by change q.1.1 % 2 = 0; omega⟩
      · exact .inl ⟨hp, by change q.1.1 % 2 = 1; omega⟩
      · exact .inr ⟨hp, by change q.1.1 % 2 = 0; omega⟩

private lemma bipLayeredGraph_bootstrapTime_lower_bound {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (hδ : 2 ≤ H.minDegree)
    (hΔ : 3 ≤ H.maxDegree) (hbipH : H.IsBipartite) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ℓ - 1 ≤ (Fintype.card W - 1) *
      (bipLayeredGraph (H.minDegree - 1) (Fintype.card W - 1) ℓ).bootstrapTime H := by
  classical
  let d : ℕ := H.minDegree - 1; let r : ℕ := Fintype.card W - 1
  have : NeZero d := ⟨by omega⟩
  have hr_pos : 0 < r := by have := card_verts_ge_four_of_three_le_maxDegree hΔ; omega
  have hd_le_r : d ≤ r := by
    obtain ⟨w⟩ := hconn.nonempty
    have := H.minDegree_le_degree w; have := H.degree_lt_card_verts w; omega
  let D : ℕ := d ^ r
  have hD_pos : 0 < D := Nat.pos_of_ne_zero (pow_ne_zero r (by omega))
  let eLeft : Fin r ⊕ Fin r ≃ Fin (2 * r) := finSumFinEquiv.trans (finCongr (two_mul r).symm)
  let eVec : (Fin r → ZMod d) ≃ Fin D := Fintype.equivFinOfCardEq (by simp [ZMod.card, D])
  let eRight : Fin ℓ × (Fin r → ZMod d) ≃ Fin (ℓ * D) :=
    (Equiv.prodCongr (.refl _) eVec).trans finProdFinEquiv
  let v : Fin (2 * r + ℓ * D) ≃ (Fin r ⊕ Fin r) ⊕ (Fin ℓ × (Fin r → ZMod d)) :=
    ((Equiv.sumCongr eLeft eRight).trans finSumFinEquiv).symm
  have heRight_mono : ∀ p q : Fin ℓ × (Fin r → ZMod d), p.1.1 < q.1.1 →
      (eRight p).1 < (eRight q).1 := fun p q hpq ↦ by
    change (eVec p.2).1 + D * p.1.1 < (eVec q.2).1 + D * q.1.1
    have hlt1 := (eVec p.2).2; nlinarith
  have hv_inl_inl : ∀ i : Fin r, (v.symm (.inl (.inl i))).1 = i.1 := fun _ ↦ rfl
  have hv_inl_inr : ∀ i : Fin r, (v.symm (.inl (.inr i))).1 = r + i.1 := fun _ ↦ rfl
  have hv_inr : ∀ p : Fin ℓ × (Fin r → ZMod d), (v.symm (.inr p)).1 = 2 * r + (eRight p).1 :=
    fun _ ↦ rfl
  let G := bipLayeredGraph d r ℓ; let X := bipLeftSet d r ℓ; let Y := bipRightSet d r ℓ
  have hcb_final : (G.bootstrapIter H (2 * r + ℓ * D - 2 * r)).IsCompleteBetween X Y := by
    have hgrow := growing_complete_bipartite_graph (G := G) (H := H) (by omega) hbipH v
      (Nat.le_add_right _ _) (bipLayeredGraph_isBipartiteWith d r ℓ).disjoint ?_ ?_ ?_ ?_
    · exact hgrow.2
    · rintro _ ⟨k, hk, rfl⟩; rw [Set.mem_ofPred_eq] at hk
      rcases hvk : v k with (i | i) | p
      · exact trivial
      · have h1 := congrArg Fin.val (v.symm_apply_apply k); rw [hvk, hv_inl_inr] at h1; omega
      · have h1 := congrArg Fin.val (v.symm_apply_apply k); rw [hvk, hv_inr] at h1; omega
    · rintro _ ⟨k, ⟨hk1, hk2⟩, rfl⟩
      rcases hvk : v k with (i | i) | p
      · have h1 := congrArg Fin.val (v.symm_apply_apply k); rw [hvk, hv_inl_inl] at h1; omega
      · exact trivial
      · have h1 := congrArg Fin.val (v.symm_apply_apply k); rw [hvk, hv_inr] at h1; omega
    · rintro _ ⟨kx, hkx, rfl⟩ _ ⟨ky, ⟨hky1, hky2⟩, rfl⟩; rw [Set.mem_ofPred_eq] at hkx
      rcases hvx : v kx with (ix | ix) | p
      · rcases hvy : v ky with (iy | iy) | q
        · have h1 := congrArg Fin.val (v.symm_apply_apply ky); rw [hvy, hv_inl_inl] at h1; omega
        · exact trivial
        · have h1 := congrArg Fin.val (v.symm_apply_apply ky); rw [hvy, hv_inr] at h1; omega
      · have h1 := congrArg Fin.val (v.symm_apply_apply kx); rw [hvx, hv_inl_inr] at h1; omega
      · have h1 := congrArg Fin.val (v.symm_apply_apply kx); rw [hvx, hv_inr] at h1; omega
    · intro k hk
      rcases hvk : v k with (i | i) | p
      · have h1 := congrArg Fin.val (v.symm_apply_apply k); rw [hvk, hv_inl_inl] at h1; omega
      · have h1 := congrArg Fin.val (v.symm_apply_apply k); rw [hvk, hv_inl_inr] at h1; omega
      · rcases Nat.eq_zero_or_pos p.1.1 with hp0 | hp_pos
        · refine .inl ⟨by change p.1.1 % 2 = 0; omega, ?_⟩
          let f : Fin r → Fin (2 * r + ℓ * D) := fun i ↦ v.symm (.inl (.inr i))
          have hfinj : Function.Injective f :=
            v.symm.injective.comp (Sum.inl_injective.comp Sum.inr_injective)
          have hsub : Set.range f ⊆
              {j : Fin (2 * r + ℓ * D) | j.1 < k.1 ∧ v j ∈ Y ∧ G.Adj (v j) (.inr p)} := by
            rintro _ ⟨i, rfl⟩
            refine ⟨by dsimp only [f]; rw [hv_inl_inr]; omega,
              by dsimp only [f]; rw [v.apply_symm_apply]; exact trivial,
              by dsimp only [f]; rw [v.apply_symm_apply]; exact hp0⟩
          calc d ≤ r := hd_le_r
            _ = (Set.range f).ncard := by
                rw [Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]
            _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
        · obtain ⟨g, hginj, hgspec⟩ := exists_prev_layer_inj hr_pos eRight heRight_mono hp_pos
          let f : ZMod d → Fin (2 * r + ℓ * D) := fun c ↦ v.symm (.inr (g c))
          have hfinj : Function.Injective f :=
            v.symm.injective.comp (Sum.inr_injective.comp hginj)
          have hkval : k.1 = 2 * r + (eRight p).1 := by
            have h1 := congrArg Fin.val (v.symm_apply_apply k)
            rw [hvk, hv_inr] at h1; exact h1.symm
          have hlt_all : ∀ c : ZMod d, (f c).1 < k.1 := fun c ↦ by
            dsimp only [f]; rw [hv_inr, hkval]; exact Nat.add_lt_add_left (hgspec c).2.1 (2 * r)
          have hadj_all : ∀ c : ZMod d, G.Adj (v (f c)) (.inr p) := fun c ↦ by
            dsimp only [f]; rw [v.apply_symm_apply]; exact (hgspec c).2.2
          rcases Nat.mod_two_eq_zero_or_one p.1.1 with hp_even | hp_odd
          · refine .inl ⟨hp_even, ?_⟩
            have hsub : Set.range f ⊆
                {j : Fin (2 * r + ℓ * D) | j.1 < k.1 ∧ v j ∈ Y ∧ G.Adj (v j) (.inr p)} := by
              rintro _ ⟨c, rfl⟩
              refine ⟨hlt_all c, ?_, hadj_all c⟩
              dsimp only [f]; rw [v.apply_symm_apply]
              change (g c).1.1 % 2 = 1; have := (hgspec c).1; omega
            calc d = Fintype.card (ZMod d) := (ZMod.card d).symm
              _ = (Set.range f).ncard := by
                  rw [Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card]
              _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
          · refine .inr ⟨hp_odd, ?_⟩
            have hsub : Set.range f ⊆
                {j : Fin (2 * r + ℓ * D) | j.1 < k.1 ∧ v j ∈ X ∧ G.Adj (v j) (.inr p)} := by
              rintro _ ⟨c, rfl⟩
              refine ⟨hlt_all c, ?_, hadj_all c⟩
              dsimp only [f]; rw [v.apply_symm_apply]
              change (g c).1.1 % 2 = 0; have := (hgspec c).1; omega
            calc d = Fintype.card (ZMod d) := (ZMod.card d).symm
              _ = (Set.range f).ncard := by
                  rw [Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card]
              _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  refine layered_bootstrapTime_lower_bound hconn hδ hΔ hℓ (G := G) ?_ ?_
  · intro u w hu; rcases w with (i | i) | q
    · exact ⟨fun h ↦ False.elim h, fun ⟨_, h, _⟩ ↦ absurd h (by simp)⟩
    · exact ⟨fun h ↦ by change u.1.1 = 0 at h; omega, fun ⟨_, h, _⟩ ↦ absurd h (by simp)⟩
    · exact ⟨fun h ↦ ⟨q, rfl, h⟩, fun ⟨_, hv', hlay⟩ ↦ Sum.inr.inj hv' ▸ hlay⟩
  · intro j hj1 hj2
    rcases Nat.mod_two_eq_zero_or_one j with hj_even | hj_odd
    · refine ⟨2 * r + ℓ * D - 2 * r, (⟨j, hj2⟩, fun _ ↦ 0), .inl (.inr ⟨0, hr_pos⟩), le_rfl, ?_, ?_⟩
      · exact hcb_final (v₁ := .inr (⟨j, hj2⟩, fun _ ↦ 0)) (v₂ := .inl (.inr ⟨0, hr_pos⟩))
          hj_even trivial
      · change ¬ j = 0; omega
    · refine ⟨2 * r + ℓ * D - 2 * r, (⟨j, hj2⟩, fun _ ↦ 0), .inl (.inl ⟨0, hr_pos⟩), le_rfl, ?_, ?_⟩
      · exact (hcb_final (v₁ := .inl (.inl ⟨0, hr_pos⟩)) (v₂ := .inr (⟨j, hj2⟩, fun _ ↦ 0))
          trivial hj_odd).symm
      · exact fun h ↦ False.elim h

/-- If `H` is a connected finite bipartite graph with `2 ≤ H.minDegree` and `3 ≤ H.maxDegree`,
then there exists a positive constant `c > 0` such that for all sufficiently large `n`, there is a
bipartite `n`-vertex starting graph `G` with `c * n ≤ G.bootstrapTime H`. -/
theorem exists_isBipartite_linear_bootstrapTime
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hδ : 2 ≤ H.minDegree) (hΔ : 3 ≤ H.maxDegree)
    (hbip : H.IsBipartite) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ c * (n : ℝ) ≤ (G.bootstrapTime H : ℝ) := by
  let d : ℕ := H.minDegree - 1; let r : ℕ := Fintype.card W - 1
  have : NeZero d := ⟨by omega⟩
  have hr_pos : 0 < r := by have := card_verts_ge_four_of_three_le_maxDegree hΔ; omega
  let D : ℕ := d ^ r
  have hD_pos : 0 < D := Nat.pos_of_ne_zero (pow_ne_zero r (by omega))
  have hden_pos : (0 : ℝ) < (2 * D * r : ℝ) := by positivity
  refine ⟨1 / (2 * D * r : ℝ), one_div_pos.mpr hden_pos,
    Filter.eventually_atTop.mpr ⟨4 * r + 4 * D, fun n hn ↦ ?_⟩⟩
  let ℓ : ℕ := (n - 2 * r) / D
  have hℓ : 2 ≤ ℓ := by rw [Nat.le_div_iff_mul_le hD_pos]; omega
  let n' : ℕ := 2 * r + ℓ * D
  have hn'_le : n' ≤ n := by
    have hdm : ℓ * D ≤ n - 2 * r := Nat.div_mul_le_self (n - 2 * r) D; omega
  let G₀ := bipLayeredGraph d r ℓ
  let Gpad := G₀ ⊕g (⊥ : SimpleGraph (Fin (n - n')))
  have hcard : Fintype.card
      (((Fin r ⊕ Fin r) ⊕ (Fin ℓ × (Fin r → ZMod d))) ⊕ Fin (n - n')) = n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    have h2r : r + r = 2 * r := (two_mul r).symm
    change r + r + ℓ * D + (n - n') = n; omega
  let e : (((Fin r ⊕ Fin r) ⊕ (Fin ℓ × (Fin r → ZMod d))) ⊕ Fin (n - n')) ≃ Fin n :=
    Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin n) := Gpad.comap e.symm
  let iso : Gpad ≃g G := ⟨e, by simp [G]⟩
  have hGpad_bip : Gpad.IsBipartite := by
    obtain ⟨c⟩ := (bipLayeredGraph_isBipartiteWith d r ℓ).isBipartite
    refine ⟨Coloring.mk (Sum.elim c (fun _ ↦ 0)) fun {u v} huv ↦ ?_⟩
    cases u with
    | inl u' => cases v with
      | inl v' => exact c.valid (sum_adj_inl.mp huv)
      | inr v' => rw [sum_adj] at huv; simp at huv
    | inr u' => cases v with
      | inl v' => rw [sum_adj] at huv; simp at huv
      | inr v' => rw [sum_adj] at huv; simp at huv
  have hG_bip : G.IsBipartite := by obtain ⟨c⟩ := hGpad_bip; exact ⟨c.comp iso.symm.toHom⟩
  have hG_time : G.bootstrapTime H = G₀.bootstrapTime H := by
    rw [← Iso.bootstrapTime_eq iso H, bootstrapTime_sum_bot hδ G₀ (Fin (n - n'))]
  have hnat : n ≤ 2 * D * r * G.bootstrapTime H := by
    rw [hG_time]
    exact nat_linear_of_div_bound hD_pos (by omega)
      (bipLayeredGraph_bootstrapTime_lower_bound hconn hδ hΔ hbip hℓ)
  refine ⟨G, hG_bip, ?_⟩
  rw [one_div, inv_mul_le_iff₀ hden_pos]
  exact_mod_cast hnat

end MainTheorems

end SimpleGraph
