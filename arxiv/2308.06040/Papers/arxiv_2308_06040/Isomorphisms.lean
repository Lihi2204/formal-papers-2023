module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Chauhan, A. Satyanarayana Reddy,
   "Algebraic connectivity of Kronecker products of line graphs", arXiv:2308.06040,
   https://arxiv.org/abs/2308.06040, DOI: https://doi.org/10.1142/S1793830923500751. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.GeneralizedComplete
public import Papers.arxiv_2308_06040.Defs

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Structural Isomorphisms, Connectedness, and Line-Graph Cut Vertices

This module establishes tree and connectedness properties for the graph families in `Defs.lean`,
canonical line-graph isomorphisms, and bipartiteness/cut-vertex characterizations for line graphs
of trees under standard Lean axioms.

## Main results

- **Tree and connectedness proofs**: `isTree_doubleStarPathGraph`, `isTree_diameterFourTree`,
  and `connected_extendedWindmillGraph`.
- **Canonical line-graph and family isomorphisms**:
  `lineGraph_starGraph_iso_top` ($L(K_{1,r}) \simeq K_r$),
  `lineGraph_pathGraph_iso_pathGraph` ($L(P_{n+1}) \simeq P_n$),
  `doubleStarPathGraphOneIsoDoubleStar` ($T(1,s,t) \simeq \mathrm{doubleStar}\;s\;t$),
  `lineGraphDoubleStarCutVertex` (unique universal cut vertex of $L(T(1,s,t))$),
  `lineGraphDoubleStarEquiv` and `lineGraphDoubleStarEquiv_symm_adj_iff`
  ($L(T(k,s,t))$ as $T(k-1,s,t)$ with pendant cliques $K_s$ and $K_t$), and
  `lineGraph_diameterFourTree_const_iso_extendedWindmill`
  ($L(T(n,\eta;\mu-1,\dots,\mu-1)) \simeq W'(\eta,\mu)$).
- **Bipartiteness and cut-vertex structure**: `isBipartite_of_isTree`,
  `isBipartite_top_iff_card_le_two`, `isBipartite_lineGraph_iff_degree_le_two`, and
  `exists_isCutVertex_lineGraph_of_not_isStarGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2308_06040

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Private Bridge, Path, and Cut-Vertex Helpers -/

section Helpers

private lemma isBridge_of_cut {V : Type*} {G : SimpleGraph V} {u v : V} (S : Set V)
    (hu : u ∈ S) (hv : v ∉ S)
    (hcut : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → s(a, b) = s(u, v)) :
    G.IsBridge s(u, v) := by
  refine isBridge_iff.mpr fun ⟨w⟩ ↦ ?_
  obtain ⟨d, -, hd₁, hd₂⟩ := w.exists_boundary_dart S hu hv
  obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp d.adj
  exact hne (hcut _ _ hadj hd₁ hd₂)

private lemma isBridge_of_forall_adj_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (huniq : ∀ w : V, G.Adj v w → w = u) : G.IsBridge s(u, v) := by
  refine isBridge_iff.mpr fun ⟨w⟩ ↦ ?_
  have hnil : ∀ {x : V} (q : (G.deleteEdges {s(u, v)}).Walk v x), x = v := by
    intro x q
    cases q with
    | nil => rfl
    | cons hadj' _ =>
      obtain ⟨hvw, hne⟩ := deleteEdges_adj.mp hadj'
      exact (hne (by rw [huniq _ hvw, Sym2.eq_swap]; exact Set.mem_singleton _)).elim
  exact hadj.ne (hnil w.reverse)

private lemma eq_of_isUniversal_of_isCutVertex {V : Type*} {G : SimpleGraph V} {u v : V}
    (hu : G.IsUniversal u) (hv : G.IsCutVertex v) : v = u := by
  by_contra hvu
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨x, y, hxv, hyv, -, hall⟩ := hv
  rcases eq_or_ne x y with rfl | hxy
  · have hmem := hall .nil; simp [hxv.symm] at hmem
  · rcases eq_or_ne x u with rfl | hxu
    · have hmem := hall (hu hxy).toWalk; simp [hvu, hyv.symm] at hmem
    · rcases eq_or_ne y u with rfl | hyu
      · have hmem := hall (hu (Ne.symm hxu)).symm.toWalk; simp [hxv.symm, hvu] at hmem
      · have hmem := hall (.cons (hu (Ne.symm hxu)).symm (.cons (hu (Ne.symm hyu)) .nil))
        simp [hxv.symm, hvu, hyv.symm] at hmem

private lemma path_getVert_ne {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (hij : i ≠ j) :
    p.getVert i ≠ p.getVert j := by
  intro heq
  rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at heq
  exact hij (hp.support_nodup.getElem_inj_iff.mp heq)

end Helpers

/-! ### 2. Tree and Connectedness Proofs for Paper Graph Families -/

section TreeAndConnectedness

/-- The double-star path tree `doubleStarPathGraph k s t` (`T(k, s, t)`) is a tree for all
`k s t : ℕ`. -/
theorem isTree_doubleStarPathGraph (k s t : ℕ) : (doubleStarPathGraph k s t).IsTree := by
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have hpath : ∀ i j : Fin (k + 1), (doubleStarPathGraph k s t).Reachable (.inl i) (.inl j) :=
      fun i j ↦ ((connected_pathGraph_add_one k i j).some.map ⟨Sum.inl, fun h ↦ h⟩).reachable
    have h0 : ∀ w : Fin (k + 1) ⊕ Fin s ⊕ Fin t,
        (doubleStarPathGraph k s t).Reachable (.inl 0) w := by
      rintro (i | a | b)
      · exact hpath 0 i
      · exact (doubleStarPathGraph_adj_inl_inr_inl.mpr rfl).reachable
      · exact (hpath 0 (Fin.last k)).trans (doubleStarPathGraph_adj_inl_inr_inr.mpr rfl).reachable
    exact (h0 u).symm.trans (h0 v)
  · rw [isAcyclic_iff_forall_adj_isBridge]
    have hleafL : ∀ a : Fin s, (doubleStarPathGraph k s t).IsBridge s(.inl 0, .inr (.inl a)) :=
      fun a ↦ by
        refine isBridge_of_forall_adj_eq (by simp) ?_
        rintro (y | _ | _) hy <;> simp_all
    have hleafR : ∀ b : Fin t,
        (doubleStarPathGraph k s t).IsBridge s(.inl (Fin.last k), .inr (.inr b)) :=
      fun b ↦ by
        refine isBridge_of_forall_adj_eq (by simp) ?_
        rintro (y | _ | _) hy <;> simp_all
    rintro (i | a | b) (j | c | d) hadj
    · wlog hij : i.1 + 1 = j.1
      · rw [Sym2.eq_swap]
        exact this k s t hleafL hleafR j i hadj.symm ((pathGraph_adj.mp hadj).resolve_left hij)
      let S : Set (Fin (k + 1) ⊕ Fin s ⊕ Fin t) :=
        {w | match w with | .inl x => x.1 ≤ i.1 | .inr (.inl _) => True | .inr (.inr _) => False}
      refine isBridge_of_cut S (by simp [S]) (by simp [S]; omega) ?_
      rintro (x | a' | b') (y | c' | d') hxy hx hy <;>
        simp only [Set.mem_ofPred_eq, S] at hx hy
      · have hxy' : x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 := pathGraph_adj.mp hxy
        rw [Fin.ext (by omega : x.1 = i.1), Fin.ext (by omega : y.1 = j.1)]
      · exact (hy trivial).elim
      · have hxk : x = Fin.last k := hxy; rw [hxk, Fin.val_last] at hx; omega
      · have hy0 : y = 0 := hxy; simp [hy0] at hy
      · simp at hxy
      · simp at hxy
    · obtain rfl : i = 0 := hadj; exact hleafL c
    · obtain rfl : i = Fin.last k := hadj; exact hleafR d
    · obtain rfl : j = 0 := hadj; rw [Sym2.eq_swap]; exact hleafL a
    · simp at hadj
    · simp at hadj
    · obtain rfl : j = Fin.last k := hadj; rw [Sym2.eq_swap]; exact hleafR b
    · simp at hadj
    · simp at hadj

/-- The diameter-at-most-four tree `diameterFourTree k x` is a tree for every `k : ℕ` and
`x : Fin k → ℕ`. -/
theorem isTree_diameterFourTree (k : ℕ) (x : Fin k → ℕ) : (diameterFourTree k x).IsTree := by
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have h0 : ∀ w : Unit ⊕ Fin k ⊕ (Σ i : Fin k, Fin (x i)),
        (diameterFourTree k x).Reachable (.inl ()) w := by
      rintro (_ | i | p)
      · exact .refl _
      · exact (diameterFourTree_adj_inl_inr_inl (x := x)).reachable
      · exact (diameterFourTree_adj_inl_inr_inl (x := x) (i := p.1)).reachable.trans
          (diameterFourTree_adj_inr_inl_inr_inr.mpr rfl).reachable
    exact (h0 u).symm.trans (h0 v)
  · have hroot : ∀ j : Fin k, (diameterFourTree k x).IsBridge s(.inr (.inl j), .inl ()) := by
      intro j
      let S : Set (Unit ⊕ Fin k ⊕ (Σ i : Fin k, Fin (x i))) :=
        {w | match w with | .inr (.inl l) => l = j | .inr (.inr r) => r.1 = j | _ => False}
      refine isBridge_of_cut S (by simp [S]) (by simp [S]) ?_
      rintro (⟨⟩ | a | r) (⟨⟩ | b | s) hxy hx hy <;> simp_all [S]
    have hleaf : ∀ p : Σ i : Fin k, Fin (x i),
        (diameterFourTree k x).IsBridge s(.inr (.inl p.1), .inr (.inr p)) := fun p ↦ by
      refine isBridge_of_forall_adj_eq (by simp) ?_
      rintro (_ | l | s) hy <;> simp_all
    rw [isAcyclic_iff_forall_adj_isBridge]
    rintro (_ | i | p) (_ | j | q) hadj
    · exact (diameterFourTree_adj_inl_inl hadj).elim
    · rw [Sym2.eq_swap]; exact hroot j
    · simp at hadj
    · exact hroot i
    · simp at hadj
    · obtain rfl : i = q.1 := hadj; exact hleaf q
    · simp at hadj
    · obtain rfl : p.1 = j := hadj; rw [Sym2.eq_swap]; exact hleaf p
    · simp at hadj

/-- The extended windmill graph `extendedWindmillGraph η μ` is connected whenever `1 ≤ η` and
`1 ≤ μ`. -/
theorem connected_extendedWindmillGraph {η μ : ℕ} (hη : 1 ≤ η) (hμ : 1 ≤ μ) :
    (extendedWindmillGraph η μ).Connected := by
  have : Nonempty (Fin η × Fin μ) := ⟨(⟨0, hη⟩, ⟨0, hμ⟩)⟩
  refine ⟨fun x y ↦ ?_⟩
  let z₀ : Fin η × Fin μ := (⟨0, hη⟩, ⟨0, hμ⟩)
  have hreach : ∀ a : Fin η × Fin μ, (extendedWindmillGraph η μ).Reachable z₀ a := fun a ↦ by
    have h1 : (extendedWindmillGraph η μ).Reachable z₀ (a.1, ⟨0, hμ⟩) := by
      by_cases ha : a.1 = z₀.1
      · exact (Prod.ext ha.symm rfl : z₀ = (a.1, ⟨0, hμ⟩)) ▸ .rfl
      · exact Adj.reachable (extendedWindmillGraph_adj.mpr (Or.inr ⟨Ne.symm ha, rfl, rfl⟩))
    have h2 : (extendedWindmillGraph η μ).Reachable (a.1, ⟨0, hμ⟩) a := by
      by_cases ha : a.2.1 = 0
      · exact (Prod.ext rfl (Fin.ext ha.symm) : (a.1, (⟨0, hμ⟩ : Fin μ)) = a) ▸ .rfl
      · exact Adj.reachable (extendedWindmillGraph_adj.mpr
          (Or.inl ⟨rfl, fun h ↦ ha (by simpa using (congrArg Fin.val h).symm)⟩))
    exact h1.trans h2
  exact (hreach x).symm.trans (hreach y)

end TreeAndConnectedness

/-! ### 3. Canonical Line-Graph Isomorphisms and Equivalences -/

section LineGraphIsomorphisms

/-- The line graph of a star graph `starGraph c` is isomorphic to the complete graph on
`{x : α // x ≠ c}`. -/
def lineGraph_starGraph_iso_top {α : Type*} [DecidableEq α] (c : α) :
    (starGraph c).lineGraph ≃g (⊤ : SimpleGraph {x : α // x ≠ c}) :=
  let toOpt : α → α → Option α := fun u v ↦
    if u = c then some v else if v = c then some u else none
  let toFun : (starGraph c).edgeSet → {x : α // x ≠ c} := fun e ↦
    ⟨(Sym2.lift ⟨toOpt, fun u v ↦ by
      by_cases hu : u = c <;> by_cases hv : v = c <;> simp [toOpt, hu, hv]⟩ e.1).get (by
      rcases e with ⟨⟨u, v⟩, huv⟩; rw [mem_edgeSet, starGraph_adj] at huv
      rcases huv.2 with rfl | rfl
      · simp [toOpt]
      · simp [toOpt, huv.1]), by
      rcases e with ⟨⟨u, v⟩, huv⟩; rw [mem_edgeSet, starGraph_adj] at huv
      dsimp only; simp only [Sym2.lift_mk]
      rcases huv.2 with rfl | rfl
      · simp [toOpt, huv.1.symm]
      · simp [toOpt, huv.1]⟩
  let invFun : {x : α // x ≠ c} → (starGraph c).edgeSet := fun x ↦
    ⟨s(c, x.1), starGraph_adj.mpr ⟨x.2.symm, Or.inl rfl⟩⟩
  have left_inv : Function.LeftInverse invFun toFun := fun e ↦ by
    rcases e with ⟨⟨u, v⟩, huv⟩; rw [mem_edgeSet, starGraph_adj] at huv
    apply Subtype.ext; dsimp only [toFun, invFun]; simp only [Sym2.lift_mk]
    rcases huv.2 with rfl | rfl
    · simp [toOpt]
    · simp [toOpt, huv.1]
  { toFun := toFun
    invFun := invFun
    left_inv := left_inv
    right_inv := fun x ↦ Subtype.ext (by simp [toFun, invFun, toOpt])
    map_rel_iff' := fun {e₁ e₂} ↦ by
      change (⊤ : SimpleGraph {x : α // x ≠ c}).Adj (toFun e₁) (toFun e₂) ↔ _
      rw [top_adj, lineGraph_adj_iff_exists, (Function.LeftInverse.injective left_inv).ne_iff]
      refine (and_iff_left ?_).symm
      have hmem : ∀ e : (starGraph c).edgeSet, c ∈ e.1 := fun e ↦ by
        rcases e with ⟨⟨u, v⟩, huv⟩
        rw [mem_edgeSet, starGraph_adj] at huv; rcases huv.2 with rfl | rfl <;> simp
      exact ⟨c, hmem e₁, hmem e₂⟩ }

@[simp]
theorem lineGraph_starGraph_iso_top_symm_apply {α : Type*} [DecidableEq α] (c : α)
    (x : {x : α // x ≠ c}) :
    ((lineGraph_starGraph_iso_top c).symm x).1 = s(c, x.1) :=
  rfl

/-- The line graph of `pathGraph (n + 1)` is isomorphic to `pathGraph n`. -/
def lineGraph_pathGraph_iso_pathGraph (n : ℕ) : (pathGraph (n + 1)).lineGraph ≃g pathGraph n :=
  let toFun : (pathGraph (n + 1)).edgeSet → Fin n := fun e ↦
    ⟨Sym2.lift ⟨fun u v : Fin (n + 1) ↦ min u.1 v.1, fun _ _ ↦ min_comm _ _⟩ e.1, by
      rcases e with ⟨⟨u, v⟩, huv⟩; rw [mem_edgeSet, pathGraph_adj] at huv
      dsimp only; simp only [Sym2.lift_mk]; omega⟩
  let invFun : Fin n → (pathGraph (n + 1)).edgeSet := fun i ↦
    ⟨s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩), by simp [pathGraph_adj]⟩
  have left_inv : Function.LeftInverse invFun toFun := fun e ↦ by
    rcases e with ⟨⟨u, v⟩, huv⟩; rw [mem_edgeSet, pathGraph_adj] at huv
    apply Subtype.ext; dsimp only [toFun, invFun]; simp only [Sym2.lift_mk]
    rcases huv with h | h
    · simp only [Nat.min_eq_left (by omega : u.1 ≤ v.1)]
      exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext h⟩)
    · simp only [Nat.min_eq_right (by omega : v.1 ≤ u.1)]
      exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext h⟩)
  have hinv_adj : ∀ i j : Fin n,
      (pathGraph n).Adj i j ↔ (pathGraph (n + 1)).lineGraph.Adj (invFun i) (invFun j) := by
    intro i j
    rw [pathGraph_adj, lineGraph_adj_iff_exists]
    constructor
    · rintro (hij | hji)
      · refine ⟨fun h ↦ ?_, ⟨i.1 + 1, by omega⟩, by simp [invFun],
          by simp [invFun, Sym2.mem_iff, Fin.ext_iff, hij]⟩
        have hmem : (⟨i.1, by omega⟩ : Fin (n + 1)) ∈ (invFun j).1 := by
          rw [← congrArg Subtype.val h]; simp [invFun]
        simp only [invFun, Sym2.mem_iff, Fin.mk.injEq] at hmem; omega
      · refine ⟨fun h ↦ ?_, ⟨j.1 + 1, by omega⟩,
          by simp [invFun, Sym2.mem_iff, Fin.ext_iff, hji], by simp [invFun]⟩
        have hmem : (⟨j.1, by omega⟩ : Fin (n + 1)) ∈ (invFun i).1 := by
          rw [congrArg Subtype.val h]; simp [invFun]
        simp only [invFun, Sym2.mem_iff, Fin.mk.injEq] at hmem; omega
    · rintro ⟨hne, w, hw₁, hw₂⟩
      have hne' : i.1 ≠ j.1 := fun heq ↦ hne (Subtype.ext (by simp [invFun, heq]))
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h <;>
        simp only [Fin.mk.injEq] at h
      · exact (hne' h).elim
      · exact Or.inr h.symm
      · exact Or.inl h
      · exact (hne' (by omega)).elim
  { toFun := toFun
    invFun := invFun
    left_inv := left_inv
    right_inv := fun i ↦ Fin.ext (by simp [toFun, invFun])
    map_rel_iff' := fun {e₁ e₂} ↦ by
      change (pathGraph n).Adj (toFun e₁) (toFun e₂) ↔ _
      rw [hinv_adj (toFun e₁) (toFun e₂), left_inv e₁, left_inv e₂] }

@[simp]
theorem lineGraph_pathGraph_iso_pathGraph_symm_apply (n : ℕ) (i : Fin n) :
    ((lineGraph_pathGraph_iso_pathGraph n).symm i).1 = s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩) :=
  rfl

/-- Canonical isomorphism between `doubleStarPathGraph 1 s t` and `SimpleGraph.doubleStar s t`. -/
def doubleStarPathGraphOneIsoDoubleStar (s t : ℕ) :
    doubleStarPathGraph 1 s t ≃g SimpleGraph.doubleStar s t where
  toFun
    | .inl 0 => .inl none
    | .inl 1 => .inr none
    | .inr (.inl a) => .inl (some a)
    | .inr (.inr b) => .inr (some b)
  invFun
    | .inl none => .inl 0
    | .inl (some a) => .inr (.inl a)
    | .inr none => .inl 1
    | .inr (some b) => .inr (.inr b)
  left_inv := by
    rintro (i | a | b)
    · fin_cases i <;> rfl
    · rfl
    · rfl
  right_inv := by
    rintro ((_ | a) | (_ | b)) <;> rfl
  map_rel_iff' {u v} := by
    rcases u with i | a | b <;> rcases v with j | c | d
    · fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]
    · fin_cases i <;> simp
    · fin_cases i <;> simp
    · fin_cases j <;> simp
    · simp
    · simp
    · fin_cases j <;> simp
    · simp
    · simp

/-- The central spine edge `s(.inl 0, .inl 1)` of the double star `doubleStarPathGraph 1 s t`. -/
def doubleStarSpineEdge (s t : ℕ) : (doubleStarPathGraph 1 s t).edgeSet :=
  ⟨s(.inl 0, .inl 1), by simp [pathGraph_adj]⟩

@[simp]
theorem doubleStarSpineEdge_val (s t : ℕ) :
    (doubleStarSpineEdge s t).1 = s(.inl 0, .inl 1) :=
  rfl

/-- The spine edge `doubleStarSpineEdge s t` is universal in `(doubleStarPathGraph 1 s t).lineGraph`
for all `s t : ℕ`. -/
theorem isUniversal_doubleStarSpineEdge (s t : ℕ) :
    (doubleStarPathGraph 1 s t).lineGraph.IsUniversal (doubleStarSpineEdge s t) := by
  intro e hne
  refine lineGraph_adj_iff_exists.mpr ⟨hne, ?_⟩
  rcases e with ⟨⟨u, v⟩, huv⟩
  rcases u with i | a | b <;> rcases v with j | c | d
  · have hi := i.isLt; have hj := j.isLt
    rcases pathGraph_adj.mp huv with h | h
    · have hi0 : i = 0 := Fin.ext (show i.1 = 0 by omega)
      exact ⟨.inl 0, by simp, by simp [hi0]⟩
    · have hj0 : j = 0 := Fin.ext (show j.1 = 0 by omega)
      exact ⟨.inl 0, by simp, by simp [hj0]⟩
  · exact ⟨.inl 0, by simp, by simp [show i = 0 from huv]⟩
  · exact ⟨.inl 1, by simp, by simp [show i = Fin.last 1 from huv]⟩
  · exact ⟨.inl 0, by simp, by simp [show j = 0 from huv]⟩
  · simp at huv
  · simp at huv
  · exact ⟨.inl 1, by simp, by simp [show j = Fin.last 1 from huv]⟩
  · simp at huv
  · simp at huv

/-- When `1 ≤ s` and `1 ≤ t`, `doubleStarSpineEdge s t` is a cut vertex of
`(doubleStarPathGraph 1 s t).lineGraph`. -/
theorem isCutVertex_doubleStarSpineEdge {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (doubleStarPathGraph 1 s t).lineGraph.IsCutVertex (doubleStarSpineEdge s t) := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  let e₀ := doubleStarSpineEdge s t
  let e₁ : (doubleStarPathGraph 1 s t).edgeSet := ⟨s(.inl 0, .inr (.inl ⟨0, hs⟩)), by simp⟩
  let e₂ : (doubleStarPathGraph 1 s t).edgeSet := ⟨s(.inl 1, .inr (.inr ⟨0, ht⟩)), by simp⟩
  have h10 : e₁ ≠ e₀ := fun h ↦ by
    have := congrArg (fun x ↦ (Sum.inr (.inl ⟨0, hs⟩) : Fin 2 ⊕ Fin s ⊕ Fin t) ∈ x.1) h
    simp [e₁, e₀] at this
  have h20 : e₂ ≠ e₀ := fun h ↦ by
    have := congrArg (fun x ↦ (Sum.inr (.inr ⟨0, ht⟩) : Fin 2 ⊕ Fin s ⊕ Fin t) ∈ x.1) h
    simp [e₂, e₀] at this
  have hreach : (doubleStarPathGraph 1 s t).lineGraph.Reachable e₁ e₂ :=
    ((isUniversal_doubleStarSpineEdge s t h10.symm).symm.reachable).trans
      (isUniversal_doubleStarSpineEdge s t h20.symm).reachable
  refine ⟨e₁, e₂, h10, h20, hreach, fun p ↦ ?_⟩
  by_contra he₀
  have hside : ∀ {f g : (doubleStarPathGraph 1 s t).edgeSet},
      (doubleStarPathGraph 1 s t).lineGraph.Adj f g →
      f ≠ e₀ → (Sum.inl 0 ∈ f.1 → Sum.inl 0 ∈ g.1) := by
    intro f g hfg hf0 hfL
    obtain ⟨-, x, hxf, hxg⟩ := lineGraph_adj_iff_exists.mp hfg
    rcases x with i | a | b
    · fin_cases i
      · exact hxg
      · exact absurd (Subtype.ext ((Sym2.mem_and_mem_iff (by simp)).mp ⟨hfL, hxf⟩)) hf0
    · rcases g with ⟨⟨u, v⟩, huv⟩; rw [mem_edgeSet] at huv
      rcases u with j | c | d <;> rcases v with k | c' | d' <;> simp_all
    · exfalso
      have hf_eq := (Sym2.mem_and_mem_iff (by simp)).mp ⟨hfL, hxf⟩
      have hadj := f.2; rw [hf_eq, mem_edgeSet] at hadj
      exact absurd (doubleStarPathGraph_adj_inl_inr_inr.mp hadj) (by decide)
  have hwalk : ∀ {f g : (doubleStarPathGraph 1 s t).edgeSet}
      (q : (doubleStarPathGraph 1 s t).lineGraph.Walk f g),
      g = e₂ → e₀ ∉ q.support → Sum.inl 0 ∈ f.1 → Sum.inl 0 ∈ e₂.1 := by
    intro f g q
    induction q with
    | nil => rintro rfl _ hfL; exact hfL
    | @cons f g h hfg q' ih =>
      intro hg hq hfL
      exact ih hg (fun h' ↦ hq (List.mem_cons_of_mem _ h'))
        (hside hfg (fun h' ↦ hq (h' ▸ Walk.start_mem_support _)) hfL)
  have hmem := hwalk p rfl he₀ (by simp [e₁])
  simp [e₂] at hmem

/-- The spine edge `doubleStarSpineEdge s t` is universal, a cut vertex, and the unique cut vertex
of `(doubleStarPathGraph 1 s t).lineGraph` whenever `1 ≤ s` and `1 ≤ t`. -/
theorem lineGraphDoubleStarCutVertex {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (doubleStarPathGraph 1 s t).lineGraph.IsUniversal (doubleStarSpineEdge s t) ∧
      (doubleStarPathGraph 1 s t).lineGraph.IsCutVertex (doubleStarSpineEdge s t) ∧
      ∀ e : (doubleStarPathGraph 1 s t).edgeSet,
        (doubleStarPathGraph 1 s t).lineGraph.IsCutVertex e → e = doubleStarSpineEdge s t :=
  ⟨isUniversal_doubleStarSpineEdge s t, isCutVertex_doubleStarSpineEdge hs ht,
    fun _ he ↦ eq_of_isUniversal_of_isCutVertex (isUniversal_doubleStarSpineEdge s t) he⟩

/-- The spine edge is the unique cut vertex of `(doubleStarPathGraph 1 s t).lineGraph` when
`1 ≤ s` and `1 ≤ t`. -/
theorem existsUnique_isCutVertex_lineGraph_doubleStar {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃! e : (doubleStarPathGraph 1 s t).edgeSet,
      (doubleStarPathGraph 1 s t).lineGraph.IsCutVertex e ∧
        (doubleStarPathGraph 1 s t).lineGraph.IsUniversal e := by
  refine ⟨doubleStarSpineEdge s t,
    ⟨isCutVertex_doubleStarSpineEdge hs ht, isUniversal_doubleStarSpineEdge s t⟩, ?_⟩
  rintro e ⟨he, -⟩
  exact (lineGraphDoubleStarCutVertex hs ht).2.2 e he

/-- Canonical vertex equivalence between `(doubleStarPathGraph k s t).edgeSet` and the vertex
type `Fin ((k - 1) + 1) ⊕ Fin s ⊕ Fin t` of `doubleStarPathGraph (k - 1) s t` for `2 ≤ k`. -/
def lineGraphDoubleStarEquiv (k s t : ℕ) (hk : 2 ≤ k) :
    (doubleStarPathGraph k s t).edgeSet ≃ (Fin ((k - 1) + 1) ⊕ Fin s ⊕ Fin t) where
  toFun e :=
    let toAux : Fin (k + 1) ⊕ Fin s ⊕ Fin t → Fin (k + 1) ⊕ Fin s ⊕ Fin t →
        Fin ((k - 1) + 1) ⊕ Fin s ⊕ Fin t
      | .inl i, .inl j =>
        if h : min i.1 j.1 < (k - 1) + 1 then .inl ⟨min i.1 j.1, h⟩ else .inl 0
      | .inl _, .inr (.inl a) => .inr (.inl a)
      | .inr (.inl a), .inl _ => .inr (.inl a)
      | .inl _, .inr (.inr b) => .inr (.inr b)
      | .inr (.inr b), .inl _ => .inr (.inr b)
      | .inr _, .inr _ => .inl 0
    Sym2.lift ⟨toAux, by
      rintro (i | a | b) (j | c | d)
      · dsimp only [toAux]; simp only [min_comm]
      all_goals rfl⟩ e.1
  invFun x := match x with
    | .inl i => ⟨s(.inl ⟨i.1, by omega⟩, .inl ⟨i.1 + 1, by omega⟩), by simp [pathGraph_adj]⟩
    | .inr (.inl a) => ⟨s(.inl 0, .inr (.inl a)), by simp⟩
    | .inr (.inr b) => ⟨s(.inl (Fin.last k), .inr (.inr b)), by simp⟩
  left_inv e := by
    rcases e with ⟨⟨u, v⟩, huv⟩; rw [mem_edgeSet] at huv
    apply Subtype.ext; dsimp only; simp only [Sym2.lift_mk]
    rcases u with i | a | b <;> rcases v with j | c | d <;> try exact huv.elim
    · have hij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := pathGraph_adj.mp huv
      have hlt : min i.1 j.1 < (k - 1) + 1 := by omega
      simp only [hlt, ↓reduceDIte]
      rcases hij with h | h
      · simp only [Nat.min_eq_left (by omega : i.1 ≤ j.1)]
        exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Sum.inl (Fin.ext rfl),
          congrArg Sum.inl (Fin.ext h)⟩)
      · simp only [Nat.min_eq_right (by omega : j.1 ≤ i.1)]
        exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Sum.inl (Fin.ext rfl),
          congrArg Sum.inl (Fin.ext h)⟩)
    · simp [show i = 0 from huv]
    · simp [show i = Fin.last k from huv]
    · simp [show j = 0 from huv]
    · simp [show j = Fin.last k from huv]
  right_inv x := by
    rcases x with i | a | b
    · dsimp only
      simp only [Sym2.lift_mk, Nat.min_eq_left (Nat.le_succ _), i.isLt, ↓reduceDIte]
    · simp
    · simp

@[simp]
theorem lineGraphDoubleStarEquiv_symm_inl {k s t : ℕ} (hk : 2 ≤ k)
    (i : Fin ((k - 1) + 1)) :
    ((lineGraphDoubleStarEquiv k s t hk).symm (.inl i)).1 =
      s(.inl ⟨i.1, by omega⟩, .inl ⟨i.1 + 1, by omega⟩) :=
  rfl

@[simp]
theorem lineGraphDoubleStarEquiv_symm_inr_inl {k s t : ℕ} (hk : 2 ≤ k) (a : Fin s) :
    ((lineGraphDoubleStarEquiv k s t hk).symm (.inr (.inl a))).1 =
      s(.inl 0, .inr (.inl a)) :=
  rfl

@[simp]
theorem lineGraphDoubleStarEquiv_symm_inr_inr {k s t : ℕ} (hk : 2 ≤ k) (b : Fin t) :
    ((lineGraphDoubleStarEquiv k s t hk).symm (.inr (.inr b))).1 =
      s(.inl (Fin.last k), .inr (.inr b)) :=
  rfl

/-- Exact adjacency characterization of `(doubleStarPathGraph k s t).lineGraph` under
`lineGraphDoubleStarEquiv` for `2 ≤ k`: it agrees with `doubleStarPathGraph (k - 1) s t` together
with all edges inside the two pendant sets `Fin s` and `Fin t`. -/
theorem lineGraphDoubleStarEquiv_symm_adj_iff {k s t : ℕ} (hk : 2 ≤ k)
    (x y : Fin ((k - 1) + 1) ⊕ Fin s ⊕ Fin t) :
    (doubleStarPathGraph k s t).lineGraph.Adj
        ((lineGraphDoubleStarEquiv k s t hk).symm x)
        ((lineGraphDoubleStarEquiv k s t hk).symm y) ↔
      (doubleStarPathGraph (k - 1) s t).Adj x y ∨
        (∃ a₁ a₂ : Fin s, a₁ ≠ a₂ ∧ x = .inr (.inl a₁) ∧ y = .inr (.inl a₂)) ∨
        (∃ b₁ b₂ : Fin t, b₁ ≠ b₂ ∧ x = .inr (.inr b₁) ∧ y = .inr (.inr b₂)) := by
  rw [lineGraph_adj_iff_exists, (lineGraphDoubleStarEquiv k s t hk).symm.injective.ne_iff]
  rcases x with i | a₁ | b₁ <;> rcases y with j | a₂ | b₂
  · simp only [ne_eq, Sum.inl.injEq, lineGraphDoubleStarEquiv_symm_inl,
      doubleStarPathGraph_adj_inl_inl, pathGraph_adj, reduceCtorEq, and_false,
      exists_false, or_false]
    constructor
    · rintro ⟨hne, z, hz₁, hz₂⟩
      have hne' : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h | h <;>
        simp only [Sum.inl.injEq, Fin.mk.injEq] at h
      · exact (hne' h).elim
      · exact Or.inr h.symm
      · exact Or.inl h
      · exact (hne' (by omega)).elim
    · rintro (hij | hji)
      · exact ⟨fun h ↦ by omega, .inl ⟨i.1 + 1, by omega⟩, by simp,
          Sym2.mem_iff.mpr (Or.inl (congrArg Sum.inl (Fin.ext hij)))⟩
      · exact ⟨fun h ↦ by omega, .inl ⟨j.1 + 1, by omega⟩,
          Sym2.mem_iff.mpr (Or.inl (congrArg Sum.inl (Fin.ext hji))), by simp⟩
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      lineGraphDoubleStarEquiv_symm_inl, lineGraphDoubleStarEquiv_symm_inr_inl,
      Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Sum.inl.injEq, Fin.ext_iff, Fin.val_zero,
      or_false, doubleStarPathGraph_adj_inl_inr_inl, false_and, and_false, exists_false]
  · have hi := i.isLt
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      lineGraphDoubleStarEquiv_symm_inl, lineGraphDoubleStarEquiv_symm_inr_inr,
      Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Sum.inl.injEq, Fin.ext_iff, Fin.val_last,
      or_false, doubleStarPathGraph_adj_inl_inr_inr, false_and, and_false, exists_false]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      lineGraphDoubleStarEquiv_symm_inr_inl, lineGraphDoubleStarEquiv_symm_inl,
      Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Sum.inl.injEq, Fin.ext_iff, Fin.val_zero,
      or_false, doubleStarPathGraph_adj_inr_inl_inl, and_false, exists_false]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq, lineGraphDoubleStarEquiv_symm_inr_inl,
      Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, true_or, and_true,
      doubleStarPathGraph_adj_inr_inr, reduceCtorEq, and_false, exists_false,
      false_or, or_false]
    exact ⟨fun hne ↦ ⟨a₁, a₂, hne, rfl, rfl⟩, fun ⟨_, _, hne, h1, h2⟩ ↦ h1 ▸ h2 ▸ hne⟩
  · simp only [lineGraphDoubleStarEquiv_symm_inr_inl, lineGraphDoubleStarEquiv_symm_inr_inr,
      Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Sum.inl.injEq, Fin.ext_iff, Fin.val_zero,
      Fin.val_last, reduceCtorEq, or_false, doubleStarPathGraph_adj_inr_inr,
      Sum.inr.injEq, false_and, and_false, exists_false]
    exact ⟨fun ⟨_, h⟩ ↦ by omega, False.elim⟩
  · have hj := j.isLt
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      lineGraphDoubleStarEquiv_symm_inr_inr, lineGraphDoubleStarEquiv_symm_inl,
      Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Sum.inl.injEq, Fin.ext_iff, Fin.val_last,
      or_false, doubleStarPathGraph_adj_inr_inr_inl, and_false, exists_false]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · simp only [lineGraphDoubleStarEquiv_symm_inr_inr, lineGraphDoubleStarEquiv_symm_inr_inl,
      Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Sum.inl.injEq, Fin.ext_iff, Fin.val_last,
      Fin.val_zero, reduceCtorEq, or_false, doubleStarPathGraph_adj_inr_inr,
      Sum.inr.injEq, false_and, and_false, exists_false]
    exact ⟨fun ⟨_, h⟩ ↦ by omega, False.elim⟩
  · simp only [ne_eq, Sum.inr.injEq, lineGraphDoubleStarEquiv_symm_inr_inr,
      Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, true_or, and_true,
      doubleStarPathGraph_adj_inr_inr, reduceCtorEq, and_false, exists_false, false_or]
    exact ⟨fun hne ↦ ⟨b₁, b₂, hne, rfl, rfl⟩, fun ⟨_, _, hne, h1, h2⟩ ↦ h1 ▸ h2 ▸ hne⟩

/-- Canonical graph isomorphism identifying `(diameterFourTree η (fun _ ↦ μ - 1)).lineGraph`
with the extended windmill graph `extendedWindmillGraph η μ` for `1 ≤ μ`. -/
def lineGraph_diameterFourTree_const_iso_extendedWindmill (η μ : ℕ) (hμ : 1 ≤ μ) :
    (diameterFourTree η (fun _ ↦ μ - 1)).lineGraph ≃g extendedWindmillGraph η μ :=
  let toOpt : Unit ⊕ Fin η ⊕ (Σ i : Fin η, Fin (μ - 1)) →
      Unit ⊕ Fin η ⊕ (Σ i : Fin η, Fin (μ - 1)) → Option (Fin η × Fin μ)
    | .inl _, .inr (.inl i) => some (i, ⟨0, hμ⟩)
    | .inr (.inl i), .inl _ => some (i, ⟨0, hμ⟩)
    | .inr (.inl _), .inr (.inr p) => some (p.1, ⟨p.2.1 + 1, by omega⟩)
    | .inr (.inr p), .inr (.inl _) => some (p.1, ⟨p.2.1 + 1, by omega⟩)
    | _, _ => none
  let toFun : (diameterFourTree η (fun _ ↦ μ - 1)).edgeSet → Fin η × Fin μ := fun e ↦
    (Sym2.lift ⟨toOpt, by rintro (_ | i | p) (_ | j | q) <;> rfl⟩ e.1).get (by
      rcases e with ⟨⟨u, v⟩, huv⟩; rw [mem_edgeSet] at huv
      rcases u with _ | i | p <;> rcases v with _ | j | q <;> simp_all [toOpt])
  let invFun : Fin η × Fin μ → (diameterFourTree η (fun _ ↦ μ - 1)).edgeSet := fun x ↦
    if hx : x.2.1 = 0 then ⟨s(.inl (), .inr (.inl x.1)), by simp⟩
    else ⟨s(.inr (.inl x.1), .inr (.inr ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩)), by simp⟩
  have hto₀ : ∀ {u : Unit} {i : Fin η} {h},
      toFun ⟨s(.inl u, .inr (.inl i)), h⟩ = (i, ⟨0, hμ⟩) := rfl
  have hto₀' : ∀ {i : Fin η} {u : Unit} {h},
      toFun ⟨s(.inr (.inl i), .inl u), h⟩ = (i, ⟨0, hμ⟩) := rfl
  have hto₁ : ∀ {i : Fin η} {p : Σ l : Fin η, Fin (μ - 1)} {h},
      toFun ⟨s(.inr (.inl i), .inr (.inr p)), h⟩ = (p.1, ⟨p.2.1 + 1, by omega⟩) := rfl
  have hto₁' : ∀ {p : Σ l : Fin η, Fin (μ - 1)} {i : Fin η} {h},
      toFun ⟨s(.inr (.inr p), .inr (.inl i)), h⟩ = (p.1, ⟨p.2.1 + 1, by omega⟩) := rfl
  have left_inv : Function.LeftInverse invFun toFun := fun e ↦ by
    rcases e with ⟨⟨u, v⟩, huv⟩; rw [mem_edgeSet] at huv
    rcases u with ⟨⟩ | i | p <;> rcases v with ⟨⟩ | j | q <;> try exact huv.elim
    · rw [hto₀]; apply Subtype.ext; simp [invFun]
    · rw [hto₀']; apply Subtype.ext; simp [invFun]
    · obtain rfl : i = q.1 := huv; rw [hto₁]; apply Subtype.ext; simp [invFun]
    · obtain rfl : p.1 = j := huv; rw [hto₁']; apply Subtype.ext; simp [invFun]
  have hinv_adj : ∀ x y : Fin η × Fin μ, (extendedWindmillGraph η μ).Adj x y ↔
      (diameterFourTree η (fun _ ↦ μ - 1)).lineGraph.Adj (invFun x) (invFun y) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    rw [extendedWindmillGraph_adj, lineGraph_adj_iff_exists]
    by_cases hk₁ : k₁.1 = 0 <;> by_cases hk₂ : k₂.1 = 0
    · have hk₁₂ : k₁ = k₂ := Fin.ext (hk₁.trans hk₂.symm)
      simp only [invFun, hk₂, ↓reduceDIte, hk₁₂, ne_eq, not_true_eq_false, and_false,
        false_or, Subtype.ext_iff, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        and_true, or_false, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, true_or, true_and]
    · simp only [invFun, hk₁, hk₂, ↓reduceDIte, ne_eq, Subtype.ext_iff, Sym2.eq_iff,
        reduceCtorEq, false_and, and_false, or_self, not_false_eq_true, true_and,
        or_false, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Sum.inr.injEq, Sum.inl.injEq,
        false_or]
      exact ⟨And.left, fun h ↦ ⟨h, fun hk ↦ hk₂ (hk ▸ hk₁)⟩⟩
    · simp only [invFun, hk₁, hk₂, ↓reduceDIte, ne_eq, Subtype.ext_iff, Sym2.eq_iff,
        reduceCtorEq, false_and, and_false, or_self, not_false_eq_true, true_and,
        or_false, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, Sum.inr.injEq, Sum.inl.injEq,
        false_or]
      exact ⟨And.left, fun h ↦ ⟨h, fun hk ↦ hk₁ (hk.symm ▸ hk₂)⟩⟩
    · simp only [invFun, hk₁, hk₂, ↓reduceDIte, and_false, or_false, Sym2.mem_iff,
        exists_eq_or_imp, exists_eq_left, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl, hne⟩
        refine ⟨fun heq ↦ hne (Fin.ext ?_), Or.inl rfl⟩
        have hmem : (Sum.inr (Sum.inr ⟨i₁, ⟨k₁.1 - 1, by omega⟩⟩) :
            Unit ⊕ Fin η ⊕ (Σ i : Fin η, Fin (μ - 1))) ∈
              s(.inr (.inl i₁), .inr (.inr ⟨i₁, ⟨k₂.1 - 1, by omega⟩⟩)) := by
          rw [← Subtype.mk.inj heq]; simp
        simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, Sigma.mk.injEq,
          true_and, false_or] at hmem
        have h1 := congrArg Fin.val (eq_of_heq hmem); dsimp at h1; omega
      · rintro ⟨hne, (rfl | h)⟩
        · exact ⟨rfl, fun hk ↦ hne (by subst hk; rfl)⟩
        · obtain rfl : i₁ = i₂ := congrArg Sigma.fst h
          exact ⟨rfl, fun hk ↦ hne (by subst hk; rfl)⟩
  have right_inv : Function.RightInverse invFun toFun := fun ⟨i, k⟩ ↦ by
    dsimp only [invFun]
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceDIte]
      have hval : toFun ⟨s(.inl (), .inr (.inl i)), by simp⟩ = (i, ⟨0, hμ⟩) := rfl
      rw [hval]; exact Prod.ext rfl (Fin.ext hk.symm)
    · simp only [hk, ↓reduceDIte]
      have hval : toFun ⟨s(.inr (.inl i), .inr (.inr ⟨i, ⟨k.1 - 1, by omega⟩⟩)), by simp⟩ =
          (i, ⟨k.1 - 1 + 1, by omega⟩) := rfl
      rw [hval]; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  { toFun := toFun
    invFun := invFun
    left_inv := left_inv
    right_inv := right_inv
    map_rel_iff' := fun {e₁ e₂} ↦ by
      change (extendedWindmillGraph η μ).Adj (toFun e₁) (toFun e₂) ↔ _
      rw [hinv_adj (toFun e₁) (toFun e₂), left_inv e₁, left_inv e₂] }

@[simp]
theorem lineGraph_diameterFourTree_const_iso_extendedWindmill_symm_zero (η μ : ℕ) (hμ : 1 ≤ μ)
    (i : Fin η) :
    ((lineGraph_diameterFourTree_const_iso_extendedWindmill η μ hμ).symm (i, ⟨0, hμ⟩)).1 =
      s(.inl (), .inr (.inl i)) := by
  simp [lineGraph_diameterFourTree_const_iso_extendedWindmill]

@[simp]
theorem lineGraph_diameterFourTree_const_iso_extendedWindmill_symm_succ (η μ : ℕ) (hμ : 1 ≤ μ)
    (i : Fin η) (j : Fin (μ - 1)) :
    ((lineGraph_diameterFourTree_const_iso_extendedWindmill η μ hμ).symm
        (i, ⟨j.1 + 1, by omega⟩)).1 =
      s(.inr (.inl i), .inr (.inr ⟨i, j⟩)) := by
  simp [lineGraph_diameterFourTree_const_iso_extendedWindmill]

end LineGraphIsomorphisms

/-! ### 4. Bipartiteness and Cut-Vertex Structure of Line Graphs of Trees -/

section LineGraphStructure

/-- Every tree is bipartite. -/
theorem isBipartite_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) : T.IsBipartite :=
  hT.isBipartite

/-- A finite complete graph `⊤ : SimpleGraph V` is bipartite if and only if
`Fintype.card V ≤ 2`. -/
theorem isBipartite_top_iff_card_le_two {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).IsBipartite ↔ Fintype.card V ≤ 2 := by
  rw [IsBipartite, ← chromaticNumber_le_iff_colorable, chromaticNumber_top]
  norm_cast

/-- The line graph of a finite tree `T` is bipartite if and only if every vertex of `T` has
degree at most `2`. -/
theorem isBipartite_lineGraph_iff_degree_le_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.lineGraph.IsBipartite ↔ ∀ v : V, T.degree v ≤ 2 := by
  classical
  constructor
  · intro hbip v
    by_contra! hv
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (by
      rw [card_neighborFinset_eq_degree]; exact hv : 3 ≤ (T.neighborFinset v).card)
    obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs_card
    have ha : T.Adj v a := (mem_neighborFinset ..).mp (hs_sub (hs_eq ▸ by simp))
    have hb : T.Adj v b := (mem_neighborFinset ..).mp (hs_sub (hs_eq ▸ by simp))
    have hc : T.Adj v c := (mem_neighborFinset ..).mp (hs_sub (hs_eq ▸ by simp))
    have hadj : ∀ {x y : V} (hx : T.Adj v x) (hy : T.Adj v y), x ≠ y →
        T.lineGraph.Adj ⟨s(v, x), hx⟩ ⟨s(v, y), hy⟩ := fun {x y} hx hy hxy ↦ by
      refine lineGraph_adj_iff_exists.mpr ⟨fun heq ↦ ?_, v, by simp, by simp⟩
      have hmem : y ∈ s(v, x) := by rw [Subtype.mk.inj heq]; simp
      simp [hy.ne.symm, hxy.symm] at hmem
    let f : Fin 3 → T.edgeSet := ![⟨s(v, a), ha⟩, ⟨s(v, b), hb⟩, ⟨s(v, c), hc⟩]
    have hpair : Pairwise fun i j : Fin 3 ↦ T.lineGraph.Adj (f i) (f j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f]
      · exact absurd rfl hij
      · exact hadj ha hb hab
      · exact hadj ha hc hac
      · exact hadj hb ha hab.symm
      · exact absurd rfl hij
      · exact hadj hb hc hbc
      · exact hadj hc ha hac.symm
      · exact hadj hc hb hbc.symm
      · exact absurd rfl hij
    have hle := hbip.card_le_of_pairwise_adj f hpair
    simp at hle
  · intro hdeg
    obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
    have hbip_path : (pathGraph (Fintype.card V)).lineGraph.IsBipartite := by
      cases hn : Fintype.card V with
      | zero => exact .of_isEmpty 2
      | succ m => exact (IsBipartite.pathGraph m).of_hom (lineGraph_pathGraph_iso_pathGraph m).toHom
    exact hbip_path.of_hom e.lineGraph.toHom

/-- Every tree that is not a star graph has a cut vertex in its line graph. -/
theorem exists_isCutVertex_lineGraph_of_not_isStarGraph {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) (hns : ¬ IsStarGraph T) :
    ∃ e : T.edgeSet, T.lineGraph.IsCutVertex e := by
  classical
  have hnu : ∀ c : V, ¬ T.IsUniversal c := fun c hc ↦
    hns ⟨c, eq_starGraph_of_isUniversal_of_cliqueFree_three hc hT.isAcyclic.cliqueFree_three⟩
  have hdist2 : ∀ c : V, ∃ y : V, ∃ q : {q : T.Walk c y // q.IsPath}, 2 ≤ q.val.length := fun c ↦ by
    have hnot := hnu c; simp only [IsUniversal, not_forall] at hnot
    obtain ⟨y, hyne, hynadj⟩ := hnot; obtain ⟨q₀⟩ := hT.connected c y
    refine ⟨y, q₀.toPath, ?_⟩
    have h0 : q₀.toPath.val.length ≠ 0 := fun h ↦ hyne (Walk.eq_of_length_eq_zero h)
    have h1 : q₀.toPath.val.length ≠ 1 := fun h ↦ hynadj (Walk.adj_of_length_eq_one h)
    omega
  have hpath3 : ∃ v₀ v₁ v₂ v₃ : V, T.Adj v₀ v₁ ∧ T.Adj v₁ v₂ ∧ T.Adj v₂ v₃ ∧
      v₀ ≠ v₂ ∧ v₁ ≠ v₃ := by
    let u₀ : V := hT.connected.nonempty.some
    obtain ⟨x, p, hplen⟩ := hdist2 u₀
    rcases Nat.lt_or_ge 2 p.val.length with hgt2 | hle2
    · refine ⟨p.val.getVert 0, p.val.getVert 1, p.val.getVert 2, p.val.getVert 3,
        p.val.adj_getVert_succ (by omega), p.val.adj_getVert_succ (by omega),
        p.val.adj_getVert_succ (by omega),
        path_getVert_ne p.property (by omega) (by omega) (by omega),
        path_getVert_ne p.property (by omega) (by omega) (by omega)⟩
    · have hp2 : p.val.length = 2 := by omega
      let a := p.val.getVert 1
      have ha0 : T.Adj u₀ a := by simpa using p.val.adj_getVert_succ (i := 0) (by omega)
      have hax : T.Adj a x := by
        simpa [p.val.getVert_of_length_le hp2.le] using p.val.adj_getVert_succ (i := 1) (by omega)
      have hux : x ≠ u₀ := fun h ↦
        (path_getVert_ne p.property (by omega) (by omega) (by decide : 0 ≠ 2))
          (by simpa [p.val.getVert_of_length_le hp2.le] using h.symm)
      obtain ⟨y, q, hqlen⟩ := hdist2 a
      let b := q.val.getVert 1; let z := q.val.getVert 2
      have hab : T.Adj a b := by simpa using q.val.adj_getVert_succ (i := 0) (by omega)
      have hbz : T.Adj b z := q.val.adj_getVert_succ (i := 1) (by omega)
      have haz : a ≠ z := by
        simpa using path_getVert_ne q.property (by omega) (by omega) (by decide : 0 ≠ 2)
      by_cases hbu : b = u₀
      · exact ⟨x, a, u₀, z, hax.symm, ha0.symm, hbu ▸ hbz, hux, haz⟩
      · exact ⟨u₀, a, b, z, ha0, hab, hbz, Ne.symm hbu, haz⟩
  obtain ⟨v₀, v₁, v₂, v₃, h01, h12, h23, hv02, hv13⟩ := hpath3
  let e₁ : T.edgeSet := ⟨s(v₀, v₁), h01⟩
  let e : T.edgeSet := ⟨s(v₁, v₂), h12⟩
  let e₂ : T.edgeSet := ⟨s(v₂, v₃), h23⟩
  have he₁ : e₁ ≠ e := fun h ↦ by
    have hmem : v₀ ∈ e.1 := by rw [← h]; simp [e₁]
    simp [e, h01.ne, hv02] at hmem
  have he₂ : e₂ ≠ e := fun h ↦ by
    have hmem : v₃ ∈ e.1 := by rw [← h]; simp [e₂]
    simp [e, h23.ne.symm, hv13.symm] at hmem
  have h1e : T.lineGraph.Adj e₁ e :=
    lineGraph_adj_iff_exists.mpr ⟨he₁, v₁, by simp [e₁], by simp [e]⟩
  have he2 : T.lineGraph.Adj e e₂ :=
    lineGraph_adj_iff_exists.mpr ⟨he₂.symm, v₂, by simp [e], by simp [e₂]⟩
  refine ⟨e, isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨e₁, e₂, he₁, he₂, h1e.reachable.trans he2.reachable, fun q ↦ ?_⟩⟩
  by_contra heq
  let S : Set V := {w : V | (T.deleteEdges {s(v₁, v₂)}).Reachable v₁ w}
  have hv₁ : v₁ ∈ S := Reachable.refl _
  have hv₂ : v₂ ∉ S := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h12)
  have hne23 : s(v₂, v₃) ≠ s(v₁, v₂) := fun h ↦ by
    have : v₃ ∈ s(v₁, v₂) := by rw [← h]; simp
    simp [hv13.symm, h23.ne.symm] at this
  have hv₃ : v₃ ∉ S := fun h ↦ hv₂ (h.trans (deleteEdges_adj.mpr ⟨h23.symm, fun heq' ↦
    hne23 (Sym2.eq_swap.trans heq')⟩).reachable)
  have hwalk : ∀ {f g : T.edgeSet} (w : T.lineGraph.Walk f g),
      g = e₂ → e ∉ w.support → (∃ x ∈ f.1, x ∈ S) → ∃ y ∈ e₂.1, y ∈ S := by
    intro f g w
    induction w with
    | nil => rintro rfl _ hx; exact hx
    | @cons f g h hfg w' ih =>
      intro hg hw hx
      have hf0 : f ≠ e := fun h' ↦ hw (h' ▸ Walk.start_mem_support _)
      obtain ⟨-, z, hzf, hzg⟩ := lineGraph_adj_iff_exists.mp hfg
      have hz_side : z ∈ S := by
        obtain ⟨x, hxf, hx_side⟩ := hx
        rcases eq_or_ne x z with rfl | hxz
        · exact hx_side
        · have hadj_xz : T.Adj x z := by
            rcases f with ⟨⟨a, b⟩, hab⟩
            have : s(a, b) = s(x, z) := (Sym2.mem_and_mem_iff hxz).mp ⟨hxf, hzf⟩
            rw [← mem_edgeSet, ← this]; exact hab
          have hne_xz : s(x, z) ≠ s(v₁, v₂) := fun h' ↦ hf0 (Subtype.ext (by
            rcases f with ⟨⟨a, b⟩, _⟩
            exact ((Sym2.mem_and_mem_iff hxz).mp ⟨hxf, hzf⟩).trans h'))
          exact hx_side.trans (deleteEdges_adj.mpr ⟨hadj_xz, hne_xz⟩).reachable
      exact ih hg (fun h' ↦ hw (List.mem_cons_of_mem _ h')) ⟨z, hzg, hz_side⟩
  obtain ⟨y, hy2, hy_side⟩ := hwalk q rfl heq ⟨v₁, by simp [e₁], hv₁⟩
  rcases Sym2.mem_iff.mp hy2 with rfl | rfl
  · exact hv₂ hy_side
  · exact hv₃ hy_side

end LineGraphStructure

end Papers.arxiv_2308_06040
