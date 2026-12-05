/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Elad Tzalik, "On the Number
   of Shortest Paths in Graphs", arXiv:2311.10014, https://arxiv.org/abs/2311.10014. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10014.SimpleAndGirth
public import PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.SimpleGraph.Eulerian

/-!
# Large-Girth Shortest-Path Bounds, Four-Cycle Gluing, and Erdős–Sachs Lifts

This module formalizes the large-girth section (`main.tex:191`) of `arXiv:2311.10014` (*On the
Number of Shortest Paths in Graphs* by Itai Benjamini and Elad Tzalik), under standard Lean axioms.

## Main declarations

* `towardDegree_eq_one_of_two_mul_dist_lt_egirth`: uniqueness of backward shortest-path edges in
  the `(g / 2)`-neighborhood of `x` when `g < S.egirth`.
* `girthShavedLayers`, `counting_shortest_paths_large_girth`,
  `counting_shortest_paths_large_girth_real`: large-girth upper bound shaving `Θ(g)` layers from
  the interior exponent.
* `c6BipartiteBlock`, `c6CycleGluing`, `exists_bipartite_four_cycle_gluing`: counterexample showing
  naive gluing of `2`-regular girth-`6` bipartite blocks along `C_{2t}` collapses girth to `≤ 4`.
* `exists_large_girth_many_shortest_paths`: repaired construction via balanced Eulerian orientation
  and cyclic `C_{2t}`-lift of an Erdős–Sachs `(2 * k)`-regular graph of girth `≥ g + 1`.
-/

public section

namespace Papers.arxiv_2311_10014

open scoped BigOperators
open Graph Set
universe u

/-! ### Large Girth Upper Bound, Four-Cycle Gluing, and Erdős–Sachs Lift -/

section LargeGirth

local instance instSimpleOfSimpleGraphLargeGirth {α : Type u} (S : SimpleGraph α) :
    (Graph.ofSimpleGraph S).Simple where
  not_isLoopAt _ x h := by
    rw [← Graph.isLink_self_iff] at h; exact S.loopless.irrefl x (S.mem_edgeSet.mp (h.1 ▸ h.2))
  eq_of_isLink _ _ _ _ he hf := he.1.trans hf.1.symm

private lemma add_one_mod_eq {n x : ℕ} (hx : x < n) :
    (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
  split_ifs with h; exacts [h ▸ Nat.mod_self n, Nat.mod_eq_of_lt (by omega)]

/-- In a simple graph `S`, `1 ≤ d = S.dist x v` and `2 * d < S.egirth` imply `deg_x(v) = 1`. -/
theorem towardDegree_eq_one_of_two_mul_dist_lt_egirth {α : Type u} (S : SimpleGraph α) {x v : α}
    (hr : S.Reachable x v) (hd1 : 1 ≤ S.dist x v) (hg : (2 * S.dist x v : ℕ∞) < S.egirth) :
    towardDegree (Graph.ofSimpleGraph S) x v = 1 := by
  classical
  let G := Graph.ofSimpleGraph S
  have hrG : G.Reachable x v := (reachable_ofSimpleGraph_iff S).mpr hr
  obtain ⟨p₀, hp₀⟩ := hrG.exists_isGeodesic
  have hp₀_pos : 0 < p₀.length := by rw [hp₀.length_eq_dist, Graph.dist_ofSimpleGraph]; omega
  let idx : Fin p₀.length := ⟨p₀.length - 1, by omega⟩
  have he₀ : walkEdge p₀ idx ∈ towardEdgeSet G x v := by
    have h := walkEdge_mem_towardEdgeSet_left_of_isGeodesic hp₀ idx
    rwa [show idx.succ = Fin.last p₀.length from Fin.ext (by simp [idx]; omega),
      walkVertex_last] at h
  suffices hsub : (towardEdgeSet G x v).Subsingleton by
    rw [towardDegree_def, show towardEdgeSet G x v = {walkEdge p₀ idx} from
      Set.ext fun e ↦ ⟨fun he ↦ hsub he he₀, fun he ↦ he ▸ he₀⟩, Set.ncard_singleton]
  intro e₁ he₁ e₂ he₂; by_contra he_ne
  obtain ⟨w₁, hl₁, hlt₁⟩ := mem_towardEdgeSet_iff.mp he₁
  obtain ⟨w₂, hl₂, hlt₂⟩ := mem_towardEdgeSet_iff.mp he₂
  have hw₁ : S.Adj v w₁ := S.mem_edgeSet.mp (hl₁.1 ▸ hl₁.2)
  have hw₂ : S.Adj v w₂ := S.mem_edgeSet.mp (hl₂.1 ▸ hl₂.2)
  have hw_ne : w₁ ≠ w₂ := fun h ↦ he_ne (hl₁.1.trans (h ▸ hl₂.1.symm))
  rw [← hrG.coe_dist_eq_edist, Graph.dist_ofSimpleGraph] at hlt₁ hlt₂
  have hpath : ∀ {w : α}, G.edist x w < (S.dist x v : ℕ∞) →
      ∃ q : S.Walk w x, q.IsPath ∧ q.length < S.dist x v := fun {w} hlt ↦ by
    have hrw : G.Reachable x w := Graph.edist_ne_top_iff_reachable.mp (hlt.trans_le le_top).ne
    obtain ⟨q, hqp, hql⟩ := ((reachable_ofSimpleGraph_iff S).mp hrw).symm.exists_path_of_dist
    refine ⟨q, hqp, hql.trans_lt ?_⟩
    rw [SimpleGraph.dist_comm, ← Graph.dist_ofSimpleGraph]
    exact Nat.cast_lt.mp (hrw.coe_dist_eq_edist.trans_lt hlt)
  obtain ⟨q₁, hq₁_path, hq₁_lt⟩ := hpath hlt₁; obtain ⟨q₂, hq₂_path, hq₂_lt⟩ := hpath hlt₂
  have hv_not : ∀ {w : α} (q : S.Walk w x), q.length < S.dist x v → v ∉ q.support := fun q _ hv ↦ by
    have hle := SimpleGraph.dist_le (q.dropUntil v hv)
    have happ := congrArg SimpleGraph.Walk.length (q.take_spec hv)
    rw [SimpleGraph.Walk.length_append] at happ; rw [SimpleGraph.dist_comm] at hle; omega
  let p₁ : S.Walk v x := .cons hw₁ q₁; let p₂ : S.Walk v x := .cons hw₂ q₂
  have hp_ne : p₁ ≠ p₂ := fun h ↦ hw_ne (by simpa [p₁, p₂] using congrArg (·.getVert 1) h)
  obtain ⟨_, _, _, c, hc, hclen⟩ :=
    (hq₁_path.cons (hv_not q₁ hq₁_lt)).exists_isCycle_length_le_add_of_ne
      (hq₂_path.cons (hv_not q₂ hq₂_lt)) hp_ne
  have h2d : c.length ≤ 2 * S.dist x v := by
    simp only [SimpleGraph.Walk.length_cons] at hclen; omega
  exact not_lt_of_ge
    (hc.egirth_le_length.trans ((Nat.cast_le.mpr h2d).trans_eq (Nat.cast_mul 2 (S.dist x v)))) hg

/-- Count of interior geodesic layers `k ∈ {1, …, t - 1}` with `2 * k ≤ g ∨ 2 * (t - k) ≤ g`. -/
def girthShavedLayers (g t : ℕ) : ℕ :=
  ((Finset.Icc 1 (t - 1)).filter fun k ↦ 2 * k ≤ g ∨ 2 * (t - k) ≤ g).card
/-- Definitional unfolding of `girthShavedLayers`. -/
theorem girthShavedLayers_def (g t : ℕ) :
    girthShavedLayers g t =
      ((Finset.Icc 1 (t - 1)).filter fun k ↦ 2 * k ≤ g ∨ 2 * (t - k) ≤ g).card := (rfl)
/-- `girthShavedLayers g t` never exceeds the total number `t - 1` of interior layers. -/
theorem girthShavedLayers_le (g t : ℕ) : girthShavedLayers g t ≤ t - 1 := by
  refine (Finset.card_filter_le _ _).trans ?_; rw [Nat.card_Icc]; omega
/-- When `g + 1 ≤ t`, at least `2 * (g / 2)` interior layers lie within `g / 2` of an endpoint. -/
theorem two_mul_div_two_le_girthShavedLayers {g t : ℕ} (hgt : g + 1 ≤ t) :
    2 * (g / 2) ≤ girthShavedLayers g t := by
  if hm : g / 2 = 0 then omega else
  let m := g / 2; let L := Finset.Icc 1 m; let R := Finset.Icc (t - m) (t - 1)
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun k hkL hkR ↦ by
    rw [Finset.mem_Icc] at hkL hkR; omega
  have hsub : L ∪ R ⊆ (Finset.Icc 1 (t - 1)).filter fun k ↦ 2 * k ≤ g ∨ 2 * (t - k) ≤ g := by
    intro k hk; rcases Finset.mem_union.mp hk with hkL | hkR <;> rw [Finset.mem_Icc] at *
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkL.1, by omega⟩, .inl (by omega)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkR.2⟩, .inr (by omega)⟩
  have hc : (L ∪ R).card = 2 * m := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc, Nat.card_Icc]; omega
  exact hc ▸ Finset.card_le_card hsub

/-- **Large-girth shortest-path upper bound**: if `S` has max degree `≤ Δ` and `g < S.egirth`,
`n_S(x, y)^2 ≤ Δ^2 * (Δ - 1)^r * (⌊Δ/2⌋ * ⌈Δ/2⌉)^(t - 1 - r)` for `r = girthShavedLayers g t`. -/
theorem counting_shortest_paths_large_girth {α : Type u} (S : SimpleGraph α) (Δ g : ℕ)
    (hdeg : ∀ v, (S.neighborSet v).encard ≤ (Δ : ℕ∞)) (hg : (g : ℕ∞) < S.egirth)
    {x y : α} (hr : S.Reachable x y) (hd : 1 ≤ S.dist x y) :
    shortestPathCount (Graph.ofSimpleGraph S) x y ^ 2 ≤
      Δ ^ 2 * (Δ - 1) ^ girthShavedLayers g (S.dist x y) *
        (floorCeilProd Δ) ^ (S.dist x y - 1 - girthShavedLayers g (S.dist x y)) := by
  let G := Graph.ofSimpleGraph S
  have hrG : G.Reachable x y := (reachable_ofSimpleGraph_iff S).mpr hr
  have hdistG : G.dist x y = S.dist x y := Graph.dist_ofSimpleGraph S x y
  obtain ⟨hfin, hdeg_le, hd₀, hdₜ⟩ := endpoint_and_degree_bounds G Δ
    (fun v _ ↦ (eDegree_ofSimpleGraph_eq S v).trans_le (hdeg v)) hrG
  let t := G.dist x y; let P : ℕ → Prop := fun k ↦ 2 * k ≤ g ∨ 2 * (t - k) ≤ g
  let M : Fin (t - 1) → ℕ := fun i ↦ if P (i.1 + 1) then Δ - 1 else floorCeilProd Δ
  have hM : ∀ (i : Fin (t - 1)) (p : G.Walk x y) (hp : p.IsGeodesic),
      let v := walkVertex p ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
      towardDegree G x v * towardDegree G y v ≤ M i := fun i p hp ↦ by
    intro v; have hv : v ∈ V(G) := walkVertex_mem_vertexSet p hrG.left_mem _
    have hsum : towardDegree G x v + towardDegree G y v ≤ Δ :=
      (towardDegree_add_towardDegree_le hrG
        (edist_walkVertex_add_of_isGeodesic hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩)
        (hfin v hv)).trans (hdeg_le v hv)
    dsimp only [M]; split_ifs with hP
    · rcases hP with h2k | h2tk
      · have hdx : S.dist x v = i.1 + 1 := (Graph.dist_ofSimpleGraph S x v).symm.trans
          (dist_left_walkVertex_of_isGeodesic hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩)
        have hrx : S.Reachable x v := (reachable_ofSimpleGraph_iff S).mp
          (isGeodesic_walkTake hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩).reachable
        have heq1 := towardDegree_eq_one_of_two_mul_dist_lt_egirth S hrx (by omega)
          (((Nat.cast_mul 2 (S.dist x v)).symm.trans_le (Nat.cast_le.mpr (by omega))).trans_lt hg)
        rw [heq1] at hsum ⊢; omega
      · have hdy : S.dist y v = t - (i.1 + 1) := by
          rw [SimpleGraph.dist_comm, ← Graph.dist_ofSimpleGraph]; change G.dist v y = t - (i.1 + 1)
          simpa [v, hp.length_eq_dist, t] using dist_walkVertex_right_of_isGeodesic hp
            ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
        have hry : S.Reachable y v := (reachable_ofSimpleGraph_iff S).mp
          (isGeodesic_walkDrop hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩).reachable.symm
        have heq1 := towardDegree_eq_one_of_two_mul_dist_lt_egirth S hry (by omega)
          (((Nat.cast_mul 2 (S.dist y v)).symm.trans_le (Nat.cast_le.mpr (by omega))).trans_lt hg)
        rw [heq1] at hsum ⊢; omega
    · exact mul_le_floorCeilProd hsum
  have hbound := counting_shortest_paths_of_layer_prod_le G x y hrG
    (by rw [hdistG]; exact hd) hfin Δ Δ M hd₀ hdₜ hM
  have hprod : (∏ i : Fin (t - 1), M i) =
      (Δ - 1) ^ girthShavedLayers g t * (floorCeilProd Δ) ^ (t - 1 - girthShavedLayers g t) := by
    classical
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    let emb : Fin (t - 1) ↪ ℕ := ⟨fun i ↦ i.1 + 1, fun i₁ i₂ h ↦ Fin.ext (by dsimp at h; omega)⟩
    have hmap : Finset.univ.map emb = Finset.Icc 1 (t - 1) := by
      ext k; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
      exact ⟨fun ⟨i, hi⟩ ↦ by change i.1 + 1 = k at hi; omega,
        fun ⟨h1, h2⟩ ↦ ⟨⟨k - 1, by omega⟩, by change k - 1 + 1 = k; omega⟩⟩
    have hyes : (Finset.univ.filter fun i : Fin (t - 1) ↦ P (i.1 + 1)).card =
        girthShavedLayers g t := by
      rw [girthShavedLayers_def, ← hmap, Finset.filter_map, Finset.card_map]; rfl
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (t - 1)))) (fun i : Fin (t - 1) ↦ P (i.1 + 1))
    rw [hyes, Finset.card_univ, Fintype.card_fin] at hadd
    rw [hyes, show (Finset.univ.filter fun i : Fin (t - 1) ↦ ¬ P (i.1 + 1)).card =
      t - 1 - girthShavedLayers g t by omega]
  rw [hprod] at hbound; simpa only [sq, mul_assoc, t, hdistG] using hbound

/-- Real-valued large-girth shortest-path upper bound shaving `girthShavedLayers g t` layers. -/
theorem counting_shortest_paths_large_girth_real {α : Type u} (S : SimpleGraph α) (Δ g : ℕ)
    (hdeg : ∀ v, (S.neighborSet v).encard ≤ (Δ : ℕ∞)) (hg : (g : ℕ∞) < S.egirth)
    {x y : α} (hr : S.Reachable x y) (hd : 1 ≤ S.dist x y) :
    (shortestPathCount (Graph.ofSimpleGraph S) x y : ℝ) ≤
      (Δ : ℝ) * ((Δ - 1 : ℕ) : ℝ) ^ ((girthShavedLayers g (S.dist x y) : ℝ) / 2) *
        (floorCeilProd Δ : ℝ) ^
          (((S.dist x y - 1 - girthShavedLayers g (S.dist x y) : ℕ) : ℝ) / 2) :=
  shortestPathCount_real_le_of_sq_le (Graph.ofSimpleGraph S) x y Δ (Δ - 1) (floorCeilProd Δ)
    (girthShavedLayers g (S.dist x y)) (S.dist x y - 1 - girthShavedLayers g (S.dist x y))
    (counting_shortest_paths_large_girth S Δ g hdeg hg hr hd)

/-- The `2`-regular bipartite graph `C_6` on `Fin 3 × Bool` with biadjacency `b = a ∨ b = a + 1`. -/
def c6BipartiteBlock : SimpleGraph (Fin 3 × Bool) where
  Adj x y := (x.2 = false ∧ y.2 = true ∧ (y.1 = x.1 ∨ y.1 = x.1 + 1)) ∨
    (x.2 = true ∧ y.2 = false ∧ (x.1 = y.1 ∨ x.1 = y.1 + 1))
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ .inr ⟨h2, h1, h3⟩)
    (fun ⟨h1, h2, h3⟩ ↦ .inl ⟨h2, h1, h3⟩)⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1] at h2⟩
/-- Definitional unfolding of `c6BipartiteBlock`. -/
theorem c6BipartiteBlock_def :
    c6BipartiteBlock = {
      Adj := fun x y ↦ (x.2 = false ∧ y.2 = true ∧ (y.1 = x.1 ∨ y.1 = x.1 + 1)) ∨
        (x.2 = true ∧ y.2 = false ∧ (x.1 = y.1 ∨ x.1 = y.1 + 1)),
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ .inr ⟨h2, h1, h3⟩)
        (fun ⟨h1, h2, h3⟩ ↦ .inl ⟨h2, h1, h3⟩)⟩,
      loopless := ⟨fun x h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1] at h2⟩ } :=
  (rfl)
/-- Adjacency characterization in `c6BipartiteBlock`. -/
@[simp] theorem c6BipartiteBlock_adj {x y : Fin 3 × Bool} :
    c6BipartiteBlock.Adj x y ↔
      (x.2 = false ∧ y.2 = true ∧ (y.1 = x.1 ∨ y.1 = x.1 + 1)) ∨
        (x.2 = true ∧ y.2 = false ∧ (x.1 = y.1 ∨ x.1 = y.1 + 1)) := Iff.rfl
/-- Decidability of adjacency in `c6BipartiteBlock`. -/
instance instDecidableRelC6BipartiteBlock : DecidableRel c6BipartiteBlock.Adj :=
  fun _ _ ↦ decidable_of_iff _ c6BipartiteBlock_adj.symm
private lemma fin3_add_one_ne (a : Fin 3) : a ≠ a + 1 := by revert a; decide
private lemma fin3_sub_one_ne (a : Fin 3) : a ≠ a - 1 := by revert a; decide
private def c6ToFin6 (x : Fin 3 × Bool) : Fin 6 :=
  ⟨if x.2 then (2 * x.1.1 + 5) % 6 else 2 * x.1.1, by
    cases x.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact Nat.mul_lt_mul_of_pos_left x.1.2 (by decide)
    · exact Nat.mod_lt _ (by decide)⟩
private def c6BipartiteBlockIsoCycle6 : c6BipartiteBlock ≃g SimpleGraph.cycleGraph 6 where
  toFun := c6ToFin6
  invFun i := (⟨((i.1 + 1) / 2) % 3, Nat.mod_lt _ (by decide)⟩, decide (i.1 % 2 = 1))
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    suffices ∀ x y : Fin 3 × Bool,
        ((c6ToFin6 x - c6ToFin6 y).val = 1 ∨ (c6ToFin6 y - c6ToFin6 x).val = 1) ↔
          c6BipartiteBlock.Adj x y from fun {x y} ↦ SimpleGraph.cycleGraph_adj'.trans (this x y)
    decide
/-- Gluing copies of `c6BipartiteBlock` along `C_{2t}` with shores aligned to cycle parity. -/
def c6CycleGluing (t : ℕ) : SimpleGraph (Fin (2 * t) × Fin 3) where
  Adj u v := cycAdj (2 * t) u.1 v.1 ∧
    ((Even u.1.1 ∧ (v.2 = u.2 ∨ v.2 = u.2 + 1)) ∨
      (Even v.1.1 ∧ (u.2 = v.2 ∨ u.2 = v.2 + 1)))
  symm := ⟨fun _ _ ⟨hc, hb⟩ ↦
    ⟨cycAdj_iff.mpr ⟨(cycAdj_iff.mp hc).1.symm, (cycAdj_iff.mp hc).2.symm⟩, hb.symm⟩⟩
  loopless := ⟨fun _ ⟨hc, _⟩ ↦ (cycAdj_iff.mp hc).1 rfl⟩
/-- Definitional unfolding of `c6CycleGluing`. -/
theorem c6CycleGluing_def (t : ℕ) :
    c6CycleGluing t = {
      Adj := fun u v ↦ cycAdj (2 * t) u.1 v.1 ∧
        ((Even u.1.1 ∧ (v.2 = u.2 ∨ v.2 = u.2 + 1)) ∨
          (Even v.1.1 ∧ (u.2 = v.2 ∨ u.2 = v.2 + 1))),
      symm := ⟨fun _ _ ⟨hc, hb⟩ ↦
        ⟨cycAdj_iff.mpr ⟨(cycAdj_iff.mp hc).1.symm, (cycAdj_iff.mp hc).2.symm⟩, hb.symm⟩⟩,
      loopless := ⟨fun _ ⟨hc, _⟩ ↦ (cycAdj_iff.mp hc).1 rfl⟩ } := (rfl)
/-- Adjacency characterization in `c6CycleGluing t`. -/
@[simp] theorem c6CycleGluing_adj {t : ℕ} {u v : Fin (2 * t) × Fin 3} :
    (c6CycleGluing t).Adj u v ↔ cycAdj (2 * t) u.1 v.1 ∧
      ((Even u.1.1 ∧ (v.2 = u.2 ∨ v.2 = u.2 + 1)) ∨
        (Even v.1.1 ∧ (u.2 = v.2 ∨ u.2 = v.2 + 1))) := Iff.rfl
/-- Decidability of adjacency in `c6CycleGluing t`. -/
instance instDecidableRelC6CycleGluing (t : ℕ) : DecidableRel (c6CycleGluing t).Adj :=
  fun _ _ ↦ decidable_of_iff _ c6CycleGluing_adj.symm

private lemma even_iff_not_even_of_cycAdj {t : ℕ} (ht : 2 ≤ t) {i j : Fin (2 * t)}
    (h : cycAdj (2 * t) i j) : Even i.1 ↔ ¬ Even j.1 := by
  have hsucc : ∀ x : Fin (2 * t), Even (cycSucc x).1 ↔ ¬ Even x.1 := fun x ↦ by
    rw [cycSucc_def]; dsimp only; rw [add_one_mod_eq x.2]; split_ifs with hx
    · exact ⟨fun _ ⟨m, hm⟩ ↦ by omega, fun _ ↦ ⟨0, rfl⟩⟩
    · exact Nat.even_add_one
  rcases (cycAdj_iff_eq_cycSucc_or_cycPred ht i j).mp h with rfl | rfl
  · have := hsucc i; tauto
  · have hs := hsucc (cycPred i); rwa [cycSucc_cycPred ht i] at hs

/-- Gluing `2`-regular girth-`6` bipartite blocks (`c6BipartiteBlock`) along `C_{2t}` (`t ≥ 2`)
yields a `4`-regular graph containing a `4`-cycle across adjacent blocks (`egirth ≤ 4`). -/
theorem exists_bipartite_four_cycle_gluing {t : ℕ} (ht : 2 ≤ t) :
    c6BipartiteBlock.IsRegularOfDegree 2 ∧
      (∀ x y, c6BipartiteBlock.Adj x y → x.2 ≠ y.2) ∧
      c6BipartiteBlock.egirth = 6 ∧
      (c6CycleGluing t).IsRegularOfDegree 4 ∧
      (c6CycleGluing t).egirth ≤ 4 := by
  have hsub_iff : ∀ a b : Fin 3, (a = b ∨ a = b + 1) ↔ (b = a ∨ b = a - 1) := by decide
  refine ⟨?_, fun _ _ h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2],
    c6BipartiteBlockIsoCycle6.egirth_eq.trans
      (SimpleGraph.egirth_cycleGraph_of_three_le (by omega)), ?_, ?_⟩
  · rintro ⟨a, b⟩; rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; cases b
    · rw [show Finset.univ.filter (c6BipartiteBlock.Adj (a, false)) = {(a, true), (a + 1, true)} by
        ext ⟨c, d⟩; cases d <;> simp,
        Finset.card_pair (fun h ↦ fin3_add_one_ne a (Prod.mk.inj h).1)]
    · rw [show Finset.univ.filter (c6BipartiteBlock.Adj (a, true)) = {(a, false), (a - 1, false)} by
        ext ⟨c, d⟩; cases d <;> simp [hsub_iff],
        Finset.card_pair (fun h ↦ fin3_sub_one_ne a (Prod.mk.inj h).1)]
  · intro ⟨i, a⟩
    let F : Finset (Fin 3) := if Even i.1 then {a, a + 1} else {a, a - 1}
    have hF_card : F.card = 2 := by
      dsimp only [F]; split_ifs <;>
        [exact Finset.card_pair (fin3_add_one_ne a); exact Finset.card_pair (fin3_sub_one_ne a)]
    rw [degree_cyc_prod_eq ht (c6CycleGluing t) i a F F (fun j b ↦ by
      have hb_iff : cycAdj (2 * t) i j →
          (((Even i.1 ∧ (b = a ∨ b = a + 1)) ∨ (Even j.1 ∧ (a = b ∨ a = b + 1))) ↔ b ∈ F) := by
        intro hc; have hpar := even_iff_not_even_of_cycAdj ht hc; dsimp only [F]
        by_cases hev : Even i.1
        · simp [hev, hpar.mp hev, Finset.mem_insert, Finset.mem_singleton]
        · simp [hev, show Even j.1 by tauto, hsub_iff, Finset.mem_insert, Finset.mem_singleton]
      rw [c6CycleGluing_adj]
      refine ⟨fun ⟨hc, hb⟩ ↦ ((cycAdj_iff_eq_cycSucc_or_cycPred ht i j).mp hc).imp
        (fun h ↦ ⟨h, (hb_iff hc).mp hb⟩) (fun h ↦ ⟨h, (hb_iff hc).mp hb⟩), ?_⟩
      rintro (⟨hj, hb⟩ | ⟨hj, hb⟩) <;>
        [have hc := (cycAdj_iff_eq_cycSucc_or_cycPred ht i j).mpr (.inl hj);
          have hc := (cycAdj_iff_eq_cycSucc_or_cycPred ht i j).mpr (.inr hj)] <;>
        exact ⟨hc, (hb_iff hc).mpr hb⟩), hF_card]
  · let v₀ : Fin (2 * t) × Fin 3 := (⟨0, by omega⟩, 0)
    let v₁ : Fin (2 * t) × Fin 3 := (⟨1, by omega⟩, 0)
    let v₂ : Fin (2 * t) × Fin 3 := (⟨2, by omega⟩, 0)
    let v₃ : Fin (2 * t) × Fin 3 := (⟨1, by omega⟩, 1)
    have h01 : (c6CycleGluing t).Adj v₀ v₁ :=
      ⟨cycAdj_iff.mpr ⟨by simp [v₀, v₁, Fin.ext_iff],
        .inl (Nat.mod_eq_of_lt (by omega : 1 < 2 * t))⟩, .inl ⟨⟨0, rfl⟩, .inl rfl⟩⟩
    have h12 : (c6CycleGluing t).Adj v₁ v₂ :=
      ⟨cycAdj_iff.mpr ⟨by simp [v₁, v₂, Fin.ext_iff],
        .inl (Nat.mod_eq_of_lt (by omega : 2 < 2 * t))⟩, .inr ⟨⟨1, rfl⟩, .inl rfl⟩⟩
    have h23 : (c6CycleGluing t).Adj v₂ v₃ :=
      ⟨cycAdj_iff.mpr ⟨by simp [v₂, v₃, Fin.ext_iff],
        .inr (Nat.mod_eq_of_lt (by omega : 2 < 2 * t))⟩, .inl ⟨⟨1, rfl⟩, .inr rfl⟩⟩
    have h30 : (c6CycleGluing t).Adj v₃ v₀ :=
      ⟨cycAdj_iff.mpr ⟨by simp [v₃, v₀, Fin.ext_iff],
        .inr (Nat.mod_eq_of_lt (by omega : 1 < 2 * t))⟩, .inr ⟨⟨0, rfl⟩, .inr rfl⟩⟩
    let tailW : (c6CycleGluing t).Walk v₁ v₀ := .cons h12 (.cons h23 (.cons h30 .nil))
    exact ((SimpleGraph.Walk.cons_isCycle_iff tailW h01).mpr
      ⟨SimpleGraph.Walk.IsPath.mk' (by simp [tailW, v₀, v₁, v₂, v₃, Prod.ext_iff, Fin.ext_iff]),
        by simp [tailW, v₀, v₁, v₂, v₃, Prod.ext_iff, Fin.ext_iff]⟩).egirth_le_length

private lemma eq_of_nodup_map {γ δ : Type*} {l : List γ} {f : γ → δ}
    (hn : (l.map f).Nodup) {a b : γ} (ha : a ∈ l) (hb : b ∈ l) (hab : f a = f b) : a = b := by
  classical
  by_contra hne
  have hnd : (f a :: (l.erase a).map f).Nodup := ((List.perm_cons_erase ha).map f).nodup_iff.mp hn
  exact (List.nodup_cons.mp hnd).1
    (hab ▸ List.mem_map_of_mem ((List.mem_erase_of_ne (Ne.symm hne)).mpr hb))
private lemma countP_fst_add_eq_countP_snd_add {V : Type*} [DecidableEq V] {H : SimpleGraph V} :
    ∀ {u w : V} (p : H.Walk u w) (v : V),
      p.darts.countP (fun d ↦ decide (d.fst = v)) + (if w = v then 1 else 0) =
        p.darts.countP (fun d ↦ decide (d.snd = v)) + (if u = v then 1 else 0)
  | _, _, .nil, _ => rfl
  | _, _, .cons _ rest, v => by
    have ih := countP_fst_add_eq_countP_snd_add rest v
    simp only [SimpleGraph.Walk.darts_cons, List.countP_cons, decide_eq_true_eq] at ih ⊢; omega
private lemma countP_flatMap_eq {γ δ : Type*} : ∀ (l : List γ) (f : γ → List δ) (p q : δ → Bool),
    (∀ a ∈ l, (f a).countP p = (f a).countP q) → (l.flatMap f).countP p = (l.flatMap f).countP q
  | [], _, _, _, _ => rfl
  | a :: tl, f, p, q, h => by
    simp only [List.flatMap_cons, List.countP_append, h a (List.mem_cons_self ..),
      countP_flatMap_eq tl f p q (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))]
private lemma card_toFinset_filter_eq_countP {γ : Type*} [DecidableEq γ] :
    ∀ {l : List γ}, l.Nodup → ∀ (P : γ → Prop) [DecidablePred P],
      (l.toFinset.filter P).card = l.countP (fun x ↦ decide (P x))
  | [], _, _, _ => by simp
  | a :: tl, hn, P, _ => by
    obtain ⟨ha, htl⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons, Finset.filter_insert, List.countP_cons]
    by_cases hP : P a
    · simp only [hP, ↓reduceIte, decide_true]
      rw [Finset.card_insert_of_notMem
        (fun hm ↦ ha (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)),
        card_toFinset_filter_eq_countP htl P]
    · simp [hP, card_toFinset_filter_eq_countP htl P]
private lemma exists_balanced_orientation {m k : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] (hH_reg : H.IsRegularOfDegree (2 * k)) :
    ∃ (dirH : Fin m → Fin m → Prop) (_ : DecidableRel dirH),
      (∀ u v, H.Adj u v ↔ dirH u v ∨ dirH v u) ∧ (∀ u v, ¬ (dirH u v ∧ dirH v u)) ∧
      (∀ u, (Finset.univ.filter (dirH u)).card = k ∧
        (Finset.univ.filter (fun w ↦ dirH w u)).card = k) := by
  obtain ⟨nc, _, cyc, hcyc, hdisj, hunion⟩ := SimpleGraph.hasCycleDecomposition_iff.mp
    (SimpleGraph.forall_even_degree_iff_hasCycleDecomposition.mp fun v ↦
      ⟨k, by rw [hH_reg v]; ring⟩)
  let allD : List H.Dart := (List.finRange nc).flatMap (fun s ↦ (cyc s).darts)
  have hall_edges : (allD.map SimpleGraph.Dart.edge).Nodup := by
    rw [List.map_flatMap]
    exact List.nodup_flatMap.mpr ⟨fun s _ ↦ (hcyc s).isTrail.edges_nodup,
      (List.nodup_finRange nc).imp fun hne _ he1 he2 ↦ Set.disjoint_left.mp (hdisj hne) he1 he2⟩
  let pairs : List (Fin m × Fin m) := allD.map SimpleGraph.Dart.toProd
  have hpairs_nodup : pairs.Nodup :=
    (List.Nodup.of_map _ hall_edges).map SimpleGraph.Dart.toProd_injective
  let dirH : Fin m → Fin m → Prop := fun u v ↦ (u, v) ∈ pairs
  have hdir_adj : ∀ {u v}, dirH u v → H.Adj u v := fun hm ↦ by
    obtain ⟨d, _, heq⟩ := List.mem_map.mp hm; have hadj := d.adj
    rwa [show d.fst = _ from congrArg Prod.fst heq, show d.snd = _ from congrArg Prod.snd heq]
      at hadj
  have htot : ∀ u v, H.Adj u v ↔ dirH u v ∨ dirH v u := fun u v ↦ by
    refine ⟨fun huv ↦ ?_, fun h ↦ h.elim hdir_adj fun hvu ↦ (hdir_adj hvu).symm⟩
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hunion.symm ▸ H.mem_edgeSet.mpr huv)
    rw [SimpleGraph.Walk.mem_edgeSet, SimpleGraph.Walk.edges_eq_map_darts] at hs
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp hs
    have hd_all : d ∈ allD := List.mem_flatMap.mpr ⟨s, List.mem_finRange s, hd⟩
    exact (Sym2.eq_iff.mp hde).imp
      (fun ⟨h1, h2⟩ ↦ List.mem_map.mpr ⟨d, hd_all, Prod.ext h1 h2⟩)
      (fun ⟨h1, h2⟩ ↦ List.mem_map.mpr ⟨d, hd_all, Prod.ext h1 h2⟩)
  have hasymm : ∀ u v, ¬ (dirH u v ∧ dirH v u) := fun u v ⟨hm₁, hm₂⟩ ↦ by
    obtain ⟨d₁, hd₁, hp₁⟩ := List.mem_map.mp hm₁; obtain ⟨d₂, hd₂, hp₂⟩ := List.mem_map.mp hm₂
    have he₁ : s(u, v) = d₁.edge := by
      simp [SimpleGraph.Dart.edge, congrArg Prod.fst hp₁, congrArg Prod.snd hp₁]
    have he₂ : s(u, v) = d₂.edge := by
      rw [Sym2.eq_swap]; simp [SimpleGraph.Dart.edge, congrArg Prod.fst hp₂, congrArg Prod.snd hp₂]
    have hd_eq := eq_of_nodup_map hall_edges hd₁ hd₂ (he₁.symm.trans he₂)
    exact (hdir_adj hm₁).ne
      (Prod.mk.inj (hp₁.symm.trans ((congrArg SimpleGraph.Dart.toProd hd_eq).trans hp₂))).1
  refine ⟨dirH, inferInstance, htot, hasymm, fun u ↦ ?_⟩
  let outS := Finset.univ.filter (dirH u); let inS := Finset.univ.filter (fun w ↦ dirH w u)
  have hdisj_oi : Disjoint outS inS := Finset.disjoint_left.mpr fun w h1 h2 ↦
    hasymm u w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hsum_2k : outS.card + inS.card = 2 * k := by
    rw [← Finset.card_union_of_disjoint hdisj_oi,
      show outS ∪ inS = H.neighborFinset u by ext w; simp [outS, inS, ← htot u w]]; exact hH_reg u
  have hc_out : outS.card = (pairs.toFinset.filter (fun p ↦ p.1 = u)).card :=
    Finset.card_bij (fun w _ ↦ (u, w))
      (fun w hw ↦ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (Finset.mem_filter.mp hw).2, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
      (fun ⟨_, b⟩ hp ↦ ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hp).2 ▸ List.mem_toFinset.mp (Finset.mem_filter.mp hp).1⟩,
        Prod.ext (Finset.mem_filter.mp hp).2.symm rfl⟩)
  have hc_in : inS.card = (pairs.toFinset.filter (fun p ↦ p.2 = u)).card :=
    Finset.card_bij (fun w _ ↦ (w, u))
      (fun w hw ↦ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (Finset.mem_filter.mp hw).2, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
      (fun ⟨a, _⟩ hp ↦ ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hp).2 ▸ List.mem_toFinset.mp (Finset.mem_filter.mp hp).1⟩,
        Prod.ext rfl (Finset.mem_filter.mp hp).2.symm⟩)
  have heq_oi : outS.card = inS.card := by
    rw [hc_out, hc_in, card_toFinset_filter_eq_countP hpairs_nodup,
      card_toFinset_filter_eq_countP hpairs_nodup]; simp only [pairs, List.countP_map]
    exact countP_flatMap_eq (List.finRange nc) (fun s ↦ (cyc s).darts) _ _ fun s _ ↦ by
      have hcp := countP_fst_add_eq_countP_snd_add (cyc s) u
      change (cyc s).darts.countP (fun d ↦ decide (d.fst = u)) =
        (cyc s).darts.countP (fun d ↦ decide (d.snd = u)); omega
  change outS.card = k ∧ inS.card = k; omega
private def NonBacktracking {V : Type*} {H : SimpleGraph V} : {u v : V} → H.Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons _ p => u ≠ p.getVert 1 ∧ NonBacktracking p
private lemma exists_isCycle_of_nonBacktracking_not_isPath {V : Type*} {H : SimpleGraph V} :
    ∀ {u v : V} (w : H.Walk u v), NonBacktracking w → ¬ w.IsPath →
      ∃ (x : V) (c : H.Walk x x), c.IsCycle ∧ c.length ≤ w.length
  | _, _, .nil, _, hnp => absurd SimpleGraph.Walk.IsPath.nil hnp
  | u, _, @SimpleGraph.Walk.cons _ _ _ y _ h p, hnb_all, hnp => by
    obtain ⟨hnb1, hnb⟩ := hnb_all; classical
    by_cases hp : p.IsPath
    · have hu : u ∈ p.support := by by_contra hnu; exact hnp (hp.cons hnu)
      cases p with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; exact absurd hu h.ne
      | @cons _ _ _ h₂ r =>
        simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at hnb1
        have hu_r : u ∈ r.support := (List.mem_cons.mp hu).resolve_left h.ne
        obtain ⟨hr_path, hy_not_r⟩ := (SimpleGraph.Walk.cons_isPath_iff h₂ r).mp hp
        let r' := r.takeUntil u hu_r
        have hr'_sub : r'.IsSubwalk r := r.isSubwalk_takeUntil hu_r
        have hy_not_r' : y ∉ r'.support := fun hy ↦ hy_not_r (hr'_sub.support_subset hy)
        have hq_path : (SimpleGraph.Walk.cons h₂ r').IsPath :=
          (SimpleGraph.Walk.isPath_of_isSubwalk hr'_sub hr_path).cons hy_not_r'
        have hnot_edge : s(u, y) ∉ (SimpleGraph.Walk.cons h₂ r').edges := by
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨fun heq ↦ ?_, fun hmem ↦ hy_not_r'
            (SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr
              (.inr ⟨s(u, y), hmem, Sym2.mem_mk_right u y⟩))⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [h.ne rfl, hnb1 rfl]
        have hlen_r' : r'.length ≤ r.length := by
          have happ := congrArg SimpleGraph.Walk.length (r.take_spec hu_r)
          rw [SimpleGraph.Walk.length_append] at happ; dsimp only [r']; omega
        exact ⟨u, .cons h (.cons h₂ r'),
          (SimpleGraph.Walk.cons_isCycle_iff (.cons h₂ r') h).mpr ⟨hq_path, hnot_edge⟩,
          by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · obtain ⟨x, c, hc, hlen⟩ := exists_isCycle_of_nonBacktracking_not_isPath p hnb hp
      exact ⟨x, c, hc, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
private def cyclicLiftGraph {m : ℕ} (t : ℕ) (dirH : Fin m → Fin m → Prop)
    (hirr : ∀ u, ¬ dirH u u) : SimpleGraph (Fin m × Fin (2 * t)) where
  Adj p q := (dirH p.1 q.1 ∧ q.2 = cycSucc p.2) ∨ (dirH q.1 p.1 ∧ p.2 = cycSucc q.2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨hd, _⟩ ↦ hirr p.1 hd) (fun ⟨hd, _⟩ ↦ hirr p.1 hd)⟩
private instance instDecidableRelCyclicLiftGraph {m t : ℕ} (dirH : Fin m → Fin m → Prop)
    [DecidableRel dirH] (hirr : ∀ u, ¬ dirH u u) :
    DecidableRel (cyclicLiftGraph t dirH hirr).Adj := fun p q ↦ inferInstanceAs
  (Decidable ((dirH p.1 q.1 ∧ q.2 = cycSucc p.2) ∨ (dirH q.1 p.1 ∧ p.2 = cycSucc q.2)))
private lemma cyclicLiftGraph_isRegularOfDegree {m k t : ℕ} (ht : 2 ≤ t)
    (dirH : Fin m → Fin m → Prop) [DecidableRel dirH] (hirr : ∀ u, ¬ dirH u u)
    (hcard : ∀ u, (Finset.univ.filter (dirH u)).card = k ∧
      (Finset.univ.filter (fun w ↦ dirH w u)).card = k) :
    (cyclicLiftGraph t dirH hirr).IsRegularOfDegree (2 * k) := fun ⟨u, i⟩ ↦ by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  let S₁ : Finset (Fin m × Fin (2 * t)) :=
    (Finset.univ.filter (dirH u)).map ⟨fun w ↦ (w, cycSucc i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let S₂ : Finset (Fin m × Fin (2 * t)) :=
    (Finset.univ.filter (fun w ↦ dirH w u)).map
      ⟨fun w ↦ (w, cycPred i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz1; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hz2
    exact cycSucc_ne_cycPred ht i (Prod.mk.inj heq).2.symm
  have hunion : Finset.univ.filter ((cyclicLiftGraph t dirH hirr).Adj (u, i)) = S₁ ∪ S₂ := by
    ext ⟨w, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, Finset.mem_union,
      Finset.mem_map]
    change ((dirH u w ∧ j = cycSucc i) ∨ (dirH w u ∧ i = cycSucc j)) ↔ _
    refine ⟨?_, ?_⟩
    · rintro (⟨hd, rfl⟩ | ⟨hd, hij⟩)
      · exact .inl ⟨w, hd, rfl⟩
      · have hj : j = cycPred i := by rw [hij, cycPred_cycSucc ht j]
        exact .inr ⟨w, hd, hj ▸ rfl⟩
    · rintro (⟨_, hd, heq⟩ | ⟨_, hd, heq⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      · exact .inl ⟨hd, rfl⟩
      · exact .inr ⟨hd, (cycSucc_cycPred ht i).symm⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    (hcard u).1, (hcard u).2]; omega
private lemma cyclicLiftGraph_egirth_ge {m g t : ℕ} (ht : 2 ≤ t)
    (H : SimpleGraph (Fin m)) (hH_girth : ((g + 1 : ℕ) : ℕ∞) ≤ H.egirth)
    (dirH : Fin m → Fin m → Prop) (hirr : ∀ u, ¬ dirH u u)
    (hdir_adj : ∀ {u v}, dirH u v → H.Adj u v) (hasymm : ∀ u v, ¬ (dirH u v ∧ dirH v u)) :
    ((g + 1 : ℕ) : ℕ∞) ≤ (cyclicLiftGraph t dirH hirr).egirth := by
  let G := cyclicLiftGraph t dirH hirr
  let projHom : G →g H :=
    { toFun := Prod.fst
      map_rel' := fun h ↦ h.elim (fun ⟨hd, _⟩ ↦ hdir_adj hd) (fun ⟨hd, _⟩ ↦ (hdir_adj hd).symm) }
  have huniq : ∀ {u v : Fin m} {i₁ j i₂ : Fin (2 * t)},
      G.Adj (u, i₁) (v, j) → G.Adj (v, j) (u, i₂) → i₁ = i₂ := by
    intro u v i₁ j i₂ h1 h2
    rcases h1 with ⟨huv, rfl⟩ | ⟨hvu, hi₁⟩ <;> rcases h2 with ⟨hvu', hi₂⟩ | ⟨huv', hji₂⟩
    · exact absurd ⟨huv, hvu'⟩ (hasymm u v)
    · dsimp only at hji₂; rw [← cycPred_cycSucc ht i₁, hji₂, cycPred_cycSucc ht i₂]
    · exact hi₁.trans hi₂.symm
    · exact absurd ⟨huv', hvu⟩ (hasymm u v)
  have hnb_map : ∀ {a b : Fin m × Fin (2 * t)} (w : G.Walk a b),
      w.IsTrail → NonBacktracking (w.map projHom) := by
    intro a b w; induction w with
    | nil => intro _; trivial
    | @cons p q _ h₁ rest ih =>
      intro htr; obtain ⟨htr_rest, hnot_e⟩ := (SimpleGraph.Walk.isTrail_cons h₁ rest).mp htr
      refine ⟨?_, ih htr_rest⟩
      rw [show (rest.map projHom).getVert 1 = (rest.getVert 1).1 by cases rest <;> simp [projHom]]
      cases rest with
      | nil => exact (projHom.map_rel h₁).ne
      | @cons _ z _ h₂ _ =>
        simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]; intro hpz
        have hi_eq : p.2 = z.2 := huniq h₁ (by change G.Adj q (z.1, z.2) at h₂; rwa [← hpz] at h₂)
        exact hnot_e (by simp [Prod.ext hpz hi_eq, Sym2.eq_swap])
  refine SimpleGraph.le_egirth.mpr fun p w hw ↦ ?_
  have hnot_path : ¬ (w.map projHom).IsPath := by
    rw [SimpleGraph.Walk.isPath_iff_nil, SimpleGraph.Walk.not_nil_iff_lt_length,
      SimpleGraph.Walk.length_map]; exact lt_of_lt_of_le (by omega) hw.three_le_length
  obtain ⟨_, c, hc, hclen⟩ := exists_isCycle_of_nonBacktracking_not_isPath (w.map projHom)
    (hnb_map w hw.isTrail) hnot_path
  rw [SimpleGraph.Walk.length_map] at hclen
  exact hH_girth.trans (hc.egirth_le_length.trans (Nat.cast_le.mpr hclen))
private lemma erdosSachsBound_le_pow_three_mul {k g : ℕ} (hk : 2 ≤ k) (hg : 3 ≤ g) :
    SimpleGraph.erdosSachsBound (2 * k) (g + 1) ≤ k ^ (3 * g) := by
  rw [SimpleGraph.erdosSachsBound_def, show g + 1 - 2 = g - 1 by omega]
  have h2k : 2 * k - 1 ≤ k ^ 2 := (Nat.sub_le (2 * k) 1).trans (by nlinarith)
  have hsum : ∑ i ∈ Finset.Icc 1 (g - 1), (2 * k - 1) ^ i ≤ (g - 1) * k ^ (2 * (g - 1)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ k ^ (2 * (g - 1))) fun i hi ↦ ?_).trans_eq ?_
    · have hi_le : i ≤ g - 1 := (Finset.mem_Icc.mp hi).2
      exact (Nat.pow_le_pow_left h2k i).trans
        ((pow_mul k 2 i).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    · rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 1
  have hcoef : 4 * (g - 1) ≤ k ^ (g + 2) :=
    (show 4 * (g - 1) ≤ 4 * 2 ^ g by have := g.lt_two_pow_self; omega).trans
      ((show 4 * 2 ^ g = 2 ^ (g + 2) by ring).trans_le (Nat.pow_le_pow_left hk (g + 2)))
  calc 4 * ∑ i ∈ Finset.Icc 1 (g - 1), (2 * k - 1) ^ i
      ≤ (4 * (g - 1)) * k ^ (2 * (g - 1)) := by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hsum
    _ ≤ k ^ (g + 2) * k ^ (2 * (g - 1)) := Nat.mul_le_mul_right _ hcoef
    _ = k ^ (3 * g) := by rw [← pow_add]; congr 1; omega
private lemma exists_lift_witness {m k g t : ℕ} (hk : 2 ≤ k) (hg : 3 ≤ g) (ht : 2 ≤ t)
    (hm_pos : 0 < m) (hm_le : m ≤ SimpleGraph.erdosSachsBound (2 * k) (g + 1))
    (H : SimpleGraph (Fin m)) (hH_girth : ((g + 1 : ℕ) : ℕ∞) ≤ H.egirth)
    (dirH : Fin m → Fin m → Prop) [DecidableRel dirH]
    (htot : ∀ u v, H.Adj u v ↔ dirH u v ∨ dirH v u) (hasymm : ∀ u v, ¬ (dirH u v ∧ dirH v u))
    (hcard : ∀ u, (Finset.univ.filter (dirH u)).card = k ∧
      (Finset.univ.filter (fun w ↦ dirH w u)).card = k) :
    ∃ (G : SimpleGraph (Fin m × Fin (2 * t))) (_ : DecidableRel G.Adj)
      (x y : Fin m × Fin (2 * t)),
      G.IsRegularOfDegree (2 * k) ∧ ((g + 1 : ℕ) : ℕ∞) ≤ G.egirth ∧ G.Reachable x y ∧
      G.dist x y = t ∧ (k : ℝ) ^ t / (SimpleGraph.erdosSachsBound (2 * k) (g + 1) : ℝ) ≤
        (shortestPathCount (Graph.ofSimpleGraph G) x y : ℝ) ∧
      (3 * g ≤ t → (k : ℝ) ^ ((t : ℝ) - 3 * (g : ℝ)) ≤
        (shortestPathCount (Graph.ofSimpleGraph G) x y : ℝ)) := by
  have hirr : ∀ u, ¬ dirH u u := fun u h ↦ H.loopless.irrefl u ((htot u u).mpr (Or.inl h))
  let G := cyclicLiftGraph t dirH hirr
  have hG_reg := cyclicLiftGraph_isRegularOfDegree ht dirH hirr hcard
  have hG_girth := cyclicLiftGraph_egirth_ge ht H hH_girth dirH hirr
    (fun h ↦ (htot _ _).mpr (Or.inl h)) hasymm
  let outSet : Fin m → Finset (Fin m) := fun u ↦ Finset.univ.filter (dirH u)
  let outEquiv : ∀ u : Fin m, Fin k ≃ {w : Fin m // w ∈ outSet u} := fun u ↦
    Fintype.equivOfCardEq ((Fintype.card_fin k).trans ((hcard u).1.symm.trans
      (Fintype.card_coe (outSet u)).symm))
  let u₀ : Fin m := ⟨0, hm_pos⟩
  let fwdVert : (Fin t → Fin k) → ℕ → Fin m := fun σ ↦
    Nat.rec u₀ fun s prev ↦ if hs : s < t then (outEquiv prev (σ ⟨s, hs⟩)).1 else u₀
  let fwdSeq : (Fin t → Fin k) → Fin (t + 1) → Fin m × Fin (2 * t) := fun σ j ↦
    (fwdVert σ j.1, ⟨j.1, by omega⟩)
  have hstep_eq : ∀ (σ : Fin t → Fin k) (i : Fin t),
      fwdVert σ (i.1 + 1) = (outEquiv (fwdVert σ i.1) (σ i)).1 := fun σ i ↦ by
    dsimp only [fwdVert]; split_ifs with hs; exacts [rfl, (hs i.2).elim]
  have hfwd_adj : ∀ (σ : Fin t → Fin k) (i : Fin t),
      G.Adj (fwdSeq σ i.castSucc) (fwdSeq σ i.succ) := fun σ i ↦ .inl
    ⟨by dsimp only [fwdSeq, Fin.val_castSucc, Fin.val_succ]; rw [hstep_eq σ i]
        exact (Finset.mem_filter.mp (outEquiv _ (σ i)).2).2,
      Fin.ext (by simp [fwdSeq, cycSucc_def, Nat.mod_eq_of_lt (by omega : i.1 + 1 < 2 * t)])⟩
  classical
  let fiber (v : Fin m) : Finset (Fin t → Fin k) :=
    @Finset.filter (Fin t → Fin k) (fun σ ↦ fwdVert σ t = v) (Classical.decPred _) Finset.univ
  have hmem_fiber : ∀ {v σ}, σ ∈ fiber v ↔ fwdVert σ t = v := by simp [fiber]
  have hpig : ∃ v : Fin m, k ^ t ≤ m * (fiber v).card := by
    by_contra! hlt
    have hsum_eq : ∑ v : Fin m, (fiber v).card = k ^ t := by
      have hc := Finset.card_biUnion (s := (Finset.univ : Finset (Fin m))) (t := fiber)
        (fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun σ h1 h2 ↦
          hne ((hmem_fiber.mp h1).symm.trans (hmem_fiber.mp h2)))
      rw [show (Finset.univ : Finset (Fin m)).biUnion fiber = Finset.univ by
        ext σ; simp [hmem_fiber]] at hc; simpa using hc.symm
    have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨u₀, Finset.mem_univ u₀⟩ fun v _ ↦ hlt v
    rw [← Finset.mul_sum, hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_lt; exact lt_irrefl _ hsum_lt
  obtain ⟨v, hv_card⟩ := hpig; let F : Finset (Fin t → Fin k) := fiber v
  have hF_pos : 0 < F.card := by
    have := Nat.pow_pos (n := t) (by omega : 0 < k)
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hv_card; omega
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp hF_pos
  let x₀ : Fin m × Fin (2 * t) := (u₀, ⟨0, by omega⟩)
  let y₀ : Fin m × Fin (2 * t) := (v, ⟨t, by omega⟩)
  have hend_eq : ∀ σ ∈ F, fwdSeq σ (Fin.last t) = y₀ := fun σ hσ ↦ Prod.ext (hmem_fiber.mp hσ) rfl
  let p₀ : G.Walk x₀ y₀ := (walkOfFin t (fwdSeq σ₀) (hfwd_adj σ₀)).copy rfl (hend_eq σ₀ hσ₀)
  have hrG : G.Reachable x₀ y₀ := ⟨p₀⟩
  have hdist : G.dist x₀ y₀ = t := by
    refine le_antisymm ((SimpleGraph.dist_le p₀).trans_eq
      (by rw [SimpleGraph.Walk.length_copy, length_walkOfFin])) ?_
    obtain ⟨q, _, hq⟩ := hrG.exists_path_of_dist
    let q_sw : (SimpleGraph.comap Prod.swap G).Walk (⟨0, by omega⟩, u₀) (⟨t, by omega⟩, v) :=
      q.map { toFun := Prod.swap, map_rel' := fun h ↦ by simpa using h }
    have hcd := cycDist_le_walk_length (S := SimpleGraph.comap Prod.swap G)
      (fun a b hab ↦ (cycAdj_iff_eq_cycSucc_or_cycPred ht a.1 b.1).mpr <| hab.imp And.right
        fun ⟨_, hb⟩ ↦ (cycPred_cycSucc ht b.1).symm.trans (congrArg cycPred hb.symm)) q_sw
    have hc0 : cycDist (⟨0, by omega⟩ : Fin (2 * t)) = 0 := by simp [cycDist_def]
    have hct : cycDist (⟨t, by omega⟩ : Fin (2 * t)) = t := by rw [cycDist_def]; dsimp only; omega
    rw [hc0, hct, zero_add] at hcd; simpa [q_sw, hq] using hcd
  have hcard_le_spc : F.card ≤ shortestPathCount (Graph.ofSimpleGraph G) x₀ y₀ := by
    let mkW : {σ // σ ∈ F} → G.Walk x₀ y₀ := fun ⟨σ, hσ⟩ ↦
      (walkOfFin t (fwdSeq σ) (hfwd_adj σ)).copy rfl (hend_eq σ hσ)
    have hmkW_inj : Function.Injective mkW := by
      rintro ⟨σ₁, _⟩ ⟨σ₂, _⟩ hw; apply Subtype.ext; funext i
      have hgv : ∀ s : Fin (t + 1), fwdVert σ₁ s.1 = fwdVert σ₂ s.1 := fun s ↦ by
        have hv' := congrArg (fun w ↦ (w.getVert s.1).1) hw; dsimp only [mkW] at hv'
        rwa [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_copy,
          getVert_walkOfFin, getVert_walkOfFin] at hv'
      have hprev := hgv i.castSucc; have hnext := hgv i.succ
      simp only [Fin.val_castSucc] at hprev; simp only [Fin.val_succ] at hnext
      rw [hstep_eq σ₁ i, hstep_eq σ₂ i, hprev] at hnext
      exact (outEquiv _).injective (Subtype.ext hnext)
    simpa using le_shortestPathCount_of_injective_walks G hG_reg hdist mkW hmkW_inj
      (fun ⟨σ, _⟩ ↦ by dsimp only [mkW]; rw [SimpleGraph.Walk.length_copy, length_walkOfFin])
  have hnat_bound : k ^ t ≤ SimpleGraph.erdosSachsBound (2 * k) (g + 1) *
      shortestPathCount (Graph.ofSimpleGraph G) x₀ y₀ :=
    hv_card.trans ((Nat.mul_le_mul_left m hcard_le_spc).trans (Nat.mul_le_mul_right _ hm_le))
  have hes_pos : (0 : ℝ) < (SimpleGraph.erdosSachsBound (2 * k) (g + 1) : ℝ) :=
    Nat.cast_pos.mpr (SimpleGraph.erdosSachsBound_pos (by omega) (by omega))
  have hdiv_le : (k : ℝ) ^ t / (SimpleGraph.erdosSachsBound (2 * k) (g + 1) : ℝ) ≤
      (shortestPathCount (Graph.ofSimpleGraph G) x₀ y₀ : ℝ) := by
    rw [div_le_iff₀ hes_pos, mul_comm]; exact_mod_cast hnat_bound
  refine ⟨G, inferInstance, x₀, y₀, hG_reg, hG_girth, hrG, hdist, hdiv_le, fun h3gt ↦ ?_⟩
  have hes_le_pow : (SimpleGraph.erdosSachsBound (2 * k) (g + 1) : ℝ) ≤ (k : ℝ) ^ (3 * g) := by
    exact_mod_cast erdosSachsBound_le_pow_three_mul hk hg
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrpow_eq : (k : ℝ) ^ ((t : ℝ) - 3 * (g : ℝ)) = (k : ℝ) ^ t / (k : ℝ) ^ (3 * g) := by
    rw [show (t : ℝ) - 3 * (g : ℝ) = ((t - 3 * g : ℕ) : ℝ) by
        rw [Nat.cast_sub h3gt, Nat.cast_mul, Nat.cast_ofNat],
      Real.rpow_natCast, eq_div_iff (pow_ne_zero _ hk_pos.ne'), ← pow_add, Nat.sub_add_cancel h3gt]
  exact (hrpow_eq.trans_le (div_le_div_of_nonneg_left (by positivity) hes_pos hes_le_pow)).trans
    hdiv_le

/-- **Repaired large-girth construction via cyclic `C_{2t}`-lift of Erdős–Sachs**: for `k ≥ 2`,
`g ≥ 3`, and `t ≥ 2`, there exist `0 < m ≤ erdosSachsBound (2 * k) (g + 1)` and a `(2 * k)`-regular
graph `G` of girth `≥ g + 1` with a distance-`t` pair having `≥ k^t / erdosSachsBound (2*k) (g+1)`
shortest paths (and `≥ k^(t - 3*g)` when `3 * g ≤ t`). -/
theorem exists_large_girth_many_shortest_paths {k g t : ℕ}
    (hk : 2 ≤ k) (hg : 3 ≤ g) (ht : 2 ≤ t) :
    ∃ (m : ℕ), 0 < m ∧ m ≤ SimpleGraph.erdosSachsBound (2 * k) (g + 1) ∧
      ∃ (G : SimpleGraph (Fin m × Fin (2 * t))) (_ : DecidableRel G.Adj)
        (x y : Fin m × Fin (2 * t)),
        G.IsRegularOfDegree (2 * k) ∧ ((g + 1 : ℕ) : ℕ∞) ≤ G.egirth ∧
        G.Reachable x y ∧ G.dist x y = t ∧
        (k : ℝ) ^ t / (SimpleGraph.erdosSachsBound (2 * k) (g + 1) : ℝ) ≤
          (shortestPathCount (Graph.ofSimpleGraph G) x y : ℝ) ∧
        (3 * g ≤ t → (k : ℝ) ^ ((t : ℝ) - 3 * (g : ℝ)) ≤
          (shortestPathCount (Graph.ofSimpleGraph G) x y : ℝ)) := by
  obtain ⟨m, hm_pos, hm_le, H, hDecH, hH_reg, hH_girth⟩ :=
    SimpleGraph.exists_erdos_sachs (k := 2 * k) (ℓ := g + 1) (by omega) (by omega)
  obtain ⟨dirH, decDir, htot, hasymm, hcard⟩ := @exists_balanced_orientation m k H hDecH hH_reg
  exact ⟨m, hm_pos, hm_le, @exists_lift_witness m k g t hk hg ht hm_pos hm_le H hH_girth
    dirH decDir htot hasymm hcard⟩

end LargeGirth

end Papers.arxiv_2311_10014

end
