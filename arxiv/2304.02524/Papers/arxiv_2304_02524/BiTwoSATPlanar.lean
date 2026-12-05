module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.BiTwoSATEdgeGadget

import Mathlib.Analysis.Convex.Segment
import PaperLib.Topology.JordanCurve.PlanarGraph.ParallelPaths

/-!
# Appendix B.2 (Part 3): Planarity Preservation of `toBiTwoSAT` and Lemma 13b

Establishes multi-edge bipartite gadget planarity, the incidence-graph isomorphism for
`toBiTwoSAT r φ`, and **Lemma 13b** (, `qpl_paper.tex:679–696`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM Set Function
open scoped BigOperators

/-! ### 4. Multi-Edge Gadget Replacement (`replaceEdgesByBiGadgetsGraph`) -/

/-- Simultaneously replaces every edge in `edges` with a length-`5` bipartite-gadget graph. -/
def replaceEdgesByBiGadgetsGraph {V : Type*} (G : _root_.SimpleGraph V) (edges : List (V × V))
    (r : ℕ) : _root_.SimpleGraph (V ⊕ (Fin edges.length × BiGadgetVert r)) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ ∀ p ∈ edges, s(x, y) ≠ s(p.1, p.2)
    | Sum.inl x, Sum.inr (q, Sum.inl k) =>
        (x = edges[q.1].1 ∧ k.1 = 0) ∨ (x = edges[q.1].2 ∧ k.1 = 5)
    | Sum.inr (q, Sum.inl k), Sum.inl x =>
        (x = edges[q.1].1 ∧ k.1 = 0) ∨ (x = edges[q.1].2 ∧ k.1 = 5)
    | Sum.inl _, Sum.inr (_, Sum.inr _) => False
    | Sum.inr (_, Sum.inr _), Sum.inl _ => False
    | Sum.inr (q₁, Sum.inl k₁), Sum.inr (q₂, Sum.inl k₂) =>
        q₁ = q₂ ∧ (k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1)
    | Sum.inr (q₁, Sum.inl k), Sum.inr (q₂, Sum.inr (h, _, b)) =>
        q₁ = q₂ ∧ b = false ∧ k.1 = 2 * h.1 + 1
    | Sum.inr (q₁, Sum.inr (h, _, b)), Sum.inr (q₂, Sum.inl k) =>
        q₁ = q₂ ∧ b = false ∧ k.1 = 2 * h.1 + 1
    | Sum.inr (q₁, Sum.inr (h₁, t₁, b₁)), Sum.inr (q₂, Sum.inr (h₂, t₂, b₂)) =>
        q₁ = q₂ ∧ h₁ = h₂ ∧ t₁ = t₂ ∧ b₁ ≠ b₂
  symm := ⟨by
    rintro (x | ⟨q₁, k₁ | p₁⟩) (y | ⟨q₂, k₂ | p₂⟩) h
    · exact ⟨h.1.symm, fun p hp heq ↦ h.2 p hp (Sym2.eq_swap.trans heq)⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2⟩
    · exact h
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | ⟨_, k | _⟩) h
    · exact G.loopless.irrefl x h.1
    · have := h.2; omega
    · exact h.2.2.2 rfl⟩

private lemma replaceEdgesByBiGadgetsGraph_adj_inl_inl {V : Type*} (G : _root_.SimpleGraph V)
    (edges : List (V × V)) (r : ℕ) (x y : V) :
    (replaceEdgesByBiGadgetsGraph G edges r).Adj (Sum.inl x) (Sum.inl y) ↔
      G.Adj x y ∧ ∀ p ∈ edges, s(x, y) ≠ s(p.1, p.2) := Iff.rfl

private lemma replaceEdgesByBiGadgetsGraph_adj_inl_inr_inl {V : Type*} (G : _root_.SimpleGraph V)
    (edges : List (V × V)) (r : ℕ) (x : V) (q : Fin edges.length) (k : Fin 6) :
    (replaceEdgesByBiGadgetsGraph G edges r).Adj (Sum.inl x) (Sum.inr (q, Sum.inl k)) ↔
      (x = edges[q.1].1 ∧ k.1 = 0) ∨ (x = edges[q.1].2 ∧ k.1 = 5) := Iff.rfl

private lemma replaceEdgesByBiGadgetsGraph_adj_inl_inr_inr {V : Type*} (G : _root_.SimpleGraph V)
    (edges : List (V × V)) (r : ℕ) (x : V) (q : Fin edges.length) (p : Fin 3 × Fin r × Bool) :
    (replaceEdgesByBiGadgetsGraph G edges r).Adj (Sum.inl x) (Sum.inr (q, Sum.inr p)) ↔
      False := Iff.rfl

private lemma replaceEdgesByBiGadgetsGraph_adj_inr_inl_inl {V : Type*} (G : _root_.SimpleGraph V)
    (edges : List (V × V)) (r : ℕ) (q : Fin edges.length) (k : Fin 6) (x : V) :
    (replaceEdgesByBiGadgetsGraph G edges r).Adj (Sum.inr (q, Sum.inl k)) (Sum.inl x) ↔
      (x = edges[q.1].1 ∧ k.1 = 0) ∨ (x = edges[q.1].2 ∧ k.1 = 5) := Iff.rfl

private lemma replaceEdgesByBiGadgetsGraph_adj_inr_inr_inl {V : Type*} (G : _root_.SimpleGraph V)
    (edges : List (V × V)) (r : ℕ) (q : Fin edges.length) (p : Fin 3 × Fin r × Bool) (x : V) :
    (replaceEdgesByBiGadgetsGraph G edges r).Adj (Sum.inr (q, Sum.inr p)) (Sum.inl x) ↔
      False := Iff.rfl

private lemma replaceEdgesByBiGadgetsGraph_adj_inr_inl_inr_inl {V : Type*}
    (G : _root_.SimpleGraph V) (edges : List (V × V)) (r : ℕ)
    (q₁ q₂ : Fin edges.length) (k₁ k₂ : Fin 6) :
    (replaceEdgesByBiGadgetsGraph G edges r).Adj
        (Sum.inr (q₁, Sum.inl k₁)) (Sum.inr (q₂, Sum.inl k₂)) ↔
      q₁ = q₂ ∧ (k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1) := Iff.rfl

private lemma replaceEdgesByBiGadgetsGraph_adj_inr_inl_inr_inr {V : Type*}
    (G : _root_.SimpleGraph V) (edges : List (V × V)) (r : ℕ)
    (q₁ q₂ : Fin edges.length) (k : Fin 6) (h : Fin 3) (t : Fin r) (b : Bool) :
    (replaceEdgesByBiGadgetsGraph G edges r).Adj
        (Sum.inr (q₁, Sum.inl k)) (Sum.inr (q₂, Sum.inr (h, t, b))) ↔
      q₁ = q₂ ∧ b = false ∧ k.1 = 2 * h.1 + 1 := Iff.rfl

private lemma replaceEdgesByBiGadgetsGraph_adj_inr_inr_inr_inl {V : Type*}
    (G : _root_.SimpleGraph V) (edges : List (V × V)) (r : ℕ)
    (q₁ q₂ : Fin edges.length) (h : Fin 3) (t : Fin r) (b : Bool) (k : Fin 6) :
    (replaceEdgesByBiGadgetsGraph G edges r).Adj
        (Sum.inr (q₁, Sum.inr (h, t, b))) (Sum.inr (q₂, Sum.inl k)) ↔
      q₁ = q₂ ∧ b = false ∧ k.1 = 2 * h.1 + 1 := Iff.rfl

private lemma replaceEdgesByBiGadgetsGraph_adj_inr_inr_inr_inr {V : Type*}
    (G : _root_.SimpleGraph V) (edges : List (V × V)) (r : ℕ)
    (q₁ q₂ : Fin edges.length) (h₁ h₂ : Fin 3) (t₁ t₂ : Fin r) (b₁ b₂ : Bool) :
    (replaceEdgesByBiGadgetsGraph G edges r).Adj
        (Sum.inr (q₁, Sum.inr (h₁, t₁, b₁))) (Sum.inr (q₂, Sum.inr (h₂, t₂, b₂))) ↔
      q₁ = q₂ ∧ h₁ = h₂ ∧ t₁ = t₂ ∧ b₁ ≠ b₂ := Iff.rfl

private lemma inc_adj_inl_inr (ψ : DeclaredCNF) (i : Fin ψ.numVars) (c : Fin ψ.formula.length) :
    (incidenceSimpleGraph ψ).Adj (Sum.inl i) (Sum.inr c) ↔
      i.1 ∈ clauseVars ψ.formula[c.1] := Iff.rfl

private def replaceEdgesStepIso {V : Type*} (G : _root_.SimpleGraph V) (p₀ : V × V)
    (tl : List (V × V)) (r : ℕ) :
    replaceEdgeByBiGadgetGraph (replaceEdgesByBiGadgetsGraph G tl r)
      (Sum.inl p₀.1) (Sum.inl p₀.2) r ≃g
    replaceEdgesByBiGadgetsGraph G (p₀ :: tl) r where
  toFun
    | Sum.inl (Sum.inl x) => Sum.inl x
    | Sum.inl (Sum.inr (q, g)) => Sum.inr (q.succ, g)
    | Sum.inr g => Sum.inr (0, g)
  invFun
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr (q, g) =>
        Fin.cases (Sum.inr g) (fun q' ↦ Sum.inl (Sum.inr (q', g))) q
  left_inv := by rintro ((x | ⟨q, g⟩) | g) <;> simp
  right_inv := by
    rintro (x | ⟨q, g⟩)
    · rfl
    · refine Fin.cases ?_ (fun q' ↦ ?_) q <;> simp
  map_rel_iff' := by
    rintro ((x | ⟨q₁, k₁ | ⟨h₁, t₁, b₁⟩⟩) | (k₁ | ⟨h₁, t₁, b₁⟩))
      ((y | ⟨q₂, k₂ | ⟨h₂, t₂, b₂⟩⟩) | (k₂ | ⟨h₂, t₂, b₂⟩)) <;>
      (rw [replaceEdgeByBiGadgetGraph_adj];
        dsimp only [Equiv.coe_fn_mk, replaceEdgesByBiGadgetsGraph])
    · simp only [List.mem_cons, forall_eq_or_imp, ne_eq, Sym2.eq_iff, Sum.inl.injEq]; tauto
    all_goals first
      | (simp; done)
      | exact ⟨fun h ↦ (Fin.succ_ne_zero _ h.1.symm).elim, fun h ↦ by simp at h⟩

private lemma isStraightLinePlanar_replaceEdgesByBiGadgets {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hG : HasStraightLineDrawing G) (r : ℕ) :
    ∀ (edges : List (V × V)),
      (∀ p ∈ edges, G.Adj p.1 p.2) →
      (edges.map fun p ↦ s(p.1, p.2)).Nodup →
      HasStraightLineDrawing (replaceEdgesByBiGadgetsGraph G edges r)
  | [], _, _ => by
    refine (isStraightLinePlanar_iff_of_iso ?_).mp hG
    exact
      { toFun := Sum.inl
        invFun := Sum.elim id (fun p ↦ Fin.elim0 p.1)
        left_inv := fun _ ↦ rfl
        right_inv := by rintro (x | p); exacts [rfl, Fin.elim0 p.1]
        map_rel_iff' := by rintro x y; simp [replaceEdgesByBiGadgetsGraph] }
  | p₀ :: tl, hadj, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := isStraightLinePlanar_replaceEdgesByBiGadgets hG r tl
      (fun p hp ↦ hadj p (List.mem_cons_of_mem _ hp)) hnd.2
    have hadj0 : (replaceEdgesByBiGadgetsGraph G tl r).Adj (Sum.inl p₀.1) (Sum.inl p₀.2) :=
      ⟨hadj p₀ (List.mem_cons_self ..),
       fun p hp heq ↦ hnd.1 (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
    exact (isStraightLinePlanar_iff_of_iso (replaceEdgesStepIso G p₀ tl r)).mp
      (isStraightLinePlanar_replaceEdgeByBiGadget ih hadj0 r)

private lemma isTopologicallyPlanar_replaceEdgesByBiGadgets {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hG : G.IsTopologicallyPlanar) (r : ℕ) :
    ∀ (edges : List (V × V)),
      (∀ p ∈ edges, G.Adj p.1 p.2) →
      (edges.map fun p ↦ s(p.1, p.2)).Nodup →
      (replaceEdgesByBiGadgetsGraph G edges r).IsTopologicallyPlanar
  | [], _, _ => by
    refine (_root_.SimpleGraph.Iso.isTopologicallyPlanar_iff ?_).mp hG
    exact
      { toFun := Sum.inl
        invFun := Sum.elim id (fun p ↦ Fin.elim0 p.1)
        left_inv := fun _ ↦ rfl
        right_inv := by rintro (x | p); exacts [rfl, Fin.elim0 p.1]
        map_rel_iff' := by rintro x y; simp [replaceEdgesByBiGadgetsGraph] }
  | p₀ :: tl, hadj, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := isTopologicallyPlanar_replaceEdgesByBiGadgets hG r tl
      (fun p hp ↦ hadj p (List.mem_cons_of_mem _ hp)) hnd.2
    have hadj0 : (replaceEdgesByBiGadgetsGraph G tl r).Adj (Sum.inl p₀.1) (Sum.inl p₀.2) :=
      ⟨hadj p₀ (List.mem_cons_self ..),
       fun p hp heq ↦ hnd.1 (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
    exact (replaceEdgesStepIso G p₀ tl r).isTopologicallyPlanar_iff.mp
      (isTopologicallyPlanar_replaceEdgeByBiGadget ih hadj0 r)

/-! ### 5. Incidence Graph Isomorphism for `toBiTwoSAT` and Lemma 13b -/

private lemma list_eq_two_of_length_eq_two {α : Type*} (l : List α) (hl : l.length = 2) :
    l = [l[0]'(by omega), l[1]'(by omega)] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hl
  · simp at hl
  · rfl
  · simp at hl

private def biToGad (r : ℕ) (isVar : Bool) (off : Fin (3 + 3 * r)) : BiGadgetVert r :=
  if h3 : off.1 < 3 then
    Sum.inl ⟨2 * off.1 + (if isVar then 1 else 0), by cases isVar <;> simp <;> omega⟩
  else
    have hr0 : 0 < r := by have := off.2; omega
    let rem := off.1 - 3
    have hrem : rem < 3 * r := by have := off.2; omega
    Sum.inr (⟨rem / r, (Nat.div_lt_iff_lt_mul hr0).mpr (by linarith)⟩,
      ⟨rem % r, Nat.mod_lt _ hr0⟩, isVar)

private def biFromGad (r : ℕ) : BiGadgetVert r → Bool × Fin (3 + 3 * r)
  | Sum.inl k => (decide (k.1 % 2 = 1), ⟨k.1 / 2, by omega⟩)
  | Sum.inr (h, t, b) => (b, ⟨3 + h.1 * r + t.1, by nlinarith [h.2, t.2]⟩)

private lemma biFromGad_toGad (r : ℕ) (isVar : Bool) (off : Fin (3 + 3 * r)) :
    biFromGad r (biToGad r isVar off) = (isVar, off) := by
  dsimp only [biToGad]
  by_cases h3 : off.1 < 3
  · rw [dite_eq_left h3]; dsimp only [biFromGad]
    cases isVar
    · refine Prod.ext (by simp) (Fin.ext (by simp))
    · refine Prod.ext (by simp) (Fin.ext (by dsimp only; simp; omega))
  · rw [dite_eq_right h3]; dsimp only [biFromGad]
    refine Prod.ext rfl (Fin.ext ?_)
    dsimp only
    have hdiv := Nat.div_add_mod (off.1 - 3) r
    have hmul : r * ((off.1 - 3) / r) = ((off.1 - 3) / r) * r := mul_comm _ _
    omega

private lemma biToGad_fromGad (r : ℕ) (g : BiGadgetVert r) :
    biToGad r (biFromGad r g).1 (biFromGad r g).2 = g := by
  rcases g with k | ⟨h, t, b⟩
  · dsimp only [biFromGad, biToGad]
    have hlt3 : k.1 / 2 < 3 := by omega
    rw [dite_eq_left hlt3]
    congr 1; ext; dsimp only
    by_cases hp : k.1 % 2 = 1 <;> simp [hp] <;> omega
  · dsimp only [biFromGad, biToGad]
    have hn3 : ¬ (3 + h.1 * r + t.1 < 3) := by omega
    rw [dite_eq_right hn3]
    have hr0 : 0 < r := by omega
    have hsub : 3 + h.1 * r + t.1 - 3 = t.1 + r * h.1 := by
      rw [add_assoc, Nat.add_sub_cancel_left]; ring
    have hd : (3 + h.1 * r + t.1 - 3) / r = h.1 := by
      rw [hsub, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_zero_iff.mpr (Or.inr t.2), zero_add]
    have hm : (3 + h.1 * r + t.1 - 3) % r = t.1 := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]
    congr 1; refine Prod.ext (Fin.ext hd) (Prod.ext (Fin.ext hm) rfl)

private lemma biExtraClausesFor_length (n r : ℕ) (pol : Bool) (l₁ : Literal ℕ) (q : ℕ) :
    (biExtraClausesFor n r pol l₁ q).length = 3 + 3 * r := by
  simp [biExtraClausesFor_eq_append]; omega

private lemma biExtraClausesFor_clauseVars (n r : ℕ) (pol : Bool) (l₁ : Literal ℕ) (q : ℕ)
    (off : Fin (3 + 3 * r)) :
    clauseVars ((biExtraClausesFor n r pol l₁ q)[off.1]'(by
      rw [biExtraClausesFor_length]; exact off.2)) =
    if off.1 = 0 then [l₁.1, biBaseVar n r q]
    else if off.1 = 1 then [biBaseVar n r q, biBaseVar n r q + 1]
    else if off.1 = 2 then [biBaseVar n r q + 1, biBaseVar n r q + 2]
    else if off.1 < 3 + r then [biBaseVar n r q, biBaseVar n r q + off.1]
    else if off.1 < 3 + 2 * r then [biBaseVar n r q + 1, biBaseVar n r q + off.1]
    else [biBaseVar n r q + 2, biBaseVar n r q + off.1] := by
  have hlt : off.1 < (biExtraClausesFor n r pol l₁ q).length := by
    rw [biExtraClausesFor_length]; exact off.2
  have hopt : ∀ c : Clause ℕ, (biExtraClausesFor n r pol l₁ q)[off.1]? = some c →
      (biExtraClausesFor n r pol l₁ q)[off.1]'hlt = c := fun c hc ↦
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hc)
  set va := biBaseVar n r q
  by_cases h0 : off.1 = 0
  · have hc := hopt [l₁, (va, pol)] (by simp [biExtraClausesFor_eq_append, h0, va])
    rw [hc]; simp [h0, va]
  · by_cases h1 : off.1 = 1
    · have hc := hopt [(va, pol), (va + 1, pol)] (by simp [biExtraClausesFor_eq_append, h1, va])
      rw [hc]; simp [h1, va]
    · by_cases h2 : off.1 = 2
      · have hc := hopt [(va + 1, pol), (va + 2, pol)]
          (by simp [biExtraClausesFor_eq_append, h2, va])
        rw [hc]; simp [h2, va]
      · by_cases ha : off.1 < 3 + r
        · have hget : (biExtraClausesFor n r pol l₁ q)[off.1]? =
              some [(va, pol), (va + off.1, pol)] := by
            rw [biExtraClausesFor_eq_append]; dsimp only
            rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp; omega),
              List.getElem?_eq_getElem (by simp; omega)]
            simp only [List.length_cons, List.length_nil, List.getElem_map, List.getElem_range,
              Option.some.injEq, List.cons.injEq, Prod.mk.injEq, and_true]
            omega
          rw [hopt _ hget]; simp [h0, h1, h2, ha, va]
        · by_cases hy : off.1 < 3 + 2 * r
          · have hget : (biExtraClausesFor n r pol l₁ q)[off.1]? =
                some [(va + 1, pol), (va + off.1, pol)] := by
              rw [biExtraClausesFor_eq_append]; dsimp only
              rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_append_right (by simp; omega),
                List.getElem?_eq_getElem (by simp; omega)]
              simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
                List.length_range, List.getElem_map, List.getElem_range,
                Option.some.injEq, List.cons.injEq, Prod.mk.injEq, and_true]
              omega
            rw [hopt _ hget]; simp [h0, h1, h2, ha, hy, va]
          · have hget : (biExtraClausesFor n r pol l₁ q)[off.1]? =
                some [(va + 2, pol), (va + off.1, pol)] := by
              have hoff_lt := off.2
              rw [biExtraClausesFor_eq_append]; dsimp only
              rw [List.getElem?_append_right (by simp; omega),
                List.getElem?_eq_getElem (by simp; omega)]
              simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
                List.length_range, List.getElem_map, List.getElem_range,
                Option.some.injEq, List.cons.injEq, Prod.mk.injEq, and_true]
              omega
            rw [hopt _ hget]; simp [h0, h1, h2, ha, hy, va]

private lemma biBlock_eq_iff (n r qv qc : ℕ) (offv : Fin (3 + 3 * r)) (u : ℕ)
    (hu : u < 3 + 3 * r) :
    n + qv * (3 + 3 * r) + offv.1 = biBaseVar n r qc + u ↔ qv = qc ∧ offv.1 = u := by
  rw [biBaseVar_eq_add]
  constructor
  · intro heq
    have hB_pos : 0 < 3 + 3 * r := by omega
    have hsub : offv.1 + (3 + 3 * r) * qv = u + (3 + 3 * r) * qc := by
      rw [mul_comm _ qv, mul_comm _ qc]; omega
    have hd1 := congrArg (· / (3 + 3 * r)) hsub
    have hm1 := congrArg (· % (3 + 3 * r)) hsub
    rw [Nat.add_mul_div_left _ _ hB_pos, Nat.div_eq_zero_iff.mpr (Or.inr offv.2),
      zero_add, Nat.add_mul_div_left _ _ hB_pos, Nat.div_eq_zero_iff.mpr (Or.inr hu),
      zero_add] at hd1
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt offv.2,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu] at hm1
    exact ⟨hd1, hm1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma biIncidence_gad_extra {V : Type*} {G : _root_.SimpleGraph V}
    {edges : List (V × V)} (n r : ℕ) (pol : Bool) (l₀ : Literal ℕ) (hl0 : l₀.1 < n)
    (qv qc : Fin edges.length) (offv offc : Fin (3 + 3 * r)) :
    n + qv.1 * (3 + 3 * r) + offv.1 ∈
        clauseVars ((biExtraClausesFor n r pol l₀ qc.1)[offc.1]'(by
          rw [biExtraClausesFor_length]; exact offc.2)) ↔
      (replaceEdgesByBiGadgetsGraph G edges r).Adj
        (Sum.inr (qv, biToGad r true offv)) (Sum.inr (qc, biToGad r false offc)) := by
  rw [biExtraClausesFor_clauseVars]
  have hblk_eq : ∀ u < 3 + 3 * r,
      n + qv.1 * (3 + 3 * r) + offv.1 = biBaseVar n r qc.1 + u ↔ qv = qc ∧ offv.1 = u :=
    fun u hu ↦ (biBlock_eq_iff n r qv.1 qc.1 offv u hu).trans
      ⟨fun ⟨h1, h2⟩ ↦ ⟨Fin.ext h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨congrArg Fin.val h1, h2⟩⟩
  have hblk_eq0 : n + qv.1 * (3 + 3 * r) + offv.1 = biBaseVar n r qc.1 ↔ qv = qc ∧ offv.1 = 0 := by
    simpa using hblk_eq 0 (by omega)
  by_cases hv3 : offv.1 < 3 <;> by_cases hc3 : offc.1 < 3
  · simp only [biToGad, hv3, hc3, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
      replaceEdgesByBiGadgetsGraph_adj_inr_inl_inr_inl]
    rcases hoffc_cases : offc.1 with _ | _ | _ | k
    · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, hblk_eq0]
      exact ⟨fun h ↦ h.elim (fun _ ↦ by omega) (fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩),
        fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, by omega⟩⟩
    · simp only [Nat.reduceEqDiff, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false, hblk_eq0, hblk_eq 1 (by omega)]
      exact ⟨by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact ⟨rfl, by omega⟩,
        fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ Or.inl ⟨h1, by omega⟩) (fun h ↦ Or.inr ⟨h1, by omega⟩)⟩
    · simp only [Nat.reduceEqDiff, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false, hblk_eq 1 (by omega), hblk_eq 2 (by omega)]
      exact ⟨by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact ⟨rfl, by omega⟩,
        fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ Or.inl ⟨h1, by omega⟩) (fun h ↦ Or.inr ⟨h1, by omega⟩)⟩
    · omega
  · simp only [biToGad, hv3, hc3, ↓reduceDIte, ↓reduceIte,
      replaceEdgesByBiGadgetsGraph_adj_inr_inl_inr_inr, true_and]
    have hr0 : 0 < r := by have := offc.2; omega
    have hn0 : offc.1 ≠ 0 ∧ offc.1 ≠ 1 ∧ offc.1 ≠ 2 := by omega
    simp only [hn0.1, hn0.2.1, hn0.2.2, ↓reduceIte]
    by_cases ha : offc.1 < 3 + r
    · have hdiv0 : (offc.1 - 3) / r = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
      simp only [ha, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        hblk_eq0, hblk_eq offc.1 offc.2, hdiv0]
      exact ⟨by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact ⟨rfl, by omega⟩,
        fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by omega⟩⟩
    · by_cases hy' : offc.1 < 3 + 2 * r
      · have hdiv1 : (offc.1 - 3) / r = 1 := by
          have hsub1 : offc.1 - 3 = (offc.1 - 3 - r) + r * 1 := by omega
          rw [hsub1, Nat.add_mul_div_left _ _ hr0,
            Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
        simp only [ha, hy', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          hblk_eq 1 (by omega), hblk_eq offc.1 offc.2, hdiv1]
        exact ⟨by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact ⟨rfl, by omega⟩,
          fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by omega⟩⟩
      · have hdiv2 : (offc.1 - 3) / r = 2 := by
          have hoff_lt := offc.2
          have hsub2 : offc.1 - 3 = (offc.1 - 3 - 2 * r) + r * 2 := by omega
          rw [hsub2, Nat.add_mul_div_left _ _ hr0,
            Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
        simp only [ha, hy', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          hblk_eq 2 (by omega), hblk_eq offc.1 offc.2, hdiv2]
        exact ⟨by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact ⟨rfl, by omega⟩,
          fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by omega⟩⟩
  · simp only [biToGad, hv3, hc3, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
      replaceEdgesByBiGadgetsGraph_adj_inr_inr_inr_inl, Bool.true_eq_false, false_and,
      and_false, iff_false]
    rcases hoffc_cases : offc.1 with _ | _ | _ | k
    · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, hblk_eq0]
      rintro (h | ⟨_, h⟩) <;> omega
    · simp only [Nat.reduceEqDiff, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false, hblk_eq0, hblk_eq 1 (by omega)]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
    · simp only [Nat.reduceEqDiff, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false, hblk_eq 1 (by omega), hblk_eq 2 (by omega)]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
    · omega
  · simp only [biToGad, hv3, hc3, ↓reduceDIte,
      replaceEdgesByBiGadgetsGraph_adj_inr_inr_inr_inr, Fin.ext_iff, ne_eq,
      Bool.true_eq_false, not_false_eq_true, and_true]
    have hr0 : 0 < r := by have := offc.2; omega
    have heq_off : (offv.1 - 3) / r = (offc.1 - 3) / r ∧
        (offv.1 - 3) % r = (offc.1 - 3) % r ↔ offv.1 = offc.1 := by
      constructor
      · rintro ⟨hd, hm⟩
        have hsub : offv.1 - 3 = offc.1 - 3 := by
          rw [← Nat.div_add_mod (offv.1 - 3) r, ← Nat.div_add_mod (offc.1 - 3) r, hd, hm]
        omega
      · rintro h; rw [h]; exact ⟨rfl, rfl⟩
    rw [heq_off]
    have hn0 : offc.1 ≠ 0 ∧ offc.1 ≠ 1 ∧ offc.1 ≠ 2 := by omega
    simp only [hn0.1, hn0.2.1, hn0.2.2, ↓reduceIte]
    by_cases ha : offc.1 < 3 + r
    · simp only [ha, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        hblk_eq0, hblk_eq offc.1 offc.2]
      exact ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ by omega) (fun ⟨h1, h2⟩ ↦ ⟨congrArg Fin.val h1, h2⟩),
        fun ⟨h1, h2⟩ ↦ Or.inr ⟨Fin.ext h1, h2⟩⟩
    · by_cases hy' : offc.1 < 3 + 2 * r
      · simp only [ha, hy', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          hblk_eq 1 (by omega), hblk_eq offc.1 offc.2]
        exact ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ by omega) (fun ⟨h1, h2⟩ ↦ ⟨congrArg Fin.val h1, h2⟩),
          fun ⟨h1, h2⟩ ↦ Or.inr ⟨Fin.ext h1, h2⟩⟩
      · simp only [ha, hy', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          hblk_eq 2 (by omega), hblk_eq offc.1 offc.2]
        exact ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ by omega) (fun ⟨h1, h2⟩ ↦ ⟨congrArg Fin.val h1, h2⟩),
          fun ⟨h1, h2⟩ ↦ Or.inr ⟨Fin.ext h1, h2⟩⟩

private lemma biToGad_not_adj_same {V : Type*} (G : _root_.SimpleGraph V)
    (edges : List (V × V)) (r : ℕ) (b : Bool) (q₁ q₂ : Fin edges.length)
    (off₁ off₂ : Fin (3 + 3 * r)) :
    ¬ (replaceEdgesByBiGadgetsGraph G edges r).Adj
      (Sum.inr (q₁, biToGad r b off₁)) (Sum.inr (q₂, biToGad r b off₂)) := by
  by_cases h1 : off₁.1 < 3 <;> by_cases h2 : off₂.1 < 3
  · rw [biToGad, dite_eq_left h1, biToGad, dite_eq_left h2,
      replaceEdgesByBiGadgetsGraph_adj_inr_inl_inr_inl]
    rintro ⟨_, h⟩; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> omega
  · rw [biToGad, dite_eq_left h1, biToGad, dite_eq_right h2,
      replaceEdgesByBiGadgetsGraph_adj_inr_inl_inr_inr]
    rintro ⟨_, hb, hk⟩; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk; omega
    · cases hb
  · rw [biToGad, dite_eq_right h1, biToGad, dite_eq_left h2,
      replaceEdgesByBiGadgetsGraph_adj_inr_inr_inr_inl]
    rintro ⟨_, hb, hk⟩; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk; omega
    · cases hb
  · rw [biToGad, dite_eq_right h1, biToGad, dite_eq_right h2,
      replaceEdgesByBiGadgetsGraph_adj_inr_inr_inr_inr]
    rintro ⟨_, _, _, h⟩; exact h rfl

private lemma biToGad_not_adj_inl_var {n m r : ℕ} (G : _root_.SimpleGraph (Fin n ⊕ Fin m))
    (edges : List ((Fin n ⊕ Fin m) × (Fin n ⊕ Fin m)))
    (h2 : ∀ q : Fin edges.length, ∀ v : Fin n, (edges[q.1]).2 ≠ Sum.inl v)
    (v : Fin n) (q : Fin edges.length) (off : Fin (3 + 3 * r)) :
    ¬ (replaceEdgesByBiGadgetsGraph G edges r).Adj
      (Sum.inl (Sum.inl v)) (Sum.inr (q, biToGad r true off)) := by
  by_cases h : off.1 < 3
  · rw [biToGad, dite_eq_left h, replaceEdgesByBiGadgetsGraph_adj_inl_inr_inl]
    rintro (⟨_, hk⟩ | ⟨he, _⟩)
    · simp only [↓reduceIte] at hk; omega
    · exact h2 q v he.symm
  · rw [biToGad, dite_eq_right h, replaceEdgesByBiGadgetsGraph_adj_inl_inr_inr]; exact id

private lemma biToGad_not_adj_inl_cl {n m r : ℕ} (G : _root_.SimpleGraph (Fin n ⊕ Fin m))
    (edges : List ((Fin n ⊕ Fin m) × (Fin n ⊕ Fin m)))
    (h1 : ∀ q : Fin edges.length, ∀ j : Fin m, (edges[q.1]).1 ≠ Sum.inr j)
    (j : Fin m) (q : Fin edges.length) (off : Fin (3 + 3 * r)) :
    ¬ (replaceEdgesByBiGadgetsGraph G edges r).Adj
      (Sum.inl (Sum.inr j)) (Sum.inr (q, biToGad r false off)) := by
  by_cases h : off.1 < 3
  · rw [biToGad, dite_eq_left h, replaceEdgesByBiGadgetsGraph_adj_inl_inr_inl]
    rintro (⟨he, _⟩ | ⟨_, hk⟩)
    · exact h1 q j he.symm
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk; omega
  · rw [biToGad, dite_eq_right h, replaceEdgesByBiGadgetsGraph_adj_inl_inr_inr]; exact id

private lemma toBiTwoSAT_incidence_iso_planarity (r : ℕ) {φ : DeclaredCNF}
    (hv : biTwoSATValid φ = true) :
    let n := φ.numVars
    let Cs := normCNF n φ.formula
    ∃ (edges : List ((Fin n ⊕ Fin Cs.length) × (Fin n ⊕ Fin Cs.length))),
      (∀ p ∈ edges, (incidenceSimpleGraph ⟨n, Cs⟩).Adj p.1 p.2) ∧
      (edges.map fun p ↦ s(p.1, p.2)).Nodup ∧
      Nonempty (incidenceSimpleGraph (toBiTwoSAT r φ) ≃g
        replaceEdgesByBiGadgetsGraph (incidenceSimpleGraph ⟨n, Cs⟩) edges r) := by
  intro n Cs
  have htwos_nd : (twoIdx Cs).Nodup := List.nodup_range.filter _
  let twos := twoIdx Cs
  let Q := twos.length
  have hq_lt : ∀ q : Fin Q, twos[q.1] < Cs.length := fun q ↦
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem q.2)).1
  have hq_len : ∀ q : Fin Q, (Cs[twos[q.1]]'(hq_lt q)).length = 2 := fun q ↦ by
    have hd := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem q.2)).2
    rwa [List.getD_eq_getElem _ _ (hq_lt q)] at hd
  have hCs_v : ∀ c ∈ Cs, ∀ l ∈ c, l.1 < n := fun c hc l hl ↦
    Finset.mem_range.mp (vars_normCNF_subset n φ.formula
      (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)))
  have hCs_nd : ∀ j : Fin Cs.length, (clauseVars Cs[j.1]).Nodup := fun j ↦ by
    have hc := List.getElem_mem j.2
    obtain ⟨c₀, _, _, hck⟩ := mem_normCNF_iff.mp hc
    exact hck ▸ nodup_clauseVars_normClause n c₀
  let edges : List ((Fin n ⊕ Fin Cs.length) × (Fin n ⊕ Fin Cs.length)) :=
    (List.finRange Q).map fun q ↦
      let hj := hq_lt q
      let h2 := hq_len q
      let v₁ : Fin n := ⟨(Cs[twos[q.1]]'hj)[0]'(by omega) |>.1,
        hCs_v _ (List.getElem_mem hj) _ (List.getElem_mem (by omega))⟩
      (Sum.inl v₁, Sum.inr ⟨twos[q.1], hj⟩)
  have hedges_len : edges.length = Q := by simp [edges]
  have hedges_adj : ∀ p ∈ edges, (incidenceSimpleGraph ⟨n, Cs⟩).Adj p.1 p.2 := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr
      ⟨(Cs[twos[q.1]]'(hq_lt q))[0]'(by have := hq_len q; omega), List.getElem_mem _, rfl⟩
  have hedges_nd : (edges.map fun p ↦ s(p.1, p.2)).Nodup := by
    rw [List.map_map]
    refine (List.nodup_finRange Q).map fun q₁ q₂ heq ↦ ?_
    dsimp only [Function.comp_apply] at heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.ext (htwos_nd.getElem_inj_iff.mp (Fin.mk.inj (Sum.inr.inj h2)))
    · cases h1
  refine ⟨edges, hedges_adj, hedges_nd, ?_⟩
  let m := Cs.length
  let B := 3 + 3 * r
  let N' := n + Q * B
  let M' := m + Q * B
  have hnv_eq : (toBiTwoSAT r φ).numVars = N' := by
    simp [toBiTwoSAT_of_valid r hv, N', Q, twos, Cs, n, B]
  have hfl_eq : (toBiTwoSAT r φ).formula.length = M' := by
    rw [toBiTwoSAT_of_valid r hv]; dsimp only
    simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap]
    have hmap : ((List.range Q).map fun q ↦
        (biExtraClausesFor n r (biGadgetPol Cs)
          ((Cs.getD (twos.getD q 0) []).getD 0 (0, true)) q).length) =
        List.replicate Q B := by
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      simpa [B] using biExtraClausesFor_length n r (biGadgetPol Cs)
        ((Cs.getD (twos.getD i 0) []).getD 0 (0, true)) i
    rw [hmap, List.sum_replicate, smul_eq_mul]
  let fwd : Fin (toBiTwoSAT r φ).numVars ⊕ Fin (toBiTwoSAT r φ).formula.length →
      (Fin n ⊕ Fin m) ⊕ (Fin edges.length × BiGadgetVert r)
    | Sum.inl i =>
        if hi : i.1 < n then Sum.inl (Sum.inl ⟨i.1, hi⟩)
        else
          have hrem : i.1 - n < Q * B := by
            have h : i.1 < N' := lt_of_lt_of_eq i.2 hnv_eq; dsimp [N'] at h; omega
          let q : Fin edges.length :=
            ⟨(i.1 - n) / B,
              hedges_len.symm ▸ (Nat.div_lt_iff_lt_mul (by dsimp [B]; omega)).mpr hrem⟩
          let off : Fin B := ⟨(i.1 - n) % B, Nat.mod_lt _ (by dsimp [B]; omega)⟩
          Sum.inr (q, biToGad r true off)
    | Sum.inr c =>
        if hc : c.1 < m then Sum.inl (Sum.inr ⟨c.1, hc⟩)
        else
          have hrem : c.1 - m < Q * B := by
            have h : c.1 < M' := lt_of_lt_of_eq c.2 hfl_eq; dsimp [M'] at h; omega
          let q : Fin edges.length :=
            ⟨(c.1 - m) / B,
              hedges_len.symm ▸ (Nat.div_lt_iff_lt_mul (by dsimp [B]; omega)).mpr hrem⟩
          let off : Fin B := ⟨(c.1 - m) % B, Nat.mod_lt _ (by dsimp [B]; omega)⟩
          Sum.inr (q, biToGad r false off)
  let bwd : (Fin n ⊕ Fin m) ⊕ (Fin edges.length × BiGadgetVert r) →
      Fin (toBiTwoSAT r φ).numVars ⊕ Fin (toBiTwoSAT r φ).formula.length
    | Sum.inl (Sum.inl v) => Sum.inl ⟨v.1, hnv_eq.symm ▸ by dsimp [N']; omega⟩
    | Sum.inl (Sum.inr j) => Sum.inr ⟨j.1, hfl_eq.symm ▸ by dsimp [M']; omega⟩
    | Sum.inr (q, g) =>
        let p := biFromGad r g
        have hqQ : q.1 < Q := hedges_len ▸ q.2
        have hlt_QB : q.1 * B + p.2.1 < Q * B := by
          calc q.1 * B + p.2.1 < q.1 * B + B := by omega
            _ = (q.1 + 1) * B := by ring
            _ ≤ Q * B := Nat.mul_le_mul_right B hqQ
        if p.1 then
          Sum.inl ⟨n + q.1 * B + p.2.1, hnv_eq.symm ▸ by dsimp [N']; omega⟩
        else
          Sum.inr ⟨m + q.1 * B + p.2.1, hfl_eq.symm ▸ by dsimp [M']; omega⟩
  have hleft : LeftInverse bwd fwd := by
    rintro (i | c)
    · dsimp only [fwd]
      by_cases hi : i.1 < n
      · rw [dite_eq_left hi]
      · rw [dite_eq_right hi]; dsimp only [bwd]
        simp only [biFromGad_toGad, ↓reduceIte, Sum.inl.injEq]
        ext; dsimp only
        have hdiv := Nat.div_add_mod (i.1 - n) B
        have hmul : B * ((i.1 - n) / B) = ((i.1 - n) / B) * B := mul_comm _ _
        omega
    · dsimp only [fwd]
      by_cases hc : c.1 < m
      · rw [dite_eq_left hc]
      · rw [dite_eq_right hc]; dsimp only [bwd]
        simp only [biFromGad_toGad, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq]
        ext; dsimp only
        have hdiv := Nat.div_add_mod (c.1 - m) B
        have hmul : B * ((c.1 - m) / B) = ((c.1 - m) / B) * B := mul_comm _ _
        omega
  have hright : RightInverse bwd fwd := by
    rintro ((v | j) | ⟨q, g⟩)
    · dsimp only [bwd, fwd]; rw [dite_eq_left v.2]
    · dsimp only [bwd, fwd]; rw [dite_eq_left j.2]
    · dsimp only [bwd]
      set off := (biFromGad r g).2
      have hsum : q.1 * B + off.1 = off.1 + B * q.1 := by ring
      have hd : (off.1 + B * q.1) / B = q.1 := by
        rw [Nat.add_mul_div_left _ _ (by dsimp [B]; omega),
          Nat.div_eq_zero_iff.mpr (Or.inr off.2), zero_add]
      have hm : (off.1 + B * q.1) % B = off.1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt off.2]
      cases hisV : (biFromGad r g).1
      · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [fwd]
        have hnot : ¬ (m + q.1 * B + off.1 < m) := by omega
        rw [dite_eq_right hnot]
        have hsub : m + q.1 * B + off.1 - m = off.1 + B * q.1 := by omega
        congr 1; refine Prod.ext (Fin.ext (by dsimp only; rw [hsub, hd])) ?_
        have hoff_eq : (⟨(m + q.1 * B + off.1 - m) % B,
            Nat.mod_lt _ (by dsimp [B]; omega)⟩ : Fin B) = off :=
          Fin.ext (by dsimp only; rw [hsub, hm])
        rw [hoff_eq]
        simpa [hisV, off] using biToGad_fromGad r g
      · simp only [↓reduceIte]; dsimp only [fwd]
        have hnot : ¬ (n + q.1 * B + off.1 < n) := by omega
        rw [dite_eq_right hnot]
        have hsub : n + q.1 * B + off.1 - n = off.1 + B * q.1 := by omega
        congr 1; refine Prod.ext (Fin.ext (by dsimp only; rw [hsub, hd])) ?_
        have hoff_eq : (⟨(n + q.1 * B + off.1 - n) % B,
            Nat.mod_lt _ (by dsimp [B]; omega)⟩ : Fin B) = off :=
          Fin.ext (by dsimp only; rw [hsub, hm])
        rw [hoff_eq]
        simpa [hisV, off] using biToGad_fromGad r g
  -- Clause lookup helper on `toBiTwoSAT r φ`
  have hmain_cl : ∀ j : Fin m,
      (toBiTwoSAT r φ).formula[j.1]'(hfl_eq.symm ▸ by dsimp [M']; omega) =
        if h2 : Cs[j.1].length = 2 then
          [(biBaseVar n r (twos.idxOf j.1) + 2, biGadgetPol Cs), Cs[j.1][1]'(by omega)]
        else Cs[j.1] := by
    intro j
    let j_nat := j.1
    have hj_lt : j_nat < (toBiTwoSAT r φ).formula.length := hfl_eq.symm ▸ by dsimp [M']; omega
    have hget : (toBiTwoSAT r φ).formula[j_nat]? = some (if decide (Cs[j.1].length = 2) then
        [(biBaseVar n r (twos.idxOf j.1) + 2, biGadgetPol Cs), Cs[j.1].getD 1 (0, true)]
      else Cs[j.1]) := by
      rw [toBiTwoSAT_of_valid r hv]; dsimp only
      rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact j.2),
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact j.2),
        List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ j.2]
    have heq := Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hget)
    rw [heq]
    by_cases h2 : Cs[j.1].length = 2
    · rw [ite_eq_left (decide_eq_true h2), dite_eq_left h2,
        List.getD_eq_getElem _ _ (by omega : 1 < Cs[j.1].length)]
    · rw [ite_eq_right (by simpa using h2), dite_eq_right h2]
  have hextra_cl : ∀ (q : Fin Q) (off : Fin B),
      (toBiTwoSAT r φ).formula[m + q.1 * B + off.1]'(hfl_eq.symm ▸ by
        have : q.1 * B + off.1 < Q * B := by
          calc q.1 * B + off.1 < q.1 * B + B := by omega
            _ = (q.1 + 1) * B := by ring
            _ ≤ Q * B := Nat.mul_le_mul_right B q.2
        dsimp [M']; omega) =
      (biExtraClausesFor n r (biGadgetPol Cs)
        ((Cs[twos[q.1]]'(hq_lt q))[0]'(by have := hq_len q; omega)) q.1)[off.1]'(by
          rw [biExtraClausesFor_length]; exact off.2) := by
    intro q off
    have hflat_get : ∀ (K : ℕ) (q' : ℕ), q' < K →
        ((List.range K).flatMap fun s ↦
          biExtraClausesFor n r (biGadgetPol Cs)
            ((Cs.getD (twos.getD s 0) []).getD 0 (0, true)) s)[q' * B + off.1]? =
        (biExtraClausesFor n r (biGadgetPol Cs)
          ((Cs.getD (twos.getD q' 0) []).getD 0 (0, true)) q')[off.1]? := by
      intro K
      induction K with
      | zero => intro _ h; omega
      | succ K ih =>
        intro q' hq'
        have hlenK : ((List.range K).flatMap fun s ↦
            biExtraClausesFor n r (biGadgetPol Cs)
              ((Cs.getD (twos.getD s 0) []).getD 0 (0, true)) s).length = K * B := by
          rw [List.length_flatMap]
          have hm1 : ((List.range K).map fun s ↦
              (biExtraClausesFor n r (biGadgetPol Cs)
                ((Cs.getD (twos.getD s 0) []).getD 0 (0, true)) s).length) =
              List.replicate K B :=
            List.ext_getElem (by simp) fun s _ _ ↦ by
              simpa [B] using biExtraClausesFor_length n r (biGadgetPol Cs)
                ((Cs.getD (twos.getD s 0) []).getD 0 (0, true)) s
          rw [hm1, List.sum_replicate, smul_eq_mul]
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with hlt | rfl
        · rw [List.getElem?_append_left (by
            rw [hlenK]
            calc q' * B + off.1 < q' * B + B := by omega
              _ = (q' + 1) * B := by ring
              _ ≤ K * B := Nat.mul_le_mul_right B hlt)]
          exact ih q' hlt
        · rw [List.getElem?_append_right (by rw [hlenK]; omega), hlenK, Nat.add_sub_cancel_left]
    let idx := m + q.1 * B + off.1
    have hidx_lt : idx < (toBiTwoSAT r φ).formula.length := hfl_eq.symm ▸ by
      have : q.1 * B + off.1 < Q * B := by
        calc q.1 * B + off.1 < q.1 * B + B := by omega
          _ = (q.1 + 1) * B := by ring
          _ ≤ Q * B := Nat.mul_le_mul_right B q.2
      dsimp [M']; omega
    have hget : (toBiTwoSAT r φ).formula[idx]? =
        (biExtraClausesFor n r (biGadgetPol Cs)
          ((Cs[twos[q.1]]'(hq_lt q))[0]'(by have := hq_len q; omega)) q.1)[off.1]? := by
      rw [toBiTwoSAT_of_valid r hv]; dsimp only
      rw [List.getElem?_append_right (by simp [idx, m, Cs, n]; omega),
        List.length_map, List.length_range, show idx - m = q.1 * B + off.1 by dsimp [idx]; omega,
        hflat_get Q q.1 q.2, List.getD_eq_getElem _ _ q.2,
        List.getD_eq_getElem _ _ (hq_lt q),
        List.getD_eq_getElem _ _ (by have := hq_len q; omega)]
    have hr_lt : off.1 < (biExtraClausesFor n r (biGadgetPol Cs)
        ((Cs[twos[q.1]]'(hq_lt q))[0]'(by have := hq_len q; omega)) q.1).length := by
      rw [biExtraClausesFor_length]; exact off.2
    exact Option.some.inj ((List.getElem?_eq_getElem hidx_lt).symm.trans
      (hget.trans (List.getElem?_eq_getElem hr_lt)))
  let eEquiv : Fin (toBiTwoSAT r φ).numVars ⊕ Fin (toBiTwoSAT r φ).formula.length ≃
      (Fin n ⊕ Fin m) ⊕ (Fin edges.length × BiGadgetVert r) :=
    ⟨fwd, bwd, hleft, hright⟩
  refine ⟨⟨eEquiv, ?_⟩⟩
  have hbwd_adj_var_cl : ∀ (i : Fin (toBiTwoSAT r φ).numVars)
      (c : Fin (toBiTwoSAT r φ).formula.length),
      (incidenceSimpleGraph (toBiTwoSAT r φ)).Adj (Sum.inl i) (Sum.inr c) ↔
        (replaceEdgesByBiGadgetsGraph (incidenceSimpleGraph ⟨n, Cs⟩) edges r).Adj
          (fwd (Sum.inl i)) (fwd (Sum.inr c)) := by
    intro i c
    by_cases hi : i.1 < n <;> by_cases hc : c.1 < m
    · -- Original variable `v` vs original clause `j`
      let v : Fin n := ⟨i.1, hi⟩
      let j : Fin m := ⟨c.1, hc⟩
      have hfi : fwd (Sum.inl i) = Sum.inl (Sum.inl v) := by dsimp only [fwd]; rw [dite_eq_left hi]
      have hfc : fwd (Sum.inr c) = Sum.inl (Sum.inr j) := by dsimp only [fwd]; rw [dite_eq_left hc]
      rw [hfi, hfc, inc_adj_inl_inr, replaceEdgesByBiGadgetsGraph_adj_inl_inl, inc_adj_inl_inr]
      have hcl_main : (toBiTwoSAT r φ).formula[c.1]'c.2 =
          (toBiTwoSAT r φ).formula[j.1]'(hfl_eq.symm ▸ by dsimp [M']; omega) := rfl
      rw [hcl_main, hmain_cl j]
      by_cases h2 : Cs[j.1].length = 2
      · rw [dite_eq_left h2]
        have hj_mem : j.1 ∈ twos := by
          rw [show twos = twoIdx Cs from rfl, twoIdx_eq_filter, List.mem_filter, List.mem_range]
          exact ⟨j.2, by rw [List.getD_eq_getElem _ _ j.2]; exact decide_eq_true h2⟩
        let q : Fin Q := ⟨twos.idxOf j.1, List.idxOf_lt_length_of_mem hj_mem⟩
        have htw_q : twos[q.1] = j.1 := List.getElem_idxOf q.2
        have hnd_j : (clauseVars Cs[j.1]).Nodup := hCs_nd j
        have hcj : Cs[j.1] = [Cs[j.1][0]'(by omega), Cs[j.1][1]'(by omega)] :=
          list_eq_two_of_length_eq_two _ h2
        set l₀ := Cs[j.1][0]'(by omega)
        set l₁ := Cs[j.1][1]'(by omega)
        have hne01 : l₀.1 ≠ l₁.1 := by rw [hcj] at hnd_j; simpa using hnd_j
        have hv_lt : v.1 < n := v.2
        have hvb_gt : n ≤ biBaseVar n r (twos.idxOf j.1) + 2 := by rw [biBaseVar_eq_add]; omega
        simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (hvb | hv1)
          · omega
          · refine ⟨by rw [hv1, hcj]; simp, fun p hp heq ↦ ?_⟩
            obtain ⟨q', _, rfl⟩ := List.mem_map.mp hp
            rcases Sym2.eq_iff.mp heq with ⟨hv_eq, hj_eq⟩ | ⟨habs, _⟩
            · have htw_q' : twos[q'.1] = j.1 := Fin.mk.inj (Sum.inr.inj hj_eq).symm
              have hv0_eq : l₁.1 = ((Cs[twos[q'.1]]'(hq_lt q'))[0]'(by
                  have := hq_len q'; omega)).1 := hv1.symm.trans (Fin.mk.inj (Sum.inl.inj hv_eq))
              have hget0 : (Cs[twos[q'.1]]'(hq_lt q'))[0]'(by
                  have := hq_len q'; omega) = l₀ := by
                simp [htw_q', l₀]
              rw [hget0] at hv0_eq
              exact hne01 hv0_eq.symm
            · cases habs
        · rintro ⟨hv_mem, hnot_e⟩
          rw [hcj] at hv_mem
          simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hv_mem
          rcases hv_mem with hv0 | hv1
          · exfalso
            refine hnot_e (edges[q.1]'(hedges_len.symm ▸ q.2))
              (List.getElem_mem (hedges_len.symm ▸ q.2)) ?_
            simp only [edges, List.getElem_map, List.getElem_finRange]
            refine Sym2.eq_iff.mpr (Or.inl ⟨congrArg Sum.inl (Fin.ext ?_),
              congrArg Sum.inr (Fin.ext htw_q.symm)⟩)
            simp [htw_q, l₀, hv0]
          · exact Or.inr hv1
      · rw [dite_eq_right h2]
        refine ⟨fun hm ↦ ⟨hm, fun p hp heq ↦ ?_⟩, fun ⟨hm, _⟩ ↦ hm⟩
        obtain ⟨q', _, rfl⟩ := List.mem_map.mp hp
        rcases Sym2.eq_iff.mp heq with ⟨_, hj_eq⟩ | ⟨habs, _⟩
        · have htw_q' : twos[q'.1] = j.1 := (Fin.mk.inj (Sum.inr.inj hj_eq)).symm
          have h2' : Cs[j.1].length = 2 := by simpa [htw_q'] using hq_len q'
          exact h2 h2'
        · cases habs
    · -- Original variable `v` vs extra clause `(qc, biToGad r false offc)`
      let v : Fin n := ⟨i.1, hi⟩
      have hremc : c.1 - m < Q * B := by
        have h : c.1 < M' := lt_of_lt_of_eq c.2 hfl_eq; dsimp [M'] at h; omega
      let qc : Fin edges.length :=
        ⟨(c.1 - m) / B, hedges_len.symm ▸ (Nat.div_lt_iff_lt_mul (by dsimp [B]; omega)).mpr hremc⟩
      let offc : Fin B := ⟨(c.1 - m) % B, Nat.mod_lt _ (by dsimp [B]; omega)⟩
      have hfi : fwd (Sum.inl i) = Sum.inl (Sum.inl v) := by dsimp only [fwd]; rw [dite_eq_left hi]
      have hfc : fwd (Sum.inr c) = Sum.inr (qc, biToGad r false offc) := by
        dsimp only [fwd]; rw [dite_eq_right hc]
      rw [hfi, hfc, inc_adj_inl_inr]
      have hc_val : c.1 = m + qc.1 * B + offc.1 := by
        change c.1 = m + (c.1 - m) / B * B + (c.1 - m) % B
        have hdm := Nat.div_add_mod (c.1 - m) B
        have hmul : B * ((c.1 - m) / B) = ((c.1 - m) / B) * B := mul_comm _ _
        omega
      have hqc_Q : qc.1 < Q := hedges_len ▸ qc.2
      have hq_len_qc : (Cs[twos[qc.1]]'(hq_lt ⟨qc.1, hqc_Q⟩)).length = 2 := by
        simpa using hq_len ⟨qc.1, hqc_Q⟩
      have hcl_eq : (toBiTwoSAT r φ).formula[c.1]'c.2 =
          (biExtraClausesFor n r (biGadgetPol Cs)
            ((Cs[twos[qc.1]]'(hq_lt ⟨qc.1, hqc_Q⟩))[0]'(by omega)) qc.1)[offc.1]'(by
              rw [biExtraClausesFor_length]; exact offc.2) := by
        simpa [hc_val] using hextra_cl ⟨qc.1, hqc_Q⟩ offc
      rw [hcl_eq, biExtraClausesFor_clauseVars]
      have hbase_ge : n ≤ biBaseVar n r qc.1 := by rw [biBaseVar_eq_add]; omega
      have hv_lt : v.1 < n := v.2
      by_cases h0 : offc.1 = 0
      · have hoff_lt3 : offc.1 < 3 := by omega
        rw [biToGad, dite_eq_left hoff_lt3]
        simp only [Bool.false_eq_true, ↓reduceIte, h0, add_zero,
          replaceEdgesByBiGadgetsGraph_adj_inl_inr_inl]
        simp only [edges, List.getElem_map, List.getElem_finRange, List.mem_cons,
          List.not_mem_nil, or_false, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, false_and,
          or_false, and_true]
        exact ⟨fun h ↦ h.resolve_right (by omega), fun h ↦ Or.inl h⟩
      · rw [ite_eq_right h0]
        have hnot_mem : i.1 ∉ (if offc.1 = 1 then [biBaseVar n r qc.1, biBaseVar n r qc.1 + 1]
            else if offc.1 = 2 then [biBaseVar n r qc.1 + 1, biBaseVar n r qc.1 + 2]
            else if offc.1 < 3 + r then [biBaseVar n r qc.1, biBaseVar n r qc.1 + offc.1]
            else if offc.1 < 3 + 2 * r then
              [biBaseVar n r qc.1 + 1, biBaseVar n r qc.1 + offc.1]
            else [biBaseVar n r qc.1 + 2, biBaseVar n r qc.1 + offc.1]) := by
          split_ifs <;> simp <;> omega
        simp only [hnot_mem, false_iff]
        by_cases hlt3 : offc.1 < 3
        · rw [biToGad, dite_eq_left hlt3]
          simp only [Bool.false_eq_true, ↓reduceIte, replaceEdgesByBiGadgetsGraph_adj_inl_inr_inl]
          rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
        · rw [biToGad, dite_eq_right hlt3, replaceEdgesByBiGadgetsGraph_adj_inl_inr_inr]
          exact id
    · -- Gadget variable `(qv, biToGad r true offv)` vs original clause `j`
      have hremv : i.1 - n < Q * B := by
        have h : i.1 < N' := lt_of_lt_of_eq i.2 hnv_eq; dsimp [N'] at h; omega
      let qv : Fin edges.length :=
        ⟨(i.1 - n) / B, hedges_len.symm ▸ (Nat.div_lt_iff_lt_mul (by dsimp [B]; omega)).mpr hremv⟩
      let offv : Fin B := ⟨(i.1 - n) % B, Nat.mod_lt _ (by dsimp [B]; omega)⟩
      let j : Fin m := ⟨c.1, hc⟩
      have hfi : fwd (Sum.inl i) = Sum.inr (qv, biToGad r true offv) := by
        dsimp only [fwd]; rw [dite_eq_right hi]
      have hfc : fwd (Sum.inr c) = Sum.inl (Sum.inr j) := by dsimp only [fwd]; rw [dite_eq_left hc]
      rw [hfi, hfc, inc_adj_inl_inr]
      have hi_val : i.1 = n + qv.1 * B + offv.1 := by
        change i.1 = n + (i.1 - n) / B * B + (i.1 - n) % B
        have hdm := Nat.div_add_mod (i.1 - n) B
        have hmul : B * ((i.1 - n) / B) = ((i.1 - n) / B) * B := mul_comm _ _
        omega
      have hqv_Q : qv.1 < Q := hedges_len ▸ qv.2
      have hcl_main : (toBiTwoSAT r φ).formula[c.1]'c.2 =
          (toBiTwoSAT r φ).formula[j.1]'(hfl_eq.symm ▸ by dsimp [M']; omega) := rfl
      rw [hi_val, hcl_main, hmain_cl j]
      have hge_n : ∀ l ∈ Cs[j.1], n + qv.1 * B + offv.1 ≠ l.1 := fun l hl heq ↦ by
        have := hCs_v Cs[j.1] (List.getElem_mem j.2) l hl; omega
      by_cases hlt3 : offv.1 < 3
      · rw [biToGad, dite_eq_left hlt3]
        simp only [↓reduceIte, replaceEdgesByBiGadgetsGraph_adj_inr_inl_inl,
          edges, List.getElem_map, List.getElem_finRange, reduceCtorEq, false_and,
          Sum.inr.injEq, Fin.ext_iff, false_or]
        by_cases h2 : Cs[j.1].length = 2
        · rw [dite_eq_left h2]
          have hj_mem : j.1 ∈ twos := by
            rw [show twos = twoIdx Cs from rfl, twoIdx_eq_filter, List.mem_filter, List.mem_range]
            exact ⟨j.2, by rw [List.getD_eq_getElem _ _ j.2]; exact decide_eq_true h2⟩
          have hl2_lt : (Cs[j.1][1]'(by omega)).1 < n :=
            hCs_v Cs[j.1] (List.getElem_mem j.2) _ (List.getElem_mem (by omega))
          simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (heq_b | heq_l2)
            · have hidx_lt : twos.idxOf j.1 < Q := List.idxOf_lt_length_of_mem hj_mem
              have hqv_eq : qv.1 = twos.idxOf j.1 ∧ offv.1 = 2 :=
                (biBlock_eq_iff n r qv.1 (twos.idxOf j.1) offv 2 (by omega)).mp heq_b
              exact ⟨by rw [← List.getElem_idxOf hidx_lt]; congr 1; exact hqv_eq.1.symm,
                by omega⟩
            · omega
          · rintro ⟨hj_eq, hoff5⟩
            left
            have hidx_eq : twos.idxOf j.1 = qv.1 := by
              rw [hj_eq]; exact htwos_nd.idxOf_getElem qv.1 hqv_Q
            rw [hidx_eq, biBaseVar_eq_add]; dsimp only [B] at *
            omega
        · rw [dite_eq_right h2]
          constructor
          · intro hm
            obtain ⟨l, hl, hl_eq⟩ := List.mem_map.mp hm
            exact (hge_n l hl hl_eq.symm).elim
          · rintro ⟨hj_eq, _⟩
            have h2' : Cs[j.1].length = 2 := by simpa [hj_eq] using hq_len ⟨qv.1, hqv_Q⟩
            exact (h2 h2').elim
      · rw [biToGad, dite_eq_right hlt3, replaceEdgesByBiGadgetsGraph_adj_inr_inr_inl, iff_false]
        by_cases h2 : Cs[j.1].length = 2
        · rw [dite_eq_left h2]
          have hl2_lt : (Cs[j.1][1]'(by omega)).1 < n :=
            hCs_v Cs[j.1] (List.getElem_mem j.2) _ (List.getElem_mem (by omega))
          simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil, or_false]
          rintro (h1 | h1)
          · have hqv_eq := (biBlock_eq_iff n r qv.1 (twos.idxOf j.1) offv 2 (by omega)).mp h1
            omega
          · omega
        · rw [dite_eq_right h2]
          rintro hm
          obtain ⟨l, hl, hl_eq⟩ := List.mem_map.mp hm
          exact hge_n l hl hl_eq.symm
    · -- Gadget variable `(qv, biToGad r true offv)` vs extra clause `(qc, biToGad r false offc)`
      have hremv : i.1 - n < Q * B := by
        have h : i.1 < N' := lt_of_lt_of_eq i.2 hnv_eq; dsimp [N'] at h; omega
      have hremc : c.1 - m < Q * B := by
        have h : c.1 < M' := lt_of_lt_of_eq c.2 hfl_eq; dsimp [M'] at h; omega
      let qv : Fin edges.length :=
        ⟨(i.1 - n) / B, hedges_len.symm ▸ (Nat.div_lt_iff_lt_mul (by dsimp [B]; omega)).mpr hremv⟩
      let offv : Fin B := ⟨(i.1 - n) % B, Nat.mod_lt _ (by dsimp [B]; omega)⟩
      let qc : Fin edges.length :=
        ⟨(c.1 - m) / B, hedges_len.symm ▸ (Nat.div_lt_iff_lt_mul (by dsimp [B]; omega)).mpr hremc⟩
      let offc : Fin B := ⟨(c.1 - m) % B, Nat.mod_lt _ (by dsimp [B]; omega)⟩
      have hfi : fwd (Sum.inl i) = Sum.inr (qv, biToGad r true offv) := by
        dsimp only [fwd]; rw [dite_eq_right hi]
      have hfc : fwd (Sum.inr c) = Sum.inr (qc, biToGad r false offc) := by
        dsimp only [fwd]; rw [dite_eq_right hc]
      rw [hfi, hfc, inc_adj_inl_inr]
      have hi_val : i.1 = n + qv.1 * B + offv.1 := by
        change i.1 = n + (i.1 - n) / B * B + (i.1 - n) % B
        have hdm := Nat.div_add_mod (i.1 - n) B
        have hmul : B * ((i.1 - n) / B) = ((i.1 - n) / B) * B := mul_comm _ _
        omega
      have hc_val : c.1 = m + qc.1 * B + offc.1 := by
        change c.1 = m + (c.1 - m) / B * B + (c.1 - m) % B
        have hdm := Nat.div_add_mod (c.1 - m) B
        have hmul : B * ((c.1 - m) / B) = ((c.1 - m) / B) * B := mul_comm _ _
        omega
      have hqc_Q : qc.1 < Q := hedges_len ▸ qc.2
      have hq_len_qc : (Cs[twos[qc.1]]'(hq_lt ⟨qc.1, hqc_Q⟩)).length = 2 := by
        simpa using hq_len ⟨qc.1, hqc_Q⟩
      have hcl_eq : (toBiTwoSAT r φ).formula[c.1]'c.2 =
          (biExtraClausesFor n r (biGadgetPol Cs)
            ((Cs[twos[qc.1]]'(hq_lt ⟨qc.1, hqc_Q⟩))[0]'(by omega)) qc.1)[offc.1]'(by
              rw [biExtraClausesFor_length]; exact offc.2) := by
        simpa [hc_val] using hextra_cl ⟨qc.1, hqc_Q⟩ offc
      rw [hi_val, hcl_eq]
      exact biIncidence_gad_extra n r (biGadgetPol Cs) _
        (hCs_v _ (List.getElem_mem (hq_lt ⟨qc.1, hqc_Q⟩)) _
          (List.getElem_mem (l := Cs[twos[qc.1]]'(hq_lt ⟨qc.1, hqc_Q⟩)) (n := 0) (by omega)))
        qv qc offv offc
  -- Complete `map_rel_iff'` for `eEquiv` (`fwd`) on all pairs `z₁, z₂`
  have hedges_ne_inl : ∀ (q : Fin edges.length) (v : Fin n), (edges[q.1]).2 ≠ Sum.inl v := by
    intro q v h; simp only [edges, List.getElem_map, List.getElem_finRange] at h; cases h
  have hedges_ne_inr : ∀ (q : Fin edges.length) (j : Fin m), (edges[q.1]).1 ≠ Sum.inr j := by
    intro q j h; simp only [edges, List.getElem_map, List.getElem_finRange] at h; cases h
  rintro (i₁ | c₁) (i₂ | c₂)
  · change (replaceEdgesByBiGadgetsGraph (incidenceSimpleGraph ⟨n, Cs⟩) edges r).Adj
        (fwd (Sum.inl i₁)) (fwd (Sum.inl i₂)) ↔
      (incidenceSimpleGraph (toBiTwoSAT r φ)).Adj (Sum.inl i₁) (Sum.inl i₂)
    rw [incidenceSimpleGraph_adj_inl_inl, iff_false]
    dsimp only [fwd]
    split_ifs with h1 h2 h2
    · rw [replaceEdgesByBiGadgetsGraph_adj_inl_inl]
      exact fun h ↦ (incidenceSimpleGraph_adj_inl_inl _ _ _).mp h.1
    · exact biToGad_not_adj_inl_var _ edges hedges_ne_inl _ _ _
    · rw [(replaceEdgesByBiGadgetsGraph _ edges r).adj_comm]
      exact biToGad_not_adj_inl_var _ edges hedges_ne_inl _ _ _
    · exact biToGad_not_adj_same _ edges r true _ _ _ _
  · exact (hbwd_adj_var_cl i₁ c₂).symm
  · change (replaceEdgesByBiGadgetsGraph (incidenceSimpleGraph ⟨n, Cs⟩) edges r).Adj
        (fwd (Sum.inr c₁)) (fwd (Sum.inl i₂)) ↔
      (incidenceSimpleGraph (toBiTwoSAT r φ)).Adj (Sum.inr c₁) (Sum.inl i₂)
    rw [(replaceEdgesByBiGadgetsGraph (incidenceSimpleGraph ⟨n, Cs⟩) edges r).adj_comm,
      (incidenceSimpleGraph (toBiTwoSAT r φ)).adj_comm]
    exact (hbwd_adj_var_cl i₂ c₁).symm
  · change (replaceEdgesByBiGadgetsGraph (incidenceSimpleGraph ⟨n, Cs⟩) edges r).Adj
        (fwd (Sum.inr c₁)) (fwd (Sum.inr c₂)) ↔
      (incidenceSimpleGraph (toBiTwoSAT r φ)).Adj (Sum.inr c₁) (Sum.inr c₂)
    rw [incidenceSimpleGraph_adj_inr_inr, iff_false]
    dsimp only [fwd]
    split_ifs with h1 h2 h2
    · rw [replaceEdgesByBiGadgetsGraph_adj_inl_inl]
      exact fun h ↦ (incidenceSimpleGraph_adj_inr_inr _ _ _).mp h.1
    · exact biToGad_not_adj_inl_cl _ edges hedges_ne_inr _ _ _
    · rw [(replaceEdgesByBiGadgetsGraph _ edges r).adj_comm]
      exact biToGad_not_adj_inl_cl _ edges hedges_ne_inr _ _ _
    · exact biToGad_not_adj_same _ edges r false _ _ _ _

theorem toBiTwoSAT_isStraightLinePlanar (r : ℕ) {φ : DeclaredCNF}
    (hpl : IsStraightLinePlanarCNF φ) :
    IsStraightLinePlanarCNF (toBiTwoSAT r φ) := by
  refine ⟨toBiTwoSAT_wellFormed r φ, ?_⟩
  by_cases hv : biTwoSATValid φ = true
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hpl.1
    have hclean := (cleanDeclaredCNF_isStraightLinePlanar hpl).2
    have hclean_eq : cleanDeclaredCNF φ = ⟨φ.numVars, normCNF φ.numVars φ.formula⟩ :=
      cleanDeclaredCNF_of_wellFormed hwft
    rw [hclean_eq] at hclean
    obtain ⟨edges, hadj, hnd, ⟨iso⟩⟩ := toBiTwoSAT_incidence_iso_planarity r hv
    exact (isStraightLinePlanar_iff_of_iso iso.symm).mp
      (isStraightLinePlanar_replaceEdgesByBiGadgets hclean r edges hadj hnd)
  · have hvf : biTwoSATValid φ = false := Bool.eq_false_iff.mpr hv
    rw [toBiTwoSAT_of_not_valid r hvf]
    refine isStraightLinePlanar_of_openSegment (fun _ ↦ 0) ?_ ?_ ?_
    · rintro (i | j) (i' | j') _
      exacts [Fin.elim0 i, Fin.elim0 i, Fin.elim0 i',
        congrArg Sum.inr (Fin.ext (by have := j.2; have := j'.2; simp at *))]
    · rintro (i | j) (i' | j') h
      exacts [Fin.elim0 i, Fin.elim0 i, Fin.elim0 i',
        ((incidenceSimpleGraph_adj_inr_inr _ j j').mp h).elim]
    · rintro (i | j) (i' | j') _ _ h
      exacts [Fin.elim0 i, Fin.elim0 i, Fin.elim0 i',
        ((incidenceSimpleGraph_adj_inr_inr _ j j').mp h).elim]

theorem toBiTwoSAT_isPlanar (r : ℕ) {φ : DeclaredCNF} (hpl : IsPlanarCNF φ) :
    IsPlanarCNF (toBiTwoSAT r φ) := by
  refine ⟨toBiTwoSAT_wellFormed r φ, ?_⟩
  by_cases hv : biTwoSATValid φ = true
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hpl.1
    have hclean := (cleanDeclaredCNF_isPlanar hpl).2
    have hclean_eq : cleanDeclaredCNF φ = ⟨φ.numVars, normCNF φ.numVars φ.formula⟩ :=
      cleanDeclaredCNF_of_wellFormed hwft
    rw [hclean_eq] at hclean
    obtain ⟨edges, hadj, hnd, ⟨iso⟩⟩ := toBiTwoSAT_incidence_iso_planarity r hv
    exact iso.symm.isTopologicallyPlanar_iff.mp
      (isTopologicallyPlanar_replaceEdgesByBiGadgets hclean r edges hadj hnd)
  · have hvf : biTwoSATValid φ = false := Bool.eq_false_iff.mpr hv
    have hsl : IsStraightLinePlanarCNF ⟨0, [[]]⟩ := by
      refine ⟨fun _ hw ↦ by simp [CNF.vars] at hw,
        isStraightLinePlanar_of_openSegment (fun _ ↦ 0) ?_ ?_ ?_⟩
      · rintro (i | j) (i' | j') _
        exacts [Fin.elim0 i, Fin.elim0 i, Fin.elim0 i',
          congrArg Sum.inr (Fin.ext (by have := j.2; have := j'.2; simp at *))]
      · rintro (i | j) (i' | j') h
        exacts [Fin.elim0 i, Fin.elim0 i, Fin.elim0 i',
          ((incidenceSimpleGraph_adj_inr_inr _ j j').mp h).elim]
      · rintro (i | j) (i' | j') _ _ h
        exacts [Fin.elim0 i, Fin.elim0 i, Fin.elim0 i',
          ((incidenceSimpleGraph_adj_inr_inr _ j j').mp h).elim]
    rw [toBiTwoSAT_of_not_valid r hvf]
    exact hsl.2.isTopologicallyPlanar

/-- **Lemma 13b (, `qpl_paper.tex:679–696`)**: for every `r : ℕ`,
`toBiTwoSAT r` is computable in polynomial time (`O(poly(n, m, r))` uniformly in unary `r`), maps
any `2-SAT` instance `φ` (`n` variables, `m` clauses) to a bipartite `2-SAT` instance `φ'` with
`O(n + m r)` variables and clauses such that `#_{2^r + 1}(φ') = #_{2^r + 1}(φ)`, and preserves
monotonicity (`IsMonotoneCNF`, `IsPositiveCNF`) as well as planarity (`IsPlanarCNF`,
`IsStraightLinePlanarCNF`). -/
theorem twoSAT_to_biTwoSAT_lemma :
    ComputableInPolyTime (fun p : ℕ × DeclaredCNF ↦ toBiTwoSAT p.1 p.2)
      (encPair encUnary encUnaryDeclaredCNF) encUnaryDeclaredCNF ∧
    ∀ (r : ℕ) (φ : DeclaredCNF), IsKSAT 2 φ →
      let φ' := toBiTwoSAT r φ
      IsBipartiteCNF φ' ∧ IsKSAT 2 φ' ∧
        SharpModDeclaredSAT (2 ^ r + 1) φ' = SharpModDeclaredSAT (2 ^ r + 1) φ ∧
        φ'.numVars ≤ φ.numVars + 3 * (r + 1) * φ.formula.length ∧
        φ'.formula.length ≤ 4 * (r + 1) * φ.formula.length + 1 ∧
        (IsPositiveCNF φ → IsPositiveCNF φ') ∧
        (IsMonotoneCNF φ → IsMonotoneCNF φ') ∧
        (IsPlanarCNF φ → IsPlanarCNF φ') ∧
        (IsStraightLinePlanarCNF φ → IsStraightLinePlanarCNF φ') :=
  ⟨computableInPolyTime_toBiTwoSAT_pair, fun r φ h2 ↦
    ⟨toBiTwoSAT_isBipartite r φ, toBiTwoSAT_isKSAT r φ,
     SharpDeclaredSAT_toBiTwoSAT_mod r h2,
     (toBiTwoSAT_size_bounds r φ).1, (toBiTwoSAT_size_bounds r φ).2,
     toBiTwoSAT_isPositive r, toBiTwoSAT_isMonotone r,
     toBiTwoSAT_isPlanar r, toBiTwoSAT_isStraightLinePlanar r⟩⟩

end Papers.arxiv_2304_02524

end
