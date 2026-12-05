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

public import Papers.arxiv_2304_02524.BiTwoSATSpec

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import PaperLib.Topology.JordanCurve.PlanarGraph.ParallelPaths
import PaperLib.Topology.Path.Arc

/-!
# Appendix B.2 (Part 2): Planarity Preservation of `toBiTwoSAT` and Lemma 13b

Proves that `toBiTwoSAT r` preserves both straight-line planarity (`IsStraightLinePlanarCNF`) and
topological planarity (`IsPlanarCNF`), completing **Lemma 13b** (,
`qpl_paper.tex:679–696`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM Set Function
open scoped BigOperators unitInterval

/-! ### 1. Single-Edge Bipartite Gadget Replacement Graph -/

/-- Internal vertex type of a single bipartite `2-SAT` edge gadget: `6` spine vertices `Fin 6`
(`cl₁, a, cl₂, y, cl₃, b`) together with `3 * r` pendant length-`2` path pairs
`(hub, rayIdx, isLeaf)`. -/
abbrev BiGadgetVert (r : ℕ) : Type :=
  Fin 6 ⊕ (Fin 3 × Fin r × Bool)

/-- Replace a single edge `u ~ v` of `G` by the bipartite `2-SAT` incidence gadget:
`u — 0 — 1 — 2 — 3 — 4 — 5 — v` with `r` pendant length-`2` paths attached at hubs `1`, `3`, `5`. -/
@[expose]
def replaceEdgeByBiGadgetGraph {V : Type*} (G : _root_.SimpleGraph V) (u v : V) (r : ℕ) :
    _root_.SimpleGraph (V ⊕ BiGadgetVert r) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ≠ s(u, v)
    | Sum.inl x, Sum.inr (Sum.inl k) => (x = u ∧ k.1 = 0) ∨ (x = v ∧ k.1 = 5)
    | Sum.inr (Sum.inl k), Sum.inl x => (x = u ∧ k.1 = 0) ∨ (x = v ∧ k.1 = 5)
    | Sum.inl _, Sum.inr (Sum.inr _) => False
    | Sum.inr (Sum.inr _), Sum.inl _ => False
    | Sum.inr (Sum.inl k₁), Sum.inr (Sum.inl k₂) => k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1
    | Sum.inr (Sum.inl k), Sum.inr (Sum.inr (h, _, b)) => b = false ∧ k.1 = 2 * h.1 + 1
    | Sum.inr (Sum.inr (h, _, b)), Sum.inr (Sum.inl k) => b = false ∧ k.1 = 2 * h.1 + 1
    | Sum.inr (Sum.inr (h₁, t₁, b₁)), Sum.inr (Sum.inr (h₂, t₂, b₂)) =>
        h₁ = h₂ ∧ t₁ = t₂ ∧ b₁ ≠ b₂
  symm := ⟨by
    rintro (x | (k₁ | ⟨h₁, t₁, b₁⟩)) (y | (k₂ | ⟨h₂, t₂, b₂⟩)) h
    exacts [⟨h.1.symm, fun heq ↦ h.2 (Sym2.eq_swap.trans heq)⟩, h, h, h, h.symm, h, h, h,
      ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩]⟩
  loopless := ⟨by
    rintro (x | (k | ⟨_, _, b⟩)) h
    exacts [G.loopless.irrefl x h.1, by omega, h.2.2 rfl]⟩

theorem replaceEdgeByBiGadgetGraph_adj {V : Type*} (G : _root_.SimpleGraph V) (u v : V) (r : ℕ)
    (a b : V ⊕ BiGadgetVert r) :
    (replaceEdgeByBiGadgetGraph G u v r).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ≠ s(u, v)
      | Sum.inl x, Sum.inr (Sum.inl k) => (x = u ∧ k.1 = 0) ∨ (x = v ∧ k.1 = 5)
      | Sum.inr (Sum.inl k), Sum.inl x => (x = u ∧ k.1 = 0) ∨ (x = v ∧ k.1 = 5)
      | Sum.inl _, Sum.inr (Sum.inr _) => False
      | Sum.inr (Sum.inr _), Sum.inl _ => False
      | Sum.inr (Sum.inl k₁), Sum.inr (Sum.inl k₂) => k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1
      | Sum.inr (Sum.inl k), Sum.inr (Sum.inr (h, _, b)) => b = false ∧ k.1 = 2 * h.1 + 1
      | Sum.inr (Sum.inr (h, _, b)), Sum.inr (Sum.inl k) => b = false ∧ k.1 = 2 * h.1 + 1
      | Sum.inr (Sum.inr (h₁, t₁, b₁)), Sum.inr (Sum.inr (h₂, t₂, b₂)) =>
          h₁ = h₂ ∧ t₁ = t₂ ∧ b₁ ≠ b₂ := Iff.rfl

/-! ### 2. Straight-Line Planarity of `replaceEdgeByBiGadgetGraph` -/

private def subdivideEdgeK {V : Type*} (G : _root_.SimpleGraph V) (u v : V) :
    (k : ℕ) → _root_.SimpleGraph (V ⊕ Fin k)
  | 0 =>
    { Adj
      | Sum.inl x, Sum.inl y => G.Adj x y
      | _, Sum.inr i => Fin.elim0 i
      | Sum.inr i, _ => Fin.elim0 i
      symm := ⟨by rintro (x | i) (y | j) h; exacts [h.symm, Fin.elim0 j, Fin.elim0 i, Fin.elim0 i]⟩
      loopless := ⟨by rintro (x | i) h; exacts [G.loopless.irrefl x h, Fin.elim0 i]⟩ }
  | k + 1 =>
    { Adj
      | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ≠ s(u, v)
      | Sum.inl x, Sum.inr i => (x = u ∧ i.1 = 0) ∨ (x = v ∧ i.1 = k)
      | Sum.inr i, Sum.inl x => (x = u ∧ i.1 = 0) ∨ (x = v ∧ i.1 = k)
      | Sum.inr i, Sum.inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      symm := ⟨by
        rintro (x | i) (y | j) h
        exacts [⟨h.1.symm, fun heq ↦ h.2 (Sym2.eq_swap.trans heq)⟩, h, h, h.symm]⟩
      loopless := ⟨by rintro (x | i) h; exacts [G.loopless.irrefl x h.1, by omega]⟩ }

private lemma isStraightLinePlanar_subdivideEdgeK {V : Type*} {G : _root_.SimpleGraph V}
    (hG : HasStraightLineDrawing G) {u v : V} (huv : G.Adj u v) :
    ∀ k : ℕ, HasStraightLineDrawing (subdivideEdgeK G u v k)
  | 0 => by
    refine (isStraightLinePlanar_iff_of_iso ?_).mp hG
    exact
      { toFun := Sum.inl
        invFun := Sum.elim id Fin.elim0
        left_inv := fun _ ↦ rfl
        right_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
        map_rel_iff' := Iff.rfl }
  | 1 => by
    have hsub := isStraightLinePlanar_subdivideEdge hG huv
    refine (isStraightLinePlanar_iff_of_iso ?_).mp hsub
    exact
      { toFun := fun o ↦ match o with | some x => Sum.inl x | none => Sum.inr 0
        invFun := fun s ↦ match s with | Sum.inl x => some x | Sum.inr _ => none
        left_inv := by rintro (_ | x) <;> rfl
        right_inv := by
          rintro (x | i)
          · rfl
          · dsimp only; congr 1; exact (Fin.eq_zero i).symm
        map_rel_iff' := by
          rintro (_ | x) (_ | y)
          · simp [subdivideEdgeK]
          · dsimp only [subdivideEdgeK]; simp
          · dsimp only [subdivideEdgeK]; simp
          · dsimp only [subdivideEdgeK]; simp }
  | k + 2 => by
    have ih := isStraightLinePlanar_subdivideEdgeK hG huv (k + 1)
    have hadj : (subdivideEdgeK G u v (k + 1)).Adj (Sum.inr ⟨k, Nat.lt_succ_self k⟩) (Sum.inl v) :=
      Or.inr ⟨rfl, rfl⟩
    have hsub := isStraightLinePlanar_subdivideEdge ih hadj
    refine (isStraightLinePlanar_iff_of_iso ?_).mp hsub
    exact
      { toFun := fun o ↦ match o with
          | some (Sum.inl x) => Sum.inl x
          | some (Sum.inr i) => Sum.inr ⟨i.1, by omega⟩
          | none => Sum.inr ⟨k + 1, by omega⟩
        invFun := fun s ↦ match s with
          | Sum.inl x => some (Sum.inl x)
          | Sum.inr j => if hj : j.1 < k + 1 then some (Sum.inr ⟨j.1, hj⟩) else none
        left_inv := by
          rintro (_ | (x | i))
          · simp
          · rfl
          · simp [i.2]
        right_inv := by
          rintro (x | j)
          · rfl
          · by_cases hj : j.1 < k + 1
            · simp [hj]
            · simp only [hj, ↓reduceDIte]
              congr 1; exact Fin.ext (by have := j.2; dsimp only; omega)
        map_rel_iff' := by
          rintro (_ | (x | i)) (_ | (y | j)) <;> dsimp only [Equiv.coe_fn_mk]
          · rw [subdivideEdgeGraph_adj_none_none]; simp [subdivideEdgeK]
          · rw [subdivideEdgeGraph_adj_none_some]
            change ((y = u ∧ k + 1 = 0) ∨ (y = v ∧ k + 1 = k + 1) ↔
              Sum.inl y = Sum.inr (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∨ Sum.inl y = Sum.inl v)
            simp only [reduceCtorEq, Sum.inl.injEq, false_or]
            simp
          · rw [subdivideEdgeGraph_adj_none_some]
            change (k + 1 + 1 = j.1 ∨ j.1 + 1 = k + 1 ↔
              Sum.inr j = Sum.inr (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∨ Sum.inr j = Sum.inl v)
            simp only [Sum.inr.injEq, Fin.ext_iff, reduceCtorEq, or_false]
            have := j.2; omega
          · rw [subdivideEdgeGraph_adj_some_none]
            change ((x = u ∧ k + 1 = 0) ∨ (x = v ∧ k + 1 = k + 1) ↔
              Sum.inl x = Sum.inr (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∨ Sum.inl x = Sum.inl v)
            simp only [reduceCtorEq, Sum.inl.injEq, false_or]
            simp
          · rw [subdivideEdgeGraph_adj_some_some]
            change (G.Adj x y ∧ s(x, y) ≠ s(u, v) ↔
              (G.Adj x y ∧ s(x, y) ≠ s(u, v)) ∧
                s(Sum.inl x, Sum.inl y) ≠
                  s(Sum.inr (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)), Sum.inl v))
            simp
          · rw [subdivideEdgeGraph_adj_some_some]
            change ((x = u ∧ j.1 = 0) ∨ (x = v ∧ j.1 = k + 1) ↔
              ((x = u ∧ j.1 = 0) ∨ (x = v ∧ j.1 = k)) ∧
                s(Sum.inl x, Sum.inr j) ≠
                  s(Sum.inr (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)), Sum.inl v))
            have := j.2
            have hne_uv : u ≠ v := huv.ne
            simp only [ne_eq, Sym2.eq_iff, reduceCtorEq, false_and, Sum.inl.injEq,
              Sum.inr.injEq, Fin.ext_iff, false_or]
            constructor
            · rintro (⟨rfl, hj0⟩ | ⟨rfl, hjk1⟩)
              · exact ⟨Or.inl ⟨rfl, hj0⟩, fun ⟨h1, _⟩ ↦ hne_uv h1⟩
              · omega
            · rintro ⟨⟨rfl, hj0⟩ | ⟨rfl, hjk⟩, h2⟩
              · exact Or.inl ⟨rfl, hj0⟩
              · exact (h2 ⟨rfl, hjk⟩).elim
          · rw [subdivideEdgeGraph_adj_some_none]
            change (i.1 + 1 = k + 1 ∨ k + 1 + 1 = i.1 ↔
              Sum.inr i = Sum.inr (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∨ Sum.inr i = Sum.inl v)
            simp only [Sum.inr.injEq, Fin.ext_iff, reduceCtorEq, or_false]
            have := i.2; omega
          · rw [subdivideEdgeGraph_adj_some_some]
            change ((y = u ∧ i.1 = 0) ∨ (y = v ∧ i.1 = k + 1) ↔
              ((y = u ∧ i.1 = 0) ∨ (y = v ∧ i.1 = k)) ∧
                s(Sum.inr i, Sum.inl y) ≠
                  s(Sum.inr (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)), Sum.inl v))
            have := i.2
            simp only [ne_eq, Sym2.eq_iff, Sum.inr.injEq, Fin.ext_iff, Sum.inl.injEq,
              reduceCtorEq, and_false, or_false]
            constructor
            · rintro (⟨rfl, hi0⟩ | ⟨rfl, hik1⟩)
              · exact ⟨Or.inl ⟨rfl, hi0⟩, fun ⟨_, h1⟩ ↦ huv.ne h1⟩
              · omega
            · rintro ⟨⟨rfl, hi0⟩ | ⟨rfl, hik⟩, h2⟩
              · exact Or.inl ⟨rfl, hi0⟩
              · exact (h2 ⟨hik, rfl⟩).elim
          · rw [subdivideEdgeGraph_adj_some_some]
            change (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ↔
              (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧
                s(Sum.inr i, Sum.inr j) ≠
                  s(Sum.inr (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)), Sum.inl v))
            simp }

private def attachPendantTwoPathsList {W : Type*} (G : _root_.SimpleGraph W)
    (hubs : List W) : _root_.SimpleGraph (W ⊕ (Fin hubs.length × Bool)) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr (idx, b) => b = false ∧ x = hubs[idx.1]
    | Sum.inr (idx, b), Sum.inl x => b = false ∧ x = hubs[idx.1]
    | Sum.inr (i₁, b₁), Sum.inr (i₂, b₂) => i₁ = i₂ ∧ b₁ ≠ b₂
  symm := ⟨by
    rintro (x | p) (y | q) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | p) h
    · exact G.loopless.irrefl x h
    · exact h.2 rfl⟩

private lemma isStraightLinePlanar_attachPendantTwoPathsList {W : Type*} [Finite W]
    {G : _root_.SimpleGraph W} (hG : HasStraightLineDrawing G) :
    ∀ hubs : List W, HasStraightLineDrawing (attachPendantTwoPathsList G hubs)
  | [] => by
    refine (isStraightLinePlanar_iff_of_iso ?_).mp hG
    exact
      { toFun := Sum.inl
        invFun := Sum.elim id (fun p ↦ Fin.elim0 p.1)
        left_inv := fun _ ↦ rfl
        right_inv := by rintro (x | p); exacts [rfl, Fin.elim0 p.1]
        map_rel_iff' := Iff.rfl }
  | w₀ :: tl => by
    have ih := isStraightLinePlanar_attachPendantTwoPathsList hG tl
    have hp := isStraightLinePlanar_attachPendantPath ih (Sum.inl w₀) 2
    refine (isStraightLinePlanar_iff_of_iso ?_).mp hp
    exact
      { toFun := fun z ↦ match z with
          | Sum.inl (Sum.inl x) => Sum.inl x
          | Sum.inl (Sum.inr (i, b)) => Sum.inr (i.succ, b)
          | Sum.inr k => Sum.inr (0, decide (k.1 = 1))
        invFun := fun z ↦ match z with
          | Sum.inl x => Sum.inl (Sum.inl x)
          | Sum.inr (idx, b) =>
              if h0 : idx.1 = 0 then Sum.inr (if b then 1 else 0)
              else Sum.inl (Sum.inr (⟨idx.1 - 1, by have := idx.2; simp at this; omega⟩, b))
        left_inv := by
          rintro ((x | ⟨i, b⟩) | k)
          · rfl
          · simp
          · dsimp only
            rcases k with ⟨_ | _ | k, hk⟩
            · simp
            · simp
            · omega
        right_inv := by
          rintro (x | ⟨⟨_ | i, hi⟩, b⟩)
          · rfl
          · cases b <;> simp
          · simp
        map_rel_iff' := by
          rintro ((x | ⟨i, b⟩) | k) ((y | ⟨j, c⟩) | l) <;> dsimp only [Equiv.coe_fn_mk]
          · rw [attachPendantPathGraph_adj_inl_inl]; rfl
          · rw [attachPendantPathGraph_adj_inl_inl]; rfl
          · rw [attachPendantPathGraph_adj_inl_inr]
            dsimp only [attachPendantTwoPathsList]
            rcases l with ⟨_ | _ | l, hl⟩
            · simp [and_comm]
            · simp
            · omega
          · rw [attachPendantPathGraph_adj_inl_inl]; rfl
          · rw [attachPendantPathGraph_adj_inl_inl]
            dsimp only [attachPendantTwoPathsList]; simp [Fin.succ_inj]
          · rw [attachPendantPathGraph_adj_inl_inr]
            dsimp only [attachPendantTwoPathsList]
            simp [Fin.succ_ne_zero]
          · rw [attachPendantPathGraph_adj_inr_inl]
            dsimp only [attachPendantTwoPathsList]
            rcases k with ⟨_ | _ | k, hk⟩
            · simp [and_comm]
            · simp
            · omega
          · rw [attachPendantPathGraph_adj_inr_inl]
            dsimp only [attachPendantTwoPathsList]
            simp [Ne.symm (Fin.succ_ne_zero j)]
          · rw [attachPendantPathGraph_adj_inr_inr]
            dsimp only [attachPendantTwoPathsList]
            rcases k with ⟨_ | _ | _, hk⟩ <;> rcases l with ⟨_ | _ | _, hl⟩ <;>
              (try omega) <;> simp }

theorem isStraightLinePlanar_replaceEdgeByBiGadget {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hG : HasStraightLineDrawing G) {u v : V} (huv : G.Adj u v) (r : ℕ) :
    HasStraightLineDrawing (replaceEdgeByBiGadgetGraph G u v r) := by
  have h6 := isStraightLinePlanar_subdivideEdgeK hG huv 6
  let hubs : List (V ⊕ Fin 6) :=
    (List.finRange 3).flatMap fun h ↦
      List.replicate r (Sum.inr ⟨2 * h.1 + 1, by omega⟩)
  have hlen : hubs.length = 3 * r := by
    simp [hubs, List.length_flatMap, List.map_const']; ring
  have hhub_get : ∀ (h : Fin 3) (t : Fin r),
      hubs[h.1 * r + t.1]'(by rw [hlen]; nlinarith [h.2, t.2]) =
        Sum.inr ⟨2 * h.1 + 1, by omega⟩ := by
    intro h t
    have hr_pos : 0 < r := by have := t.2; omega
    have hsplit : hubs =
        List.replicate r (Sum.inr (1 : Fin 6)) ++
          List.replicate r (Sum.inr (3 : Fin 6)) ++
          List.replicate r (Sum.inr (5 : Fin 6)) := by
      simp [hubs, List.finRange_succ]
    rcases h with ⟨_ | _ | _ | h, hh⟩
    · simp only [hsplit, zero_mul, zero_add]
      rw [List.getElem_append_left (by simp; have := t.2; omega),
        List.getElem_append_left (by simp), List.getElem_replicate]
      rfl
    · simp only [hsplit]
      rw [List.getElem_append_left (by simp),
        List.getElem_append_right (by simp), List.getElem_replicate]
      rfl
    · simp only [hsplit]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      rfl
    · omega
  have hp := isStraightLinePlanar_attachPendantTwoPathsList h6 hubs
  refine (isStraightLinePlanar_iff_of_iso ?_).mp hp
  have hnonempty : r = 0 ∨ 0 < r := Nat.eq_zero_or_pos r
  exact
    { toFun := fun z ↦ match z with
        | Sum.inl (Sum.inl x) => Sum.inl x
        | Sum.inl (Sum.inr k) => Sum.inr (Sum.inl k)
        | Sum.inr (idx, b) =>
            have hidx_lt : idx.1 < 3 * r := hlen ▸ idx.2
            have hr0 : 0 < r := by omega
            let h : Fin 3 := ⟨idx.1 / r, (Nat.div_lt_iff_lt_mul hr0).mpr (by omega)⟩
            let t : Fin r := ⟨idx.1 % r, Nat.mod_lt _ hr0⟩
            Sum.inr (Sum.inr (h, t, b))
      invFun := fun z ↦ match z with
        | Sum.inl x => Sum.inl (Sum.inl x)
        | Sum.inr (Sum.inl k) => Sum.inl (Sum.inr k)
        | Sum.inr (Sum.inr (h, t, b)) =>
            Sum.inr (⟨h.1 * r + t.1, by rw [hlen]; nlinarith [h.2, t.2]⟩, b)
      left_inv := by
        rintro ((x | k) | ⟨idx, b⟩)
        · rfl
        · rfl
        · dsimp only
          congr 1; refine Prod.ext (Fin.ext ?_) rfl
          dsimp only
          have hdiv := Nat.div_add_mod idx.1 r
          have hmul : r * (idx.1 / r) = (idx.1 / r) * r := mul_comm _ _
          omega
      right_inv := by
        rintro (x | (k | ⟨h, t, b⟩))
        · rfl
        · rfl
        · dsimp only
          have hr0 : 0 < r := by have := t.2; omega
          have hsum : h.1 * r + t.1 = t.1 + r * h.1 := by ring
          have hd : (h.1 * r + t.1) / r = h.1 := by
            rw [hsum, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_zero_iff.mpr (Or.inr t.2), zero_add]
          have hm : (h.1 * r + t.1) % r = t.1 := by
            rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]
          congr 2; refine Prod.ext (Fin.ext hd) (Prod.ext (Fin.ext hm) rfl)
      map_rel_iff' := by
        rcases hnonempty with rfl | hr0
        · rintro ((x | k) | ⟨idx, b⟩) ((y | l) | ⟨jdx, c⟩) <;> dsimp only [Equiv.coe_fn_mk]
          · rfl
          · rfl
          · exact Fin.elim0 ⟨jdx.1, by have := jdx.2; omega⟩
          · rfl
          · rfl
          · exact Fin.elim0 ⟨jdx.1, by have := jdx.2; omega⟩
          · exact Fin.elim0 ⟨idx.1, by have := idx.2; omega⟩
          · exact Fin.elim0 ⟨idx.1, by have := idx.2; omega⟩
          · exact Fin.elim0 ⟨idx.1, by have := idx.2; omega⟩
        · have hhub_val : ∀ idx : Fin hubs.length,
              hubs[idx.1] = Sum.inr ⟨2 * (idx.1 / r) + 1, by
                have hlt : idx.1 < 3 * r := hlen ▸ idx.2
                have : idx.1 / r < 3 := (Nat.div_lt_iff_lt_mul hr0).mpr (by omega)
                omega⟩ := by
            intro idx
            have hlt : idx.1 < 3 * r := hlen ▸ idx.2
            have hdiv3 : idx.1 / r < 3 := (Nat.div_lt_iff_lt_mul hr0).mpr (by omega)
            have h_idx : idx.1 = (idx.1 / r) * r + idx.1 % r := by
              have := Nat.div_add_mod idx.1 r; linarith [mul_comm r (idx.1 / r)]
            have hget := hhub_get ⟨idx.1 / r, hdiv3⟩ ⟨idx.1 % r, Nat.mod_lt _ hr0⟩
            simpa [← h_idx] using hget
          rintro ((x | k) | ⟨idx, b⟩) ((y | l) | ⟨jdx, c⟩) <;> dsimp only [Equiv.coe_fn_mk]
          · rfl
          · rfl
          · change False ↔ (c = false ∧ Sum.inl x = hubs[jdx.1])
            rw [hhub_val jdx]; simp
          · rfl
          · rfl
          · change (c = false ∧ k.1 = 2 * (jdx.1 / r) + 1) ↔
              (c = false ∧ Sum.inr k = hubs[jdx.1])
            rw [hhub_val jdx]; simp [Fin.ext_iff]
          · change False ↔ (b = false ∧ Sum.inl y = hubs[idx.1])
            rw [hhub_val idx]; simp
          · change (b = false ∧ l.1 = 2 * (idx.1 / r) + 1) ↔
              (b = false ∧ Sum.inr l = hubs[idx.1])
            rw [hhub_val idx]; simp [Fin.ext_iff]
          · have h1 : idx = jdx ↔ idx.1 / r = jdx.1 / r ∧ idx.1 % r = jdx.1 % r := by
              rw [Fin.ext_iff]
              constructor
              · rintro h; rw [h]; exact ⟨rfl, rfl⟩
              · rintro ⟨hd, hm⟩
                rw [← Nat.div_add_mod idx.1 r, ← Nat.div_add_mod jdx.1 r, hd, hm]
            change ((⟨idx.1 / r, _⟩ : Fin 3) = ⟨jdx.1 / r, _⟩ ∧
              (⟨idx.1 % r, _⟩ : Fin r) = ⟨jdx.1 % r, _⟩ ∧ b ≠ c) ↔ (idx = jdx ∧ b ≠ c)
            simp [Fin.ext_iff, h1, and_assoc] }

/-! ### 3. Topological Planarity of `replaceEdgeByBiGadgetGraph` via Ball Surgery -/

private lemma normSq_affine_chord {z₁ z₂ p₀ : ℂ} {δ : ℝ}
    (hz₁ : ‖z₁ - p₀‖ = δ) (hz₂ : ‖z₂ - p₀‖ = δ) (x : ℝ) :
    ‖(z₁ + (x : ℂ) * (z₂ - z₁)) - p₀‖ ^ 2 = δ ^ 2 - x * (1 - x) * ‖z₂ - z₁‖ ^ 2 := by
  have h1 : Complex.normSq (z₁ - p₀) = δ ^ 2 := by rw [Complex.normSq_eq_norm_sq, hz₁]
  have h2 : Complex.normSq (z₂ - p₀) = δ ^ 2 := by rw [Complex.normSq_eq_norm_sq, hz₂]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have halg : (z₁ + (x : ℂ) * (z₂ - z₁)) - p₀ =
      ((1 - x : ℝ) : ℂ) * (z₁ - p₀) + (x : ℂ) * (z₂ - p₀) := by push_cast; ring
  have hdiff : z₂ - z₁ = (z₂ - p₀) - (z₁ - p₀) := by ring
  rw [halg, hdiff]
  set u₁ := z₁ - p₀
  set u₂ := z₂ - p₀
  have hid : Complex.normSq (((1 - x : ℝ) : ℂ) * u₁ + (x : ℂ) * u₂) =
      (1 - x) * Complex.normSq u₁ + x * Complex.normSq u₂ -
        x * (1 - x) * Complex.normSq (u₂ - u₁) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hid, h1, h2]
  ring

private lemma segment_ioo_eq_openSegment (a b : ℂ) :
    _root_.Path.segment a b '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  ext z; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht1, ht0, sub_add_cancel _ _, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨r1, r2, hr1, hr2, hr12, rfl⟩
    have hr2_lt : r2 < 1 := by linarith
    refine ⟨⟨r2, hr2.le, hr2_lt.le⟩, ⟨hr2, hr2_lt⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, show 1 - r2 = r1 by linarith]

private structure BiGadgetBallData {V : Type*} {G : _root_.SimpleGraph V}
    (ν : V → ℂ) (γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y))
    {u v : V} (huv : G.Adj u v) where
  p₀ : ℂ
  δ : ℝ
  t₁ : unitInterval
  t₂ : unitInterval
  h_ht : ℝ
  hδ_pos : 0 < δ
  hν_out : ∀ w : V, δ < ‖ν w - p₀‖
  hother_out : ∀ {x y : V} (hxy : G.Adj x y), s(x, y) ≠ s(u, v) →
    ∀ t : unitInterval, δ < ‖γ hxy t - p₀‖
  ht₁_pos : 0 < (t₁ : ℝ)
  ht₂_lt_one : (t₂ : ℝ) < 1
  ht₁_lt_t₂ : (t₁ : ℝ) < (t₂ : ℝ)
  hout_before : ∀ s : unitInterval, (s : ℝ) < (t₁ : ℝ) → δ < ‖γ huv s - p₀‖
  hout_after : ∀ s : unitInterval, (t₂ : ℝ) < (s : ℝ) → δ < ‖γ huv s - p₀‖
  ht₁_norm : ‖γ huv t₁ - p₀‖ = δ
  ht₂_norm : ‖γ huv t₂ - p₀‖ = δ
  hz_ne : γ huv t₂ - γ huv t₁ ≠ 0
  hh_pos : 0 < h_ht
  hh_le : h_ht ≤ 1 / 12
  hloc_x_lt_δ : ∀ x : ℝ, 0 < x → x < 1 →
    ‖γ huv t₁ + (x : ℂ) * (γ huv t₂ - γ huv t₁) - p₀‖ < δ
  hloc_box_lt_δ : ∀ x y : ℝ, 1 / 12 ≤ x → x ≤ 11 / 12 → |y| ≤ h_ht →
    ‖γ huv t₁ + ((x : ℂ) + (y : ℂ) * Complex.I) * (γ huv t₂ - γ huv t₁) - p₀‖ < δ

private lemma exists_biGadgetBallData {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)}
    (hD : G.IsPlanarDrawing ν γ) {u v : V} (huv : G.Adj u v) :
    Nonempty (BiGadgetBallData ν γ huv) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let γ₀ := γ huv
  have hγ₀_inj : Injective γ₀ := hD.injective_arc huv
  let m₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₀ : ℂ := γ₀ m₀
  have hm₀_ioo : m₀ ∈ Set.Ioo (0 : unitInterval) 1 :=
    ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
  let OtherEdge := {p : V × V // G.Adj p.1 p.2 ∧ s(p.1, p.2) ≠ s(u, v)}
  let K_other : Set ℂ := Set.range ν ∪ ⋃ e : OtherEdge, Set.range (γ e.2.1)
  have hK_compact : IsCompact K_other :=
    (Set.finite_range ν).isCompact.union
      (isCompact_iUnion fun e ↦ isCompact_range (γ e.2.1).continuous)
  have hp₀_notMem : p₀ ∉ K_other := by
    rintro (⟨w, hw⟩ | hp)
    · exact hD.vertex_notMem_image_Ioo huv w (hw ▸ mem_image_of_mem _ hm₀_ioo)
    · obtain ⟨e, ⟨t, ht⟩⟩ := Set.mem_iUnion.mp hp
      by_cases ht0 : t = 0
      · subst ht0
        exact hD.vertex_notMem_image_Ioo huv e.1.1
          (by rw [← (γ e.2.1).source, ht]; exact mem_image_of_mem _ hm₀_ioo)
      · by_cases ht1 : t = 1
        · subst ht1
          exact hD.vertex_notMem_image_Ioo huv e.1.2
            (by rw [← (γ e.2.1).target, ht]; exact mem_image_of_mem _ hm₀_ioo)
        · have ht_ioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
            ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
          exact Set.disjoint_left.mp (hD.disjoint_image_Ioo huv e.2.1 e.2.2.symm)
            (mem_image_of_mem _ hm₀_ioo) ⟨t, ht_ioo, ht⟩
  obtain ⟨δ₀, hδ₀_pos, hball_sub⟩ :=
    Metric.isOpen_iff.mp hK_compact.isClosed.isOpen_compl p₀ hp₀_notMem
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hK_out : ∀ z ∈ K_other, δ < ‖z - p₀‖ := by
    intro z hz
    by_contra hle
    push Not at hle
    have hz_ball : z ∈ Metric.ball p₀ δ₀ := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp [δ] at hle; linarith
    exact hball_sub hz_ball hz
  have hν_out : ∀ w : V, δ < ‖ν w - p₀‖ := fun w ↦ hK_out (ν w) (Or.inl ⟨w, rfl⟩)
  have hother_out : ∀ {x y : V} (hxy : G.Adj x y), s(x, y) ≠ s(u, v) →
      ∀ t : unitInterval, δ < ‖γ hxy t - p₀‖ := fun {x y} hxy hne t ↦
    hK_out (γ hxy t) (Or.inr (Set.mem_iUnion.mpr ⟨⟨(x, y), hxy, hne⟩, ⟨t, rfl⟩⟩))
  let T_hit : Set unitInterval := γ₀ ⁻¹' Metric.closedBall p₀ δ
  have hT_closed : IsClosed T_hit := Metric.isClosed_closedBall.preimage γ₀.continuous
  have hT_compact : IsCompact T_hit := IsCompact.of_isClosed_subset isCompact_univ hT_closed
    (subset_univ _)
  let S_hit : Set ℝ := Subtype.val '' T_hit
  have hS_closed : IsClosed S_hit := (hT_compact.image continuous_subtype_val).isClosed
  have hm₀_T : m₀ ∈ T_hit := by
    change dist (γ₀ m₀) p₀ ≤ δ
    simp [p₀, hδ_pos.le]
  have hS_ne : S_hit.Nonempty := ⟨1 / 2, m₀, hm₀_T, rfl⟩
  have hS_bddBelow : BddBelow S_hit := ⟨0, by rintro _ ⟨s, _, rfl⟩; exact s.2.1⟩
  have hS_bddAbove : BddAbove S_hit := ⟨1, by rintro _ ⟨s, _, rfl⟩; exact s.2.2⟩
  obtain ⟨t₁, ht₁_T, ht₁_eq⟩ := hS_closed.csInf_mem hS_ne hS_bddBelow
  obtain ⟨t₂, ht₂_T, ht₂_eq⟩ := hS_closed.csSup_mem hS_ne hS_bddAbove
  have ht₁_le_δ : ‖γ₀ t₁ - p₀‖ ≤ δ := by
    simpa [T_hit, Metric.mem_closedBall, dist_eq_norm] using ht₁_T
  have ht₂_le_δ : ‖γ₀ t₂ - p₀‖ ≤ δ := by
    simpa [T_hit, Metric.mem_closedBall, dist_eq_norm] using ht₂_T
  have ht₁_pos : 0 < (t₁ : ℝ) := by
    refine lt_of_le_of_ne t₁.2.1 fun h0 ↦ ?_
    have ht1_0 : t₁ = 0 := Subtype.ext h0.symm
    rw [ht1_0, γ₀.source] at ht₁_le_δ
    linarith [hν_out u]
  have ht₂_lt_one : (t₂ : ℝ) < 1 := by
    refine lt_of_le_of_ne t₂.2.2 fun h1 ↦ ?_
    have ht2_1 : t₂ = 1 := Subtype.ext h1
    rw [ht2_1, γ₀.target] at ht₂_le_δ
    linarith [hν_out v]
  have hout_before : ∀ s : unitInterval, (s : ℝ) < (t₁ : ℝ) → δ < ‖γ₀ s - p₀‖ := by
    intro s hs_lt
    by_contra hle; push Not at hle
    have hs_S : (s : ℝ) ∈ S_hit :=
      ⟨s, by simpa [T_hit, Metric.mem_closedBall, dist_eq_norm] using hle, rfl⟩
    linarith [csInf_le hS_bddBelow hs_S, ht₁_eq]
  have hout_after : ∀ s : unitInterval, (t₂ : ℝ) < (s : ℝ) → δ < ‖γ₀ s - p₀‖ := by
    intro s hs_gt
    by_contra hle; push Not at hle
    have hs_S : (s : ℝ) ∈ S_hit :=
      ⟨s, by simpa [T_hit, Metric.mem_closedBall, dist_eq_norm] using hle, rfl⟩
    linarith [le_csSup hS_bddAbove hs_S, ht₂_eq]
  have ht₁_norm : ‖γ₀ t₁ - p₀‖ = δ := by
    refine le_antisymm ht₁_le_δ ?_
    by_contra hlt; push Not at hlt
    have hcont : Continuous (fun s : unitInterval ↦ ‖γ₀ s - p₀‖) :=
      (γ₀.continuous.sub continuous_const).norm
    obtain ⟨ε, hε, hclose⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (δ - ‖γ₀ t₁ - p₀‖)
      (sub_pos.mpr hlt)
    let sVal : ℝ := (t₁ : ℝ) - min ((t₁ : ℝ) / 2) (ε / 2)
    have hm1 : 0 < min ((t₁ : ℝ) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
    have hm2 : min ((t₁ : ℝ) / 2) (ε / 2) ≤ (t₁ : ℝ) / 2 := min_le_left _ _
    have hm3 : min ((t₁ : ℝ) / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
    let s : unitInterval := ⟨sVal, by dsimp [sVal]; linarith, by dsimp [sVal]; linarith [t₁.2.2]⟩
    have hdist_lt : dist s t₁ < ε := by
      rw [Subtype.dist_eq, Real.dist_eq]; dsimp [s, sVal]
      rw [abs_of_neg (by linarith)]; linarith
    have := abs_lt.mp (by simpa [Real.dist_eq] using hclose hdist_lt)
    linarith [hout_before s (by dsimp [s, sVal]; linarith)]
  have ht₂_norm : ‖γ₀ t₂ - p₀‖ = δ := by
    refine le_antisymm ht₂_le_δ ?_
    by_contra hlt; push Not at hlt
    have hcont : Continuous (fun s : unitInterval ↦ ‖γ₀ s - p₀‖) :=
      (γ₀.continuous.sub continuous_const).norm
    obtain ⟨ε, hε, hclose⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (δ - ‖γ₀ t₂ - p₀‖)
      (sub_pos.mpr hlt)
    let sVal : ℝ := (t₂ : ℝ) + min ((1 - (t₂ : ℝ)) / 2) (ε / 2)
    have hm1 : 0 < min ((1 - (t₂ : ℝ)) / 2) (ε / 2) := lt_min (by linarith) (by linarith)
    have hm2 : min ((1 - (t₂ : ℝ)) / 2) (ε / 2) ≤ (1 - (t₂ : ℝ)) / 2 := min_le_left _ _
    have hm3 : min ((1 - (t₂ : ℝ)) / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
    let s : unitInterval := ⟨sVal, by dsimp [sVal]; linarith [t₂.2.1], by dsimp [sVal]; linarith⟩
    have hdist_lt : dist s t₂ < ε := by
      rw [Subtype.dist_eq, Real.dist_eq]; dsimp [s, sVal]
      rw [abs_of_pos (by linarith)]; linarith
    have := abs_lt.mp (by simpa [Real.dist_eq] using hclose hdist_lt)
    linarith [hout_after s (by dsimp [s, sVal]; linarith)]
  let z₁ : ℂ := γ₀ t₁
  let z₂ : ℂ := γ₀ t₂
  have ht₁_lt_half : (t₁ : ℝ) < 1 / 2 := by
    have hle : (t₁ : ℝ) ≤ 1 / 2 := ht₁_eq ▸ csInf_le hS_bddBelow ⟨m₀, hm₀_T, rfl⟩
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have htm : t₁ = m₀ := Subtype.ext heq
    rw [htm] at ht₁_norm; simp [p₀] at ht₁_norm; linarith
  have hhalf_lt_t₂ : 1 / 2 < (t₂ : ℝ) := by
    have hle : (1 / 2 : ℝ) ≤ (t₂ : ℝ) := ht₂_eq ▸ le_csSup hS_bddAbove ⟨m₀, hm₀_T, rfl⟩
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have htm : t₂ = m₀ := Subtype.ext heq.symm
    rw [htm] at ht₂_norm; simp [p₀] at ht₂_norm; linarith
  have hz_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (hγ₀_inj.ne (fun h ↦ by
    have := congrArg Subtype.val h; linarith))
  let d_seg : ℝ := ‖z₂ - z₁‖
  have hd_pos : 0 < d_seg := norm_pos_iff.mpr hz_ne
  have hd_le_2δ : d_seg ≤ 2 * δ := by
    calc d_seg = ‖(z₂ - p₀) - (z₁ - p₀)‖ := by dsimp [d_seg]; ring_nf
      _ ≤ ‖z₂ - p₀‖ + ‖z₁ - p₀‖ := norm_sub_le _ _
      _ = 2 * δ := by rw [ht₁_norm, ht₂_norm]; ring
  let ρ : ℝ := Real.sqrt (δ ^ 2 - d_seg ^ 2 / 16)
  have hρ_nonneg : 0 ≤ δ ^ 2 - d_seg ^ 2 / 16 := by nlinarith [hd_le_2δ]
  have hρ_lt_δ : ρ < δ := by
    have hsq : ρ ^ 2 < δ ^ 2 := by
      rw [Real.sq_sqrt hρ_nonneg]
      have : 0 < d_seg ^ 2 / 16 := by positivity
      linarith
    nlinarith [Real.sqrt_nonneg (δ ^ 2 - d_seg ^ 2 / 16)]
  let h_ht : ℝ := min (1 / 12) ((δ - ρ) / (2 * d_seg))
  have hh_pos : 0 < h_ht := lt_min (by norm_num) (div_pos (sub_pos.mpr hρ_lt_δ) (by positivity))
  refine ⟨⟨p₀, δ, t₁, t₂, h_ht, hδ_pos, hν_out, hother_out, ht₁_pos, ht₂_lt_one,
    ht₁_lt_half.trans hhalf_lt_t₂, hout_before, hout_after, ht₁_norm, ht₂_norm, hz_ne,
    hh_pos, min_le_left _ _, ?_, ?_⟩⟩
  · intro x hx0 hx1
    have hsq : ‖z₁ + (x : ℂ) * (z₂ - z₁) - p₀‖ ^ 2 < δ ^ 2 := by
      rw [normSq_affine_chord ht₁_norm ht₂_norm x]
      have : 0 < 1 - x := by linarith
      have hpos_prod : 0 < x * (1 - x) * d_seg ^ 2 := by positivity
      dsimp [d_seg] at hpos_prod; linarith
    nlinarith [norm_nonneg (z₁ + (x : ℂ) * (z₂ - z₁) - p₀)]
  · intro x y hx1 hx2 hy
    have hx_prod : 1 / 16 ≤ x * (1 - x) := by nlinarith
    have hbase_sq : ‖z₁ + (x : ℂ) * (z₂ - z₁) - p₀‖ ^ 2 ≤ ρ ^ 2 := by
      rw [normSq_affine_chord ht₁_norm ht₂_norm x, Real.sq_sqrt hρ_nonneg]
      have : d_seg ^ 2 / 16 ≤ x * (1 - x) * d_seg ^ 2 := by nlinarith [sq_nonneg d_seg]
      dsimp [d_seg] at this; linarith
    have hbase_le : ‖z₁ + (x : ℂ) * (z₂ - z₁) - p₀‖ ≤ ρ := by
      nlinarith [norm_nonneg (z₁ + (x : ℂ) * (z₂ - z₁) - p₀),
        Real.sqrt_nonneg (δ ^ 2 - d_seg ^ 2 / 16)]
    have hdiff : (z₁ + ((x : ℂ) + (y : ℂ) * Complex.I) * (z₂ - z₁)) -
        (z₁ + (x : ℂ) * (z₂ - z₁)) = (y : ℂ) * Complex.I * (z₂ - z₁) := by ring
    have hnorm_diff : ‖(z₁ + ((x : ℂ) + (y : ℂ) * Complex.I) * (z₂ - z₁)) -
        (z₁ + (x : ℂ) * (z₂ - z₁))‖ ≤ (δ - ρ) / 2 := by
      rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have h1 : h_ht ≤ (δ - ρ) / (2 * d_seg) := min_le_right _ _
      have h2 : |y| * d_seg ≤ ((δ - ρ) / (2 * d_seg)) * d_seg :=
        mul_le_mul_of_nonneg_right (hy.trans h1) hd_pos.le
      have h3 : ((δ - ρ) / (2 * d_seg)) * d_seg = (δ - ρ) / 2 := by field_simp [hd_pos.ne']
      dsimp [d_seg] at h2 h3 ⊢; linarith
    calc ‖z₁ + ((x : ℂ) + (y : ℂ) * Complex.I) * (z₂ - z₁) - p₀‖
        = ‖(z₁ + (x : ℂ) * (z₂ - z₁) - p₀) +
            ((z₁ + ((x : ℂ) + (y : ℂ) * Complex.I) * (z₂ - z₁)) -
              (z₁ + (x : ℂ) * (z₂ - z₁)))‖ := by ring_nf
      _ ≤ ‖z₁ + (x : ℂ) * (z₂ - z₁) - p₀‖ +
            ‖(z₁ + ((x : ℂ) + (y : ℂ) * Complex.I) * (z₂ - z₁)) -
              (z₁ + (x : ℂ) * (z₂ - z₁))‖ := norm_add_le _ _
      _ ≤ ρ + (δ - ρ) / 2 := add_le_add hbase_le hnorm_diff
      _ < δ := by linarith

private noncomputable def biGadgetLoc (z₁ z₂ : ℂ) (p : ℝ × ℝ) : ℂ :=
  z₁ + ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * (z₂ - z₁)

private noncomputable def biGadgetDx {r : ℕ} (t : Fin r) : ℝ :=
  (t.1 + 1 : ℝ) / (24 * (r + 1 : ℝ))

private noncomputable def biGadgetXHub (h : Fin 3) : ℝ :=
  (2 * h.1 + 1 : ℝ) / 6

private noncomputable def biGadgetPtCoord (h_ht : ℝ) {r : ℕ} : BiGadgetVert r → ℝ × ℝ
  | Sum.inl k => ((k.1 : ℝ) / 6, 0)
  | Sum.inr (h, t, false) => (biGadgetXHub h + biGadgetDx t, h_ht / 2)
  | Sum.inr (h, t, true) => (biGadgetXHub h + 2 * biGadgetDx t, h_ht)

private lemma biGadgetLoc_comb (z₁ z₂ : ℂ) (p q : ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) :
    a • biGadgetLoc z₁ z₂ p + b • biGadgetLoc z₁ z₂ q =
      biGadgetLoc z₁ z₂ (a * p.1 + b * q.1, a * p.2 + b * q.2) := by
  have hb : a = 1 - b := by linarith
  rw [hb, Complex.real_smul, Complex.real_smul]
  dsimp only [biGadgetLoc]
  push_cast
  ring

private lemma biGadgetDx_pos {r : ℕ} (t : Fin r) : 0 < biGadgetDx t := by
  dsimp [biGadgetDx]; positivity

private lemma biGadgetDx_le {r : ℕ} (t : Fin r) : biGadgetDx t ≤ 1 / 24 := by
  dsimp [biGadgetDx]
  rw [div_le_iff₀ (by positivity)]
  have : (t.1 : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast t.2
  linarith

private lemma biGadget_openSegment_props {V : Type*} {G : _root_.SimpleGraph V} {u v : V}
    {r : ℕ} {z₁ z₂ p₀ : ℂ} {δ h_ht : ℝ}
    (hh_pos : 0 < h_ht)
    (hloc_x : ∀ x : ℝ, 0 < x → x < 1 → ‖biGadgetLoc z₁ z₂ (x, 0) - p₀‖ < δ)
    (hloc_box : ∀ x y : ℝ, 1 / 12 ≤ x → x ≤ 11 / 12 → |y| ≤ h_ht →
      ‖biGadgetLoc z₁ z₂ (x, y) - p₀‖ < δ)
    {q₁ q₂ : BiGadgetVert r}
    (hadj : (replaceEdgeByBiGadgetGraph G u v r).Adj (Sum.inr q₁) (Sum.inr q₂))
    {z : ℂ} (hz : z ∈ openSegment ℝ (biGadgetLoc z₁ z₂ (biGadgetPtCoord h_ht q₁))
      (biGadgetLoc z₁ z₂ (biGadgetPtCoord h_ht q₂))) :
    ‖z - p₀‖ < δ ∧
      ((∃ k : Fin 5, s(q₁, q₂) = s(Sum.inl ⟨k.1, by omega⟩, Sum.inl ⟨k.1 + 1, by omega⟩) ∧
          ∃ x : ℝ, (k.1 : ℝ) / 6 < x ∧ x < (k.1 + 1 : ℝ) / 6 ∧ z = biGadgetLoc z₁ z₂ (x, 0)) ∨
       (∃ (h : Fin 3) (t : Fin r) (isOuter : Bool),
          s(q₁, q₂) = (if isOuter then
              s(Sum.inr (h, t, false), Sum.inr (h, t, true))
            else
              s(Sum.inl ⟨2 * h.1 + 1, by omega⟩, Sum.inr (h, t, false))) ∧
          ∃ x y : ℝ, z = biGadgetLoc z₁ z₂ (x, y) ∧ 1 / 12 ≤ x ∧ x ≤ 11 / 12 ∧
            biGadgetXHub h < x ∧ x < biGadgetXHub h + 1 / 12 ∧
            h_ht * (x - biGadgetXHub h) = 2 * biGadgetDx t * y ∧
            (if isOuter then h_ht / 2 < y ∧ y < h_ht else 0 < y ∧ y < h_ht / 2))) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [biGadgetLoc_comb z₁ z₂ _ _ a b hab]
  rcases q₁ with k₁ | ⟨h₁, t₁', b₁⟩ <;> rcases q₂ with k₂ | ⟨h₂, t₂', b₂⟩
  · change k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1 at hadj
    rcases hadj with hk | hk
    · have hk1_lt5 : k₁.1 < 5 := by have := k₂.2; omega
      let k : Fin 5 := ⟨k₁.1, hk1_lt5⟩
      have hk_cast : (k₂.1 : ℝ) = (k.1 : ℝ) + 1 := by exact_mod_cast hk.symm
      let x := a * ((k.1 : ℝ) / 6) + b * ((k.1 + 1 : ℝ) / 6)
      have hx_lo : (k.1 : ℝ) / 6 < x := by
        have hdiff : x - (k.1 : ℝ) / 6 = (a + b - 1) * ((k.1 : ℝ) / 6) + b / 6 := by
          dsimp [x]; ring
        rw [hab, sub_self, zero_mul, zero_add] at hdiff; linarith
      have hx_hi : x < (k.1 + 1 : ℝ) / 6 := by
        have hdiff : (k.1 + 1 : ℝ) / 6 - x = (1 - a - b) * ((k.1 + 1 : ℝ) / 6) + a / 6 := by
          dsimp [x]; ring
        have h0 : 1 - a - b = 0 := by linarith
        rw [h0, zero_mul, zero_add] at hdiff; linarith
      have hz' : biGadgetLoc z₁ z₂
          (a * (biGadgetPtCoord h_ht (Sum.inl k₁ : BiGadgetVert r)).1 +
            b * (biGadgetPtCoord h_ht (Sum.inl k₂ : BiGadgetVert r)).1,
          a * (biGadgetPtCoord h_ht (Sum.inl k₁ : BiGadgetVert r)).2 +
            b * (biGadgetPtCoord h_ht (Sum.inl k₂ : BiGadgetVert r)).2) =
          biGadgetLoc z₁ z₂ (x, 0) := by
        simp only [biGadgetPtCoord, mul_zero, add_zero, hk_cast]; rfl
      have hk4 : (k.1 : ℝ) ≤ 4 := by exact_mod_cast (by omega : k.1 ≤ 4)
      have hsym : s((Sum.inl k₁ : BiGadgetVert r), Sum.inl k₂) =
          s(Sum.inl ⟨k.1, by omega⟩, Sum.inl ⟨k.1 + 1, by omega⟩) := by
        congr 2; exact Fin.ext hk.symm
      refine ⟨hz' ▸ hloc_x x (lt_of_le_of_lt (by positivity) hx_lo) (by linarith),
        Or.inl ⟨k, hsym, x, hx_lo, hx_hi, hz'⟩⟩
    · have hk2_lt5 : k₂.1 < 5 := by have := k₁.2; omega
      let k : Fin 5 := ⟨k₂.1, hk2_lt5⟩
      have hk_cast : (k₁.1 : ℝ) = (k.1 : ℝ) + 1 := by exact_mod_cast hk.symm
      let x := a * ((k.1 + 1 : ℝ) / 6) + b * ((k.1 : ℝ) / 6)
      have hx_lo : (k.1 : ℝ) / 6 < x := by
        have hdiff : x - (k.1 : ℝ) / 6 = (a + b - 1) * ((k.1 : ℝ) / 6) + a / 6 := by
          dsimp [x]; ring
        rw [hab, sub_self, zero_mul, zero_add] at hdiff; linarith
      have hx_hi : x < (k.1 + 1 : ℝ) / 6 := by
        have hdiff : (k.1 + 1 : ℝ) / 6 - x = (1 - a - b) * ((k.1 + 1 : ℝ) / 6) + b / 6 := by
          dsimp [x]; ring
        have h0 : 1 - a - b = 0 := by linarith
        rw [h0, zero_mul, zero_add] at hdiff; linarith
      have hz' : biGadgetLoc z₁ z₂
          (a * (biGadgetPtCoord h_ht (Sum.inl k₁ : BiGadgetVert r)).1 +
            b * (biGadgetPtCoord h_ht (Sum.inl k₂ : BiGadgetVert r)).1,
          a * (biGadgetPtCoord h_ht (Sum.inl k₁ : BiGadgetVert r)).2 +
            b * (biGadgetPtCoord h_ht (Sum.inl k₂ : BiGadgetVert r)).2) =
          biGadgetLoc z₁ z₂ (x, 0) := by
        simp only [biGadgetPtCoord, mul_zero, add_zero, hk_cast]; rfl
      have hk4 : (k.1 : ℝ) ≤ 4 := by exact_mod_cast (by omega : k.1 ≤ 4)
      have hsym : s((Sum.inl k₁ : BiGadgetVert r), Sum.inl k₂) =
          s(Sum.inl ⟨k.1, by omega⟩, Sum.inl ⟨k.1 + 1, by omega⟩) := by
        rw [Sym2.eq_swap]; congr 2; exact Fin.ext hk.symm
      refine ⟨hz' ▸ hloc_x x (lt_of_le_of_lt (by positivity) hx_lo) (by linarith),
        Or.inl ⟨k, hsym, x, hx_lo, hx_hi, hz'⟩⟩
  · obtain ⟨rfl, hk_eq⟩ := hadj
    have hk_cast : (k₁.1 : ℝ) = 2 * (h₂.1 : ℝ) + 1 := by exact_mod_cast hk_eq
    let x := a * biGadgetXHub h₂ + b * (biGadgetXHub h₂ + biGadgetDx t₂')
    let y := b * (h_ht / 2)
    have hz' : biGadgetLoc z₁ z₂
        (a * (biGadgetPtCoord h_ht (Sum.inl k₁ : BiGadgetVert r)).1 +
          b * (biGadgetPtCoord h_ht (Sum.inr (h₂, t₂', false))).1,
        a * (biGadgetPtCoord h_ht (Sum.inl k₁ : BiGadgetVert r)).2 +
          b * (biGadgetPtCoord h_ht (Sum.inr (h₂, t₂', false))).2) =
        biGadgetLoc z₁ z₂ (x, y) := by
      simp only [biGadgetPtCoord, biGadgetXHub, mul_zero, zero_add, hk_cast]; rfl
    have hd1 := biGadgetDx_pos t₂'; have hd2 := biGadgetDx_le t₂'
    have hh0 : (0 : ℝ) ≤ h₂.1 := Nat.cast_nonneg _
    have hh2 : (h₂.1 : ℝ) ≤ 2 := by have := h₂.2; exact_mod_cast (by omega : h₂.1 ≤ 2)
    have hx_hub : x - biGadgetXHub h₂ = b * biGadgetDx t₂' := by
      calc x - biGadgetXHub h₂
          = a * biGadgetXHub h₂ + b * (biGadgetXHub h₂ + biGadgetDx t₂') -
              (a + b) * biGadgetXHub h₂ := by rw [hab, one_mul]
        _ = b * biGadgetDx t₂' := by ring
    have hbd_pos : 0 < b * biGadgetDx t₂' := mul_pos hb hd1
    have hbd_lt : b * biGadgetDx t₂' < 1 / 12 :=
      (mul_lt_mul_of_pos_right (by linarith : b < 1) hd1).trans_le (by linarith)
    have hx1 : 1 / 12 ≤ x := by dsimp [biGadgetXHub] at hx_hub ⊢; linarith
    have hx2 : x ≤ 11 / 12 := by dsimp [biGadgetXHub] at hx_hub ⊢; linarith
    have hy0 : 0 < y := mul_pos hb (by linarith)
    have hy1 : y < h_ht / 2 := by
      simpa [y] using mul_lt_mul_of_pos_right (by linarith : b < 1) (by linarith : 0 < h_ht / 2)
    have hsym : s((Sum.inl k₁ : BiGadgetVert r), Sum.inr (h₂, t₂', false)) =
        s(Sum.inl ⟨2 * h₂.1 + 1, by omega⟩, Sum.inr (h₂, t₂', false)) := by
      congr 2; exact Fin.ext hk_eq
    refine ⟨hz' ▸ hloc_box x y hx1 hx2 (by rw [abs_of_pos hy0]; linarith),
      Or.inr ⟨h₂, t₂', false, hsym, x, y, hz', hx1, hx2, by linarith, by linarith,
        by rw [hx_hub]; dsimp [y]; ring, hy0, hy1⟩⟩
  · obtain ⟨rfl, hk_eq⟩ := hadj
    have hk_cast : (k₂.1 : ℝ) = 2 * (h₁.1 : ℝ) + 1 := by exact_mod_cast hk_eq
    let x := a * (biGadgetXHub h₁ + biGadgetDx t₁') + b * biGadgetXHub h₁
    let y := a * (h_ht / 2)
    have hz' : biGadgetLoc z₁ z₂
        (a * (biGadgetPtCoord h_ht (Sum.inr (h₁, t₁', false))).1 +
          b * (biGadgetPtCoord h_ht (Sum.inl k₂ : BiGadgetVert r)).1,
        a * (biGadgetPtCoord h_ht (Sum.inr (h₁, t₁', false))).2 +
          b * (biGadgetPtCoord h_ht (Sum.inl k₂ : BiGadgetVert r)).2) =
        biGadgetLoc z₁ z₂ (x, y) := by
      simp only [biGadgetPtCoord, biGadgetXHub, mul_zero, add_zero, hk_cast]; rfl
    have hd1 := biGadgetDx_pos t₁'; have hd2 := biGadgetDx_le t₁'
    have hh0 : (0 : ℝ) ≤ h₁.1 := Nat.cast_nonneg _
    have hh2 : (h₁.1 : ℝ) ≤ 2 := by have := h₁.2; exact_mod_cast (by omega : h₁.1 ≤ 2)
    have hx_hub : x - biGadgetXHub h₁ = a * biGadgetDx t₁' := by
      calc x - biGadgetXHub h₁
          = a * (biGadgetXHub h₁ + biGadgetDx t₁') + b * biGadgetXHub h₁ -
              (a + b) * biGadgetXHub h₁ := by rw [hab, one_mul]
        _ = a * biGadgetDx t₁' := by ring
    have had_pos : 0 < a * biGadgetDx t₁' := mul_pos ha hd1
    have had_lt : a * biGadgetDx t₁' < 1 / 12 :=
      (mul_lt_mul_of_pos_right (by linarith : a < 1) hd1).trans_le (by linarith)
    have hx1 : 1 / 12 ≤ x := by dsimp [biGadgetXHub] at hx_hub ⊢; linarith
    have hx2 : x ≤ 11 / 12 := by dsimp [biGadgetXHub] at hx_hub ⊢; linarith
    have hy0 : 0 < y := mul_pos ha (by linarith)
    have hy1 : y < h_ht / 2 := by
      simpa [y] using mul_lt_mul_of_pos_right (by linarith : a < 1) (by linarith : 0 < h_ht / 2)
    have hsym : s(Sum.inr (h₁, t₁', false), (Sum.inl k₂ : BiGadgetVert r)) =
        s(Sum.inl ⟨2 * h₁.1 + 1, by omega⟩, Sum.inr (h₁, t₁', false)) := by
      rw [Sym2.eq_swap]; congr 2; exact Fin.ext hk_eq
    refine ⟨hz' ▸ hloc_box x y hx1 hx2 (by rw [abs_of_pos hy0]; linarith),
      Or.inr ⟨h₁, t₁', false, hsym, x, y, hz', hx1, hx2, by linarith, by linarith,
        by rw [hx_hub]; dsimp [y]; ring, hy0, hy1⟩⟩
  · obtain ⟨rfl, rfl, hne_b⟩ := hadj
    have hd1 := biGadgetDx_pos t₁'; have hd2 := biGadgetDx_le t₁'
    have hh0 : (0 : ℝ) ≤ h₁.1 := Nat.cast_nonneg _
    have hh2 : (h₁.1 : ℝ) ≤ 2 := by have := h₁.2; exact_mod_cast (by omega : h₁.1 ≤ 2)
    cases b₁ <;> cases b₂
    · exact (hne_b rfl).elim
    · let x := a * (biGadgetXHub h₁ + biGadgetDx t₁') + b * (biGadgetXHub h₁ + 2 * biGadgetDx t₁')
      let y := a * (h_ht / 2) + b * h_ht
      have hx_hub : x - biGadgetXHub h₁ = (a + 2 * b) * biGadgetDx t₁' := by
        calc x - biGadgetXHub h₁ = x - (a + b) * biGadgetXHub h₁ := by rw [hab, one_mul]
          _ = (a + 2 * b) * biGadgetDx t₁' := by dsimp [x]; ring
      have hy_eq : y = (a + 2 * b) * (h_ht / 2) := by dsimp [y]; ring
      have hab2_gt : 1 < a + 2 * b := by linarith
      have hab2_lt : a + 2 * b < 2 := by linarith
      have hcd_pos : 0 < (a + 2 * b) * biGadgetDx t₁' := mul_pos (by linarith) hd1
      have hcd_lt : (a + 2 * b) * biGadgetDx t₁' < 1 / 12 :=
        (mul_lt_mul_of_pos_right hab2_lt hd1).trans_le (by linarith)
      have hx1 : 1 / 12 ≤ x := by dsimp [biGadgetXHub] at hx_hub ⊢; linarith
      have hx2 : x ≤ 11 / 12 := by dsimp [biGadgetXHub] at hx_hub ⊢; linarith
      have hy_lo : h_ht / 2 < y := by
        rw [hy_eq]; simpa using mul_lt_mul_of_pos_right hab2_gt (by linarith : 0 < h_ht / 2)
      have hy_hi : y < h_ht := by
        rw [hy_eq]
        have := mul_lt_mul_of_pos_right hab2_lt (by linarith : 0 < h_ht / 2)
        linarith
      refine ⟨hloc_box x y hx1 hx2 (by rw [abs_of_pos (by linarith)]; linarith),
        Or.inr ⟨h₁, t₁', true, rfl, x, y, rfl, hx1, hx2, by linarith, by linarith,
          by rw [hx_hub, hy_eq]; ring, hy_lo, hy_hi⟩⟩
    · let x := a * (biGadgetXHub h₁ + 2 * biGadgetDx t₁') + b * (biGadgetXHub h₁ + biGadgetDx t₁')
      let y := a * h_ht + b * (h_ht / 2)
      have hx_hub : x - biGadgetXHub h₁ = (2 * a + b) * biGadgetDx t₁' := by
        calc x - biGadgetXHub h₁ = x - (a + b) * biGadgetXHub h₁ := by rw [hab, one_mul]
          _ = (2 * a + b) * biGadgetDx t₁' := by dsimp [x]; ring
      have hy_eq : y = (2 * a + b) * (h_ht / 2) := by dsimp [y]; ring
      have hab2_gt : 1 < 2 * a + b := by linarith
      have hab2_lt : 2 * a + b < 2 := by linarith
      have hcd_pos : 0 < (2 * a + b) * biGadgetDx t₁' := mul_pos (by linarith) hd1
      have hcd_lt : (2 * a + b) * biGadgetDx t₁' < 1 / 12 :=
        (mul_lt_mul_of_pos_right hab2_lt hd1).trans_le (by linarith)
      have hx1 : 1 / 12 ≤ x := by dsimp [biGadgetXHub] at hx_hub ⊢; linarith
      have hx2 : x ≤ 11 / 12 := by dsimp [biGadgetXHub] at hx_hub ⊢; linarith
      have hy_lo : h_ht / 2 < y := by
        rw [hy_eq]; simpa using mul_lt_mul_of_pos_right hab2_gt (by linarith : 0 < h_ht / 2)
      have hy_hi : y < h_ht := by
        rw [hy_eq]
        have := mul_lt_mul_of_pos_right hab2_lt (by linarith : 0 < h_ht / 2)
        linarith
      refine ⟨hloc_box x y hx1 hx2 (by rw [abs_of_pos (by linarith)]; linarith),
        Or.inr ⟨h₁, t₁', true, Sym2.eq_swap, x, y, rfl, hx1, hx2, by linarith, by linarith,
          by rw [hx_hub, hy_eq]; ring, hy_lo, hy_hi⟩⟩
    · exact (hne_b rfl).elim

theorem isTopologicallyPlanar_replaceEdgeByBiGadget {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hG : G.IsTopologicallyPlanar) {u v : V} (huv : G.Adj u v)
    (r : ℕ) : (replaceEdgeByBiGadgetGraph G u v r).IsTopologicallyPlanar := by
  classical
  obtain ⟨ν, γ, hD⟩ := _root_.SimpleGraph.isTopologicallyPlanar_iff.mp hG
  let γ₀ := γ huv
  have hγ₀_inj : Injective γ₀ := hD.injective_arc huv
  obtain ⟨⟨p₀, δ, t₁, t₂, h_ht, hδ_pos, hν_out, hother_out, ht₁_pos, ht₂_lt_one, ht₁_lt_t₂,
    hout_before, hout_after, ht₁_norm, ht₂_norm, hz_ne, hh_pos, hh_le,
    hloc_x_lt_δ0, hloc_box_lt_δ0⟩⟩ := exists_biGadgetBallData hD huv
  let z₁ : ℂ := γ₀ t₁
  let z₂ : ℂ := γ₀ t₂
  let loc : ℝ × ℝ → ℂ := biGadgetLoc z₁ z₂
  have hloc_inj : Injective loc := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
    have hdiv : (x₁ : ℂ) + (y₁ : ℂ) * Complex.I = (x₂ : ℂ) + (y₂ : ℂ) * Complex.I := by
      have hsub : (((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) - ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I)) *
          (z₂ - z₁) = 0 := by
        calc (((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) - ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I)) * (z₂ - z₁)
            = loc (x₁, y₁) - loc (x₂, y₂) := by dsimp [loc, biGadgetLoc]; ring
          _ = 0 := sub_eq_zero.mpr heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hz_ne)
    have hre := congrArg Complex.re hdiv
    have him := congrArg Complex.im hdiv
    exact Prod.ext (by simpa using hre) (by simpa using him)
  have hloc_x_lt_δ : ∀ x : ℝ, 0 < x → x < 1 → ‖loc (x, 0) - p₀‖ < δ := fun x hx0 hx1 ↦ by
    simpa [loc, biGadgetLoc, z₁, z₂] using hloc_x_lt_δ0 x hx0 hx1
  have hloc_box_lt_δ : ∀ x y : ℝ, 1 / 12 ≤ x → x ≤ 11 / 12 → |y| ≤ h_ht →
      ‖loc (x, y) - p₀‖ < δ := fun x y hx1 hx2 hy ↦ by
    simpa [loc, biGadgetLoc, z₁, z₂] using hloc_box_lt_δ0 x y hx1 hx2 hy
  have hdx_inj : Injective (biGadgetDx (r := r)) := by
    intro t₁ t₂ heq
    dsimp [biGadgetDx] at heq
    have hden : (24 * (r + 1 : ℝ)) ≠ 0 := by positivity
    have hnum := (div_left_inj₀ hden).mp heq
    have hnat : t₁.1 = t₂.1 := by exact_mod_cast (by linarith : (t₁.1 : ℝ) = t₂.1)
    exact Fin.ext hnat
  let ptCoord : BiGadgetVert r → ℝ × ℝ := biGadgetPtCoord h_ht
  have hpt_inj : Injective ptCoord := by
    rintro (k₁ | ⟨h₁, t₁', b₁⟩) (k₂ | ⟨h₂, t₂', b₂⟩) heq
    · have hx := (Prod.mk.inj heq).1
      exact congrArg Sum.inl (Fin.ext (by exact_mod_cast (by linarith : (k₁.1 : ℝ) = k₂.1)))
    · cases b₂ <;> (have hy := (Prod.mk.inj heq).2; linarith)
    · cases b₁ <;> (have hy := (Prod.mk.inj heq).2; linarith)
    · cases b₁ <;> cases b₂
      · have hx := (Prod.mk.inj heq).1; dsimp [ptCoord, biGadgetPtCoord, biGadgetXHub] at hx
        have := biGadgetDx_pos t₁'; have := biGadgetDx_le t₁'
        have := biGadgetDx_pos t₂'; have := biGadgetDx_le t₂'
        have hhub_eq : h₁ = h₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne (fun e ↦ hne (Fin.ext e)) with hlt | hgt
          · have : (h₁.1 : ℝ) + 1 ≤ h₂.1 := by exact_mod_cast hlt
            linarith
          · have : (h₂.1 : ℝ) + 1 ≤ h₁.1 := by exact_mod_cast hgt
            linarith
        subst hhub_eq
        exact congrArg Sum.inr (Prod.ext rfl (Prod.ext (hdx_inj (by linarith)) rfl))
      · have hy := (Prod.mk.inj heq).2; linarith
      · have hy := (Prod.mk.inj heq).2; linarith
      · have hx := (Prod.mk.inj heq).1; dsimp [ptCoord, biGadgetPtCoord, biGadgetXHub] at hx
        have := biGadgetDx_pos t₁'; have := biGadgetDx_le t₁'
        have := biGadgetDx_pos t₂'; have := biGadgetDx_le t₂'
        have hhub_eq : h₁ = h₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne (fun e ↦ hne (Fin.ext e)) with hlt | hgt
          · have : (h₁.1 : ℝ) + 1 ≤ h₂.1 := by exact_mod_cast hlt
            linarith
          · have : (h₂.1 : ℝ) + 1 ≤ h₁.1 := by exact_mod_cast hgt
            linarith
        subst hhub_eq
        exact congrArg Sum.inr (Prod.ext rfl (Prod.ext (hdx_inj (by linarith)) rfl))
  have hpt_norm_le : ∀ q : BiGadgetVert r,
      (q = Sum.inl 0 ∧ loc (ptCoord q) = z₁ ∧ ‖loc (ptCoord q) - p₀‖ = δ) ∨
        (q ≠ Sum.inl 0 ∧ ‖loc (ptCoord q) - p₀‖ < δ) := by
    rintro (k | ⟨h, t, b⟩)
    · by_cases hk0 : k = 0
      · subst hk0
        refine Or.inl ⟨rfl, ?_, ?_⟩
        · simp [ptCoord, biGadgetPtCoord, loc, biGadgetLoc]
        · simpa [ptCoord, biGadgetPtCoord, loc, biGadgetLoc] using ht₁_norm
      · right
        refine ⟨fun heq ↦ hk0 (Sum.inl.inj heq), ?_⟩
        have hk_pos : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr (fun e ↦ hk0 (Fin.ext e))
        have hk1 : (0 : ℝ) < (k.1 : ℝ) / 6 := by
          have : (1 : ℝ) ≤ k.1 := by exact_mod_cast hk_pos
          linarith
        have hk2 : (k.1 : ℝ) / 6 < 1 := by
          have : (k.1 : ℝ) < 6 := by exact_mod_cast k.2
          linarith
        exact hloc_x_lt_δ _ hk1 hk2
    · right
      refine ⟨by simp, ?_⟩
      have hh0 : (0 : ℝ) ≤ h.1 := Nat.cast_nonneg _
      have hh2 : (h.1 : ℝ) ≤ 2 := by have := h.2; exact_mod_cast (by omega : h.1 ≤ 2)
      have hd1 := biGadgetDx_pos t
      have hd2 := biGadgetDx_le t
      cases b
      · refine hloc_box_lt_δ _ _ (by dsimp [ptCoord, biGadgetPtCoord, biGadgetXHub]; linarith)
          (by dsimp [ptCoord, biGadgetPtCoord, biGadgetXHub]; linarith) ?_
        rw [abs_of_pos (by linarith)]; linarith
      · refine hloc_box_lt_δ _ _ (by dsimp [ptCoord, biGadgetPtCoord, biGadgetXHub]; linarith)
          (by dsimp [ptCoord, biGadgetPtCoord, biGadgetXHub]; linarith) ?_
        rw [abs_of_pos hh_pos]
  let ν' : V ⊕ BiGadgetVert r → ℂ
    | Sum.inl x => ν x
    | Sum.inr q => loc (ptCoord q)
  have hν'_inj : Injective ν' := by
    rintro (x | q₁) (y | q₂) heq
    · exact congrArg Sum.inl (hD.injective_vertex heq)
    · exfalso
      have h1 := hν_out x
      rcases hpt_norm_le q₂ with ⟨_, _, hn⟩ | ⟨_,
        hn⟩ <;> (dsimp [ν'] at heq; rw [heq] at h1; linarith)
    · exfalso
      have h1 := hν_out y
      rcases hpt_norm_le q₁ with ⟨_, _, hn⟩ | ⟨_,
        hn⟩ <;> (dsimp [ν'] at heq; rw [← heq] at h1; linarith)
    · exact congrArg Sum.inr (hpt_inj (hloc_inj heq))
  -- Entry curve `u — cl₁` (`Sum.inl u — Sum.inr (Sum.inl 0)`)
  have hloc0 : ν' (Sum.inr (Sum.inl 0)) = z₁ := by
    simp [ν', ptCoord, biGadgetPtCoord, loc, biGadgetLoc]
  let γ_entry : _root_.Path (ν' (Sum.inl u)) (ν' (Sum.inr (Sum.inl 0))) :=
    { toFun := fun s ↦ γ₀ ⟨(s : ℝ) * (t₁ : ℝ), mul_nonneg s.2.1 t₁.2.1,
        (mul_le_of_le_one_left t₁.2.1 s.2.2).trans t₁.2.2⟩
      continuous_toFun := γ₀.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
      source' := by simp [ν', γ₀]
      target' := by simp [hloc0, z₁] }
  have hγ_entry_inj : Injective γ_entry := by
    intro s₁ s₂ heq
    have hsub := congrArg Subtype.val (hγ₀_inj heq)
    dsimp only at hsub
    exact Subtype.ext (mul_right_cancel₀ ht₁_pos.ne' hsub)
  have hγ_entry_ioo_out : ∀ z ∈ γ_entry '' Set.Ioo (0 : unitInterval) 1,
      z ∈ γ₀ '' Set.Ioo (0 : unitInterval) 1 ∧ δ < ‖z - p₀‖ := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hs0' : (0 : ℝ) < s := hs0
    have hs1' : (s : ℝ) < 1 := hs1
    have hprod_pos : 0 < (s : ℝ) * (t₁ : ℝ) := mul_pos hs0' ht₁_pos
    have hprod_lt : (s : ℝ) * (t₁ : ℝ) < (t₁ : ℝ) := mul_lt_of_lt_one_left ht₁_pos hs1'
    let st : unitInterval := ⟨(s : ℝ) * (t₁ : ℝ), hprod_pos.le, (hprod_lt.trans_le t₁.2.2).le⟩
    exact ⟨⟨st, ⟨Subtype.mk_lt_mk.mpr hprod_pos,
      Subtype.mk_lt_mk.mpr (hprod_lt.trans (ht₁_lt_t₂.trans ht₂_lt_one))⟩, rfl⟩,
      hout_before st hprod_lt⟩
  -- Exit curve `b — v` (`Sum.inr (Sum.inl 5) — Sum.inl v`)
  let clampIcc (x : ℝ) : unitInterval :=
    ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_cont : Continuous clampIcc :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  let tailParam (x : ℝ) : ℝ := (2 - 2 * x) * (t₂ : ℝ) + (2 * x - 1)
  have hloc1 : loc (1, 0) = z₂ := by dsimp [loc, biGadgetLoc]; ring
  let γ_exit : _root_.Path (ν' (Sum.inr (Sum.inl 5))) (ν' (Sum.inl v)) :=
    { toFun := fun s ↦
        if (s : ℝ) ≤ 1 / 2 then loc (5 / 6 + (s : ℝ) / 3, 0)
        else γ₀ (clampIcc (tailParam (s : ℝ)))
      continuous_toFun := by
        refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const (fun s hs ↦ ?_)
        · have hc1 : Continuous (fun s : unitInterval ↦ (5 / 6 + (s : ℝ) / 3, (0 : ℝ))) :=
            (continuous_const.add (continuous_subtype_val.div_const 3)).prodMk continuous_const
          have hloc_c : Continuous loc := by
            dsimp [loc, biGadgetLoc]
            exact continuous_const.add (((Complex.continuous_ofReal.comp continuous_fst).add
              ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).mul
              continuous_const)
          exact hloc_c.comp hc1
        · exact γ₀.continuous.comp (hclamp_cont.comp
            (((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul
              continuous_const).add
              ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
        · rw [hs]
          have htp : tailParam (1 / 2) = (t₂ : ℝ) := by dsimp [tailParam]; ring
          have hcl : clampIcc (t₂ : ℝ) = t₂ :=
            Subtype.ext (by simp [clampIcc, min_eq_right t₂.2.2, max_eq_right t₂.2.1])
          rw [htp, hcl, show (5 : ℝ) / 6 + (1 / 2 : ℝ) / 3 = 1 by ring, hloc1]
      source' := by
        have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
        change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = loc ((5 : ℝ) / 6, 0)
        rw [ite_eq_left h0]; simp
      target' := by
        have h1 : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
        change (if (((1 : unitInterval) : ℝ) ≤ 1 / 2) then _ else _) = ν v
        rw [ite_eq_right h1]
        have htp : tailParam 1 = 1 := by dsimp [tailParam]; ring
        have hcl : clampIcc 1 = 1 := Subtype.ext (by simp [clampIcc])
        change γ₀ (clampIcc (tailParam 1)) = ν v
        rw [htp, hcl, γ₀.target] }
  have hclamp_tail : ∀ s : unitInterval, 1 / 2 < (s : ℝ) →
      (t₂ : ℝ) < (clampIcc (tailParam (s : ℝ)) : ℝ) ∧
        (clampIcc (tailParam (s : ℝ)) : ℝ) = tailParam (s : ℝ) := by
    intro s hs
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hgt : (t₂ : ℝ) < tailParam (s : ℝ) := by
      have hdiff : tailParam (s : ℝ) - t₂ = (2 * (s : ℝ) - 1) * (1 - t₂) := by
        dsimp [tailParam]; ring
      have : 0 < (2 * (s : ℝ) - 1) * (1 - t₂) := mul_pos (by linarith) (by linarith [ht₂_lt_one])
      linarith
    have hle1 : tailParam (s : ℝ) ≤ 1 := by
      have hdiff : 1 - tailParam (s : ℝ) = (2 - 2 * (s : ℝ)) * (1 - t₂) := by
        dsimp [tailParam]; ring
      have : 0 ≤ (2 - 2 * (s : ℝ)) * (1 - t₂) :=
        mul_nonneg (by linarith) (by linarith [ht₂_lt_one])
      linarith
    have hge0 : 0 ≤ tailParam (s : ℝ) := le_trans t₂.2.1 hgt.le
    have hcl : (clampIcc (tailParam (s : ℝ)) : ℝ) = tailParam (s : ℝ) := by
      simp [clampIcc, min_eq_right hle1, max_eq_right hge0]
    exact ⟨hcl.symm ▸ hgt, hcl⟩
  have hγ_exit_inj : Injective γ_exit := by
    intro s₁ s₂ heq
    change (if (s₁ : ℝ) ≤ 1 / 2 then _ else _) = (if (s₂ : ℝ) ≤ 1 / 2 then _ else _) at heq
    by_cases h1 : (s₁ : ℝ) ≤ 1 / 2 <;> by_cases h2 : (s₂ : ℝ) ≤ 1 / 2
    · rw [ite_eq_left h1, ite_eq_left h2] at heq
      have hx := (Prod.mk.inj (hloc_inj heq)).1; exact Subtype.ext (by linarith)
    · rw [ite_eq_left h1, ite_eq_right h2] at heq; push Not at h2
      have hout2 : δ < ‖γ₀ (clampIcc (tailParam (s₂ : ℝ))) - p₀‖ :=
        hout_after _ (hclamp_tail s₂ h2).1
      have hin1 : ‖loc (5 / 6 + (s₁ : ℝ) / 3, 0) - p₀‖ ≤ δ := by
        rcases lt_or_eq_of_le h1 with hlt | heq1
        · exact (hloc_x_lt_δ _ (by linarith [s₁.2.1]) (by linarith)).le
        · rw [heq1, show (5 : ℝ) / 6 + (1 / 2 : ℝ) / 3 = 1 by ring, hloc1, ht₂_norm]
      rw [← heq] at hout2; linarith
    · rw [ite_eq_right h1, ite_eq_left h2] at heq; push Not at h1
      have hout1 : δ < ‖γ₀ (clampIcc (tailParam (s₁ : ℝ))) - p₀‖ :=
        hout_after _ (hclamp_tail s₁ h1).1
      have hin2 : ‖loc (5 / 6 + (s₂ : ℝ) / 3, 0) - p₀‖ ≤ δ := by
        rcases lt_or_eq_of_le h2 with hlt | heq2
        · exact (hloc_x_lt_δ _ (by linarith [s₂.2.1]) (by linarith)).le
        · rw [heq2, show (5 : ℝ) / 6 + (1 / 2 : ℝ) / 3 = 1 by ring, hloc1, ht₂_norm]
      rw [heq] at hout1; linarith
    · rw [ite_eq_right h1, ite_eq_right h2] at heq; push Not at h1 h2
      have hsub := congrArg Subtype.val (hγ₀_inj heq)
      rw [(hclamp_tail s₁ h1).2, (hclamp_tail s₂ h2).2] at hsub
      dsimp [tailParam] at hsub
      have hprod : 2 * ((s₁ : ℝ) - s₂) * (1 - t₂) = 0 := by linarith
      have hdiff : (s₁ : ℝ) - s₂ = 0 := by
        rcases mul_eq_zero.mp hprod with h | h <;> linarith [ht₂_lt_one]
      exact Subtype.ext (by linarith)
  have hγ_exit_ioo : ∀ z ∈ γ_exit '' Set.Ioo (0 : unitInterval) 1,
      (∃ x : ℝ, 5 / 6 < x ∧ x < 1 ∧ z = loc (x, 0) ∧ ‖z - p₀‖ < δ) ∨
      (z = z₂ ∧ ‖z - p₀‖ = δ) ∨
      (z ∈ γ₀ '' Set.Ioo (0 : unitInterval) 1 ∧ δ < ‖z - p₀‖) := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hs0' : (0 : ℝ) < s := hs0; have hs1' : (s : ℝ) < 1 := hs1
    by_cases hle : (s : ℝ) ≤ 1 / 2
    · rcases lt_or_eq_of_le hle with hlt | heq
      · refine Or.inl ⟨5 / 6 + (s : ℝ) / 3, by linarith, by linarith, ?_, ?_⟩
        · change (if (s : ℝ) ≤ 1 / 2 then _ else _) = _; rw [ite_eq_left hle]
        · change ‖(if (s : ℝ) ≤ 1 / 2 then _ else _) - p₀‖ < δ
          rw [ite_eq_left hle]; exact hloc_x_lt_δ _ (by linarith) (by linarith)
      · right; left
        change (if (s : ℝ) ≤ 1 / 2 then _ else _) = z₂ ∧
          ‖(if (s : ℝ) ≤ 1 / 2 then _ else _) - p₀‖ = δ
        rw [ite_eq_left hle, heq, show (5 : ℝ) / 6 + (1 / 2 : ℝ) / 3 = 1 by ring, hloc1]
        exact ⟨rfl, ht₂_norm⟩
    · right; right; push Not at hle
      change (if (s : ℝ) ≤ 1 / 2 then _ else _) ∈ _ ∧
        δ < ‖(if (s : ℝ) ≤ 1 / 2 then _ else _) - p₀‖
      rw [ite_eq_right (not_le.mpr hle)]
      obtain ⟨hgt, hcl⟩ := hclamp_tail s hle
      have hlt1 : (clampIcc (tailParam (s : ℝ)) : ℝ) < 1 := by
        rw [hcl]
        have hdiff : 1 - tailParam (s : ℝ) = (2 - 2 * (s : ℝ)) * (1 - t₂) := by
          dsimp [tailParam]; ring
        have : 0 < (2 - 2 * (s : ℝ)) * (1 - t₂) :=
          mul_pos (by linarith) (by linarith [ht₂_lt_one])
        linarith
      exact ⟨⟨clampIcc (tailParam (s : ℝ)),
        ⟨Subtype.mk_lt_mk.mpr (lt_of_le_of_lt t₂.2.1 hgt), Subtype.mk_lt_mk.mpr hlt1⟩, rfl⟩,
        hout_after _ hgt⟩
  let G' := replaceEdgeByBiGadgetGraph G u v r
  -- Edge curves `γ'` on `G'`
  let γ' : ∀ ⦃α β : V ⊕ BiGadgetVert r⦄, G'.Adj α β → _root_.Path (ν' α) (ν' β)
    | Sum.inl x, Sum.inl y, h => (γ h.1).cast rfl rfl
    | Sum.inl x, Sum.inr (Sum.inl k), h =>
        if h0 : k.1 = 0 then
          have hxu : x = u := (h.resolve_right fun hr ↦ by have := hr.2; omega).1
          have hk0 : k = 0 := Fin.ext h0
          γ_entry.cast (by rw [hxu]) (by rw [hk0])
        else
          have hxv : x = v := (h.resolve_left fun hl ↦ h0 hl.2).1
          have hk5 : k = 5 := Fin.ext (h.resolve_left fun hl ↦ h0 hl.2).2
          γ_exit.symm.cast (by rw [hxv]) (by rw [hk5])
    | Sum.inr (Sum.inl k), Sum.inl x, h =>
        if h0 : k.1 = 0 then
          have hxu : x = u := (h.resolve_right fun hr ↦ by have := hr.2; omega).1
          have hk0 : k = 0 := Fin.ext h0
          γ_entry.symm.cast (by rw [hk0]) (by rw [hxu])
        else
          have hxv : x = v := (h.resolve_left fun hl ↦ h0 hl.2).1
          have hk5 : k = 5 := Fin.ext (h.resolve_left fun hl ↦ h0 hl.2).2
          γ_exit.cast (by rw [hk5]) (by rw [hxv])
    | Sum.inl _, Sum.inr (Sum.inr _), h => False.elim h
    | Sum.inr (Sum.inr _), Sum.inl _, h => False.elim h
    | Sum.inr q₁, Sum.inr q₂, _ => _root_.Path.segment (ν' (Sum.inr q₁)) (ν' (Sum.inr q₂))
  have hsymm_ioo : ∀ {a b : ℂ} (P : _root_.Path a b),
      P.symm '' Set.Ioo (0 : unitInterval) 1 = P '' Set.Ioo (0 : unitInterval) 1 := by
    intro a b P; ext z; constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨unitInterval.symm s, ⟨Subtype.mk_lt_mk.mpr ?_, Subtype.mk_lt_mk.mpr ?_⟩, rfl⟩
      · change 0 < 1 - (s : ℝ); have : (s : ℝ) < 1 := hs1; linarith
      · change 1 - (s : ℝ) < 1; have : (0 : ℝ) < s := hs0; linarith
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨unitInterval.symm s, ⟨Subtype.mk_lt_mk.mpr ?_, Subtype.mk_lt_mk.mpr ?_⟩, ?_⟩
      · change 0 < 1 - (s : ℝ); have : (s : ℝ) < 1 := hs1; linarith
      · change 1 - (s : ℝ) < 1; have : (0 : ℝ) < s := hs0; linarith
      · simp
  have hsymm_inj : ∀ {a b : ℂ} {P : _root_.Path a b}, Injective P → Injective P.symm := by
    intro a b P hP s₁ s₂ heq
    have hval : 1 - (s₁ : ℝ) = 1 - s₂ := congrArg Subtype.val (hP heq)
    exact Subtype.ext (by linarith)
  have hγ'_inj : ∀ ⦃α β : V ⊕ BiGadgetVert r⦄ (h : G'.Adj α β), Injective (γ' h) := by
    rintro (x | (k₁ | p₁)) (y | (k₂ | p₂)) h
    · exact hD.injective_arc h.1
    · dsimp only [γ']; split_ifs
      · simpa [_root_.Path.cast_coe] using hγ_entry_inj
      · simpa [_root_.Path.cast_coe] using hsymm_inj hγ_exit_inj
    · exact absurd h id
    · dsimp only [γ']; split_ifs
      · simpa [_root_.Path.cast_coe] using hsymm_inj hγ_entry_inj
      · simpa [_root_.Path.cast_coe] using hγ_exit_inj
    · exact _root_.Path.segment_injective_of_ne (hν'_inj.ne h.ne)
    · exact _root_.Path.segment_injective_of_ne (hν'_inj.ne h.ne)
    · exact absurd h id
    · exact _root_.Path.segment_injective_of_ne (hν'_inj.ne h.ne)
    · exact _root_.Path.segment_injective_of_ne (hν'_inj.ne h.ne)
  have hedge_class : ∀ {α β : V ⊕ BiGadgetVert r} (h : G'.Adj α β),
      (∃ (x y : V) (hxy : G.Adj x y), s(x, y) ≠ s(u, v) ∧ s(α, β) = s(Sum.inl x, Sum.inl y) ∧
        γ' h '' Set.Ioo (0 : unitInterval) 1 = γ hxy '' Set.Ioo (0 : unitInterval) 1) ∨
      (s(α, β) = s(Sum.inl u, Sum.inr (Sum.inl 0)) ∧
        γ' h '' Set.Ioo (0 : unitInterval) 1 = γ_entry '' Set.Ioo (0 : unitInterval) 1) ∨
      (s(α, β) = s(Sum.inr (Sum.inl 5), Sum.inl v) ∧
        γ' h '' Set.Ioo (0 : unitInterval) 1 = γ_exit '' Set.Ioo (0 : unitInterval) 1) ∨
      (∃ (q₁ q₂ : BiGadgetVert r) (hq : G'.Adj (Sum.inr q₁) (Sum.inr q₂)),
        s(α, β) = s(Sum.inr q₁, Sum.inr q₂) ∧
        γ' h '' Set.Ioo (0 : unitInterval) 1 =
          openSegment ℝ (loc (ptCoord q₁)) (loc (ptCoord q₂))) := by
    rintro (x | (k₁ | p₁)) (y | (k₂ | p₂)) h
    · refine Or.inl ⟨x, y, h.1, h.2, rfl, ?_⟩
      change ((γ h.1).cast rfl rfl) '' _ = _; rw [_root_.Path.cast_coe]
    · by_cases h0 : k₂.1 = 0
      · have hxu : x = u := (h.resolve_right fun hr ↦ by have := hr.2; omega).1
        have hk0 : k₂ = 0 := Fin.ext h0
        refine Or.inr (Or.inl ⟨by rw [hxu, hk0], ?_⟩)
        dsimp only [γ']; rw [dite_eq_left h0, _root_.Path.cast_coe]
      · have hxv : x = v := (h.resolve_left fun hl ↦ h0 hl.2).1
        have hk5 : k₂ = 5 := Fin.ext (h.resolve_left fun hl ↦ h0 hl.2).2
        refine Or.inr (Or.inr (Or.inl ⟨by rw [hxv, hk5, Sym2.eq_swap], ?_⟩))
        dsimp only [γ']; rw [dite_eq_right h0, _root_.Path.cast_coe, hsymm_ioo]
    · exact absurd h id
    · by_cases h0 : k₁.1 = 0
      · have hxu : y = u := (h.resolve_right fun hr ↦ by have := hr.2; omega).1
        have hk0 : k₁ = 0 := Fin.ext h0
        refine Or.inr (Or.inl ⟨by rw [hxu, hk0, Sym2.eq_swap], ?_⟩)
        dsimp only [γ']; rw [dite_eq_left h0, _root_.Path.cast_coe, hsymm_ioo]
      · have hxv : y = v := (h.resolve_left fun hl ↦ h0 hl.2).1
        have hk5 : k₁ = 5 := Fin.ext (h.resolve_left fun hl ↦ h0 hl.2).2
        refine Or.inr (Or.inr (Or.inl ⟨by rw [hxv, hk5], ?_⟩))
        dsimp only [γ']; rw [dite_eq_right h0, _root_.Path.cast_coe]
    · exact Or.inr (Or.inr (Or.inr ⟨Sum.inl k₁, Sum.inl k₂, h, rfl,
      segment_ioo_eq_openSegment _ _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Sum.inl k₁, Sum.inr p₂, h, rfl,
      segment_ioo_eq_openSegment _ _⟩))
    · exact absurd h id
    · exact Or.inr (Or.inr (Or.inr ⟨Sum.inr p₁, Sum.inl k₂, h, rfl,
      segment_ioo_eq_openSegment _ _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Sum.inr p₁, Sum.inr p₂, h, rfl,
      segment_ioo_eq_openSegment _ _⟩))
  refine _root_.SimpleGraph.IsPlanarDrawing.of_unsymmetrized
    hν'_inj γ' hγ'_inj ?_ ?_
  · -- Vertex avoidance on open arcs
    intro α β hab w hz
    rcases hedge_class hab with ⟨x, y, hxy, hne, _, himg⟩ | ⟨_, himg⟩ | ⟨_, himg⟩ |
        ⟨q₁, q₂, hq, _, himg⟩
    · rw [himg] at hz
      rcases w with w | q
      · exact hD.vertex_notMem_image_Ioo hxy w hz
      · obtain ⟨t, _, ht⟩ := hz
        have hout := hother_out hxy hne t
        rw [ht] at hout
        rcases hpt_norm_le q with ⟨_, _, hn⟩ | ⟨_, hn⟩ <;> (dsimp [ν'] at hout; linarith)
    · rw [himg] at hz
      obtain ⟨hz_γ0, hout⟩ := hγ_entry_ioo_out _ hz
      rcases w with w | q
      · exact hD.vertex_notMem_image_Ioo huv w hz_γ0
      · rcases hpt_norm_le q with ⟨_, _, hn⟩ | ⟨_, hn⟩ <;> (dsimp [ν'] at hout; linarith)
    · rw [himg] at hz
      rcases hγ_exit_ioo _ hz with ⟨x, hx5, hx1, hz_eq, _⟩ | ⟨hz_eq, _⟩ | ⟨hz_γ0, hout⟩
      · rcases w with w | q
        · have hlt : ‖ν w - p₀‖ < δ := by
            change ‖ν' (Sum.inl w) - p₀‖ < δ
            rw [hz_eq]; exact hloc_x_lt_δ x (by linarith) hx1
          linarith [hν_out w]
        · dsimp [ν'] at hz_eq
          have hp_eq := hloc_inj hz_eq.symm
          rcases q with k | ⟨h, t, b⟩
          · have hkx := (Prod.mk.inj hp_eq).1
            have : (k.1 : ℝ) ≤ 5 := by exact_mod_cast (by omega : k.1 ≤ 5)
            linarith
          · cases b <;> (have hky := (Prod.mk.inj hp_eq).2; linarith)
      · rcases w with w | q
        · dsimp [ν'] at hz_eq
          have hnw : ‖ν w - p₀‖ = δ := by rw [hz_eq]; exact ht₂_norm
          linarith [hν_out w]
        · dsimp [ν'] at hz_eq
          rcases hpt_norm_le q with ⟨_, hq_z1, _⟩ | ⟨_, hlt⟩
          · exact sub_ne_zero.mp hz_ne (hz_eq.symm.trans hq_z1)
          · rw [hz_eq] at hlt; dsimp [z₂] at hlt; linarith [ht₂_norm]
      · rcases w with w | q
        · exact hD.vertex_notMem_image_Ioo huv w hz_γ0
        · rcases hpt_norm_le q with ⟨_, _, hn⟩ | ⟨_, hn⟩ <;> (dsimp [ν'] at hout; linarith)
    · rw [himg] at hz
      obtain ⟨hlt_δ, hkind⟩ :=
        biGadget_openSegment_props hh_pos hloc_x_lt_δ hloc_box_lt_δ hq hz
      rcases w with w | q
      · dsimp [ν'] at hlt_δ; linarith [hν_out w]
      · dsimp [ν'] at hkind
        rcases hkind with ⟨k, _, x, hx_lo, hx_hi, hz_eq⟩ |
            ⟨h, t, isOuter, _, x, y, hz_eq, _, _, _, _, _, hy_int⟩
        · have hp_eq := hloc_inj hz_eq
          rcases q with k' | ⟨_, _, b⟩
          · have hkx := (Prod.mk.inj hp_eq).1
            by_cases hcmp : k'.1 ≤ k.1
            · have : (k'.1 : ℝ) ≤ k.1 := by exact_mod_cast hcmp
              linarith
            · have : (k.1 : ℝ) + 1 ≤ k'.1 := by exact_mod_cast Nat.lt_of_not_ge hcmp
              linarith
          · cases b <;> (have hky := (Prod.mk.inj hp_eq).2; linarith)
        · have hp_eq := hloc_inj hz_eq
          rcases q with k' | ⟨_, _, b⟩
          · have hky := (Prod.mk.inj hp_eq).2
            cases isOuter <;> simp at hy_int <;> linarith
          · have hky := (Prod.mk.inj hp_eq).2
            cases isOuter <;> cases b <;>
              dsimp [ptCoord, biGadgetPtCoord] at hky <;> simp at hy_int <;> linarith
  · -- Pairwise open-arc disjointness
    have hold_entry : ∀ {x y : V} (hxy : G.Adj x y), s(x, y) ≠ s(u, v) →
        Disjoint (γ hxy '' Set.Ioo (0 : unitInterval) 1)
          (γ_entry '' Set.Ioo (0 : unitInterval) 1) := fun hxy hne ↦
      (hD.disjoint_image_Ioo hxy huv hne).mono_right fun _ hz ↦ (hγ_entry_ioo_out _ hz).1
    have hold_exit : ∀ {x y : V} (hxy : G.Adj x y), s(x, y) ≠ s(u, v) →
        Disjoint (γ hxy '' Set.Ioo (0 : unitInterval) 1)
          (γ_exit '' Set.Ioo (0 : unitInterval) 1) := by
      intro x y hxy hne; rw [Set.disjoint_left]; intro z hz1 hz2
      obtain ⟨s, hs, rfl⟩ := hz1
      have hout := hother_out hxy hne s
      rcases hγ_exit_ioo _ hz2 with ⟨_, _, _, _, hlt⟩ | ⟨_, heq⟩ | ⟨hz_γ0, _⟩
      · linarith
      · linarith
      · exact Set.disjoint_left.mp (hD.disjoint_image_Ioo hxy huv hne) ⟨s, hs, rfl⟩ hz_γ0
    have hold_int : ∀ {x y : V} (hxy : G.Adj x y), s(x, y) ≠ s(u, v) →
        ∀ {q₁ q₂ : BiGadgetVert r} (hq : G'.Adj (Sum.inr q₁) (Sum.inr q₂)),
          Disjoint (γ hxy '' Set.Ioo (0 : unitInterval) 1)
            (openSegment ℝ (loc (ptCoord q₁)) (loc (ptCoord q₂))) := by
      intro x y hxy hne q₁ q₂ hq; rw [Set.disjoint_left]; rintro _ ⟨s, _, rfl⟩ hz2
      linarith [hother_out hxy hne s,
        (biGadget_openSegment_props hh_pos hloc_x_lt_δ hloc_box_lt_δ hq hz2).1]
    have hentry_exit : Disjoint (γ_entry '' Set.Ioo (0 : unitInterval) 1)
        (γ_exit '' Set.Ioo (0 : unitInterval) 1) := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      obtain ⟨_, hout1⟩ := hγ_entry_ioo_out _ hz1
      rcases hγ_exit_ioo _ hz2 with ⟨_, _, _, _, hlt⟩ | ⟨_, heq⟩ | _
      · linarith
      · linarith
      · obtain ⟨s₁, ⟨_, hs1_lt1⟩, rfl⟩ := hz1
        obtain ⟨s₂, ⟨_, _⟩, heq_exit⟩ := hz2
        change (if (s₂ : ℝ) ≤ 1 / 2 then _ else _) = _ at heq_exit
        have hgt2 : 1 / 2 < (s₂ : ℝ) := by
          by_contra hle; rw [ite_eq_left (not_lt.mp hle)] at heq_exit
          rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq2
          · have hlt_d := hloc_x_lt_δ (5 / 6 + (s₂ : ℝ) / 3) (by linarith [s₂.2.1]) (by linarith)
            rw [heq_exit] at hlt_d; linarith
          · rw [heq2, show (5 : ℝ) / 6 + (1 / 2 : ℝ) / 3 = 1 by ring, hloc1] at heq_exit
            have := ht₂_norm; dsimp [z₂] at heq_exit this; rw [heq_exit] at this; linarith
        rw [ite_eq_right (not_le.mpr hgt2)] at heq_exit
        have hsub := congrArg Subtype.val (hγ₀_inj heq_exit)
        have hgt_t2 := (hclamp_tail s₂ hgt2).1
        have hlt_t1 : (s₁ : ℝ) * (t₁ : ℝ) < (t₁ : ℝ) := mul_lt_of_lt_one_left ht₁_pos hs1_lt1
        dsimp [γ_entry] at hsub
        linarith [ht₁_lt_t₂]
    have hentry_int : ∀ {q₁ q₂ : BiGadgetVert r} (hq : G'.Adj (Sum.inr q₁) (Sum.inr q₂)),
        Disjoint (γ_entry '' Set.Ioo (0 : unitInterval) 1)
          (openSegment ℝ (loc (ptCoord q₁)) (loc (ptCoord q₂))) := by
      intro q₁ q₂ hq; rw [Set.disjoint_left]; intro z hz1 hz2
      linarith [(hγ_entry_ioo_out _ hz1).2,
        (biGadget_openSegment_props hh_pos hloc_x_lt_δ hloc_box_lt_δ hq hz2).1]
    have hexit_int : ∀ {q₁ q₂ : BiGadgetVert r} (hq : G'.Adj (Sum.inr q₁) (Sum.inr q₂)),
        Disjoint (γ_exit '' Set.Ioo (0 : unitInterval) 1)
          (openSegment ℝ (loc (ptCoord q₁)) (loc (ptCoord q₂))) := by
      intro q₁ q₂ hq; rw [Set.disjoint_left]; intro z hz1 hz2
      obtain ⟨hlt2, hkind⟩ :=
        biGadget_openSegment_props hh_pos hloc_x_lt_δ hloc_box_lt_δ hq hz2
      rcases hγ_exit_ioo _ hz1 with ⟨x₁, hx5, _, hz_eq1, _⟩ | ⟨_, heq1⟩ | ⟨_, hout1⟩
      · rcases hkind with ⟨k, _, x₂, _, hx2_hi, hz_eq2⟩ | ⟨_, _, isOuter, _, x₂, y₂, hz_eq2, _, _,
        _, _, _, hy_int⟩
        · have hx_eq := (Prod.mk.inj (hloc_inj (hz_eq1.symm.trans hz_eq2))).1
          have : (k.1 : ℝ) + 1 ≤ 5 := by exact_mod_cast k.2
          linarith
        · have hy_eq := (Prod.mk.inj (hloc_inj (hz_eq1.symm.trans hz_eq2))).2
          cases isOuter <;> simp at hy_int <;> linarith
      · linarith
      · linarith
    intro α₁ β₁ α₂ β₂ hab hcd hne
    rcases hedge_class hab with
        ⟨x₁, y₁, hxy₁, hne₁, hs1, himg1⟩ | ⟨hs1, himg1⟩ | ⟨hs1, himg1⟩ | ⟨q₁, q₂, hq₁, hs1,
          himg1⟩ <;>
      rcases hedge_class hcd with
        ⟨x₂, y₂, hxy₂, hne₂, hs2, himg2⟩ | ⟨hs2, himg2⟩ | ⟨hs2, himg2⟩ | ⟨q₃, q₄, hq₂, hs2, himg2⟩
    · rw [himg1, himg2]
      refine hD.disjoint_image_Ioo hxy₁ hxy₂ fun heq ↦ hne ?_
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs1.trans hs2.symm
      · exact hs1.trans (Sym2.eq_swap.trans hs2.symm)
    · rw [himg1, himg2]; exact hold_entry hxy₁ hne₁
    · rw [himg1, himg2]; exact hold_exit hxy₁ hne₁
    · rw [himg1, himg2]; exact hold_int hxy₁ hne₁ hq₂
    · rw [himg1, himg2]; exact (hold_entry hxy₂ hne₂).symm
    · exact (hne (hs1.trans hs2.symm)).elim
    · rw [himg1, himg2]; exact hentry_exit
    · rw [himg1, himg2]; exact hentry_int hq₂
    · rw [himg1, himg2]; exact (hold_exit hxy₂ hne₂).symm
    · rw [himg1, himg2]; exact hentry_exit.symm
    · exact (hne (hs1.trans hs2.symm)).elim
    · rw [himg1, himg2]; exact hexit_int hq₂
    · rw [himg1, himg2]; exact (hold_int hxy₂ hne₂ hq₁).symm
    · rw [himg1, himg2]; exact (hentry_int hq₁).symm
    · rw [himg1, himg2]; exact (hexit_int hq₁).symm
    · rw [himg1, himg2, Set.disjoint_left]; intro z hz1 hz2
      obtain ⟨_, hk1⟩ := biGadget_openSegment_props hh_pos hloc_x_lt_δ hloc_box_lt_δ hq₁ hz1
      obtain ⟨_, hk2⟩ := biGadget_openSegment_props hh_pos hloc_x_lt_δ hloc_box_lt_δ hq₂ hz2
      rcases hk1 with ⟨k₁, he1, x₁, hx1_lo, hx1_hi, hz1_eq⟩ |
          ⟨h₁, t₁', out₁, he1, x₁, y₁, hz1_eq, _, _, hxh1_lo, hxh1_hi, hslope1, hy1_int⟩ <;>
        rcases hk2 with ⟨k₂, he2, x₂, hx2_lo, hx2_hi, hz2_eq⟩ |
          ⟨h₂, t₂', out₂, he2, x₂, y₂, hz2_eq, _, _, hxh2_lo, hxh2_hi, hslope2, hy2_int⟩
      · have hx_eq := (Prod.mk.inj (hloc_inj (hz1_eq.symm.trans hz2_eq))).1
        have hk_eq : k₁ = k₂ := by
          by_contra hkne
          rcases lt_or_gt_of_ne (fun e ↦ hkne (Fin.ext e)) with hlt | hgt
          · have : (k₁.1 : ℝ) + 1 ≤ k₂.1 := by exact_mod_cast hlt
            linarith
          · have : (k₂.1 : ℝ) + 1 ≤ k₁.1 := by exact_mod_cast hgt
            linarith
        subst hk_eq
        apply hne
        rw [hs1, hs2]
        rcases Sym2.eq_iff.mp (he1.trans he2.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      · have hy_eq := (Prod.mk.inj (hloc_inj (hz1_eq.symm.trans hz2_eq))).2
        cases out₂ <;> simp at hy2_int <;> linarith
      · have hy_eq := (Prod.mk.inj (hloc_inj (hz1_eq.symm.trans hz2_eq))).2
        cases out₁ <;> simp at hy1_int <;> linarith
      · obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj (hloc_inj (hz1_eq.symm.trans hz2_eq))
        subst hx_eq hy_eq
        have hhub_eq : h₁ = h₂ := by
          by_contra hhne
          rcases lt_or_gt_of_ne (fun e ↦ hhne (Fin.ext e)) with hlt | hgt
          · have : (h₁.1 : ℝ) + 1 ≤ h₂.1 := by exact_mod_cast hlt
            dsimp [biGadgetXHub] at hxh1_hi hxh2_lo; linarith
          · have : (h₂.1 : ℝ) + 1 ≤ h₁.1 := by exact_mod_cast hgt
            dsimp [biGadgetXHub] at hxh2_hi hxh1_lo; linarith
        subst hhub_eq
        have hy_pos : 0 < y₁ := by cases out₁ <;> simp at hy1_int <;> linarith
        have hdx_eq : biGadgetDx t₁' = biGadgetDx t₂' := by
          have hmul : 2 * biGadgetDx t₁' * y₁ = 2 * biGadgetDx t₂' * y₁ :=
            hslope1.symm.trans hslope2
          have h2 : 2 * biGadgetDx t₁' = 2 * biGadgetDx t₂' := mul_right_cancel₀ hy_pos.ne' hmul
          linarith
        have ht_eq : t₁' = t₂' := hdx_inj hdx_eq
        subst ht_eq
        have hout_eq : out₁ = out₂ := by
          cases out₁ <;> cases out₂ <;> first | rfl | (simp at hy1_int hy2_int; linarith)
        subst hout_eq
        apply hne
        rw [hs1, hs2]
        rcases Sym2.eq_iff.mp (he1.trans he2.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap

end Papers.arxiv_2304_02524

end
