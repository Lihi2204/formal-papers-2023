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

public import Papers.arxiv_2304_02524.PlanarSAT

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Fintype.Pi

/-!
# Section 2.2 (Part 1): Straight-Line Planarity Helpers, Lemma 2, and Lemma 3

This module provides reusable straight-line planarity, bipartiteness, and unary multiplication
(`computableInPolyTime_unary_mul`) combinators together with
**Lemma 2** and **Lemma 3** (`toTwoSATPowSucc`) of
Laakkonen, Meichanetzidis, and van de Wetering (`arXiv:2304.02524`, `qpl_paper.tex:292–315`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Reusable Straight-Line Planarity, Bipartiteness, and Unary PolyTime Helpers -/

/-- Add one parallel length-`2` path `Sum.inl e.1 — Sum.inr k — Sum.inl e.2` alongside each edge
entry `e = edges[k]` (`k : Fin edges.length`) of a simple graph `G`. -/
@[expose]
def addParallelTwoPathsOnListGraph {W : Type*} (G : _root_.SimpleGraph W)
    (edges : List (W × W)) : _root_.SimpleGraph (W ⊕ Fin edges.length) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr k => x = (edges[k.1]'k.2).1 ∨ x = (edges[k.1]'k.2).2
    | Sum.inr k, Sum.inl y => y = (edges[k.1]'k.2).1 ∨ y = (edges[k.1]'k.2).2
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (x | k) (y | l) h; exacts [h.symm, h, h, h]⟩
  loopless := ⟨by rintro (x | k) h; exacts [G.loopless.irrefl x h, h]⟩

theorem isStraightLinePlanar_addParallelTwoPathsOnList {W : Type*} [Finite W]
    {G : _root_.SimpleGraph W} (hG : HasStraightLineDrawing G) (edges : List (W × W))
    (hadj : ∀ p ∈ edges, G.Adj p.1 p.2) :
    HasStraightLineDrawing (addParallelTwoPathsOnListGraph G edges) := by
  induction edges with
  | nil =>
    let iso : G ≃g addParallelTwoPathsOnListGraph G [] :=
      { toFun := Sum.inl
        invFun := Sum.elim id Fin.elim0
        left_inv := fun _ ↦ rfl
        right_inv := by rintro (x | k); exacts [rfl, Fin.elim0 k]
        map_rel_iff' := Iff.rfl }
    exact (isStraightLinePlanar_iff_of_iso iso).mp hG
  | cons hd tl ih =>
    have htl := ih (fun p hp ↦ hadj p (List.mem_cons_of_mem _ hp))
    have hadj_hd : (addParallelTwoPathsOnListGraph G tl).Adj (Sum.inl hd.1) (Sum.inl hd.2) :=
      hadj hd (List.mem_cons_self ..)
    have hstep := isStraightLinePlanar_addParallelTwoPath htl hadj_hd
    let iso : addParallelTwoPathGraph (addParallelTwoPathsOnListGraph G tl)
        (Sum.inl hd.1) (Sum.inl hd.2) ≃g addParallelTwoPathsOnListGraph G (hd :: tl) :=
      { toFun := fun
          | none => Sum.inr ⟨0, by simp⟩
          | some (Sum.inl x) => Sum.inl x
          | some (Sum.inr k) => Sum.inr k.succ
        invFun := fun
          | Sum.inl x => some (Sum.inl x)
          | Sum.inr k => Fin.cases none (fun k' ↦ some (Sum.inr k')) k
        left_inv := by rintro (_ | (x | k)) <;> simp
        right_inv := by rintro (x | ⟨_ | k, hk⟩) <;> rfl
        map_rel_iff' := by
          rintro (_ | (x | k)) (_ | (y | l)) <;>
            simp [addParallelTwoPathsOnListGraph] }
    exact (isStraightLinePlanar_iff_of_iso iso).mp hstep

/-- Attach a pendant path of length `len` at `hubs[h]` for every `h : Fin hubs.length`. -/
@[expose]
def attachPendantPathsGraph {W : Type*} (G : _root_.SimpleGraph W) (len : ℕ)
    (hubs : List W) : _root_.SimpleGraph (W ⊕ (Fin hubs.length × Fin len)) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr (h, s) => x = hubs[h.1]'h.2 ∧ s.1 = 0
    | Sum.inr (h, s), Sum.inl y => y = hubs[h.1]'h.2 ∧ s.1 = 0
    | Sum.inr (h₁, s₁), Sum.inr (h₂, s₂) =>
      h₁ = h₂ ∧ (s₁.1 + 1 = s₂.1 ∨ s₂.1 + 1 = s₁.1)
  symm := ⟨by
    rintro (x | ⟨h₁, s₁⟩) (y | ⟨h₂, s₂⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | ⟨h₁, s₁⟩) h
    · exact G.loopless.irrefl x h
    · omega⟩

theorem isStraightLinePlanar_attachPendantPaths {W : Type*} [Finite W]
    {G : _root_.SimpleGraph W} (hG : HasStraightLineDrawing G) (len : ℕ) (hubs : List W) :
    HasStraightLineDrawing (attachPendantPathsGraph G len hubs) := by
  induction hubs with
  | nil =>
    let iso : G ≃g attachPendantPathsGraph G len [] :=
      { toFun := Sum.inl
        invFun := Sum.elim id (fun p ↦ Fin.elim0 p.1)
        left_inv := fun _ ↦ rfl
        right_inv := by rintro (x | ⟨h, _⟩); exacts [rfl, Fin.elim0 h]
        map_rel_iff' := Iff.rfl }
    exact (isStraightLinePlanar_iff_of_iso iso).mp hG
  | cons hd tl ih =>
    have hstep := isStraightLinePlanar_attachPendantPath ih (Sum.inl hd) len
    let iso : attachPendantPathGraph (attachPendantPathsGraph G len tl) (Sum.inl hd) len ≃g
        attachPendantPathsGraph G len (hd :: tl) :=
      { toFun := fun
          | Sum.inl (Sum.inl x) => Sum.inl x
          | Sum.inl (Sum.inr (h, s)) => Sum.inr (h.succ, s)
          | Sum.inr s => Sum.inr (⟨0, by simp⟩, s)
        invFun := fun
          | Sum.inl x => Sum.inl (Sum.inl x)
          | Sum.inr (h, s) =>
            Fin.cases (Sum.inr s) (fun h' ↦ Sum.inl (Sum.inr (h', s))) h
        left_inv := by rintro ((x | ⟨h, s⟩) | s) <;> simp
        right_inv := by rintro (x | ⟨⟨_ | h, hh⟩, s⟩) <;> rfl
        map_rel_iff' := by
          rintro ((x | ⟨h₁, s₁⟩) | s₁) ((y | ⟨h₂, s₂⟩) | s₂)
          · simp [attachPendantPathsGraph]
          · simp [attachPendantPathsGraph]
          · simp [attachPendantPathsGraph]
          · simp [attachPendantPathsGraph]
          · simp [attachPendantPathsGraph]
          · simp [attachPendantPathsGraph, Fin.succ_ne_zero]
          · simp [attachPendantPathsGraph]
          · simp only [attachPendantPathsGraph, attachPendantPathGraph_adj_inr_inl, reduceCtorEq,
              false_and, iff_false]
            exact fun ⟨h, _⟩ ↦ absurd h.symm (Fin.succ_ne_zero _)
          · simp [attachPendantPathsGraph] }
    exact (isStraightLinePlanar_iff_of_iso iso).mp hstep

/-- Attach `r` pendant paths of length `len` (`(h, t, 0) — ... — (h, t, len - 1)`, `t : Fin r`) at
every `hubs[h]` (`h : Fin hubs.length`). -/
@[expose]
def attachPendantBundlesGraph {W : Type*} (G : _root_.SimpleGraph W) (r len : ℕ)
    (hubs : List W) : _root_.SimpleGraph (W ⊕ (Fin hubs.length × Fin r × Fin len)) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr (h, _, s) => x = hubs[h.1]'h.2 ∧ s.1 = 0
    | Sum.inr (h, _, s), Sum.inl y => y = hubs[h.1]'h.2 ∧ s.1 = 0
    | Sum.inr (h₁, t₁, s₁), Sum.inr (h₂, t₂, s₂) =>
      h₁ = h₂ ∧ t₁ = t₂ ∧ (s₁.1 + 1 = s₂.1 ∨ s₂.1 + 1 = s₁.1)
  symm := ⟨by
    rintro (x | ⟨h₁, t₁, s₁⟩) (y | ⟨h₂, t₂, s₂⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | ⟨_, _, s₁⟩) h
    · exact G.loopless.irrefl x h
    · omega⟩

theorem isStraightLinePlanar_attachPendantBundles {W : Type*} [Finite W]
    {G : _root_.SimpleGraph W} (hG : HasStraightLineDrawing G) (r len : ℕ) (hubs : List W) :
    HasStraightLineDrawing (attachPendantBundlesGraph G r len hubs) := by
  induction r with
  | zero =>
    let iso : G ≃g attachPendantBundlesGraph G 0 len hubs :=
      { toFun := Sum.inl
        invFun := Sum.elim id (fun p ↦ Fin.elim0 p.2.1)
        left_inv := fun _ ↦ rfl
        right_inv := by rintro (x | ⟨_, t, _⟩); exacts [rfl, Fin.elim0 t]
        map_rel_iff' := Iff.rfl }
    exact (isStraightLinePlanar_iff_of_iso iso).mp hG
  | succ r ih =>
    have hstep := isStraightLinePlanar_attachPendantPaths ih len (hubs.map Sum.inl)
    let iso : attachPendantPathsGraph (attachPendantBundlesGraph G r len hubs) len
        (hubs.map Sum.inl) ≃g attachPendantBundlesGraph G (r + 1) len hubs :=
      { toFun := fun
          | Sum.inl (Sum.inl x) => Sum.inl x
          | Sum.inl (Sum.inr (h, t, s)) => Sum.inr (h, t.succ, s)
          | Sum.inr (h, s) => Sum.inr (⟨h.1, by simpa using h.2⟩, ⟨0, by simp⟩, s)
        invFun := fun
          | Sum.inl x => Sum.inl (Sum.inl x)
          | Sum.inr (h, t, s) =>
            Fin.cases (Sum.inr (⟨h.1, by simp [h.2]⟩, s))
              (fun t' ↦ Sum.inl (Sum.inr (h, t', s))) t
        left_inv := by rintro ((x | ⟨h, t, s⟩) | ⟨h, s⟩) <;> simp
        right_inv := by rintro (x | ⟨h, ⟨_ | t, ht⟩, s⟩) <;> rfl
        map_rel_iff' := by
          rintro ((x | ⟨h₁, t₁, s₁⟩) | ⟨h₁, s₁⟩) ((y | ⟨h₂, t₂, s₂⟩) | ⟨h₂, s₂⟩) <;>
            simp [attachPendantPathsGraph, attachPendantBundlesGraph, Fin.ext_iff] }
    exact (isStraightLinePlanar_iff_of_iso iso).mp hstep

/-- Sufficient condition for `IsBipartiteCNF` on `2`-clause CNFs: every clause has two variables in
opposite classes of `part : Fin φ.numVars → Bool`. -/
theorem isBipartiteCNF_of_twoClause_part {φ : DeclaredCNF} (hwf : φ.WellFormed)
    (part : Fin φ.numVars → Bool)
    (hcl : ∀ c ∈ φ.formula, ∃ u v : Fin φ.numVars, ∃ b₁ b₂ : Bool,
      c = [(u.1, b₁), (v.1, b₂)] ∧ part u ≠ part v) :
    IsBipartiteCNF φ := by
  have hcol : (primalSimpleGraph φ).Colorable 2 := by
    refine (SimpleGraph.Coloring.mk (fun i ↦ if part i then (1 : Fin 2) else 0) ?_).colorable
    intro i i' hadj
    obtain ⟨hne, c, hc, hi, hi'⟩ := hadj
    obtain ⟨u, v, b₁, b₂, rfl, hpne⟩ := hcl c hc
    simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hi hi'
    have hiu : i = u ∨ i = v := hi.imp Fin.ext Fin.ext
    have hi'u : i' = u ∨ i' = v := hi'.imp Fin.ext Fin.ext
    rcases hiu with rfl | rfl <;> rcases hi'u with rfl | rfl
    · exact (hne rfl).elim
    · cases h1 : part i <;> cases h2 : part i' <;> simp_all
    · cases h1 : part i' <;> cases h2 : part i <;> simp_all
    · exact (hne rfl).elim
  refine ⟨hwf, hcol, part, fun c hc ↦ ?_⟩
  obtain ⟨u, v, b₁, b₂, rfl, hpne⟩ := hcl c hc
  have hp_iff : ∀ (w : Fin φ.numVars) (b : Bool),
      decide (∃ hw : w.1 < φ.numVars, part ⟨w.1, hw⟩ = b) = decide (part w = b) :=
    fun w b ↦ decide_eq_decide.mpr ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨w.2, h⟩⟩
  simp only [clauseVars_cons, clauseVars_nil, List.filter_cons, List.filter_nil,
    hp_iff u, hp_iff v]
  cases hpu : part u <;> cases hpv : part v
  · exact (hpne (hpu.trans hpv.symm)).elim
  · simp
  · simp
  · exact (hpne (hpu.trans hpv.symm)).elim

/-- Product of two unary-encoded functions is polynomial-time computable in unary. -/
theorem computableInPolyTime_unary_mul {α : Type} {encA : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encA encUnary)
    (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun a ↦ f a * g a) encA encUnary :=
  ComputableInPolyTime.unary_mul' hf hg

/-- Canonical unsatisfiable, bipartite, straight-line planar `2-CNF` fallback on `2` variables. -/
@[expose]
def unsatTwoSATCNF : DeclaredCNF :=
  ⟨2, [[(0, false), (1, false)], [(0, false), (1, true)],
       [(0, true), (1, false)], [(0, true), (1, true)]]⟩

theorem unsatTwoSATCNF_wellFormed : unsatTwoSATCNF.WellFormed := by
  rw [← DeclaredCNF.wellFormed_eq_true_iff]; decide

theorem unsatTwoSATCNF_numVars : unsatTwoSATCNF.numVars = 2 := rfl

theorem unsatTwoSATCNF_modelCount : unsatTwoSATCNF.modelCount = 0 := by
  rw [modelCount_eq_card_satisfying]; decide

theorem unsatTwoSATCNF_isKSAT {k : ℕ} (hk : 2 ≤ k) : IsKSAT k unsatTwoSATCNF := by
  refine ⟨unsatTwoSATCNF_wellFormed, fun c hc ↦ ?_⟩
  simp only [unsatTwoSATCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> (simp; omega)

theorem unsatTwoSATCNF_isBipartite : IsBipartiteCNF unsatTwoSATCNF := by
  refine isBipartiteCNF_of_twoClause_part unsatTwoSATCNF_wellFormed
    (fun i ↦ decide (i.1 = 1)) fun c hc ↦ ?_
  simp only [unsatTwoSATCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, _, _, rfl, by decide⟩

theorem unsatTwoSATCNF_isStraightLinePlanar : IsStraightLinePlanarCNF unsatTwoSATCNF := by
  refine ⟨unsatTwoSATCNF_wellFormed, ?_⟩
  let G₂ : _root_.SimpleGraph (Fin 2) := _root_.SimpleGraph.completeGraph (Fin 2)
  have hG₂ : HasStraightLineDrawing G₂ := by
    refine isStraightLinePlanar_of_openSegment (fun i : Fin 2 ↦ (i.1 : ℂ))
      (fun i j h ↦ Fin.ext (by simpa using h)) ?_ ?_
    · intro a b _ w hwa hwb
      fin_cases a <;> fin_cases b <;> fin_cases w <;> simp_all
    · intro a b c d hab hcd hne
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [G₂]
  have hadj : G₂.Adj 0 1 := by decide
  have hpar := isStraightLinePlanar_addParallelTwoPaths hG₂ hadj 4
  refine hpar.mono fun a b hab ↦ ?_
  rcases a with i | c <;> rcases b with i' | c'
  · rw [incidenceSimpleGraph_adj_inl_inl] at hab; exact hab.elim
  · dsimp only [unsatTwoSATCNF] at i c' ⊢
    rw [addParallelTwoPathsGraph_adj_inl_inr]; fin_cases i <;> simp
  · dsimp only [unsatTwoSATCNF] at c i' ⊢
    rw [addParallelTwoPathsGraph_adj_inr_inl]; fin_cases i' <;> simp
  · rw [incidenceSimpleGraph_adj_inr_inr] at hab; exact hab.elim

private lemma map_val_finRange : ∀ k : ℕ, (List.finRange k).map Fin.val = List.range k
  | 0 => rfl
  | k + 1 => by
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.range_succ]
    congr 1
    exact map_val_finRange k

theorem flatMap_range_map_eq_incPairs {n : ℕ} (Cs : CNF ℕ)
    (_hvars : ∀ c ∈ Cs, ∀ l ∈ c, l.1 < n) (f : ℕ → Literal ℕ → Clause ℕ) :
    ((List.range Cs.length).flatMap fun j ↦ (Cs.getD j []).map (f j)) =
      ((List.finRange Cs.length).flatMap fun j ↦
        (Cs[j.1]'j.2).attach.map fun x ↦ f j.1 x.1) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ Cs.length),
      ((List.range k).flatMap fun j ↦ (Cs.getD j []).map (f j)) =
        ((List.finRange k).flatMap fun j ↦
          (Cs[j.1]'(lt_of_lt_of_le j.2 hk)).attach.map fun x ↦ f j.1 x.1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.finRange_succ_last, List.flatMap_append, List.flatMap_append,
        List.flatMap_map, ih (Nat.le_of_succ_le hk)]
      congr 1
      simp only [List.flatMap_singleton, Fin.val_last, List.getD_eq_getElem _ _ hk]
      rw [List.map_attach_eq_pmap, List.pmap_eq_map]
  exact hgen Cs.length le_rfl

theorem getElem_flatMap_range_range {α : Type*} (m r : ℕ) (f : ℕ → ℕ → α)
    (idx : ℕ) (hidx : idx < m * r) :
    have hlen : ((List.range m).flatMap fun j ↦ (List.range r).map (f j)).length = m * r := by
      simp [List.length_flatMap, List.map_const']
    have _hr_pos : 0 < r := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hidx
    (((List.range m).flatMap fun j ↦ (List.range r).map (f j))[idx]'
      (by rw [hlen]; exact hidx)) = f (idx / r) (idx % r) := by
  intro hlen hr_pos
  induction m with
  | zero => simp at hidx
  | succ m ih =>
    have hprev_len : ((List.range m).flatMap fun j ↦ (List.range r).map (f j)).length = m * r := by
      simp [List.length_flatMap, List.map_const']
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hlt : idx < m * r
    · rw [List.getElem_append_left (by rw [hprev_len]; exact hlt)]
      exact ih hlt
    · rw [List.getElem_append_right (by rw [hprev_len]; omega)]
      simp only [hprev_len, List.getElem_map, List.getElem_range]
      have hcomm : r * m = m * r := mul_comm r m
      have hsub : idx - m * r < r := by rw [Nat.succ_mul] at hidx; omega
      have heq : idx = (idx - m * r) + r * m := by omega
      have hdiv : idx / r = m := by
        rw [heq, Nat.add_mul_div_left _ _ hr_pos, Nat.div_eq_of_lt hsub, zero_add]
      have hmod : idx % r = idx - m * r := by
        have hmod1 : (idx - m * r + r * m) % r = idx - m * r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]
        rwa [← heq] at hmod1
      rw [hdiv, hmod]

theorem getElem_finRange_flatMap_finRange {α : Type*} [Inhabited α] (m r : ℕ)
    (f : Fin m → Fin r → α) (idx : ℕ) (hidx : idx < m * r) :
    have hlen : ((List.finRange m).flatMap fun j ↦ (List.finRange r).map (f j)).length = m * r := by
      simp [List.length_flatMap, List.map_const']
    have hr_pos : 0 < r := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hidx
    have hj : idx / r < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)
    (((List.finRange m).flatMap fun j ↦ (List.finRange r).map (f j))[idx]'
      (by rw [hlen]; exact hidx)) =
      f ⟨idx / r, hj⟩ ⟨idx % r, Nat.mod_lt _ hr_pos⟩ := by
  intro hlen hr_pos hj
  have hflat_eq : ((List.finRange m).flatMap fun j ↦ (List.finRange r).map (f j)) =
      ((List.range m).flatMap fun jNat ↦ (List.range r).map fun tNat ↦
        if h : jNat < m ∧ tNat < r then f ⟨jNat, h.1⟩ ⟨tNat, h.2⟩ else default) := by
    rw [← map_val_finRange m, List.flatMap_map]
    refine List.flatMap_congr fun j _ ↦ ?_
    rw [← map_val_finRange r, List.map_map]
    exact List.map_congr_left fun t _ ↦ by simp [j.2, t.2]
  have hlen_r : ((List.range m).flatMap fun jNat ↦ (List.range r).map fun tNat ↦
      if h : jNat < m ∧ tNat < r then f ⟨jNat, h.1⟩ ⟨tNat, h.2⟩ else default).length = m * r := by
    simp [List.length_flatMap, List.map_const']
  have h1 := congrArg (fun M : List α ↦ M[idx]?) hflat_eq
  rw [List.getElem?_eq_getElem (hlen ▸ hidx), List.getElem?_eq_getElem (hlen_r ▸ hidx)] at h1
  have h2 := (Option.some.inj h1).trans (getElem_flatMap_range_range m r _ idx hidx)
  have ht : idx % r < r := Nat.mod_lt _ hr_pos
  simpa [hj, ht] using h2

/-! ### 2. Lemma 2 and Section 2.2 ZH Tensor Identities -/

/-- **Lemma 2 (, `qpl_paper.tex:296–302`; Laakkonen et al. 2022, Lemma 3.3)**:
splitting a negated `k`-legged `0`-labeled H-box into two branches connected by `2`-legged
`0`-labeled H-boxes. -/
theorem hboxpi (k : ℕ) (x : Fin k → Bool) :
    hBoxTensor k 0 (fun j ↦ !(x j)) =
      ∑ y : Bool, (if y then (-1 : ℂ) else 1) *
        ∏ j : Fin k, hBoxTensor 2 0 (fun i ↦ if i = 0 then x j else y) :=
  hbox_pi_split k x

/-- ZH leaf-clause identity `\tikzfig{completeness-zhz2box}` (`qpl_paper.tex:310`). -/
theorem zh_leaf_hbox2_sum (y : Bool) :
    (∑ z : Bool, hBoxTensor 2 0 ![!y, !z]) = if y then 2 else 1 := by
  rw [Fintype.sum_bool]
  cases y
  · simp [hBoxTensor_two]
  · simp [hBoxTensor_two]; norm_num

/-- ZH `2^r + 1` clause gadget identity `\tikzfig{reductions/sat-to-2sat-2kp1}`
(`qpl_paper.tex:312`). -/
theorem zh_clause_gadget_two_pow_succ (r k : ℕ) (x : Fin k → Bool) :
    (∑ y : Bool, ∑ z : Fin r → Bool,
      (∏ j : Fin k, hBoxTensor 2 0 ![x j, y]) *
        (∏ t : Fin r, hBoxTensor 2 0 ![!y, !(z t)])) =
    if (∀ j, x j = false) then (2 ^ r + 1 : ℂ) else 1 := by
  have hz_sum : ∀ y : Bool,
      (∑ z : Fin r → Bool, ∏ t : Fin r, hBoxTensor 2 0 ![!y, !(z t)]) =
        if y then (2 ^ r : ℂ) else 1 := by
    intro y
    rw [← Fintype.prod_sum (f := fun (_ : Fin r) (b : Bool) ↦ hBoxTensor 2 0 ![!y, !b])]
    simp_rw [zh_leaf_hbox2_sum]
    cases y <;> simp
  simp_rw [← Finset.mul_sum, hz_sum]
  rw [Fintype.sum_bool]
  have hf : (∏ j : Fin k, hBoxTensor 2 0 ![x j, false]) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by simp [hBoxTensor_two]
  rw [hf]
  by_cases hall : ∀ j, x j = false
  · have ht : (∏ j : Fin k, hBoxTensor 2 0 ![x j, true]) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [hBoxTensor_two, hall j]
    rw [ite_eq_left hall, ht]; simp
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hall
    have hj₀' : x j₀ = true := Bool.eq_true_of_not_eq_false hj₀
    have ht : (∏ j : Fin k, hBoxTensor 2 0 ![x j, true]) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hBoxTensor_two, hj₀'])
    rw [ite_eq_right hall, ht]; simp

/-- ZH H-box chain increment identity `\tikzfig{reductions/sat-to-2sat-fixk-add}`
(`qpl_paper.tex:323`). -/
theorem zh_hbox_chain_step (c : ℂ) (yNext : Bool) :
    (∑ y : Bool, hBoxTensor 1 c (fun _ ↦ y) * hBoxTensor 2 0 ![y, !yNext]) =
      hBoxTensor 1 (c + 1) (fun _ ↦ yNext) := by
  rw [Fintype.sum_bool]
  cases yNext <;> simp [hBoxTensor_one, hBoxTensor_two]

/-! ### 3. Lemma 3: `M = 2^r + 1` Reduction to `2SAT` -/

/-- Compiler `toTwoSATPowSucc r φ` for **Lemma 3** (`M = 2^r + 1`): replaces each normalized clause
`c_j` by hub variable `y_j = n + j * (r + 1)` and `r` leaf variables `z_{j, t}` with hub `2`-clauses
`(¬l ∨ ¬y_j)` (`l ∈ c_j`) followed by leaf `2`-clauses `(y_j ∨ z_{j, t})` (`t < r`). -/
def toTwoSATPowSucc (r : ℕ) (φ : DeclaredCNF) : DeclaredCNF :=
  if φ.wellFormed then
    let Cs := normCNF φ.numVars φ.formula
    let n := φ.numVars
    let m := Cs.length
    let hubClauses : CNF ℕ :=
      (List.range m).flatMap fun j ↦
        (Cs.getD j []).map fun l ↦ [(l.1, !l.2), (n + j * (r + 1), false)]
    let leafClauses : CNF ℕ :=
      (List.range m).flatMap fun j ↦
        (List.range r).map fun t ↦
          [(n + j * (r + 1), true), (n + j * (r + 1) + 1 + t, true)]
    ⟨n + m * (r + 1), hubClauses ++ leafClauses⟩
  else
    unsatTwoSATCNF

theorem computableInPolyTime_toTwoSATPowSucc :
    ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ toTwoSATPowSucc p.2 p.1)
      (encPair encUnaryDeclaredCNF encUnary) encUnaryDeclaredCNF := by
  let CsOf (p : DeclaredCNF × ℕ) : CNF ℕ := normCNF p.1.numVars p.1.formula
  let nOf (p : DeclaredCNF × ℕ) : ℕ := p.1.numVars
  let mOf (p : DeclaredCNF × ℕ) : ℕ := (CsOf p).length
  have hphi := ComputableInPolyTime.fst encUnaryDeclaredCNF encUnary
  have hr := ComputableInPolyTime.snd encUnaryDeclaredCNF encUnary
  have hCs : ComputableInPolyTime CsOf (encPair encUnaryDeclaredCNF encUnary) encCNF :=
    computableInPolyTime_normCNF.comp hphi
  have hn : ComputableInPolyTime nOf (encPair encUnaryDeclaredCNF encUnary) encUnary :=
    computableInPolyTime_declaredNumVars.comp hphi
  have hm : ComputableInPolyTime mOf (encPair encUnaryDeclaredCNF encUnary) encUnary :=
    CNF.computableInPolyTime_length hCs
  have hr1 : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ p.2 + 1)
      (encPair encUnaryDeclaredCNF encUnary) encUnary := by fun_prop
  have hmr1 := computableInPolyTime_unary_mul hm hr1
  have hN' : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ nOf p + mOf p * (p.2 + 1))
      (encPair encUnaryDeclaredCNF encUnary) encUnary := by fun_prop
  have hrngM : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ List.range (mOf p))
      (encPair encUnaryDeclaredCNF encUnary) (encList encUnary) := by fun_prop
  have hq1 := ComputableInPolyTime.fst (encPair encUnaryDeclaredCNF encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encPair encUnaryDeclaredCNF encUnary) encUnary
  have hjr1 := computableInPolyTime_unary_mul hj (hr1.comp hq1)
  have hnq1 := hn.comp hq1
  have hyU : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦ nOf q.1 + q.2 * (q.1.2 + 1))
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encUnary := by fun_prop
  have hyB := ComputableInPolyTime.unary_to_binary.comp hyU
  have hc_get : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦ (CsOf q.1).getD q.2 [])
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encClause encNat) :=
    ComputableInPolyTime.listGetDWithInput (hCs.comp hq1) hj []
  have hpart1 : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦
        ((CsOf q.1).getD q.2 []).map fun l ↦
          ([(l.1, !l.2), (nOf q.1 + q.2 * (q.1.2 + 1), false)] : Clause ℕ))
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encCNF := by
    refine ComputableInPolyTime.mapWithInput hc_get ?_
    have hyB' := hyB.comp (ComputableInPolyTime.fst
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool))
    have hl := ComputableInPolyTime.snd
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool)
    fun_prop
  have hrngR : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦ List.range q.1.2)
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encList encUnary) := by
    have hrq := hr.comp hq1
    fun_prop
  have hpart2 : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦
        (List.range q.1.2).map fun t ↦
          ([(nOf q.1 + q.2 * (q.1.2 + 1), true),
            (nOf q.1 + q.2 * (q.1.2 + 1) + 1 + t, true)] : Clause ℕ))
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encCNF := by
    refine ComputableInPolyTime.mapWithInput hrngR ?_
    have hs_fst := ComputableInPolyTime.fst
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encUnary
    have hyU' := hyU.comp hs_fst
    have hyB' := hyB.comp hs_fst
    have ht := ComputableInPolyTime.snd
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encUnary
    have hztU : ComputableInPolyTime
        (fun s : ((DeclaredCNF × ℕ) × ℕ) × ℕ ↦
          nOf s.1.1 + s.1.2 * (s.1.1.2 + 1) + 1 + s.2)
        (encPair (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encUnary) encUnary :=
      by fun_prop
    have hztB := ComputableInPolyTime.unary_to_binary.comp hztU
    fun_prop
  have hhub := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : DeclaredCNF × ℕ) (j : ℕ) ↦
      ((CsOf p).getD j []).map fun l ↦
        ([(l.1, !l.2), (nOf p + j * (p.2 + 1), false)] : Clause ℕ)) hrngM hpart1
  have hleaf := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : DeclaredCNF × ℕ) (j : ℕ) ↦
      (List.range p.2).map fun t ↦
        ([(nOf p + j * (p.2 + 1), true), (nOf p + j * (p.2 + 1) + 1 + t, true)] : Clause ℕ))
    hrngM hpart2
  have hclauses := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hhub.prod hleaf)
  have hbranch := computableInPolyTime_declaredCNFMk hN' hclauses
  have hwf := computableInPolyTime_declaredWellFormed.comp hphi
  exact hwf.ite hbranch (ComputableInPolyTime.const unsatTwoSATCNF)

private lemma twoSATPowSucc_clause_shape {r : ℕ} {φ : DeclaredCNF} (hwf : φ.WellFormed)
    {c : Clause ℕ} (hc : c ∈ (toTwoSATPowSucc r φ).formula) :
    let Cs := normCNF φ.numVars φ.formula
    let n := φ.numVars
    let m := Cs.length
    (∃ (j : ℕ) (hj : j < m), ∃ l ∈ Cs[j]'hj,
      c = [(l.1, !l.2), (n + j * (r + 1), false)]) ∨
    (∃ j < m, ∃ t < r,
      c = [(n + j * (r + 1), true), (n + j * (r + 1) + 1 + t, true)]) := by
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
  simp only [toTwoSATPowSucc, hwft, ↓reduceIte, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map] at hc
  rcases hc with ⟨j, hj, l, hl, rfl⟩ | ⟨j, hj, t, ht, rfl⟩
  · rw [List.getD_eq_getElem _ _ hj] at hl
    exact Or.inl ⟨j, hj, l, hl, rfl⟩
  · exact Or.inr ⟨j, hj, t, ht, rfl⟩

theorem toTwoSATPowSucc_wellFormed (r : ℕ) (φ : DeclaredCNF) :
    (toTwoSATPowSucc r φ).WellFormed := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    intro v hv
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
    rcases twoSATPowSucc_clause_shape hwf hc with ⟨j, hj, l, hl, rfl⟩ | ⟨j, hj, t, ht, rfl⟩
    · simp only [toTwoSATPowSucc, hwft, ↓reduceIte]
      have hlv : l.1 < φ.numVars :=
        Finset.mem_range.mp (vars_normCNF_subset φ.numVars φ.formula
          (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hl⟩)))
      have hmul : j * (r + 1) + 1 ≤ (normCNF φ.numVars φ.formula).length * (r + 1) := by
        have : j + 1 ≤ (normCNF φ.numVars φ.formula).length := hj
        nlinarith
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · simp only [toTwoSATPowSucc, hwft, ↓reduceIte]
      have hmul : (j + 1) * (r + 1) ≤ (normCNF φ.numVars φ.formula).length * (r + 1) :=
        Nat.mul_le_mul_right (r + 1) hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> nlinarith
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simpa [toTwoSATPowSucc, hwff] using unsatTwoSATCNF_wellFormed

theorem toTwoSATPowSucc_isKSAT {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (φ : DeclaredCNF) :
    IsKSAT k (toTwoSATPowSucc r φ) := by
  by_cases hwf : φ.WellFormed
  · refine ⟨toTwoSATPowSucc_wellFormed r φ, fun c hc ↦ ?_⟩
    rcases twoSATPowSucc_clause_shape hwf hc with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      (simp; omega)
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simpa [toTwoSATPowSucc, hwff] using unsatTwoSATCNF_isKSAT hk

theorem toTwoSATPowSucc_isBipartite (r : ℕ) (φ : DeclaredCNF) :
    IsBipartiteCNF (toTwoSATPowSucc r φ) := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    let φ' := toTwoSATPowSucc r φ
    have hwf' := toTwoSATPowSucc_wellFormed r φ
    let n := φ.numVars
    let m := (normCNF n φ.formula).length
    have hN : φ'.numVars = n + m * (r + 1) := by simp [φ', toTwoSATPowSucc, hwft, n, m]
    let part (w : Fin φ'.numVars) : Bool :=
      decide (n ≤ w.1 ∧ (w.1 - n) % (r + 1) = 0)
    refine isBipartiteCNF_of_twoClause_part hwf' part fun c hc ↦ ?_
    rcases twoSATPowSucc_clause_shape hwf hc with ⟨j, hj, l, hl, rfl⟩ | ⟨j, hj, t, ht, rfl⟩
    · have hl_lt : l.1 < n :=
        Finset.mem_range.mp (vars_normCNF_subset n φ.formula
          (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hl⟩)))
      have hy_lt : n + j * (r + 1) < φ'.numVars := by
        rw [hN]; have : j + 1 ≤ m := hj; nlinarith
      refine ⟨⟨l.1, by rw [hN]; omega⟩, ⟨n + j * (r + 1), hy_lt⟩, !l.2, false, rfl, ?_⟩
      have h1 : part ⟨l.1, by rw [hN]; omega⟩ = false := by simp [part, Nat.not_le.mpr hl_lt]
      have h2 : part ⟨n + j * (r + 1), hy_lt⟩ = true := by simp [part]
      rw [h1, h2]; decide
    · have hy_lt : n + j * (r + 1) < φ'.numVars := by
        rw [hN]; have : j + 1 ≤ m := hj; nlinarith
      have hz_lt : n + j * (r + 1) + 1 + t < φ'.numVars := by
        rw [hN]; have : (j + 1) * (r + 1) ≤ m * (r + 1) := Nat.mul_le_mul_right _ hj; nlinarith
      refine ⟨⟨n + j * (r + 1), hy_lt⟩, ⟨n + j * (r + 1) + 1 + t, hz_lt⟩, true, true, rfl, ?_⟩
      have h1 : part ⟨n + j * (r + 1), hy_lt⟩ = true := by simp [part]
      have hmod : (n + j * (r + 1) + 1 + t - n) % (r + 1) = 1 + t := by
        have hsub : n + j * (r + 1) + 1 + t - n = (1 + t) + j * (r + 1) := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : part ⟨n + j * (r + 1) + 1 + t, hz_lt⟩ = false := by
        simp [part, hmod]
      rw [h1, h2]; decide
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simpa [toTwoSATPowSucc, hwff] using unsatTwoSATCNF_isBipartite

private lemma card_local_powSucc_gadget (r : ℕ) (satJ : Bool) :
    Fintype.card {g : Fin (r + 1) → Bool //
      (satJ = false ∨ g 0 = false) ∧ ∀ t : Fin r, (g 0 || g t.succ) = true} =
      if satJ then 1 else 2 ^ r + 1 := by
  by_cases hsat : satJ = true
  · rw [ite_eq_left hsat]
    have huniq : ∀ g : Fin (r + 1) → Bool,
        ((satJ = false ∨ g 0 = false) ∧ ∀ t : Fin r, (g 0 || g t.succ) = true) ↔
          g = Fin.cases false (fun _ ↦ true) := by
      intro g
      simp only [hsat, Bool.true_eq_false, false_or]
      constructor
      · rintro ⟨hg0, hgt⟩
        ext i; refine Fin.cases ?_ (fun t ↦ ?_) i
        · exact hg0
        · have ht := hgt t
          simp only [hg0, Bool.false_or] at ht
          exact ht
      · rintro rfl; simp
    simp_rw [huniq]
    exact Fintype.card_unique
  · have hsf : satJ = false := Bool.eq_false_iff.mpr hsat
    rw [ite_eq_right hsat]
    let splitG : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
      { toFun := fun g ↦ (g 0, fun t ↦ g t.succ)
        invFun := fun p ↦ Fin.cases p.1 p.2
        left_inv := fun g ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨b, z⟩ ↦ by ext <;> simp }
    have hpred : ∀ g : Fin (r + 1) → Bool,
        ((satJ = false ∨ g 0 = false) ∧ ∀ t : Fin r, (g 0 || g t.succ) = true) ↔
          ((splitG g).1 = true ∨ (splitG g).2 = fun _ ↦ true) := by
      intro g
      simp only [hsf, true_or, true_and, splitG]
      cases hg0 : g 0 <;> simp [hg0, funext_iff]
    rw [Fintype.card_congr (Equiv.subtypeEquiv splitG
      (q := fun q : Bool × (Fin r → Bool) ↦ q.1 = true ∨ q.2 = fun _ ↦ true) hpred)]
    let sumEq : (Unit ⊕ (Fin r → Bool)) ≃
        {q : Bool × (Fin r → Bool) // q.1 = true ∨ q.2 = fun _ ↦ true} :=
      { toFun := fun
          | Sum.inl () => ⟨(false, fun _ ↦ true), Or.inr rfl⟩
          | Sum.inr z => ⟨(true, z), Or.inl rfl⟩
        invFun := fun ⟨⟨b, z⟩, _⟩ ↦ if b then Sum.inr z else Sum.inl ()
        left_inv := by rintro (_ | z) <;> simp
        right_inv := by
          rintro ⟨⟨b, z⟩, h⟩
          cases b
          · simp only [Bool.false_eq_true, false_or] at h
            subst h; rfl
          · rfl }
    rw [Fintype.card_congr sumEq.symm, Fintype.card_sum, Fintype.card_unit, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, add_comm]

theorem SharpModDeclaredSAT_toTwoSATPowSucc (r : ℕ) (φ : DeclaredCNF) :
    SharpModDeclaredSAT (2 ^ r + 1) (toTwoSATPowSucc r φ) =
      SharpModDeclaredSAT (2 ^ r + 1) φ := by
  simp only [SharpModDeclaredSAT_eq_mod]
  rw [SharpDeclaredSAT_of_wellFormed (toTwoSATPowSucc_wellFormed r φ)]
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    rw [SharpDeclaredSAT_of_wellFormed hwf]
    let Cs := normCNF φ.numVars φ.formula
    let n := φ.numVars
    let m := Cs.length
    let hubClauses : CNF ℕ :=
      (List.range m).flatMap fun j ↦
        (Cs.getD j []).map fun l ↦ [(l.1, !l.2), (n + j * (r + 1), false)]
    let leafClauses : CNF ℕ :=
      (List.range m).flatMap fun j ↦
        (List.range r).map fun t ↦
          [(n + j * (r + 1), true), (n + j * (r + 1) + 1 + t, true)]
    have hφ'_def : toTwoSATPowSucc r φ = ⟨n + m * (r + 1), hubClauses ++ leafClauses⟩ := by
      simp [toTwoSATPowSucc, hwft, Cs, n, m, hubClauses, leafClauses]
    rw [hφ'_def, modelCount_eq_card_satisfying]
    let splitAssign : (Fin (n + m * (r + 1)) → Bool) ≃
        (Fin n → Bool) × (Fin m → Fin (r + 1) → Bool) :=
      { toFun := fun τ ↦
          (fun i ↦ τ ⟨i.1, by omega⟩,
           fun j s ↦ τ ⟨n + j.1 * (r + 1) + s.1, by
             have : (j.1 + 1) * (r + 1) ≤ m * (r + 1) := Nat.mul_le_mul_right _ j.2
             nlinarith [s.2]⟩)
        invFun := fun ⟨σ, g⟩ w ↦
          if hw : w.1 < n then σ ⟨w.1, hw⟩
          else
            let q := (w.1 - n) / (r + 1)
            let s := (w.1 - n) % (r + 1)
            have hq : q < m := by
              have hw2 : (w : ℕ) < n + m * (r + 1) := w.2
              have hmc := mul_comm (r + 1) m
              exact Nat.div_lt_of_lt_mul (by omega)
            g ⟨q, hq⟩ ⟨s, Nat.mod_lt _ (Nat.succ_pos r)⟩
        left_inv := fun τ ↦ by
          ext ⟨w, hw⟩
          by_cases hwn : w < n
          · simp [hwn]
          · simp only [hwn, ↓reduceDIte]
            congr 1; ext; dsimp only
            have hdiv := Nat.div_add_mod (w - n) (r + 1)
            have hmc := mul_comm (r + 1) ((w - n) / (r + 1))
            omega
        right_inv := fun ⟨σ, g⟩ ↦ by
          refine Prod.ext (by ext i; simp [i.2]) ?_
          ext j s
          have hnot : ¬ (n + j.1 * (r + 1) + s.1 < n) := by omega
          simp only [hnot, ↓reduceDIte]
          have hsub : n + j.1 * (r + 1) + s.1 - n = s.1 + j.1 * (r + 1) := by omega
          have hdiv : (s.1 + j.1 * (r + 1)) / (r + 1) = j.1 := by
            rw [Nat.add_mul_div_right _ _ (Nat.succ_pos r), Nat.div_eq_of_lt s.2, zero_add]
          have hmod : (s.1 + j.1 * (r + 1)) % (r + 1) = s.1 := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.2]
          congr 1 <;> ext <;> simp [hsub, hdiv, hmod] }
    let σNat (σ : Fin n → Bool) (v : ℕ) : Bool :=
      if h : v < n then σ ⟨v, h⟩ else false
    have heval_iff : ∀ p : (Fin n → Bool) × (Fin m → Fin (r + 1) → Bool),
        evalDeclaredCNF ⟨n + m * (r + 1), hubClauses ++ leafClauses⟩
          (splitAssign.symm p) = true ↔
        ∀ j : Fin m,
          ((Cs[j.1].eval (σNat p.1) = false ∨ p.2 j 0 = false) ∧
            ∀ t : Fin r, (p.2 j 0 || p.2 j t.succ) = true) := by
      rintro ⟨σ, g⟩
      let τNat (v : ℕ) : Bool :=
        if h : v < n + m * (r + 1) then splitAssign.symm (σ, g) ⟨v, h⟩ else false
      have hτ_var : ∀ v < n, τNat v = σNat σ v := fun v hv ↦ by
        have hv' : v < n + m * (r + 1) := by omega
        simp [τNat, σNat, splitAssign, hv, hv']
      have hτ_ext : ∀ (j : Fin m) (s : Fin (r + 1)),
          τNat (n + j.1 * (r + 1) + s.1) = g j s := fun j s ↦ by
        have hw : n + j.1 * (r + 1) + s.1 < n + m * (r + 1) := by
          have : (j.1 + 1) * (r + 1) ≤ m * (r + 1) := Nat.mul_le_mul_right _ j.2
          nlinarith [s.2]
        have heq := congrFun (congrFun (congrArg Prod.snd (splitAssign.right_inv (σ, g))) j) s
        dsimp only [τNat]
        rw [dite_eq_left hw]
        exact heq
      rw [evalDeclaredCNF_eq_eval]
      change (CNF.eval τNat (hubClauses ++ leafClauses) = true) ↔ _
      rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
        CNF.eval_flatMap_eq_true_iff]
      constructor
      · rintro ⟨hhub, hleaf⟩ j
        have hj1 := hhub j.1 (List.mem_range.mpr j.2)
        have hj2 := hleaf j.1 (List.mem_range.mpr j.2)
        rw [List.getD_eq_getElem _ _ j.2] at hj1
        refine ⟨?_, fun t ↦ ?_⟩
        · by_cases hsat : Cs[j.1].eval (σNat σ) = true
          · right
            change (Cs[j.1].any fun l ↦ σNat σ l.1 == l.2) = true at hsat
            obtain ⟨l, hl, hev⟩ := List.any_eq_true.mp hsat
            have hlv : l.1 < n :=
              Finset.mem_range.mp (vars_normCNF_subset n φ.formula
                (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem j.2, l.2, hl⟩)))
            have hc1 := ((CNF.eval_eq_true_iff _ _).mp hj1) _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
            have hy0 := hτ_ext j 0
            simp only [Fin.val_zero, add_zero] at hy0
            simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, hτ_var l.1 hlv, hy0] at hc1
            have hsl : σNat σ l.1 = l.2 := beq_iff_eq.mp hev
            rw [hsl] at hc1
            cases l.2 <;> cases g j 0 <;> simp_all
          · exact Or.inl (Bool.eq_false_iff.mpr hsat)
        · have hc2 := ((CNF.eval_eq_true_iff _ _).mp hj2) _
            (List.mem_map.mpr ⟨t.1, List.mem_range.mpr t.2, rfl⟩)
          have hy0 := hτ_ext j 0
          have hzt := hτ_ext j t.succ
          simp only [Fin.val_zero, add_zero] at hy0
          simp only [Fin.val_succ, show n + j.1 * (r + 1) + (t.1 + 1) =
            n + j.1 * (r + 1) + 1 + t.1 by omega] at hzt
          simpa [Clause.eval_cons, Clause.eval_nil, Literal.eval, hy0, hzt] using hc2
      · intro hall
        refine ⟨fun jNat hjR ↦ ?_, fun jNat hjR ↦ ?_⟩
        · have hj : jNat < m := List.mem_range.mp hjR
          obtain ⟨h1, _⟩ := hall ⟨jNat, hj⟩
          rw [List.getD_eq_getElem _ _ hj]
          refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
          have hlv : l.1 < n :=
            Finset.mem_range.mp (vars_normCNF_subset n φ.formula
              (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hl⟩)))
          have hy0 := hτ_ext ⟨jNat, hj⟩ 0
          simp only [Fin.val_zero, add_zero] at hy0
          rcases h1 with hfalse | hg0
          · dsimp only at hfalse
            have hnl : (σNat σ l.1 == l.2) = false := by
              change (Cs[jNat].any fun l' ↦ σNat σ l'.1 == l'.2) = false at hfalse
              exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hfalse l hl)
            have hne : σNat σ l.1 = !l.2 := by
              cases h1' : σNat σ l.1 <;> cases h2' : l.2 <;> simp_all
            simp [Clause.eval_cons, Clause.eval_nil, Literal.eval, hτ_var l.1 hlv, hne]
          · dsimp only at hg0
            simp [Clause.eval_cons, Clause.eval_nil, Literal.eval, hy0, hg0]
        · have hj : jNat < m := List.mem_range.mp hjR
          obtain ⟨_, h2⟩ := hall ⟨jNat, hj⟩
          dsimp only at h2
          refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
          obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hc
          have ht : t < r := List.mem_range.mp htR
          have hy0 := hτ_ext ⟨jNat, hj⟩ 0
          have hzt := hτ_ext ⟨jNat, hj⟩ (⟨t, ht⟩ : Fin r).succ
          simp only [Fin.val_zero, add_zero] at hy0
          have hzt_idx : n + jNat * (r + 1) + ((⟨t, ht⟩ : Fin r).succ : ℕ) =
              n + jNat * (r + 1) + 1 + t := by dsimp; omega
          rw [hzt_idx] at hzt
          simpa [Clause.eval_cons, Clause.eval_nil, Literal.eval, hy0, hzt] using h2 ⟨t, ht⟩
    rw [← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeEquiv splitAssign.symm
        (p := fun p : (Fin n → Bool) × (Fin m → Fin (r + 1) → Bool) ↦
          ∀ j : Fin m, (Cs[j.1].eval (σNat p.1) = false ∨ p.2 j 0 = false) ∧
            ∀ t : Fin r, (p.2 j 0 || p.2 j t.succ) = true)
        (q := fun τ : Fin (n + m * (r + 1)) → Bool ↦
          evalDeclaredCNF ⟨n + m * (r + 1), hubClauses ++ leafClauses⟩ τ = true)
        (fun p ↦ (heval_iff p).symm)).symm]
    let sigmaEquiv : {p : (Fin n → Bool) × (Fin m → Fin (r + 1) → Bool) //
        ∀ j : Fin m, (Cs[j.1].eval (σNat p.1) = false ∨ p.2 j 0 = false) ∧
          ∀ t : Fin r, (p.2 j 0 || p.2 j t.succ) = true} ≃
        Σ σ : Fin n → Bool, ∀ j : Fin m,
          {g : Fin (r + 1) → Bool //
            (Cs[j.1].eval (σNat σ) = false ∨ g 0 = false) ∧
              ∀ t : Fin r, (g 0 || g t.succ) = true} :=
      { toFun := fun ⟨⟨σ, g⟩, h⟩ ↦ ⟨σ, fun j ↦ ⟨g j, h j⟩⟩
        invFun := fun ⟨σ, G⟩ ↦ ⟨(σ, fun j ↦ (G j).1), fun j ↦ (G j).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr sigmaEquiv, Fintype.card_sigma]
    simp_rw [Fintype.card_pi, card_local_powSucc_gadget]
    have hmod_term : ∀ σ : Fin n → Bool,
        (∏ j : Fin m, if Cs[j.1].eval (σNat σ) = true then 1 else 2 ^ r + 1) % (2 ^ r + 1) =
          (if evalDeclaredCNF φ σ = true then 1 else 0) % (2 ^ r + 1) := by
      intro σ
      have hev_eq : Cs.eval (σNat σ) = evalDeclaredCNF φ σ := by
        rw [evalDeclaredCNF_eq_eval]; dsimp only [Cs, σNat, n]
        exact eval_normCNF_eq hwf _
      by_cases hsat : evalDeclaredCNF φ σ = true
      · have hCs_sat : Cs.eval (σNat σ) = true := hev_eq.trans hsat
        have hall : ∀ j : Fin m, Cs[j.1].eval (σNat σ) = true :=
          fun j ↦ (CNF.eval_eq_true_iff _ _).mp hCs_sat _ (List.getElem_mem j.2)
        have hprod : (∏ j : Fin m, if Cs[j.1].eval (σNat σ) = true then 1 else 2 ^ r + 1) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by simp [hall j]
        rw [hprod, ite_eq_left hsat]
      · have hCs_f : ¬ (Cs.eval (σNat σ) = true) := fun h ↦ hsat (hev_eq.symm.trans h)
        rw [CNF.eval_eq_true_iff] at hCs_f
        push Not at hCs_f
        obtain ⟨c, hc, hcf⟩ := hCs_f
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        have hdvd : (2 ^ r + 1) ∣
            ∏ j' : Fin m, if Cs[j'.1].eval (σNat σ) = true then 1 else 2 ^ r + 1 := by
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨j, hj⟩ : Fin m)))
          simp [hcf]
        rw [Nat.mod_eq_zero_of_dvd hdvd, ite_eq_right hsat, Nat.zero_mod]
    rw [Finset.sum_nat_mod]
    simp_rw [hmod_term]
    rw [← Finset.sum_nat_mod, modelCount_eq_card_satisfying φ, Finset.card_filter]
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simp [toTwoSATPowSucc, hwff, unsatTwoSATCNF_modelCount,
      SharpDeclaredSAT_of_wellFormed_false hwff]

theorem toTwoSATPowSucc_preserves_straightLinePlanar (r : ℕ) {φ : DeclaredCNF}
    (hpl : IsStraightLinePlanarCNF φ) :
    IsStraightLinePlanarCNF (toTwoSATPowSucc r φ) := by
  have hwf := hpl.1
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
  refine ⟨toTwoSATPowSucc_wellFormed r φ, ?_⟩
  have hclean := cleanDeclaredCNF_isStraightLinePlanar hpl
  let Cs := normCNF φ.numVars φ.formula
  let n := φ.numVars
  let m := Cs.length
  have hψ_eq : cleanDeclaredCNF φ = ⟨n, Cs⟩ := cleanDeclaredCNF_of_wellFormed hwft
  let G₀ := incidenceSimpleGraph ⟨n, Cs⟩
  have hG₀ : HasStraightLineDrawing G₀ := by have h2 := hclean.2; rwa [hψ_eq] at h2
  have hCs_vars : ∀ c ∈ Cs, ∀ l ∈ c, l.1 < n := fun c hc l hl ↦
    Finset.mem_range.mp (vars_normCNF_subset n φ.formula
      (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)))
  let incPairs : List ((Fin n ⊕ Fin m) × (Fin n ⊕ Fin m)) :=
    (List.finRange m).flatMap fun j ↦
      Cs[j.1].attach.map fun ⟨l, hl⟩ ↦
        (Sum.inl ⟨l.1, hCs_vars _ (List.getElem_mem j.2) l hl⟩, Sum.inr j)
  have hinc_adj : ∀ p ∈ incPairs, G₀.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨j, _, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨⟨l, hl⟩, _, rfl⟩ := List.mem_map.mp hp'
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  let G₁ := addParallelTwoPathsOnListGraph G₀ incPairs
  have hG₁ : HasStraightLineDrawing G₁ :=
    isStraightLinePlanar_addParallelTwoPathsOnList hG₀ incPairs hinc_adj
  let hubs : List ((Fin n ⊕ Fin m) ⊕ Fin incPairs.length) :=
    (List.finRange m).map fun j ↦ Sum.inl (Sum.inr j)
  have hhubs_len : hubs.length = m := by simp [hubs]
  let G₂ := attachPendantBundlesGraph G₁ r 2 hubs
  have hG₂ : HasStraightLineDrawing G₂ := isStraightLinePlanar_attachPendantBundles hG₁ r 2 hubs
  let φ' := toTwoSATPowSucc r φ
  let hubClauses : CNF ℕ :=
    (List.range m).flatMap fun j ↦
      (Cs.getD j []).map fun l ↦ [(l.1, !l.2), (n + j * (r + 1), false)]
  let leafClauses : CNF ℕ :=
    (List.range m).flatMap fun j ↦
      (List.range r).map fun t ↦
        [(n + j * (r + 1), true), (n + j * (r + 1) + 1 + t, true)]
  have hφ'_N : φ'.numVars = n + m * (r + 1) := by simp [φ', toTwoSATPowSucc, hwft, n, m, Cs]
  have hφ'_F : φ'.formula = hubClauses ++ leafClauses := by
    simp [φ', toTwoSATPowSucc, hwft, n, m, Cs, hubClauses, leafClauses]
  have hhub_eq_map : hubClauses =
      incPairs.map fun p ↦
        match p.1, p.2 with
        | Sum.inl x, Sum.inr j =>
          let b := hasLit Cs[j.1] x.1 true
          [(x.1, !b), (n + j.1 * (r + 1), false)]
        | _, _ => [] := by
    dsimp only [hubClauses, incPairs]
    rw [flatMap_range_map_eq_incPairs Cs hCs_vars, List.map_flatMap]
    refine List.flatMap_congr fun j _ ↦ ?_
    rw [List.map_map]
    refine List.map_congr_left fun x _ ↦ ?_
    rcases x with ⟨l, hl⟩
    dsimp only [Function.comp_def]
    have hb : hasLit Cs[j.1] l.1 true = l.2 := by
      have hc_mem : Cs[j.1] ∈ Cs := List.getElem_mem j.2
      obtain ⟨c₀, hc₀, ht, heq⟩ := mem_normCNF_iff.mp hc_mem
      rw [← heq] at hl ⊢
      have hcv : ∀ l' ∈ c₀, l'.1 < n := fun l' hl' ↦
        hwf l'.1 (CNF.mem_vars.mpr ⟨c₀, hc₀, l'.2, hl'⟩)
      cases hl2 : l.2
      · rw [Bool.eq_false_iff]; intro htrue
        have h1 : (l.1, true) ∈ c₀ := (mem_normClause_iff hcv ht _).mp
          ((hasLit_eq_true_iff _ _ _).mp htrue)
        have h2 : (l.1, false) ∈ c₀ := (mem_normClause_iff hcv ht _).mp (hl2 ▸ hl)
        have hboth : isTautClause n c₀ = true :=
          (isTautClause_eq_true_iff n c₀).mpr ⟨l.1, hcv (l.1, true) h1, h1, h2⟩
        rw [ht] at hboth; cases hboth
      · exact (hasLit_eq_true_iff _ _ _).mpr (hl2 ▸ hl)
    rw [hb]
  have hhub_len : hubClauses.length = incPairs.length := by rw [hhub_eq_map, List.length_map]
  have hleaf_len : leafClauses.length = m * r := by
    simp [leafClauses, List.length_flatMap, List.map_const']
  have hφ'_F_len : φ'.formula.length = incPairs.length + m * r := by
    rw [hφ'_F, List.length_append, hhub_len, hleaf_len]
  let emb : (Fin φ'.numVars ⊕ Fin φ'.formula.length) →
      (((Fin n ⊕ Fin m) ⊕ Fin incPairs.length) ⊕ (Fin hubs.length × Fin r × Fin 2))
    | Sum.inl w =>
      if hwn : w.1 < n then Sum.inl (Sum.inl (Sum.inl ⟨w.1, hwn⟩))
      else
        let j := (w.1 - n) / (r + 1)
        let s := (w.1 - n) % (r + 1)
        have hj : j < m := Nat.div_lt_of_lt_mul (by
          have hw_lt : (w : ℕ) < n + m * (r + 1) := hφ'_N ▸ w.2
          have hmc := mul_comm (r + 1) m
          omega)
        if hs0 : s = 0 then Sum.inl (Sum.inl (Sum.inr ⟨j, hj⟩))
        else
          have ht : s - 1 < r := by
            have hmod_lt : s < r + 1 := Nat.mod_lt (w.1 - n) (Nat.succ_pos r)
            omega
          Sum.inr (⟨j, hhubs_len.symm ▸ hj⟩, ⟨s - 1, ht⟩, ⟨1, by decide⟩)
    | Sum.inr c =>
      if hc1 : c.1 < incPairs.length then Sum.inl (Sum.inr ⟨c.1, hc1⟩)
      else
        let idx := c.1 - incPairs.length
        have hidx : idx < m * r := by
          have hc_lt : (c : ℕ) < incPairs.length + m * r := hφ'_F_len ▸ c.2
          omega
        have hr_pos : 0 < r := by
          by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hidx
        have hj : idx / r < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)
        Sum.inr (⟨idx / r, hhubs_len.symm ▸ hj⟩, ⟨idx % r, Nat.mod_lt _ hr_pos⟩, ⟨0, by decide⟩)
  have hemb_inj : Function.Injective emb := by
    rintro (w₁ | c₁) (w₂ | c₂) heq
    · dsimp only [emb] at heq
      by_cases h1 : w₁.1 < n <;> by_cases h2 : w₂.1 < n
      · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at heq
        exact congrArg Sum.inl (Fin.ext heq)
      · simp only [h1, h2, ↓reduceDIte] at heq
        split_ifs at heq; cases heq
      · simp only [h1, h2, ↓reduceDIte] at heq
        split_ifs at heq; cases heq
      · simp only [h1, h2, ↓reduceDIte] at heq
        by_cases hs1 : (w₁.1 - n) % (r + 1) = 0 <;> by_cases hs2 : (w₂.1 - n) % (r + 1) = 0
        · simp only [hs1, hs2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at heq
          have hd1 := Nat.div_add_mod (w₁.1 - n) (r + 1)
          have hd2 := Nat.div_add_mod (w₂.1 - n) (r + 1)
          rw [heq, hs1] at hd1; rw [hs2] at hd2
          exact congrArg Sum.inl (Fin.ext (by omega))
        · simp [hs1, hs2] at heq
        · simp [hs1, hs2] at heq
        · simp only [hs1, hs2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq,
            and_true] at heq
          have hd1 := Nat.div_add_mod (w₁.1 - n) (r + 1)
          have hd2 := Nat.div_add_mod (w₂.1 - n) (r + 1)
          have hm1 : (w₁.1 - n) % (r + 1) < r + 1 := Nat.mod_lt _ (Nat.succ_pos r)
          have hm2 : (w₂.1 - n) % (r + 1) < r + 1 := Nat.mod_lt _ (Nat.succ_pos r)
          have hs_eq : (w₁.1 - n) % (r + 1) = (w₂.1 - n) % (r + 1) := by omega
          rw [heq.1, hs_eq] at hd1
          exact congrArg Sum.inl (Fin.ext (by omega))
    · dsimp only [emb] at heq
      split_ifs at heq <;> simp at heq
    · dsimp only [emb] at heq
      split_ifs at heq <;> simp at heq
    · dsimp only [emb] at heq
      by_cases hc1 : c₁.1 < incPairs.length <;> by_cases hc2 : c₂.1 < incPairs.length
      · simp only [hc1, hc2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at heq
        exact congrArg Sum.inr (Fin.ext heq)
      · simp [hc1, hc2] at heq
      · simp [hc1, hc2] at heq
      · simp only [hc1, hc2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq,
          and_true] at heq
        have hd1 := Nat.div_add_mod (c₁.1 - incPairs.length) r
        have hd2 := Nat.div_add_mod (c₂.1 - incPairs.length) r
        rw [heq.1, heq.2] at hd1
        exact congrArg Sum.inr (Fin.ext (by omega))
  refine (isStraightLinePlanar_comap_injective hG₂ hemb_inj).mono fun a b hab ↦ ?_
  have hcheck : ∀ (w : Fin φ'.numVars) (c : Fin φ'.formula.length),
      w.1 ∈ clauseVars (φ'.formula[c.1]) → (G₂.comap emb).Adj (Sum.inl w) (Sum.inr c) := by
    intro w c hmem
    by_cases hc1 : c.1 < incPairs.length
    · have hcl_eq : φ'.formula[c.1] = hubClauses[c.1]'(hhub_len ▸ hc1) := by
        simp only [hφ'_F]
        exact List.getElem_append_left (hhub_len ▸ hc1)
      have hp_mem : incPairs[c.1] ∈ incPairs := List.getElem_mem hc1
      obtain ⟨j, _, hp'⟩ := List.mem_flatMap.mp hp_mem
      obtain ⟨⟨l, hl⟩, _, hp_eq⟩ := List.mem_map.mp hp'
      have hget_hub : hubClauses[c.1]'(hhub_len ▸ hc1) =
          [(l.1, !(hasLit Cs[j.1] l.1 true)), (n + j.1 * (r + 1), false)] := by
        have h1 := congrArg (fun L : CNF ℕ ↦ L[c.1]?) hhub_eq_map
        rw [List.getElem?_eq_getElem (hhub_len ▸ hc1), List.getElem?_map,
          List.getElem?_eq_getElem hc1, ← hp_eq] at h1
        exact Option.some.inj h1
      rw [hcl_eq, hget_hub] at hmem
      simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      change G₂.Adj (emb (Sum.inl w)) (emb (Sum.inr c))
      have hemb_c : emb (Sum.inr c) = Sum.inl (Sum.inr ⟨c.1, hc1⟩) := by
        dsimp only [emb]; rw [dite_eq_left hc1]
      rw [hemb_c]
      rcases hmem with hw_x | hw_y
      · have hlv : l.1 < n := hCs_vars _ (List.getElem_mem j.2) l hl
        have hwn : w.1 < n := hw_x ▸ hlv
        have hemb_w : emb (Sum.inl w) = Sum.inl (Sum.inl (Sum.inl ⟨w.1, hwn⟩)) := by
          dsimp only [emb]; rw [dite_eq_left hwn]
        rw [hemb_w]
        change Sum.inl ⟨w.1, hwn⟩ = (incPairs[c.1]).1 ∨ Sum.inl ⟨w.1, hwn⟩ = (incPairs[c.1]).2
        rw [← hp_eq]
        exact Or.inl (congrArg Sum.inl (Fin.ext hw_x))
      · have hnot : ¬ (w.1 < n) := by omega
        have hsub : w.1 - n = j.1 * (r + 1) := by omega
        have hdiv : (w.1 - n) / (r + 1) = j.1 := by
          rw [hsub, Nat.mul_div_cancel _ (Nat.succ_pos r)]
        have hmod : (w.1 - n) % (r + 1) = 0 := by simp [hsub]
        have hemb_w : emb (Sum.inl w) = Sum.inl (Sum.inl (Sum.inr ⟨j.1, j.2⟩)) := by
          dsimp only [emb]; rw [dite_eq_right hnot, dite_eq_left hmod]
          congr 3; exact Fin.ext hdiv
        rw [hemb_w]
        change Sum.inr j = (incPairs[c.1]).1 ∨ Sum.inr j = (incPairs[c.1]).2
        rw [← hp_eq]
        exact Or.inr rfl
    · set idx := c.1 - incPairs.length
      have hidx : idx < m * r := by
        have hc_lt : (c : ℕ) < incPairs.length + m * r := hφ'_F_len ▸ c.2
        omega
      have hr_pos : 0 < r := by
        by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hidx
      have hj_idx : idx / r < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)
      have hcl_eq : φ'.formula[c.1] = leafClauses[idx]'(hleaf_len ▸ hidx) := by
        simp only [hφ'_F]
        rw [List.getElem_append_right (by rw [hhub_len]; omega)]
        congr 1; rw [hhub_len]
      have hget_leaf : leafClauses[idx]'(hleaf_len ▸ hidx) =
          [(n + (idx / r) * (r + 1), true),
           (n + (idx / r) * (r + 1) + 1 + (idx % r), true)] :=
        getElem_flatMap_range_range m r _ idx hidx
      rw [hcl_eq, hget_leaf] at hmem
      simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      change G₂.Adj (emb (Sum.inl w)) (emb (Sum.inr c))
      have hemb_c : emb (Sum.inr c) =
          Sum.inr (⟨idx / r, hhubs_len.symm ▸ hj_idx⟩, ⟨idx % r, Nat.mod_lt _ hr_pos⟩,
            ⟨0, by decide⟩) := by
        dsimp only [emb]; rw [dite_eq_right hc1]
      rw [hemb_c]
      rcases hmem with hw_y | hw_z
      · have hnot : ¬ (w.1 < n) := by omega
        have hsub : w.1 - n = (idx / r) * (r + 1) := by omega
        have hdiv : (w.1 - n) / (r + 1) = idx / r := by
          rw [hsub, Nat.mul_div_cancel _ (Nat.succ_pos r)]
        have hmod : (w.1 - n) % (r + 1) = 0 := by simp [hsub]
        have hemb_w : emb (Sum.inl w) = Sum.inl (Sum.inl (Sum.inr ⟨idx / r, hj_idx⟩)) := by
          dsimp only [emb]; rw [dite_eq_right hnot, dite_eq_left hmod]
          congr 3; exact Fin.ext hdiv
        rw [hemb_w]
        change Sum.inl (Sum.inr ⟨idx / r, hj_idx⟩) = hubs[idx / r]'_ ∧ 0 = 0
        simp [hubs]
      · have hnot : ¬ (w.1 < n) := by omega
        have hsub : w.1 - n = (1 + idx % r) + (idx / r) * (r + 1) := by omega
        have hlt_mod : 1 + idx % r < r + 1 := by have := Nat.mod_lt idx hr_pos; omega
        have hdiv : (w.1 - n) / (r + 1) = idx / r := by
          rw [hsub, Nat.add_mul_div_right _ _ (Nat.succ_pos r), Nat.div_eq_of_lt hlt_mod, zero_add]
        have hmod : (w.1 - n) % (r + 1) = 1 + idx % r := by
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_mod]
        have hmod_ne : (w.1 - n) % (r + 1) ≠ 0 := by omega
        have hemb_w : emb (Sum.inl w) =
            Sum.inr (⟨idx / r, hhubs_len.symm ▸ hj_idx⟩, ⟨idx % r, Nat.mod_lt _ hr_pos⟩,
              ⟨1, by decide⟩) := by
          dsimp only [emb]; rw [dite_eq_right hnot, dite_eq_right hmod_ne]
          congr 1
          refine Prod.ext (Fin.ext hdiv)
            (Prod.ext (Fin.ext (by dsimp only; rw [hmod]; omega)) rfl)
        rw [hemb_w]
        exact ⟨rfl, rfl, Or.inr rfl⟩
  rcases a with w | c <;> rcases b with w' | c'
  · rw [incidenceSimpleGraph_adj_inl_inl] at hab; exact hab.elim
  · exact hcheck w c' hab
  · exact (hcheck w' c hab).symm
  · rw [incidenceSimpleGraph_adj_inr_inr] at hab; exact hab.elim

/-- **Lemma 3 (, `qpl_paper.tex:304–315`)**: for any `r : ℕ` (`M = 2^r + 1`)
and `φ : DeclaredCNF` with `n` variables and `m` clauses, `φ' = toTwoSATPowSucc r φ` belongs to
`2SAT`, is bipartite, preserves straight-line planarity, has `O(n + mr)` variables, is computable in
`O(poly(n, m, r))` time, and satisfies `#_{2^r + 1}(φ') = #_{2^r + 1}(φ)`. -/
theorem satto2sat2kp1 :
    ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ toTwoSATPowSucc p.2 p.1)
      (encPair encUnaryDeclaredCNF encUnary) encUnaryDeclaredCNF ∧
    ∀ (r : ℕ) (φ : DeclaredCNF),
      let φ' := toTwoSATPowSucc r φ
      IsKSAT 2 φ' ∧ IsBipartiteCNF φ' ∧
        (IsStraightLinePlanarCNF φ → IsStraightLinePlanarCNF φ') ∧
        SharpModDeclaredSAT (2 ^ r + 1) φ' = SharpModDeclaredSAT (2 ^ r + 1) φ ∧
        φ'.numVars ≤ φ.numVars + φ.formula.length * (r + 1) + 2 := by
  refine ⟨computableInPolyTime_toTwoSATPowSucc, fun r φ ↦ ?_⟩
  dsimp only
  refine ⟨toTwoSATPowSucc_isKSAT le_rfl r φ, toTwoSATPowSucc_isBipartite r φ,
    toTwoSATPowSucc_preserves_straightLinePlanar r, SharpModDeclaredSAT_toTwoSATPowSucc r φ, ?_⟩
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    simp only [toTwoSATPowSucc, hwft, ↓reduceIte]
    have hm := length_normCNF_le φ.numVars φ.formula
    have hmul := Nat.mul_le_mul_right (r + 1) hm
    omega
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simp [toTwoSATPowSucc, hwff, unsatTwoSATCNF]

end Papers.arxiv_2304_02524

end
