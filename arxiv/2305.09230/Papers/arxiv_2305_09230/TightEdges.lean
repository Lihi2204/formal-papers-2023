module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Lower Bounds for
   Non-Adaptive Shortest Path Relaxation", arXiv:2305.09230, https://arxiv.org/abs/2305.09230.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09230.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Find
import Mathlib.Data.List.Sublists
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Tight-Edge Dynamics, Zero-One Path Weightings, and Greedy Hitting Times

This module provides the structural combinatorial engine used across Sections 2, 3, and 4 of
David Eppstein's *Lower Bounds for Non-Adaptive Shortest Path Relaxation* (`arXiv:2305.09230`):

* `tightEdges` and `correctSet_runRelax`: the exact set of vertices with correct tentative
  distances after executing `σ` depends only on the tight-edge set of the weighting `w`.
* `tightIndicatorWeight`: every valid real weighting has the exact same tight-edge set (hence
  identical correctness and reduced cost on every sequence) as a `{0, 1}`-valued weighting.
* `pathWeight` and `edges_sublist_of_isCorrect_pathWeight`: for any simple directed path `p` from
  the source `s`, every relaxation sequence correct on `pathWeight p` must contain `p.edges` as a
  subsequence.
* `firstPosAfter`, `hitTimeFrom`, `hitTime`, and `card_mul_add_one_le_two_mul_sum`: greedy
  subsequence hitting times and the injective offset-sum inequality.
-/

public section

namespace Papers.arxiv_2305_09230

open Cslib.Algorithms.Lean.BellmanFord

/-! ### Tight-Edge Characterization of Relaxation Progress -/

/-- The set of tight edges of a valid weighting `w`: edges `(u, v)` with `u` reachable from `s`
and `dist(u) + w(u, v) = dist(v)`. -/
def tightEdges {V : Type*} [Finite V] (G : Digraph V) (s : V)
    (w : ValidWeight G s) : Set (DirEdge G) :=
  { e | Reachable G s e.src ∧
        shortestDist G s w.1 e.src + (w.1 e : WithTop ℝ) = shortestDist G s w.1 e.dst }

/-- Single-step update of the set of vertices whose distance is currently correct. -/
noncomputable def tightAdvance {V : Type*} {G : Digraph V} (T : Set (DirEdge G))
    (S : Set V) (e : DirEdge G) : Set V := by
  classical
  exact if e.src ∈ S ∧ e ∈ T then insert e.dst S else S

/-- Fold `tightAdvance` along a relaxation sequence `σ`. -/
noncomputable def tightReach {V : Type*} {G : Digraph V} (T : Set (DirEdge G))
    (S₀ : Set V) (σ : List (DirEdge G)) : Set V :=
  σ.foldl (tightAdvance T) S₀

/-- `tightReach` on the empty list. -/
@[simp]
theorem tightReach_nil {V : Type*} {G : Digraph V} (T : Set (DirEdge G)) (S₀ : Set V) :
    tightReach T S₀ [] = S₀ := by rfl

/-- `tightReach` on a `cons` list. -/
@[simp]
theorem tightReach_cons {V : Type*} {G : Digraph V} (T : Set (DirEdge G)) (S₀ : Set V)
    (e : DirEdge G) (σ : List (DirEdge G)) :
    tightReach T S₀ (e :: σ) = tightReach T (tightAdvance T S₀ e) σ := by rfl

/-- `tightReach` across concatenation. -/
@[simp]
theorem tightReach_append {V : Type*} {G : Digraph V} (T : Set (DirEdge G)) (S₀ : Set V)
    (σ₁ σ₂ : List (DirEdge G)) :
    tightReach T S₀ (σ₁ ++ σ₂) = tightReach T (tightReach T S₀ σ₁) σ₂ := by
  simp [tightReach, List.foldl_append]

/-- `tightAdvance` never shrinks the set of correct vertices. -/
theorem subset_tightAdvance {V : Type*} {G : Digraph V} (T : Set (DirEdge G))
    (S : Set V) (e : DirEdge G) : S ⊆ tightAdvance T S e := by
  classical
  unfold tightAdvance
  split_ifs
  · exact Set.subset_insert _ _
  · exact Set.Subset.rfl

/-- `tightReach` never shrinks the set of correct vertices. -/
theorem subset_tightReach {V : Type*} {G : Digraph V} (T : Set (DirEdge G))
    (S₀ : Set V) (σ : List (DirEdge G)) : S₀ ⊆ tightReach T S₀ σ := by
  induction σ generalizing S₀ with
  | nil => exact Set.Subset.rfl
  | cons e σ ih => exact (subset_tightAdvance T S₀ e).trans (ih _)

/-- The initial set of vertices whose tentative distance is already correct before any
relaxation: `{s}` together with all vertices unreachable from `s`. -/
def initCorrectSet {V : Type*} (G : Digraph V) (s : V) : Set V :=
  {s} ∪ { v | ¬ Reachable G s v }

/-- Tight-edge characterization: the exact set of vertices with correct tentative distances after
executing `σ` depends only on `tightEdges G s w`. -/
theorem correctSet_runRelax {V : Type*} [Finite V] [DecidableEq V]
    (G : Digraph V) (s : V) (w : ValidWeight G s) (σ : List (DirEdge G)) :
    { v | runRelax s w.1 σ v = shortestDist G s w.1 v } =
      tightReach (tightEdges G s w) (initCorrectSet G s) σ := by
  classical
  have hstep : ∀ (τ : List (DirEdge G)) (d : V → WithTop ℝ),
      (∀ v, shortestDist G s w.1 v ≤ d v) →
      (∀ v, ¬ Reachable G s v → d v = ⊤) →
      { v | runRelaxFrom w.1 d τ v = shortestDist G s w.1 v } =
        tightReach (tightEdges G s w) { v | d v = shortestDist G s w.1 v } τ := by
    intro τ
    induction τ with
    | nil =>
      intro d _ _
      simp
    | cons e τ ih =>
      intro d hle hnr
      have hle' : ∀ v, shortestDist G s w.1 v ≤ relax d e.src e.dst (w.1 e) v := by
        intro v
        rcases eq_or_ne v e.dst with rfl | hne
        · rw [relax_apply_self]
          exact le_min (hle e.dst)
            ((shortestDist_triangle w.2 e).trans (add_le_add (hle e.src) le_rfl))
        · rw [relax_apply_ne _ _ hne]; exact hle v
      have hnr' : ∀ v, ¬ Reachable G s v → relax d e.src e.dst (w.1 e) v = ⊤ := by
        intro v hv
        rcases eq_or_ne v e.dst with rfl | hne
        · have hnsrc : ¬ Reachable G s e.src := fun hs ↦ hv (hs.trans (Reachable.of_adj e.adj))
          rw [relax_apply_self, hnr e.dst hv, hnr e.src hnsrc, WithTop.top_add, min_self]
        · rw [relax_apply_ne _ _ hne]; exact hnr v hv
      simp only [runRelaxFrom_cons, tightReach_cons]
      rw [ih (relax d e.src e.dst (w.1 e)) hle' hnr']
      congr 1
      ext v
      simp only [Set.mem_ofPred_eq, tightAdvance]
      rcases eq_or_ne v e.dst with rfl | hne
      · rw [relax_apply_self]
        have hmin : min (d e.dst) (d e.src + (w.1 e : WithTop ℝ)) = shortestDist G s w.1 e.dst ↔
            d e.dst = shortestDist G s w.1 e.dst ∨
            d e.src + (w.1 e : WithTop ℝ) = shortestDist G s w.1 e.dst := by
          constructor
          · intro h
            rcases min_cases (d e.dst) (d e.src + (w.1 e : WithTop ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact Or.inl (hm ▸ h)
            · exact Or.inr (hm ▸ h)
          · rintro (h | h)
            · exact le_antisymm ((min_le_left _ _).trans h.le)
                (le_min (hle e.dst)
                  ((shortestDist_triangle w.2 e).trans (add_le_add (hle e.src) le_rfl)))
            · exact le_antisymm ((min_le_right _ _).trans h.le)
                (le_min (hle e.dst)
                  ((shortestDist_triangle w.2 e).trans (add_le_add (hle e.src) le_rfl)))
        rw [hmin]
        split_ifs with hcond
        · simp only [Set.mem_insert_iff, true_or, iff_true]
          exact Or.inr (by rw [hcond.1, hcond.2.2])
        · simp only [Set.mem_ofPred_eq, or_iff_left_iff_imp]
          intro heq
          by_cases hsr : Reachable G s e.src
          · have hdst : Reachable G s e.dst := hsr.trans (Reachable.of_adj e.adj)
            obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1
              ((shortestDist_eq_top_iff w.2 e.src).not.2 (not_not.2 hsr))
            obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1
              ((shortestDist_eq_top_iff w.2 e.dst).not.2 (not_not.2 hdst))
            cases hdu : d e.src with
            | top =>
              rw [hdu, WithTop.top_add] at heq
              exact absurd heq (by rw [← hy]; exact WithTop.top_ne_coe)
            | coe z =>
              have hxz : x ≤ z := WithTop.coe_le_coe.1 (by rw [hx, ← hdu]; exact hle e.src)
              have htri : y ≤ x + w.1 e := by
                have := shortestDist_triangle w.2 e
                rw [← hx, ← hy, ← WithTop.coe_add, WithTop.coe_le_coe] at this
                exact this
              have hzy : z + w.1 e = y := by
                rw [hdu, ← hy, ← WithTop.coe_add, WithTop.coe_eq_coe] at heq
                exact heq
              have hzx : z = x := by linarith
              exfalso
              apply hcond
              refine ⟨by rw [hdu, ← hx, hzx], hsr, ?_⟩
              rw [← hx, ← hy, ← WithTop.coe_add, WithTop.coe_eq_coe]
              linarith
          · rw [hnr e.src hsr, WithTop.top_add] at heq
            have hndst : ¬ Reachable G s e.dst :=
              (shortestDist_eq_top_iff w.2 e.dst).1 heq.symm
            rw [hnr e.dst hndst, heq]
      · rw [relax_apply_ne _ _ hne]
        split_ifs
        · simp [hne]
        · rfl
  have hinit_le : ∀ v, shortestDist G s w.1 v ≤ init s v := by
    intro v
    rcases eq_or_ne v s with rfl | hne
    · rw [init_self, shortestDist_self w.2]
    · simp [init, hne]
  have hinit_nr : ∀ v, ¬ Reachable G s v → init (W := ℝ) s v = ⊤ := by
    intro v hv
    have hne : v ≠ s := fun heq ↦ hv (heq ▸ reachable_refl G s)
    simp [init, hne]
  rw [runRelax_eq_runRelaxFrom, hstep σ (init s) hinit_le hinit_nr]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, initCorrectSet, Set.mem_union, Set.mem_singleton_iff]
  rcases eq_or_ne v s with rfl | hne
  · simp [init_self (W := ℝ), shortestDist_self w.2]
  · simp only [init, Function.update_of_ne hne, hne, false_or]
    rw [eq_comm, shortestDist_eq_top_iff w.2 v]

/-- `IsCorrect` is characterized completely by `tightReach`. -/
theorem isCorrect_iff_tightReach {V : Type*} [Finite V] [DecidableEq V]
    (G : Digraph V) (s : V) (w : ValidWeight G s) (σ : List (DirEdge G)) :
    IsCorrect G s w.1 σ ↔ tightReach (tightEdges G s w) (initCorrectSet G s) σ = Set.univ := by
  rw [isCorrect_iff, ← correctSet_runRelax G s w σ, Set.eq_univ_iff_forall]
  rfl

/-- Weightings with identical tight-edge sets have identical reduced cost on every sequence. -/
theorem reducedCost_eq_of_tightEdges_eq {V : Type*} [Finite V] [DecidableEq V]
    {G : Digraph V} {s : V} {w₁ w₂ : ValidWeight G s}
    (ht : tightEdges G s w₁ = tightEdges G s w₂) (σ : List (DirEdge G)) :
    reducedCost G s σ w₁.1 = reducedCost G s σ w₂.1 := by
  refine reducedCost_congr fun k _ ↦ ?_
  rw [isCorrect_iff_tightReach, isCorrect_iff_tightReach, ht]

/-- The `{0, 1}`-valued weighting that assigns `0` to `tightEdges G s w` and `1` elsewhere has
the exact same tight-edge set as `w`. -/
noncomputable def tightIndicatorWeight {V : Type*} [Finite V] (G : Digraph V) (s : V)
    (w : ValidWeight G s) : ValidWeight G s := by
  classical
  refine ⟨fun e ↦ if e ∈ tightEdges G s w then 0 else 1, noNegCycle_of_nonneg fun e ↦ ?_⟩
  split_ifs <;> norm_num

/-- `tightIndicatorWeight` takes values strictly in `{0, 1}`. -/
theorem tightIndicatorWeight_zero_or_one {V : Type*} [Finite V] (G : Digraph V) (s : V)
    (w : ValidWeight G s) (e : DirEdge G) :
    (tightIndicatorWeight G s w).1 e = 0 ∨ (tightIndicatorWeight G s w).1 e = 1 := by
  classical
  simp only [tightIndicatorWeight]
  split_ifs <;> simp

/-- `tightIndicatorWeight G s w` has the exact same tight-edge set as `w`. -/
theorem tightEdges_tightIndicatorWeight {V : Type*} [Finite V] (G : Digraph V) (s : V)
    (w : ValidWeight G s) :
    tightEdges G s (tightIndicatorWeight G s w) = tightEdges G s w := by
  classical
  have hnn : ∀ e, 0 ≤ (tightIndicatorWeight G s w).1 e := fun e ↦ by
    rcases tightIndicatorWeight_zero_or_one G s w e with h | h <;> linarith
  have hdist0 : ∀ v, Reachable G s v →
      shortestDist G s (tightIndicatorWeight G s w).1 v = 0 := by
    intro v hv
    apply le_antisymm
    · obtain ⟨p, _, hp⟩ := exists_shortest_nodup_walk w.2 hv
      have hwalk0 : ∀ {a b : V} (q : DirWalk G a b),
          Reachable G s a →
          shortestDist G s w.1 a + (q.weight w.1 : WithTop ℝ) = shortestDist G s w.1 b →
          q.weight (tightIndicatorWeight G s w).1 = 0 := by
        intro a b q
        induction q with
        | nil => intros; simp
        | @cons a₁ a₂ b₁ h₁ q₁ ih =>
          intro hra htight
          have hra₂ : Reachable G s a₂ := hra.trans (Reachable.of_adj h₁)
          have hrb : Reachable G s b₁ := hra₂.trans (Reachable.of_walk q₁)
          obtain ⟨da₁, hda₁⟩ := WithTop.ne_top_iff_exists.1
            ((shortestDist_eq_top_iff w.2 a₁).not.2 (not_not.2 hra))
          obtain ⟨da₂, hda₂⟩ := WithTop.ne_top_iff_exists.1
            ((shortestDist_eq_top_iff w.2 a₂).not.2 (not_not.2 hra₂))
          obtain ⟨db₁, hdb₁⟩ := WithTop.ne_top_iff_exists.1
            ((shortestDist_eq_top_iff w.2 b₁).not.2 (not_not.2 hrb))
          have htri1 : da₂ ≤ da₁ + w.1 ⟨a₁, a₂, h₁⟩ := by
            have := shortestDist_triangle w.2 ⟨a₁, a₂, h₁⟩
            rw [← hda₁, ← hda₂, ← WithTop.coe_add, WithTop.coe_le_coe] at this
            exact this
          have htri2 : db₁ ≤ da₂ + q₁.weight w.1 := by
            obtain ⟨r, _, hr⟩ := exists_shortest_nodup_walk w.2 hra₂
            have hle := shortestDist_le_walkWeight w.2 (r.append q₁)
            rw [DirWalk.weight_append, WithTop.coe_add, hr, ← hda₂, ← hdb₁, ← WithTop.coe_add,
              WithTop.coe_le_coe] at hle
            exact hle
          have heq : da₁ + (w.1 ⟨a₁, a₂, h₁⟩ + q₁.weight w.1) = db₁ := by
            rw [DirWalk.weight_cons] at htight
            rw [← hda₁, ← hdb₁, ← WithTop.coe_add, WithTop.coe_eq_coe] at htight
            exact htight
          have he₁ : da₁ + w.1 ⟨a₁, a₂, h₁⟩ = da₂ := by linarith
          have he₂ : da₂ + q₁.weight w.1 = db₁ := by linarith
          have hmem : (⟨a₁, a₂, h₁⟩ : DirEdge G) ∈ tightEdges G s w := by
            refine ⟨hra, ?_⟩
            rw [← hda₁, ← hda₂, ← WithTop.coe_add, WithTop.coe_eq_coe]
            exact he₁
          have hq₁0 : q₁.weight (tightIndicatorWeight G s w).1 = 0 := by
            refine ih hra₂ ?_
            rw [← hda₂, ← hdb₁, ← WithTop.coe_add, WithTop.coe_eq_coe]
            exact he₂
          rw [DirWalk.weight_cons, hq₁0, add_zero]
          simp [tightIndicatorWeight, hmem]
      have hpw0 : p.weight (tightIndicatorWeight G s w).1 = 0 := by
        refine hwalk0 p (reachable_refl G s) ?_
        rw [shortestDist_self w.2, zero_add, hp]
      have hle := shortestDist_le_walkWeight (tightIndicatorWeight G s w).2 p
      simpa [hpw0] using hle
    · exact shortestDist_nonneg_of_nonneg hnn v
  ext e
  simp only [tightEdges, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hr, heq⟩
    have hrd : Reachable G s e.dst := hr.trans (Reachable.of_adj e.adj)
    rw [hdist0 e.src hr, hdist0 e.dst hrd, zero_add] at heq
    have h0 : (tightIndicatorWeight G s w).1 e = 0 := WithTop.coe_eq_zero.1 heq
    simp only [tightIndicatorWeight] at h0
    split_ifs at h0 with hmem
    · exact hmem
    · norm_num at h0
  · intro hmem
    refine ⟨hmem.1, ?_⟩
    have hrd : Reachable G s e.dst := hmem.1.trans (Reachable.of_adj e.adj)
    rw [hdist0 e.src hmem.1, hdist0 e.dst hrd, zero_add]
    have hmem' : e ∈ tightEdges G s w := hmem
    simp [tightIndicatorWeight, hmem']

/-- A sequence is correct on all no-negative-cycle real weights iff it is correct on all
`{0, 1}` weights. -/
theorem isCorrectOnAll_iff_isCorrectOnZeroOne {V : Type*} [Finite V] [DecidableEq V]
    (G : Digraph V) (s : V) (σ : List (DirEdge G)) :
    IsCorrectOnAll G s σ ↔ IsCorrectOnZeroOne G s σ := by
  rw [isCorrectOnAll_iff, isCorrectOnZeroOne_iff]
  constructor
  · intro h w hw
    exact h ⟨w, noNegCycle_of_nonneg fun e ↦ by rcases hw e with h0 | h1 <;> linarith⟩
  · intro h w
    have h01 := h (tightIndicatorWeight G s w).1 (tightIndicatorWeight_zero_or_one G s w)
    rw [isCorrect_iff_tightReach] at h01 ⊢
    rwa [tightEdges_tightIndicatorWeight] at h01

/-! ### Zero-One Path Weightings and Subsequence Necessity -/

/-- The `{0, 1}` weighting induced by a directed walk `p`: weight `0` on edges of `p` and `1`
on all other edges. -/
def pathWeight {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (p : DirWalk G u v) (e : DirEdge G) : ℝ :=
  if e ∈ p.edges then 0 else 1

/-- `pathWeight p` takes values in `{0, 1}`. -/
theorem pathWeight_zero_or_one {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (p : DirWalk G u v) (e : DirEdge G) :
    pathWeight p e = 0 ∨ pathWeight p e = 1 := by
  unfold pathWeight; split_ifs <;> simp

/-- `pathWeight p` is everywhere nonnegative. -/
theorem pathWeight_nonneg {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (p : DirWalk G u v) (e : DirEdge G) : 0 ≤ pathWeight p e := by
  rcases pathWeight_zero_or_one p e with h | h <;> linarith

/-- `pathWeight p` has no negative cycles. -/
theorem pathWeight_noNegCycle {V : Type*} [DecidableEq V] {G : Digraph V} {s t : V}
    (p : DirWalk G s t) : NoNegCycle G s (pathWeight p) :=
  noNegCycle_of_nonneg (pathWeight_nonneg p)

/-- `pathWeight p` bundled as a `ValidWeight G s`. -/
def pathValidWeight {V : Type*} [DecidableEq V] {G : Digraph V} {s t : V}
    (p : DirWalk G s t) : ValidWeight G s :=
  ⟨pathWeight p, pathWeight_noNegCycle p⟩

/-- The underlying weight function of `pathValidWeight p` is `pathWeight p`. -/
@[simp]
theorem pathValidWeight_val {V : Type*} [DecidableEq V] {G : Digraph V} {s t : V}
    (p : DirWalk G s t) : (pathValidWeight p).1 = pathWeight p := by rfl

/-- If `e` is an edge of `p`, then `e.src` and `e.dst` both lie in `p.support`. -/
theorem DirWalk.mem_support_of_mem_edges {V : Type*} {G : Digraph V} {u v : V}
    (p : DirWalk G u v) {e : DirEdge G} (he : e ∈ p.edges) :
    e.src ∈ p.support ∧ e.dst ∈ p.support := by
  induction p with
  | nil => simp at he
  | @cons a b c h p ih =>
    simp only [DirWalk.edges_cons, List.mem_cons] at he
    rw [DirWalk.support_cons]
    rcases he with rfl | he
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ p.start_mem_support⟩
    · exact ⟨List.mem_cons_of_mem _ (ih he).1, List.mem_cons_of_mem _ (ih he).2⟩

/-- In a simple walk `Q`, any edge `e ∈ Q.edges` leaving the split point of `Q = q₁.append q₂`
must be the first edge of `q₂`. -/
private theorem dirWalk_edge_unique_of_nodup {V : Type*} {G : Digraph V} :
    ∀ {x y : V} (Q : DirWalk G x y), Q.support.Nodup →
      ∀ (e : DirEdge G) (q₁ : DirWalk G x e.src) (q₂ : DirWalk G e.src y),
        e ∈ Q.edges → Q = q₁.append q₂ →
        ∃ q₂' : DirWalk G e.dst y, q₂ = .cons e.adj q₂'
  | _, _, .nil, _, _, _, _, he, _ => by simp at he
  | _, _, .cons (v := v₁) hx Q₁, hQnd, e, q₁, q₂, he, hEq => by
    rw [DirWalk.support_cons, List.nodup_cons] at hQnd
    cases q₁ with
    | nil =>
      rw [DirWalk.nil_append] at hEq
      subst hEq
      simp only [DirWalk.edges_cons, List.mem_cons] at he
      rcases he with heq | he₁
      · rcases e with ⟨es, ed, eadj⟩
        simp only [DirEdge.mk.injEq] at heq
        rcases heq with ⟨_, rfl⟩
        exact ⟨Q₁, rfl⟩
      · exfalso
        exact hQnd.1 (Q₁.mem_support_of_mem_edges he₁).1
    | cons hx' q₁' =>
      rw [DirWalk.cons_append] at hEq
      cases hEq
      simp only [DirWalk.edges_cons, List.mem_cons] at he
      rcases he with heq | he₁
      · exfalso
        have hsub : ∀ {a c d : V} (r₁ : DirWalk G a c) (r₂ : DirWalk G c d),
            r₁.support ⊆ (r₁.append r₂).support := by
          intro a c d r₁ r₂
          induction r₁ with
          | nil =>
            intro z hz
            simp only [DirWalk.support_nil, List.mem_singleton] at hz
            subst hz
            rw [DirWalk.nil_append]
            exact r₂.start_mem_support
          | cons _ _ ihs =>
            intro z hz
            simp only [DirWalk.support_cons, DirWalk.cons_append, List.mem_cons] at hz ⊢
            rcases hz with rfl | hz
            · exact Or.inl rfl
            · exact Or.inr (ihs r₂ hz)
        have hsrc : e.src = _ := congrArg DirEdge.src heq
        have hmem := hsub q₁' q₂ q₁'.end_mem_support
        exact hQnd.1 (Eq.mp (congrArg (· ∈ (q₁'.append q₂).support) hsrc) hmem)
      · exact dirWalk_edge_unique_of_nodup (q₁'.append q₂) hQnd.2 e q₁' q₂ he₁ rfl

/-- Every simple walk `p` starting at `s` has all its edges appearing in order as a subsequence
of any relaxation sequence `σ` that sets the tentative distance of `t` to `0` under
`pathWeight p`. -/
theorem edges_sublist_of_runRelax_pathWeight_eq_zero {V : Type*} [DecidableEq V]
    {G : Digraph V} {s t : V} (p : DirWalk G s t) (hnd : p.support.Nodup)
    (σ : List (DirEdge G)) (hcorr : runRelax s (pathWeight p) σ t = 0) :
    List.Sublist p.edges σ := by
  have hprefix : ∀ (τ : List (DirEdge G)) (v : V),
      runRelax s (pathWeight p) τ v = 0 →
      ∃ (r₁ : DirWalk G s v) (r₂ : DirWalk G v t),
        p = r₁.append r₂ ∧ List.Sublist r₁.edges τ := by
    intro τ
    induction τ using List.reverseRecOn with
    | nil =>
      intro v hv
      rcases eq_or_ne v s with rfl | hne
      · exact ⟨.nil, p, (DirWalk.nil_append p).symm, by simp⟩
      · simp [runRelax_nil, init, hne] at hv
    | append_singleton τ e ih =>
      intro v hv
      rw [runRelax_append_singleton] at hv
      rcases eq_or_ne v e.dst with rfl | hne
      · rw [relax_apply_self] at hv
        rcases min_cases (runRelax s (pathWeight p) τ e.dst)
            (runRelax s (pathWeight p) τ e.src + (pathWeight p e : WithTop ℝ)) with
            ⟨hmin, _⟩ | ⟨hmin, _⟩
        · obtain ⟨r₁, r₂, hEq, hsub⟩ := ih e.dst (by simpa [hmin] using hv)
          exact ⟨r₁, r₂, hEq, hsub.trans (List.sublist_append_left _ _)⟩
        · rw [hmin] at hv
          cases hu : runRelax s (pathWeight p) τ e.src with
          | top => simp [hu] at hv
          | coe a =>
            have ha0 : 0 ≤ a := by
              obtain ⟨q, hq⟩ := exists_walk_of_runRelax_eq τ hu
              rw [← hq]; exact q.weight_nonneg_of_nonneg (pathWeight_nonneg p)
            have he0 : 0 ≤ pathWeight p e := pathWeight_nonneg p e
            have hsum : a + pathWeight p e = 0 := by
              rw [hu, ← WithTop.coe_add] at hv
              exact WithTop.coe_eq_zero.1 hv
            have ha : a = 0 := by linarith
            have hew : pathWeight p e = 0 := by linarith
            have hemem : e ∈ p.edges := by
              unfold pathWeight at hew
              split_ifs at hew with hm
              · exact hm
              · norm_num at hew
            obtain ⟨r₁, r₂, hEq, hsub⟩ := ih e.src (by rw [hu, ha, WithTop.coe_zero])
            obtain ⟨r₂', rfl⟩ := dirWalk_edge_unique_of_nodup p hnd e r₁ r₂ hemem hEq
            refine ⟨r₁.snoc e.adj, r₂', ?_, ?_⟩
            · rw [hEq, DirWalk.snoc_append]
            · rw [DirWalk.edges_snoc]
              exact hsub.append (List.Sublist.refl [e])
      · rw [relax_apply_ne _ _ hne] at hv
        obtain ⟨r₁, r₂, hEq, hsub⟩ := ih v hv
        exact ⟨r₁, r₂, hEq, hsub.trans (List.sublist_append_left _ _)⟩
  obtain ⟨r₁, r₂, hEq, hsub⟩ := hprefix σ t hcorr
  have hr2 : r₂ = .nil := by
    cases r₂ with
    | nil => rfl
    | cons h r₂' =>
      exfalso
      have hnd_app : (r₁.append (.cons h r₂')).support.Nodup := hEq ▸ hnd
      have hsplit_nd : ∀ {a c d : V} (q₁ : DirWalk G a c) (q₂ : DirWalk G c d),
          (q₁.append q₂).support.Nodup → q₂.support.Nodup := by
        intro a c d q₁ q₂
        induction q₁ with
        | nil => rw [DirWalk.nil_append]; exact id
        | cons _ _ ihq =>
          intro hndq
          rw [DirWalk.cons_append, DirWalk.support_cons, List.nodup_cons] at hndq
          exact ihq q₂ hndq.2
      have hnd2 := hsplit_nd r₁ (.cons h r₂') hnd_app
      rw [DirWalk.support_cons, List.nodup_cons] at hnd2
      exact hnd2.1 r₂'.end_mem_support
  subst hr2
  rw [DirWalk.append_nil] at hEq
  subst hEq
  exact hsub

/-- Every walk `p` starting at `s` has shortest-path distance `0` to its endpoint `t` under
`pathWeight p`. -/
theorem shortestDist_pathWeight_eq_zero {V : Type*} [Finite V] [DecidableEq V]
    {G : Digraph V} {s t : V} (p : DirWalk G s t) :
    shortestDist G s (pathWeight p) t = 0 := by
  apply le_antisymm
  · have hp0 : p.weight (pathWeight p) = 0 := by
      suffices ∀ {a b : V} (q : DirWalk G a b), (∀ e ∈ q.edges, e ∈ p.edges) →
          q.weight (pathWeight p) = 0 from this p (fun _ h ↦ h)
      intro a b q
      induction q with
      | nil => intros; simp
      | cons h₁ q₁ ih =>
        intro h
        rw [DirWalk.weight_cons, pathWeight]
        have hm : ⟨_, _, h₁⟩ ∈ p.edges := h _ (by rw [DirWalk.edges_cons]; exact List.mem_cons_self)
        rw [ite_eq_left hm, zero_add]
        exact ih fun e he ↦ h e (by rw [DirWalk.edges_cons]; exact List.mem_cons_of_mem _ he)
    simpa [hp0] using shortestDist_le_walkWeight (pathWeight_noNegCycle p) p
  · exact shortestDist_nonneg_of_nonneg (pathWeight_nonneg p) t

/-- Corollary: if `σ` is correct on `pathWeight p` (for a simple walk `p` from `s`), then
`p.edges` is a subsequence (`List.Sublist`) of `σ`. -/
theorem edges_sublist_of_isCorrect_pathWeight {V : Type*} [Finite V] [DecidableEq V]
    {G : Digraph V} {s t : V} (p : DirWalk G s t) (hnd : p.support.Nodup)
    (σ : List (DirEdge G)) (hcorr : IsCorrect G s (pathWeight p) σ) :
    List.Sublist p.edges σ := by
  apply edges_sublist_of_runRelax_pathWeight_eq_zero p hnd σ
  rw [hcorr.apply t, shortestDist_pathWeight_eq_zero p]

/-! ### Greedy Subsequence Hitting Times and Injective Offset Sums -/

/-- The 1-based prefix length up to (and including) the first occurrence of `a` in `σ` strictly
after prefix length `start` (within `σ.drop start`). Returns `σ.length + 1` if `a` does not
appear in `σ.drop start`. -/
def firstPosAfter {α : Type*} [DecidableEq α] (σ : List α) (start : ℕ) (a : α) : ℕ :=
  let idx := (σ.drop start).findIdx (· == a)
  if idx < (σ.drop start).length then start + idx + 1 else σ.length + 1

/-- If `a ∈ σ.drop start`, then `firstPosAfter σ start a` lies in `(start, σ.length]` and
`σ[firstPosAfter σ start a - 1] = a`. -/
theorem firstPosAfter_spec {α : Type*} [DecidableEq α] {σ : List α} {start : ℕ} {a : α}
    (ha : a ∈ σ.drop start) :
    start < firstPosAfter σ start a ∧
    firstPosAfter σ start a ≤ σ.length ∧
    ∃ hlt : firstPosAfter σ start a - 1 < σ.length, σ[firstPosAfter σ start a - 1] = a := by
  have hex : ∃ x ∈ σ.drop start, (x == a) = true := ⟨a, ha, by simp⟩
  have hlt_drop : (σ.drop start).findIdx (· == a) < (σ.drop start).length :=
    List.findIdx_lt_length.2 hex
  have hpos : firstPosAfter σ start a = start + (σ.drop start).findIdx (· == a) + 1 := by
    unfold firstPosAfter
    exact ite_eq_left hlt_drop
  rw [hpos]
  have hlen : (σ.drop start).length = σ.length - start := List.length_drop
  have hstart_le : start ≤ σ.length := by
    by_contra h
    have : σ.drop start = [] := List.drop_eq_nil_of_le (by omega)
    rw [this] at ha
    simp at ha
  have hlt_main : start + (σ.drop start).findIdx (· == a) < σ.length := by omega
  refine ⟨by omega, by omega, ⟨by omega, ?_⟩⟩
  have hget := List.findIdx_getElem (xs := σ.drop start) (p := (· == a)) (w := hlt_drop)
  simp only [beq_iff_eq] at hget
  simpa [Nat.add_sub_cancel, List.getElem_drop] using hget

/-- Helper: `findIdx` is bounded by any index where the predicate holds. -/
private theorem findIdx_le_of_getElem {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length), p l[k] = true → l.findIdx p ≤ k
  | [], _, hk, _ => by simp at hk
  | x :: xs, k, hk, hpx => by
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hpx
      simp [List.findIdx_cons, hpx]
    | succ k =>
      simp only [List.getElem_cons_succ] at hpx
      simp only [List.findIdx_cons]
      cases h : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := findIdx_le_of_getElem p xs k (by simpa using hk) hpx
        omega
      · simp

/-- Minimality of `firstPosAfter`: if `a` occurs at 0-based index `j` with `start ≤ j < σ.length`,
then `firstPosAfter σ start a ≤ j + 1`. -/
theorem firstPosAfter_le_of_getElem {α : Type*} [DecidableEq α] {σ : List α} {start j : ℕ}
    {a : α} (hsj : start ≤ j) (hj : j < σ.length) (hget : σ[j] = a) :
    firstPosAfter σ start a ≤ j + 1 := by
  have hj' : j - start < (σ.drop start).length := by simp; omega
  have hget' : ((σ.drop start)[j - start] == a) = true := by
    simp [List.getElem_drop, Nat.add_sub_of_le hsj, hget]
  have hfind : (σ.drop start).findIdx (· == a) ≤ j - start :=
    findIdx_le_of_getElem (· == a) (σ.drop start) (j - start) hj' hget'
  have hlt : (σ.drop start).findIdx (· == a) < (σ.drop start).length := lt_of_le_of_lt hfind hj'
  have hpos : firstPosAfter σ start a = start + (σ.drop start).findIdx (· == a) + 1 := by
    unfold firstPosAfter
    exact ite_eq_left hlt
  rw [hpos]
  omega

/-- The map `a ↦ firstPosAfter σ start a - start` is injective on elements appearing in
`σ.drop start`. -/
theorem firstPosAfter_sub_injOn {α : Type*} [DecidableEq α] (σ : List α) (start : ℕ) :
    Set.InjOn (fun a ↦ firstPosAfter σ start a - start) { a | a ∈ σ.drop start } := by
  intro a ha b hb heq
  obtain ⟨hsa, _, hlta, hgeta⟩ := firstPosAfter_spec ha
  obtain ⟨hsb, _, hltb, hgetb⟩ := firstPosAfter_spec hb
  dsimp only at heq
  have hp : firstPosAfter σ start a = firstPosAfter σ start b := by omega
  have hidx : firstPosAfter σ start a - 1 = firstPosAfter σ start b - 1 := by omega
  rw [← hgeta, ← hgetb]
  simp only [hidx]

/-- The greedy subsequence hitting time of `target` in `σ` starting after prefix `start`:
folds `firstPosAfter` left-to-right over `target`. -/
def hitTimeFrom {α : Type*} [DecidableEq α] (σ : List α) (start : ℕ) : List α → ℕ
  | [] => start
  | a :: rest => hitTimeFrom σ (firstPosAfter σ start a) rest

/-- The greedy subsequence hitting time of `target` in `σ` starting from `0`. -/
def hitTime {α : Type*} [DecidableEq α] (σ : List α) (target : List α) : ℕ :=
  hitTimeFrom σ 0 target

/-- `hitTime` unfolds to `hitTimeFrom` starting at `0`. -/
theorem hitTime_eq_hitTimeFrom {α : Type*} [DecidableEq α] (σ : List α) (target : List α) :
    hitTime σ target = hitTimeFrom σ 0 target := by rfl

/-- `hitTime` on `[]` is `0`. -/
@[simp]
theorem hitTime_nil {α : Type*} [DecidableEq α] (σ : List α) : hitTime σ [] = 0 := by rfl

/-- `hitTimeFrom` on `[]` is `start`. -/
@[simp]
theorem hitTimeFrom_nil {α : Type*} [DecidableEq α] (σ : List α) (start : ℕ) :
    hitTimeFrom σ start [] = start := by
  rfl

/-- `hitTimeFrom` on `a :: rest`. -/
@[simp]
theorem hitTimeFrom_cons {α : Type*} [DecidableEq α] (σ : List α) (start : ℕ) (a : α)
    (rest : List α) :
    hitTimeFrom σ start (a :: rest) = hitTimeFrom σ (firstPosAfter σ start a) rest := by
  rfl

/-- `hitTimeFrom` decomposes across list concatenation. -/
theorem hitTimeFrom_append {α : Type*} [DecidableEq α] (σ : List α) (start : ℕ)
    (t₁ t₂ : List α) :
    hitTimeFrom σ start (t₁ ++ t₂) = hitTimeFrom σ (hitTimeFrom σ start t₁) t₂ := by
  induction t₁ generalizing start with
  | nil => rfl
  | cons a t₁ ih => exact ih (firstPosAfter σ start a)

/-- `hitTime` decomposes across list concatenation. -/
theorem hitTime_append {α : Type*} [DecidableEq α] (σ : List α) (t₁ t₂ : List α) :
    hitTime σ (t₁ ++ t₂) = hitTimeFrom σ (hitTime σ t₁) t₂ :=
  hitTimeFrom_append σ 0 t₁ t₂

/-- Helper: splitting a sublist starting with `a :: rest` at the index of `a`. -/
private theorem exists_getElem_of_sublist_cons {α : Type*} {a : α} {rest : List α} :
    ∀ (l : List α), List.Sublist (a :: rest) l →
      ∃ k : ℕ, ∃ hk : k < l.length, l[k] = a ∧ List.Sublist rest (l.drop (k + 1)) := by
  intro l hl
  induction l with
  | nil => cases hl
  | cons x xs ihl =>
    cases hl with
    | cons _ h' =>
      obtain ⟨k, hk, hget, hrest⟩ := ihl h'
      exact ⟨k + 1, by simpa using hk, by simpa using hget, by simpa using hrest⟩
    | cons_cons _ h' =>
      exact ⟨0, by simp, rfl, by simpa using h'⟩

/-- `hitTimeFrom` is bounded by `r` whenever `target` is a sublist of `(σ.take r).drop start`. -/
theorem hitTimeFrom_le_of_sublist_take {α : Type*} [DecidableEq α] {σ : List α} :
    ∀ {target : List α} {start r : ℕ},
      start ≤ r → r ≤ σ.length → List.Sublist target ((σ.take r).drop start) →
      hitTimeFrom σ start target ≤ r := by
  intro target
  induction target with
  | nil => intro start r hsr _ _; exact hsr
  | cons a rest ih =>
    intro start r hsr hr hsub
    obtain ⟨k, hk, hget, hrest⟩ := exists_getElem_of_sublist_cons ((σ.take r).drop start) hsub
    have hlen : ((σ.take r).drop start).length = r - start := by
      rw [List.length_drop, List.length_take_of_le hr]
    have hkr : start + k < r := by omega
    have hget' : σ[start + k]'(lt_of_lt_of_le hkr hr) = a := by
      simpa [List.getElem_drop, List.getElem_take] using hget
    have hrest' : List.Sublist rest ((σ.take r).drop (start + k + 1)) := by
      simpa [List.drop_drop, Nat.add_assoc] using hrest
    have hpos_le : firstPosAfter σ start a ≤ start + k + 1 :=
      firstPosAfter_le_of_getElem (by omega) (lt_of_lt_of_le hkr hr) hget'
    have hdrop_sub : List.Sublist ((σ.take r).drop (start + k + 1))
        ((σ.take r).drop (firstPosAfter σ start a)) := by
      have heq : (σ.take r).drop (start + k + 1) =
          ((σ.take r).drop (firstPosAfter σ start a)).drop
            (start + k + 1 - firstPosAfter σ start a) := by
        rw [List.drop_drop, Nat.add_sub_of_le hpos_le]
      rw [heq]
      exact List.drop_sublist _ _
    exact ih (by omega) hr (hrest'.trans hdrop_sub)

/-- If `List.Sublist target (σ.take r)` with `r ≤ σ.length`, then `hitTime σ target ≤ r`. -/
theorem hitTime_le_of_sublist_take {α : Type*} [DecidableEq α] {σ target : List α} {r : ℕ}
    (hr : r ≤ σ.length) (hsub : List.Sublist target (σ.take r)) :
    hitTime σ target ≤ r :=
  hitTimeFrom_le_of_sublist_take (Nat.zero_le r) hr (by simpa using hsub)

/-- If `List.Sublist target σ`, then `hitTime σ target ≤ σ.length`. -/
theorem hitTime_le_length_of_sublist {α : Type*} [DecidableEq α] {σ target : List α}
    (hsub : List.Sublist target σ) : hitTime σ target ≤ σ.length :=
  hitTime_le_of_sublist_take le_rfl (by simpa using hsub)

/-- If `List.Sublist (t₁ ++ [a]) σ`, then `a ∈ σ.drop (hitTime σ t₁)`. -/
theorem mem_drop_hitTime_of_sublist_append_singleton {α : Type*} [DecidableEq α]
    {σ t₁ : List α} {a : α} (hsub : List.Sublist (t₁ ++ [a]) σ) :
    a ∈ σ.drop (hitTime σ t₁) := by
  have hle : hitTime σ (t₁ ++ [a]) ≤ σ.length := hitTime_le_length_of_sublist hsub
  rw [hitTime, hitTimeFrom_append, hitTimeFrom_cons, hitTimeFrom_nil] at hle
  by_contra hnot
  have hfind : ¬ (σ.drop (hitTimeFrom σ 0 t₁)).findIdx (· == a) <
      (σ.drop (hitTimeFrom σ 0 t₁)).length := by
    rw [List.findIdx_lt_length]
    rintro ⟨x, hx, hxa⟩
    simp only [beq_iff_eq] at hxa
    exact hnot (hxa ▸ hx)
  unfold firstPosAfter at hle
  rw [ite_eq_right hfind] at hle
  omega

/-- If `List.Sublist (t₁ ++ t₂) (σ.drop start)`, then
`List.Sublist t₂ (σ.drop (hitTimeFrom σ start t₁))`. -/
theorem sublist_drop_hitTime_of_sublist_append {α : Type*} [DecidableEq α] {σ : List α} :
    ∀ {t₁ t₂ : List α} {start : ℕ},
      start ≤ σ.length → List.Sublist (t₁ ++ t₂) (σ.drop start) →
      List.Sublist t₂ (σ.drop (hitTimeFrom σ start t₁)) := by
  intro t₁
  induction t₁ with
  | nil => intro t₂ start _ h; simpa using h
  | cons a t₁ ih =>
    intro t₂ start hs hsub
    obtain ⟨k, hk, hget, hrest⟩ := exists_getElem_of_sublist_cons (σ.drop start) hsub
    have hlen : (σ.drop start).length = σ.length - start := List.length_drop
    have hsk : start + k < σ.length := by omega
    have hget' : σ[start + k] = a := by simpa [List.getElem_drop] using hget
    have hpos_le : firstPosAfter σ start a ≤ start + k + 1 :=
      firstPosAfter_le_of_getElem (by omega) hsk hget'
    have hdrop_sub : List.Sublist ((σ.drop start).drop (k + 1))
        (σ.drop (firstPosAfter σ start a)) := by
      rw [List.drop_drop]
      have heq : σ.drop (start + (k + 1)) =
          (σ.drop (firstPosAfter σ start a)).drop (start + k + 1 - firstPosAfter σ start a) := by
        rw [List.drop_drop]; congr 1; omega
      rw [heq]
      exact List.drop_sublist _ _
    exact ih (by omega) (hrest.trans hdrop_sub)

/-- Whenever `List.Sublist target (σ.drop start)`, `hitTimeFrom σ start target` is at least
`start`. -/
theorem start_le_hitTimeFrom_of_sublist {α : Type*} [DecidableEq α] {σ : List α} :
    ∀ {target : List α} {start : ℕ},
      start ≤ σ.length → List.Sublist target (σ.drop start) →
      start ≤ hitTimeFrom σ start target := by
  intro target
  induction target with
  | nil => intro start _ _; exact le_rfl
  | cons a rest ih =>
    intro start hs hsub
    have ha : a ∈ σ.drop start := hsub.subset List.mem_cons_self
    obtain ⟨hsa, hle, _⟩ := firstPosAfter_spec ha
    have hrest : List.Sublist rest (σ.drop (firstPosAfter σ start a)) := by
      have := sublist_drop_hitTime_of_sublist_append (t₁ := [a]) (t₂ := rest) hs hsub
      simpa using this
    exact (le_of_lt hsa).trans (ih hle hrest)

/-- **Injective Offset-Sum Lemma**: if `f : ι → ℕ` is injective on a finite set `S` and
satisfies `1 ≤ f x` for all `x ∈ S`, then `|S| * (|S| + 1) ≤ 2 * ∑ x ∈ S, f x`. -/
theorem card_mul_add_one_le_two_mul_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hinj : Set.InjOn f S) (hpos : ∀ x ∈ S, 1 ≤ f x) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, f x := by
  classical
  have himg : ∀ (k : ℕ) (T : Finset ℕ), T.card = k → (∀ n ∈ T, 1 ≤ n) →
      T.card * (T.card + 1) ≤ 2 * ∑ n ∈ T, n := by
    intro k
    induction k with
    | zero =>
      intro T hcard _
      rw [hcard]; simp
    | succ k ih =>
      intro T hcard hTpos
      have hne : T.Nonempty := Finset.card_pos.1 (by omega)
      let m := T.max' hne
      have hm_mem : m ∈ T := Finset.max'_mem T hne
      have hsub : T ⊆ Finset.Icc 1 m := by
        intro x hx
        exact Finset.mem_Icc.2 ⟨hTpos x hx, Finset.le_max' T x hx⟩
      have hcard_le : T.card ≤ m := by
        have := Finset.card_le_card hsub
        simpa using this
      have herase_card : (T.erase m).card = k := by
        rw [Finset.card_erase_of_mem hm_mem, hcard]; simp
      have hih := ih (T.erase m) herase_card (fun x hx ↦ hTpos x (Finset.mem_of_mem_erase hx))
      have hsum : ∑ n ∈ T, n = ∑ n ∈ T.erase m, n + m := by
        rw [Finset.sum_erase_add _ _ hm_mem]
      rw [hsum, hcard]
      rw [herase_card] at hih
      nlinarith
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
  have hsum : ∑ n ∈ S.image f, n = ∑ x ∈ S, f x :=
    Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h)
  rw [← hcard, ← hsum]
  refine himg (S.image f).card (S.image f) rfl fun n hn ↦ ?_
  rcases Finset.mem_image.1 hn with ⟨x, hx, rfl⟩
  exact hpos x hx

end Papers.arxiv_2305_09230
