/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "New Sampling Lower Bounds
   via the Separator", lipics-ccc-2023-26, DOI: https://doi.org/10.4230/LIPIcs.CCC.2023.26.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2023_26.Defs
public import Papers.lipics_ccc_2023_26.EntropyAndComets
public import Papers.lipics_ccc_2023_26.FixedSet

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Cell-Probe Sampling Separator

This module formalizes Section 3 of Emanuele Viola's CCC 2023 paper "New Sampling Lower Bounds
via the Separator", strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- Probe sets (`dtreeProbedCoords`, `treesIntersect`) and hardwiring simplification
  (`constCoords`, `dtreeSimplify`, `FiniteForest.simplify`, `forestTotalCost`);
- Sequential tree composition (`dtreeSeq`) and probe-intersection detection
  (`dtreeIntersectTest`), together with product-distribution factorization up to probe
  collisions (`prob_dtreeSeq_eq_prod_sub_intersect`);
- Almost pairwise independence from low collision probability and depth-`2q` indistinguishability
  (`lemma_18`).
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF

/-! ### 1. Probe Sets and Tree Simplification -/

/-- The finset of coordinates probed by decision tree `t` on input `x`. -/
def dtreeProbedCoords {s w : ℕ} {Out : Type*} :
    DTree (Fin s) (Word w) Out → (Fin s → Word w) → Finset (Fin s)
  | .leaf _, _ => ∅
  | .node addr k, x => insert addr (dtreeProbedCoords (k (x addr)) x)

@[simp]
theorem dtreeProbedCoords_leaf {s w : ℕ} {Out : Type*} (o : Out) (x : Fin s → Word w) :
    dtreeProbedCoords (.leaf o : DTree (Fin s) (Word w) Out) x = ∅ := by
  simp [dtreeProbedCoords]

@[simp]
theorem dtreeProbedCoords_node {s w : ℕ} {Out : Type*} (addr : Fin s)
    (k : Word w → DTree (Fin s) (Word w) Out) (x : Fin s → Word w) :
    dtreeProbedCoords (.node addr k) x = insert addr (dtreeProbedCoords (k (x addr)) x) := by
  simp [dtreeProbedCoords]

theorem card_dtreeProbedCoords_le_cost {s w : ℕ} {Out : Type*}
    (t : DTree (Fin s) (Word w) Out) (x : Fin s → Word w) :
    (dtreeProbedCoords t x).card ≤ t.cost x := by
  induction t with
  | leaf o => simp
  | node addr k ih =>
    simp only [dtreeProbedCoords_node, DTree.cost_node]
    exact (Finset.card_insert_le addr _).trans (by have := ih (x addr); omega)

theorem card_dtreeProbedCoords_le_depth {s w : ℕ} {Out : Type*}
    (t : DTree (Fin s) (Word w) Out) (x : Fin s → Word w) :
    (dtreeProbedCoords t x).card ≤ t.depth :=
  (card_dtreeProbedCoords_le_cost t x).trans (t.cost_le_depth x)

/-- Boolean indicator for whether `t₁` and `t₂` probe at least one common coordinate on `x`. -/
def treesIntersect {s w : ℕ} {Out₁ Out₂ : Type*}
    (t₁ : DTree (Fin s) (Word w) Out₁) (t₂ : DTree (Fin s) (Word w) Out₂)
    (x : Fin s → Word w) : Bool :=
  decide (¬ Disjoint (dtreeProbedCoords t₁ x) (dtreeProbedCoords t₂ x))

theorem treesIntersect_eq_true_iff {s w : ℕ} {Out₁ Out₂ : Type*}
    (t₁ : DTree (Fin s) (Word w) Out₁) (t₂ : DTree (Fin s) (Word w) Out₂)
    (x : Fin s → Word w) :
    treesIntersect t₁ t₂ x = true ↔
      ¬ Disjoint (dtreeProbedCoords t₁ x) (dtreeProbedCoords t₂ x) := by
  simp [treesIntersect]

theorem treesIntersect_comm {s w : ℕ} {Out₁ Out₂ : Type*}
    (t₁ : DTree (Fin s) (Word w) Out₁) (t₂ : DTree (Fin s) (Word w) Out₂)
    (x : Fin s → Word w) :
    treesIntersect t₁ t₂ x = treesIntersect t₂ t₁ x := by
  simp [treesIntersect, disjoint_comm]

/-- Coordinates taking a constant value across every input in `B`. -/
noncomputable def constCoords {s w : ℕ} (B : Finset (Fin s → Word w)) : Finset (Fin s) := by
  classical
  exact Finset.univ.filter fun addr : Fin s => ∃ v : Word w, ∀ x ∈ B, x addr = v

theorem mem_constCoords {s w : ℕ} {B : Finset (Fin s → Word w)} {addr : Fin s} :
    addr ∈ constCoords B ↔ ∃ v : Word w, ∀ x ∈ B, x addr = v := by
  classical
  simp [constCoords]

/-- Simplify decision tree `t` with respect to subset `B` by hardwiring any coordinate that is
constant across `B`. -/
noncomputable def dtreeSimplify {s w : ℕ} {Out : Type*} (B : Finset (Fin s → Word w)) :
    DTree (Fin s) (Word w) Out → DTree (Fin s) (Word w) Out
  | .leaf o => .leaf o
  | .node addr k => by
    classical
    exact if h : ∃ v : Word w, ∀ x ∈ B, x addr = v then
      dtreeSimplify B (k (Classical.choose h))
    else
      .node addr fun a => dtreeSimplify B (k a)

@[simp]
theorem dtreeSimplify_leaf {s w : ℕ} {Out : Type*} (B : Finset (Fin s → Word w)) (o : Out) :
    dtreeSimplify B (.leaf o : DTree (Fin s) (Word w) Out) = .leaf o := by
  simp [dtreeSimplify]

theorem dtreeSimplify_eval_of_mem {s w : ℕ} {Out : Type*} (B : Finset (Fin s → Word w))
    (t : DTree (Fin s) (Word w) Out) {x : Fin s → Word w} (hx : x ∈ B) :
    (dtreeSimplify B t).eval x = t.eval x := by
  induction t with
  | leaf o => simp
  | node addr k ih =>
    unfold dtreeSimplify
    classical
    split_ifs with h
    · rw [ih (Classical.choose h), DTree.eval_node, Classical.choose_spec h x hx]
    · simp only [DTree.eval_node]; exact ih (x addr)

theorem dtreeSimplify_depth_le {s w : ℕ} {Out : Type*} (B : Finset (Fin s → Word w))
    (t : DTree (Fin s) (Word w) Out) :
    (dtreeSimplify B t).depth ≤ t.depth := by
  induction t with
  | leaf o => simp
  | node addr k ih =>
    unfold dtreeSimplify
    classical
    split_ifs with h
    · have h1 := ih (Classical.choose h)
      have h2 := Finset.le_sup (f := fun a => (k a).depth) (Finset.mem_univ (Classical.choose h))
      rw [DTree.depth_node]; omega
    · rw [DTree.depth_node, DTree.depth_node]
      exact Nat.add_le_add_left (Finset.sup_le fun a _ =>
        (ih a).trans (Finset.le_sup (f := fun b => (k b).depth) (Finset.mem_univ a))) 1

/-- Passing from `B` to a subset `B' ⊆ B` drops the query cost of `dtreeSimplify · t` on any
`x ∈ B'` by at least the number of coordinates probed by `dtreeSimplify B t` on `x` that become
constant on `B'`. -/
theorem cost_dtreeSimplify_add_inter_le {s w : ℕ} {Out : Type*}
    {B' B : Finset (Fin s → Word w)} (hsub : B' ⊆ B) (t : DTree (Fin s) (Word w) Out)
    {x : Fin s → Word w} (hx : x ∈ B') :
    (dtreeSimplify B' t).cost x +
        (dtreeProbedCoords (dtreeSimplify B t) x ∩ constCoords B').card ≤
      (dtreeSimplify B t).cost x := by
  induction t with
  | leaf o => simp
  | node addr k ih =>
    unfold dtreeSimplify; classical
    by_cases hB : ∃ v : Word w, ∀ y ∈ B, y addr = v
    · have hB' : ∃ v : Word w, ∀ y ∈ B', y addr = v :=
        let ⟨v, hv⟩ := hB; ⟨v, fun y hy => hv y (hsub hy)⟩
      simp only [hB, hB', ↓reduceDIte]
      rw [(Classical.choose_spec hB x (hsub hx)).symm, (Classical.choose_spec hB' x hx).symm]
      exact ih (x addr)
    · simp only [hB, ↓reduceDIte, DTree.cost_node, dtreeProbedCoords_node]
      by_cases hB' : ∃ v : Word w, ∀ y ∈ B', y addr = v
      · simp only [hB', ↓reduceDIte]
        rw [(Classical.choose_spec hB' x hx).symm]
        have haddr_mem : addr ∈ constCoords B' := mem_constCoords.mpr hB'
        have hinter : insert addr (dtreeProbedCoords (dtreeSimplify B (k (x addr))) x) ∩
            constCoords B' =
            insert addr (dtreeProbedCoords (dtreeSimplify B (k (x addr))) x ∩ constCoords B') := by
          ext c; simp only [Finset.mem_inter, Finset.mem_insert]; aesop
        have hcard := Finset.card_insert_le addr
          (dtreeProbedCoords (dtreeSimplify B (k (x addr))) x ∩ constCoords B')
        have hih := ih (x addr)
        rw [hinter]; omega
      · simp only [hB', ↓reduceDIte, DTree.cost_node]
        have haddr_not : addr ∉ constCoords B' := by rwa [mem_constCoords]
        have hinter : insert addr (dtreeProbedCoords (dtreeSimplify B (k (x addr))) x) ∩
            constCoords B' =
            dtreeProbedCoords (dtreeSimplify B (k (x addr))) x ∩ constCoords B' := by
          ext c; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun h => haddr_not (h ▸ h2)), h2⟩,
            fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        rw [hinter]; have hih := ih (x addr); omega

theorem cost_dtreeSimplify_mono {s w : ℕ} {Out : Type*}
    {B' B : Finset (Fin s → Word w)} (hsub : B' ⊆ B) (t : DTree (Fin s) (Word w) Out)
    {x : Fin s → Word w} (hx : x ∈ B') :
    (dtreeSimplify B' t).cost x ≤ (dtreeSimplify B t).cost x := by
  have := cost_dtreeSimplify_add_inter_le hsub t hx; omega

/-- Simplify every tree of a finite forest with respect to a subset `B`. -/
@[expose]
noncomputable def FiniteForest.simplify {m s w : ℕ} {Out : Type*} {q : ℕ}
    (f : FiniteForest m s w Out q) (B : Finset (Fin s → Word w)) :
    FiniteForest m s w Out q where
  trees i := dtreeSimplify B (f.trees i)
  depth_le i := (dtreeSimplify_depth_le B (f.trees i)).trans (f.depth_le i)

theorem FiniteForest.simplify_eval_of_mem {m s w : ℕ} {Out : Type*} {q : ℕ}
    (f : FiniteForest m s w Out q) (B : Finset (Fin s → Word w))
    {x : Fin s → Word w} (hx : x ∈ B) :
    (f.simplify B).eval x = f.eval x :=
  funext fun i => dtreeSimplify_eval_of_mem B (f.trees i) hx

/-- Total number of probes made by all trees in `f` simplified with respect to `B` on input `x`,
denoted `G(x, B)` in Section 3.2. -/
@[expose]
noncomputable def forestTotalCost {m s w : ℕ} {Out : Type*} {q : ℕ}
    (f : FiniteForest m s w Out q) (B : Finset (Fin s → Word w))
    (x : Fin s → Word w) : ℕ :=
  ∑ i : Fin m, (dtreeSimplify B (f.trees i)).cost x

theorem forestTotalCost_le_mul {m s w : ℕ} {Out : Type*} {q : ℕ}
    (f : FiniteForest m s w Out q) (B : Finset (Fin s → Word w)) (x : Fin s → Word w) :
    forestTotalCost f B x ≤ m * q :=
  (Finset.sum_le_sum fun i _ => ((dtreeSimplify B (f.trees i)).cost_le_depth x).trans
    ((dtreeSimplify_depth_le B (f.trees i)).trans (f.depth_le i))).trans_eq (by simp)

theorem forestTotalCost_mono {m s w : ℕ} {Out : Type*} {q : ℕ}
    (f : FiniteForest m s w Out q) {B' B : Finset (Fin s → Word w)} (hsub : B' ⊆ B)
    {x : Fin s → Word w} (hx : x ∈ B') :
    forestTotalCost f B' x ≤ forestTotalCost f B x :=
  Finset.sum_le_sum fun i _ => cost_dtreeSimplify_mono hsub (f.trees i) hx

/-- Fixed-length (`q`-word) vector of answers observed along the execution path of `t` on `x`,
padded with all-`false` words after reaching a leaf. -/
def dtreeAnswerVec {s w : ℕ} {Out : Type*} :
    (q : ℕ) → DTree (Fin s) (Word w) Out → (Fin s → Word w) → Fin q → Word w
  | 0, _, _ => fun i => i.elim0
  | _ + 1, .leaf _, _ => fun _ _ => false
  | q + 1, .node addr k, x => Fin.cons (x addr) (dtreeAnswerVec q (k (x addr)) x)

theorem dtreeAnswerVec_eq_imp_probed {s w : ℕ} {Out : Type*} :
    ∀ {q : ℕ} (t : DTree (Fin s) (Word w) Out), t.depth ≤ q →
      ∀ {x y : Fin s → Word w}, dtreeAnswerVec q t x = dtreeAnswerVec q t y →
        dtreeProbedCoords t x = dtreeProbedCoords t y ∧
          ∀ c ∈ dtreeProbedCoords t x, x c = y c
  | _, .leaf _, _, _, _, _ => ⟨rfl, fun _ hc => by simp at hc⟩
  | 0, .node _ _, hdepth, _, _, _ => by simp [DTree.depth_node] at hdepth
  | q + 1, .node addr k, hdepth, x, y, heq => by
      have h0 : x addr = y addr := by simpa [dtreeAnswerVec] using congrFun heq 0
      have htail : dtreeAnswerVec q (k (x addr)) x = dtreeAnswerVec q (k (y addr)) y :=
        funext fun i => by simpa [dtreeAnswerVec] using congrFun heq i.succ
      rw [h0] at htail
      have ⟨hprobed, hvals⟩ := dtreeAnswerVec_eq_imp_probed (k (y addr))
        (DTree.depth_subtree_le_of_depth_node_le hdepth (y addr)) htail
      refine ⟨by simp only [dtreeProbedCoords_node, h0, hprobed], fun c hc => ?_⟩
      simp only [dtreeProbedCoords_node, Finset.mem_insert, h0] at hc
      exact hc.elim (fun h => h ▸ h0) (hvals c)

/-! ### 2. Sequential Tree Composition, Intersection Detector, and Lemma 18 -/

/-- Sequentially compose `t₁` followed by `t₂`, returning the pair of outputs. -/
def dtreeSeq {I A O₁ O₂ : Type*} :
    DTree I A O₁ → DTree I A O₂ → DTree I A (O₁ × O₂)
  | .leaf o₁, t₂ => t₂.relabel id id (o₁, ·)
  | .node addr k, t₂ => .node addr fun a => dtreeSeq (k a) t₂

theorem dtreeSeq_eval {I A O₁ O₂ : Type*} (t₁ : DTree I A O₁) (t₂ : DTree I A O₂)
    (x : I → A) :
    (dtreeSeq t₁ t₂).eval x = (t₁.eval x, t₂.eval x) := by
  induction t₁ with
  | leaf o₁ => simp [dtreeSeq, DTree.eval_relabel]
  | node addr k ih => simp [dtreeSeq, ih]

theorem dtreeSeq_depth_le {I A O₁ O₂ : Type*} [Fintype A]
    (t₁ : DTree I A O₁) (t₂ : DTree I A O₂) :
    (dtreeSeq t₁ t₂).depth ≤ t₁.depth + t₂.depth := by
  induction t₁ with
  | leaf o₁ => simpa [dtreeSeq] using DTree.depth_relabel_le id id (o₁, ·) t₂
  | node addr k ih =>
    simp only [dtreeSeq, DTree.depth_node]
    have hsup : (Finset.univ.sup fun a => (dtreeSeq (k a) t₂).depth) ≤
        (Finset.univ.sup fun a => (k a).depth) + t₂.depth :=
      Finset.sup_le fun a _ => (ih a).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun b => (k b).depth) (Finset.mem_univ a)) _)
    omega

/-- Decision tree returning `true` iff `t₂` probes at least one coordinate in `S`. -/
def dtreeHitsSet {s w : ℕ} {Out : Type*} (S : Finset (Fin s)) :
    DTree (Fin s) (Word w) Out → DTree (Fin s) (Word w) Bool
  | .leaf _ => .leaf false
  | .node addr k =>
    if addr ∈ S then .leaf true
    else .node addr fun a => dtreeHitsSet S (k a)

private theorem dtreeHitsSet_eval {s w : ℕ} {Out : Type*} (S : Finset (Fin s))
    (t₂ : DTree (Fin s) (Word w) Out) (x : Fin s → Word w) :
    (dtreeHitsSet S t₂).eval x = decide (¬ Disjoint S (dtreeProbedCoords t₂ x)) := by
  induction t₂ with
  | leaf o => simp [dtreeHitsSet]
  | node addr k ih =>
    simp only [dtreeHitsSet, dtreeProbedCoords_node]
    split_ifs with haddr
    · have hnd : ¬ Disjoint S (insert addr (dtreeProbedCoords (k (x addr)) x)) :=
        fun hdisj => Finset.disjoint_left.mp hdisj haddr (Finset.mem_insert_self addr _)
      simp [hnd]
    · simp only [DTree.eval_node, ih (x addr), Finset.disjoint_insert_right, haddr,
        not_false_eq_true, true_and]

private theorem dtreeHitsSet_depth_le {s w : ℕ} {Out : Type*} (S : Finset (Fin s))
    (t₂ : DTree (Fin s) (Word w) Out) :
    (dtreeHitsSet S t₂).depth ≤ t₂.depth := by
  induction t₂ with
  | leaf o => simp [dtreeHitsSet]
  | node addr k ih =>
    simp only [dtreeHitsSet]; split_ifs
    · simp
    · simp only [DTree.depth_node]
      exact Nat.add_le_add_left (Finset.sup_le fun a _ =>
        (ih a).trans (Finset.le_sup (f := fun b => (k b).depth) (Finset.mem_univ a))) 1

/-- Helper accumulating coordinates probed by `t₁` into `S` before checking `t₂`. -/
def dtreeIntersectTestAux {s w : ℕ} {Out₁ Out₂ : Type*}
    (t₂ : DTree (Fin s) (Word w) Out₂) :
    Finset (Fin s) → DTree (Fin s) (Word w) Out₁ → DTree (Fin s) (Word w) Bool
  | S, .leaf _ => dtreeHitsSet S t₂
  | S, .node addr k => .node addr fun a => dtreeIntersectTestAux t₂ (insert addr S) (k a)

private theorem dtreeIntersectTestAux_eval {s w : ℕ} {Out₁ Out₂ : Type*}
    (t₂ : DTree (Fin s) (Word w) Out₂) (S : Finset (Fin s))
    (t₁ : DTree (Fin s) (Word w) Out₁) (x : Fin s → Word w) :
    (dtreeIntersectTestAux t₂ S t₁).eval x =
      decide (¬ Disjoint (S ∪ dtreeProbedCoords t₁ x) (dtreeProbedCoords t₂ x)) := by
  induction t₁ generalizing S with
  | leaf o => simp [dtreeIntersectTestAux, dtreeHitsSet_eval]
  | node addr k ih =>
    simp only [dtreeIntersectTestAux, DTree.eval_node, dtreeProbedCoords_node]
    rw [ih (x addr) (insert addr S), Finset.insert_union, Finset.union_insert]

private theorem dtreeIntersectTestAux_depth_le {s w : ℕ} {Out₁ Out₂ : Type*}
    (t₂ : DTree (Fin s) (Word w) Out₂) (S : Finset (Fin s))
    (t₁ : DTree (Fin s) (Word w) Out₁) :
    (dtreeIntersectTestAux t₂ S t₁).depth ≤ t₁.depth + t₂.depth := by
  induction t₁ generalizing S with
  | leaf o => simpa [dtreeIntersectTestAux] using dtreeHitsSet_depth_le S t₂
  | node addr k ih =>
    simp only [dtreeIntersectTestAux, DTree.depth_node]
    have hsup : (Finset.univ.sup fun a => (dtreeIntersectTestAux t₂ (insert addr S) (k a)).depth) ≤
        (Finset.univ.sup fun a => (k a).depth) + t₂.depth :=
      Finset.sup_le fun a _ => (ih a (insert addr S)).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun b => (k b).depth) (Finset.mem_univ a)) _)
    omega

/-- Decision tree of depth at most `t₁.depth + t₂.depth` returning `true` iff `t₁` and `t₂`
probe a common coordinate on input `x`. -/
def dtreeIntersectTest {s w : ℕ} {Out₁ Out₂ : Type*}
    (t₁ : DTree (Fin s) (Word w) Out₁) (t₂ : DTree (Fin s) (Word w) Out₂) :
    DTree (Fin s) (Word w) Bool :=
  dtreeIntersectTestAux t₂ ∅ t₁

theorem dtreeIntersectTest_eval {s w : ℕ} {Out₁ Out₂ : Type*}
    (t₁ : DTree (Fin s) (Word w) Out₁) (t₂ : DTree (Fin s) (Word w) Out₂)
    (x : Fin s → Word w) :
    (dtreeIntersectTest t₁ t₂).eval x = treesIntersect t₁ t₂ x := by
  simpa [dtreeIntersectTest, treesIntersect] using dtreeIntersectTestAux_eval t₂ ∅ t₁ x

theorem dtreeIntersectTest_depth_le {s w : ℕ} {Out₁ Out₂ : Type*}
    (t₁ : DTree (Fin s) (Word w) Out₁) (t₂ : DTree (Fin s) (Word w) Out₂) :
    (dtreeIntersectTest t₁ t₂).depth ≤ t₁.depth + t₂.depth :=
  dtreeIntersectTestAux_depth_le t₂ ∅ t₁

private lemma sum_partialAssign_split {s w : ℕ} {I : Finset (Fin s)} {addr : Fin s}
    (hI : addr ∉ I) (a : Fin s → Word w) (g : (Fin s → Word w) → ℝ) :
    ∑ x ∈ partialAssignFinset I a, g x =
      ∑ v : Word w, ∑ x ∈ partialAssignFinset (insert addr I) (Function.update a addr v), g x := by
  have hu : partialAssignFinset I a = Finset.univ.biUnion fun v : Word w =>
      partialAssignFinset (insert addr I) (Function.update a addr v) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_partialAssignFinset_insert_of_notMem hI]
    exact ⟨fun hx => ⟨x addr, rfl, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
  have hdisj : ((Finset.univ : Finset (Word w)) : Set (Word w)).PairwiseDisjoint
      fun v : Word w => partialAssignFinset (insert addr I) (Function.update a addr v) := by
    intro v₁ _ v₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂; simp only [mem_partialAssignFinset_insert_of_notMem hI] at hx₁ hx₂
    exact hne (hx₁.1.symm.trans hx₂.1)
  conv_lhs => rw [hu]
  exact Finset.sum_biUnion hdisj

private lemma sum_disjoint_probed_leaf_eq_prod {s w : ℕ} {Out₁ Out₂ : Type*}
    {R : PMF (Fin s → Word w)} (hR : IsProductDist R)
    (φ : Out₁ → Out₂ → Prop) [∀ o₁ o₂, Decidable (φ o₁ o₂)]
    (o₁ : Out₁) (t₂ : DTree (Fin s) (Word w) Out₂)
    (I₁ I₂ : Finset (Fin s)) (a₁ a₂ : Fin s → Word w) :
    (∑ x ∈ partialAssignFinset I₁ a₁ ∩ partialAssignFinset I₂ a₂,
      if φ o₁ (t₂.eval x) ∧ Disjoint I₁ (I₂ ∪ dtreeProbedCoords t₂ x) then (R x).toReal else 0) =
    ∑ x₁ ∈ partialAssignFinset I₁ a₁, ∑ x₂ ∈ partialAssignFinset I₂ a₂,
      if φ o₁ (t₂.eval x₂) ∧ Disjoint I₁ (I₂ ∪ dtreeProbedCoords t₂ x₂) then
        (R x₁).toReal * (R x₂).toReal else 0 := by
  induction t₂ generalizing I₂ a₂ with
  | leaf o₂ =>
    simp only [DTree.eval_leaf, dtreeProbedCoords_leaf, Finset.union_empty]
    by_cases h : φ o₁ o₂ ∧ Disjoint I₁ I₂
    · simp only [h.1, h.2, and_self, ↓reduceIte]
      rw [hR.prob_restrict_disjoint h.2 a₁ a₂, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    · simp [h]
  | node addr k ih =>
    by_cases hI₂ : addr ∈ I₂
    · have hl : ∀ x ∈ partialAssignFinset I₁ a₁ ∩ partialAssignFinset I₂ a₂,
          (if φ o₁ ((DTree.node addr k).eval x) ∧
              Disjoint I₁ (I₂ ∪ dtreeProbedCoords (.node addr k) x) then (R x).toReal else 0) =
          if φ o₁ ((k (a₂ addr)).eval x) ∧
              Disjoint I₁ (I₂ ∪ dtreeProbedCoords (k (a₂ addr)) x) then (R x).toReal else 0 :=
        fun x hx => by
          have hxa := mem_partialAssignFinset.mp (Finset.mem_inter.mp hx).2 addr hI₂
          simp only [DTree.eval_node, dtreeProbedCoords_node, hxa, Finset.union_insert,
            Finset.insert_eq_of_mem (Finset.mem_union_left _ hI₂)]
      rw [Finset.sum_congr rfl hl, ih (a₂ addr) I₂ a₂]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun x₂ hx₂ => ?_
      have hxa := mem_partialAssignFinset.mp hx₂ addr hI₂
      simp only [DTree.eval_node, dtreeProbedCoords_node, hxa, Finset.union_insert,
        Finset.insert_eq_of_mem (Finset.mem_union_left _ hI₂)]
    · have h1 : ∀ S : Finset (Fin s → Word w),
          (∑ x ∈ S ∩ partialAssignFinset I₁ a₁,
            if φ o₁ ((DTree.node addr k).eval x) ∧
              Disjoint I₁ (I₂ ∪ dtreeProbedCoords (.node addr k) x) then (R x).toReal else 0) =
          ∑ x ∈ S, if x ∈ partialAssignFinset I₁ a₁ then
            (if φ o₁ ((DTree.node addr k).eval x) ∧
              Disjoint I₁ (I₂ ∪ dtreeProbedCoords (.node addr k) x) then (R x).toReal else 0)
            else 0 := fun S => by rw [Finset.sum_ite_mem]
      rw [Finset.inter_comm, h1, sum_partialAssign_split hI₂ a₂]
      have hlhs :
          (∑ v : Word w, ∑ x ∈ partialAssignFinset (insert addr I₂) (Function.update a₂ addr v),
            if x ∈ partialAssignFinset I₁ a₁ then
              (if φ o₁ ((DTree.node addr k).eval x) ∧
                Disjoint I₁ (I₂ ∪ dtreeProbedCoords (.node addr k) x) then (R x).toReal else 0)
            else 0) =
          ∑ v : Word w, ∑ x ∈ partialAssignFinset I₁ a₁ ∩
              partialAssignFinset (insert addr I₂) (Function.update a₂ addr v),
            if φ o₁ ((k v).eval x) ∧
                Disjoint I₁ (insert addr I₂ ∪ dtreeProbedCoords (k v) x) then
              (R x).toReal else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← h1, Finset.inter_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxv := ((mem_partialAssignFinset_insert_of_notMem hI₂ a₂ v x).mp
          (Finset.mem_inter.mp hx).2).1
        simp only [DTree.eval_node, dtreeProbedCoords_node, hxv, Finset.union_insert,
          Finset.insert_union]
      rw [hlhs]
      simp_rw [ih _ (insert addr I₂) (Function.update a₂ addr _)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [sum_partialAssign_split hI₂ a₂]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x₂ hx₂ => ?_
      have hxv := ((mem_partialAssignFinset_insert_of_notMem hI₂ a₂ v x₂).mp hx₂).1
      simp only [DTree.eval_node, dtreeProbedCoords_node, hxv, Finset.union_insert,
        Finset.insert_union]

private lemma sum_disjoint_probed_eq_prod {s w : ℕ} {Out₁ Out₂ : Type*}
    {R : PMF (Fin s → Word w)} (hR : IsProductDist R)
    (φ : Out₁ → Out₂ → Prop) [∀ o₁ o₂, Decidable (φ o₁ o₂)]
    (t₁ : DTree (Fin s) (Word w) Out₁) (t₂ : DTree (Fin s) (Word w) Out₂)
    (I₁ I₂ : Finset (Fin s)) (a₁ a₂ : Fin s → Word w) :
    (∑ x ∈ partialAssignFinset I₁ a₁ ∩ partialAssignFinset I₂ a₂,
      if φ (t₁.eval x) (t₂.eval x) ∧
        Disjoint (I₁ ∪ dtreeProbedCoords t₁ x) (I₂ ∪ dtreeProbedCoords t₂ x) then
          (R x).toReal else 0) =
    ∑ x₁ ∈ partialAssignFinset I₁ a₁, ∑ x₂ ∈ partialAssignFinset I₂ a₂,
      if φ (t₁.eval x₁) (t₂.eval x₂) ∧
        Disjoint (I₁ ∪ dtreeProbedCoords t₁ x₁) (I₂ ∪ dtreeProbedCoords t₂ x₂) then
          (R x₁).toReal * (R x₂).toReal else 0 := by
  induction t₁ generalizing I₁ a₁ with
  | leaf o₁ =>
    simpa only [DTree.eval_leaf, dtreeProbedCoords_leaf, Finset.union_empty] using
      sum_disjoint_probed_leaf_eq_prod hR φ o₁ t₂ I₁ I₂ a₁ a₂
  | node addr k ih =>
    by_cases hI₁ : addr ∈ I₁
    · have hl : ∀ x ∈ partialAssignFinset I₁ a₁ ∩ partialAssignFinset I₂ a₂,
          (if φ ((DTree.node addr k).eval x) (t₂.eval x) ∧
              Disjoint (I₁ ∪ dtreeProbedCoords (.node addr k) x) (I₂ ∪ dtreeProbedCoords t₂ x) then
            (R x).toReal else 0) =
          if φ ((k (a₁ addr)).eval x) (t₂.eval x) ∧
              Disjoint (I₁ ∪ dtreeProbedCoords (k (a₁ addr)) x) (I₂ ∪ dtreeProbedCoords t₂ x) then
            (R x).toReal else 0 := fun x hx => by
        have hxa := mem_partialAssignFinset.mp (Finset.mem_inter.mp hx).1 addr hI₁
        simp only [DTree.eval_node, dtreeProbedCoords_node, hxa, Finset.union_insert,
          Finset.insert_eq_of_mem (Finset.mem_union_left _ hI₁)]
      rw [Finset.sum_congr rfl hl, ih (a₁ addr) I₁ a₁]
      refine Finset.sum_congr rfl fun x₁ hx₁ => Finset.sum_congr rfl fun _ _ => ?_
      have hxa := mem_partialAssignFinset.mp hx₁ addr hI₁
      simp only [DTree.eval_node, dtreeProbedCoords_node, hxa, Finset.union_insert,
        Finset.insert_eq_of_mem (Finset.mem_union_left _ hI₁)]
    · have h1 : ∀ S : Finset (Fin s → Word w),
          (∑ x ∈ S ∩ partialAssignFinset I₂ a₂,
            if φ ((DTree.node addr k).eval x) (t₂.eval x) ∧
              Disjoint (I₁ ∪ dtreeProbedCoords (.node addr k) x) (I₂ ∪ dtreeProbedCoords t₂ x) then
              (R x).toReal else 0) =
          ∑ x ∈ S, if x ∈ partialAssignFinset I₂ a₂ then
            (if φ ((DTree.node addr k).eval x) (t₂.eval x) ∧
              Disjoint (I₁ ∪ dtreeProbedCoords (.node addr k) x) (I₂ ∪ dtreeProbedCoords t₂ x) then
              (R x).toReal else 0) else 0 := fun S => by rw [Finset.sum_ite_mem]
      rw [h1, sum_partialAssign_split hI₁ a₁, sum_partialAssign_split hI₁ a₁]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← h1]
      have hl : ∀ x ∈ partialAssignFinset (insert addr I₁) (Function.update a₁ addr v) ∩
          partialAssignFinset I₂ a₂,
          (if φ ((DTree.node addr k).eval x) (t₂.eval x) ∧
              Disjoint (I₁ ∪ dtreeProbedCoords (.node addr k) x) (I₂ ∪ dtreeProbedCoords t₂ x) then
            (R x).toReal else 0) =
          if φ ((k v).eval x) (t₂.eval x) ∧
              Disjoint (insert addr I₁ ∪ dtreeProbedCoords (k v) x)
                (I₂ ∪ dtreeProbedCoords t₂ x) then (R x).toReal else 0 := fun x hx => by
        have hxv := ((mem_partialAssignFinset_insert_of_notMem hI₁ a₁ v x).mp
          (Finset.mem_inter.mp hx).1).1
        simp only [DTree.eval_node, dtreeProbedCoords_node, hxv, Finset.union_insert,
          Finset.insert_union]
      rw [Finset.sum_congr rfl hl, ih v (insert addr I₁) (Function.update a₁ addr v)]
      refine Finset.sum_congr rfl fun x₁ hx₁ => Finset.sum_congr rfl fun _ _ => ?_
      have hxv := ((mem_partialAssignFinset_insert_of_notMem hI₁ a₁ v x₁).mp hx₁).1
      simp only [DTree.eval_node, dtreeProbedCoords_node, hxv, Finset.union_insert,
        Finset.insert_union]

/-- Over any product distribution `R`, the joint output distribution of `(t₁, t₂)` differs from the
product of their independent evaluations on any event `T` by at most the probability that `t₁` and
`t₂` probe a common coordinate. -/
theorem prob_dtreeSeq_eq_prod_sub_intersect {s w : ℕ} {Out₁ Out₂ : Type*}
    [DecidableEq Out₁] [DecidableEq Out₂]
    {R : PMF (Fin s → Word w)} (hR : IsProductDist R)
    (t₁ : DTree (Fin s) (Word w) Out₁) (t₂ : DTree (Fin s) (Word w) Out₂)
    (T : Finset (Out₁ × Out₂)) :
    |(∑ x ∈ Finset.univ.filter (fun x => (t₁.eval x, t₂.eval x) ∈ T), (R x).toReal) -
      (∑ x₁ : Fin s → Word w,
        ∑ x₂ ∈ Finset.univ.filter (fun x₂ => (t₁.eval x₁, t₂.eval x₂) ∈ T),
          (R x₁).toReal * (R x₂).toReal)| ≤
      ∑ x ∈ Finset.univ.filter (fun x => treesIntersect t₁ t₂ x = true), (R x).toReal := by
  classical
  let a₀ : Fin s → Word w := fun _ _ => false
  let Dp (x₁ x₂ : Fin s → Word w) : Prop :=
    Disjoint (dtreeProbedCoords t₁ x₁) (dtreeProbedCoords t₂ x₂)
  have hdisj_T := sum_disjoint_probed_eq_prod hR (fun o₁ o₂ => (o₁, o₂) ∈ T) t₁ t₂ ∅ ∅ a₀ a₀
  have hdisj_all := sum_disjoint_probed_eq_prod hR (fun (_ : Out₁) (_ : Out₂) => True)
    t₁ t₂ ∅ ∅ a₀ a₀
  simp only [partialAssignFinset_empty, Finset.inter_univ, Finset.empty_union, true_and]
    at hdisj_T hdisj_all
  have hsplit_joint :
      (∑ x ∈ Finset.univ.filter (fun x => (t₁.eval x, t₂.eval x) ∈ T), (R x).toReal) =
      (∑ x : Fin s → Word w, if (t₁.eval x, t₂.eval x) ∈ T ∧ Dp x x then (R x).toReal else 0) +
      (∑ x : Fin s →
        Word w, if (t₁.eval x, t₂.eval x) ∈ T ∧ ¬ Dp x x then (R x).toReal else 0) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      by_cases hT : (t₁.eval x, t₂.eval x) ∈ T <;> by_cases hD : Dp x x <;> simp [hT, hD]
  have hsplit_indep :
      (∑ x₁ : Fin s → Word w, ∑ x₂ ∈ Finset.univ.filter (fun x₂ => (t₁.eval x₁, t₂.eval x₂) ∈ T),
          (R x₁).toReal * (R x₂).toReal) =
      (∑ x₁ : Fin s → Word w, ∑ x₂ : Fin s → Word w,
        if (t₁.eval x₁, t₂.eval x₂) ∈ T ∧ Dp x₁ x₂ then (R x₁).toReal * (R x₂).toReal else 0) +
      (∑ x₁ : Fin s → Word w, ∑ x₂ : Fin s → Word w,
        if (t₁.eval x₁, t₂.eval x₂) ∈ T ∧
          ¬ Dp x₁ x₂ then (R x₁).toReal * (R x₂).toReal else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x₂ _ => by
      by_cases hT : (t₁.eval x₁, t₂.eval x₂) ∈ T <;> by_cases hD : Dp x₁ x₂ <;> simp [hT, hD]
  have hhit_eq :
      (∑ x ∈ Finset.univ.filter (fun x => treesIntersect t₁ t₂ x = true), (R x).toReal) =
      ∑ x₁ : Fin s → Word w, ∑ x₂ : Fin s → Word w,
        if ¬ Dp x₁ x₂ then (R x₁).toReal * (R x₂).toReal else 0 := by
    have h1 : (∑ x : Fin s → Word w, if Dp x x then (R x).toReal else 0) +
        (∑ x ∈ Finset.univ.filter (fun x => treesIntersect t₁ t₂ x = true), (R x).toReal) = 1 := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← sum_toReal R]
      exact Finset.sum_congr rfl fun x _ => by
        by_cases hD : Dp x x <;> simp [Dp, treesIntersect_eq_true_iff, hD]
    have h2 : (∑ x₁ : Fin s → Word w, ∑ x₂ : Fin s → Word w,
          if Dp x₁ x₂ then (R x₁).toReal * (R x₂).toReal else 0) +
        (∑ x₁ : Fin s → Word w, ∑ x₂ : Fin s → Word w,
          if ¬ Dp x₁ x₂ then (R x₁).toReal * (R x₂).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ x₁ : Fin s → Word w,
          (∑ x₂ : Fin s → Word w, if Dp x₁ x₂ then (R x₁).toReal * (R x₂).toReal else 0) +
          (∑ x₂ : Fin s → Word w, if ¬ Dp x₁ x₂ then (R x₁).toReal * (R x₂).toReal else 0) =
            (R x₁).toReal := fun x₁ => by
        rw [← Finset.sum_add_distrib]
        have heq : (∑ x₂ : Fin s → Word w,
            ((if Dp x₁ x₂ then (R x₁).toReal * (R x₂).toReal else 0) +
              if ¬ Dp x₁ x₂ then (R x₁).toReal * (R x₂).toReal else 0)) =
            ∑ x₂ : Fin s → Word w, (R x₁).toReal * (R x₂).toReal :=
          Finset.sum_congr rfl fun x₂ _ => by by_cases hD : Dp x₁ x₂ <;> simp [hD]
        rw [heq, ← Finset.mul_sum, sum_toReal R, mul_one]
      simp_rw [hinner, sum_toReal R]
    linarith [hdisj_all]
  have hA_nn : 0 ≤ ∑ x : Fin s → Word w,
      if (t₁.eval x, t₂.eval x) ∈ T ∧ ¬ Dp x x then (R x).toReal else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hA_le : (∑ x : Fin s → Word w,
      if (t₁.eval x, t₂.eval x) ∈ T ∧ ¬ Dp x x then (R x).toReal else 0) ≤
      ∑ x ∈ Finset.univ.filter (fun x => treesIntersect t₁ t₂ x = true), (R x).toReal := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hD : Dp x x
    · simp [Dp, treesIntersect_eq_true_iff, hD]
    · by_cases hT : (t₁.eval x, t₂.eval x) ∈ T <;>
        simp [Dp, treesIntersect_eq_true_iff, hD, hT, ENNReal.toReal_nonneg]
  have hB_nn : 0 ≤ ∑ x₁ : Fin s → Word w, ∑ x₂ : Fin s → Word w,
      if (t₁.eval x₁, t₂.eval x₂) ∈ T ∧ ¬ Dp x₁ x₂ then (R x₁).toReal * (R x₂).toReal else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg; exact le_rfl]
  have hB_le : (∑ x₁ : Fin s → Word w, ∑ x₂ : Fin s → Word w,
      if (t₁.eval x₁, t₂.eval x₂) ∈ T ∧ ¬ Dp x₁ x₂ then (R x₁).toReal * (R x₂).toReal else 0) ≤
      ∑ x ∈ Finset.univ.filter (fun x => treesIntersect t₁ t₂ x = true), (R x).toReal := by
    rw [hhit_eq]
    refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => ?_
    by_cases hD : Dp x₁ x₂
    · simp [hD]
    · by_cases hT : (t₁.eval x₁, t₂.eval x₂) ∈ T <;>
        simp [hD, hT, mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  rw [hsplit_joint, hsplit_indep, hdisj_T, abs_le]
  constructor <;> linarith

private lemma pmf_prod_apply_toReal {α β : Type*} [Finite α] [Finite β]
    (A : PMF α) (B : PMF β) (p : α × β) :
    ((A.bind fun a => B.map (a, ·)) p).toReal = (A p.1).toReal * (B p.2).toReal := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  rw [PMF.bind_apply, tsum_fintype]
  have hterm : ∀ a : α, A a * (B.map (a, ·)) p = if a = p.1 then A p.1 * B p.2 else 0 := by
    intro a; simp only [PMF.map_apply, tsum_fintype]
    by_cases ha : a = p.1
    · subst ha; simp only [↓reduceIte]; congr 1
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro b _ hb
        have hp : p ≠ (p.1, b) := fun h => hb (congrArg Prod.snd h).symm
        simp [hp]
      · intro hp2; exact absurd (Finset.mem_univ p.2) hp2
    · simp only [ha, ↓reduceIte]
      rw [Finset.sum_eq_zero (fun b _ => by
        have hp : p ≠ (a, b) := fun h => ha (congrArg Prod.fst h).symm
        simp [hp]), mul_zero]
  simp_rw [hterm]; simp [ENNReal.toReal_mul]

private lemma dist_prod_right_le {α β : Type*} [Fintype α] [Fintype β]
    (A : PMF α) (B₁ B₂ : PMF β) :
    dist (A.bind fun a => B₁.map (a, ·)) (A.bind fun a => B₂.map (a, ·)) ≤ dist B₁ B₂ := by
  classical
  refine dist_le_of_forall_event _ _ fun T => ?_
  simp_rw [pmf_prod_apply_toReal]
  have hrew : ∀ B : PMF β, (∑ p ∈ T, (A p.1).toReal * (B p.2).toReal) =
      ∑ a : α, (A a).toReal *
        (∑ b ∈ Finset.univ.filter (fun b : β => (a, b) ∈ T), (B b).toReal) := fun B => by
    rw [← Finset.univ_inter T, ← Finset.sum_ite_mem, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => by
      dsimp only
      simp only [Finset.univ_inter]
      rw [Finset.mul_sum, Finset.sum_filter]
  rw [hrew B₁, hrew B₂, ← Finset.sum_sub_distrib]
  calc
    |∑ a : α, ((A a).toReal *
          (∑ b ∈ Finset.univ.filter (fun b : β => (a, b) ∈ T), (B₁ b).toReal) -
        (A a).toReal *
          (∑ b ∈ Finset.univ.filter (fun b : β => (a, b) ∈ T), (B₂ b).toReal))|
      ≤ ∑ a : α, (A a).toReal *
          |(∑ b ∈ Finset.univ.filter (fun b : β => (a, b) ∈ T), (B₁ b).toReal) -
            (∑ b ∈ Finset.univ.filter (fun b : β => (a, b) ∈ T), (B₂ b).toReal)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : α, (A a).toReal * dist B₁ B₂ := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (abs_sum_sub_sum_le_dist B₁ B₂ _) ENNReal.toReal_nonneg
    _ = dist B₁ B₂ := by rw [← Finset.sum_mul, sum_toReal A, one_mul]

private lemma dist_prod_left_le {α β : Type*} [Fintype α] [Fintype β]
    (A₁ A₂ : PMF α) (B : PMF β) :
    dist (A₁.bind fun a => B.map (a, ·)) (A₂.bind fun a => B.map (a, ·)) ≤ dist A₁ A₂ := by
  have hswap : ∀ A : PMF α,
      ((B.bind fun b => A.map (b, ·)).map Prod.swap) = A.bind fun a => B.map (a, ·) := fun A => by
    ext p
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
    classical
    rw [map_apply_toReal, pmf_prod_apply_toReal]
    have hterm : ∀ q : β × α,
        (if p = q.swap then ((B.bind fun b => A.map (b, ·)) q).toReal else 0) =
        if q = (p.2, p.1) then (A p.1).toReal * (B p.2).toReal else 0 := fun q => by
      by_cases hq : q = (p.2, p.1)
      · subst hq; rw [pmf_prod_apply_toReal]; simp [mul_comm]
      · have hp : p ≠ q.swap := fun h => hq (by cases q; cases p; simp_all)
        simp [hq, hp]
    simp_rw [hterm]; simp
  rw [← hswap A₁, ← hswap A₂]
  exact (dist_map_le _ _ Prod.swap).trans (dist_prod_right_le B A₁ A₂)

private lemma sum_map_filter_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (P : PMF α) (g : α → β) (T : Finset β) :
    ∑ y ∈ T, ((P.map g) y).toReal =
      ∑ x ∈ Finset.univ.filter (fun x : α => g x ∈ T), (P x).toReal := by
  classical
  simp_rw [map_apply_toReal]
  rw [Finset.sum_comm, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_ite_eq' T _ _

/-- Lemma 18: if `X` is `α`-indistinguishable from a product distribution `R` to depth-`2q` trees
and every distinct pair `(i, j)` in `T` intersects probes over `X` with probability at most `α`,
then `(f_i(X), f_j(X))` is `5α`-independent for all distinct `i, j ∈ T`. -/
theorem lemma_18 {m s w q : ℕ} {Out : Type*} [Fintype Out]
    (f : FiniteForest m s w Out q)
    (D_k : Finset (Fin s → Word w)) (hD : D_k.Nonempty)
    (R : PMF (Fin s → Word w)) (hR : IsProductDist R)
    (T : Finset (Fin m)) {α : ℝ}
    (hinter : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      ∑ x ∈ Finset.univ.filter (fun x => treesIntersect (f.trees i) (f.trees j) x = true),
        (uniformOfFinset D_k hD x).toReal ≤ α)
    (hind : TreesIndistinguishable (s := s) (w := w) (d := 2 * q)
      (uniformOfFinset D_k hD) R α) :
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      IsEpsIndep ((uniformOfFinset D_k hD).map fun x => (f.eval x i, f.eval x j)) (5 * α) := by
  classical
  intro i hi j hj hij
  let X : PMF (Fin s → Word w) := uniformOfFinset D_k hD
  let P_X : PMF (Out × Out) := X.map fun x => ((f.trees i).eval x, (f.trees j).eval x)
  let P_R : PMF (Out × Out) := R.map fun x => ((f.trees i).eval x, (f.trees j).eval x)
  let Q_R : PMF (Out × Out) := (P_R.map Prod.fst).bind fun a => (P_R.map Prod.snd).map (a, ·)
  let Q_X : PMF (Out × Out) := (P_X.map Prod.fst).bind fun a => (P_X.map Prod.snd).map (a, ·)
  have h1 : dist P_X P_R ≤ α := by
    have hg_depth : (dtreeSeq (f.trees i) (f.trees j)).depth ≤ 2 * q :=
      (dtreeSeq_depth_le _ _).trans (by have := f.depth_le i; have := f.depth_le j; omega)
    have hg_eval : (dtreeSeq (f.trees i) (f.trees j)).eval =
        fun x => ((f.trees i).eval x, (f.trees j).eval x) := funext fun x => dtreeSeq_eval _ _ x
    simpa [P_X, P_R, hg_eval] using treesIndistinguishable_lift hind _ hg_depth
  have hR_hit : ∑ x ∈ Finset.univ.filter (fun x =>
      treesIntersect (f.trees i) (f.trees j) x = true), (R x).toReal ≤ 2 * α := by
    let d := dtreeIntersectTest (f.trees i) (f.trees j)
    have hd_depth : d.depth ≤ 2 * q :=
      (dtreeIntersectTest_depth_le _ _).trans
        (by have := f.depth_le i; have := f.depth_le j; omega)
    have hdiff := (abs_sum_sub_sum_le_dist (X.map d.eval) (R.map d.eval) {true}).trans
      (treesIndistinguishable_lift hind d hd_depth)
    have hsum_d : ∀ P : PMF (Fin s → Word w),
        ∑ b ∈ ({true} : Finset Bool), ((P.map d.eval) b).toReal =
        ∑ x ∈ Finset.univ.filter (fun x =>
          treesIntersect (f.trees i) (f.trees j) x = true), (P x).toReal := fun P => by
      rw [sum_map_filter_toReal]; congr 1; ext x; simp [d, dtreeIntersectTest_eval]
    rw [hsum_d X, hsum_d R] at hdiff
    linarith [(abs_le.mp hdiff).1, hinter i hi j hj hij]
  have h2 : dist P_R Q_R ≤ 2 * α := by
    refine dist_le_of_forall_event P_R Q_R fun E => ?_
    have hP_E : ∑ p ∈ E, (P_R p).toReal =
        ∑ x ∈ Finset.univ.filter (fun x => ((f.trees i).eval x, (f.trees j).eval x) ∈ E),
          (R x).toReal := sum_map_filter_toReal R _ E
    have hQ_E : ∑ p ∈ E, (Q_R p).toReal =
        ∑ x₁ : Fin s → Word w,
          ∑ x₂ ∈ Finset.univ.filter (fun x₂ => ((f.trees i).eval x₁, (f.trees j).eval x₂) ∈ E),
            (R x₁).toReal * (R x₂).toReal := by
      have hfst : P_R.map Prod.fst = R.map (f.trees i).eval := by rw [PMF.map_comp]; rfl
      have hsnd : P_R.map Prod.snd = R.map (f.trees j).eval := by rw [PMF.map_comp]; rfl
      simp_rw [Q_R, pmf_prod_apply_toReal, hfst, hsnd, map_apply_toReal]
      calc
        ∑ p ∈ E,
            (∑ x₁ : Fin s → Word w, if p.1 = (f.trees i).eval x₁ then (R x₁).toReal else 0) *
            (∑ x₂ : Fin s → Word w, if p.2 = (f.trees j).eval x₂ then (R x₂).toReal else 0)
          = ∑ p ∈ E, ∑ x₁ : Fin s → Word w, ∑ x₂ : Fin s → Word w,
              if p = ((f.trees i).eval x₁, (f.trees j).eval x₂) then
                (R x₁).toReal * (R x₂).toReal else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x₂ _ => ?_
              rcases p with ⟨a, b⟩
              by_cases h1 : a = (f.trees i).eval x₁ <;> by_cases h2 : b = (f.trees j).eval x₂ <;>
                simp [h1, h2]
        _ = ∑ x₁ : Fin s → Word w, ∑ p ∈ E, ∑ x₂ : Fin s → Word w,
              if p = ((f.trees i).eval x₁, (f.trees j).eval x₂) then
                (R x₁).toReal * (R x₂).toReal else 0 := Finset.sum_comm
        _ = ∑ x₁ : Fin s → Word w, ∑ x₂ : Fin s → Word w, ∑ p ∈ E,
              if p = ((f.trees i).eval x₁, (f.trees j).eval x₂) then
                (R x₁).toReal * (R x₂).toReal else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x₁ : Fin s → Word w,
              ∑ x₂ ∈ Finset.univ.filter (fun x₂ => ((f.trees i).eval x₁, (f.trees j).eval x₂) ∈ E),
                (R x₁).toReal * (R x₂).toReal := Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_ite_eq' E _ _
    rw [hP_E, hQ_E]
    exact (prob_dtreeSeq_eq_prod_sub_intersect hR (f.trees i) (f.trees j) E).trans hR_hit
  have h3 : dist Q_R Q_X ≤ 2 * α := by
    have hfst_dist : dist (P_R.map Prod.fst) (P_X.map Prod.fst) ≤ α := by
      have h1 : P_R.map Prod.fst = R.map (f.trees i).eval := by rw [PMF.map_comp]; rfl
      have h2 : P_X.map Prod.fst = X.map (f.trees i).eval := by rw [PMF.map_comp]; rfl
      rw [h1, h2, dist_comm]
      exact treesIndistinguishable_lift hind (f.trees i) (by have := f.depth_le i; omega)
    have hsnd_dist : dist (P_R.map Prod.snd) (P_X.map Prod.snd) ≤ α := by
      have h1 : P_R.map Prod.snd = R.map (f.trees j).eval := by rw [PMF.map_comp]; rfl
      have h2 : P_X.map Prod.snd = X.map (f.trees j).eval := by rw [PMF.map_comp]; rfl
      rw [h1, h2, dist_comm]
      exact treesIndistinguishable_lift hind (f.trees j) (by have := f.depth_le j; omega)
    let M := (P_X.map Prod.fst).bind fun a => (P_R.map Prod.snd).map (a, ·)
    linarith [dist_triangle Q_R M Q_X, dist_prod_left_le (P_R.map Prod.fst) (P_X.map Prod.fst)
      (P_R.map Prod.snd), dist_prod_right_le (P_X.map Prod.fst) (P_R.map Prod.snd)
      (P_X.map Prod.snd)]
  change dist P_X Q_X ≤ 5 * α
  linarith [dist_triangle P_X P_R Q_X, dist_triangle P_R Q_R Q_X]

end Papers.lipics_ccc_2023_26
