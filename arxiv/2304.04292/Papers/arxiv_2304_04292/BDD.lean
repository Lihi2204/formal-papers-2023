module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Randal E. Bryant, "Proof
   Generation for CDCL Solvers Using Gauss-Jordan Elimination", arXiv:2304.04292,
   https://arxiv.org/abs/2304.04292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.BranchingProgram.Basic
import Mathlib.Data.Finset.Card

/-!
# Ordered and Reduced BDD Primitives on `Cslib.BranchingPrograms.BranchingProgram`

This module provides ordered and reduced Binary Decision Diagram (OBDD / ROBDD) primitives layered
directly on `Cslib.BranchingPrograms.BranchingProgram V Bool`, supporting both the parity-BDD
size theorems (`ParityBDD.lean`) and proof-generating Trusted BDDs (`TrustedBDD.lean`) for
Mate Soos and Randal E. Bryant, *Proof Generation for CDCL Solvers Using Gauss-Jordan Elimination*
(`arXiv:2304.04292`, `main.tex`, Sections 1.2, 2.1, 2.2, and 2.4).

## Main definitions

- `Papers.arxiv_2304_04292.stepMapNode`, `bddGetStep`, `bddIsBranch`: random node access and
  terminal/nonterminal classification for `BranchingProgram.Nodes V Bool n`.
- `Papers.arxiv_2304_04292.bddNodesNonterminalCount`, `bddNonterminalCount`: nonterminal node
  counts.
- `Papers.arxiv_2304_04292.BDDNodesOrdered`: strict variable ordering along every nonterminal
  edge.
- `Papers.arxiv_2304_04292.BDDNodesReachable`: reachability relation between BDD nodes.
- `Papers.arxiv_2304_04292.IsROBDD`: Bryant's Reduced Ordered BDD invariants (orderedness,
  reachability of nonterminals, no redundant branches, and distinct functions for distinct nodes).

## Main results

- `Papers.arxiv_2304_04292.bddGetStep_lt`: strict topological index decrease along edges.
- `Papers.arxiv_2304_04292.bddNodesNonterminalCount_eq_card`: count equals cardinality of the
  branch-node finset.
- `Papers.arxiv_2304_04292.eval_update_of_lt` and `eval_congr_of_not_lt`: variable-independence
  lemmas for ordered BDDs.
- `Papers.arxiv_2304_04292.exists_prefix_assignment_of_reachable`: every reachable branch node
  is realized by a prefix assignment on smaller variables.
-/

public section

namespace Papers.arxiv_2304_04292

open Finset
open Cslib.BranchingPrograms (BranchingProgram)

section BDDPrimitives

variable {V : Type*}

/-- Lift a `BranchingProgram.Step` whose successors lie in `Fin m` into `Fin n` via `f`. -/
def stepMapNode {m n : ℕ} (f : Fin m → Fin n) :
    BranchingProgram.Step V Bool (Fin m) → BranchingProgram.Step V Bool (Fin n)
  | .sink b => .sink b
  | .branch i next => .branch i (f ∘ next)

/-- Retrieve the action (`sink` or `branch`) at node `v : Fin n` of a `BranchingProgram.Nodes`,
with child indices lifted into `Fin n`. -/
def bddGetStep : {n : ℕ} → BranchingProgram.Nodes V Bool n → (v : Fin n) →
    BranchingProgram.Step V Bool (Fin n)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases (stepMapNode Fin.castSucc step)
      (fun u => stepMapNode Fin.castSucc (bddGetStep P u)) v

@[simp] theorem bddGetStep_node_last {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (step : BranchingProgram.Step V Bool (Fin n)) :
    bddGetStep (P.node step) (Fin.last n) = stepMapNode Fin.castSucc step := by
  simp [bddGetStep]

@[simp] theorem bddGetStep_node_castSucc {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (step : BranchingProgram.Step V Bool (Fin n)) (u : Fin n) :
    bddGetStep (P.node step) u.castSucc = stepMapNode Fin.castSucc (bddGetStep P u) := by
  simp [bddGetStep]

@[simp] theorem stepMapNode_sink {m n : ℕ} (f : Fin m → Fin n) (b : Bool) :
    stepMapNode (V := V) f (.sink b) = .sink b := by rfl

@[simp] theorem stepMapNode_branch {m n : ℕ} (f : Fin m → Fin n) (i : V) (next : Bool → Fin m) :
    stepMapNode f (.branch i next) = .branch i (f ∘ next) := by rfl

/-- Every child of a branch node has strictly smaller node index (topological acyclicity). -/
theorem bddGetStep_lt {n : ℕ} (P : BranchingProgram.Nodes V Bool n) :
    ∀ (v : Fin n) {i : V} {next : Bool → Fin n},
      bddGetStep P v = .branch i next → ∀ b : Bool, next b < v := by
  induction P with
  | empty => intro v; exact v.elim0
  | node P step ih =>
    intro v i next hv b
    induction v using Fin.lastCases with
    | last =>
      rw [bddGetStep_node_last] at hv
      cases step with
      | sink _ => simp [stepMapNode] at hv
      | branch i' next' =>
        simp only [stepMapNode, BranchingProgram.Step.branch.injEq] at hv
        rcases hv with ⟨_, rfl⟩
        exact (next' b).isLt
    | cast u =>
      rw [bddGetStep_node_castSucc] at hv
      rcases hu : bddGetStep P u with c | ⟨i', next'⟩
      · rw [hu] at hv
        simp [stepMapNode] at hv
      · rw [hu] at hv
        simp only [stepMapNode, BranchingProgram.Step.branch.injEq] at hv
        rcases hv with ⟨_, rfl⟩
        exact ih u hu b

/-- Evaluating a sink node returns its Boolean constant. -/
theorem eval_of_bddGetStep_sink {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (v : Fin n) (x : V → Bool) {b : Bool} (h : bddGetStep P v = .sink b) :
    P.eval x v = b := by
  induction P with
  | empty => exact v.elim0
  | node P step ih =>
    induction v using Fin.lastCases with
    | last =>
      rw [bddGetStep_node_last] at h
      cases step with
      | sink b' =>
        simp only [stepMapNode, BranchingProgram.Step.sink.injEq] at h
        subst h
        exact BranchingProgram.Nodes.eval_node_last_sink P b' x
      | branch _ _ => simp [stepMapNode] at h
    | cast u =>
      rw [bddGetStep_node_castSucc] at h
      rw [BranchingProgram.Nodes.eval_node_castSucc]
      rcases hu : bddGetStep P u with b' | ⟨_, _⟩
      · rw [hu] at h
        simp only [stepMapNode, BranchingProgram.Step.sink.injEq] at h
        subst h
        exact ih u hu
      · rw [hu] at h
        simp [stepMapNode] at h

/-- Evaluating a branch node follows its child for `x i`. -/
theorem eval_of_bddGetStep_branch {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (v : Fin n) (x : V → Bool) {i : V} {next : Bool → Fin n}
    (h : bddGetStep P v = .branch i next) :
    P.eval x v = P.eval x (next (x i)) := by
  induction P with
  | empty => exact v.elim0
  | node P step ih =>
    induction v using Fin.lastCases with
    | last =>
      rw [bddGetStep_node_last] at h
      cases step with
      | sink _ => simp [stepMapNode] at h
      | branch i' next' =>
        simp only [stepMapNode, BranchingProgram.Step.branch.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [BranchingProgram.Nodes.eval_node_last_branch]
        exact (BranchingProgram.Nodes.eval_node_castSucc P (.branch i' next') x (next' (x i'))).symm
    | cast u =>
      rw [bddGetStep_node_castSucc] at h
      rcases hu : bddGetStep P u with _ | ⟨i', next'⟩
      · rw [hu] at h
        simp [stepMapNode] at h
      · rw [hu] at h
        simp only [stepMapNode, BranchingProgram.Step.branch.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [BranchingProgram.Nodes.eval_node_castSucc, Function.comp_apply,
          BranchingProgram.Nodes.eval_node_castSucc]
        exact ih u hu

/-- Whether node `v` is a nonterminal (branch) node. -/
def bddIsBranch {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (v : Fin n) : Bool :=
  match bddGetStep P v with
  | .sink _ => false
  | .branch _ _ => true

theorem bddIsBranch_of_sink {n : ℕ} {P : BranchingProgram.Nodes V Bool n} {v : Fin n}
    {b : Bool} (h : bddGetStep P v = .sink b) : bddIsBranch P v = false := by
  simp [bddIsBranch, h]

theorem bddIsBranch_of_branch {n : ℕ} {P : BranchingProgram.Nodes V Bool n} {v : Fin n}
    {i : V} {next : Bool → Fin n} (h : bddGetStep P v = .branch i next) :
    bddIsBranch P v = true := by
  simp [bddIsBranch, h]

theorem bddIsBranch_node_castSucc {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (step : BranchingProgram.Step V Bool (Fin n)) (u : Fin n) :
    bddIsBranch (P.node step) u.castSucc = bddIsBranch P u := by
  simp only [bddIsBranch, bddGetStep_node_castSucc]
  cases bddGetStep P u <;> rfl

theorem bddIsBranch_node_last_sink {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (b : Bool) :
    bddIsBranch (P.node (.sink b)) (Fin.last n) = false := by
  simp [bddIsBranch, bddGetStep_node_last, stepMapNode]

theorem bddIsBranch_node_last_branch {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (i : V)
    (next : Bool → Fin n) :
    bddIsBranch (P.node (.branch i next)) (Fin.last n) = true := by
  simp [bddIsBranch, bddGetStep_node_last, stepMapNode]

/-- Count of nonterminal (branch) nodes in `P`. -/
def bddNodesNonterminalCount : {n : ℕ} → BranchingProgram.Nodes V Bool n → ℕ
  | _, .empty => 0
  | _, .node P (.sink _) => bddNodesNonterminalCount P
  | _, .node P (.branch _ _) => bddNodesNonterminalCount P + 1

@[simp] theorem bddNodesNonterminalCount_empty :
    bddNodesNonterminalCount (.empty : BranchingProgram.Nodes V Bool 0) = 0 := by rfl

@[simp] theorem bddNodesNonterminalCount_node_sink {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (b : Bool) :
    bddNodesNonterminalCount (P.node (.sink b)) = bddNodesNonterminalCount P := by rfl

@[simp] theorem bddNodesNonterminalCount_node_branch {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (i : V) (next : Bool → Fin n) :
    bddNodesNonterminalCount (P.node (.branch i next)) = bddNodesNonterminalCount P + 1 := by rfl

/-- Count of nonterminal (branch) nodes in a BDD `B : BranchingProgram V Bool`. -/
def bddNonterminalCount (B : BranchingProgram V Bool) : ℕ :=
  bddNodesNonterminalCount B.nodes

theorem bddNonterminalCount_eq_nodes (B : BranchingProgram V Bool) :
    bddNonterminalCount B = bddNodesNonterminalCount B.nodes := by rfl

/-- `bddNodesNonterminalCount` equals the cardinality of the set of branch nodes. -/
theorem bddNodesNonterminalCount_eq_card {n : ℕ} (P : BranchingProgram.Nodes V Bool n) :
    bddNodesNonterminalCount P = #{v : Fin n | bddIsBranch P v = true} := by
  induction P with
  | empty =>
    simp [bddNodesNonterminalCount]
  | @node k P step ih =>
    have hbi :
        (univ.filter fun v : Fin (k + 1) => bddIsBranch (P.node step) v = true) =
          (Finset.image Fin.castSucc (univ.filter fun u : Fin k => bddIsBranch P u = true)) ∪
            (if bddIsBranch (P.node step) (Fin.last k) = true then {Fin.last k} else ∅) := by
      ext v
      induction v using Fin.lastCases with
      | last =>
        split_ifs with h <;> simp [h, Fin.castSucc_ne_last]
      | cast u =>
        have hne : u.castSucc ≠ Fin.last k := Fin.castSucc_ne_last u
        split_ifs with h <;> simp [bddIsBranch_node_castSucc, hne]
    have hdisj : Disjoint
        (Finset.image Fin.castSucc (univ.filter fun u : Fin k => bddIsBranch P u = true))
        (if bddIsBranch (P.node step) (Fin.last k) = true then {Fin.last k} else ∅) := by
      split_ifs with h
      · rw [Finset.disjoint_singleton_right]
        simp [Fin.castSucc_ne_last]
      · exact Finset.disjoint_empty_right _
    have hsplit :
        #{v : Fin (k + 1) | bddIsBranch (P.node step) v = true} =
          #{u : Fin k | bddIsBranch P u = true} +
            (if bddIsBranch (P.node step) (Fin.last k) = true then 1 else 0) := by
      rw [hbi, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castSucc_injective k)]
      split_ifs <;> simp
    cases step with
    | sink b =>
      rw [bddNodesNonterminalCount, ih, hsplit, bddIsBranch_node_last_sink]
      simp
    | branch i next =>
      rw [bddNodesNonterminalCount, ih, hsplit, bddIsBranch_node_last_branch]
      simp

/-- A BDD node sequence `P` is **ordered** with respect to `lt : V → V → Prop` when every edge
from a branch node querying `x` to a branch node querying `y` satisfies `lt x y`. -/
def BDDNodesOrdered (lt : V → V → Prop) {n : ℕ} (P : BranchingProgram.Nodes V Bool n) : Prop :=
  ∀ (v : Fin n) (x : V) (next : Bool → Fin n),
    bddGetStep P v = .branch x next →
    ∀ (b : Bool) (y : V) (next' : Bool → Fin n),
      bddGetStep P (next b) = .branch y next' →
      lt x y

theorem bddNodesOrdered_iff (lt : V → V → Prop) {n : ℕ} (P : BranchingProgram.Nodes V Bool n) :
    BDDNodesOrdered lt P ↔
      ∀ (v : Fin n) (x : V) (next : Bool → Fin n),
        bddGetStep P v = .branch x next →
        ∀ (b : Bool) (y : V) (next' : Bool → Fin n),
          bddGetStep P (next b) = .branch y next' →
          lt x y := by rfl

theorem BDDNodesOrdered.lt_child {lt : V → V → Prop} {n : ℕ}
    {P : BranchingProgram.Nodes V Bool n} (hord : BDDNodesOrdered lt P)
    {v : Fin n} {x : V} {next : Bool → Fin n} (hv : bddGetStep P v = .branch x next)
    (b : Bool) {y : V} {next' : Bool → Fin n} (hc : bddGetStep P (next b) = .branch y next') :
    lt x y :=
  hord v x next hv b y next' hc

theorem bddNodesOrdered_empty (lt : V → V → Prop) :
    BDDNodesOrdered lt (.empty : BranchingProgram.Nodes V Bool 0) :=
  fun v => v.elim0

theorem bddNonterminalCount_eq_card (B : BranchingProgram V Bool) :
    bddNonterminalCount B = #{v : Fin B.size | bddIsBranch B.nodes v = true} :=
  bddNodesNonterminalCount_eq_card B.nodes

/-- Reachability from node `u` to node `v` in `P`. -/
inductive BDDNodesReachable {n : ℕ} (P : BranchingProgram.Nodes V Bool n) : Fin n → Fin n → Prop
  | refl (v : Fin n) : BDDNodesReachable P v v
  | step {u v : Fin n} {x : V} {next : Bool → Fin n}
      (h : bddGetStep P u = .branch x next) (b : Bool)
      (hr : BDDNodesReachable P (next b) v) :
      BDDNodesReachable P u v

/-- A **Reduced Ordered Binary Decision Diagram (ROBDD)** with respect to strict variable order
`lt`: ordered along `lt`, every nonterminal node is reachable from `start`, no branch node has
identical children, and distinct nodes compute distinct Boolean functions. -/
structure IsROBDD (lt : V → V → Prop) (B : BranchingProgram V Bool) : Prop where
  /-- Variable labels strictly increase along every nonterminal edge. -/
  ordered : BDDNodesOrdered lt B.nodes
  /-- Every nonterminal node is reachable from `B.start`. -/
  reachable : ∀ v : Fin B.size, bddIsBranch B.nodes v = true →
    BDDNodesReachable B.nodes B.start v
  /-- No branch node has identical low and high children. -/
  noRedundant : ∀ (v : Fin B.size) (x : V) (next : Bool → Fin B.size),
    bddGetStep B.nodes v = .branch x next → next false ≠ next true
  /-- Distinct nodes compute distinct Boolean functions. -/
  reduced : ∀ u v : Fin B.size,
    (∀ σ : V → Bool, B.nodes.eval σ u = B.nodes.eval σ v) → u = v

/-- Adding a new node at the top of an ordered sequence preserves orderedness when its children
query strictly larger variables. -/
theorem bddNodesOrdered_node {lt : V → V → Prop} {n : ℕ} {P : BranchingProgram.Nodes V Bool n}
    (hP : BDDNodesOrdered lt P) (step : BranchingProgram.Step V Bool (Fin n))
    (hstep : ∀ x next, step = .branch x next →
      ∀ b y next', bddGetStep P (next b) = .branch y next' → lt x y) :
    BDDNodesOrdered lt (P.node step) := by
  intro v x next hv b y next' hc
  induction v using Fin.lastCases with
  | last =>
    rw [bddGetStep_node_last] at hv
    cases step with
    | sink _ => simp [stepMapNode] at hv
    | branch x₀ next₀ =>
      simp only [stepMapNode, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      rw [Function.comp_apply, bddGetStep_node_castSucc] at hc
      rcases h0 : bddGetStep P (next₀ b) with _ | ⟨y₀, ny₀⟩
      · rw [h0] at hc; simp [stepMapNode] at hc
      · rw [h0] at hc
        simp only [stepMapNode, BranchingProgram.Step.branch.injEq] at hc
        rcases hc with ⟨rfl, _⟩
        exact hstep x₀ next₀ rfl b y₀ ny₀ h0
  | cast u =>
    rw [bddGetStep_node_castSucc] at hv
    rcases hu : bddGetStep P u with _ | ⟨x₀, next₀⟩
    · rw [hu] at hv; simp [stepMapNode] at hv
    · rw [hu] at hv
      simp only [stepMapNode, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      rw [Function.comp_apply, bddGetStep_node_castSucc] at hc
      rcases h0 : bddGetStep P (next₀ b) with _ | ⟨y₀, ny₀⟩
      · rw [h0] at hc; simp [stepMapNode] at hc
      · rw [h0] at hc
        simp only [stepMapNode, BranchingProgram.Step.branch.injEq] at hc
        rcases hc with ⟨rfl, _⟩
        exact hP u x₀ next₀ hu b y₀ ny₀ h0

/-- If `P` is ordered by a strict order `lt`, and node `v` is a sink or branches on `y`
with `lt x y`, then evaluating `P` at `v` does not depend on variable `x`. -/
theorem eval_update_of_lt {lt : V → V → Prop} [IsStrictOrder V lt] [DecidableEq V]
    {n : ℕ} {P : BranchingProgram.Nodes V Bool n} (hord : BDDNodesOrdered lt P) :
    ∀ (v : Fin n) (x : V),
      (∀ (y : V) (next : Bool → Fin n), bddGetStep P v = .branch y next → lt x y) →
      ∀ (σ : V → Bool) (a : Bool), P.eval (Function.update σ x a) v = P.eval σ v := by
  have haux : ∀ (m : ℕ) (v : Fin n), v.1 = m → ∀ (x : V),
      (∀ (y : V) (next : Bool → Fin n), bddGetStep P v = .branch y next → lt x y) →
      ∀ (σ : V → Bool) (a : Bool), P.eval (Function.update σ x a) v = P.eval σ v := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hvm x hlt σ a
      rcases hs : bddGetStep P v with b | ⟨y, next⟩
      · rw [eval_of_bddGetStep_sink P v _ hs, eval_of_bddGetStep_sink P v _ hs]
      · have hxy : lt x y := hlt y next hs
        have hne : y ≠ x := fun h => Std.Irrefl.irrefl x (h ▸ hxy)
        rw [eval_of_bddGetStep_branch P v _ hs, eval_of_bddGetStep_branch P v _ hs,
          Function.update_of_ne hne]
        have hcv : (next (σ y)).1 < m := hvm ▸ bddGetStep_lt P v hs (σ y)
        refine ih (next (σ y)).1 hcv (next (σ y)) rfl x ?_ σ a
        intro z next' hz
        exact trans_of lt hxy (hord v y next hs (σ y) z next' hz)
  exact fun v => haux v.1 v rfl

/-- General congruence: if `P` is ordered by a strict order `lt`, and node `v` is a sink or
branches on `y` with `y = x ∨ lt x y`, then `P.eval σ₁ v = P.eval σ₂ v` whenever `σ₁` and `σ₂`
agree on `{w | w = x ∨ lt x w}`. -/
theorem eval_congr_of_not_lt {lt : V → V → Prop} [IsStrictOrder V lt]
    {n : ℕ} {P : BranchingProgram.Nodes V Bool n} (hord : BDDNodesOrdered lt P) :
    ∀ (v : Fin n) (x : V),
      (∀ (y : V) (next : Bool → Fin n), bddGetStep P v = .branch y next → y = x ∨ lt x y) →
      ∀ (σ₁ σ₂ : V → Bool), (∀ w, w = x ∨ lt x w → σ₁ w = σ₂ w) →
      P.eval σ₁ v = P.eval σ₂ v := by
  have haux : ∀ (m : ℕ) (v : Fin n), v.1 = m → ∀ (x : V),
      (∀ (y : V) (next : Bool → Fin n), bddGetStep P v = .branch y next → y = x ∨ lt x y) →
      ∀ (σ₁ σ₂ : V → Bool), (∀ w, w = x ∨ lt x w → σ₁ w = σ₂ w) →
      P.eval σ₁ v = P.eval σ₂ v := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hvm x hle σ₁ σ₂ hσ
      rcases hs : bddGetStep P v with b | ⟨y, next⟩
      · rw [eval_of_bddGetStep_sink P v _ hs, eval_of_bddGetStep_sink P v _ hs]
      · have hxy : y = x ∨ lt x y := hle y next hs
        have hσy : σ₁ y = σ₂ y := hσ y hxy
        rw [eval_of_bddGetStep_branch P v _ hs, eval_of_bddGetStep_branch P v _ hs, hσy]
        have hcv : (next (σ₂ y)).1 < m := hvm ▸ bddGetStep_lt P v hs (σ₂ y)
        refine ih (next (σ₂ y)).1 hcv (next (σ₂ y)) rfl x ?_ σ₁ σ₂ hσ
        intro z next' hz
        have hyz : lt y z := hord v y next hs (σ₂ y) z next' hz
        rcases hxy with rfl | hlt
        · exact Or.inr hyz
        · exact Or.inr (trans_of lt hlt hyz)
  exact fun v => haux v.1 v rfl

/-- Along any reachability path, node indices decrease (non-strictly). -/
theorem reachable_le {n : ℕ} {P : BranchingProgram.Nodes V Bool n} {u v : Fin n}
    (hr : BDDNodesReachable P u v) : v.1 ≤ u.1 := by
  induction hr with
  | refl _ => exact le_rfl
  | @step a c _ next ha b _ ih => exact le_trans ih (le_of_lt (bddGetStep_lt P a ha b))

/-- Along any reachability path in an ordered BDD, branch variables strictly increase (or coincide
at equal endpoints). -/
theorem lt_of_reachable_branch {lt : V → V → Prop} [IsTrans V lt]
    {n : ℕ} {P : BranchingProgram.Nodes V Bool n} (hord : BDDNodesOrdered lt P)
    {u v : Fin n} (hr : BDDNodesReachable P u v) :
    ∀ {x y : V} {nu nv : Bool → Fin n},
      bddGetStep P u = .branch x nu → bddGetStep P v = .branch y nv →
      u = v ∨ lt x y := by
  induction hr with
  | refl _ =>
    intro _ _ _ _ _ _
    exact Or.inl rfl
  | @step u w x' next hu b hr ih =>
    intro x y nu nv hux hwy
    rw [hu] at hux
    cases hux
    rcases hnext : bddGetStep P (next b) with c | ⟨z, nz⟩
    · cases hr with
      | refl =>
        rw [hnext] at hwy
        cases hwy
      | step h' _ _ =>
        rw [hnext] at h'
        cases h'
    · have hxz : lt x' z := hord u x' next hu b z nz hnext
      rcases ih hnext hwy with heq | hzy
      · rw [heq] at hnext
        rw [hwy] at hnext
        cases hnext
        exact Or.inr hxz
      · exact Or.inr (trans_of lt hxz hzy)

/-- If `u` reaches a branch node `v` querying `y` in an ordered BDD, there exists an assignment `α`
whose values on `{w | lt w y}` force evaluation from `u` to pass through `v`. -/
theorem exists_prefix_assignment_of_reachable {lt : V → V → Prop} [IsStrictOrder V lt]
    {n : ℕ} {P : BranchingProgram.Nodes V Bool n} (hord : BDDNodesOrdered lt P)
    {u v : Fin n} (hr : BDDNodesReachable P u v) {y : V} {nv : Bool → Fin n}
    (hv : bddGetStep P v = .branch y nv) :
    ∃ α : V → Bool, ∀ σ : V → Bool, (∀ w, lt w y → σ w = α w) → P.eval σ u = P.eval σ v := by
  classical
  induction hr with
  | refl _ =>
    exact ⟨fun _ => false, fun _ _ => rfl⟩
  | @step u w x next hu b hr ih =>
    obtain ⟨α', hα'⟩ := ih hv
    have hxy : lt x y := by
      rcases lt_of_reachable_branch hord (BDDNodesReachable.step hu b hr) hu hv with rfl | hlt
      · exfalso
        have hlt_idx := bddGetStep_lt P u hu b
        have hle_idx := reachable_le hr
        omega
      · exact hlt
    refine ⟨Function.update α' x b, fun σ hσ => ?_⟩
    have hσx : σ x = b := by
      have := hσ x hxy
      simpa using this
    rw [eval_of_bddGetStep_branch P u σ hu, hσx]
    let σ' : V → Bool := Function.update σ x (α' x)
    have hσ'_agree : ∀ z, lt z y → σ' z = α' z := by
      intro z hzy
      by_cases hzx : z = x
      · subst hzx
        simp [σ']
      · simp only [σ', Function.update_of_ne hzx]
        have := hσ z hzy
        simpa [Function.update_of_ne hzx] using this
    have hu'_eq : P.eval σ (next b) = P.eval σ' (next b) := by
      symm
      refine eval_update_of_lt hord (next b) x ?_ σ (α' x)
      intro z nz hz
      exact hord u x next hu b z nz hz
    have hv_eq : P.eval σ' w = P.eval σ w := by
      refine eval_update_of_lt hord w x ?_ σ (α' x)
      intro z nz hz
      rw [hv] at hz
      cases hz
      exact hxy
    exact hu'_eq.trans ((hα' σ' hσ'_agree).trans hv_eq)

end BDDPrimitives

end Papers.arxiv_2304_04292
