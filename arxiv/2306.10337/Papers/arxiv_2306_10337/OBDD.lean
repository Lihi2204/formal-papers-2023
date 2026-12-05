module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Notes on "Bounds on
   BDD-Based Bucket Elimination''", arXiv:2306.10337, https://arxiv.org/abs/2306.10337. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced Ordered Binary Decision Diagrams (ROBDDs)

This module formalizes Ordered Binary Decision Diagrams (OBDDs) and Reduced OBDDs (ROBDDs)
over a finite variable type `V` under a variable ordering `πᵥ : V ≃ Fin m`, together with a
second bucket variable ordering `π_b : V ≃ Fin m`, following Section 2 of Randal E. Bryant,
*Notes on "Bounds on BDD-Based Bucket Elimination"* (`arXiv:2306.10337`, `main.tex:224-299`).

## Main definitions

* `Papers.arxiv_2306_10337.OBDD`: inductive OBDD representation with terminals `leaf false`
  (`L₀`), `leaf true` (`L₁`), and decision nodes `node var lo hi`.
* `Papers.arxiv_2306_10337.OBDD.nodes`, `Papers.arxiv_2306_10337.OBDD.vars`,
  `Papers.arxiv_2306_10337.OBDD.var?`, `Papers.arxiv_2306_10337.OBDD.bvar`:
  reachable shared ROBDD node set `Nodes(u)`, variable set, root variable `Var(u)`, and
  bucket variable `BVar(u)` under `π_b`.
* `Papers.arxiv_2306_10337.OBDD.IsOrdered`, `Papers.arxiv_2306_10337.OBDD.IsReduced`,
  `Papers.arxiv_2306_10337.OBDD.IsROBDD`: ordering and reduction invariants.
* `Papers.arxiv_2306_10337.OBDD.restrict`, `Papers.arxiv_2306_10337.OBDD.apply`,
  `Papers.arxiv_2306_10337.OBDD.and`, `Papers.arxiv_2306_10337.OBDD.or`,
  `Papers.arxiv_2306_10337.OBDD.existsVar`, `Papers.arxiv_2306_10337.OBDD.ofClause`:
  canonical ROBDD operations and CNF clause conversion.
* `Papers.arxiv_2306_10337.OBDD.toBranchingProgram`: canonical conversion of an OBDD to an
  upstream `Cslib.BranchingPrograms.BranchingProgram` of size `u.nodes.card`.

## Main results

* `Papers.arxiv_2306_10337.OBDD.var_min_of_isOrdered`: `Var(u)` is the `πᵥ`-minimum
  variable in `Nodes(u)` (`main.tex:236-238`).
* `Papers.arxiv_2306_10337.OBDD.bvar_spec`: `BVar(u)` is the `π_b`-minimum variable in
  `Nodes(u)` (`main.tex:240-246`).
* `Papers.arxiv_2306_10337.OBDD.eq_of_eval_eq`: Bryant's canonicity theorem for ROBDDs.
* `Papers.arxiv_2306_10337.OBDD.bvar_existsVar_gt`,
  `Papers.arxiv_2306_10337.OBDD.bvar_and_ge`: bucket-ordering advancement and
  non-regression guarantees (`main.tex:264-265`, `main.tex:275-276`).
* `Papers.arxiv_2306_10337.OBDD.bvar_eq_var_of_same_order`,
  `Papers.arxiv_2306_10337.OBDD.existsVar_root_eq_or_children`: same-ordering
  simplifications (`main.tex:287-291`).
* `Papers.arxiv_2306_10337.OBDD.card_nodes_ge_of_distinct_cofactors`,
  `Papers.arxiv_2306_10337.OBDD.card_nodes_le_of_state_bound`: cofactor lower and upper
  bounds on ROBDD node count.
-/

public section

namespace Papers.arxiv_2306_10337

open Cslib.Logic.PL Cslib.BranchingPrograms

/-- An Ordered Binary Decision Diagram (OBDD) over variables in `V`. Structurally equal subtrees
correspond to shared nodes in the canonical DAG (`OBDD.nodes`). -/
inductive OBDD (V : Type*) where
  /-- A constant terminal node (`L₀` for `false`, `L₁` for `true`). -/
  | leaf (b : Bool) : OBDD V
  /-- A decision node querying `var`, branching to `lo` on `false` and `hi` on `true`. -/
  | node (var : V) (lo hi : OBDD V) : OBDD V
  deriving DecidableEq

namespace OBDD

variable {V : Type*} {m : ℕ}

/-- The constant false terminal node `L₀`. -/
def leaf0 : OBDD V := .leaf false

/-- The constant true terminal node `L₁`. -/
def leaf1 : OBDD V := .leaf true

/-- Boolean semantics of an OBDD under a truth assignment `σ : V → Bool`. -/
def eval (u : OBDD V) (σ : V → Bool) : Bool :=
  match u with
  | .leaf b => b
  | .node v lo hi => if σ v then hi.eval σ else lo.eval σ

@[simp] theorem eval_leaf (b : Bool) (σ : V → Bool) : (leaf b).eval σ = b := by
  unfold eval; rfl

@[simp] theorem eval_leaf0 (σ : V → Bool) : (leaf0 : OBDD V).eval σ = false := by
  unfold leaf0 eval; rfl

@[simp] theorem eval_leaf1 (σ : V → Bool) : (leaf1 : OBDD V).eval σ = true := by
  unfold leaf1 eval; rfl

@[simp] theorem eval_node (v : V) (lo hi : OBDD V) (σ : V → Bool) :
    (node v lo hi).eval σ = if σ v then hi.eval σ else lo.eval σ := by
  rw [eval]

/-- Structural tree size, used as a termination measure for recursive BDD operations. -/
def treeSize : OBDD V → ℕ
  | .leaf _ => 1
  | .node _ lo hi => 1 + lo.treeSize + hi.treeSize

@[simp] theorem treeSize_leaf (b : Bool) : (leaf b : OBDD V).treeSize = 1 := by
  unfold treeSize; rfl

@[simp] theorem treeSize_node (v : V) (lo hi : OBDD V) :
    (node v lo hi).treeSize = 1 + lo.treeSize + hi.treeSize := by
  rw [treeSize]

/-- The root variable `Var(u)` of a node, or `none` if `u` is a constant terminal. -/
def var? : OBDD V → Option V
  | .leaf _ => none
  | .node v _ _ => some v

@[simp] theorem var?_leaf (b : Bool) : (leaf b : OBDD V).var? = none := by
  unfold var?; rfl

@[simp] theorem var?_leaf0 : (leaf0 : OBDD V).var? = none := by
  unfold leaf0 var?; rfl

@[simp] theorem var?_leaf1 : (leaf1 : OBDD V).var? = none := by
  unfold leaf1 var?; rfl

@[simp] theorem var?_node (v : V) (lo hi : OBDD V) : (node v lo hi).var? = some v := by
  unfold var?; rfl

/-- The set `Nodes(u)` of all distinct sub-OBDD nodes occurring in the subgraph rooted at `u`.
Because `Finset` deduplicates equal subtrees, for a reduced ordered `u` this equals the exact
node set of the maximally shared ROBDD DAG. -/
def nodes [DecidableEq V] : OBDD V → Finset (OBDD V)
  | .leaf b => {.leaf b}
  | .node v lo hi => insert (.node v lo hi) (lo.nodes ∪ hi.nodes)

@[simp] theorem nodes_leaf [DecidableEq V] (b : Bool) :
    (leaf b : OBDD V).nodes = {leaf b} := by
  unfold nodes; rfl

@[simp] theorem nodes_node [DecidableEq V] (v : V) (lo hi : OBDD V) :
    (node v lo hi).nodes = insert (node v lo hi) (lo.nodes ∪ hi.nodes) := by
  rw [nodes]

/-- Every OBDD root belongs to its own reachable node set `Nodes(u)`. -/
theorem self_mem_nodes [DecidableEq V] (u : OBDD V) : u ∈ u.nodes := by
  cases u <;> simp

/-- Reachability in `Nodes(u)` is transitive. -/
theorem nodes_subset_of_mem_nodes [DecidableEq V] {u w : OBDD V} (hw : w ∈ u.nodes) :
    w.nodes ⊆ u.nodes := by
  induction u with
  | leaf b =>
    simp only [nodes_leaf, Finset.mem_singleton] at hw
    subst hw
    exact Finset.Subset.refl _
  | node v lo hi ihlo ihhi =>
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with rfl | hlo | hhi
    · exact Finset.Subset.refl _
    · exact (ihlo hlo).trans
        (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihhi hhi).trans
        (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- The set of decision variables occurring in `Nodes(u)`. -/
def vars [DecidableEq V] : OBDD V → Finset V
  | .leaf _ => ∅
  | .node v lo hi => insert v (lo.vars ∪ hi.vars)

@[simp] theorem vars_leaf [DecidableEq V] (b : Bool) : (leaf b : OBDD V).vars = ∅ := by
  unfold vars; rfl

@[simp] theorem vars_leaf0 [DecidableEq V] : (leaf0 : OBDD V).vars = ∅ := by
  unfold leaf0 vars; rfl

@[simp] theorem vars_leaf1 [DecidableEq V] : (leaf1 : OBDD V).vars = ∅ := by
  unfold leaf1 vars; rfl

@[simp] theorem vars_node [DecidableEq V] (v : V) (lo hi : OBDD V) :
    (node v lo hi).vars = insert v (lo.vars ∪ hi.vars) := by
  rw [vars]

/-- A variable `x` belongs to `u.vars` iff some node `w ∈ u.nodes` has `Var(w) = x`. -/
theorem mem_vars_iff_exists_node [DecidableEq V] {u : OBDD V} {x : V} :
    x ∈ u.vars ↔ ∃ w ∈ u.nodes, w.var? = some x := by
  induction u with
  | leaf b => simp
  | node v lo hi ihlo ihhi =>
    constructor
    · intro hx
      simp only [vars_node, Finset.mem_insert, Finset.mem_union, ihlo, ihhi] at hx
      rcases hx with rfl | ⟨w, hw, hwx⟩ | ⟨w, hw, hwx⟩
      · exact ⟨.node x lo hi, Finset.mem_insert_self _ _, rfl⟩
      · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_union_left _ hw), hwx⟩
      · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_union_right _ hw), hwx⟩
    · rintro ⟨w, hw, hwx⟩
      simp only [nodes_node, Finset.mem_insert, Finset.mem_union] at hw
      simp only [vars_node, Finset.mem_insert, Finset.mem_union, ihlo, ihhi]
      rcases hw with rfl | hlo | hhi
      · simp only [var?_node, Option.some.injEq] at hwx
        exact Or.inl hwx.symm
      · exact Or.inr (Or.inl ⟨w, hlo, hwx⟩)
      · exact Or.inr (Or.inr ⟨w, hhi, hwx⟩)

/-- An OBDD has empty variable set iff it is a constant terminal node (`L₀` or `L₁`). -/
theorem vars_eq_empty_iff [DecidableEq V] {u : OBDD V} :
    u.vars = ∅ ↔ u = leaf0 ∨ u = leaf1 := by
  cases u with
  | leaf b =>
    cases b <;> simp [leaf0, leaf1]
  | node v lo hi =>
    simp [leaf0, leaf1]

/-- An OBDD has nonempty variable set iff it is neither `L₀` nor `L₁`. -/
theorem vars_nonempty_iff [DecidableEq V] {u : OBDD V} :
    u.vars.Nonempty ↔ u ≠ leaf0 ∧ u ≠ leaf1 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, vars_eq_empty_iff, not_or]

/-- Evaluation of an OBDD depends only on the values assigned to variables in `u.vars`. -/
theorem eval_congr [DecidableEq V] {u : OBDD V} {σ τ : V → Bool}
    (h : ∀ v ∈ u.vars, σ v = τ v) : u.eval σ = u.eval τ := by
  induction u with
  | leaf b => rfl
  | node v lo hi ihlo ihhi =>
    simp only [eval_node]
    have hv : σ v = τ v := h v (by simp)
    rw [hv]
    split
    · exact ihhi fun w hw => h w (by simp [hw])
    · exact ihlo fun w hw => h w (by simp [hw])

/-! ### Ordering, reduction, and Bryant's canonicity theorem -/

/-- `u.IsOrdered πᵥ` expresses the OBDD variable-ordering invariant (`main.tex:231-233`):
every decision node `u` with `Var(u) = xᵢ` and non-terminal child `v` with `Var(v) = xⱼ`
satisfies `πᵥ xᵢ < πᵥ xⱼ`. -/
def IsOrdered (πᵥ : V ≃ Fin m) : OBDD V → Prop
  | .leaf _ => True
  | .node v lo hi =>
    lo.IsOrdered πᵥ ∧ hi.IsOrdered πᵥ ∧
      (∀ w, lo.var? = some w → πᵥ v < πᵥ w) ∧
      (∀ w, hi.var? = some w → πᵥ v < πᵥ w)

@[simp] theorem isOrdered_leaf (πᵥ : V ≃ Fin m) (b : Bool) : (leaf b).IsOrdered πᵥ := trivial

@[simp] theorem isOrdered_leaf0 (πᵥ : V ≃ Fin m) : (leaf0 : OBDD V).IsOrdered πᵥ := trivial

@[simp] theorem isOrdered_leaf1 (πᵥ : V ≃ Fin m) : (leaf1 : OBDD V).IsOrdered πᵥ := trivial

/-- Every node in the reachable subgraph `Nodes(u)` of an ordered OBDD is ordered. -/
theorem isOrdered_of_mem_nodes [DecidableEq V] {πᵥ : V ≃ Fin m} {u w : OBDD V}
    (hu : u.IsOrdered πᵥ) (hw : w ∈ u.nodes) : w.IsOrdered πᵥ := by
  induction u with
  | leaf b =>
    simp only [nodes_leaf, Finset.mem_singleton] at hw
    subst hw
    trivial
  | node v lo hi ihlo ihhi =>
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with rfl | hlo | hhi
    · exact hu
    · exact ihlo hu.1 hlo
    · exact ihhi hu.2.1 hhi

/-- In an ordered OBDD rooted at `node v lo hi`, `v` is strictly smaller under `πᵥ` than every
variable in `lo.vars` and `hi.vars`. -/
theorem lt_of_mem_vars_children [DecidableEq V] {πᵥ : V ≃ Fin m} {v : V} {lo hi : OBDD V}
    (hu : (node v lo hi).IsOrdered πᵥ) :
    (∀ w ∈ lo.vars, πᵥ v < πᵥ w) ∧ (∀ w ∈ hi.vars, πᵥ v < πᵥ w) := by
  suffices h : ∀ u : OBDD V, u.IsOrdered πᵥ → ∀ x : V,
      (∀ w, u.var? = some w → πᵥ x < πᵥ w) → ∀ w ∈ u.vars, πᵥ x < πᵥ w by
    exact ⟨h lo hu.1 v hu.2.2.1, h hi hu.2.1 v hu.2.2.2⟩
  intro u hu_ord
  induction u with
  | leaf b => intro _ _ _ hw; simp at hw
  | node y l r ihl ihr =>
    intro x hx w hw
    have hxy : πᵥ x < πᵥ y := hx y rfl
    simp only [vars_node, Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with rfl | hl | hr
    · exact hxy
    · exact ihl hu_ord.1 x (fun z hz => hxy.trans (hu_ord.2.2.1 z hz)) w hl
    · exact ihr hu_ord.2.1 x (fun z hz => hxy.trans (hu_ord.2.2.2 z hz)) w hr

/-- Characterization of `IsOrdered` on a decision node in terms of child variable sets. -/
theorem isOrdered_node_iff_vars [DecidableEq V] {πᵥ : V ≃ Fin m} {v : V} {lo hi : OBDD V} :
    (node v lo hi).IsOrdered πᵥ ↔
      lo.IsOrdered πᵥ ∧ hi.IsOrdered πᵥ ∧
        (∀ w ∈ lo.vars, πᵥ v < πᵥ w) ∧ (∀ w ∈ hi.vars, πᵥ v < πᵥ w) := by
  constructor
  · intro h
    obtain ⟨hlo, hhi⟩ := lt_of_mem_vars_children h
    exact ⟨h.1, h.2.1, hlo, hhi⟩
  · rintro ⟨hlo, hhi, hltlo, hlthi⟩
    refine ⟨hlo, hhi, ?_, ?_⟩
    · intro w hw
      exact hltlo w (mem_vars_iff_exists_node.mpr ⟨lo, self_mem_nodes lo, hw⟩)
    · intro w hw
      exact hlthi w (mem_vars_iff_exists_node.mpr ⟨hi, self_mem_nodes hi, hw⟩)

/-- **Section 2 ordering consequence (`main.tex:236-238`)**: for an ordered OBDD rooted at
`u = node v lo hi`, `Var(u) = v` is the minimum variable under `πᵥ` among all variables of
nodes in `Nodes(u)`. -/
theorem var_min_of_isOrdered [DecidableEq V] {πᵥ : V ≃ Fin m} {v : V} {lo hi : OBDD V}
    (hu : (node v lo hi).IsOrdered πᵥ) {w : OBDD V} (hw : w ∈ (node v lo hi).nodes)
    {y : V} (hy : w.var? = some y) : πᵥ v ≤ πᵥ y := by
  have hy_mem : y ∈ (node v lo hi).vars := mem_vars_iff_exists_node.mpr ⟨w, hw, hy⟩
  simp only [vars_node, Finset.mem_insert, Finset.mem_union] at hy_mem
  obtain ⟨hlo, hhi⟩ := lt_of_mem_vars_children hu
  rcases hy_mem with rfl | h1 | h2
  · exact le_rfl
  · exact (hlo y h1).le
  · exact (hhi y h2).le

/-- `u.IsReduced` means `u` contains no redundant decision node with `lo = hi`. -/
def IsReduced : OBDD V → Prop
  | .leaf _ => True
  | .node _ lo hi => lo ≠ hi ∧ lo.IsReduced ∧ hi.IsReduced

@[simp] theorem isReduced_leaf (b : Bool) : (leaf b : OBDD V).IsReduced := trivial

@[simp] theorem isReduced_leaf0 : (leaf0 : OBDD V).IsReduced := trivial

@[simp] theorem isReduced_leaf1 : (leaf1 : OBDD V).IsReduced := trivial

/-- Every node in `Nodes(u)` of a reduced OBDD is reduced. -/
theorem isReduced_of_mem_nodes [DecidableEq V] {u w : OBDD V}
    (hu : u.IsReduced) (hw : w ∈ u.nodes) : w.IsReduced := by
  induction u with
  | leaf b =>
    simp only [nodes_leaf, Finset.mem_singleton] at hw
    subst hw
    trivial
  | node v lo hi ihlo ihhi =>
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with rfl | hlo | hhi
    · exact hu
    · exact ihlo hu.2.1 hlo
    · exact ihhi hu.2.2 hhi

/-- A Reduced Ordered Binary Decision Diagram (ROBDD) under variable ordering `πᵥ`. -/
def IsROBDD (πᵥ : V ≃ Fin m) (u : OBDD V) : Prop :=
  u.IsOrdered πᵥ ∧ u.IsReduced

theorem IsROBDD.isOrdered {πᵥ : V ≃ Fin m} {u : OBDD V} (hu : u.IsROBDD πᵥ) :
    u.IsOrdered πᵥ := hu.1

theorem IsROBDD.isReduced {πᵥ : V ≃ Fin m} {u : OBDD V} (hu : u.IsROBDD πᵥ) :
    u.IsReduced := hu.2

theorem isROBDD_leaf (πᵥ : V ≃ Fin m) (b : Bool) : (leaf b).IsROBDD πᵥ := ⟨trivial, trivial⟩

theorem isROBDD_leaf0 (πᵥ : V ≃ Fin m) : (leaf0 : OBDD V).IsROBDD πᵥ := ⟨trivial, trivial⟩

theorem isROBDD_leaf1 (πᵥ : V ≃ Fin m) : (leaf1 : OBDD V).IsROBDD πᵥ := ⟨trivial, trivial⟩

theorem isROBDD_of_mem_nodes [DecidableEq V] {πᵥ : V ≃ Fin m} {u w : OBDD V}
    (hu : u.IsROBDD πᵥ) (hw : w ∈ u.nodes) : w.IsROBDD πᵥ :=
  ⟨isOrdered_of_mem_nodes hu.1 hw, isReduced_of_mem_nodes hu.2 hw⟩

/-- Updating a variable not in `u.vars` does not change `u.eval`. -/
theorem eval_update_of_not_mem_vars [DecidableEq V] {u : OBDD V} {x : V} (hx : x ∉ u.vars)
    (σ : V → Bool) (b : Bool) : u.eval (Function.update σ x b) = u.eval σ := by
  apply eval_congr
  intro v hv
  have hne : v ≠ x := fun h => hx (h ▸ hv)
  simp [Function.update, hne]

/-- **Bryant's Canonicity Theorem (1986)**: two ROBDDs under the same variable ordering `πᵥ`
represent the same Boolean function if and only if they are structurally identical. -/
theorem eq_of_eval_eq {πᵥ : V ≃ Fin m} {u₁ u₂ : OBDD V}
    (hu₁ : u₁.IsROBDD πᵥ) (hu₂ : u₂.IsROBDD πᵥ)
    (hev : ∀ σ, u₁.eval σ = u₂.eval σ) : u₁ = u₂ := by
  classical
  suffices h : ∀ k (a b : OBDD V), a.treeSize + b.treeSize ≤ k →
      a.IsROBDD πᵥ → b.IsROBDD πᵥ → (∀ σ, a.eval σ = b.eval σ) → a = b by
    exact h (u₁.treeSize + u₂.treeSize) u₁ u₂ le_rfl hu₁ hu₂ hev
  intro k
  induction k with
  | zero =>
    intro a b hsz
    cases a <;> cases b <;> simp [treeSize] at hsz
  | succ k ih =>
    intro a b hsz ha hb hab
    cases a with
    | leaf b₁ =>
      cases b with
      | leaf b₂ =>
        have h := hab (fun _ => false)
        simp only [eval_leaf] at h
        exact congrArg leaf h
      | node v lo hi =>
        exfalso
        have hv_lo : v ∉ lo.vars := fun h => lt_irrefl _ ((lt_of_mem_vars_children hb.1).1 v h)
        have hv_hi : v ∉ hi.vars := fun h => lt_irrefl _ ((lt_of_mem_vars_children hb.1).2 v h)
        apply hb.2.1
        apply ih lo hi (by simp only [treeSize_leaf, treeSize_node] at hsz; omega)
          ⟨hb.1.1, hb.2.2.1⟩ ⟨hb.1.2.1, hb.2.2.2⟩
        intro σ
        have h0 := hab (Function.update σ v false)
        have h1 := hab (Function.update σ v true)
        simp only [eval_leaf, eval_node, Function.update_self, Bool.false_eq_true,
          ↓reduceIte] at h0 h1
        rw [eval_update_of_not_mem_vars hv_lo] at h0
        rw [eval_update_of_not_mem_vars hv_hi] at h1
        exact h0.symm.trans h1
    | node v₁ lo₁ hi₁ =>
      cases b with
      | leaf b₂ =>
        exfalso
        have hv_lo : v₁ ∉ lo₁.vars := fun h => lt_irrefl _ ((lt_of_mem_vars_children ha.1).1 v₁ h)
        have hv_hi : v₁ ∉ hi₁.vars := fun h => lt_irrefl _ ((lt_of_mem_vars_children ha.1).2 v₁ h)
        apply ha.2.1
        apply ih lo₁ hi₁ (by simp only [treeSize_leaf, treeSize_node] at hsz; omega)
          ⟨ha.1.1, ha.2.2.1⟩ ⟨ha.1.2.1, ha.2.2.2⟩
        intro σ
        have h0 := hab (Function.update σ v₁ false)
        have h1 := hab (Function.update σ v₁ true)
        simp only [eval_leaf, eval_node, Function.update_self, Bool.false_eq_true,
          ↓reduceIte] at h0 h1
        rw [eval_update_of_not_mem_vars hv_lo] at h0
        rw [eval_update_of_not_mem_vars hv_hi] at h1
        exact h0.trans h1.symm
      | node v₂ lo₂ hi₂ =>
        rcases lt_trichotomy (πᵥ v₁) (πᵥ v₂) with hlt | heq | hgt
        · exfalso
          have hv₁_not₂ : v₁ ∉ (node v₂ lo₂ hi₂).vars := by
            intro hmem
            obtain ⟨w, hw, hwx⟩ := mem_vars_iff_exists_node.mp hmem
            exact not_lt_of_ge (var_min_of_isOrdered hb.1 hw hwx) hlt
          have hv₁_lo₁ : v₁ ∉ lo₁.vars :=
            fun h => lt_irrefl _ ((lt_of_mem_vars_children ha.1).1 v₁ h)
          have hv₁_hi₁ : v₁ ∉ hi₁.vars :=
            fun h => lt_irrefl _ ((lt_of_mem_vars_children ha.1).2 v₁ h)
          apply ha.2.1
          apply ih lo₁ hi₁ (by simp only [treeSize_node] at hsz; omega)
            ⟨ha.1.1, ha.2.2.1⟩ ⟨ha.1.2.1, ha.2.2.2⟩
          intro σ
          have h0 := hab (Function.update σ v₁ false)
          have h1 := hab (Function.update σ v₁ true)
          rw [eval_update_of_not_mem_vars hv₁_not₂] at h0 h1
          simp only [eval_node, Function.update_self, Bool.false_eq_true, ↓reduceIte] at h0 h1
          rw [eval_update_of_not_mem_vars hv₁_lo₁] at h0
          rw [eval_update_of_not_mem_vars hv₁_hi₁] at h1
          exact h0.trans h1.symm
        · have hv : v₁ = v₂ := πᵥ.injective heq
          subst hv
          have hv_lo₁ : v₁ ∉ lo₁.vars :=
            fun h => lt_irrefl _ ((lt_of_mem_vars_children ha.1).1 v₁ h)
          have hv_hi₁ : v₁ ∉ hi₁.vars :=
            fun h => lt_irrefl _ ((lt_of_mem_vars_children ha.1).2 v₁ h)
          have hv_lo₂ : v₁ ∉ lo₂.vars :=
            fun h => lt_irrefl _ ((lt_of_mem_vars_children hb.1).1 v₁ h)
          have hv_hi₂ : v₁ ∉ hi₂.vars :=
            fun h => lt_irrefl _ ((lt_of_mem_vars_children hb.1).2 v₁ h)
          have hlo : lo₁ = lo₂ := by
            apply ih lo₁ lo₂ (by simp only [treeSize_node] at hsz; omega)
              ⟨ha.1.1, ha.2.2.1⟩ ⟨hb.1.1, hb.2.2.1⟩
            intro σ
            have h0 := hab (Function.update σ v₁ false)
            simp only [eval_node, Function.update_self, Bool.false_eq_true, ↓reduceIte] at h0
            rw [eval_update_of_not_mem_vars hv_lo₁, eval_update_of_not_mem_vars hv_lo₂] at h0
            exact h0
          have hhi : hi₁ = hi₂ := by
            apply ih hi₁ hi₂ (by simp only [treeSize_node] at hsz; omega)
              ⟨ha.1.2.1, ha.2.2.2⟩ ⟨hb.1.2.1, hb.2.2.2⟩
            intro σ
            have h1 := hab (Function.update σ v₁ true)
            simp only [eval_node, Function.update_self, ↓reduceIte] at h1
            rw [eval_update_of_not_mem_vars hv_hi₁, eval_update_of_not_mem_vars hv_hi₂] at h1
            exact h1
          rw [hlo, hhi]
        · exfalso
          have hv₂_not₁ : v₂ ∉ (node v₁ lo₁ hi₁).vars := by
            intro hmem
            obtain ⟨w, hw, hwx⟩ := mem_vars_iff_exists_node.mp hmem
            exact not_lt_of_ge (var_min_of_isOrdered ha.1 hw hwx) hgt
          have hv₂_lo₂ : v₂ ∉ lo₂.vars :=
            fun h => lt_irrefl _ ((lt_of_mem_vars_children hb.1).1 v₂ h)
          have hv₂_hi₂ : v₂ ∉ hi₂.vars :=
            fun h => lt_irrefl _ ((lt_of_mem_vars_children hb.1).2 v₂ h)
          apply hb.2.1
          apply ih lo₂ hi₂ (by simp only [treeSize_node] at hsz; omega)
            ⟨hb.1.1, hb.2.2.1⟩ ⟨hb.1.2.1, hb.2.2.2⟩
          intro σ
          have h0 := hab (Function.update σ v₂ false)
          have h1 := hab (Function.update σ v₂ true)
          rw [eval_update_of_not_mem_vars hv₂_not₁] at h0 h1
          simp only [eval_node, Function.update_self, Bool.false_eq_true, ↓reduceIte] at h0 h1
          rw [eval_update_of_not_mem_vars hv₂_lo₂] at h0
          rw [eval_update_of_not_mem_vars hv₂_hi₂] at h1
          exact h0.symm.trans h1

/-- An ROBDD equals `L₀` iff it evaluates to `false` on every assignment. -/
theorem eq_leaf0_iff {πᵥ : V ≃ Fin m} {u : OBDD V} (hu : u.IsROBDD πᵥ) :
    u = leaf0 ↔ ∀ σ, u.eval σ = false := by
  constructor
  · rintro rfl σ; rfl
  · intro h; exact eq_of_eval_eq hu (isROBDD_leaf0 πᵥ) h

/-- An ROBDD equals `L₁` iff it evaluates to `true` on every assignment. -/
theorem eq_leaf1_iff {πᵥ : V ≃ Fin m} {u : OBDD V} (hu : u.IsROBDD πᵥ) :
    u = leaf1 ↔ ∀ σ, u.eval σ = true := by
  constructor
  · rintro rfl σ; rfl
  · intro h; exact eq_of_eval_eq hu (isROBDD_leaf1 πᵥ) h

/-- Every non-`L₀` ROBDD is satisfiable. -/
theorem exists_eval_true_of_ne_leaf0 {πᵥ : V ≃ Fin m} {u : OBDD V}
    (hu : u.IsROBDD πᵥ) (hne : u ≠ leaf0) : ∃ σ, u.eval σ = true := by
  by_contra h
  push Not at h
  apply hne
  exact (eq_leaf0_iff hu).mpr fun σ => Bool.eq_false_iff.mpr (h σ)

/-- Every non-`L₁` ROBDD is falsifiable. -/
theorem exists_eval_false_of_ne_leaf1 {πᵥ : V ≃ Fin m} {u : OBDD V}
    (hu : u.IsROBDD πᵥ) (hne : u ≠ leaf1) : ∃ σ, u.eval σ = false := by
  by_contra h
  push Not at h
  apply hne
  exact (eq_leaf1_iff hu).mpr fun σ => Bool.eq_true_of_not_eq_false (h σ)

/-! ### Prefix splicing, `walkTo`, and semantic variable dependence -/

/-- Splices assignment `τ` on variables with `πᵥ v < k` and assignment `ρ` on variables with
`πᵥ v ≥ k`. -/
def splice (πᵥ : V ≃ Fin m) (k : ℕ) (τ ρ : V → Bool) (v : V) : Bool :=
  if (πᵥ v : ℕ) < k then τ v else ρ v

theorem splice_eq_ite (πᵥ : V ≃ Fin m) (k : ℕ) (τ ρ : V → Bool) (v : V) :
    splice πᵥ k τ ρ v = if (πᵥ v : ℕ) < k then τ v else ρ v := by
  rw [splice]

theorem splice_of_lt (πᵥ : V ≃ Fin m) {k : ℕ} (τ ρ : V → Bool) {v : V} (hv : (πᵥ v : ℕ) < k) :
    splice πᵥ k τ ρ v = τ v := by
  simp only [splice, hv, ↓reduceIte]

theorem splice_of_ge (πᵥ : V ≃ Fin m) {k : ℕ} (τ ρ : V → Bool) {v : V} (hv : k ≤ (πᵥ v : ℕ)) :
    splice πᵥ k τ ρ v = ρ v := by
  simp only [splice, Nat.not_lt_of_ge hv, ↓reduceIte]

/-- Walks down an OBDD following `τ` on every decision node whose variable satisfies
`πᵥ v < k`, stopping at the first terminal or node with `πᵥ v ≥ k`. -/
def walkTo (πᵥ : V ≃ Fin m) (k : ℕ) (τ : V → Bool) : OBDD V → OBDD V
  | .leaf b => .leaf b
  | .node v lo hi =>
    if (πᵥ v : ℕ) < k then
      match τ v with
      | true => walkTo πᵥ k τ hi
      | false => walkTo πᵥ k τ lo
    else
      .node v lo hi

/-- The node reached by `walkTo` always lies in `Nodes(u)`. -/
theorem walkTo_mem_nodes [DecidableEq V] (πᵥ : V ≃ Fin m) (k : ℕ) (τ : V → Bool) (u : OBDD V) :
    u.walkTo πᵥ k τ ∈ u.nodes := by
  induction u with
  | leaf b => simp [walkTo]
  | node v lo hi ihlo ihhi =>
    simp only [walkTo]
    split
    · cases τ v
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ihlo)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ihhi)
    · exact Finset.mem_insert_self _ _

/-- `walkTo` computes the exact cofactor at prefix cut `k`. -/
theorem eval_walkTo {πᵥ : V ≃ Fin m} {u : OBDD V} (hu : u.IsOrdered πᵥ)
    (k : ℕ) (τ ρ : V → Bool) :
    (u.walkTo πᵥ k τ).eval ρ = u.eval (splice πᵥ k τ ρ) := by
  classical
  induction u with
  | leaf b => simp [walkTo]
  | node v lo hi ihlo ihhi =>
    simp only [walkTo]
    split_ifs with hlt
    · cases htv : τ v
      · rw [ihlo hu.1]
        simp only [eval_node, splice, hlt, ↓reduceIte, htv, Bool.false_eq_true]
      · rw [ihhi hu.2.1]
        simp only [eval_node, splice, hlt, ↓reduceIte, htv]
    · apply eval_congr
      intro y hy
      have hvy : πᵥ v ≤ πᵥ y := by
        obtain ⟨w, hw, hwy⟩ := mem_vars_iff_exists_node.mp hy
        exact var_min_of_isOrdered hu hw hwy
      have hge : ¬ (πᵥ y : ℕ) < k := by
        have h1 : (πᵥ v : ℕ) ≤ (πᵥ y : ℕ) := hvy
        omega
      simp [splice, hge]

/-- Updating `τ` at a variable not occurring in `u` does not affect `walkTo`. -/
private theorem walkTo_update_of_not_mem_vars [DecidableEq V] (πᵥ : V ≃ Fin m) (k : ℕ)
    {u : OBDD V} {x : V} (hx : x ∉ u.vars) (τ : V → Bool) (b : Bool) :
    u.walkTo πᵥ k (Function.update τ x b) = u.walkTo πᵥ k τ := by
  induction u with
  | leaf c => simp [walkTo]
  | node v lo hi ihlo ihhi =>
    have hxv : v ≠ x := fun h => hx (by simp [h])
    have hxlo : x ∉ lo.vars := fun h => hx (by simp [h])
    have hxhi : x ∉ hi.vars := fun h => hx (by simp [h])
    simp only [walkTo, Function.update_of_ne hxv]
    split_ifs with hlt
    · cases τ v
      · exact ihlo hxlo
      · exact ihhi hxhi
    · rfl

/-- Every internal node `w ∈ u.nodes` with `Var(w) = v` is reached from `u` by `walkTo` at
level `πᵥ v` under some prefix assignment `τ`. -/
theorem exists_walkTo_eq_of_mem_nodes [DecidableEq V] {πᵥ : V ≃ Fin m} {u w : OBDD V}
    (hu : u.IsOrdered πᵥ) (hw : w ∈ u.nodes) {v : V} (hv : w.var? = some v) :
    ∃ τ : V → Bool, u.walkTo πᵥ (πᵥ v) τ = w := by
  induction u with
  | leaf b =>
    simp only [nodes_leaf, Finset.mem_singleton] at hw
    subst hw
    simp at hv
  | node x lo hi ihlo ihhi =>
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with rfl | hlo | hhi
    · simp only [var?_node, Option.some.injEq] at hv
      subst hv
      exact ⟨fun _ => false, by simp [walkTo]⟩
    · have hlt : πᵥ x < πᵥ v :=
        (lt_of_mem_vars_children hu).1 v (mem_vars_iff_exists_node.mpr ⟨w, hlo, hv⟩)
      have hxlo : x ∉ lo.vars := fun h => lt_irrefl _ ((lt_of_mem_vars_children hu).1 x h)
      obtain ⟨τ, hτ⟩ := ihlo hu.1 hlo
      refine ⟨Function.update τ x false, ?_⟩
      simp only [walkTo, Fin.val_fin_lt.mpr hlt, ↓reduceIte, Function.update_self]
      rw [walkTo_update_of_not_mem_vars πᵥ (πᵥ v) hxlo τ false, hτ]
    · have hlt : πᵥ x < πᵥ v :=
        (lt_of_mem_vars_children hu).2 v (mem_vars_iff_exists_node.mpr ⟨w, hhi, hv⟩)
      have hxhi : x ∉ hi.vars := fun h => lt_irrefl _ ((lt_of_mem_vars_children hu).2 x h)
      obtain ⟨τ, hτ⟩ := ihhi hu.2.1 hhi
      refine ⟨Function.update τ x true, ?_⟩
      simp only [walkTo, Fin.val_fin_lt.mpr hlt, ↓reduceIte, Function.update_self]
      rw [walkTo_update_of_not_mem_vars πᵥ (πᵥ v) hxhi τ true, hτ]

/-- For an ROBDD `u`, a variable `v` appears in `u.vars` iff `u.eval` semantically depends on
`v`. -/
theorem mem_vars_iff_depends [DecidableEq V] {πᵥ : V ≃ Fin m} {u : OBDD V}
    (hu : u.IsROBDD πᵥ) (v : V) :
    v ∈ u.vars ↔ ∃ σ : V → Bool, u.eval (Function.update σ v false) ≠
      u.eval (Function.update σ v true) := by
  constructor
  · intro hv
    obtain ⟨w, hw, hvw⟩ := mem_vars_iff_exists_node.mp hv
    cases w with
    | leaf b => simp at hvw
    | node x lo hi =>
      simp only [var?_node, Option.some.injEq] at hvw
      subst hvw
      obtain ⟨τ, hτ⟩ := exists_walkTo_eq_of_mem_nodes hu.1 hw rfl
      have hw_robdd : (node x lo hi).IsROBDD πᵥ := isROBDD_of_mem_nodes hu hw
      have hne_eval : ¬ ∀ ρ, lo.eval ρ = hi.eval ρ := fun hall =>
        hw_robdd.2.1 (eq_of_eval_eq ⟨hw_robdd.1.1, hw_robdd.2.2.1⟩
          ⟨hw_robdd.1.2.1, hw_robdd.2.2.2⟩ hall)
      push Not at hne_eval
      obtain ⟨ρ, hρ⟩ := hne_eval
      have hxlo : x ∉ lo.vars := fun h => lt_irrefl _ ((lt_of_mem_vars_children hw_robdd.1).1 x h)
      have hxhi : x ∉ hi.vars := fun h => lt_irrefl _ ((lt_of_mem_vars_children hw_robdd.1).2 x h)
      refine ⟨splice πᵥ (πᵥ x) τ ρ, ?_⟩
      have hupd : ∀ b : Bool,
          Function.update (splice πᵥ (πᵥ x) τ ρ) x b =
            splice πᵥ (πᵥ x) τ (Function.update ρ x b) := by
        intro b
        funext y
        by_cases hyx : y = x
        · subst hyx; simp [splice]
        · simp [Function.update_of_ne hyx, splice]
      rw [hupd false, hupd true, ← eval_walkTo hu.1, ← eval_walkTo hu.1, hτ]
      simp only [eval_node, Function.update_self, Bool.false_eq_true, ↓reduceIte]
      rw [eval_update_of_not_mem_vars hxlo, eval_update_of_not_mem_vars hxhi]
      exact hρ
  · rintro ⟨σ, hσ⟩
    by_contra hnot
    rw [eval_update_of_not_mem_vars hnot, eval_update_of_not_mem_vars hnot] at hσ
    exact hσ rfl

/-! ### Bucket variable `BVar(u)` (`main.tex:240-246`) -/

/-- The `π_b`-index of the minimum variable in `Nodes(u)` for a non-terminal OBDD `u`. -/
def bvarIdx [DecidableEq V] (π_b : V ≃ Fin m) (u : OBDD V) (h : u.vars.Nonempty) : Fin m :=
  (u.vars.image π_b).min' (h.image π_b)

/-- The bucket variable `BVar(u)` (`main.tex:240-246`): the unique minimum variable according to
`π_b` among all variables of nodes in `Nodes(u)`. -/
def bvar [DecidableEq V] (π_b : V ≃ Fin m) (u : OBDD V) (h : u.vars.Nonempty) : V :=
  π_b.symm (bvarIdx π_b u h)

/-- Optional bucket variable `BVar(u)`, returning `none` for constant terminals `L₀`, `L₁`. -/
def bvar? [DecidableEq V] (π_b : V ≃ Fin m) (u : OBDD V) : Option V :=
  if h : u.vars.Nonempty then some (bvar π_b u h) else none

theorem bvar?_of_nonempty [DecidableEq V] (π_b : V ≃ Fin m) {u : OBDD V}
    (h : u.vars.Nonempty) : u.bvar? π_b = some (u.bvar π_b h) := by
  simp [bvar?, h]

@[simp] theorem apply_bvar [DecidableEq V] (π_b : V ≃ Fin m) (u : OBDD V) (h : u.vars.Nonempty) :
    π_b (bvar π_b u h) = bvarIdx π_b u h :=
  π_b.apply_symm_apply _

theorem bvar_mem_vars [DecidableEq V] (π_b : V ≃ Fin m) (u : OBDD V) (h : u.vars.Nonempty) :
    bvar π_b u h ∈ u.vars := by
  have hmem : bvarIdx π_b u h ∈ u.vars.image π_b := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
  have : bvar π_b u h = y := π_b.injective (by rw [apply_bvar, hyEq])
  rwa [this]

theorem bvar_le_of_mem_vars [DecidableEq V] (π_b : V ≃ Fin m) (u : OBDD V) (h : u.vars.Nonempty)
    {y : V} (hy : y ∈ u.vars) : π_b (bvar π_b u h) ≤ π_b y := by
  rw [apply_bvar]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem π_b hy)

/-- **Section 2 `BVar` characterization (`main.tex:242-246`)**: `BVar(u) = xᵢ` iff
1) some node `v ∈ Nodes(u)` has `Var(v) = xᵢ`, and
2) every node `w ∈ Nodes(u)` with `Var(w) = xⱼ` satisfies `π_b(xᵢ) ≤ π_b(xⱼ)`. -/
theorem bvar_spec [DecidableEq V] (π_b : V ≃ Fin m) (u : OBDD V) (h : u.vars.Nonempty) (x : V) :
    bvar π_b u h = x ↔
      (∃ v ∈ u.nodes, v.var? = some x) ∧
        (∀ w ∈ u.nodes, ∀ y, w.var? = some y → π_b x ≤ π_b y) := by
  constructor
  · rintro rfl
    exact ⟨mem_vars_iff_exists_node.mp (bvar_mem_vars π_b u h), fun w hw y hy =>
      bvar_le_of_mem_vars π_b u h (mem_vars_iff_exists_node.mpr ⟨w, hw, hy⟩)⟩
  · rintro ⟨hx_node, hmin⟩
    have hx_vars : x ∈ u.vars := mem_vars_iff_exists_node.mpr hx_node
    have hle1 : π_b (bvar π_b u h) ≤ π_b x := bvar_le_of_mem_vars π_b u h hx_vars
    obtain ⟨v, hv, hvb⟩ := mem_vars_iff_exists_node.mp (bvar_mem_vars π_b u h)
    have hle2 : π_b x ≤ π_b (bvar π_b u h) := hmin v hv _ hvb
    exact π_b.injective (le_antisymm hle1 hle2)

/-- **Same-ordering `BVar` simplification (`main.tex:287-288`)**: when `πᵥ = π_b`, every
non-terminal ordered node `u = node v lo hi` satisfies `BVar(u) = Var(u)`. -/
theorem bvar_eq_var_of_same_order [DecidableEq V] {πᵥ : V ≃ Fin m} {v : V} {lo hi : OBDD V}
    (hu : (node v lo hi).IsOrdered πᵥ) (h : (node v lo hi).vars.Nonempty) :
    bvar πᵥ (node v lo hi) h = v :=
  (bvar_spec πᵥ (node v lo hi) h v).mpr
    ⟨⟨node v lo hi, self_mem_nodes _, rfl⟩, fun _ hw _ hy => var_min_of_isOrdered hu hw hy⟩

/-! ### Canonical ROBDD constructors and Boolean operations -/

/-- Bryant's reduced node constructor: collapses redundant nodes with `lo = hi`. -/
def mkNode [DecidableEq V] (v : V) (lo hi : OBDD V) : OBDD V :=
  if lo = hi then lo else .node v lo hi

@[simp] theorem eval_mkNode [DecidableEq V] (v : V) (lo hi : OBDD V) (σ : V → Bool) :
    (mkNode v lo hi).eval σ = if σ v then hi.eval σ else lo.eval σ := by
  unfold mkNode
  by_cases h : lo = hi
  · subst h; simp
  · simp [h]

theorem vars_mkNode_subset [DecidableEq V] (v : V) (lo hi : OBDD V) :
    (mkNode v lo hi).vars ⊆ insert v (lo.vars ∪ hi.vars) := by
  unfold mkNode
  split_ifs
  · exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  · exact Finset.Subset.refl _

theorem isROBDD_mkNode [DecidableEq V] {πᵥ : V ≃ Fin m} {v : V} {lo hi : OBDD V}
    (hlo : lo.IsROBDD πᵥ) (hhi : hi.IsROBDD πᵥ)
    (hltlo : ∀ w ∈ lo.vars, πᵥ v < πᵥ w) (hlthi : ∀ w ∈ hi.vars, πᵥ v < πᵥ w) :
    (mkNode v lo hi).IsROBDD πᵥ := by
  unfold mkNode
  split_ifs with h
  · exact hlo
  · exact ⟨isOrdered_node_iff_vars.mpr ⟨hlo.1, hhi.1, hltlo, hlthi⟩, ⟨h, hlo.2, hhi.2⟩⟩

/-- Restricting an OBDD by setting variable `x` to Boolean constant `b`. -/
def restrict [DecidableEq V] (x : V) (b : Bool) : OBDD V → OBDD V
  | .leaf c => .leaf c
  | .node v lo hi =>
    if v = x then
      if b then hi else lo
    else
      mkNode v (restrict x b lo) (restrict x b hi)

theorem vars_restrict_subset [DecidableEq V] (x : V) (b : Bool) (u : OBDD V)
    {πᵥ : V ≃ Fin m} (hu : u.IsOrdered πᵥ) :
    (u.restrict x b).vars ⊆ u.vars.erase x := by
  induction u with
  | leaf c => simp [restrict]
  | node v lo hi ihlo ihhi =>
    simp only [restrict]
    obtain ⟨hltlo, hlthi⟩ := lt_of_mem_vars_children hu
    split_ifs with hvx hb
    · subst hvx
      intro y hy
      exact Finset.mem_erase.mpr
        ⟨(hlthi y hy).ne' ∘ congrArg πᵥ, by simp [hy]⟩
    · subst hvx
      intro y hy
      exact Finset.mem_erase.mpr
        ⟨(hltlo y hy).ne' ∘ congrArg πᵥ, by simp [hy]⟩
    · refine (vars_mkNode_subset v _ _).trans ?_
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_union] at hy
      rcases hy with rfl | h1 | h2
      · exact Finset.mem_erase.mpr ⟨hvx, by simp⟩
      · have h1' := ihlo hu.1 h1
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h1').1,
          by simp [(Finset.mem_erase.mp h1').2]⟩
      · have h2' := ihhi hu.2.1 h2
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h2').1,
          by simp [(Finset.mem_erase.mp h2').2]⟩

theorem isROBDD_restrict [DecidableEq V] {πᵥ : V ≃ Fin m} (x : V) (b : Bool) {u : OBDD V}
    (hu : u.IsROBDD πᵥ) : (u.restrict x b).IsROBDD πᵥ := by
  induction u with
  | leaf c => exact isROBDD_leaf πᵥ c
  | node v lo hi ihlo ihhi =>
    simp only [restrict]
    obtain ⟨hltlo, hlthi⟩ := lt_of_mem_vars_children hu.1
    split_ifs with hvx hb
    · exact ⟨hu.1.2.1, hu.2.2.2⟩
    · exact ⟨hu.1.1, hu.2.2.1⟩
    · refine isROBDD_mkNode (ihlo ⟨hu.1.1, hu.2.2.1⟩) (ihhi ⟨hu.1.2.1, hu.2.2.2⟩) ?_ ?_
      · intro w hw
        exact hltlo w (Finset.mem_of_mem_erase (vars_restrict_subset x b lo hu.1.1 hw))
      · intro w hw
        exact hlthi w (Finset.mem_of_mem_erase (vars_restrict_subset x b hi hu.1.2.1 hw))

theorem eval_restrict [DecidableEq V] {πᵥ : V ≃ Fin m} (x : V) (b : Bool) {u : OBDD V}
    (hu : u.IsOrdered πᵥ) (σ : V → Bool) :
    (u.restrict x b).eval σ = u.eval (Function.update σ x b) := by
  induction u with
  | leaf c => rfl
  | node v lo hi ihlo ihhi =>
    simp only [restrict]
    obtain ⟨hltlo, hlthi⟩ := lt_of_mem_vars_children hu
    split_ifs with hvx hb
    · subst hvx; subst hb
      simp only [eval_node, Function.update_self, ↓reduceIte]
      have hvhi : v ∉ hi.vars := fun h => lt_irrefl _ (hlthi v h)
      exact (eval_update_of_not_mem_vars hvhi σ true).symm
    · subst hvx
      have hbf : b = false := Bool.eq_false_iff.mpr hb
      subst hbf
      simp only [eval_node, Function.update_self, Bool.false_eq_true, ↓reduceIte]
      have hvlo : v ∉ lo.vars := fun h => lt_irrefl _ (hltlo v h)
      exact (eval_update_of_not_mem_vars hvlo σ false).symm
    · simp only [eval_mkNode, eval_node, Function.update_of_ne hvx]
      rw [ihlo hu.1, ihhi hu.2.1]

/-- Restricting an ordered node `node x lo hi` at its own root variable returns `hi` on `true`
and `lo` on `false`. -/
@[simp] theorem restrict_node_self [DecidableEq V] (x : V) (b : Bool) (lo hi : OBDD V) :
    (node x lo hi).restrict x b = if b then hi else lo := by
  simp [restrict]

/-- Bryant's `Apply` operator combining two ROBDDs pointwise by a binary Boolean connective `op`
under variable ordering `πᵥ`. -/
def apply [DecidableEq V] (πᵥ : V ≃ Fin m) (op : Bool → Bool → Bool) :
    OBDD V → OBDD V → OBDD V
  | .leaf a, .leaf b => .leaf (op a b)
  | .leaf a, .node v lo hi =>
    mkNode v (apply πᵥ op (.leaf a) lo) (apply πᵥ op (.leaf a) hi)
  | .node v lo hi, .leaf b =>
    mkNode v (apply πᵥ op lo (.leaf b)) (apply πᵥ op hi (.leaf b))
  | .node v₁ lo₁ hi₁, .node v₂ lo₂ hi₂ =>
    if v₁ = v₂ then
      mkNode v₁ (apply πᵥ op lo₁ lo₂) (apply πᵥ op hi₁ hi₂)
    else if πᵥ v₁ < πᵥ v₂ then
      mkNode v₁ (apply πᵥ op lo₁ (.node v₂ lo₂ hi₂)) (apply πᵥ op hi₁ (.node v₂ lo₂ hi₂))
    else
      mkNode v₂ (apply πᵥ op (.node v₁ lo₁ hi₁) lo₂) (apply πᵥ op (.node v₁ lo₁ hi₁) hi₂)
termination_by u₁ u₂ => u₁.treeSize + u₂.treeSize
decreasing_by all_goals (simp only [treeSize_leaf, treeSize_node]; omega)

theorem vars_apply_subset [DecidableEq V] (πᵥ : V ≃ Fin m) (op : Bool → Bool → Bool) :
    ∀ u₁ u₂ : OBDD V, (apply πᵥ op u₁ u₂).vars ⊆ u₁.vars ∪ u₂.vars
  | .leaf a, .leaf b => by simp [apply]
  | .leaf a, .node v lo hi => by
    rw [apply]
    refine (vars_mkNode_subset v _ _).trans ?_
    have h1 := vars_apply_subset πᵥ op (.leaf a) lo
    have h2 := vars_apply_subset πᵥ op (.leaf a) hi
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with rfl | hlo | hhi
    · simp
    · have hmem := h1 hlo
      simp only [vars_leaf, Finset.empty_union] at hmem
      simp [hmem]
    · have hmem := h2 hhi
      simp only [vars_leaf, Finset.empty_union] at hmem
      simp [hmem]
  | .node v lo hi, .leaf b => by
    rw [apply]
    refine (vars_mkNode_subset v _ _).trans ?_
    have h1 := vars_apply_subset πᵥ op lo (.leaf b)
    have h2 := vars_apply_subset πᵥ op hi (.leaf b)
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with rfl | hlo | hhi
    · simp
    · have hmem := h1 hlo
      simp only [vars_leaf, Finset.union_empty] at hmem
      simp [hmem]
    · have hmem := h2 hhi
      simp only [vars_leaf, Finset.union_empty] at hmem
      simp [hmem]
  | .node v₁ lo₁ hi₁, .node v₂ lo₂ hi₂ => by
    rw [apply]
    split_ifs with heq hlt
    · subst heq
      refine (vars_mkNode_subset v₁ _ _).trans ?_
      have h1 := vars_apply_subset πᵥ op lo₁ lo₂
      have h2 := vars_apply_subset πᵥ op hi₁ hi₂
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_union] at hy
      rcases hy with rfl | hlo | hhi
      · simp
      · rcases Finset.mem_union.mp (h1 hlo) with h | h <;> simp [h]
      · rcases Finset.mem_union.mp (h2 hhi) with h | h <;> simp [h]
    · refine (vars_mkNode_subset v₁ _ _).trans ?_
      have h1 := vars_apply_subset πᵥ op lo₁ (.node v₂ lo₂ hi₂)
      have h2 := vars_apply_subset πᵥ op hi₁ (.node v₂ lo₂ hi₂)
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_union] at hy
      rcases hy with rfl | hlo | hhi
      · simp
      · rcases Finset.mem_union.mp (h1 hlo) with h | h
        · simp [h]
        · exact Finset.mem_union_right _ h
      · rcases Finset.mem_union.mp (h2 hhi) with h | h
        · simp [h]
        · exact Finset.mem_union_right _ h
    · refine (vars_mkNode_subset v₂ _ _).trans ?_
      have h1 := vars_apply_subset πᵥ op (.node v₁ lo₁ hi₁) lo₂
      have h2 := vars_apply_subset πᵥ op (.node v₁ lo₁ hi₁) hi₂
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_union] at hy
      rcases hy with rfl | hlo | hhi
      · simp
      · rcases Finset.mem_union.mp (h1 hlo) with h | h
        · exact Finset.mem_union_left _ h
        · simp [h]
      · rcases Finset.mem_union.mp (h2 hhi) with h | h
        · exact Finset.mem_union_left _ h
        · simp [h]
termination_by u₁ u₂ => u₁.treeSize + u₂.treeSize
decreasing_by all_goals (simp only [treeSize_leaf, treeSize_node]; omega)

theorem isROBDD_apply [DecidableEq V] (πᵥ : V ≃ Fin m) (op : Bool → Bool → Bool) :
    ∀ {u₁ u₂ : OBDD V}, u₁.IsROBDD πᵥ → u₂.IsROBDD πᵥ → (apply πᵥ op u₁ u₂).IsROBDD πᵥ
  | .leaf a, .leaf b, _, _ => by rw [apply]; exact isROBDD_leaf πᵥ _
  | .leaf a, .node v lo hi, hu₁, hu₂ => by
    rw [apply]
    obtain ⟨hltlo, hlthi⟩ := lt_of_mem_vars_children hu₂.1
    refine isROBDD_mkNode
      (isROBDD_apply πᵥ op hu₁ ⟨hu₂.1.1, hu₂.2.2.1⟩)
      (isROBDD_apply πᵥ op hu₁ ⟨hu₂.1.2.1, hu₂.2.2.2⟩) ?_ ?_
    · intro w hw
      have hmem := vars_apply_subset πᵥ op (.leaf a) lo hw
      simp only [vars_leaf, Finset.empty_union] at hmem
      exact hltlo w hmem
    · intro w hw
      have hmem := vars_apply_subset πᵥ op (.leaf a) hi hw
      simp only [vars_leaf, Finset.empty_union] at hmem
      exact hlthi w hmem
  | .node v lo hi, .leaf b, hu₁, hu₂ => by
    rw [apply]
    obtain ⟨hltlo, hlthi⟩ := lt_of_mem_vars_children hu₁.1
    refine isROBDD_mkNode
      (isROBDD_apply πᵥ op ⟨hu₁.1.1, hu₁.2.2.1⟩ hu₂)
      (isROBDD_apply πᵥ op ⟨hu₁.1.2.1, hu₁.2.2.2⟩ hu₂) ?_ ?_
    · intro w hw
      have hmem := vars_apply_subset πᵥ op lo (.leaf b) hw
      simp only [vars_leaf, Finset.union_empty] at hmem
      exact hltlo w hmem
    · intro w hw
      have hmem := vars_apply_subset πᵥ op hi (.leaf b) hw
      simp only [vars_leaf, Finset.union_empty] at hmem
      exact hlthi w hmem
  | .node v₁ lo₁ hi₁, .node v₂ lo₂ hi₂, hu₁, hu₂ => by
    rw [apply]
    obtain ⟨hltlo₁, hlthi₁⟩ := lt_of_mem_vars_children hu₁.1
    obtain ⟨hltlo₂, hlthi₂⟩ := lt_of_mem_vars_children hu₂.1
    split_ifs with heq hlt
    · subst heq
      refine isROBDD_mkNode
        (isROBDD_apply πᵥ op ⟨hu₁.1.1, hu₁.2.2.1⟩ ⟨hu₂.1.1, hu₂.2.2.1⟩)
        (isROBDD_apply πᵥ op ⟨hu₁.1.2.1, hu₁.2.2.2⟩ ⟨hu₂.1.2.1, hu₂.2.2.2⟩) ?_ ?_
      · intro w hw
        rcases Finset.mem_union.mp (vars_apply_subset πᵥ op lo₁ lo₂ hw) with h | h
        · exact hltlo₁ w h
        · exact hltlo₂ w h
      · intro w hw
        rcases Finset.mem_union.mp (vars_apply_subset πᵥ op hi₁ hi₂ hw) with h | h
        · exact hlthi₁ w h
        · exact hlthi₂ w h
    · refine isROBDD_mkNode
        (isROBDD_apply πᵥ op ⟨hu₁.1.1, hu₁.2.2.1⟩ hu₂)
        (isROBDD_apply πᵥ op ⟨hu₁.1.2.1, hu₁.2.2.2⟩ hu₂) ?_ ?_
      · intro w hw
        rcases Finset.mem_union.mp (vars_apply_subset πᵥ op lo₁ (.node v₂ lo₂ hi₂) hw) with h | h
        · exact hltlo₁ w h
        · obtain ⟨x, hx, hxw⟩ := mem_vars_iff_exists_node.mp h
          exact hlt.trans_le (var_min_of_isOrdered hu₂.1 hx hxw)
      · intro w hw
        rcases Finset.mem_union.mp (vars_apply_subset πᵥ op hi₁ (.node v₂ lo₂ hi₂) hw) with h | h
        · exact hlthi₁ w h
        · obtain ⟨x, hx, hxw⟩ := mem_vars_iff_exists_node.mp h
          exact hlt.trans_le (var_min_of_isOrdered hu₂.1 hx hxw)
    · have hgt : πᵥ v₂ < πᵥ v₁ := lt_of_le_of_ne (le_of_not_gt hlt)
        (fun h => heq (πᵥ.injective h.symm))
      refine isROBDD_mkNode
        (isROBDD_apply πᵥ op hu₁ ⟨hu₂.1.1, hu₂.2.2.1⟩)
        (isROBDD_apply πᵥ op hu₁ ⟨hu₂.1.2.1, hu₂.2.2.2⟩) ?_ ?_
      · intro w hw
        rcases Finset.mem_union.mp (vars_apply_subset πᵥ op (.node v₁ lo₁ hi₁) lo₂ hw) with h | h
        · obtain ⟨x, hx, hxw⟩ := mem_vars_iff_exists_node.mp h
          exact hgt.trans_le (var_min_of_isOrdered hu₁.1 hx hxw)
        · exact hltlo₂ w h
      · intro w hw
        rcases Finset.mem_union.mp (vars_apply_subset πᵥ op (.node v₁ lo₁ hi₁) hi₂ hw) with h | h
        · obtain ⟨x, hx, hxw⟩ := mem_vars_iff_exists_node.mp h
          exact hgt.trans_le (var_min_of_isOrdered hu₁.1 hx hxw)
        · exact hlthi₂ w h
termination_by u₁ u₂ => u₁.treeSize + u₂.treeSize
decreasing_by all_goals (simp only [treeSize_leaf, treeSize_node]; omega)

theorem eval_apply [DecidableEq V] (πᵥ : V ≃ Fin m) (op : Bool → Bool → Bool) :
    ∀ (u₁ u₂ : OBDD V) (σ : V → Bool), (apply πᵥ op u₁ u₂).eval σ = op (u₁.eval σ) (u₂.eval σ)
  | .leaf a, .leaf b, _ => by rw [apply]; rfl
  | .leaf a, .node v lo hi, σ => by
    rw [apply, eval_mkNode, eval_apply πᵥ op (.leaf a) lo, eval_apply πᵥ op (.leaf a) hi]
    simp only [eval_node]
    split <;> rfl
  | .node v lo hi, .leaf b, σ => by
    rw [apply, eval_mkNode, eval_apply πᵥ op lo (.leaf b), eval_apply πᵥ op hi (.leaf b)]
    simp only [eval_node]
    split <;> rfl
  | .node v₁ lo₁ hi₁, .node v₂ lo₂ hi₂, σ => by
    rw [apply]
    split_ifs with heq hlt
    · subst heq
      rw [eval_mkNode, eval_apply πᵥ op lo₁ lo₂, eval_apply πᵥ op hi₁ hi₂]
      simp only [eval_node]
      split <;> rfl
    · rw [eval_mkNode, eval_apply πᵥ op lo₁ (.node v₂ lo₂ hi₂),
        eval_apply πᵥ op hi₁ (.node v₂ lo₂ hi₂)]
      simp only [eval_node]
      split <;> rfl
    · rw [eval_mkNode, eval_apply πᵥ op (.node v₁ lo₁ hi₁) lo₂,
        eval_apply πᵥ op (.node v₁ lo₁ hi₁) hi₂]
      simp only [eval_node]
      split <;> rfl
termination_by u₁ u₂ => u₁.treeSize + u₂.treeSize
decreasing_by all_goals (simp only [treeSize_leaf, treeSize_node]; omega)

/-- Conjunction of two ROBDDs under ordering `πᵥ`. -/
def and [DecidableEq V] (πᵥ : V ≃ Fin m) (u₁ u₂ : OBDD V) : OBDD V :=
  apply πᵥ (· && ·) u₁ u₂

/-- Disjunction of two ROBDDs under ordering `πᵥ`. -/
def or [DecidableEq V] (πᵥ : V ≃ Fin m) (u₁ u₂ : OBDD V) : OBDD V :=
  apply πᵥ (· || ·) u₁ u₂

theorem isROBDD_and [DecidableEq V] {πᵥ : V ≃ Fin m} {u₁ u₂ : OBDD V}
    (hu₁ : u₁.IsROBDD πᵥ) (hu₂ : u₂.IsROBDD πᵥ) : (and πᵥ u₁ u₂).IsROBDD πᵥ :=
  isROBDD_apply πᵥ _ hu₁ hu₂

theorem isROBDD_or [DecidableEq V] {πᵥ : V ≃ Fin m} {u₁ u₂ : OBDD V}
    (hu₁ : u₁.IsROBDD πᵥ) (hu₂ : u₂.IsROBDD πᵥ) : (or πᵥ u₁ u₂).IsROBDD πᵥ :=
  isROBDD_apply πᵥ _ hu₁ hu₂

@[simp] theorem eval_and [DecidableEq V] (πᵥ : V ≃ Fin m) (u₁ u₂ : OBDD V) (σ : V → Bool) :
    (and πᵥ u₁ u₂).eval σ = (u₁.eval σ && u₂.eval σ) :=
  eval_apply πᵥ (· && ·) u₁ u₂ σ

@[simp] theorem eval_or [DecidableEq V] (πᵥ : V ≃ Fin m) (u₁ u₂ : OBDD V) (σ : V → Bool) :
    (or πᵥ u₁ u₂).eval σ = (u₁.eval σ || u₂.eval σ) :=
  eval_apply πᵥ (· || ·) u₁ u₂ σ

theorem vars_and_subset [DecidableEq V] (πᵥ : V ≃ Fin m) (u₁ u₂ : OBDD V) :
    (and πᵥ u₁ u₂).vars ⊆ u₁.vars ∪ u₂.vars :=
  vars_apply_subset πᵥ _ u₁ u₂

theorem vars_or_subset [DecidableEq V] (πᵥ : V ≃ Fin m) (u₁ u₂ : OBDD V) :
    (or πᵥ u₁ u₂).vars ⊆ u₁.vars ∪ u₂.vars :=
  vars_apply_subset πᵥ _ u₁ u₂

/-- Existential quantification `∃ x. u` computed as `u[x ↦ 0] ∨ u[x ↦ 1]` (`main.tex:294-297`). -/
def existsVar [DecidableEq V] (πᵥ : V ≃ Fin m) (x : V) (u : OBDD V) : OBDD V :=
  or πᵥ (u.restrict x false) (u.restrict x true)

theorem isROBDD_existsVar [DecidableEq V] {πᵥ : V ≃ Fin m} (x : V) {u : OBDD V}
    (hu : u.IsROBDD πᵥ) : (existsVar πᵥ x u).IsROBDD πᵥ :=
  isROBDD_or (isROBDD_restrict x false hu) (isROBDD_restrict x true hu)

theorem eval_existsVar [DecidableEq V] {πᵥ : V ≃ Fin m} (x : V) {u : OBDD V}
    (hu : u.IsOrdered πᵥ) (σ : V → Bool) :
    (existsVar πᵥ x u).eval σ = true ↔ ∃ b : Bool, u.eval (Function.update σ x b) = true := by
  simp only [existsVar, eval_or, eval_restrict x false hu, eval_restrict x true hu,
    Bool.or_eq_true, Bool.exists_bool]

theorem vars_existsVar_subset [DecidableEq V] {πᵥ : V ≃ Fin m} (x : V) {u : OBDD V}
    (hu : u.IsOrdered πᵥ) : (existsVar πᵥ x u).vars ⊆ u.vars.erase x :=
  (vars_or_subset πᵥ _ _).trans
    (Finset.union_subset (vars_restrict_subset x false u hu) (vars_restrict_subset x true u hu))

/-- **Same-ordering existential quantification simplification (`main.tex:288-291`)**: when
quantifying a decision node `u = node x lo hi` by its own root variable `x`, the result is the
disjunction of its two children `lo ∨ hi`. -/
theorem existsVar_root_eq_or_children [DecidableEq V] (πᵥ : V ≃ Fin m) (x : V) (lo hi : OBDD V) :
    existsVar πᵥ x (node x lo hi) = or πᵥ lo hi := by
  simp [existsVar]

/-- **Bucket advancement guarantee for existential quantification (`main.tex:264-265`)**:
if `u` is a non-terminal ROBDD in bucket `B[x]` (`BVar(u) = x`), then `v = ∃ x. u` is never
`L₀`, and if `v ≠ L₁` then `π_b(BVar(v)) > π_b(x)`. -/
theorem existsVar_ne_leaf0 [DecidableEq V] {πᵥ : V ≃ Fin m} {u : OBDD V}
    (hu : u.IsROBDD πᵥ) (hne : u ≠ leaf0) (x : V) : existsVar πᵥ x u ≠ leaf0 := by
  obtain ⟨σ, hσ⟩ := exists_eval_true_of_ne_leaf0 hu hne
  intro heq
  have hv : (existsVar πᵥ x u).eval σ = false := by rw [heq]; rfl
  have ht : (existsVar πᵥ x u).eval σ = true :=
    (eval_existsVar x hu.1 σ).mpr ⟨σ x, by simpa using hσ⟩
  exact Bool.false_ne_true (hv.symm.trans ht)

/-- **Bucket advancement inequality (`main.tex:264-265`)**: if `u` has `BVar(u) = x` and
`v = ∃ x. u` is non-terminal (`v ≠ L₁`), then `π_b(x) < π_b(BVar(v))`. -/
theorem bvar_existsVar_gt [DecidableEq V] {πᵥ π_b : V ≃ Fin m} {u : OBDD V}
    (hu : u.IsOrdered πᵥ) (hu_ne : u.vars.Nonempty)
    {x : V} (hx : bvar π_b u hu_ne = x)
    (hv_ne : (existsVar πᵥ x u).vars.Nonempty) :
    π_b x < π_b (bvar π_b (existsVar πᵥ x u) hv_ne) := by
  subst hx
  have hmem := vars_existsVar_subset (bvar π_b u hu_ne) hu (bvar_mem_vars π_b _ hv_ne)
  obtain ⟨hne, hmem_u⟩ := Finset.mem_erase.mp hmem
  have hle : π_b (bvar π_b u hu_ne) ≤ π_b (bvar π_b (existsVar πᵥ (bvar π_b u hu_ne) u) hv_ne) :=
    bvar_le_of_mem_vars π_b u hu_ne hmem_u
  exact lt_of_le_of_ne hle (fun h => hne (π_b.injective h.symm))

/-- The conjunction of two non-terminal ROBDDs is never `L₁`. -/
theorem and_ne_leaf1 [DecidableEq V] {πᵥ : V ≃ Fin m} {u₁ u₂ : OBDD V}
    (hu₁ : u₁.IsROBDD πᵥ) (hne₁ : u₁ ≠ leaf1) : and πᵥ u₁ u₂ ≠ leaf1 := by
  obtain ⟨σ, hσ⟩ := exists_eval_false_of_ne_leaf1 hu₁ hne₁
  intro heq
  have h1 : (and πᵥ u₁ u₂).eval σ = true := by rw [heq]; rfl
  rw [eval_and, hσ] at h1
  simp at h1

/-- **Conjunction bucket non-regression guarantee (`main.tex:275-276`)**: if `u₁, u₂` both lie
in bucket `B[x]` (`BVar(u₁) = BVar(u₂) = x`) and `w = u₁ ∧ u₂` is non-terminal (`w ≠ L₀`),
then `π_b(x) ≤ π_b(BVar(w))`. -/
theorem bvar_and_ge [DecidableEq V] {πᵥ π_b : V ≃ Fin m} {u₁ u₂ : OBDD V}
    (h₁ : u₁.vars.Nonempty) (h₂ : u₂.vars.Nonempty)
    {x : V} (hx₁ : bvar π_b u₁ h₁ = x) (hx₂ : bvar π_b u₂ h₂ = x)
    (hw : (and πᵥ u₁ u₂).vars.Nonempty) :
    π_b x ≤ π_b (bvar π_b (and πᵥ u₁ u₂) hw) := by
  have hmem := vars_and_subset πᵥ u₁ u₂ (bvar_mem_vars π_b _ hw)
  rcases Finset.mem_union.mp hmem with hmem₁ | hmem₂
  · rw [← hx₁]; exact bvar_le_of_mem_vars π_b u₁ h₁ hmem₁
  · rw [← hx₂]; exact bvar_le_of_mem_vars π_b u₂ h₂ hmem₂

/-! ### Converting literals and CNF clauses to ROBDDs (`main.tex:252-254`) -/

/-- The ROBDD representing a single literal `(v, polarity)`. -/
def ofLiteral (l : Literal V) : OBDD V :=
  if l.2 then .node l.1 leaf0 leaf1 else .node l.1 leaf1 leaf0

theorem isROBDD_ofLiteral (πᵥ : V ≃ Fin m) (l : Literal V) : (ofLiteral l).IsROBDD πᵥ := by
  unfold ofLiteral
  split_ifs <;> refine ⟨⟨trivial, trivial, ?_, ?_⟩, ⟨?_, trivial, trivial⟩⟩ <;>
    simp [leaf0, leaf1]

@[simp] theorem eval_ofLiteral (l : Literal V) (σ : V → Bool) :
    (ofLiteral l).eval σ = Literal.eval σ l := by
  rcases l with ⟨v, b⟩
  cases b <;> cases h : σ v <;> simp [ofLiteral, Literal.eval, h]

theorem vars_ofLiteral [DecidableEq V] (l : Literal V) : (ofLiteral l).vars = {l.1} := by
  unfold ofLiteral
  split_ifs <;> simp

/-- Converts a CNF clause into an ROBDD by forming the disjunction of its literals
(`main.tex:252-254`). -/
def ofClause [DecidableEq V] (πᵥ : V ≃ Fin m) (c : Clause V) : OBDD V :=
  c.foldr (fun l acc => or πᵥ (ofLiteral l) acc) leaf0

theorem isROBDD_ofClause [DecidableEq V] (πᵥ : V ≃ Fin m) (c : Clause V) :
    (ofClause πᵥ c).IsROBDD πᵥ := by
  induction c with
  | nil => exact isROBDD_leaf0 πᵥ
  | cons l cs ih => exact isROBDD_or (isROBDD_ofLiteral πᵥ l) ih

@[simp] theorem eval_ofClause [DecidableEq V] (πᵥ : V ≃ Fin m) (c : Clause V) (σ : V → Bool) :
    (ofClause πᵥ c).eval σ = c.eval σ := by
  induction c with
  | nil => simp [ofClause]
  | cons l cs ih =>
    simp only [ofClause, List.foldr_cons, eval_or, eval_ofLiteral, Clause.eval_cons]
    rw [← ofClause, ih]

theorem vars_ofClause_subset [DecidableEq V] (πᵥ : V ≃ Fin m) (c : Clause V) :
    ∀ v ∈ (ofClause πᵥ c).vars, ∃ l ∈ c, l.1 = v := by
  induction c with
  | nil => intro v hv; simp [ofClause] at hv
  | cons l cs ih =>
    intro v hv
    have hmem := vars_or_subset πᵥ (ofLiteral l) (ofClause πᵥ cs) hv
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rw [vars_ofLiteral, Finset.mem_singleton] at h1
      exact ⟨l, List.mem_cons_self, h1.symm⟩
    · obtain ⟨l', hl', heq⟩ := ih v h2
      exact ⟨l', List.mem_cons_of_mem _ hl', heq⟩

/-! ### Cofactor lower and upper bounds on ROBDD node count -/

/-- **Cofactor lower bound on OBDD size**: if `S` indexes prefix assignments whose cofactors
of an ordered OBDD `u` at cut `k` are pairwise distinct residual functions, then `u` has at
least `S.card` reachable nodes in `Nodes(u)`. -/
theorem card_nodes_ge_of_distinct_cofactors {α : Type*} [DecidableEq V]
    (πᵥ : V ≃ Fin m) {u : OBDD V} (hu : u.IsOrdered πᵥ) (k : ℕ)
    (S : Finset α) (assign : α → V → Bool)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ∃ ρ : V → Bool, u.eval (splice πᵥ k (assign a) ρ) ≠
        u.eval (splice πᵥ k (assign b) ρ)) :
    S.card ≤ u.nodes.card := by
  refine Finset.card_le_card_of_injOn (fun a => u.walkTo πᵥ k (assign a))
    (fun a _ => walkTo_mem_nodes πᵥ k (assign a) u) ?_
  intro a ha b hb heq
  dsimp only at heq
  by_contra hne
  obtain ⟨ρ, hρ⟩ := hsep a ha b hb hne
  apply hρ
  rw [← eval_walkTo hu k (assign a) ρ, ← eval_walkTo hu k (assign b) ρ, heq]

/-- **Cofactor upper bound on ROBDD size**: if at every variable level `k : Fin m`, the
residual function of an ROBDD `u` after assigning variables `< k` factors through a finite
state space `State k`, then `u.nodes.card ≤ 2 + ∑ k : Fin m, Fintype.card (State k)`. -/
theorem card_nodes_le_of_state_bound [DecidableEq V] (πᵥ : V ≃ Fin m) {u : OBDD V}
    (hu : u.IsROBDD πᵥ) (State : Fin m → Type*) [∀ k, Fintype (State k)]
    (state : (k : Fin m) → (V → Bool) → State k)
    (hdet : ∀ (k : Fin m) (τ₁ τ₂ : V → Bool), state k τ₁ = state k τ₂ →
      ∀ ρ : V → Bool, u.eval (splice πᵥ k τ₁ ρ) = u.eval (splice πᵥ k τ₂ ρ)) :
    u.nodes.card ≤ 2 + ∑ k : Fin m, Fintype.card (State k) := by
  classical
  let f : {w // w ∈ u.nodes} → Bool ⊕ ((k : Fin m) × State k) := fun w =>
    match w.1, w.2 with
    | .leaf b, _ => Sum.inl b
    | .node v lo hi, hw =>
      let k := πᵥ v
      let τ := Classical.choose (exists_walkTo_eq_of_mem_nodes hu.1 hw (v := v) rfl)
      Sum.inr ⟨k, state k τ⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    apply Subtype.ext
    cases w₁ with
    | leaf b₁ =>
      cases w₂ with
      | leaf b₂ =>
        simp only [f, Sum.inl.injEq] at heq
        exact congrArg leaf heq
      | node v₂ lo₂ hi₂ => simp [f] at heq
    | node v₁ lo₁ hi₁ =>
      cases w₂ with
      | leaf b₂ => simp [f] at heq
      | node v₂ lo₂ hi₂ =>
        simp only [f, Sum.inr.injEq, Sigma.mk.inj_iff] at heq
        obtain ⟨hk, hs⟩ := heq
        have hv : v₁ = v₂ := πᵥ.injective hk
        subst hv
        have hs' : state (πᵥ v₁)
            (Classical.choose (exists_walkTo_eq_of_mem_nodes hu.1 hw₁ (v := v₁) rfl)) =
            state (πᵥ v₁)
            (Classical.choose (exists_walkTo_eq_of_mem_nodes hu.1 hw₂ (v := v₁) rfl)) :=
          eq_of_heq hs
        have hτ₁ := Classical.choose_spec (exists_walkTo_eq_of_mem_nodes hu.1 hw₁ (v := v₁) rfl)
        have hτ₂ := Classical.choose_spec (exists_walkTo_eq_of_mem_nodes hu.1 hw₂ (v := v₁) rfl)
        apply eq_of_eval_eq (isROBDD_of_mem_nodes hu hw₁) (isROBDD_of_mem_nodes hu hw₂)
        intro ρ
        rw [← hτ₁, ← hτ₂, eval_walkTo hu.1, eval_walkTo hu.1]
        exact hdet (πᵥ v₁) _ _ hs' ρ
  have hcard : Fintype.card {w // w ∈ u.nodes} ≤ Fintype.card (Bool ⊕ ((k : Fin m) × State k)) :=
    Fintype.card_le_of_injective f hf_inj
  simpa [Fintype.card_coe, Fintype.card_sum, Fintype.card_sigma] using hcard

/-! ### Bridge to `Cslib.BranchingPrograms.BranchingProgram` -/

/-- Converts an OBDD `u` into an upstream `Cslib.BranchingPrograms.BranchingProgram.Graph`
on its shared node set `{w // w ∈ u.nodes}`, ranked by `treeSize`. -/
def toBPGraph [DecidableEq V] (u : OBDD V) :
    BranchingProgram.Graph V Bool {w // w ∈ u.nodes} where
  start := ⟨u, self_mem_nodes u⟩
  node := fun ⟨w, hw⟩ =>
    match w, hw with
    | .leaf b, _ => .sink b
    | .node v lo hi, hw =>
      .branch v fun b =>
        if b then
          ⟨hi, nodes_subset_of_mem_nodes hw (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (self_mem_nodes hi)))⟩
        else
          ⟨lo, nodes_subset_of_mem_nodes hw (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (self_mem_nodes lo)))⟩
  rank := fun w => w.1.treeSize
  rank_lt := by
    rintro ⟨w, hw⟩ i next a hnode
    cases w with
    | leaf b => simp at hnode
    | node v lo hi =>
      simp only [BranchingProgram.Step.branch.injEq] at hnode
      obtain ⟨_, hnext⟩ := hnode
      subst hnext
      cases a <;> (simp only [↓reduceIte, Bool.false_eq_true, treeSize_node]; omega)

/-- The deterministic branching program (`Cslib.BranchingPrograms.BranchingProgram`) associated
with the shared DAG of an OBDD `u`. -/
noncomputable def toBranchingProgram [DecidableEq V] (u : OBDD V) : BranchingProgram V Bool :=
  u.toBPGraph.toBranchingProgram

/-- The branching program of `u` has size equal to `u.nodes.card`. -/
theorem size_toBranchingProgram [DecidableEq V] (u : OBDD V) :
    u.toBranchingProgram.size = u.nodes.card := by
  simp [toBranchingProgram, BranchingProgram.Graph.size_toBranchingProgram]

/-- The branching program of `u` computes the exact same Boolean function as `u.eval`. -/
theorem eval_toBranchingProgram [DecidableEq V] (u : OBDD V) (σ : V → Bool) :
    u.toBranchingProgram.eval σ = u.eval σ := by
  rw [toBranchingProgram, BranchingProgram.Graph.eval_toBranchingProgram]
  suffices h : ∀ (w : OBDD V) (hw : w ∈ u.nodes),
      u.toBPGraph.evalNode σ ⟨w, hw⟩ = w.eval σ by
    exact h u (self_mem_nodes u)
  intro w
  induction w with
  | leaf b =>
    intro hw
    exact BranchingProgram.Graph.evalNode_sink σ (by rfl)
  | node v lo hi ihlo ihhi =>
    intro hw
    have hbr := BranchingProgram.Graph.evalNode_branch (G := u.toBPGraph) σ
      (v := ⟨node v lo hi, hw⟩) (i := v)
      (next := fun b =>
        if b then
          ⟨hi, nodes_subset_of_mem_nodes hw (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (self_mem_nodes hi)))⟩
        else
          ⟨lo, nodes_subset_of_mem_nodes hw (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (self_mem_nodes lo)))⟩) rfl
    rw [hbr]
    simp only [eval_node]
    cases hσv : σ v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ihlo _
    · simp only [↓reduceIte]
      exact ihhi _

end OBDD

end Papers.arxiv_2306_10337
