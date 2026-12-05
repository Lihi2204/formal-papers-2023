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

public import Papers.arxiv_2304_04292.BDD
public import Papers.arxiv_2304_04292.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Order.RelClasses

/-!
# Parity BDDs: Exact `2k - 1` Size, Minimality, Figure 1, and Conjunction Bounds

This module formalizes the parity-constraint BDD representation, optimality, and conjunction vs.
sum size analysis from Sections 1.2 and 2.4 of Mate Soos and Randal E. Bryant, *Proof Generation
for CDCL Solvers Using Gauss-Jordan Elimination* (`arXiv:2304.04292`, `main.tex`, Figure 1
`fig:parity:bdd`, lines 256–325 and 599–615).

## Main definitions

- `Papers.arxiv_2304_04292.parityTail`, `parityBDD`: explicit `2k - 1`-nonterminal ROBDD
  construction for any parity constraint under any variable ordering.
- `Papers.arxiv_2304_04292.figParityBDD`: the 5-variable parity BDD of Figure 1
  (`x₁ ⊕ x₂ ⊕ x₃ ⊕ x₄ ⊕ x₅ = 1`).

## Main results

- `Papers.arxiv_2304_04292.eval_parityBDD`, `nonterminalCount_parityBDD`,
  `isOrderedBy_parityBDD`, `isROBDD_parityBDD`: for any `k`-way parity constraint (`k ≥ 1`) and
  any variable ordering, `parityBDD` is an ROBDD computing the constraint with exactly `2k - 1`
  nonterminal nodes.
- `Papers.arxiv_2304_04292.parity_obdd_nonterminalCount_ge`: minimality — every ordered BDD
  computing a `k`-way parity constraint (`k ≥ 1`) under any strict total variable ordering has at
  least `2k - 1` nonterminal nodes.
- `Papers.arxiv_2304_04292.figParityBDD_spec`: verification of Figure 1 (`9 = 2 * 5 - 1`
  nonterminal nodes).
- `Papers.arxiv_2304_04292.paritySum_bdd_nonterminalCount_le`: the BDD of `P_a ⊕ P_b` has size
  at most `2 * (#P_a.vars + #P_b.vars)`.
- `Papers.arxiv_2304_04292.robdd_parityConj_nonterminalCount_le` and
  `Papers.arxiv_2304_04292.not_quadratic_robdd_parityConj`: every ROBDD of the binary
  conjunction `P_a ∧ P_b` has at most `4 * #(P_a.vars ∪ P_b.vars) ≤ 4 * (#P_a.vars + #P_b.vars)`
  nonterminal nodes (clarifying and refuting the `Θ(k_a · k_b)` ROBDD remark at
  `main.tex:599-602`).
-/

public section

namespace Papers.arxiv_2304_04292

open Finset
open scoped symmDiff
open Cslib (parityOn)
open Cslib.Logic.PL (ParityEquation)
open Cslib.BranchingPrograms (BranchingProgram)

/-! ### Exact `2k - 1` Parity BDD Construction (`main.tex:256-324`) -/

section ParityBDDConstruction

variable {V : Type*}

/-- Build the bottom layers of a parity BDD for the remaining variables `tail`: returns
`(nodes, evenIdx, oddIdx)` where `evenIdx` computes `parityOn tail.toFinset σ == false` and
`oddIdx` computes `parityOn tail.toFinset σ == true`. -/
def parityTail : List V → Σ n : ℕ, BranchingProgram.Nodes V Bool n × Fin n × Fin n
  | [] =>
    ⟨2, (BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true), ⟨1, by omega⟩,
      ⟨0, by omega⟩⟩
  | v :: rest =>
    let ⟨n, P, e, o⟩ := parityTail rest
    let P₁ := P.node (.branch v fun b => if b then o else e)
    let P₂ := P₁.node (.branch v fun b => if b then e.castSucc else o.castSucc)
    ⟨n + 2, P₂, ⟨n, by omega⟩, ⟨n + 1, by omega⟩⟩

/-- Construct the `2k - 1`-nonterminal BDD for the parity constraint on variables in `order`
(in that variable ordering) with phase `p : Bool` (`main.tex:318-324`, `fig:parity:bdd`). -/
def parityBDD : List V → Bool → BranchingProgram V Bool
  | [], p => BranchingProgram.const V Bool (!p)
  | v :: rest, p =>
    let ⟨n, P, e, o⟩ := parityTail rest
    { size := n + 1
      nodes := P.node (.branch v fun b => if b == p then e else o)
      start := Fin.last n }

@[simp] theorem parityBDD_nil (p : Bool) :
    parityBDD ([] : List V) p = BranchingProgram.const V Bool (!p) := by
  rfl

private theorem parityTail_branch_var_mem (tail : List V) :
    ∀ (v : Fin (parityTail tail).1) (x : V) (next : Bool → Fin (parityTail tail).1),
      bddGetStep (parityTail tail).2.1 v = .branch x next → x ∈ tail := by
  induction tail with
  | nil =>
    intro v x next hv
    rcases v with ⟨k, hk⟩
    rcases k with _ | _ | k
    · have h0 : bddGetStep (parityTail ([] : List V)).2.1 ⟨0, hk⟩ = .sink false := by
        have heq : (⟨0, hk⟩ : Fin 2) = (Fin.last 0).castSucc := Fin.ext rfl
        dsimp only [parityTail]
        rw [heq, bddGetStep_node_castSucc, bddGetStep_node_last, stepMapNode_sink, stepMapNode_sink]
      rw [h0] at hv; cases hv
    · have h1 : bddGetStep (parityTail ([] : List V)).2.1 ⟨1, hk⟩ = .sink true := by
        have heq : (⟨1, hk⟩ : Fin 2) = Fin.last 1 := Fin.ext rfl
        dsimp only [parityTail]
        rw [heq, bddGetStep_node_last, stepMapNode_sink]
      rw [h1] at hv; cases hv
    · dsimp only [parityTail] at hk; omega
  | cons a rest ih =>
    intro v x next hv
    dsimp only [parityTail] at hv ⊢
    induction v using Fin.lastCases with
    | last =>
      rw [bddGetStep_node_last, stepMapNode_branch] at hv
      cases hv
      exact List.mem_cons_self
    | cast v₁ =>
      rw [bddGetStep_node_castSucc] at hv
      induction v₁ using Fin.lastCases with
      | last =>
        rw [bddGetStep_node_last, stepMapNode_branch, stepMapNode_branch] at hv
        cases hv
        exact List.mem_cons_self
      | cast u =>
        rw [bddGetStep_node_castSucc] at hv
        rcases hu : bddGetStep (parityTail rest).2.1 u with _ | ⟨x₀, next₀⟩
        · rw [hu, stepMapNode_sink, stepMapNode_sink] at hv; cases hv
        · rw [hu, stepMapNode_branch, stepMapNode_branch] at hv
          cases hv
          exact List.mem_cons_of_mem a (ih u x next₀ hu)

/-- Every branch node of `parityBDD order p` queries a variable occurring in `order`. -/
theorem parityBDD_branch_var_mem (order : List V) (p : Bool) :
    ∀ (v : Fin (parityBDD order p).size) (x : V) (next : Bool → Fin (parityBDD order p).size),
      bddGetStep (parityBDD order p).nodes v = .branch x next → x ∈ order := by
  cases order with
  | nil =>
    intro v x next hv
    have hv0 : v = Fin.last 0 := Fin.ext (by
      have hlt : v.1 < 1 := v.isLt; simp only [Fin.val_last]; omega)
    rw [hv0] at hv
    dsimp only [parityBDD, BranchingProgram.const] at hv
    rw [bddGetStep_node_last, stepMapNode_sink] at hv
    cases hv
  | cons a rest =>
    intro v x next hv
    dsimp only [parityBDD] at hv ⊢
    induction v using Fin.lastCases with
    | last =>
      rw [bddGetStep_node_last, stepMapNode_branch] at hv
      cases hv
      exact List.mem_cons_self
    | cast u =>
      rw [bddGetStep_node_castSucc] at hv
      rcases hu : bddGetStep (parityTail rest).2.1 u with _ | ⟨x₀, next₀⟩
      · rw [hu, stepMapNode_sink] at hv; cases hv
      · rw [hu, stepMapNode_branch] at hv
        cases hv
        exact List.mem_cons_of_mem a (parityTail_branch_var_mem rest u x next₀ hu)

private theorem parityTail_nonterminalCount (tail : List V) :
    bddNodesNonterminalCount (parityTail tail).2.1 = 2 * tail.length := by
  induction tail with
  | nil =>
    simp [parityTail]
  | cons v rest ih =>
    simp only [parityTail, bddNodesNonterminalCount_node_branch, List.length_cons, ih]
    omega

/-- **Exact nonterminal node count (`2k - 1`)** (`main.tex:318-321`): for any nonempty variable
ordering `order` of length `k`, `parityBDD order p` has exactly `2 * k - 1` nonterminal nodes. -/
theorem nonterminalCount_parityBDD (order : List V) (p : Bool) :
    bddNonterminalCount (parityBDD order p) =
      if order = [] then 0 else 2 * order.length - 1 := by
  cases order with
  | nil =>
    simp [parityBDD, bddNonterminalCount_eq_nodes, BranchingProgram.const]
  | cons v rest =>
    simp only [parityBDD, bddNonterminalCount_eq_nodes, bddNodesNonterminalCount_node_branch,
      List.length_cons, List.cons_ne_nil, ↓reduceIte]
    rw [parityTail_nonterminalCount rest]
    omega

private theorem parityTail_eval [DecidableEq V] (tail : List V) (hnd : tail.Nodup) (σ : V → Bool) :
    (parityTail tail).2.1.eval σ (parityTail tail).2.2.1 =
      (parityOn tail.toFinset σ == false) ∧
    (parityTail tail).2.1.eval σ (parityTail tail).2.2.2 =
      (parityOn tail.toFinset σ == true) := by
  induction tail with
  | nil =>
    simp only [parityTail, List.toFinset_nil, Cslib.parityOn_empty]
    constructor <;> rfl
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hv_not, hnd_rest⟩ := hnd
    obtain ⟨ihe, iho⟩ := ih hnd_rest
    have hv_fin : v ∉ rest.toFinset := by simpa using hv_not
    have hpar : parityOn (v :: rest).toFinset σ = (σ v ^^ parityOn rest.toFinset σ) := by
      rw [List.toFinset_cons, Cslib.parityOn_insert hv_fin]
    dsimp only [parityTail]
    set n := (parityTail rest).1
    set P := (parityTail rest).2.1
    set e := (parityTail rest).2.2.1
    set o := (parityTail rest).2.2.2
    have he_idx : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := Fin.ext rfl
    have ho_idx : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext rfl
    constructor
    · rw [he_idx, BranchingProgram.Nodes.eval_node_castSucc,
        BranchingProgram.Nodes.eval_node_last_branch, hpar]
      cases hσv : σ v
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        exact ihe
      · simp only [↓reduceIte, Bool.true_xor]
        rw [iho]
        cases parityOn rest.toFinset σ <;> decide
    · rw [ho_idx, BranchingProgram.Nodes.eval_node_last_branch, hpar]
      cases hσv : σ v
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        rw [BranchingProgram.Nodes.eval_node_castSucc]
        exact iho
      · simp only [↓reduceIte, Bool.true_xor]
        rw [BranchingProgram.Nodes.eval_node_castSucc, ihe]
        cases parityOn rest.toFinset σ <;> decide

/-- **Correctness of `parityBDD`** (`main.tex:318-324`): for any duplicate-free variable list
`order`, `parityBDD order p` evaluates to `true` on `σ` if and only if
`parityOn order.toFinset σ = p`. -/
theorem eval_parityBDD [DecidableEq V] {order : List V} (hnd : order.Nodup) (p : Bool)
    (σ : V → Bool) :
    (parityBDD order p).eval σ = (parityOn order.toFinset σ == p) := by
  cases order with
  | nil =>
    simp only [parityBDD, BranchingProgram.eval_const, List.toFinset_nil, Cslib.parityOn_empty]
    cases p <;> decide
  | cons v rest =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hv_not, hnd_rest⟩ := hnd
    obtain ⟨ihe, iho⟩ := parityTail_eval rest hnd_rest σ
    have hv_fin : v ∉ rest.toFinset := by simpa using hv_not
    have hpar : parityOn (v :: rest).toFinset σ = (σ v ^^ parityOn rest.toFinset σ) := by
      rw [List.toFinset_cons, Cslib.parityOn_insert hv_fin]
    dsimp only [parityBDD, BranchingProgram.eval]
    rw [BranchingProgram.Nodes.eval_node_last_branch, hpar]
    cases hσv : σ v <;> cases p
    · simpa using ihe
    · simpa using iho
    · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte, Bool.true_xor]
      rw [iho]
      cases parityOn rest.toFinset σ <;> decide
    · simp only [beq_self_eq_true, ↓reduceIte, Bool.true_xor]
      rw [ihe]
      cases parityOn rest.toFinset σ <;> decide

/-- In the base case `parityTail []`, both nodes are sinks (`sink false` and `sink true`). -/
private theorem parityTail_nil_not_branch (v : Fin (parityTail ([] : List V)).1) (x : V)
    (next : Bool → Fin (parityTail ([] : List V)).1)
    (h : bddGetStep (parityTail ([] : List V)).2.1 v = .branch x next) : False := by
  rcases v with ⟨k, hk⟩
  rcases k with _ | _ | k
  · have h0 : bddGetStep (parityTail ([] : List V)).2.1 ⟨0, hk⟩ = .sink false := by
      have heq : (⟨0, hk⟩ : Fin 2) = (Fin.last 0).castSucc := Fin.ext rfl
      dsimp only [parityTail]
      rw [heq, bddGetStep_node_castSucc, bddGetStep_node_last, stepMapNode_sink, stepMapNode_sink]
    rw [h0] at h
    cases h
  · have h1 : bddGetStep (parityTail ([] : List V)).2.1 ⟨1, hk⟩ = .sink true := by
      have heq : (⟨1, hk⟩ : Fin 2) = Fin.last 1 := Fin.ext rfl
      dsimp only [parityTail]
      rw [heq, bddGetStep_node_last, stepMapNode_sink]
    rw [h1] at h
    cases h
  · dsimp only [parityTail] at hk
    omega

private theorem parityTail_ne_eo (tail : List V) :
    (parityTail tail).2.2.1 ≠ (parityTail tail).2.2.2 := by
  cases tail with
  | nil =>
    intro h
    have hval : (1 : ℕ) = 0 := congrArg Fin.val h
    exact Nat.one_ne_zero hval
  | cons u us =>
    simp only [parityTail, ne_eq, Fin.mk.injEq]
    omega

private theorem parityTail_top_var (tail : List V) :
    (∀ y next, bddGetStep (parityTail tail).2.1 (parityTail tail).2.2.1 = .branch y next →
      tail.head? = some y) ∧
    (∀ y next, bddGetStep (parityTail tail).2.1 (parityTail tail).2.2.2 = .branch y next →
      tail.head? = some y) := by
  cases tail with
  | nil =>
    exact ⟨fun y next h => (parityTail_nil_not_branch _ y next h).elim,
      fun y next h => (parityTail_nil_not_branch _ y next h).elim⟩
  | cons v rest =>
    dsimp only [parityTail]
    set n := (parityTail rest).1
    have he_idx : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := Fin.ext rfl
    have ho_idx : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext rfl
    constructor
    · intro y next h
      rw [he_idx, bddGetStep_node_castSucc, bddGetStep_node_last,
        stepMapNode_branch, stepMapNode_branch] at h
      cases h
      rfl
    · intro y next h
      rw [ho_idx, bddGetStep_node_last, stepMapNode_branch] at h
      cases h
      rfl

private theorem parityTail_ordered {lt : V → V → Prop} (tail : List V)
    (hpw : tail.Pairwise lt) :
    BDDNodesOrdered lt (parityTail tail).2.1 := by
  induction tail with
  | nil =>
    rw [bddNodesOrdered_iff]
    intro v x next hv
    exact (parityTail_nil_not_branch v x next hv).elim
  | cons v rest ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hv_lt, hpw_rest⟩ := hpw
    have hord_rest := ih hpw_rest
    have htop := parityTail_top_var rest
    dsimp only [parityTail]
    refine bddNodesOrdered_node ?_ _ ?_
    · refine bddNodesOrdered_node hord_rest _ ?_
      intro x next hstep b y next' hc
      cases hstep
      cases b
      · have hy := htop.1 y next' hc
        cases rest with
        | nil => cases hy
        | cons w ws =>
          have hwy : w = y := Option.some.inj hy
          exact hwy ▸ hv_lt w List.mem_cons_self
      · have hy := htop.2 y next' hc
        cases rest with
        | nil => cases hy
        | cons w ws =>
          have hwy : w = y := Option.some.inj hy
          exact hwy ▸ hv_lt w List.mem_cons_self
    · intro x next hstep b y next' hc
      cases hstep
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, bddGetStep_node_castSucc] at hc
        rcases h0 : bddGetStep (parityTail rest).2.1 (parityTail rest).2.2.2 with _ | ⟨y₀, ny₀⟩
        · rw [h0, stepMapNode_sink] at hc
          cases hc
        · rw [h0, stepMapNode_branch] at hc
          cases hc
          have hy := htop.2 y ny₀ h0
          cases rest with
          | nil => cases hy
          | cons w ws =>
            have hwy : w = y := Option.some.inj hy
            exact hwy ▸ hv_lt w List.mem_cons_self
      · simp only [↓reduceIte, bddGetStep_node_castSucc] at hc
        rcases h0 : bddGetStep (parityTail rest).2.1 (parityTail rest).2.2.1 with _ | ⟨y₀, ny₀⟩
        · rw [h0, stepMapNode_sink] at hc
          cases hc
        · rw [h0, stepMapNode_branch] at hc
          cases hc
          have hy := htop.1 y ny₀ h0
          cases rest with
          | nil => cases hy
          | cons w ws =>
            have hwy : w = y := Option.some.inj hy
            exact hwy ▸ hv_lt w List.mem_cons_self

/-- `parityBDD order p` is ordered with respect to any strict relation `lt` under which `order`
is strictly increasing (`order.Pairwise lt`). -/
theorem isOrderedBy_parityBDD {lt : V → V → Prop} {order : List V} (hpw : order.Pairwise lt)
    (p : Bool) : BDDNodesOrdered lt (parityBDD order p).nodes := by
  cases order with
  | nil =>
    rw [bddNodesOrdered_iff]
    intro v x next hv
    rcases v with ⟨k, hk⟩
    rcases k with _ | k
    · have h0 : bddGetStep (parityBDD ([] : List V) p).nodes ⟨0, hk⟩ = .sink (!p) := by
        have heq : (⟨0, hk⟩ : Fin 1) = Fin.last 0 := Fin.ext rfl
        dsimp only [parityBDD, BranchingProgram.const]
        rw [heq, bddGetStep_node_last, stepMapNode_sink]
      rw [h0] at hv
      cases hv
    · dsimp only [parityBDD, BranchingProgram.const] at hk
      omega
  | cons v rest =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hv_lt, hpw_rest⟩ := hpw
    have hord_rest := parityTail_ordered rest hpw_rest
    have htop := parityTail_top_var rest
    dsimp only [parityBDD]
    refine bddNodesOrdered_node hord_rest _ ?_
    intro x next hstep b y next' hc
    cases hstep
    by_cases hbp : (b == p) = true
    · simp only [hbp, ↓reduceIte] at hc
      have hy := htop.1 y next' hc
      cases rest with
      | nil => cases hy
      | cons w ws =>
        have hwy : w = y := Option.some.inj hy
        exact hwy ▸ hv_lt w List.mem_cons_self
    · simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hc
      have hy := htop.2 y next' hc
      cases rest with
      | nil => cases hy
      | cons w ws =>
        have hwy : w = y := Option.some.inj hy
        exact hwy ▸ hv_lt w List.mem_cons_self

/-- Reachability is preserved when extending `P` by a new node at the top. -/
private theorem reachable_node_castSucc {n : ℕ} {P : BranchingProgram.Nodes V Bool n}
    {step : BranchingProgram.Step V Bool (Fin n)} {u v : Fin n}
    (hr : BDDNodesReachable P u v) :
    BDDNodesReachable (P.node step) u.castSucc v.castSucc := by
  induction hr with
  | refl a => exact .refl a.castSucc
  | @step a c x next ha b _ ih =>
    have hstep : bddGetStep (P.node step) a.castSucc = .branch x (Fin.castSucc ∘ next) := by
      rw [bddGetStep_node_castSucc, ha, stepMapNode_branch]
    exact .step hstep b ih

private theorem parityTail_noRedundant (tail : List V) :
    ∀ (v : Fin (parityTail tail).1) (x : V) (next : Bool → Fin (parityTail tail).1),
      bddGetStep (parityTail tail).2.1 v = .branch x next → next false ≠ next true := by
  induction tail with
  | nil =>
    intro v x next h
    exact (parityTail_nil_not_branch v x next h).elim
  | cons w rest ih =>
    have hne_eo := parityTail_ne_eo rest
    intro v x next h
    dsimp only [parityTail] at v h ⊢
    induction v using Fin.lastCases with
    | last =>
      rw [bddGetStep_node_last, stepMapNode_branch] at h
      cases h
      intro heq
      exact hne_eo.symm (Fin.castSucc_injective _ (Fin.castSucc_injective _ heq))
    | cast v₁ =>
      rw [bddGetStep_node_castSucc] at h
      induction v₁ using Fin.lastCases with
      | last =>
        rw [bddGetStep_node_last, stepMapNode_branch, stepMapNode_branch] at h
        cases h
        intro heq
        exact hne_eo (Fin.castSucc_injective _ (Fin.castSucc_injective _ heq))
      | cast u =>
        rw [bddGetStep_node_castSucc] at h
        rcases hu : bddGetStep (parityTail rest).2.1 u with _ | ⟨x₀, next₀⟩
        · rw [hu, stepMapNode_sink, stepMapNode_sink] at h
          cases h
        · rw [hu, stepMapNode_branch, stepMapNode_branch] at h
          cases h
          intro heq
          exact ih u x next₀ hu (Fin.castSucc_injective _ (Fin.castSucc_injective _ heq))

private theorem parityTail_reachable (tail : List V) :
    ∀ v : Fin (parityTail tail).1, bddIsBranch (parityTail tail).2.1 v = true →
      BDDNodesReachable (parityTail tail).2.1 (parityTail tail).2.2.1 v ∨
      BDDNodesReachable (parityTail tail).2.1 (parityTail tail).2.2.2 v := by
  induction tail with
  | nil =>
    intro v hv
    rcases hs : bddGetStep (parityTail ([] : List V)).2.1 v with b | ⟨x, next⟩
    · rw [bddIsBranch_of_sink hs] at hv
      cases hv
    · exact (parityTail_nil_not_branch v x next hs).elim
  | cons w rest ih =>
    intro v
    dsimp only [parityTail] at v ⊢
    have he_idx : (⟨(parityTail rest).1, by omega⟩ : Fin ((parityTail rest).1 + 2)) =
        (Fin.last (parityTail rest).1).castSucc := Fin.ext rfl
    have ho_idx : (⟨(parityTail rest).1 + 1, by omega⟩ : Fin ((parityTail rest).1 + 2)) =
        Fin.last ((parityTail rest).1 + 1) := Fin.ext rfl
    rw [he_idx, ho_idx]
    induction v using Fin.lastCases with
    | last => intro _; exact Or.inr (.refl _)
    | cast v₁ =>
      induction v₁ using Fin.lastCases with
      | last => intro _; exact Or.inl (.refl _)
      | cast u =>
        intro hv
        rw [bddIsBranch_node_castSucc, bddIsBranch_node_castSucc] at hv
        have hstep :
            bddGetStep (((parityTail rest).2.1.node
              (.branch w fun b =>
                if b then (parityTail rest).2.2.2 else (parityTail rest).2.2.1)).node
              (.branch w fun b => if b then (parityTail rest).2.2.1.castSucc
                else (parityTail rest).2.2.2.castSucc))
              (Fin.last (parityTail rest).1).castSucc =
              .branch w (Fin.castSucc ∘ Fin.castSucc ∘
                fun b => if b then (parityTail rest).2.2.2 else (parityTail rest).2.2.1) := by
          rw [bddGetStep_node_castSucc, bddGetStep_node_last,
            stepMapNode_branch, stepMapNode_branch]
        rcases ih u hv with hre | hro
        · exact Or.inl (.step hstep false (reachable_node_castSucc (reachable_node_castSucc hre)))
        · exact Or.inl (.step hstep true (reachable_node_castSucc (reachable_node_castSucc hro)))

/-- Flipping `w ∉ rest` flips `parityOn (w :: rest).toFinset _ == b`. -/
private theorem parityOn_cons_flip_ne [DecidableEq V] {w : V} {rest : List V} (hw : w ∉ rest)
    (b : Bool) :
    (parityOn (w :: rest).toFinset (fun _ => false) == b) ≠
      (parityOn (w :: rest).toFinset (Function.update (fun _ => false) w true) == b) := by
  have hw_fin : w ∉ rest.toFinset := by simpa using hw
  rw [List.toFinset_cons, Cslib.parityOn_insert hw_fin, Cslib.parityOn_insert hw_fin]
  have hcongr : parityOn rest.toFinset (Function.update (fun _ => false) w true) =
      parityOn rest.toFinset (fun _ => false) :=
    Cslib.parityOn_congr fun x hx =>
      Function.update_of_ne (fun hxw : x = w => hw_fin (hxw ▸ hx)) _ _
  rw [hcongr, Function.update_self]
  cases parityOn rest.toFinset (fun _ => false) <;> cases b <;> decide

/-- Every node `u` of `parityTail tail` depends only on variables in `tail`, and distinct nodes
compute distinct Boolean functions. -/
private theorem parityTail_reduced (tail : List V) (hnd : tail.Nodup) :
    (∀ (u : Fin (parityTail tail).1) (σ₁ σ₂ : V → Bool),
      (∀ w ∈ tail, σ₁ w = σ₂ w) →
        (parityTail tail).2.1.eval σ₁ u = (parityTail tail).2.1.eval σ₂ u) ∧
    (∀ u v : Fin (parityTail tail).1,
      (∀ σ : V → Bool,
        (parityTail tail).2.1.eval σ u = (parityTail tail).2.1.eval σ v) → u = v) := by
  classical
  induction tail with
  | nil =>
    refine ⟨fun u σ₁ σ₂ _ => ?_, fun u v h => ?_⟩
    · rcases u with ⟨k, hk⟩
      rcases k with _ | _ | k
      · rfl
      · rfl
      · dsimp only [parityTail] at hk; omega
    · rcases u with ⟨ku, hku⟩
      rcases v with ⟨kv, hkv⟩
      rcases ku with _ | _ | ku <;> rcases kv with _ | _ | kv
      · rfl
      · exact (Bool.false_ne_true (h (fun _ => false))).elim
      · dsimp only [parityTail] at hkv; omega
      · exact (Bool.false_ne_true (h (fun _ => false)).symm).elim
      · rfl
      · dsimp only [parityTail] at hkv; omega
      · dsimp only [parityTail] at hku; omega
      · dsimp only [parityTail] at hku; omega
      · dsimp only [parityTail] at hku; omega
  | cons w rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hw_not, hnd_rest⟩ := hnd
    obtain ⟨ih_dep, ih_red⟩ := ih hnd_rest
    have htop_eval := parityTail_eval (w :: rest) (List.nodup_cons.mpr ⟨hw_not, hnd_rest⟩)
    dsimp only [parityTail]
    set n := (parityTail rest).1
    set P := (parityTail rest).2.1
    set e := (parityTail rest).2.2.1
    set o := (parityTail rest).2.2.2
    let P₁ := P.node (.branch w fun b => if b then o else e)
    let P₂ := P₁.node (.branch w fun b => if b then e.castSucc else o.castSucc)
    have hnew_dep : ∀ (u : Fin (n + 2)) (σ₁ σ₂ : V → Bool),
        (∀ x ∈ w :: rest, σ₁ x = σ₂ x) → P₂.eval σ₁ u = P₂.eval σ₂ u := by
      intro u σ₁ σ₂ hσ
      have hrest : ∀ x ∈ rest, σ₁ x = σ₂ x := fun x hx => hσ x (List.mem_cons_of_mem w hx)
      have hw : σ₁ w = σ₂ w := hσ w List.mem_cons_self
      induction u using Fin.lastCases with
      | last =>
        dsimp only [P₂]
        rw [BranchingProgram.Nodes.eval_node_last_branch,
          BranchingProgram.Nodes.eval_node_last_branch, hw]
        cases σ₂ w
        · simp only [Bool.false_eq_true, ↓reduceIte, P₁, BranchingProgram.Nodes.eval_node_castSucc]
          exact ih_dep o σ₁ σ₂ hrest
        · simp only [↓reduceIte, P₁, BranchingProgram.Nodes.eval_node_castSucc]
          exact ih_dep e σ₁ σ₂ hrest
      | cast u₁ =>
        dsimp only [P₂]
        rw [BranchingProgram.Nodes.eval_node_castSucc, BranchingProgram.Nodes.eval_node_castSucc]
        induction u₁ using Fin.lastCases with
        | last =>
          dsimp only [P₁]
          rw [BranchingProgram.Nodes.eval_node_last_branch,
            BranchingProgram.Nodes.eval_node_last_branch, hw]
          cases σ₂ w
          · exact ih_dep e σ₁ σ₂ hrest
          · exact ih_dep o σ₁ σ₂ hrest
        | cast u₀ =>
          dsimp only [P₁]
          rw [BranchingProgram.Nodes.eval_node_castSucc, BranchingProgram.Nodes.eval_node_castSucc]
          exact ih_dep u₀ σ₁ σ₂ hrest
    have hidx_e : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := Fin.ext rfl
    have hidx_o : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext rfl
    have hflip_e : P₂.eval (fun _ => false) (Fin.last n).castSucc ≠
        P₂.eval (Function.update (fun _ => false) w true) (Fin.last n).castSucc := by
      have h1 := (htop_eval (fun _ => false)).1
      have h2 := (htop_eval (Function.update (fun _ => false) w true)).1
      dsimp only [parityTail] at h1 h2
      rw [hidx_e] at h1 h2
      rw [h1, h2]
      exact parityOn_cons_flip_ne hw_not false
    have hflip_o : P₂.eval (fun _ => false) (Fin.last (n + 1)) ≠
        P₂.eval (Function.update (fun _ => false) w true) (Fin.last (n + 1)) := by
      have h1 := (htop_eval (fun _ => false)).2
      have h2 := (htop_eval (Function.update (fun _ => false) w true)).2
      dsimp only [parityTail] at h1 h2
      rw [hidx_o] at h1 h2
      rw [h1, h2]
      exact parityOn_cons_flip_ne hw_not true
    have hold_inv (u₀ : Fin n) :
        P₂.eval (fun _ => false) u₀.castSucc.castSucc =
        P₂.eval (Function.update (fun _ => false) w true) u₀.castSucc.castSucc := by
      simp only [P₂, P₁, BranchingProgram.Nodes.eval_node_castSucc]
      exact ih_dep u₀ _ _ fun x hx =>
        (Function.update_of_ne (f := fun _ => false)
          (fun hxw : x = w => hw_not (hxw ▸ hx)) true).symm
    have hne_new : P₂.eval (fun _ => false) (Fin.last n).castSucc ≠
        P₂.eval (fun _ => false) (Fin.last (n + 1)) := by
      have h1 := (htop_eval (fun _ => false)).1
      have h2 := (htop_eval (fun _ => false)).2
      dsimp only [parityTail] at h1 h2
      rw [hidx_e] at h1
      rw [hidx_o] at h2
      rw [h1, h2]
      cases parityOn (w :: rest).toFinset (fun _ => false) <;> decide
    refine ⟨hnew_dep, fun u v huv => ?_⟩
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v₁ =>
        induction v₁ using Fin.lastCases with
        | last => exact (hne_new (huv (fun _ => false)).symm).elim
        | cast v₀ =>
          exfalso
          apply hflip_o
          rw [huv (fun _ => false), huv (Function.update (fun _ => false) w true)]
          exact hold_inv v₀
    | cast u₁ =>
      induction u₁ using Fin.lastCases with
      | last =>
        induction v using Fin.lastCases with
        | last => exact (hne_new (huv (fun _ => false))).elim
        | cast v₁ =>
          induction v₁ using Fin.lastCases with
          | last => rfl
          | cast v₀ =>
            exfalso
            apply hflip_e
            rw [huv (fun _ => false), huv (Function.update (fun _ => false) w true)]
            exact hold_inv v₀
      | cast u₀ =>
        induction v using Fin.lastCases with
        | last =>
          exfalso
          apply hflip_o
          rw [← huv (fun _ => false), ← huv (Function.update (fun _ => false) w true)]
          exact hold_inv u₀
        | cast v₁ =>
          induction v₁ using Fin.lastCases with
          | last =>
            exfalso
            apply hflip_e
            rw [← huv (fun _ => false), ← huv (Function.update (fun _ => false) w true)]
            exact hold_inv u₀
          | cast v₀ =>
            have h' : ∀ σ, P.eval σ u₀ = P.eval σ v₀ := fun σ => by
              have hσ := huv σ
              simpa [P₂, P₁, BranchingProgram.Nodes.eval_node_castSucc] using hσ
            rw [ih_red u₀ v₀ h']

/-- **`parityBDD` is a Reduced Ordered BDD (ROBDD)** (`main.tex:318-324`): for any irreflexive
variable order `lt` with `order.Pairwise lt`, `parityBDD order p` satisfies every ROBDD invariant
(orderedness, reachability, no redundant nodes, and function uniqueness). -/
theorem isROBDD_parityBDD {lt : V → V → Prop} [Std.Irrefl lt]
    {order : List V} (hpw : order.Pairwise lt) (p : Bool) :
    IsROBDD lt (parityBDD order p) := by
  classical
  have hnd : order.Nodup := hpw.imp fun h => by
    intro heq
    subst heq
    exact Std.Irrefl.irrefl _ h
  refine ⟨isOrderedBy_parityBDD hpw p, ?_, ?_, ?_⟩
  · cases order with
    | nil =>
      intro v hv
      rcases v with ⟨k, hk⟩
      rcases k with _ | k
      · have h0 : bddIsBranch (parityBDD ([] : List V) p).nodes ⟨0, hk⟩ = false := by
          have heq : (⟨0, hk⟩ : Fin 1) = Fin.last 0 := Fin.ext rfl
          dsimp only [parityBDD, BranchingProgram.const]
          rw [heq, bddIsBranch_node_last_sink]
        rw [h0] at hv
        cases hv
      · dsimp only [parityBDD, BranchingProgram.const] at hk; omega
    | cons w rest =>
      intro v
      dsimp only [parityBDD] at v ⊢
      induction v using Fin.lastCases with
      | last => intro _; exact .refl _
      | cast u =>
        intro hv
        rw [bddIsBranch_node_castSucc] at hv
        have hroot :
            bddGetStep ((parityTail rest).2.1.node (.branch w fun b =>
              if b == p then (parityTail rest).2.2.1 else (parityTail rest).2.2.2))
              (Fin.last _) = .branch w (Fin.castSucc ∘ fun b =>
              if b == p then (parityTail rest).2.2.1 else (parityTail rest).2.2.2) := by
          rw [bddGetStep_node_last, stepMapNode_branch]
        rcases parityTail_reachable rest u hv with hre | hro
        · have hr' := reachable_node_castSucc (step := .branch w fun b =>
            if b == p then (parityTail rest).2.2.1 else (parityTail rest).2.2.2) hre
          exact BDDNodesReachable.step hroot p (by simpa using hr')
        · have hr' := reachable_node_castSucc (step := .branch w fun b =>
            if b == p then (parityTail rest).2.2.1 else (parityTail rest).2.2.2) hro
          have hne : ((!p) == p) = false := by cases p <;> decide
          exact BDDNodesReachable.step hroot (!p) (by simpa [hne] using hr')
  · cases order with
    | nil =>
      intro v x next h
      rcases v with ⟨k, hk⟩
      rcases k with _ | k
      · have h0 : bddGetStep (parityBDD ([] : List V) p).nodes ⟨0, hk⟩ = .sink (!p) := by
          have heq : (⟨0, hk⟩ : Fin 1) = Fin.last 0 := Fin.ext rfl
          dsimp only [parityBDD, BranchingProgram.const]
          rw [heq, bddGetStep_node_last, stepMapNode_sink]
        rw [h0] at h
        cases h
      · dsimp only [parityBDD, BranchingProgram.const] at hk; omega
    | cons w rest =>
      have hne_eo := parityTail_ne_eo rest
      intro v x next h
      dsimp only [parityBDD] at v h ⊢
      induction v using Fin.lastCases with
      | last =>
        rw [bddGetStep_node_last, stepMapNode_branch] at h
        cases h
        intro heq
        have heq' := Fin.castSucc_injective _ heq
        cases p
        · exact hne_eo heq'
        · exact hne_eo.symm heq'
      | cast u =>
        rw [bddGetStep_node_castSucc] at h
        rcases hu : bddGetStep (parityTail rest).2.1 u with _ | ⟨x₀, next₀⟩
        · rw [hu, stepMapNode_sink] at h
          cases h
        · rw [hu, stepMapNode_branch] at h
          cases h
          intro heq
          exact parityTail_noRedundant rest u x next₀ hu (Fin.castSucc_injective _ heq)
  · cases order with
    | nil =>
      intro u v _
      rcases u with ⟨ku, hku⟩
      rcases v with ⟨kv, hkv⟩
      have hsz : (parityBDD ([] : List V) p).size = 1 := rfl
      exact Fin.ext (by omega)
    | cons w rest =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hw_not, hnd_rest⟩ := hnd
      obtain ⟨ih_dep, ih_red⟩ := parityTail_reduced rest hnd_rest
      have hroot_eval := eval_parityBDD (List.nodup_cons.mpr ⟨hw_not, hnd_rest⟩) p
      dsimp only [parityBDD] at hroot_eval ⊢
      set n := (parityTail rest).1
      set P := (parityTail rest).2.1
      set e := (parityTail rest).2.2.1
      set o := (parityTail rest).2.2.2
      let P' := P.node (.branch w fun b => if b == p then e else o)
      have hflip_root : P'.eval (fun _ => false) (Fin.last n) ≠
          P'.eval (Function.update (fun _ => false) w true) (Fin.last n) := by
        have h1 := hroot_eval (fun _ => false)
        have h2 := hroot_eval (Function.update (fun _ => false) w true)
        dsimp only [BranchingProgram.eval] at h1 h2
        rw [h1, h2]
        exact parityOn_cons_flip_ne hw_not p
      have hold_inv (u₀ : Fin n) :
          P'.eval (fun _ => false) u₀.castSucc =
          P'.eval (Function.update (fun _ => false) w true) u₀.castSucc := by
        simp only [P', BranchingProgram.Nodes.eval_node_castSucc]
        exact ih_dep u₀ _ _ fun x hx =>
          (Function.update_of_ne (f := fun _ => false)
            (fun hxw : x = w => hw_not (hxw ▸ hx)) true).symm
      intro u v huv
      induction u using Fin.lastCases with
      | last =>
        induction v using Fin.lastCases with
        | last => rfl
        | cast v₀ =>
          exfalso
          apply hflip_root
          rw [huv (fun _ => false), huv (Function.update (fun _ => false) w true)]
          exact hold_inv v₀
      | cast u₀ =>
        induction v using Fin.lastCases with
        | last =>
          exfalso
          apply hflip_root
          rw [← huv (fun _ => false), ← huv (Function.update (fun _ => false) w true)]
          exact hold_inv u₀
        | cast v₀ =>
          have h' : ∀ σ, P.eval σ u₀ = P.eval σ v₀ := fun σ => by
            have hσ := huv σ
            simpa [P', BranchingProgram.Nodes.eval_node_castSucc] using hσ
          rw [ih_red u₀ v₀ h']

/-! ### Minimality: Every Ordered BDD for a `k`-Way Parity Has `≥ 2k - 1` Nonterminal Nodes -/

/-- Follow an ordered BDD starting at `u` along assignment `α` until reaching the first node that
is either a sink or branches on a variable `y` with `¬ lt y v`. -/
private def followUntil (lt : V → V → Prop) [DecidableRel lt] {n : ℕ}
    (P : BranchingProgram.Nodes V Bool n) (α : V → Bool) (v : V) (u : Fin n) : Fin n :=
  match h : bddGetStep P u with
  | .sink _ => u
  | .branch x next =>
    if lt x v then
      have : (next (α x)).1 < u.1 := bddGetStep_lt P u h (α x)
      followUntil lt P α v (next (α x))
    else u
termination_by u.1

private theorem followUntil_spec (lt : V → V → Prop) [DecidableRel lt]
    {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (α : V → Bool) (v : V) (u : Fin n) :
    (∀ y next, bddGetStep P (followUntil lt P α v u) = .branch y next → ¬ lt y v) ∧
    (∀ σ : V → Bool, (∀ w, lt w v → σ w = α w) →
      P.eval σ u = P.eval σ (followUntil lt P α v u)) := by
  have haux : ∀ (m : ℕ) (u : Fin n), u.1 = m →
      (∀ y next, bddGetStep P (followUntil lt P α v u) = .branch y next → ¬ lt y v) ∧
      (∀ σ : V → Bool, (∀ w, lt w v → σ w = α w) →
        P.eval σ u = P.eval σ (followUntil lt P α v u)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u hum
      unfold followUntil
      split
      · rename_i b hs
        refine ⟨fun y next' h => ?_, fun _ _ => rfl⟩
        rw [hs] at h
        cases h
      · rename_i x next hs
        by_cases hxv : lt x v
        · simp only [hxv, ↓reduceIte]
          have hc : (next (α x)).1 < m := hum ▸ bddGetStep_lt P u hs (α x)
          obtain ⟨h1, h2⟩ := ih (next (α x)).1 hc (next (α x)) rfl
          refine ⟨h1, fun σ hσ => ?_⟩
          rw [eval_of_bddGetStep_branch P u σ hs, hσ x hxv]
          exact h2 σ hσ
        · simp only [hxv, ↓reduceIte]
          refine ⟨fun y next' h => ?_, fun _ _ => trivial⟩
          rw [hs] at h
          cases h
          exact hxv
  exact haux u.1 u rfl

/-- **Minimality of `2k - 1` nonterminal nodes for parity OBDDs** (`main.tex:318-321`): for any
strict total variable order `lt`, any nonempty variable set `S` (`k = #S ≥ 1`), and any ordered
BDD `B` computing `parityOn S σ == p`, `B` has at least `2 * #S - 1` nonterminal nodes. -/
theorem parity_obdd_nonterminalCount_ge {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    {S : Finset V} (hS : S.Nonempty) (p : Bool) (B : BranchingProgram V Bool)
    (hord : BDDNodesOrdered lt B.nodes)
    (heval : ∀ σ : V → Bool, B.eval σ = (parityOn S σ == p)) :
    2 * #S - 1 ≤ bddNonterminalCount B := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO lt
  let order : List V := S.sort (· ≤ ·)
  have hlen : order.length = #S := Finset.length_sort (· ≤ ·)
  have hmem : ∀ v, v ∈ order ↔ v ∈ S := fun v => Finset.mem_sort (· ≤ ·)
  have hnd : order.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hpw_le : order.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hpw_lt : order.Pairwise lt :=
    (hpw_le.and hnd).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hfollow_var : ∀ (v : V) (hv : v ∈ S) (α : V → Bool),
      ∃ next, bddGetStep B.nodes (followUntil lt B.nodes α v B.start) = .branch v next := by
    intro v hv α
    let u := followUntil lt B.nodes α v B.start
    obtain ⟨hnotlt, heq⟩ := followUntil_spec lt B.nodes α v B.start
    rcases hs : bddGetStep B.nodes u with b | ⟨y, next⟩
    · exfalso
      have h1 := heq α (fun _ _ => rfl)
      have h2 := heq (Function.update α v (!α v)) (fun w hw =>
        Function.update_of_ne (fun hwv => Std.Irrefl.irrefl v (hwv ▸ hw)) _ _)
      rw [eval_of_bddGetStep_sink B.nodes u _ hs] at h1 h2
      have hb : B.eval α = B.eval (Function.update α v (!α v)) := h1.trans h2.symm
      rw [heval α, heval (Function.update α v (!α v)), Cslib.parityOn_update_not hv] at hb
      cases parityOn S α <;> cases p <;> simp at hb
    · have hny : ¬ lt y v := hnotlt y next hs
      rcases trichotomous_of lt y v with hlt | hy | hgt
      · exact (hny hlt).elim
      · subst hy
        exact ⟨next, rfl⟩
      · exfalso
        have h1 := heq α (fun _ _ => rfl)
        have h2 := heq (Function.update α v (!α v)) (fun w hw =>
          Function.update_of_ne (fun hwv => Std.Irrefl.irrefl v (hwv ▸ hw)) _ _)
        have hinv : B.nodes.eval (Function.update α v (!α v)) u = B.nodes.eval α u := by
          refine eval_update_of_lt hord u v ?_ α (!α v)
          intro z nz hz
          rw [hs] at hz
          cases hz
          exact hgt
        have hb : B.eval α = B.eval (Function.update α v (!α v)) :=
          h1.trans (hinv.symm.trans h2.symm)
        rw [heval α, heval (Function.update α v (!α v)), Cslib.parityOn_update_not hv] at hb
        cases parityOn S α <;> cases p <;> simp at hb
  cases horder : order with
  | nil =>
    have h0 : #S = 0 := by rw [← hlen, horder]; rfl
    exact (hS.ne_empty (Finset.card_eq_zero.mp h0)).elim
  | cons v₀ rest =>
    rw [horder] at hlen hmem hpw_lt
    have hv₀ : v₀ ∈ S := (hmem v₀).mp List.mem_cons_self
    have hv₀_lt : ∀ v ∈ rest, lt v₀ v := (List.pairwise_cons.mp hpw_lt).1
    let nodesAt (v : V) : Finset (Fin B.size) :=
      univ.filter fun u => ∃ next, bddGetStep B.nodes u = .branch v next
    have hdisj : (S : Set V).PairwiseDisjoint nodesAt := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨next₁, h₁⟩ := (mem_filter.mp hu₁).2
      obtain ⟨next₂, h₂⟩ := (mem_filter.mp hu₂).2
      rw [h₁] at h₂
      cases h₂
      exact hne rfl
    have hsub : S.biUnion nodesAt ⊆
        univ.filter (fun u : Fin B.size => bddIsBranch B.nodes u = true) := by
      intro u hu
      obtain ⟨v, _, huv⟩ := mem_biUnion.mp hu
      obtain ⟨next, hbr⟩ := (mem_filter.mp huv).2
      exact mem_filter.mpr ⟨mem_univ _, bddIsBranch_of_branch hbr⟩
    have hcard_v₀ : 1 ≤ #(nodesAt v₀) := by
      obtain ⟨next, hbr⟩ := hfollow_var v₀ hv₀ (fun _ => false)
      exact Finset.card_pos.mpr ⟨followUntil lt B.nodes (fun _ => false) v₀ B.start,
        mem_filter.mpr ⟨mem_univ _, next, hbr⟩⟩
    have hcard_rest : ∀ v ∈ S.erase v₀, 2 ≤ #(nodesAt v) := by
      intro v hv
      have hvS : v ∈ S := (mem_erase.mp hv).2
      have hvv₀ : v ≠ v₀ := (mem_erase.mp hv).1
      have hv_rest : v ∈ rest := by
        rcases List.mem_cons.mp ((hmem v).mpr hvS) with rfl | hr
        · exact (hvv₀ rfl).elim
        · exact hr
      have hlt0 : lt v₀ v := hv₀_lt v hv_rest
      let α₀ : V → Bool := fun _ => false
      let α₁ : V → Bool := Function.update α₀ v₀ true
      let u₀ := followUntil lt B.nodes α₀ v B.start
      let u₁ := followUntil lt B.nodes α₁ v B.start
      obtain ⟨next₀, hbr₀⟩ := hfollow_var v hvS α₀
      obtain ⟨next₁, hbr₁⟩ := hfollow_var v hvS α₁
      have hu₀_mem : u₀ ∈ nodesAt v := mem_filter.mpr ⟨mem_univ _, next₀, hbr₀⟩
      have hu₁_mem : u₁ ∈ nodesAt v := mem_filter.mpr ⟨mem_univ _, next₁, hbr₁⟩
      have hne : u₀ ≠ u₁ := by
        intro heq
        have h1 : B.eval α₀ = B.nodes.eval α₀ u₀ :=
          (followUntil_spec lt B.nodes α₀ v B.start).2 α₀ (fun _ _ => rfl)
        have h2 : B.eval α₁ = B.nodes.eval α₁ u₁ :=
          (followUntil_spec lt B.nodes α₁ v B.start).2 α₁ (fun _ _ => rfl)
        have hinv : B.nodes.eval α₁ u₁ = B.nodes.eval α₀ u₁ := by
          refine eval_update_of_lt hord u₁ v₀ ?_ α₀ true
          intro z nz hz
          rw [hbr₁] at hz
          cases hz
          exact hlt0
        have hb : B.eval α₀ = B.eval α₁ := by
          rw [h1, heq, ← hinv, ← h2]
        rw [heval α₀, heval α₁] at hb
        have hα₁ : α₁ = Function.update α₀ v₀ (!α₀ v₀) := rfl
        rw [hα₁, Cslib.parityOn_update_not hv₀] at hb
        cases parityOn S α₀ <;> cases p <;> simp at hb
      have hpair : ({u₀, u₁} : Finset (Fin B.size)) ⊆ nodesAt v := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact hu₀_mem
        · rw [mem_singleton.mp hx']
          exact hu₁_mem
      calc 2 = #({u₀, u₁} : Finset (Fin B.size)) := (Finset.card_pair hne).symm
        _ ≤ #(nodesAt v) := Finset.card_le_card hpair
    have hsum_le : ∑ v ∈ S, #(nodesAt v) ≤ bddNonterminalCount B := by
      rw [bddNonterminalCount_eq_card, ← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hsum_ge : 2 * #S - 1 ≤ ∑ v ∈ S, #(nodesAt v) := by
      rw [← Finset.insert_erase hv₀, Finset.sum_insert (notMem_erase v₀ S)]
      have hrest_sum : 2 * #(S.erase v₀) ≤ ∑ v ∈ S.erase v₀, #(nodesAt v) := by
        calc 2 * #(S.erase v₀) = ∑ _v ∈ S.erase v₀, 2 := by
              simp [Finset.sum_const, mul_comm]
          _ ≤ ∑ v ∈ S.erase v₀, #(nodesAt v) := Finset.sum_le_sum hcard_rest
      have hcard_ins : #(insert v₀ (S.erase v₀)) = #S := by rw [Finset.insert_erase hv₀]
      have hcard_erase : #(S.erase v₀) = #S - 1 := Finset.card_erase_of_mem hv₀
      have hpos : 1 ≤ #S := Finset.card_pos.mpr hS
      omega
    exact le_trans hsum_ge hsum_le

/-! ### Figure 1: 5-Variable Parity Constraint BDD (`main.tex:256-325`) -/

/-- The 5-variable parity constraint BDD from Figure 1 (`fig:parity:bdd`, `main.tex:256-324`):
`x₁ ⊕ x₂ ⊕ x₃ ⊕ x₄ ⊕ x₅ = 1`. -/
def figParityBDD : BranchingProgram (Fin 5) Bool :=
  parityBDD ([0, 1, 2, 3, 4] : List (Fin 5)) true

/-- Verification of Figure 1 (`fig:parity:bdd`): `figParityBDD` is an ROBDD with exactly
`9 = 2 * 5 - 1` nonterminal nodes computing `x₁ ⊕ x₂ ⊕ x₃ ⊕ x₄ ⊕ x₅ = 1`. -/
theorem figParityBDD_spec :
    bddNonterminalCount figParityBDD = 9 ∧
    IsROBDD (· < ·) figParityBDD ∧
    ∀ σ : Fin 5 → Bool, figParityBDD.eval σ = (parityOn univ σ == true) := by
  have hpw : ([0, 1, 2, 3, 4] : List (Fin 5)).Pairwise (· < ·) := by decide
  have hnd : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup := by decide
  have hfin : ([0, 1, 2, 3, 4] : List (Fin 5)).toFinset = univ := by decide
  refine ⟨?_, isROBDD_parityBDD hpw true, fun σ => ?_⟩
  · rw [figParityBDD, nonterminalCount_parityBDD]
    decide
  · rw [figParityBDD, eval_parityBDD hnd true σ, hfin]

end ParityBDDConstruction

/-! ### Sum vs. Conjunction ROBDD Size Bounds (`main.tex:599-605`) -/

section SumVsConjunctionSize

variable {V : Type*}

/-- **Linear BDD size for the parity sum `P_a ⊕ P_b`** (`main.tex:603-604`): under any ordering of
the variables of `paritySum P_a P_b`, its parity BDD has at most `2 * (#P_a.vars + #P_b.vars)`
nonterminal nodes. -/
theorem paritySum_bdd_nonterminalCount_le [DecidableEq V] (P_a P_b : ParityEquation V)
    {order : List V} (hnd : order.Nodup) (hvars : order.toFinset = (paritySum P_a P_b).vars) :
    bddNonterminalCount (parityBDD order (paritySum P_a P_b).rhs) ≤
      2 * (#P_a.vars + #P_b.vars) := by
  have hlen : order.length = #(paritySum P_a P_b).vars := by
    rw [← hvars, List.toFinset_card_of_nodup hnd]
  have hsd_sub : P_a.vars ∆ P_b.vars ⊆ P_a.vars ∪ P_b.vars := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact mem_union_left _ ha
    · exact mem_union_right _ hb
  have hcard : #(paritySum P_a P_b).vars ≤ #P_a.vars + #P_b.vars := by
    rw [paritySum_vars]
    exact le_trans (Finset.card_le_card hsd_sub) (Finset.card_union_le P_a.vars P_b.vars)
  rw [nonterminalCount_parityBDD]
  split_ifs <;> omega

/-- **Sharp Linear Upper Bound for the Conjunction ROBDD `P_a ∧ P_b`** (clarification of
`main.tex:599-602`): for ANY two parity constraints `P_a, P_b`, ANY strict total variable ordering
`lt`, and ANY ROBDD `B` computing `P_a ∧ P_b`, the number of nonterminal nodes of `B` is at most
`4 * #(P_a.vars ∪ P_b.vars)` (and hence at most `4 * (#P_a.vars + #P_b.vars)`). -/
theorem robdd_parityConj_nonterminalCount_le [DecidableEq V] {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] (P_a P_b : ParityEquation V)
    (B : BranchingProgram V Bool) (hrobdd : IsROBDD lt B)
    (heval : ∀ σ : V → Bool,
      B.eval σ = ((parityOn P_a.vars σ == P_a.rhs) && (parityOn P_b.vars σ == P_b.rhs))) :
    bddNonterminalCount B ≤ 4 * #(P_a.vars ∪ P_b.vars) := by
  classical
  have hbranch_data : ∀ u : Fin B.size, bddIsBranch B.nodes u = true →
      ∃ t : V × Bool × Bool,
        t.1 ∈ P_a.vars ∪ P_b.vars ∧
        ∀ σ : V → Bool, B.nodes.eval σ u =
          (((t.2.1 ^^ parityOn (P_a.vars.filter fun w => ¬ lt w t.1) σ) == P_a.rhs) &&
           ((t.2.2 ^^ parityOn (P_b.vars.filter fun w => ¬ lt w t.1) σ) == P_b.rhs)) := by
    intro u hu
    rcases hs : bddGetStep B.nodes u with b | ⟨x, next⟩
    · rw [bddIsBranch_of_sink hs] at hu
      cases hu
    · have hreach := hrobdd.reachable u hu
      obtain ⟨α, hα⟩ := exists_prefix_assignment_of_reachable hrobdd.ordered hreach hs
      have hsplice (σ : V → Bool) :
          B.nodes.eval σ u =
            (((parityOn (P_a.vars.filter fun w => lt w x) α ^^
                parityOn (P_a.vars.filter fun w => ¬ lt w x) σ) == P_a.rhs) &&
             ((parityOn (P_b.vars.filter fun w => lt w x) α ^^
                parityOn (P_b.vars.filter fun w => ¬ lt w x) σ) == P_b.rhs)) := by
        let τ : V → Bool := fun w => if lt w x then α w else σ w
        have hτ_lt : ∀ w, lt w x → τ w = α w := fun w hw => by simp [τ, hw]
        have hτ_ge : ∀ w, w = x ∨ lt x w → σ w = τ w := by
          intro w hw
          have hnotlt : ¬ lt w x := by
            rcases hw with rfl | hxw
            · exact Std.Irrefl.irrefl w
            · intro hwx
              exact Std.Irrefl.irrefl x (trans_of lt hxw hwx)
          simp [τ, hnotlt]
        have hu_eq : B.nodes.eval σ u = B.nodes.eval τ u := by
          refine eval_congr_of_not_lt hrobdd.ordered u x ?_ σ τ hτ_ge
          intro y ny hy
          rw [hs] at hy
          cases hy
          exact Or.inl rfl
        have hpar_split (A : Finset V) :
            parityOn A τ =
              (parityOn (A.filter fun w => lt w x) α ^^
               parityOn (A.filter fun w => ¬ lt w x) σ) := by
          have hunion : A = (A.filter fun w => lt w x) ∪ (A.filter fun w => ¬ lt w x) :=
            (Finset.filter_union_filter_not_eq (fun w => lt w x) A).symm
          have hdisj : Disjoint (A.filter fun w => lt w x) (A.filter fun w => ¬ lt w x) :=
            Finset.disjoint_filter_filter_not A A (fun w => lt w x)
          conv_lhs => rw [hunion]
          rw [Cslib.parityOn_union hdisj]
          congr 1
          · exact Cslib.parityOn_congr fun w hw => hτ_lt w (mem_filter.mp hw).2
          · exact Cslib.parityOn_congr fun w hw => by simp [τ, (mem_filter.mp hw).2]
        rw [hu_eq, ← hα τ hτ_lt, show B.nodes.eval τ B.start = B.eval τ from rfl, heval τ,
          hpar_split P_a.vars, hpar_split P_b.vars]
      have hx_mem : x ∈ P_a.vars ∪ P_b.vars := by
        by_contra hx_not
        have hxa : x ∉ P_a.vars := fun h => hx_not (mem_union_left _ h)
        have hxb : x ∉ P_b.vars := fun h => hx_not (mem_union_right _ h)
        have hsame : ∀ σ : V → Bool,
            B.nodes.eval σ (next false) = B.nodes.eval σ (next true) := by
          intro σ
          have hlo : B.nodes.eval (Function.update σ x false) u =
              B.nodes.eval σ (next false) := by
            rw [eval_of_bddGetStep_branch B.nodes u _ hs, Function.update_self]
            refine eval_update_of_lt hrobdd.ordered _ x ?_ σ false
            intro y ny hy
            exact hrobdd.ordered.lt_child hs false hy
          have hhi : B.nodes.eval (Function.update σ x true) u =
              B.nodes.eval σ (next true) := by
            rw [eval_of_bddGetStep_branch B.nodes u _ hs, Function.update_self]
            refine eval_update_of_lt hrobdd.ordered _ x ?_ σ true
            intro y ny hy
            exact hrobdd.ordered.lt_child hs true hy
          rw [← hlo, ← hhi, hsplice, hsplice]
          have ha_eq :
              parityOn (P_a.vars.filter fun w => ¬ lt w x) (Function.update σ x false) =
              parityOn (P_a.vars.filter fun w => ¬ lt w x) (Function.update σ x true) :=
            Cslib.parityOn_congr fun w hw => by
              have hwx : w ≠ x := fun h => hxa (h ▸ (mem_filter.mp hw).1)
              rw [Function.update_of_ne hwx, Function.update_of_ne hwx]
          have hb_eq :
              parityOn (P_b.vars.filter fun w => ¬ lt w x) (Function.update σ x false) =
              parityOn (P_b.vars.filter fun w => ¬ lt w x) (Function.update σ x true) :=
            Cslib.parityOn_congr fun w hw => by
              have hwx : w ≠ x := fun h => hxb (h ▸ (mem_filter.mp hw).1)
              rw [Function.update_of_ne hwx, Function.update_of_ne hwx]
          rw [ha_eq, hb_eq]
        exact hrobdd.noRedundant u x next hs (hrobdd.reduced _ _ hsame)
      exact ⟨(x, parityOn (P_a.vars.filter fun w => lt w x) α,
        parityOn (P_b.vars.filter fun w => lt w x) α), hx_mem, hsplice⟩
  let BSet : Finset (Fin B.size) := univ.filter fun u => bddIsBranch B.nodes u = true
  let TSet : Finset (V × Bool × Bool) := (P_a.vars ∪ P_b.vars) ×ˢ (univ ×ˢ univ)
  have hcard_le : #BSet ≤ #TSet := by
    let f : {u : Fin B.size // u ∈ BSet} → {t : V × Bool × Bool // t ∈ TSet} := fun ⟨u, hu⟩ =>
      let hu' : bddIsBranch B.nodes u = true := (mem_filter.mp hu).2
      let t := (hbranch_data u hu').choose
      have ht : t.1 ∈ P_a.vars ∪ P_b.vars := (hbranch_data u hu').choose_spec.1
      ⟨t, mem_product.mpr ⟨ht, mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩⟩
    have hfinj : Function.Injective f := by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hfeq
      apply Subtype.ext
      have hu₁' : bddIsBranch B.nodes u₁ = true := (mem_filter.mp hu₁).2
      have hu₂' : bddIsBranch B.nodes u₂ = true := (mem_filter.mp hu₂).2
      have ht : (hbranch_data u₁ hu₁').choose = (hbranch_data u₂ hu₂').choose :=
        congrArg Subtype.val hfeq
      refine hrobdd.reduced u₁ u₂ fun σ => ?_
      rw [(hbranch_data u₁ hu₁').choose_spec.2 σ, (hbranch_data u₂ hu₂').choose_spec.2 σ, ht]
    have hc := Fintype.card_le_of_injective f hfinj
    simpa [Fintype.card_coe] using hc
  have hTcard : #TSet = 4 * #(P_a.vars ∪ P_b.vars) := by
    simp only [TSet, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    ring
  rw [bddNonterminalCount_eq_card]
  exact hcard_le.trans_eq hTcard

/-- Linear corollary in terms of `#P_a.vars + #P_b.vars`. -/
theorem robdd_parityConj_nonterminalCount_le_sum {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] (P_a P_b : ParityEquation V)
    (B : BranchingProgram V Bool) (hrobdd : IsROBDD lt B)
    (heval : ∀ σ : V → Bool,
      B.eval σ = ((parityOn P_a.vars σ == P_a.rhs) && (parityOn P_b.vars σ == P_b.rhs))) :
    bddNonterminalCount B ≤ 4 * (#P_a.vars + #P_b.vars) := by
  classical
  exact (robdd_parityConj_nonterminalCount_le P_a P_b B hrobdd heval).trans
    (Nat.mul_le_mul_left 4 (Finset.card_union_le P_a.vars P_b.vars))

/-- **Refutation of quadratic `Θ(k_a · k_b)` ROBDD size for binary parity conjunction**
(`main.tex:599-602`): for every positive scaling denominator `d : ℕ` (`0 < d`), whenever both
parity constraints have `> 8 * d` variables, NO ROBDD computing `P_a ∧ P_b` under ANY variable
ordering can have `d * bddNonterminalCount B ≥ #P_a.vars * #P_b.vars`. -/
theorem not_quadratic_robdd_parityConj {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {d : ℕ} (hd : 0 < d) (P_a P_b : ParityEquation V)
    (ha : 8 * d < #P_a.vars) (hb : 8 * d < #P_b.vars)
    (B : BranchingProgram V Bool) (hrobdd : IsROBDD lt B)
    (heval : ∀ σ : V → Bool,
      B.eval σ = ((parityOn P_a.vars σ == P_a.rhs) && (parityOn P_b.vars σ == P_b.rhs))) :
    d * bddNonterminalCount B < #P_a.vars * #P_b.vars := by
  have hle := robdd_parityConj_nonterminalCount_le_sum P_a P_b B hrobdd heval
  have hmul : d * bddNonterminalCount B ≤ 4 * d * (#P_a.vars + #P_b.vars) := by
    calc d * bddNonterminalCount B ≤ d * (4 * (#P_a.vars + #P_b.vars)) :=
          Nat.mul_le_mul_left d hle
      _ = 4 * d * (#P_a.vars + #P_b.vars) := by ring
  have hpa : 8 * d * #P_a.vars < #P_a.vars * #P_b.vars := by
    have hpos : 0 < #P_a.vars := by omega
    calc 8 * d * #P_a.vars = #P_a.vars * (8 * d) := by ring
      _ < #P_a.vars * #P_b.vars := Nat.mul_lt_mul_of_pos_left hb hpos
  have hpb : 8 * d * #P_b.vars < #P_a.vars * #P_b.vars := by
    have hpos : 0 < #P_b.vars := by omega
    exact Nat.mul_lt_mul_of_pos_right ha hpos
  have htwo : 2 * (4 * d * (#P_a.vars + #P_b.vars)) =
      8 * d * #P_a.vars + 8 * d * #P_b.vars := by ring
  have hstrict : 4 * d * (#P_a.vars + #P_b.vars) < #P_a.vars * #P_b.vars := by omega
  exact lt_of_le_of_lt hmul hstrict

/-- Non-vacuity witness for `robdd_parityConj_nonterminalCount_le`: for the non-degenerate pair
`P_a := (x₀ ⊕ x₁ = 1)` and `P_b := (x₀ ⊕ x₁ = 1)`, `parityBDD` is a concrete ROBDD of `P_a ∧ P_b`
with `3 ≤ 4 * 2` nonterminal nodes. -/
theorem parityConj_robdd_nonvacuous :
    ∃ (P_a P_b : ParityEquation (Fin 2)) (B : BranchingProgram (Fin 2) Bool),
      P_a.vars.Nonempty ∧ P_b.vars.Nonempty ∧ IsROBDD (· < ·) B ∧
      (∀ σ : Fin 2 → Bool,
        B.eval σ = ((parityOn P_a.vars σ == P_a.rhs) && (parityOn P_b.vars σ == P_b.rhs))) ∧
      bddNonterminalCount B = 3 := by
  let P : ParityEquation (Fin 2) := ⟨univ, true⟩
  let B := parityBDD ([0, 1] : List (Fin 2)) true
  have hpw : ([0, 1] : List (Fin 2)).Pairwise (· < ·) := by decide
  have hnd : ([0, 1] : List (Fin 2)).Nodup := by decide
  have hfin : ([0, 1] : List (Fin 2)).toFinset = univ := by decide
  refine ⟨P, P, B, ⟨0, mem_univ _⟩, ⟨0, mem_univ _⟩, isROBDD_parityBDD hpw true, fun σ => ?_, ?_⟩
  · rw [eval_parityBDD hnd true σ, hfin]
    simp [P]
  · rw [nonterminalCount_parityBDD]
    decide

end SumVsConjunctionSize

end Papers.arxiv_2304_04292
