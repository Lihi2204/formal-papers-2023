module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Zhao, Ziyan An, Meiyi Ma, Taylor
   Johnson, "EduSAT: A Pedagogical Tool for Theory and Applications of Boolean Satisfiability",
   arXiv:2308.07890, https://arxiv.org/abs/2308.07890. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.BranchingProgram.Basic
public import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Card

/-!
# Reduced Ordered Binary Decision Diagrams (ROBDDs)

Formalizes the ROBDD representation, elimination and isomorphic reduction rules, BDT-to-ROBDD
conversion, Bryant's canonicity theorem, and ROBDD SAT solving (single shortest/simplest path
and complete all-solutions characterization) from Sections 2.1 and 3.1.2
(`main.tex:79, 125-162`) of `arXiv:2308.07890`.

Every ROBDD embeds directly into the canonical upstream
`Cslib.BranchingPrograms.BranchingProgram.Graph` and `Cslib.BranchingPrograms.BranchingProgram`
carriers under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2308_07890.IsOrderedBDD`, `Papers.arxiv_2308_07890.SatisfiesEliminationRule`,
  `Papers.arxiv_2308_07890.SatisfiesIsomorphicRule`, `Papers.arxiv_2308_07890.AllReachable`:
  the ordering, elimination, isomorphic, and reachability invariants of an ROBDD (`main.tex:79`).
* `Papers.arxiv_2308_07890.ROBDDGraph`: a reduced ordered binary decision diagram with bridge
  `ROBDDGraph.toBranchingProgram` into `Cslib.BranchingPrograms.BranchingProgram (Fin n) Bool`.
* `Papers.arxiv_2308_07890.BDT`, `Papers.arxiv_2308_07890.BDT.reduce`,
  `Papers.arxiv_2308_07890.bdtToROBDD`, `Papers.arxiv_2308_07890.robddOfFun`: binary decision
  trees and constructive BDT-to-ROBDD reduction applying the elimination and isomorphic rules.
* `Papers.arxiv_2308_07890.IsAcceptingPath`: root-to-`⊤` paths yielding shortest/simplest and
  complete SAT solutions (`main.tex:159`).

## Main results

* `Papers.arxiv_2308_07890.robdd_canonical_equiv`, `Papers.arxiv_2308_07890.robdd_card_eq`:
  Bryant's canonicity theorem — any two ROBDDs computing the same Boolean function under the
  same variable ordering are uniquely graph-isomorphic and have identical node count.
* `Papers.arxiv_2308_07890.robdd_sat_iff_start_ne_false`,
  `Papers.arxiv_2308_07890.robdd_tautology_iff_start_eq_true`: ROBDD satisfiability and
  tautology characterizations.
* `Papers.arxiv_2308_07890.robdd_eval_eq_true_iff_exists_acceptingPath`,
  `Papers.arxiv_2308_07890.exists_shortest_acceptingPath`: complete and shortest-path ROBDD
  SAT solution characterizations (`main.tex:159`).
* `Papers.arxiv_2308_07890.eval_robddOfFun`: constructive existence of an ROBDD computing any
  Boolean function `f : (Fin n → Bool) → Bool` under any variable ordering `ord`.
-/

public section

namespace Papers.arxiv_2308_07890

open Cslib.BranchingPrograms

/-! ### Ordered and reduced BDD graphs on `BranchingProgram.Step` -/

/-- Map the successor nodes of a `BranchingProgram.Step` along a function `f : Node₁ → Node₂`. -/
def mapStep {ι α Node₁ Node₂ : Type*} (f : Node₁ → Node₂) :
    BranchingProgram.Step ι α Node₁ → BranchingProgram.Step ι α Node₂
  | .sink b => .sink b
  | .branch i next => .branch i (f ∘ next)

/-- Level of a BDD step under variable ordering `ord : Equiv.Perm (Fin n)`: terminals sit at
level `n`, and a decision node on variable `i` sits at level `(ord i).val < n`. -/
def stepLevel {n : ℕ} {Node : Type*} (ord : Equiv.Perm (Fin n)) :
    BranchingProgram.Step (Fin n) Bool Node → ℕ
  | .sink _ => n
  | .branch i _ => (ord i).val

/-- Level of a terminal step is `n`. -/
@[simp] theorem stepLevel_sink {n : ℕ} {Node : Type*} (ord : Equiv.Perm (Fin n)) (b : Bool) :
    stepLevel ord (.sink b : BranchingProgram.Step (Fin n) Bool Node) = n := by
  simp [stepLevel]

/-- Level of a decision step on variable `i` is `(ord i).val`. -/
@[simp] theorem stepLevel_branch {n : ℕ} {Node : Type*} (ord : Equiv.Perm (Fin n)) (i : Fin n)
    (next : Bool → Node) :
    stepLevel ord (.branch i next : BranchingProgram.Step (Fin n) Bool Node) = (ord i).val := by
  simp [stepLevel]

/-- Every step has level at most `n`. -/
theorem stepLevel_le {n : ℕ} {Node : Type*} (ord : Equiv.Perm (Fin n))
    (s : BranchingProgram.Step (Fin n) Bool Node) : stepLevel ord s ≤ n := by
  cases s with
  | sink _ => simp
  | branch i _ =>
    simp only [stepLevel_branch]
    exact le_of_lt (ord i).isLt

/-- **Ordering invariant**: every edge out of a decision node strictly increases variable level
under `ord` (`main.tex:79`). -/
def IsOrderedBDD {n : ℕ} {Node : Type*} (ord : Equiv.Perm (Fin n))
    (node : Node → BranchingProgram.Step (Fin n) Bool Node) : Prop :=
  ∀ v i next b, node v = .branch i next → (ord i).val < stepLevel ord (node (next b))

/-- Characterization of `IsOrderedBDD`. -/
theorem isOrderedBDD_iff {n : ℕ} {Node : Type*} {ord : Equiv.Perm (Fin n)}
    {node : Node → BranchingProgram.Step (Fin n) Bool Node} :
    IsOrderedBDD ord node ↔
      ∀ v i next b, node v = .branch i next → (ord i).val < stepLevel ord (node (next b)) :=
  Iff.rfl

/-- **Elimination rule** (`main.tex:79`, Andersen 1997): no decision node has identical `low`
(`false`) and `high` (`true`) successors. -/
def SatisfiesEliminationRule {n : ℕ} {Node : Type*}
    (node : Node → BranchingProgram.Step (Fin n) Bool Node) : Prop :=
  ∀ v i next, node v = .branch i next → next false ≠ next true

/-- Characterization of `SatisfiesEliminationRule`. -/
theorem satisfiesEliminationRule_iff {n : ℕ} {Node : Type*}
    {node : Node → BranchingProgram.Step (Fin n) Bool Node} :
    SatisfiesEliminationRule node ↔
      ∀ v i next, node v = .branch i next → next false ≠ next true :=
  Iff.rfl

/-- **Isomorphic rule** (`main.tex:79`, Andersen 1997): distinct nodes have distinct node actions
(combining all identical terminal nodes and merging all decision nodes with identical variable
and identical `low`/`high` sub-DAGs). -/
def SatisfiesIsomorphicRule {n : ℕ} {Node : Type*}
    (node : Node → BranchingProgram.Step (Fin n) Bool Node) : Prop :=
  Function.Injective node

/-- Characterization of `SatisfiesIsomorphicRule`. -/
theorem satisfiesIsomorphicRule_iff {n : ℕ} {Node : Type*}
    {node : Node → BranchingProgram.Step (Fin n) Bool Node} :
    SatisfiesIsomorphicRule node ↔ Function.Injective node :=
  Iff.rfl

/-- Consequence of the isomorphic rule: all terminal nodes with the same constant are merged. -/
theorem unique_terminals_of_isomorphicRule {n : ℕ} {Node : Type*}
    {node : Node → BranchingProgram.Step (Fin n) Bool Node}
    (hiso : SatisfiesIsomorphicRule node) {u v : Node} {b : Bool}
    (hu : node u = .sink b) (hv : node v = .sink b) : u = v :=
  hiso (hu.trans hv.symm)

/-- Consequence of the isomorphic rule: no two distinct decision nodes share variable, `low`,
and `high` successors. -/
theorem unique_decision_nodes_of_isomorphicRule {n : ℕ} {Node : Type*}
    {node : Node → BranchingProgram.Step (Fin n) Bool Node}
    (hiso : SatisfiesIsomorphicRule node) {u v : Node} {i : Fin n} {next₁ next₂ : Bool → Node}
    (hu : node u = .branch i next₁) (hv : node v = .branch i next₂)
    (hlow : next₁ false = next₂ false) (hhigh : next₁ true = next₂ true) : u = v := by
  have hnext : next₁ = next₂ := funext fun b => by cases b <;> assumption
  exact hiso (hu.trans (hnext ▸ hv.symm))

/-- Direct reachability along `low`/`high` edges of a BDD graph. -/
inductive BDDReachable {n : ℕ} {Node : Type*}
    (node : Node → BranchingProgram.Step (Fin n) Bool Node) : Node → Node → Prop
  /-- Every node reaches itself in zero steps. -/
  | refl (v : Node) : BDDReachable node v v
  /-- Step along edge `b : Bool` from a decision node. -/
  | step {u w : Node} {i : Fin n} {next : Bool → Node} (b : Bool)
      (hu : node u = .branch i next) (hreach : BDDReachable node (next b) w) :
      BDDReachable node u w

/-- Transitivity of BDD reachability. -/
theorem BDDReachable.trans {n : ℕ} {Node : Type*}
    {node : Node → BranchingProgram.Step (Fin n) Bool Node} {u v w : Node}
    (h₁ : BDDReachable node u v) (h₂ : BDDReachable node v w) : BDDReachable node u w := by
  induction h₁ with
  | refl => exact h₂
  | step b hu _ ih => exact .step b hu (ih h₂)

/-- Every node in `Node` is reachable from `start`. -/
def AllReachable {n : ℕ} {Node : Type*} (start : Node)
    (node : Node → BranchingProgram.Step (Fin n) Bool Node) : Prop :=
  ∀ v : Node, BDDReachable node start v

/-- Characterization of `AllReachable`. -/
theorem allReachable_iff {n : ℕ} {Node : Type*} {start : Node}
    {node : Node → BranchingProgram.Step (Fin n) Bool Node} :
    AllReachable start node ↔ ∀ v : Node, BDDReachable node start v :=
  Iff.rfl

/-- A **Reduced Ordered Binary Decision Diagram (ROBDD)** on variable set `Fin n` under variable
ordering `ord : Equiv.Perm (Fin n)` (`main.tex:79`). -/
structure ROBDDGraph (n : ℕ) (ord : Equiv.Perm (Fin n)) (Node : Type*) where
  /-- Root (start) node of the ROBDD. -/
  start : Node
  /-- Action at each node: terminal `.sink b` (`⊤`/`⊥`) or decision `.branch i next`. -/
  node : Node → BranchingProgram.Step (Fin n) Bool Node
  /-- Strict variable ordering along all edges. -/
  ordered : IsOrderedBDD ord node
  /-- Elimination rule: no redundant decision nodes (`low ≠ high`). -/
  elim : SatisfiesEliminationRule node
  /-- Isomorphic rule: all identical terminals and isomorphic sub-DAGs are merged. -/
  iso : SatisfiesIsomorphicRule node
  /-- All nodes are reachable from the root `start`. -/
  reachable : AllReachable start node

namespace ROBDDGraph

variable {n : ℕ} {ord : Equiv.Perm (Fin n)} {Node : Type*}

/-- Acyclic rank `n - stepLevel ord (G.node v)` decreasing along every edge. -/
def rank (G : ROBDDGraph n ord Node) (v : Node) : ℕ :=
  n - stepLevel ord (G.node v)

/-- Every outgoing edge strictly decreases `rank`. -/
theorem rank_lt (G : ROBDDGraph n ord Node) (v : Node) (i : Fin n) (next : Bool → Node)
    (b : Bool) (h : G.node v = .branch i next) :
    G.rank (next b) < G.rank v := by
  have hlt := G.ordered v i next b h
  have hle := stepLevel_le ord (G.node (next b))
  have hvi : stepLevel ord (G.node v) = (ord i).val := by simp [h]
  have hil : (ord i).val < n := (ord i).isLt
  simp only [rank, hvi]
  omega

/-- Underlying `Cslib.BranchingPrograms.BranchingProgram.Graph` of an ROBDD. -/
def toBPGraph (G : ROBDDGraph n ord Node) : BranchingProgram.Graph (Fin n) Bool Node where
  start := G.start
  node := G.node
  rank := G.rank
  rank_lt := G.rank_lt

/-- Bridge to canonical `Cslib.BranchingPrograms.BranchingProgram (Fin n) Bool` for finite
`Node`. -/
noncomputable def toBranchingProgram [Fintype Node] (G : ROBDDGraph n ord Node) :
    BranchingProgram (Fin n) Bool :=
  G.toBPGraph.toBranchingProgram

/-- The underlying `BranchingProgram` size equals `Fintype.card Node`. -/
@[simp] theorem size_toBranchingProgram [Fintype Node] (G : ROBDDGraph n ord Node) :
    G.toBranchingProgram.size = Fintype.card Node :=
  G.toBPGraph.size_toBranchingProgram

/-- Computable evaluation from any node `v` by well-founded recursion on `G.rank v`. -/
def evalNode (G : ROBDDGraph n ord Node) (x : Fin n → Bool) (v : Node) : Bool :=
  match h : G.node v with
  | .sink b => b
  | .branch i next =>
    have : G.rank (next (x i)) < G.rank v := G.rank_lt v i next (x i) h
    G.evalNode x (next (x i))
termination_by G.rank v

/-- Evaluation at a terminal node returns its constant. -/
theorem evalNode_sink (G : ROBDDGraph n ord Node) (x : Fin n → Bool) {v : Node} {b : Bool}
    (h : G.node v = .sink b) : G.evalNode x v = b := by
  rw [evalNode]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

/-- Evaluation at a decision node follows the `low` (`false`) or `high` (`true`) edge. -/
theorem evalNode_branch (G : ROBDDGraph n ord Node) (x : Fin n → Bool) {v : Node} {i : Fin n}
    {next : Bool → Node} (h : G.node v = .branch i next) :
    G.evalNode x v = G.evalNode x (next (x i)) := by
  rw [evalNode]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

/-- Evaluation of the ROBDD from its start node. -/
def eval (G : ROBDDGraph n ord Node) (x : Fin n → Bool) : Bool :=
  G.evalNode x G.start

/-- Evaluation of an ROBDD equals `evalNode` at its start node. -/
theorem eval_eq_evalNode (G : ROBDDGraph n ord Node) (x : Fin n → Bool) :
    G.eval x = G.evalNode x G.start := by
  simp [eval]

/-- Computable `evalNode` agrees with `Cslib.BranchingPrograms.BranchingProgram.Graph.evalNode`. -/
theorem evalNode_eq_bpGraph [Fintype Node] (G : ROBDDGraph n ord Node) (x : Fin n → Bool)
    (v : Node) : G.evalNode x v = G.toBPGraph.evalNode x v := by
  induction hr : G.rank v using Nat.strong_induction_on generalizing v with
  | ind r ih =>
    cases h : G.node v with
    | sink b =>
      rw [G.evalNode_sink x h, G.toBPGraph.evalNode_sink x h]
    | branch i next =>
      rw [G.evalNode_branch x h, G.toBPGraph.evalNode_branch x h]
      exact ih _ (hr ▸ G.rank_lt v i next (x i) h) _ rfl

/-- `G.eval` agrees with `Cslib.BranchingPrograms.BranchingProgram.eval G.toBranchingProgram`. -/
theorem eval_eq_toBranchingProgram [Fintype Node] (G : ROBDDGraph n ord Node) (x : Fin n → Bool) :
    G.eval x = G.toBranchingProgram.eval x := by
  rw [eval, evalNode_eq_bpGraph, toBranchingProgram, BranchingProgram.Graph.eval_toBranchingProgram]
  rfl

/-- A node at level `k` does not depend on any variable `j` appearing earlier in `ord`. -/
theorem evalNode_update_of_lt (G : ROBDDGraph n ord Node) (v : Node) (x : Fin n → Bool)
    {j : Fin n} (b : Bool) (hjk : (ord j).val < stepLevel ord (G.node v)) :
    G.evalNode (Function.update x j b) v = G.evalNode x v := by
  induction hr : G.rank v using Nat.strong_induction_on generalizing v with
  | ind r ih =>
    cases h : G.node v with
    | sink c =>
      rw [G.evalNode_sink _ h, G.evalNode_sink _ h]
    | branch i next =>
      have hij : i ≠ j := by
        rintro rfl
        simp [h] at hjk
      have hupd : Function.update x j b i = x i := Function.update_of_ne hij b x
      rw [G.evalNode_branch _ h, G.evalNode_branch _ h, hupd]
      have hord : (ord i).val < stepLevel ord (G.node (next (x i))) :=
        G.ordered v i next (x i) h
      have hjk' : (ord j).val < stepLevel ord (G.node (next (x i))) := by
        simp only [h, stepLevel_branch] at hjk
        omega
      exact ih _ (hr ▸ G.rank_lt v i next (x i) h) _ hjk' rfl

/-- Transport an ROBDD along a variable permutation `π : Equiv.Perm (Fin n)`: renaming queried
variables by `π` yields an ROBDD under ordering `ord.comp π.symm` computing `x ↦ G.eval (x ∘ π)`. -/
def renameVars (G : ROBDDGraph n ord Node) (π : Equiv.Perm (Fin n)) :
    ROBDDGraph n (π.symm.trans ord) Node where
  start := G.start
  node v := (G.node v).rename π
  ordered v i next b hv := by
    cases hgv : G.node v with
    | sink c => simp [hgv, BranchingProgram.Step.rename] at hv
    | branch j next' =>
      simp only [hgv, BranchingProgram.Step.rename, BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      have hord := G.ordered v j next' b hgv
      have hstep :
          stepLevel (π.symm.trans ord) ((G.node (next' b)).rename π) =
            stepLevel ord (G.node (next' b)) := by
        cases G.node (next' b) <;> simp [BranchingProgram.Step.rename]
      simpa [hstep] using hord
  elim v i next hv := by
    cases hgv : G.node v with
    | sink c => simp [hgv, BranchingProgram.Step.rename] at hv
    | branch j next' =>
      simp only [hgv, BranchingProgram.Step.rename, BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact G.elim v j next' hgv
  iso u v huv := by
    apply G.iso
    cases hu : G.node u <;> cases hv : G.node v
    · simpa [hu, hv, BranchingProgram.Step.rename] using huv
    · simp [hu, hv, BranchingProgram.Step.rename] at huv
    · simp [hu, hv, BranchingProgram.Step.rename] at huv
    · simpa [hu, hv, BranchingProgram.Step.rename] using huv
  reachable v := by
    have aux : ∀ u w, BDDReachable G.node u w →
        BDDReachable (fun z => (G.node z).rename π) u w := by
      intro u w hreach
      induction hreach with
      | refl => exact .refl _
      | @step _ _ i next b hu _ ih =>
        exact .step (i := π i) (next := next) b (by simp [hu, BranchingProgram.Step.rename]) ih
    exact aux G.start v (G.reachable v)

/-- Evaluating `G.renameVars π` on `x` equals evaluating `G` on `x ∘ π`. -/
theorem eval_renameVars (G : ROBDDGraph n ord Node) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    (G.renameVars π).eval x = G.eval (x ∘ π) := by
  have aux : ∀ v, (G.renameVars π).evalNode x v = G.evalNode (x ∘ π) v := by
    intro v
    induction hr : G.rank v using Nat.strong_induction_on generalizing v with
    | ind r ih =>
      cases hv : G.node v with
      | sink b =>
        have hv' : (G.renameVars π).node v = .sink b := by
          simp [renameVars, hv, BranchingProgram.Step.rename]
        rw [(G.renameVars π).evalNode_sink x hv', G.evalNode_sink _ hv]
      | branch i next =>
        have hv' : (G.renameVars π).node v = .branch (π i) next := by
          simp [renameVars, hv, BranchingProgram.Step.rename]
        rw [(G.renameVars π).evalNode_branch x hv', G.evalNode_branch _ hv]
        exact ih _ (hr ▸ G.rank_lt v i next (x (π i)) hv) _ rfl
  exact aux G.start

end ROBDDGraph

/-! ### Bryant's Canonicity Theorem (`main.tex:79`) -/

section Canonicity

variable {n : ℕ} {ord : Equiv.Perm (Fin n)} {Node₁ Node₂ : Type*}

/-- Key semantic lemma for ROBDD canonicity: in a single ROBDD, two nodes with identical
Boolean semantics must be equal. -/
theorem ROBDDGraph.evalNode_injective (G : ROBDDGraph n ord Node₁) {u v : Node₁}
    (hsem : ∀ x, G.evalNode x u = G.evalNode x v) : u = v := by
  induction hs : G.rank u + G.rank v using Nat.strong_induction_on generalizing u v with
  | ind s ih =>
    cases hu : G.node u with
    | sink b₁ =>
      cases hv : G.node v with
      | sink b₂ =>
        have hb : b₁ = b₂ := by
          have h0 := hsem (fun _ => false)
          rw [G.evalNode_sink _ hu, G.evalNode_sink _ hv] at h0
          exact h0
        subst hb
        exact G.iso (hu.trans hv.symm)
      | branch j next₂ =>
        exfalso
        have heq_f : ∀ x, G.evalNode x u = G.evalNode x (next₂ false) := by
          intro x
          have hfls := hsem (Function.update x j false)
          rw [G.evalNode_sink _ hu, G.evalNode_branch _ hv, Function.update_self,
            G.evalNode_update_of_lt _ _ _ (G.ordered v j next₂ false hv)] at hfls
          rw [G.evalNode_sink _ hu]
          exact hfls
        have heq_t : ∀ x, G.evalNode x u = G.evalNode x (next₂ true) := by
          intro x
          have htru := hsem (Function.update x j true)
          rw [G.evalNode_sink _ hu, G.evalNode_branch _ hv, Function.update_self,
            G.evalNode_update_of_lt _ _ _ (G.ordered v j next₂ true hv)] at htru
          rw [G.evalNode_sink _ hu]
          exact htru
        have h1 := ih _ (by have := G.rank_lt v j next₂ false hv; omega) heq_f rfl
        have h2 := ih _ (by have := G.rank_lt v j next₂ true hv; omega) heq_t rfl
        exact G.elim v j next₂ hv (h1.symm.trans h2)
    | branch i next₁ =>
      cases hv : G.node v with
      | sink b₂ =>
        exfalso
        have heq_f : ∀ x, G.evalNode x (next₁ false) = G.evalNode x v := by
          intro x
          have hfls := hsem (Function.update x i false)
          rw [G.evalNode_branch _ hu, Function.update_self,
            G.evalNode_update_of_lt _ _ _ (G.ordered u i next₁ false hu),
            G.evalNode_sink _ hv] at hfls
          rw [G.evalNode_sink _ hv]
          exact hfls
        have heq_t : ∀ x, G.evalNode x (next₁ true) = G.evalNode x v := by
          intro x
          have htru := hsem (Function.update x i true)
          rw [G.evalNode_branch _ hu, Function.update_self,
            G.evalNode_update_of_lt _ _ _ (G.ordered u i next₁ true hu),
            G.evalNode_sink _ hv] at htru
          rw [G.evalNode_sink _ hv]
          exact htru
        have h1 := ih _ (by have := G.rank_lt u i next₁ false hu; omega) heq_f rfl
        have h2 := ih _ (by have := G.rank_lt u i next₁ true hu; omega) heq_t rfl
        exact G.elim u i next₁ hu (h1.trans h2.symm)
      | branch j next₂ =>
        rcases lt_trichotomy (ord i).val (ord j).val with hij | hij | hji
        · exfalso
          have hfls_eq : ∀ x, G.evalNode x (next₁ false) = G.evalNode x v := by
            intro x
            have hfls := hsem (Function.update x i false)
            rw [G.evalNode_branch _ hu, Function.update_self,
              G.evalNode_update_of_lt _ _ _ (G.ordered u i next₁ false hu),
              G.evalNode_update_of_lt _ _ _ (by simp [hv, hij])] at hfls
            exact hfls
          have htru_eq : ∀ x, G.evalNode x (next₁ true) = G.evalNode x v := by
            intro x
            have htru := hsem (Function.update x i true)
            rw [G.evalNode_branch _ hu, Function.update_self,
              G.evalNode_update_of_lt _ _ _ (G.ordered u i next₁ true hu),
              G.evalNode_update_of_lt _ _ _ (by simp [hv, hij])] at htru
            exact htru
          have h1 := ih _ (by have := G.rank_lt u i next₁ false hu; omega) hfls_eq rfl
          have h2 := ih _ (by have := G.rank_lt u i next₁ true hu; omega) htru_eq rfl
          exact G.elim u i next₁ hu (h1.trans h2.symm)
        · have hij_eq : i = j := ord.injective (Fin.ext hij)
          subst hij_eq
          have hchildren : ∀ b, next₁ b = next₂ b := by
            intro b
            have hb_sem : ∀ x, G.evalNode x (next₁ b) = G.evalNode x (next₂ b) := by
              intro x
              have hx := hsem (Function.update x i b)
              rw [G.evalNode_branch _ hu, G.evalNode_branch _ hv, Function.update_self,
                G.evalNode_update_of_lt _ _ _ (G.ordered u i next₁ b hu),
                G.evalNode_update_of_lt _ _ _ (G.ordered v i next₂ b hv)] at hx
              exact hx
            have hlt₁ := G.rank_lt u i next₁ b hu
            have hlt₂ := G.rank_lt v i next₂ b hv
            exact ih _ (by omega) hb_sem rfl
          exact unique_decision_nodes_of_isomorphicRule G.iso hu hv
            (hchildren false) (hchildren true)
        · exfalso
          have hfls_eq : ∀ x, G.evalNode x u = G.evalNode x (next₂ false) := by
            intro x
            have hfls := hsem (Function.update x j false)
            rw [G.evalNode_branch _ hv, Function.update_self,
              G.evalNode_update_of_lt _ _ _ (G.ordered v j next₂ false hv),
              G.evalNode_update_of_lt _ _ _ (by simp [hu, hji])] at hfls
            exact hfls
          have htru_eq : ∀ x, G.evalNode x u = G.evalNode x (next₂ true) := by
            intro x
            have htru := hsem (Function.update x j true)
            rw [G.evalNode_branch _ hv, Function.update_self,
              G.evalNode_update_of_lt _ _ _ (G.ordered v j next₂ true hv),
              G.evalNode_update_of_lt _ _ _ (by simp [hu, hji])] at htru
            exact htru
          have h1 := ih _ (by have := G.rank_lt v j next₂ false hv; omega) hfls_eq rfl
          have h2 := ih _ (by have := G.rank_lt v j next₂ true hv; omega) htru_eq rfl
          exact G.elim v j next₂ hv (h1.symm.trans h2)

/-- Cross-graph semantic matching: if `u ∈ Node₁` and `v ∈ Node₂` compute the same Boolean
function in two ROBDDs with the same ordering `ord`, then either both are identical terminals or
both branch on the same variable with semantically identical children. -/
theorem robdd_step_match (G₁ : ROBDDGraph n ord Node₁) (G₂ : ROBDDGraph n ord Node₂)
    {u : Node₁} {v : Node₂} (hsem : ∀ x, G₁.evalNode x u = G₂.evalNode x v) :
    (∃ b, G₁.node u = .sink b ∧ G₂.node v = .sink b) ∨
      ∃ i next₁ next₂, G₁.node u = .branch i next₁ ∧ G₂.node v = .branch i next₂ ∧
        ∀ b x, G₁.evalNode x (next₁ b) = G₂.evalNode x (next₂ b) := by
  cases hu : G₁.node u with
  | sink b₁ =>
    cases hv : G₂.node v with
    | sink b₂ =>
      have hb : b₁ = b₂ := by
        have h0 := hsem (fun _ => false)
        rw [G₁.evalNode_sink _ hu, G₂.evalNode_sink _ hv] at h0
        exact h0
      subst hb
      exact Or.inl ⟨b₁, rfl, rfl⟩
    | branch j next₂ =>
      exfalso
      have heq : ∀ x, G₂.evalNode x (next₂ false) = G₂.evalNode x (next₂ true) := by
        intro x
        have hfls := hsem (Function.update x j false)
        have htru := hsem (Function.update x j true)
        rw [G₁.evalNode_sink _ hu, G₂.evalNode_branch _ hv, Function.update_self,
          G₂.evalNode_update_of_lt _ _ _ (G₂.ordered v j next₂ false hv)] at hfls
        rw [G₁.evalNode_sink _ hu, G₂.evalNode_branch _ hv, Function.update_self,
          G₂.evalNode_update_of_lt _ _ _ (G₂.ordered v j next₂ true hv)] at htru
        exact hfls.symm.trans htru
      exact G₂.elim v j next₂ hv (G₂.evalNode_injective heq)
  | branch i next₁ =>
    cases hv : G₂.node v with
    | sink b₂ =>
      exfalso
      have heq : ∀ x, G₁.evalNode x (next₁ false) = G₁.evalNode x (next₁ true) := by
        intro x
        have hfls := hsem (Function.update x i false)
        have htru := hsem (Function.update x i true)
        rw [G₁.evalNode_branch _ hu, Function.update_self,
          G₁.evalNode_update_of_lt _ _ _ (G₁.ordered u i next₁ false hu),
          G₂.evalNode_sink _ hv] at hfls
        rw [G₁.evalNode_branch _ hu, Function.update_self,
          G₁.evalNode_update_of_lt _ _ _ (G₁.ordered u i next₁ true hu),
          G₂.evalNode_sink _ hv] at htru
        exact hfls.trans htru.symm
      exact G₁.elim u i next₁ hu (G₁.evalNode_injective heq)
    | branch j next₂ =>
      rcases lt_trichotomy (ord i).val (ord j).val with hij | hij | hji
      · exfalso
        have heq : ∀ x, G₁.evalNode x (next₁ false) = G₁.evalNode x (next₁ true) := by
          intro x
          have hfls := hsem (Function.update x i false)
          have htru := hsem (Function.update x i true)
          rw [G₁.evalNode_branch _ hu, Function.update_self,
            G₁.evalNode_update_of_lt _ _ _ (G₁.ordered u i next₁ false hu),
            G₂.evalNode_update_of_lt _ _ _ (by simp [hv, hij])] at hfls
          rw [G₁.evalNode_branch _ hu, Function.update_self,
            G₁.evalNode_update_of_lt _ _ _ (G₁.ordered u i next₁ true hu),
            G₂.evalNode_update_of_lt _ _ _ (by simp [hv, hij])] at htru
          exact hfls.trans htru.symm
        exact G₁.elim u i next₁ hu (G₁.evalNode_injective heq)
      · have hij_eq : i = j := ord.injective (Fin.ext hij)
        subst hij_eq
        refine Or.inr ⟨i, next₁, next₂, rfl, rfl, fun b x => ?_⟩
        have hx := hsem (Function.update x i b)
        rw [G₁.evalNode_branch _ hu, G₂.evalNode_branch _ hv, Function.update_self,
          G₁.evalNode_update_of_lt _ _ _ (G₁.ordered u i next₁ b hu),
          G₂.evalNode_update_of_lt _ _ _ (G₂.ordered v i next₂ b hv)] at hx
        exact hx
      · exfalso
        have heq : ∀ x, G₂.evalNode x (next₂ false) = G₂.evalNode x (next₂ true) := by
          intro x
          have hfls := hsem (Function.update x j false)
          have htru := hsem (Function.update x j true)
          rw [G₂.evalNode_branch _ hv, Function.update_self,
            G₂.evalNode_update_of_lt _ _ _ (G₂.ordered v j next₂ false hv),
            G₁.evalNode_update_of_lt _ _ _ (by simp [hu, hji])] at hfls
          rw [G₂.evalNode_branch _ hv, Function.update_self,
            G₂.evalNode_update_of_lt _ _ _ (G₂.ordered v j next₂ true hv),
            G₁.evalNode_update_of_lt _ _ _ (by simp [hu, hji])] at htru
          exact hfls.symm.trans htru
        exact G₂.elim v j next₂ hv (G₂.evalNode_injective heq)

private theorem exists_match_of_reachable (G₁ : ROBDDGraph n ord Node₁)
    (G₂ : ROBDDGraph n ord Node₂) {u₀ u : Node₁} (hreach : BDDReachable G₁.node u₀ u)
    {v₀ : Node₂} (hsem₀ : ∀ x, G₁.evalNode x u₀ = G₂.evalNode x v₀) :
    ∃ v : Node₂, ∀ x, G₁.evalNode x u = G₂.evalNode x v := by
  induction hreach generalizing v₀ with
  | refl => exact ⟨v₀, hsem₀⟩
  | step b hu _ ih =>
    rcases robdd_step_match G₁ G₂ hsem₀ with ⟨c, hc, _⟩ | ⟨i, next₁, next₂, h₁, _, hchild⟩
    · rw [hu] at hc; cases hc
    · rw [hu] at h₁
      cases h₁
      exact ih (hchild b)

/-- **Bryant's Canonicity Theorem** (`main.tex:79`): any two ROBDDs with the same variable
ordering computing the same Boolean function admit a unique graph isomorphism preserving root
and node structure. -/
theorem robdd_canonical_equiv (G₁ : ROBDDGraph n ord Node₁) (G₂ : ROBDDGraph n ord Node₂)
    (hsem : ∀ x, G₁.eval x = G₂.eval x) :
    ∃! e : Node₁ ≃ Node₂, e G₁.start = G₂.start ∧
      ∀ u, G₂.node (e u) = mapStep e (G₁.node u) := by
  classical
  have hmatch₁ : ∀ u : Node₁, ∃ v : Node₂, ∀ x, G₁.evalNode x u = G₂.evalNode x v := fun u =>
    exists_match_of_reachable G₁ G₂ (G₁.reachable u) hsem
  have hmatch₂ : ∀ v : Node₂, ∃ u : Node₁, ∀ x, G₂.evalNode x v = G₁.evalNode x u := fun v =>
    exists_match_of_reachable G₂ G₁ (G₂.reachable v) (fun x => (hsem x).symm)
  let toFun : Node₁ → Node₂ := fun u => (hmatch₁ u).choose
  let invFun : Node₂ → Node₁ := fun v => (hmatch₂ v).choose
  have hto : ∀ u x, G₁.evalNode x u = G₂.evalNode x (toFun u) := fun u => (hmatch₁ u).choose_spec
  have hinv : ∀ v x, G₂.evalNode x v = G₁.evalNode x (invFun v) := fun v => (hmatch₂ v).choose_spec
  let e : Node₁ ≃ Node₂ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun u =>
        G₁.evalNode_injective fun x => (hinv (toFun u) x).symm.trans (hto u x).symm
      right_inv := fun v =>
        G₂.evalNode_injective fun x => (hto (invFun v) x).symm.trans (hinv v x).symm }
  have he_start : e G₁.start = G₂.start :=
    G₂.evalNode_injective fun x => (hto G₁.start x).symm.trans (hsem x)
  have he_node : ∀ u, G₂.node (e u) = mapStep e (G₁.node u) := by
    intro u
    rcases robdd_step_match G₁ G₂ (hto u) with ⟨b, h₁, h₂⟩ | ⟨i, next₁, next₂, h₁, h₂, hchild⟩
    · change G₂.node (toFun u) = mapStep e (G₁.node u)
      rw [h₁, h₂]; rfl
    · change G₂.node (toFun u) = mapStep e (G₁.node u)
      rw [h₁, h₂]
      simp only [mapStep, BranchingProgram.Step.branch.injEq, true_and]
      funext b
      exact G₂.evalNode_injective fun x => (hchild b x).symm.trans (hto (next₁ b) x)
  refine ⟨e, ⟨he_start, he_node⟩, ?_⟩
  intro e' ⟨_, he'_node⟩
  have hsem' : ∀ u x, G₁.evalNode x u = G₂.evalNode x (e' u) := by
    intro u
    induction hr : G₁.rank u using Nat.strong_induction_on generalizing u with
    | ind r ih =>
      intro x
      cases hu : G₁.node u with
      | sink b =>
        have hv : G₂.node (e' u) = .sink b := by simpa [hu, mapStep] using he'_node u
        rw [G₁.evalNode_sink x hu, G₂.evalNode_sink x hv]
      | branch i next =>
        have hv : G₂.node (e' u) = .branch i (e' ∘ next) := by
          simpa [hu, mapStep] using he'_node u
        rw [G₁.evalNode_branch x hu, G₂.evalNode_branch x hv]
        exact ih _ (hr ▸ G₁.rank_lt u i next (x i) hu) _ rfl x
  ext u
  exact G₂.evalNode_injective fun x => (hsem' u x).symm.trans (hto u x)

/-- Corollary of Bryant's canonicity: any two ROBDDs computing the same Boolean function under
the same variable ordering have the exact same number of nodes (`main.tex:79`). -/
theorem robdd_card_eq [Fintype Node₁] [Fintype Node₂]
    (G₁ : ROBDDGraph n ord Node₁) (G₂ : ROBDDGraph n ord Node₂)
    (hsem : ∀ x, G₁.eval x = G₂.eval x) :
    Fintype.card Node₁ = Fintype.card Node₂ := by
  obtain ⟨e, -, -⟩ := robdd_canonical_equiv G₁ G₂ hsem
  exact Fintype.card_congr e

/-- Variant of `robdd_card_eq` accepting equal variable orderings `ord₁ = ord₂`. -/
theorem robdd_card_eq_of_ord_eq {ord₁ ord₂ : Equiv.Perm (Fin n)} (hord : ord₁ = ord₂)
    [Fintype Node₁] [Fintype Node₂]
    (G₁ : ROBDDGraph n ord₁ Node₁) (G₂ : ROBDDGraph n ord₂ Node₂)
    (hsem : ∀ x, G₁.eval x = G₂.eval x) :
    Fintype.card Node₁ = Fintype.card Node₂ := by
  subst hord
  exact robdd_card_eq G₁ G₂ hsem

/-- **ROBDD SAT characterization** (`main.tex:79, 159`): an ROBDD represents a satisfiable
Boolean function iff its root is not the `⊥` terminal. -/
theorem robdd_sat_iff_start_ne_false (G : ROBDDGraph n ord Node₁) :
    (∃ x, G.eval x = true) ↔ G.node G.start ≠ .sink false := by
  constructor
  · rintro ⟨x, hx⟩ hfalse
    have := G.evalNode_sink x hfalse
    exact Bool.false_ne_true (this.symm.trans hx)
  · intro hne
    by_contra hunsat
    push Not at hunsat
    cases hs : G.node G.start with
    | sink b =>
      cases b
      · exact hne hs
      · exact Bool.false_ne_true (((G.evalNode_sink (fun _ => false) hs).symm.trans
          (Bool.eq_false_iff.mpr (hunsat (fun _ => false)))).symm)
    | branch i next =>
      have hconst : ∀ x, G.evalNode x (next false) = G.evalNode x (next true) := by
        intro x
        have hfls := Bool.eq_false_iff.mpr (hunsat (Function.update x i false))
        have htru := Bool.eq_false_iff.mpr (hunsat (Function.update x i true))
        rw [ROBDDGraph.eval, G.evalNode_branch _ hs, Function.update_self,
          G.evalNode_update_of_lt _ _ _ (G.ordered G.start i next false hs)] at hfls
        rw [ROBDDGraph.eval, G.evalNode_branch _ hs, Function.update_self,
          G.evalNode_update_of_lt _ _ _ (G.ordered G.start i next true hs)] at htru
        exact hfls.trans htru.symm
      exact G.elim G.start i next hs (G.evalNode_injective hconst)

/-- **ROBDD tautology characterization**: an ROBDD represents the constant `true` function iff
its root is the `⊤` terminal. -/
theorem robdd_tautology_iff_start_eq_true (G : ROBDDGraph n ord Node₁) :
    (∀ x, G.eval x = true) ↔ G.node G.start = .sink true := by
  constructor
  · intro htaut
    cases hs : G.node G.start with
    | sink b =>
      cases b
      · exact absurd (htaut (fun _ => false))
          (by rw [ROBDDGraph.eval, G.evalNode_sink _ hs]; decide)
      · rfl
    | branch i next =>
      exfalso
      have hconst : ∀ x, G.evalNode x (next false) = G.evalNode x (next true) := by
        intro x
        have hfls := htaut (Function.update x i false)
        have htru := htaut (Function.update x i true)
        rw [ROBDDGraph.eval, G.evalNode_branch _ hs, Function.update_self,
          G.evalNode_update_of_lt _ _ _ (G.ordered G.start i next false hs)] at hfls
        rw [ROBDDGraph.eval, G.evalNode_branch _ hs, Function.update_self,
          G.evalNode_update_of_lt _ _ _ (G.ordered G.start i next true hs)] at htru
        exact hfls.trans htru.symm
      exact G.elim G.start i next hs (G.evalNode_injective hconst)
  · intro htrue x
    exact G.evalNode_sink x htrue

end Canonicity

/-! ### Accepting paths: shortest/simplest and complete ROBDD SAT solutions (`main.tex:159`) -/

section AcceptingPaths

variable {n : ℕ} {ord : Equiv.Perm (Fin n)} {Node : Type*}

/-- An accepting root-to-`⊤` path in an ROBDD, recorded as the list of `(variable, value)` pairs
traversed along the path (`main.tex:159`). -/
inductive IsAcceptingPath (G : ROBDDGraph n ord Node) : Node → List (Fin n × Bool) → Prop
  /-- The `⊤` terminal accepts with the empty partial assignment. -/
  | sink_true {v : Node} (hv : G.node v = .sink true) : IsAcceptingPath G v []
  /-- A decision node accepts by following branch `b` and prepending `(i, b)`. -/
  | branch {v : Node} {i : Fin n} {next : Bool → Node} (b : Bool)
      (hv : G.node v = .branch i next) {p : List (Fin n × Bool)}
      (hp : IsAcceptingPath G (next b) p) :
      IsAcceptingPath G v ((i, b) :: p)

/-- Soundness of ROBDD accepting paths (`main.tex:159`): every total assignment agreeing with an
accepting path evaluates the ROBDD to `true`. -/
theorem evalNode_eq_true_of_isAcceptingPath {G : ROBDDGraph n ord Node} {v : Node}
    {p : List (Fin n × Bool)} (hp : IsAcceptingPath G v p) (x : Fin n → Bool)
    (hx : ∀ lb ∈ p, x lb.1 = lb.2) : G.evalNode x v = true := by
  induction hp with
  | sink_true hv => exact G.evalNode_sink x hv
  | branch b hv _ ih =>
    rw [G.evalNode_branch x hv]
    have hxi : x _ = b := hx (_, b) List.mem_cons_self
    rw [hxi]
    exact ih fun lb hlb => hx lb (List.mem_cons_of_mem _ hlb)

/-- Completeness of ROBDD accepting paths (`main.tex:159`): every satisfying assignment `x`
follows an accepting path from `v` to `⊤`. -/
theorem exists_isAcceptingPath_of_evalNode_eq_true (G : ROBDDGraph n ord Node) (x : Fin n → Bool)
    (v : Node) (hx : G.evalNode x v = true) :
    ∃ p : List (Fin n × Bool), IsAcceptingPath G v p ∧ ∀ lb ∈ p, x lb.1 = lb.2 := by
  induction hr : G.rank v using Nat.strong_induction_on generalizing v with
  | ind r ih =>
    cases hv : G.node v with
    | sink b =>
      rw [G.evalNode_sink x hv] at hx
      subst hx
      exact ⟨[], .sink_true hv, fun _ h => by cases h⟩
    | branch i next =>
      rw [G.evalNode_branch x hv] at hx
      obtain ⟨p, hp, hxp⟩ := ih _ (hr ▸ G.rank_lt v i next (x i) hv) _ hx rfl
      refine ⟨(i, x i) :: p, .branch (x i) hv hp, ?_⟩
      intro lb hlb
      rcases List.mem_cons.mp hlb with rfl | hlb'
      · rfl
      · exact hxp lb hlb'

/-- **Complete ROBDD solution characterization** (`main.tex:159`): `x` satisfies `G` iff `x`
extends an accepting path from `G.start` to `⊤`. -/
theorem robdd_eval_eq_true_iff_exists_acceptingPath (G : ROBDDGraph n ord Node)
    (x : Fin n → Bool) :
    G.eval x = true ↔
      ∃ p : List (Fin n × Bool), IsAcceptingPath G G.start p ∧ ∀ lb ∈ p, x lb.1 = lb.2 :=
  ⟨exists_isAcceptingPath_of_evalNode_eq_true G x G.start,
    fun ⟨_, hp, hx⟩ => evalNode_eq_true_of_isAcceptingPath hp x hx⟩

/-- **Shortest/simplest solution existence** (`main.tex:159`): every satisfiable ROBDD admits a
minimum-length accepting partial assignment `p` whose every extension satisfies `G`. -/
theorem exists_shortest_acceptingPath (G : ROBDDGraph n ord Node)
    (hsat : G.node G.start ≠ .sink false) :
    ∃ p : List (Fin n × Bool), IsAcceptingPath G G.start p ∧
      (∀ q, IsAcceptingPath G G.start q → p.length ≤ q.length) ∧
      ∀ x : Fin n → Bool, (∀ lb ∈ p, x lb.1 = lb.2) → G.eval x = true := by
  classical
  obtain ⟨x₀, hx₀⟩ := (robdd_sat_iff_start_ne_false G).mpr hsat
  obtain ⟨p₀, hp₀, -⟩ := exists_isAcceptingPath_of_evalNode_eq_true G x₀ G.start hx₀
  let P : ℕ → Prop := fun k => ∃ p, IsAcceptingPath G G.start p ∧ p.length = k
  have hex : ∃ k, P k := ⟨p₀.length, p₀, hp₀, rfl⟩
  obtain ⟨p, hp, hlen⟩ := Nat.find_spec hex
  refine ⟨p, hp, fun q hq => ?_, fun x hx => evalNode_eq_true_of_isAcceptingPath hp x hx⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨q, hq, rfl⟩

end AcceptingPaths

/-! ### Constructive BDT-to-ROBDD reduction (`main.tex:79, 126`) -/

/-- A Binary Decision Tree (BDT) over `Fin n` (`main.tex:79, 126`). -/
inductive BDT (n : ℕ) : Type
  /-- Terminal leaf (`⊥` or `⊤`). -/
  | leaf (b : Bool)
  /-- Decision node branching on variable `var` with `low` (`false`) and `high` (`true`)
  subtrees. -/
  | branch (var : Fin n) (low high : BDT n)
  deriving DecidableEq, Repr

namespace BDT

variable {n : ℕ}

/-- Evaluate a BDT on assignment `x : Fin n → Bool`. -/
def eval (x : Fin n → Bool) : BDT n → Bool
  | .leaf b => b
  | .branch i l h => if x i then h.eval x else l.eval x

/-- Level of a BDT root under ordering `ord`. -/
def rootLevel (ord : Equiv.Perm (Fin n)) : BDT n → ℕ
  | .leaf _ => n
  | .branch i _ _ => (ord i).val

/-- A BDT is ordered with respect to `ord` if every edge strictly increases variable level. -/
def IsOrdered (ord : Equiv.Perm (Fin n)) : BDT n → Prop
  | .leaf _ => True
  | .branch i l h =>
    (ord i).val < l.rootLevel ord ∧ (ord i).val < h.rootLevel ord ∧
      l.IsOrdered ord ∧ h.IsOrdered ord

/-- A BDT satisfies the elimination rule if no node has identical `low` and `high` subtrees. -/
def IsEliminated : BDT n → Prop
  | .leaf _ => True
  | .branch _ l h => l ≠ h ∧ l.IsEliminated ∧ h.IsEliminated

/-- Apply the elimination rule bottom-up (`main.tex:79`): replace redundant nodes (`low = high`)
by their common child. -/
def reduce : BDT n → BDT n
  | .leaf b => .leaf b
  | .branch i l h =>
    let l' := l.reduce
    let h' := h.reduce
    if l' = h' then l' else .branch i l' h'

/-- Elimination reduction preserves Boolean evaluation. -/
theorem eval_reduce (x : Fin n → Bool) (t : BDT n) : t.reduce.eval x = t.eval x := by
  induction t with
  | leaf b => rfl
  | branch i l h ihl ihh =>
    simp only [reduce, eval]
    by_cases heq : l.reduce = h.reduce
    · simp only [heq, ↓reduceIte]
      cases hxi : x i
      · simpa [← heq] using ihl
      · simpa using ihh
    · simp only [heq, ↓reduceIte, eval]
      cases x i <;> simp [ihl, ihh]

/-- Elimination reduction of an ordered BDT does not decrease root level and preserves ordering. -/
theorem rootLevel_and_isOrdered_reduce (ord : Equiv.Perm (Fin n)) {t : BDT n}
    (hord : t.IsOrdered ord) :
    t.rootLevel ord ≤ t.reduce.rootLevel ord ∧ t.reduce.IsOrdered ord := by
  induction t with
  | leaf b => exact ⟨le_rfl, trivial⟩
  | branch i l h ihl ihh =>
    obtain ⟨hl_lt, hh_lt, hl_ord, hh_ord⟩ := hord
    obtain ⟨hl_le, hl_red⟩ := ihl hl_ord
    obtain ⟨hh_le, hh_red⟩ := ihh hh_ord
    simp only [reduce]
    by_cases heq : l.reduce = h.reduce
    · simp only [heq, ↓reduceIte]
      exact ⟨le_of_lt (lt_of_lt_of_le hh_lt hh_le), hh_red⟩
    · simp only [heq, ↓reduceIte, rootLevel, IsOrdered]
      exact ⟨le_rfl, lt_of_lt_of_le hl_lt hl_le, lt_of_lt_of_le hh_lt hh_le, hl_red, hh_red⟩

/-- `reduce` produces a BDT satisfying the elimination rule. -/
theorem isEliminated_reduce (t : BDT n) : t.reduce.IsEliminated := by
  induction t with
  | leaf b => trivial
  | branch i l h ihl ihh =>
    simp only [reduce]
    by_cases heq : l.reduce = h.reduce
    · simp only [heq, ↓reduceIte]
      exact ihh
    · simp only [heq, ↓reduceIte, IsEliminated]
      exact ⟨heq, ihl, ihh⟩

/-- The finite set of all distinct subtrees of a BDT (deduplicating isomorphic subtrees). -/
def subtrees : BDT n → Finset (BDT n)
  | .leaf b => {.leaf b}
  | .branch i l h => insert (.branch i l h) (l.subtrees ∪ h.subtrees)

/-- Every BDT belongs to its own `subtrees`. -/
theorem self_mem_subtrees (t : BDT n) : t ∈ t.subtrees := by
  cases t <;> simp [subtrees]

/-- Subtrees of a child are subtrees of the parent. -/
theorem subtrees_subset_of_mem {t s : BDT n} (hs : s ∈ t.subtrees) : s.subtrees ⊆ t.subtrees := by
  induction t with
  | leaf b =>
    simp only [subtrees, Finset.mem_singleton] at hs
    subst hs
    exact Finset.Subset.rfl
  | branch i l h ihl ihh =>
    simp only [subtrees, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | hl | hh
    · exact Finset.Subset.rfl
    · exact (ihl hl).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihh hh).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- If a branch node is in `t.subtrees`, both children belong to `t.subtrees`. -/
theorem children_mem_subtrees {t l h : BDT n} {i : Fin n}
    (hmem : BDT.branch i l h ∈ t.subtrees) : l ∈ t.subtrees ∧ h ∈ t.subtrees := by
  have hsub := subtrees_subset_of_mem hmem
  exact ⟨hsub (by simp [subtrees, self_mem_subtrees]),
    hsub (by simp [subtrees, self_mem_subtrees])⟩

/-- Every subtree of an ordered BDT is ordered. -/
theorem isOrdered_of_mem_subtrees {ord : Equiv.Perm (Fin n)} {t s : BDT n}
    (hord : t.IsOrdered ord) (hs : s ∈ t.subtrees) : s.IsOrdered ord := by
  induction t with
  | leaf b =>
    simp only [subtrees, Finset.mem_singleton] at hs
    subst hs
    exact hord
  | branch i l h ihl ihh =>
    simp only [subtrees, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | hl | hh
    · exact hord
    · exact ihl hord.2.2.1 hl
    · exact ihh hord.2.2.2 hh

/-- Every subtree of an eliminated BDT satisfies the elimination rule. -/
theorem isEliminated_of_mem_subtrees {t s : BDT n} (helim : t.IsEliminated) (hs : s ∈ t.subtrees) :
    s.IsEliminated := by
  induction t with
  | leaf b =>
    simp only [subtrees, Finset.mem_singleton] at hs
    subst hs
    exact helim
  | branch i l h ihl ihh =>
    simp only [subtrees, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | hl | hh
    · exact helim
    · exact ihl helim.2.1 hl
    · exact ihh helim.2.2 hh

private def subtreeStep (r : BDT n) (u : {s : BDT n // s ∈ r.subtrees}) :
    BranchingProgram.Step (Fin n) Bool {s : BDT n // s ∈ r.subtrees} :=
  match hu : u.val with
  | .leaf b => .sink b
  | .branch i l h =>
    have hmem : BDT.branch i l h ∈ r.subtrees := hu ▸ u.property
    .branch i fun b =>
      if b then ⟨h, (children_mem_subtrees hmem).2⟩ else ⟨l, (children_mem_subtrees hmem).1⟩

private theorem stepLevel_subtreeStep (ord : Equiv.Perm (Fin n)) (r : BDT n)
    (u : {s : BDT n // s ∈ r.subtrees}) :
    stepLevel ord (subtreeStep r u) = u.val.rootLevel ord := by
  rcases u with ⟨s, hs⟩
  cases s <;> simp [subtreeStep, rootLevel]

private theorem bddReachable_subtreeStep (r : BDT n) {t : BDT n} (ht : t ∈ r.subtrees)
    {s : BDT n} (hs : s ∈ t.subtrees) :
    BDDReachable (subtreeStep r) ⟨t, ht⟩ ⟨s, subtrees_subset_of_mem ht hs⟩ := by
  induction t with
  | leaf b =>
    simp only [subtrees, Finset.mem_singleton] at hs
    subst hs
    exact .refl _
  | branch i l h ihl ihh =>
    simp only [subtrees, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | hl | hh
    · exact .refl _
    · have hchild := children_mem_subtrees ht
      have hstep : subtreeStep r ⟨.branch i l h, ht⟩ =
          .branch i (fun b => if b then ⟨h, hchild.2⟩ else ⟨l, hchild.1⟩) := by
        simp [subtreeStep]
      exact .step false hstep (ihl hchild.1 hl)
    · have hchild := children_mem_subtrees ht
      have hstep : subtreeStep r ⟨.branch i l h, ht⟩ =
          .branch i (fun b => if b then ⟨h, hchild.2⟩ else ⟨l, hchild.1⟩) := by
        simp [subtreeStep]
      exact .step true hstep (ihh hchild.2 hh)

/-- **BDT-to-ROBDD conversion** (`main.tex:79, 126`): given any ordered `BDT` `t`, apply the
elimination rule (`t.reduce`) and isomorphic merging (`subtrees` deduplication) to obtain a
canonical `ROBDDGraph` on the finite node type `{s // s ∈ t.reduce.subtrees}`. -/
def toROBDD (ord : Equiv.Perm (Fin n)) (t : BDT n) (hord : t.IsOrdered ord) :
    ROBDDGraph n ord {s : BDT n // s ∈ t.reduce.subtrees} where
  start := ⟨t.reduce, self_mem_subtrees t.reduce⟩
  node := subtreeStep t.reduce
  ordered := by
    have hred_ord := (rootLevel_and_isOrdered_reduce ord hord).2
    intro ⟨s, hs⟩ i next b hnode
    cases s with
    | leaf c => simp [subtreeStep] at hnode
    | branch j l h =>
      simp only [subtreeStep, BranchingProgram.Step.branch.injEq] at hnode
      obtain ⟨rfl, rfl⟩ := hnode
      have hso := isOrdered_of_mem_subtrees hred_ord hs
      rw [stepLevel_subtreeStep]
      cases b
      · exact hso.1
      · exact hso.2.1
  elim := by
    have hred_elim := isEliminated_reduce t
    intro ⟨s, hs⟩ i next hnode
    cases s with
    | leaf c => simp [subtreeStep] at hnode
    | branch j l h =>
      simp only [subtreeStep, BranchingProgram.Step.branch.injEq] at hnode
      obtain ⟨rfl, rfl⟩ := hnode
      have hse := isEliminated_of_mem_subtrees hred_elim hs
      intro heq
      exact hse.1 (congrArg Subtype.val heq)
  iso := by
    intro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
    cases s₁ <;> cases s₂
    · simp only [subtreeStep, BranchingProgram.Step.sink.injEq] at heq
      subst heq; rfl
    · simp only [subtreeStep, reduceCtorEq] at heq
    · simp only [subtreeStep, reduceCtorEq] at heq
    · simp only [subtreeStep, BranchingProgram.Step.branch.injEq] at heq
      obtain ⟨rfl, hfn⟩ := heq
      have hlow : _ = _ := congrArg Subtype.val (congrFun hfn false)
      have hhigh : _ = _ := congrArg Subtype.val (congrFun hfn true)
      simp only [Bool.false_eq_true, ↓reduceIte] at hlow hhigh
      subst hlow; subst hhigh; rfl
  reachable := by
    intro ⟨s, hs⟩
    exact bddReachable_subtreeStep t.reduce (self_mem_subtrees t.reduce) hs

/-- `BDT.toROBDD` preserves Boolean evaluation (`main.tex:79, 126`). -/
theorem eval_toROBDD (ord : Equiv.Perm (Fin n)) (t : BDT n) (hord : t.IsOrdered ord)
    (x : Fin n → Bool) : (t.toROBDD ord hord).eval x = t.eval x := by
  have aux : ∀ u : {s : BDT n // s ∈ t.reduce.subtrees},
      (t.toROBDD ord hord).evalNode x u = u.val.eval x := by
    intro u
    induction hr : (t.toROBDD ord hord).rank u using Nat.strong_induction_on generalizing u with
    | ind r ih =>
      rcases u with ⟨s, hs⟩
      cases s with
      | leaf b =>
        have hnode : (t.toROBDD ord hord).node ⟨.leaf b, hs⟩ = .sink b := by
          simp [toROBDD, subtreeStep]
        rw [(t.toROBDD ord hord).evalNode_sink x hnode]
        rfl
      | branch i l h =>
        have hchild := children_mem_subtrees hs
        have hnode : (t.toROBDD ord hord).node ⟨.branch i l h, hs⟩ =
            .branch i (fun b => if b then ⟨h, hchild.2⟩ else ⟨l, hchild.1⟩) := by
          simp [toROBDD, subtreeStep]
        rw [(t.toROBDD ord hord).evalNode_branch x hnode]
        have hlt := (t.toROBDD ord hord).rank_lt _ i _ (x i) hnode
        rw [ih _ (hr ▸ hlt) _ rfl]
        cases hxi : x i <;> simp [eval, hxi]
  simpa [ROBDDGraph.eval, toROBDD, eval_reduce] using aux ⟨t.reduce, self_mem_subtrees t.reduce⟩

/-- Build the full ordered BDT of a Boolean function `f : (Fin n → Bool) → Bool` by Shannon
expansion along `ord` starting from layer `k`. -/
def ofBoolFunAux (ord : Equiv.Perm (Fin n)) (k : ℕ) (f : (Fin n → Bool) → Bool) : BDT n :=
  if hlt : k < n then
    let v := ord.symm ⟨k, hlt⟩
    .branch v
      (ofBoolFunAux ord (k + 1) (fun x => f (Function.update x v false)))
      (ofBoolFunAux ord (k + 1) (fun x => f (Function.update x v true)))
  else
    .leaf (f fun _ => false)
termination_by n - k

/-- Full ordered BDT of `f` along variable ordering `ord`. -/
def ofBoolFun (ord : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) : BDT n :=
  ofBoolFunAux ord 0 f

private theorem rootLevel_ofBoolFunAux (ord : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n)
    (f : (Fin n → Bool) → Bool) :
    (ofBoolFunAux ord k f).rootLevel ord = k := by
  rw [ofBoolFunAux]
  split_ifs with hlt
  · simp [rootLevel]
  · have : k = n := by omega
    simp [rootLevel, this]

private theorem isOrdered_ofBoolFunAux (ord : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n)
    (f : (Fin n → Bool) → Bool) :
    (ofBoolFunAux ord k f).IsOrdered ord := by
  induction hd : n - k generalizing k f with
  | zero =>
    have hkn : ¬ k < n := by omega
    rw [ofBoolFunAux]
    simp [hkn, IsOrdered]
  | succ d ih =>
    have hlt : k < n := by omega
    rw [ofBoolFunAux]
    simp only [hlt, ↓reduceDIte, IsOrdered, Equiv.apply_symm_apply,
      rootLevel_ofBoolFunAux ord (k + 1) hlt]
    exact ⟨Nat.lt_succ_self k, Nat.lt_succ_self k,
      ih (k + 1) hlt _ (by omega), ih (k + 1) hlt _ (by omega)⟩

private theorem eval_ofBoolFunAux (ord : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n)
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (hindep : ∀ y, (∀ j : Fin n, k ≤ (ord j).val → y j = x j) → f y = f x) :
    (ofBoolFunAux ord k f).eval x = f x := by
  induction hd : n - k generalizing k f x with
  | zero =>
    have hkn : ¬ k < n := by omega
    rw [ofBoolFunAux]
    simp only [hkn, ↓reduceDIte, eval]
    exact hindep (fun _ => false) fun j hj => by
      have := (ord j).isLt
      omega
  | succ d ih =>
    have hlt : k < n := by omega
    rw [ofBoolFunAux]
    simp only [hlt, ↓reduceDIte, eval]
    let v := ord.symm ⟨k, hlt⟩
    cases hxv : x v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hupd : Function.update x v false = x := Function.update_eq_self_iff.mpr hxv.symm
      rw [ih (k + 1) hlt _ x _ (by omega), hupd]
      intro y hy
      rw [hupd]
      apply hindep
      intro j hj
      by_cases hjv : j = v
      · subst hjv; simp [v, hxv]
      · rw [Function.update_of_ne hjv]
        have hne : (ord j).val ≠ k := by
          intro hjk
          exact hjv (ord.injective (by simp [v, Fin.ext_iff, hjk]))
        exact hy j (by omega)
    · simp only [↓reduceIte]
      have hupd : Function.update x v true = x := Function.update_eq_self_iff.mpr hxv.symm
      rw [ih (k + 1) hlt _ x _ (by omega), hupd]
      intro y hy
      rw [hupd]
      apply hindep
      intro j hj
      by_cases hjv : j = v
      · subst hjv; simp [v, hxv]
      · rw [Function.update_of_ne hjv]
        have hne : (ord j).val ≠ k := by
          intro hjk
          exact hjv (ord.injective (by simp [v, Fin.ext_iff, hjk]))
        exact hy j (by omega)

/-- `ofBoolFun ord f` is ordered with respect to `ord`. -/
theorem isOrdered_ofBoolFun (ord : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    (ofBoolFun ord f).IsOrdered ord :=
  isOrdered_ofBoolFunAux ord 0 (Nat.zero_le n) f

/-- `ofBoolFun ord f` evaluates to `f`. -/
theorem eval_ofBoolFun (ord : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : (ofBoolFun ord f).eval x = f x :=
  eval_ofBoolFunAux ord 0 (Nat.zero_le n) f x fun y hy => by
    have : y = x := funext fun j => hy j (Nat.zero_le _)
    rw [this]

end BDT

/-- Constructive ROBDD for any Boolean function `f : (Fin n → Bool) → Bool` and variable
ordering `ord : Equiv.Perm (Fin n)`, obtained by converting the ordered BDT of `f` via the
elimination and isomorphic rules (`main.tex:79, 126`). -/
def robddOfFun {n : ℕ} (ord : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    ROBDDGraph n ord {s : BDT n // s ∈ (BDT.ofBoolFun ord f).reduce.subtrees} :=
  (BDT.ofBoolFun ord f).toROBDD ord (BDT.isOrdered_ofBoolFun ord f)

/-- `robddOfFun ord f` computes `f` exactly. -/
theorem eval_robddOfFun {n : ℕ} (ord : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : (robddOfFun ord f).eval x = f x := by
  rw [robddOfFun, BDT.eval_toROBDD, BDT.eval_ofBoolFun]

end Papers.arxiv_2308_07890
