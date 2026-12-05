module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Ohno, Misato Nakabayashi, "A
   Security Verification Framework of Cryptographic Protocols Using Machine Learning",
   arXiv:2304.13249, https://arxiv.org/abs/2304.13249. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2304_13249.Models

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time Computational Complexity and Guaranteed Termination of Verification

Formalizes the theoretical complexity analysis in Section 4.4 (`main.tex:806-819`), Abstract
(`main.tex:152`), Section 1 (`main.tex:217-218, 249-250`), and Section 5.4 (`main.tex:1028-1032`)
of Ohno & Nakabayashi (`arXiv:2304.13249`):

* The proposed Tree-LSTM + LSTM + linear-softmax verifier always terminates on every finite
  protocol and executes in linear time $O(\mathrm{size}(P))$ with respect to the protocol size
  $\mathrm{size}(P)$ (total number of nodes across all message syntax trees).
* We count the exact scalar arithmetic and activation operations performed by Equations (2)–(8)
  via coupled cost-tracking evaluators (`TreeLSTMParams.evalWithCost`, `LSTMParams.runWithCost`,
  `ProtocolVerifier.verifyWithCost`) whose values agree identically with `Models.lean`.
* Even without bounding the branching factor $c_{\max}$ (so per-node Tree-LSTM work is
  `treeLSTMNodeOps d n + |C(j)| * treeLSTMChildOps d n`), the tree edge-count identity
  `LabeledTree.edgeCount_add_one` ($\sum_j |C(j)| = |T| - 1$) yields an exact closed form
  `treeLSTMCost d n t = treeLSTMNodeOps d n * |t| + treeLSTMChildOps d n * (|t| - 1)` and exact
  total verification cost `verifierCost d n K P = O(protocolSize P)` (proved both as explicit
  linear upper/lower bounds, via Mathlib's `Asymptotics.IsBigO`, and via
  `Cslib.PolynomiallyBounded`).

## Main definitions

* `affineActOps`, `treeLSTMNodeOps`, `treeLSTMChildOps`, `lstmStepOps`, `classifierHeadOps`:
  exact per-unit scalar operation counts for fixed dimensions `(d, n, K)`.
* `treeLSTMCost`, `verifierCost`, `maxVerifierCost`: exact operation counts of Stage 1
  (Tree-LSTM), the full verifier pipeline, and its worst-case envelope as a function of protocol
  size.
* `TreeLSTMParams.evalWithCost`, `LSTMParams.runWithCost`, `ProtocolVerifier.verifyWithCost`:
  cost-instrumented evaluators coupling values and operation counts directly.

## Main results

* `treeLSTMCost_exact`, `treeLSTMCost_le_linear`, `treeLSTMCost_ge_linear`: exact $\Theta(|T|)$
  Tree-LSTM cost on arbitrary rooted trees (plus `treeLSTMLocalWork_le_of_maxDegree` for
  bounded-degree constant per-node work).
* `verifierCost_exact`, `verifierCost_le_linear_affine`, `verifierCost_le_linear_of_ne_nil`,
  `verifierCost_ge_linear`: exact linear-time complexity of the full verification pipeline.
* `maxVerifierCost_isBigO`: `maxVerifierCost d n K = O(N)` in Mathlib `Asymptotics.IsBigO`.
* `maxVerifierCost_polynomiallyBounded`: `Cslib.PolynomiallyBounded (maxVerifierCost d n K)`.
* `verifyWithCost_fst`, `verifyWithCost_snd`: exact agreement of the coupled evaluator with
  `ProtocolVerifier.predictProbs` and `verifierCost`.
-/

namespace Papers.arxiv_2304_13249

public section

universe u v w

/-! ### Exact Arithmetic & Activation Operation Counts for Equations (2)–(8) -/

/-- Exact scalar operation count of evaluating an affine-plus-activation gate or candidate unit
$\phi(W x + U h + b)$ for $W \in \mathbb{R}^{n \times d}$, $U \in \mathbb{R}^{n \times n}$,
$b \in \mathbb{R}^n$:
`n * (2 * d)` multiply-adds for `W x`, `n * (2 * n)` multiply-adds for `U h`, `2 * n` vector
additions, and `n` elementwise activations (`sigmoid` or `tanh`). -/
@[expose] def affineActOps (d n : ℕ) : ℕ :=
  n * (2 * d + 2 * n + 3)

/-- Per-node Child-Sum Tree-LSTM operation count independent of child degree $|C(j)|$:
input gate $i_j$, output gate $o_j$, candidate $u_j$ (three `affineActOps d n` units),
$i_j \odot u_j$ (`n` multiplications), $\tanh(c_j)$ (`n` activations), and $o_j \odot \tanh(c_j)$
(`n` multiplications) (Eqs. (4)–(7), `main.tex:370-375`). -/
@[expose] def treeLSTMNodeOps (d n : ℕ) : ℕ :=
  3 * affineActOps d n + 3 * n

/-- Per-child-edge Child-Sum Tree-LSTM operation count incurred for each child $k \in C(j)$:
accumulating $h_k$ into $\tilde{h}_j$ (`n` additions), evaluating child forget gate $f_{jk}$
(`affineActOps d n`), forming $f_{jk} \odot c_k$ (`n` multiplications), and accumulating into
$c_j$ (`n` additions) (Eqs. (4)–(5), `main.tex:371-372`). -/
@[expose] def treeLSTMChildOps (d n : ℕ) : ℕ :=
  affineActOps d n + 3 * n

/-- Per-step sequential LSTM operation count: three gates $f_t, i_t, o_t$ plus candidate cell
update (four `affineActOps d n` units), three Hadamard products, one cell addition, and one
elementwise $\tanh(c_t)$ (Eqs. (2)–(3), `main.tex:358-359`). -/
@[expose] def lstmStepOps (d n : ℕ) : ℕ :=
  4 * affineActOps d n + 5 * n

/-- Operation count of the final linear classification layer (`clsW * h + clsB`) and softmax
normalization (Eq. (8), `main.tex:382, 795`) for latent dimension `n` and `numClasses` classes:
`numClasses * (2 * n + 1)` linear operations plus `3 * numClasses` softmax operations (`exp`,
sum accumulation, and division). -/
@[expose] def classifierHeadOps (n numClasses : ℕ) : ℕ :=
  numClasses * (2 * n + 4)

/-- Local work performed by Child-Sum Tree-LSTM at a single node with `deg` direct children. -/
@[expose] def treeLSTMLocalWork (d n deg : ℕ) : ℕ :=
  treeLSTMNodeOps d n + deg * treeLSTMChildOps d n

/-- When a tree's maximum branching degree is bounded by `cMax` (as in Section 5.1 with
$c_{\max} = 3$), the local work at every node is bounded by a constant independent of tree size
(`main.tex:814`). -/
theorem treeLSTMLocalWork_le_of_maxDegree {α : Type u} (d n cMax : ℕ) (a : α)
    (cs : List (LabeledTree α)) (hdeg : (LabeledTree.node a cs).maxDegree ≤ cMax) :
    treeLSTMLocalWork d n cs.length ≤ treeLSTMLocalWork d n cMax := by
  have hle : cs.length ≤ cMax :=
    le_trans (LabeledTree.length_children_le_maxDegree a cs) hdeg
  simp only [treeLSTMLocalWork]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _

/-- Total scalar operation count of bottom-up Child-Sum Tree-LSTM evaluation on a `LabeledTree`. -/
def treeLSTMCost {α : Type u} (d n : ℕ) : LabeledTree α → ℕ
  | .node _ cs =>
    treeLSTMLocalWork d n cs.length + (cs.attach.map fun ⟨c, _⟩ ↦ treeLSTMCost d n c).sum
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem ‹c ∈ cs›
  simp only [LabeledTree.node.sizeOf_spec]
  omega

@[simp]
theorem treeLSTMCost_node {α : Type u} (d n : ℕ) (a : α) (cs : List (LabeledTree α)) :
    treeLSTMCost d n (.node a cs) =
      treeLSTMLocalWork d n cs.length + (cs.map (treeLSTMCost d n)).sum := by
  rw [treeLSTMCost]
  congr 1
  simp

/-- Exact closed-form Tree-LSTM operation count on any rooted tree `t` (even with unbounded
branching degree), derived from the tree edge-count identity `t.edgeCount + 1 = t.nodeCount`. -/
theorem treeLSTMCost_eq_node_edge {α : Type u} (d n : ℕ) (t : LabeledTree α) :
    treeLSTMCost d n t =
      treeLSTMNodeOps d n * t.nodeCount + treeLSTMChildOps d n * t.edgeCount := by
  induction t using LabeledTree.induction with
  | hnode a cs ih =>
    rw [treeLSTMCost_node, treeLSTMLocalWork, LabeledTree.nodeCount_node,
      LabeledTree.edgeCount_node]
    have hsum : (cs.map (treeLSTMCost d n)).sum =
        treeLSTMNodeOps d n * (cs.map LabeledTree.nodeCount).sum +
        treeLSTMChildOps d n * (cs.map LabeledTree.edgeCount).sum := by
      clear a
      induction cs with
      | nil => simp
      | cons c rest hrest =>
        have hc := ih c (List.mem_cons_self ..)
        have hr := hrest (fun x hx ↦ ih x (List.mem_cons_of_mem c hx))
        simp only [List.map_cons, List.sum_cons]
        rw [hc, hr]
        ring
    rw [hsum]
    ring

/-- Exact Tree-LSTM operation count expressed purely in terms of `t.nodeCount`. -/
theorem treeLSTMCost_exact {α : Type u} (d n : ℕ) (t : LabeledTree α) :
    treeLSTMCost d n t =
      treeLSTMNodeOps d n * t.nodeCount + treeLSTMChildOps d n * (t.nodeCount - 1) := by
  rw [treeLSTMCost_eq_node_edge, t.edgeCount_eq_nodeCount_sub_one]

/-- Linear upper bound on Child-Sum Tree-LSTM time (`main.tex:815`): for every tree `t` (without
any degree bound), `treeLSTMCost d n t ≤ (treeLSTMNodeOps d n + treeLSTMChildOps d n) * |t|`. -/
theorem treeLSTMCost_le_linear {α : Type u} (d n : ℕ) (t : LabeledTree α) :
    treeLSTMCost d n t ≤ (treeLSTMNodeOps d n + treeLSTMChildOps d n) * t.nodeCount := by
  rw [treeLSTMCost_exact, Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le t.nodeCount 1)) _

/-- Matching linear lower bound on Child-Sum Tree-LSTM time. -/
theorem treeLSTMCost_ge_linear {α : Type u} (d n : ℕ) (t : LabeledTree α) :
    treeLSTMNodeOps d n * t.nodeCount ≤ treeLSTMCost d n t := by
  rw [treeLSTMCost_exact]
  exact Nat.le_add_right _ _

/-- Total scalar operation count of the full Tree-LSTM + LSTM + linear-softmax verification
pipeline on protocol `P` (Section 4.4, `main.tex:813-818`). -/
def verifierCost {Behav : Type u} {Atom : Type v} {Func : Type w} (d n numClasses : ℕ)
    (P : Protocol Behav Atom Func) : ℕ :=
  (P.map fun s ↦ treeLSTMCost d n s.toLabeledTree).sum +
    P.length * lstmStepOps n n +
    classifierHeadOps n numClasses

/-- Exact closed form for `verifierCost` in terms of `protocolSize P` and message count
`P.length`. -/
theorem verifierCost_exact {Behav : Type u} {Atom : Type v} {Func : Type w} (d n K : ℕ)
    (P : Protocol Behav Atom Func) :
    verifierCost d n K P =
      treeLSTMNodeOps d n * protocolSize P +
        treeLSTMChildOps d n * (protocolSize P - P.length) +
        lstmStepOps n n * P.length +
        classifierHeadOps n K := by
  have htree :
      (P.map fun s ↦ treeLSTMCost d n s.toLabeledTree).sum =
        treeLSTMNodeOps d n * protocolSize P +
          treeLSTMChildOps d n * protocolEdgeCount P := by
    induction P with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, List.sum_cons, protocolSize_cons, protocolEdgeCount_cons]
      rw [treeLSTMCost_eq_node_edge, s.nodeCount_toLabeledTree, ih]
      ring
  have hedge : protocolEdgeCount P = protocolSize P - P.length := by
    have h := protocolEdgeCount_add_length P
    omega
  rw [verifierCost, htree, hedge]
  ring

/-- Affine linear upper bound on total verification time for every protocol `P` (including
empty). -/
theorem verifierCost_le_linear_affine {Behav : Type u} {Atom : Type v} {Func : Type w}
    (d n K : ℕ) (P : Protocol Behav Atom Func) :
    verifierCost d n K P ≤
      (treeLSTMNodeOps d n + treeLSTMChildOps d n + lstmStepOps n n) * protocolSize P +
        classifierHeadOps n K := by
  rw [verifierCost_exact]
  have hlen : P.length ≤ protocolSize P := length_le_protocolSize P
  have hsub : protocolSize P - P.length ≤ protocolSize P := Nat.sub_le _ _
  have h1 : treeLSTMChildOps d n * (protocolSize P - P.length) ≤
      treeLSTMChildOps d n * protocolSize P := Nat.mul_le_mul_left _ hsub
  have h2 : lstmStepOps n n * P.length ≤ lstmStepOps n n * protocolSize P :=
    Nat.mul_le_mul_left _ hlen
  have hexpand :
      (treeLSTMNodeOps d n + treeLSTMChildOps d n + lstmStepOps n n) * protocolSize P =
        treeLSTMNodeOps d n * protocolSize P +
          treeLSTMChildOps d n * protocolSize P +
          lstmStepOps n n * protocolSize P := by ring
  omega

/-- Main Theorem of Section 4.4 (`main.tex:810-818`): for every nonempty protocol `P`, total
verification time is strictly linear in `protocolSize P` with explicit constant depending only on
the fixed model hyperparameters `(d, n, K)`. -/
theorem verifierCost_le_linear_of_ne_nil {Behav : Type u} {Atom : Type v} {Func : Type w}
    (d n K : ℕ) {P : Protocol Behav Atom Func} (hP : P ≠ []) :
    verifierCost d n K P ≤
      (treeLSTMNodeOps d n + treeLSTMChildOps d n + lstmStepOps n n + classifierHeadOps n K) *
        protocolSize P := by
  have hpos : 1 ≤ protocolSize P := protocolSize_pos_of_ne_nil hP
  have haff := verifierCost_le_linear_affine d n K P
  have hcls : classifierHeadOps n K ≤ classifierHeadOps n K * protocolSize P :=
    Nat.le_mul_of_pos_right _ hpos
  have hexpand :
      (treeLSTMNodeOps d n + treeLSTMChildOps d n + lstmStepOps n n + classifierHeadOps n K) *
          protocolSize P =
        (treeLSTMNodeOps d n + treeLSTMChildOps d n + lstmStepOps n n) * protocolSize P +
          classifierHeadOps n K * protocolSize P := by ring
  omega

/-- Matching linear lower bound showing verification time is $\Theta(\mathrm{size}(P))$. -/
theorem verifierCost_ge_linear {Behav : Type u} {Atom : Type v} {Func : Type w}
    (d n K : ℕ) (P : Protocol Behav Atom Func) :
    treeLSTMNodeOps d n * protocolSize P + classifierHeadOps n K ≤ verifierCost d n K P := by
  rw [verifierCost_exact]
  omega

/-- Worst-case verification time envelope as a function of protocol size `N`. -/
@[expose] def maxVerifierCost (d n K N : ℕ) : ℕ :=
  (treeLSTMNodeOps d n + treeLSTMChildOps d n + lstmStepOps n n) * N + classifierHeadOps n K

/-- Every protocol `P` verifies within `maxVerifierCost d n K (protocolSize P)` operations. -/
theorem verifierCost_le_maxVerifierCost {Behav : Type u} {Atom : Type v} {Func : Type w}
    (d n K : ℕ) (P : Protocol Behav Atom Func) :
    verifierCost d n K P ≤ maxVerifierCost d n K (protocolSize P) :=
  verifierCost_le_linear_affine d n K P

/-- Asymptotic linear-time complexity in Mathlib's `Asymptotics.IsBigO` (`main.tex:810, 818`):
`maxVerifierCost d n K N = O(N)` as `N → ∞`. -/
theorem maxVerifierCost_isBigO (d n K : ℕ) :
    (fun N : ℕ ↦ (maxVerifierCost d n K N : ℝ)) =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((treeLSTMNodeOps d n + treeLSTMChildOps d n + lstmStepOps n n +
      classifierHeadOps n K : ℕ) : ℝ), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hnat : maxVerifierCost d n K N ≤
      (treeLSTMNodeOps d n + treeLSTMChildOps d n + lstmStepOps n n + classifierHeadOps n K) * N :=
    by
    have hcls : classifierHeadOps n K ≤ classifierHeadOps n K * N :=
      Nat.le_mul_of_pos_right _ hN
    simp only [maxVerifierCost]
    have hexp :
        (treeLSTMNodeOps d n + treeLSTMChildOps d n + lstmStepOps n n + classifierHeadOps n K) * N =
          (treeLSTMNodeOps d n + treeLSTMChildOps d n + lstmStepOps n n) * N +
            classifierHeadOps n K * N := by ring
    omega
  exact_mod_cast hnat

/-- Verification cost is `Cslib.PolynomiallyBounded` (in fact degree 1) as a function of protocol
size (`Cslib.Foundations.Data.Nat.PolynomialBound`). -/
theorem maxVerifierCost_polynomiallyBounded (d n K : ℕ) :
    Cslib.PolynomiallyBounded (maxVerifierCost d n K) := by
  rw [Cslib.polynomiallyBounded_iff_le]
  refine ⟨treeLSTMNodeOps d n + treeLSTMChildOps d n + lstmStepOps n n +
      classifierHeadOps n K, 1, fun N ↦ ?_⟩
  simp only [pow_one, maxVerifierCost]
  have h1 : N ≤ N + 1 := Nat.le_succ N
  have h2 : 1 ≤ N + 1 := Nat.succ_pos N
  nlinarith

/-! ### Cost-Coupled Evaluators and Guaranteed Termination (`main.tex:809`) -/

/-- Cost-instrumented Child-Sum Tree-LSTM evaluator returning both `(c_root, h_root)` and the exact
scalar operation count incurred along the recursion. -/
noncomputable def TreeLSTMParams.evalWithCost {α : Type u} {d n : ℕ} (p : TreeLSTMParams d n)
    (emb : α → Fin d → ℝ) : LabeledTree α → ((Fin n → ℝ) × (Fin n → ℝ)) × ℕ
  | .node a cs =>
    let childResults := cs.attach.map fun ⟨c, _⟩ ↦ p.evalWithCost emb c
    let state := p.combineNode (emb a) (childResults.map Prod.fst)
    let cost := treeLSTMLocalWork d n cs.length + (childResults.map Prod.snd).sum
    (state, cost)
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem ‹c ∈ cs›
  simp only [LabeledTree.node.sizeOf_spec]
  omega

/-- Exact value and cost agreement of `TreeLSTMParams.evalWithCost`. -/
theorem TreeLSTMParams.evalWithCost_eq {α : Type u} {d n : ℕ} (p : TreeLSTMParams d n)
    (emb : α → Fin d → ℝ) (t : LabeledTree α) :
    p.evalWithCost emb t = (p.eval emb t, treeLSTMCost d n t) := by
  induction t using LabeledTree.induction with
  | hnode a cs ih =>
    rw [evalWithCost, TreeLSTMParams.eval_node, treeLSTMCost_node]
    have hattach : (cs.attach.map fun ⟨c, _⟩ ↦ p.evalWithCost emb c) =
        cs.map (fun c ↦ (p.eval emb c, treeLSTMCost d n c)) := by
      have h1 : (cs.attach.map fun ⟨c, _⟩ ↦ p.evalWithCost emb c) =
          cs.map (p.evalWithCost emb) := by simp
      rw [h1]
      exact List.map_congr_left ih
    dsimp only
    rw [hattach, List.map_map, List.map_map]
    rfl

/-- Cost-instrumented sequential LSTM evaluator returning both final `(c_T, h_T)` and exact scalar
operation count. -/
noncomputable def LSTMParams.runWithCost {d n : ℕ} (p : LSTMParams d n)
    (xs : List (Fin d → ℝ)) : ((Fin n → ℝ) × (Fin n → ℝ)) × ℕ :=
  xs.foldl (fun acc x ↦ (p.step acc.1 x, acc.2 + lstmStepOps d n)) ((0, 0), 0)

/-- Exact value and cost agreement of `LSTMParams.runWithCost`. -/
theorem LSTMParams.runWithCost_eq {d n : ℕ} (p : LSTMParams d n) (xs : List (Fin d → ℝ)) :
    p.runWithCost xs = (p.run xs, xs.length * lstmStepOps d n) := by
  induction xs using List.reverseRecOn with
  | nil => simp [runWithCost]
  | append_singleton xs x ih =>
    simp only [runWithCost, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, LSTMParams.run_append_singleton, List.length_append, List.length_singleton]
    refine Prod.ext rfl ?_
    ring

/-- Cost-instrumented full protocol verifier executing Stage 1 (Tree-LSTM), Stage 2 (LSTM), and
the linear-softmax output layer while counting every scalar operation. -/
noncomputable def ProtocolVerifier.verifyWithCost {Behav : Type u} {Atom : Type v} {Func : Type w}
    {d n K : ℕ} (v : ProtocolVerifier Behav Atom Func d n K)
    (P : Protocol Behav Atom Func) : (Fin K → ℝ) × ℕ :=
  let stage1 := P.map fun s ↦ v.treeLSTM.evalWithCost v.embed s.toLabeledTree
  let msgVecs := stage1.map fun r ↦ r.1.2
  let stage1Cost := (stage1.map Prod.snd).sum
  let stage2 := v.seqLSTM.runWithCost msgVecs
  let probs := softmax (v.clsW.mulVec stage2.1.2 + v.clsB)
  (probs, stage1Cost + stage2.2 + classifierHeadOps n K)

/-- Exact coupling and guaranteed termination theorem: for every finite protocol `P`,
`v.verifyWithCost P` terminates returning the exact probability vector `v.predictProbs P` and the
exact linear-order operation count `verifierCost d n K P`. -/
theorem ProtocolVerifier.verifyWithCost_eq {Behav : Type u} {Atom : Type v} {Func : Type w}
    {d n K : ℕ} (v : ProtocolVerifier Behav Atom Func d n K)
    (P : Protocol Behav Atom Func) :
    v.verifyWithCost P = (v.predictProbs P, verifierCost d n K P) := by
  have h1 : (P.map fun s ↦ v.treeLSTM.evalWithCost v.embed s.toLabeledTree) =
      P.map fun s ↦ (v.treeLSTM.eval v.embed s.toLabeledTree, treeLSTMCost d n s.toLabeledTree) :=
    List.map_congr_left fun s _ ↦ v.treeLSTM.evalWithCost_eq v.embed s.toLabeledTree
  unfold verifyWithCost
  dsimp only
  rw [h1]
  have hvecs :
      ((P.map fun s ↦ (v.treeLSTM.eval v.embed s.toLabeledTree,
          treeLSTMCost d n s.toLabeledTree)).map fun r ↦ r.1.2) =
        P.map v.encodeMessage := by
    rw [List.map_map]
    exact List.map_congr_left fun s _ ↦ (v.encodeMessage_eq s).symm
  have hcost1 :
      ((P.map fun s ↦ (v.treeLSTM.eval v.embed s.toLabeledTree,
          treeLSTMCost d n s.toLabeledTree)).map Prod.snd).sum =
        (P.map fun s ↦ treeLSTMCost d n s.toLabeledTree).sum := by
    rw [List.map_map]
    rfl
  rw [hvecs, hcost1, v.seqLSTM.runWithCost_eq, List.length_map]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [v.predictProbs_eq]
    congr 1
    funext c
    rw [v.logits_apply, v.encodeProtocol_eq]
  · rfl

/-! ### Concrete Non-Degenerate Benchmark Complexity Witnesses -/

/-- Non-degenerate witness evaluating the linear complexity bound on ISO/IEC 11770-3
(`iso11770Protocol`, 2 messages, 19 nodes) at the paper's Section 5.3 latent dimension `n = 128`
and binary classification `K = 2`. -/
theorem iso11770_size_and_linear_cost_witness :
    iso11770Protocol.length = 2 ∧
      protocolSize iso11770Protocol = 19 ∧
      verifierCost 16 128 2 iso11770Protocol ≤
        (treeLSTMNodeOps 16 128 + treeLSTMChildOps 16 128 + lstmStepOps 128 128 +
          classifierHeadOps 128 2) * protocolSize iso11770Protocol :=
  ⟨rfl, protocolSize_iso11770Protocol,
    verifierCost_le_linear_of_ne_nil 16 128 2 iso11770Protocol_ne_nil⟩

end

end Papers.arxiv_2304_13249
