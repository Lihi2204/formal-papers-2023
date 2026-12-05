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

public import Papers.arxiv_2304_13249.Models

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Structural Expressiveness of Syntax Trees and Tree-LSTM vs. Order-Oblivious Encodings

Formalizes the structural expressiveness claims in Section 1 (`main.tex:211, 236-240`), Section 2
(`main.tex:274-281`), and Section 4.3 (`main.tex:767-796`) of Ohno & Nakabayashi
(`arXiv:2304.13249`):

* Fixed-length vector conversions that ignore hierarchical operation order (such as bag-of-nodes /
  TLM-style encodings) necessarily map $I \to R : \mathrm{sign}_I(\mathrm{aenc}_R(\mathit{ID}_I,
  \mathit{SK}))$ and $I \to R : \mathrm{aenc}_R(\mathrm{sign}_I(\mathit{ID}_I, \mathit{SK}))$
  to the same vector (`orderOblivious_collides_sign_aenc`).
* In contrast, syntax trees distinguish them (`signThenEncrypt_ne_encryptThenSign`), even up to
  sibling permutation (`not_childPerm_signThenEncrypt_encryptThenSign`), and the proposed
  Tree-LSTM + LSTM architecture separates any pair of swapped nested operations (`f(g(xs))` vs.
  `g(f(xs))` for `f ≠ g`) with distinct latent states, distinct class probabilities, and opposite
  binary classifications (`exists_verifier_separates_swapped_ops`,
  `exists_verifier_separates_sign_aenc`).

## Main definitions

* `IsOrderOblivious`: property of protocol feature maps depending only on the multiset of node
  labels (`protocolMultiset`).
* `bagOfNodesFeature`: canonical order-oblivious node-frequency vector witnessing
  `IsOrderOblivious`.
* `depthWeight`, `depthProbeTreeLSTM`, `depthProbeSeqLSTM`: explicit 1-dimensional Child-Sum
  Tree-LSTM and LSTM parameters whose memory cell computes an exact exponentially depth-weighted
  count of a target node label.

## Main results

* `signThenEncrypt_ne_encryptThenSign`: syntax trees distinguish sign-then-encrypt from
  encrypt-then-sign.
* `protocolMultiset_signThenEncrypt_eq_encryptThenSign`, `orderOblivious_collides_sign_aenc`:
  every order-oblivious feature conversion collides on the Section 4.3 pair.
* `depthProbeTreeLSTM_cell_eq`: exact closed form `(2⁻¹ * Real.tanh 1) * depthWeight target t`.
* `exists_verifier_separates_swapped_ops`: general separation theorem for any `f ≠ g`.
* `exists_verifier_separates_sign_aenc`: concrete separation of `signThenEncryptProtocol` and
  `encryptThenSignProtocol` by a binary `ProtocolVerifier`.
-/

namespace Papers.arxiv_2304_13249

public section

universe u v w

/-! ### Order-Oblivious Feature Conversions and Collision on Section 4.3 Pair -/

/-- A protocol feature conversion `φ` is *order-oblivious* (bag-of-nodes / TLM-style) if it
depends only on the multiset of node labels `protocolMultiset P`, ignoring hierarchical nesting
order (`main.tex:211, 237, 772-782`). -/
def IsOrderOblivious {Behav : Type u} {Atom : Type v} {Func : Type w} {α : Type*}
    (φ : Protocol Behav Atom Func → α) : Prop :=
  ∀ P₁ P₂ : Protocol Behav Atom Func, protocolMultiset P₁ = protocolMultiset P₂ → φ P₁ = φ P₂

/-- Characterization of `IsOrderOblivious`. -/
theorem isOrderOblivious_iff {Behav : Type u} {Atom : Type v} {Func : Type w} {α : Type*}
    {φ : Protocol Behav Atom Func → α} :
    IsOrderOblivious φ ↔
      ∀ P₁ P₂ : Protocol Behav Atom Func, protocolMultiset P₁ = protocolMultiset P₂ → φ P₁ = φ P₂ :=
  Iff.rfl

/-- Canonical bag-of-nodes count vector mapping each node label to its multiplicity in `P`. -/
def bagOfNodesFeature {Behav : Type u} {Atom : Type v} {Func : Type w}
    [DecidableEq Behav] [DecidableEq Atom] [DecidableEq Func]
    (P : Protocol Behav Atom Func) : NodeLabel Behav Atom Func → ℕ :=
  fun lbl ↦ (protocolMultiset P).count lbl

/-- `bagOfNodesFeature` is a concrete non-degenerate inhabitant of `IsOrderOblivious`. -/
theorem isOrderOblivious_bagOfNodesFeature {Behav : Type u} {Atom : Type v} {Func : Type w}
    [DecidableEq Behav] [DecidableEq Atom] [DecidableEq Func] :
    IsOrderOblivious (bagOfNodesFeature (Behav := Behav) (Atom := Atom) (Func := Func)) := by
  intro P₁ P₂ h
  funext lbl
  simp only [bagOfNodesFeature, h]

/-- Syntax-tree representations distinguish
$I \to R : \mathrm{sign}_I(\mathrm{aenc}_R(\mathit{ID}_I, \mathit{SK}))$ from
$I \to R : \mathrm{aenc}_R(\mathrm{sign}_I(\mathit{ID}_I, \mathit{SK}))$ (`main.tex:775-780`). -/
theorem signThenEncrypt_ne_encryptThenSign :
    signThenEncryptProtocol ≠ encryptThenSignProtocol := by
  intro h
  simp [signThenEncryptProtocol_eq, encryptThenSignProtocol_eq, mkSignParty_eq_app,
    mkAencParty_eq_app] at h

/-- Even up to arbitrary sibling reordering (`LabeledTree.ChildPerm`), the syntax trees of
`signThenEncryptProtocol` and `encryptThenSignProtocol` are not equivalent. -/
theorem not_childPerm_signThenEncrypt_encryptThenSign :
    ¬ LabeledTree.ChildPerm
        (⟨.sendIR, [mkSignParty .initiator
          [mkAencParty .responder [.atom (.id .initiator),
            .atom (.sessionKey .initiator)]]]⟩ : KeyExchangeStep).toLabeledTree
        (⟨.sendIR, [mkAencParty .responder
          [mkSignParty .initiator [.atom (.id .initiator),
            .atom (.sessionKey .initiator)]]]⟩ : KeyExchangeStep).toLabeledTree := by
  intro h
  cases h with
  | node hp hf =>
    cases hf with
    | cons hxy hnil =>
      cases hnil
      have hmem : _ ∈ [_] := hp.mem_iff.mpr (List.mem_cons_self ..)
      simp only [List.mem_singleton] at hmem
      rw [hmem] at hxy
      simp only [mkSignParty_eq_app, mkAencParty_eq_app, MessageTerm.toLabeledTree_app] at hxy
      cases hxy

/-- Both protocols in the Section 4.3 example have the exact same multiset of node labels. -/
theorem protocolMultiset_signThenEncrypt_eq_encryptThenSign :
    protocolMultiset signThenEncryptProtocol = protocolMultiset encryptThenSignProtocol := by
  simp only [signThenEncryptProtocol_eq, encryptThenSignProtocol_eq, mkSignParty_eq_app,
    mkAencParty_eq_app, protocolMultiset_cons, protocolMultiset_nil, add_zero,
    ProtocolStep.toLabeledTree_mk, List.map_cons, List.map_nil, MessageTerm.toLabeledTree_app,
    MessageTerm.toLabeledTree_atom, LabeledTree.labelMultiset_node, List.sum_cons, List.sum_nil,
    add_zero, List.cons_append, List.nil_append]
  ext x
  simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_zero]
  omega

/-- Every order-oblivious feature conversion collapses `signThenEncryptProtocol` and
`encryptThenSignProtocol` to the same representation (`main.tex:773-782`). -/
theorem orderOblivious_collides_sign_aenc {α : Type*}
    {φ : KeyExchangeProtocol → α} (hφ : IsOrderOblivious φ) :
    φ signThenEncryptProtocol = φ encryptThenSignProtocol :=
  hφ _ _ protocolMultiset_signThenEncrypt_eq_encryptThenSign

/-! ### Exact Depth-Weighted Tree-LSTM Probe and Separation Theorems -/

/-- Exponentially depth-weighted count of occurrences of `target` in a `LabeledTree`: each
occurrence of `target` at depth `k` contributes `(2 : ℝ)⁻¹ ^ k`. -/
noncomputable def depthWeight {α : Type u} [DecidableEq α] (target : α) : LabeledTree α → ℝ
  | .node a cs =>
    (if a = target then 1 else 0) +
      (2 : ℝ)⁻¹ * (cs.attach.map fun ⟨c, _⟩ ↦ depthWeight target c).sum
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem ‹c ∈ cs›
  simp only [LabeledTree.node.sizeOf_spec]
  omega

@[simp]
theorem depthWeight_node {α : Type u} [DecidableEq α] (target a : α)
    (cs : List (LabeledTree α)) :
    depthWeight target (.node a cs) =
      (if a = target then 1 else 0) + (2 : ℝ)⁻¹ * (cs.map (depthWeight target)).sum := by
  rw [depthWeight]
  congr 2
  simp

/-- Indicator embedding `α → Fin 1 → ℝ` equal to `1` on `target` and `0` elsewhere. -/
def indicatorEmbed {α : Type u} [DecidableEq α] (target : α) (a : α) : Fin 1 → ℝ :=
  fun _ ↦ if a = target then 1 else 0

/-- 1D Child-Sum Tree-LSTM parameters with zero gates (all gates equal to `1/2`), unit input
weight `W_c = [[1]]`, and zero recurrent weight and bias. -/
@[expose] def depthProbeTreeLSTM : TreeLSTMParams 1 1 where
  inputGate := GateParams.zero 1 1
  forgetGate := GateParams.zero 1 1
  outputGate := GateParams.zero 1 1
  cellW := Matrix.of fun _ _ ↦ (1 : ℝ)
  cellU := 0
  cellB := 0

/-- 1D sequential LSTM parameters with zero gates (`1/2`), unit input weight `W = [[1]]`, and zero
recurrent weight and bias. -/
@[expose] def depthProbeSeqLSTM : LSTMParams 1 1 where
  forgetGate := GateParams.zero 1 1
  inputGate := GateParams.zero 1 1
  outputGate := GateParams.zero 1 1
  cellW := Matrix.of fun _ _ ↦ (1 : ℝ)
  cellU := 0
  cellB := 0

private theorem list_sum_apply_zero (l : List (Fin 1 → ℝ)) :
    l.sum 0 = (l.map fun v ↦ v 0).sum := by
  induction l with
  | nil => simp
  | cons v vs ih => simp [ih]

/-- Exact closed form for the memory cell of `depthProbeTreeLSTM`: at the root of any tree `t`,
its memory cell equals `(2⁻¹ * Real.tanh 1) * depthWeight target t`. -/
theorem depthProbeTreeLSTM_cell_eq {α : Type u} [DecidableEq α] (target : α)
    (t : LabeledTree α) :
    (depthProbeTreeLSTM.eval (indicatorEmbed target) t).1 0 =
      (2 : ℝ)⁻¹ * Real.tanh 1 * depthWeight target t := by
  induction t using LabeledTree.induction with
  | hnode a cs ih =>
    rw [TreeLSTMParams.eval_node, TreeLSTMParams.combineNode_fst_apply, depthWeight_node]
    have hmulW :
        (depthProbeTreeLSTM.cellW.mulVec (indicatorEmbed target a)) 0 =
          if a = target then 1 else 0 := by
      simp [depthProbeTreeLSTM, indicatorEmbed, Matrix.mulVec, dotProduct]
    have hmulU :
        (depthProbeTreeLSTM.cellU.mulVec
          ((cs.map (depthProbeTreeLSTM.eval (indicatorEmbed target))).map Prod.snd).sum) 0 = 0 := by
      simp [depthProbeTreeLSTM]
    have hfirst :
        depthProbeTreeLSTM.inputGate.eval
            ((cs.map (depthProbeTreeLSTM.eval (indicatorEmbed target))).map Prod.snd).sum
            (indicatorEmbed target a) 0 *
          Real.tanh ((depthProbeTreeLSTM.cellW.mulVec (indicatorEmbed target a) +
            depthProbeTreeLSTM.cellU.mulVec
              ((cs.map (depthProbeTreeLSTM.eval (indicatorEmbed target))).map Prod.snd).sum +
            depthProbeTreeLSTM.cellB) 0) =
          (2 : ℝ)⁻¹ * Real.tanh 1 * (if a = target then 1 else 0) := by
      simp only [depthProbeTreeLSTM, GateParams.eval_zero, Pi.add_apply, Pi.zero_apply, add_zero]
      rw [show (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)).mulVec (indicatorEmbed target a) 0 =
          if a = target then 1 else 0 from hmulW]
      rw [show ((0 : Matrix (Fin 1) (Fin 1) ℝ).mulVec _ 0) = 0 by simp]
      rw [add_zero]
      split_ifs <;> simp [Real.tanh_zero]
    have hsecond :
        (((cs.map (depthProbeTreeLSTM.eval (indicatorEmbed target))).map fun ch ↦
            hadamard (depthProbeTreeLSTM.forgetGate.eval ch.2 (indicatorEmbed target a)) ch.1).sum)
            0 =
          (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * Real.tanh 1 * (cs.map (depthWeight target)).sum) := by
      clear hmulU hfirst
      rw [list_sum_apply_zero]
      induction cs with
      | nil => simp
      | cons c rest hrest =>
        simp only [List.map_cons, List.sum_cons]
        have hc := ih c (List.mem_cons_self ..)
        have ht := hrest (fun x hx ↦ ih x (List.mem_cons_of_mem c hx))
        have hhead :
            hadamard (depthProbeTreeLSTM.forgetGate.eval
                (depthProbeTreeLSTM.eval (indicatorEmbed target) c).2 (indicatorEmbed target a))
              (depthProbeTreeLSTM.eval (indicatorEmbed target) c).1 0 =
            (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * Real.tanh 1 * depthWeight target c) := by
          rw [hadamard_apply, show depthProbeTreeLSTM.forgetGate = GateParams.zero 1 1 from rfl,
            GateParams.eval_zero, hc]
        rw [hhead, ht]
        ring
    rw [hfirst, hsecond]
    ring

/-- Hidden state of `depthProbeTreeLSTM` is strictly monotone in `depthWeight target t`. -/
theorem depthProbeTreeLSTM_hidden_strictMono {α : Type u} [DecidableEq α] (target : α)
    {t₁ t₂ : LabeledTree α} (h : depthWeight target t₁ < depthWeight target t₂) :
    (depthProbeTreeLSTM.eval (indicatorEmbed target) t₁).2 0 <
      (depthProbeTreeLSTM.eval (indicatorEmbed target) t₂).2 0 := by
  have htanh_pos : 0 < Real.tanh 1 := by
    have h0 : Real.tanh 0 < Real.tanh 1 := Real.tanh_strictMono (by norm_num)
    simpa [Real.tanh_zero] using h0
  have hcell :
      (depthProbeTreeLSTM.eval (indicatorEmbed target) t₁).1 0 <
        (depthProbeTreeLSTM.eval (indicatorEmbed target) t₂).1 0 := by
    rw [depthProbeTreeLSTM_cell_eq, depthProbeTreeLSTM_cell_eq]
    exact mul_lt_mul_of_pos_left h (by positivity)
  cases t₁ with
  | node a₁ cs₁ =>
    cases t₂ with
    | node a₂ cs₂ =>
      rw [TreeLSTMParams.eval_node, TreeLSTMParams.combineNode_snd_apply,
        TreeLSTMParams.eval_node, TreeLSTMParams.combineNode_snd_apply]
      rw [TreeLSTMParams.eval_node, TreeLSTMParams.eval_node] at hcell
      simp only [depthProbeTreeLSTM, GateParams.eval_zero]
      exact mul_lt_mul_of_pos_left (Real.tanh_strictMono hcell) (by norm_num)

/-- Single-step hidden output of `depthProbeSeqLSTM` is strictly monotone in its scalar input. -/
theorem depthProbeSeqLSTM_run_singleton_strictMono {x₁ x₂ : Fin 1 → ℝ} (h : x₁ 0 < x₂ 0) :
    (depthProbeSeqLSTM.run [x₁]).2 0 < (depthProbeSeqLSTM.run [x₂]).2 0 := by
  have hmul : ∀ x : Fin 1 → ℝ, (depthProbeSeqLSTM.cellW.mulVec x) 0 = x 0 := by
    intro x
    simp [depthProbeSeqLSTM, Matrix.mulVec, dotProduct]
  have hstep1 : ∀ x : Fin 1 → ℝ,
      (depthProbeSeqLSTM.step (0, 0) x).1 0 = (2 : ℝ)⁻¹ * Real.tanh (x 0) := by
    intro x
    rw [LSTMParams.step_fst_apply]
    simp only [depthProbeSeqLSTM, GateParams.eval_zero, Pi.zero_apply, mul_zero, zero_add,
      Pi.add_apply, add_zero]
    rw [show (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)).mulVec x 0 = x 0 from hmul x]
    rw [show ((0 : Matrix (Fin 1) (Fin 1) ℝ).mulVec 0 0) = 0 by simp]
    rw [add_zero]
  rw [LSTMParams.run_singleton, LSTMParams.step_snd_apply,
    LSTMParams.run_singleton, LSTMParams.step_snd_apply,
    show depthProbeSeqLSTM.outputGate = GateParams.zero 1 1 from rfl,
    GateParams.eval_zero, GateParams.eval_zero, hstep1 x₁, hstep1 x₂]
  exact mul_lt_mul_of_pos_left
    (Real.tanh_strictMono (mul_lt_mul_of_pos_left (Real.tanh_strictMono h) (by norm_num)))
    (by norm_num)

/-- Construct a binary `ProtocolVerifier` (with `d = 1, n = 1, K = 2`) that uses
`depthProbeTreeLSTM` and `depthProbeSeqLSTM` with linear decision threshold `θ`. -/
def depthProbeVerifier {Behav : Type u} {Atom : Type v} {Func : Type w}
    [DecidableEq Behav] [DecidableEq Atom] [DecidableEq Func]
    (target : NodeLabel Behav Atom Func) (θ : ℝ) :
    ProtocolVerifier Behav Atom Func 1 1 2 where
  embed := indicatorEmbed target
  treeLSTM := depthProbeTreeLSTM
  seqLSTM := depthProbeSeqLSTM
  clsW := Matrix.of fun c _ ↦ if c = (0 : Fin 2) then -1 else 1
  clsB := fun c ↦ if c = (0 : Fin 2) then θ else -θ

/-- Exact binary decision criterion for `depthProbeVerifier`: class `1` beats class `0` iff the
encoded scalar exceeds `θ`. -/
theorem depthProbeVerifier_logits_lt_iff {Behav : Type u} {Atom : Type v} {Func : Type w}
    [DecidableEq Behav] [DecidableEq Atom] [DecidableEq Func]
    (target : NodeLabel Behav Atom Func) (θ : ℝ) (P : Protocol Behav Atom Func) :
    (depthProbeVerifier target θ).logits P 0 < (depthProbeVerifier target θ).logits P 1 ↔
      θ < (depthProbeVerifier target θ).encodeProtocol P 0 := by
  simp only [ProtocolVerifier.logits_apply, depthProbeVerifier, Pi.add_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, Fin.sum_univ_one]
  norm_num
  constructor <;> intro h <;> linarith

/-- General hierarchical separation theorem: for any two distinct function operations `f ≠ g`,
any behavior `b`, and any payload terms `xs` not containing `g`, the swapped single-step protocols
$b(f(g(\vec{x})))$ and $b(g(f(\vec{x})))$ have identical node multisets (so every order-oblivious
feature map collides on them), yet there exists a binary `ProtocolVerifier` assigning them strictly
different latent vectors, strictly different softmax probabilities, and opposite binary
classifications. -/
theorem exists_verifier_separates_swapped_ops {Behav : Type u} {Atom : Type v} {Func : Type w}
    [DecidableEq Func]
    (b : Behav) {f g : Func} (hfg : f ≠ g)
    (xs : List (MessageTerm Atom Func)) (hxs : ∀ t ∈ xs, g ∉ t.funcs) :
    let P₁ : Protocol Behav Atom Func := [⟨b, [.app f [.app g xs]]⟩]
    let P₂ : Protocol Behav Atom Func := [⟨b, [.app g [.app f xs]]⟩]
    protocolMultiset P₁ = protocolMultiset P₂ ∧
      ∃ v : ProtocolVerifier Behav Atom Func 1 1 2,
        v.encodeProtocol P₁ ≠ v.encodeProtocol P₂ ∧
        v.predictProbs P₁ 1 < v.predictProbs P₁ 0 ∧
        v.predictProbs P₂ 0 < v.predictProbs P₂ 1 ∧
        v.predictBinary P₁ = false ∧
        v.predictBinary P₂ = true := by
  classical
  intro P₁ P₂
  have hms : protocolMultiset P₁ = protocolMultiset P₂ := by
    simp only [P₁, P₂, protocolMultiset_cons, protocolMultiset_nil, add_zero,
      ProtocolStep.toLabeledTree_mk, List.map_cons, List.map_nil, MessageTerm.toLabeledTree_app,
      LabeledTree.labelMultiset_node, List.sum_cons, List.sum_nil, add_zero]
    ext lbl
    simp only [Multiset.count_cons]
    omega
  refine ⟨hms, ?_⟩
  let target : NodeLabel Behav Atom Func := NodeLabel.func g
  have hdw_zero : ∀ t : MessageTerm Atom Func, g ∉ t.funcs →
      depthWeight target t.toLabeledTree = 0 := by
    intro t
    induction t using MessageTerm.induction with
    | hatom a =>
      intro _
      simp [depthWeight_node, target]
    | happ f' args ih =>
      intro hnot
      rw [MessageTerm.toLabeledTree_app, depthWeight_node]
      have hne : (NodeLabel.func f' : NodeLabel Behav Atom Func) ≠ target := by
        intro heq
        dsimp only [target] at heq
        cases heq
        exact hnot (MessageTerm.mem_funcs_app.mpr (Or.inl rfl))
      simp only [hne, ↓reduceIte, zero_add]
      have hsum0 :
          ((args.map (MessageTerm.toLabeledTree (Behav := Behav))).map
            (depthWeight target)).sum = 0 := by
        rw [List.map_map]
        have hall : ∀ x ∈ args, depthWeight target x.toLabeledTree = 0 := by
          intro x hx
          exact ih x hx (fun hmem ↦ hnot (MessageTerm.mem_funcs_app.mpr (Or.inr ⟨x, hx, hmem⟩)))
        clear hne hnot ih f'
        induction args with
        | nil => simp
        | cons y ys hy =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          rw [hall y (List.mem_cons_self ..),
            hy (fun z hz ↦ hall z (List.mem_cons_of_mem y hz)), zero_add]
      rw [hsum0, mul_zero]
  have hxs_sum :
      ((xs.map (MessageTerm.toLabeledTree (Behav := Behav))).map
        (depthWeight target)).sum = 0 := by
    clear hms P₁ P₂
    rw [List.map_map]
    induction xs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [hdw_zero y (hxs y (List.mem_cons_self ..)),
        ih (fun z hz ↦ hxs z (List.mem_cons_of_mem y hz)), zero_add]
  have hdw1 :
      depthWeight target
        (⟨b, [.app f [.app g xs]]⟩ : ProtocolStep Behav Atom Func).toLabeledTree =
      (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * 1) := by
    simp only [ProtocolStep.toLabeledTree_mk, List.map_cons, List.map_nil,
      MessageTerm.toLabeledTree_app, depthWeight_node, List.sum_cons, List.sum_nil, add_zero,
      target, reduceCtorEq, ↓reduceIte, zero_add, NodeLabel.func.injEq, hfg, hxs_sum, mul_zero]
  have hdw2 :
      depthWeight target
        (⟨b, [.app g [.app f xs]]⟩ : ProtocolStep Behav Atom Func).toLabeledTree =
      (2 : ℝ)⁻¹ * 1 := by
    simp only [ProtocolStep.toLabeledTree_mk, List.map_cons, List.map_nil,
      MessageTerm.toLabeledTree_app, depthWeight_node, List.sum_cons, List.sum_nil, add_zero,
      target, reduceCtorEq, ↓reduceIte, zero_add, NodeLabel.func.injEq, hfg, hxs_sum, mul_zero]
  have hdw_lt :
      depthWeight target
        (⟨b, [.app f [.app g xs]]⟩ : ProtocolStep Behav Atom Func).toLabeledTree <
      depthWeight target
        (⟨b, [.app g [.app f xs]]⟩ : ProtocolStep Behav Atom Func).toLabeledTree := by
    rw [hdw1, hdw2]
    norm_num
  have hmsg_lt :
      (depthProbeTreeLSTM.eval (indicatorEmbed target)
        (⟨b, [.app f [.app g xs]]⟩ : ProtocolStep Behav Atom Func).toLabeledTree).2 0 <
      (depthProbeTreeLSTM.eval (indicatorEmbed target)
        (⟨b, [.app g [.app f xs]]⟩ : ProtocolStep Behav Atom Func).toLabeledTree).2 0 :=
    depthProbeTreeLSTM_hidden_strictMono target hdw_lt
  let e₁ := (depthProbeSeqLSTM.run
    [(depthProbeTreeLSTM.eval (indicatorEmbed target)
      (⟨b, [.app f [.app g xs]]⟩ : ProtocolStep Behav Atom Func).toLabeledTree).2]).2 0
  let e₂ := (depthProbeSeqLSTM.run
    [(depthProbeTreeLSTM.eval (indicatorEmbed target)
      (⟨b, [.app g [.app f xs]]⟩ : ProtocolStep Behav Atom Func).toLabeledTree).2]).2 0
  have he_lt : e₁ < e₂ := depthProbeSeqLSTM_run_singleton_strictMono hmsg_lt
  let θ : ℝ := (e₁ + e₂) / 2
  refine ⟨depthProbeVerifier target θ, ?_⟩
  have hE1 : (depthProbeVerifier target θ).encodeProtocol P₁ 0 = e₁ := by
    simp [ProtocolVerifier.encodeProtocol_eq, ProtocolVerifier.encodeMessage_eq,
      depthProbeVerifier, P₁, e₁]
  have hE2 : (depthProbeVerifier target θ).encodeProtocol P₂ 0 = e₂ := by
    simp [ProtocolVerifier.encodeProtocol_eq, ProtocolVerifier.encodeMessage_eq,
      depthProbeVerifier, P₂, e₂]
  have hne : (depthProbeVerifier target θ).encodeProtocol P₁ ≠
      (depthProbeVerifier target θ).encodeProtocol P₂ := by
    intro heq
    have h0 := congrFun heq 0
    rw [hE1, hE2] at h0
    linarith
  have hlog1 : (depthProbeVerifier target θ).logits P₁ 1 <
      (depthProbeVerifier target θ).logits P₁ 0 := by
    simp only [ProtocolVerifier.logits_apply, depthProbeVerifier, Pi.add_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Fin.sum_univ_one]
    have h1' : (depthProbeVerifier target θ).encodeProtocol P₁ 0 = e₁ := hE1
    change (1 : ℝ) * (depthProbeVerifier target θ).encodeProtocol P₁ 0 + -θ <
      (-1 : ℝ) * (depthProbeVerifier target θ).encodeProtocol P₁ 0 + θ
    rw [h1']
    dsimp only [θ]
    linarith
  have hlog2 : (depthProbeVerifier target θ).logits P₂ 0 <
      (depthProbeVerifier target θ).logits P₂ 1 := by
    rw [depthProbeVerifier_logits_lt_iff, hE2]
    dsimp only [θ]
    linarith
  have hprob1 : (depthProbeVerifier target θ).predictProbs P₁ 1 <
      (depthProbeVerifier target θ).predictProbs P₁ 0 := by
    rw [ProtocolVerifier.predictProbs_eq, softmax_lt_iff]
    exact hlog1
  have hprob2 : (depthProbeVerifier target θ).predictProbs P₂ 0 <
      (depthProbeVerifier target θ).predictProbs P₂ 1 := by
    rw [ProtocolVerifier.predictProbs_eq, softmax_lt_iff]
    exact hlog2
  have hbin1 : (depthProbeVerifier target θ).predictBinary P₁ = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [ProtocolVerifier.predictBinary_eq_true_iff] at htrue
    linarith
  have hbin2 : (depthProbeVerifier target θ).predictBinary P₂ = true := by
    rw [ProtocolVerifier.predictBinary_eq_true_iff]
    exact le_of_lt hlog2
  exact ⟨hne, hprob1, hprob2, hbin1, hbin2⟩

/-- Main Section 4.3 structural separation theorem (`main.tex:773-796`):
while every order-oblivious feature conversion maps `signThenEncryptProtocol` and
`encryptThenSignProtocol` to the same representation (`orderOblivious_collides_sign_aenc`),
there exists a binary Tree-LSTM + LSTM `ProtocolVerifier` assigning them distinct latent vectors,
strictly opposite class probabilities, and opposite binary predictions. -/
theorem exists_verifier_separates_sign_aenc :
    ∃ v : ProtocolVerifier KeyExchangeBehavior KeyExchangeAtom KeyExchangeFunc 1 1 2,
      v.encodeProtocol signThenEncryptProtocol ≠ v.encodeProtocol encryptThenSignProtocol ∧
      v.predictProbs signThenEncryptProtocol 1 < v.predictProbs signThenEncryptProtocol 0 ∧
      v.predictProbs encryptThenSignProtocol 0 < v.predictProbs encryptThenSignProtocol 1 ∧
      v.predictBinary signThenEncryptProtocol = false ∧
      v.predictBinary encryptThenSignProtocol = true := by
  let target : NodeLabel KeyExchangeBehavior KeyExchangeAtom KeyExchangeFunc := .func .aenc
  have hdw1 :
      depthWeight target
        (⟨.sendIR, [mkSignParty .initiator
          [mkAencParty .responder [.atom (.id .initiator),
            .atom (.sessionKey .initiator)]]]⟩ : KeyExchangeStep).toLabeledTree =
      (4 : ℝ)⁻¹ := by
    simp only [target, mkSignParty_eq_app, mkAencParty_eq_app, ProtocolStep.toLabeledTree_mk,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      MessageTerm.toLabeledTree_app, MessageTerm.toLabeledTree_atom, depthWeight_node,
      List.sum_cons, List.sum_nil, add_zero, reduceCtorEq, ↓reduceIte, zero_add]
    norm_num
  have hdw2 :
      depthWeight target
        (⟨.sendIR, [mkAencParty .responder
          [mkSignParty .initiator [.atom (.id .initiator),
            .atom (.sessionKey .initiator)]]]⟩ : KeyExchangeStep).toLabeledTree =
      (2 : ℝ)⁻¹ := by
    simp only [target, mkSignParty_eq_app, mkAencParty_eq_app, ProtocolStep.toLabeledTree_mk,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      MessageTerm.toLabeledTree_app, MessageTerm.toLabeledTree_atom, depthWeight_node,
      List.sum_cons, List.sum_nil, add_zero, reduceCtorEq, ↓reduceIte, zero_add]
    norm_num
  have hdw_lt :
      depthWeight target
        (⟨.sendIR, [mkSignParty .initiator
          [mkAencParty .responder [.atom (.id .initiator),
            .atom (.sessionKey .initiator)]]]⟩ : KeyExchangeStep).toLabeledTree <
      depthWeight target
        (⟨.sendIR, [mkAencParty .responder
          [mkSignParty .initiator [.atom (.id .initiator),
            .atom (.sessionKey .initiator)]]]⟩ : KeyExchangeStep).toLabeledTree := by
    rw [hdw1, hdw2]
    norm_num
  have hmsg_lt := depthProbeTreeLSTM_hidden_strictMono target hdw_lt
  let e₁ := (depthProbeSeqLSTM.run
    [(depthProbeTreeLSTM.eval (indicatorEmbed target)
      (⟨.sendIR, [mkSignParty .initiator
        [mkAencParty .responder [.atom (.id .initiator),
          .atom (.sessionKey .initiator)]]]⟩ : KeyExchangeStep).toLabeledTree).2]).2 0
  let e₂ := (depthProbeSeqLSTM.run
    [(depthProbeTreeLSTM.eval (indicatorEmbed target)
      (⟨.sendIR, [mkAencParty .responder
        [mkSignParty .initiator [.atom (.id .initiator),
          .atom (.sessionKey .initiator)]]]⟩ : KeyExchangeStep).toLabeledTree).2]).2 0
  have he_lt : e₁ < e₂ := depthProbeSeqLSTM_run_singleton_strictMono hmsg_lt
  let θ : ℝ := (e₁ + e₂) / 2
  refine ⟨depthProbeVerifier target θ, ?_⟩
  have hE1 : (depthProbeVerifier target θ).encodeProtocol signThenEncryptProtocol 0 = e₁ := by
    simp [ProtocolVerifier.encodeProtocol_eq, ProtocolVerifier.encodeMessage_eq,
      depthProbeVerifier, signThenEncryptProtocol_eq, e₁]
  have hE2 : (depthProbeVerifier target θ).encodeProtocol encryptThenSignProtocol 0 = e₂ := by
    simp [ProtocolVerifier.encodeProtocol_eq, ProtocolVerifier.encodeMessage_eq,
      depthProbeVerifier, encryptThenSignProtocol_eq, e₂]
  have hne : (depthProbeVerifier target θ).encodeProtocol signThenEncryptProtocol ≠
      (depthProbeVerifier target θ).encodeProtocol encryptThenSignProtocol := by
    intro heq
    have h0 := congrFun heq 0
    rw [hE1, hE2] at h0
    linarith
  have hlog1 : (depthProbeVerifier target θ).logits signThenEncryptProtocol 1 <
      (depthProbeVerifier target θ).logits signThenEncryptProtocol 0 := by
    simp only [ProtocolVerifier.logits_apply, depthProbeVerifier, Pi.add_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Fin.sum_univ_one]
    change (1 : ℝ) * (depthProbeVerifier target θ).encodeProtocol signThenEncryptProtocol 0 + -θ <
      (-1 : ℝ) * (depthProbeVerifier target θ).encodeProtocol signThenEncryptProtocol 0 + θ
    rw [hE1]
    dsimp only [θ]
    linarith
  have hlog2 : (depthProbeVerifier target θ).logits encryptThenSignProtocol 0 <
      (depthProbeVerifier target θ).logits encryptThenSignProtocol 1 := by
    rw [depthProbeVerifier_logits_lt_iff, hE2]
    dsimp only [θ]
    linarith
  have hprob1 : (depthProbeVerifier target θ).predictProbs signThenEncryptProtocol 1 <
      (depthProbeVerifier target θ).predictProbs signThenEncryptProtocol 0 := by
    rw [ProtocolVerifier.predictProbs_eq, softmax_lt_iff]
    exact hlog1
  have hprob2 : (depthProbeVerifier target θ).predictProbs encryptThenSignProtocol 0 <
      (depthProbeVerifier target θ).predictProbs encryptThenSignProtocol 1 := by
    rw [ProtocolVerifier.predictProbs_eq, softmax_lt_iff]
    exact hlog2
  have hbin1 : (depthProbeVerifier target θ).predictBinary signThenEncryptProtocol = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [ProtocolVerifier.predictBinary_eq_true_iff] at htrue
    linarith
  have hbin2 : (depthProbeVerifier target θ).predictBinary encryptThenSignProtocol = true := by
    rw [ProtocolVerifier.predictBinary_eq_true_iff]
    exact le_of_lt hlog2
  exact ⟨hne, hprob1, hprob2, hbin1, hbin2⟩

end

end Papers.arxiv_2304_13249
