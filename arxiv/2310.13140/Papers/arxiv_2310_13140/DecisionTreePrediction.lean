module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunjae "Timothy" Lee, Corey Clark, "Blind
   Evaluation Framework for Fully Homomorphic Encryption and Privacy-Preserving Machine
   Learning", arXiv:2310.13140, https://arxiv.org/abs/2310.13140. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13140.DecisionTreeTraining
import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Tactic.Ring

/-!
# Privacy-Preserving Decision Tree Prediction (Section 5, Algorithms 7, 12, 13)

Formalizes Section 3.5 (Algorithm 7, `algo:decision_tree_eval`, `main.tex:360-376`) and
Section 5 (*Privacy-Preserving Decision Tree Prediction with Blind Evaluation Framework*,
Algorithms 12--13, `algo:pred_binary`, `algo:pred_general`, `main.tex:476-514`) of Lee and Clark
(`arXiv:2310.13140`).

## Main definitions

* `Papers.arxiv_2310_13140.predictBinaryLiteral`,
  `Papers.arxiv_2310_13140.predictGeneralLiteral`: literal models of the duplicate-factor
  pseudocode discrepancies in Algorithms 12 (`main.tex:494`) and 13 (`main.tex:508-509`).
* `Papers.arxiv_2310_13140.evalDecisionTreePoly`: repaired polynomial binary prediction
  protocol (`x_i * right + (1 - x_i) * left`, Algorithm 12) over any ring `R`.
* `Papers.arxiv_2310_13140.binaryPredCircuit`: Boolean circuit for binary decision tree
  prediction on a fixed tree with encrypted input `x`.
* `Papers.arxiv_2310_13140.obliviousBinaryPredCircuit`: oblivious Boolean circuit evaluating
  an **encrypted** depth-`d` decision tree (as produced by `trainDecisionTreeCircuit`) on an
  **encrypted** binary feature vector `x`, hiding both model and decision path.
* `Papers.arxiv_2310_13140.ThresholdDecisionTree`,
  `Papers.arxiv_2310_13140.ThresholdDecisionTree.eval`,
  `Papers.arxiv_2310_13140.ThresholdDecisionTree.evalPoly`,
  `Papers.arxiv_2310_13140.generalPredCircuit`: general threshold decision trees (Algorithm 7)
  and their repaired blind-comparison prediction protocol and circuit (Algorithm 13).

## Main results

* `Papers.arxiv_2310_13140.predictBinary_literal_counterexample`,
  `Papers.arxiv_2310_13140.predictGeneral_literal_counterexample`: compiling counterexamples
  under standard Lean axioms showing that multiplying both branches by the same indicator in
  Algorithms 12 and 13 returns `0` on left branches and sums both branches on right branches.
* `Papers.arxiv_2310_13140.evalDecisionTreePoly_eq_eval`,
  `Papers.arxiv_2310_13140.eval_binaryPredCircuit`,
  `Papers.arxiv_2310_13140.binaryPred_fhe`: exact correctness and zero-IRDE FHE evaluation of
  repaired Algorithm 12.
* `Papers.arxiv_2310_13140.eval_obliviousBinaryPredCircuit`,
  `Papers.arxiv_2310_13140.trainAndPredict_fhe`: end-to-end zero-IRDE FHE decision tree
  training followed directly by encrypted-tree encrypted-query inference.
* `Papers.arxiv_2310_13140.ThresholdDecisionTree.evalPoly_eq_eval`,
  `Papers.arxiv_2310_13140.eval_generalPredCircuit`,
  `Papers.arxiv_2310_13140.generalPred_fhe`: exact equivalence of repaired Algorithm 13 with
  Algorithm 7 and zero-IRDE FHE evaluation.
-/

public section

namespace Papers.arxiv_2310_13140

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.Homomorphic Cslib.Probability

/-! ### Section 5: Binary Prediction Protocol (Algorithm 12) & Counterexample -/

/-- Literal pseudocode of Algorithm 12 (`algo:pred_binary`, `main.tex:494`), which multiplies
both `predict(node.right, x)` and `predict(node.left, x)` by `x^{node}`. -/
def predictBinaryLiteral {ι R : Type*} [Ring R] :
    Cslib.DecisionTree ι R → (ι → Bool) → R
  | .leaf v, _ => v
  | .node i l r, x =>
    let xi : R := if x i then 1 else 0
    xi * predictBinaryLiteral r x + xi * predictBinaryLiteral l x

/-- Counterexample to literal Algorithm 12 (`main.tex:494`): on the depth-1 tree
`node 0 (leaf 1) (leaf 0)` with `x 0 = false`, the true prediction is `1` while the literal
formula outputs `0`; and on `node 0 (leaf 1) (leaf 1)` with `x 0 = true`, the true prediction is
`1` while the literal formula outputs `2`. -/
theorem predictBinary_literal_counterexample :
    let t₁ : Cslib.DecisionTree (Fin 1) ℤ := .node 0 (.leaf 1) (.leaf 0)
    let t₂ : Cslib.DecisionTree (Fin 1) ℤ := .node 0 (.leaf 1) (.leaf 1)
    (t₁.eval (fun _ => false) = 1 ∧ predictBinaryLiteral t₁ (fun _ => false) = 0 ∧
      predictBinaryLiteral t₁ (fun _ => false) ≠ t₁.eval (fun _ => false)) ∧
    (t₂.eval (fun _ => true) = 1 ∧ predictBinaryLiteral t₂ (fun _ => true) = 2 ∧
      predictBinaryLiteral t₂ (fun _ => true) ≠ t₂.eval (fun _ => true)) := by
  refine ⟨⟨rfl, by simp [predictBinaryLiteral], by decide⟩,
    ⟨rfl, by simp [predictBinaryLiteral], by decide⟩⟩

/-- Repaired Algorithm 12 (`algo:pred_binary`, `main.tex:479, 485-497`): polynomial decision tree
evaluation `x_i * right + (1 - x_i) * left` over any ring `R`. -/
def evalDecisionTreePoly {ι R : Type*} [Ring R] :
    Cslib.DecisionTree ι R → (ι → Bool) → R
  | .leaf v, _ => v
  | .node i l r, x =>
    let xi : R := if x i then 1 else 0
    xi * evalDecisionTreePoly r x + (1 - xi) * evalDecisionTreePoly l x

/-- Exact equivalence of repaired polynomial binary prediction (Algorithm 12) with standard
decision tree evaluation (`Cslib.DecisionTree.eval`) over any ring `R`. -/
theorem evalDecisionTreePoly_eq_eval {ι R : Type*} [Ring R]
    (t : Cslib.DecisionTree ι R) (x : ι → Bool) :
    evalDecisionTreePoly t x = t.eval x := by
  induction t with
  | leaf v => rfl
  | node i l r ihl ihr =>
    simp only [evalDecisionTreePoly, DecisionTree.eval_node, ihl, ihr]
    cases x i <;> simp

/-- Number of leaves of a `Cslib.DecisionTree`. -/
def decisionTreeLeaves {ι β : Type*} : Cslib.DecisionTree ι β → ℕ
  | .leaf _ => 1
  | .node _ l r => decisionTreeLeaves l + decisionTreeLeaves r

/-- Number of internal decision nodes of a `Cslib.DecisionTree`. -/
def decisionTreeInternals {ι β : Type*} : Cslib.DecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ l r => 1 + decisionTreeInternals l + decisionTreeInternals r

/-- Boolean circuit compiling a binary `Cslib.DecisionTree (Fin m) Bool` via blind selection
(`muxCircuit 1`) at each node (repaired Algorithm 12). -/
def binaryPredCircuit {m : ℕ} :
    Cslib.DecisionTree (Fin m) Bool → Circuit Boolean.signature m 1
  | .leaf b => Circuit.oneGate (Boolean.Op.const b) Fin.elim0
  | .node i l r =>
    let ctrl : Circuit Boolean.signature m 1 :=
      Circuit.wiring Boolean.signature (fun _ => i)
    (muxCircuit 1).comp (ctrl.append ((binaryPredCircuit r).append (binaryPredCircuit l)))

/-- `binaryPredCircuit` computes `Cslib.DecisionTree.eval` on every input `x`. -/
@[simp] theorem eval_binaryPredCircuit {m : ℕ} (t : Cslib.DecisionTree (Fin m) Bool)
    (x : BitString m) :
    (binaryPredCircuit t).eval Boolean.interpretation x = fun _ => t.eval x := by
  induction t with
  | leaf b =>
    funext j; rfl
  | node i l r ihl ihr =>
    have hctrl : (Circuit.wiring Boolean.signature (fun _ : Fin 1 => i)).eval
        Boolean.interpretation x = fun _ : Fin 1 => x i := rfl
    simp only [binaryPredCircuit, circuit_simps, hctrl, ihl, ihr, eval_muxCircuit,
      DecisionTree.eval_node]
    cases x i <;> rfl

/-- Exact gate count of `binaryPredCircuit t`: `decisionTreeLeaves t + 4 * decisionTreeInternals t`.
-/
theorem size_binaryPredCircuit {m : ℕ} (t : Cslib.DecisionTree (Fin m) Bool) :
    (binaryPredCircuit t).size = decisionTreeLeaves t + 4 * decisionTreeInternals t := by
  induction t with
  | leaf b =>
    simp [binaryPredCircuit, decisionTreeLeaves, decisionTreeInternals, circuit_simps]
  | node i l r ihl ihr =>
    simp only [binaryPredCircuit, decisionTreeLeaves, decisionTreeInternals, circuit_simps,
      size_muxCircuit, ihl, ihr]
    ring

/-- Non-interactive FHE correctness of binary decision tree prediction (Algorithm 12, zero IRDE).
-/
theorem binaryPred_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (sec : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen sec)).support)
    {m : ℕ} (t : Cslib.DecisionTree (Fin m) Bool) (x : BitString m)
    (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2
      (List.ofFn x) inputs)
    (houtputs : outputs ∈ (ProbComp.eval
      (blindEvaluate D sec keys.1 (binaryPredCircuit t) inputs)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2 [t.eval x] outputs := by
  have h := blindEvaluate_correct D hE hwidth hD sec keys hkeys (binaryPredCircuit t)
    x inputs hinputs outputs houtputs
  simpa only [eval_binaryPredCircuit, List.ofFn_succ, List.ofFn_zero] using h

/-! ### Oblivious Encrypted-Tree + Encrypted-Input Prediction & End-to-End Pipeline -/

/-- Formula testing whether the first `k` input bits equal the constant `target : BitString k`. -/
private def eqConstFormula {inp k : ℕ} (pos : Fin k → Fin inp) (target : BitString k) :
    Formula Boolean.signature inp :=
  Formula.andList (List.ofFn fun b : Fin k =>
    if target b then Formula.input (pos b) else (Formula.input (pos b)).not)

private lemma eval_eqConstFormula {inp k : ℕ} (pos : Fin k → Fin inp) (target : BitString k)
    (x : BitString inp) :
    (eqConstFormula pos target).eval Boolean.interpretation x =
      decide ((fun b => x (pos b)) = target) := by
  apply Bool.eq_iff_iff.mpr
  simp only [eqConstFormula, Formula.eval_andList, List.all_eq_true, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq, funext_iff]
  constructor
  · intro h b
    have hb := h b
    cases ht : target b
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Formula.eval_not, Formula.eval_input,
        Bool.not_eq_true'] at hb
      exact hb
    · simp only [ht, ↓reduceIte, Formula.eval_input] at hb
      exact hb
  · intro h b
    have hb := h b
    cases ht : target b <;> simp [ht, hb]

/-- Oblivious feature-bit lookup circuit: given encrypted feature index `idxBits : BitString kIdx`
and encrypted feature vector `x : BitString m`, outputs `x ⟨equivFin kIdx idxBits, _⟩` when
`equivFin kIdx idxBits < m` (and `false` otherwise), hiding which feature was queried. -/
def obliviousFeatureLookupCircuit (m : ℕ) :
    Circuit Boolean.signature (Nat.clog 2 m + m) 1 :=
  let kIdx := Nat.clog 2 m
  let term (j : Fin m) : Formula Boolean.signature (kIdx + m) :=
    (eqConstFormula (Fin.castAdd m) (BitString.indexBits j)).and
      (Formula.input (Fin.natAdd kIdx j))
  (Formula.orList (List.ofFn term)).toCircuit

/-- When `idxBits = indexBits j` for `j : Fin m`, `obliviousFeatureLookupCircuit` outputs `x j`.
-/
theorem eval_obliviousFeatureLookupCircuit {m : ℕ} (j : Fin m) (x : BitString m) :
    (obliviousFeatureLookupCircuit m).eval Boolean.interpretation
      (Fin.append (BitString.indexBits j) x) = fun _ => x j := by
  funext u
  simp only [obliviousFeatureLookupCircuit, Formula.eval_toCircuit, Formula.eval_orList]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_ofFn, exists_exists_eq_and, Formula.eval_and,
    Formula.eval_input, eval_eqConstFormula, Bool.and_eq_true, decide_eq_true_eq]
  have hcast : ∀ b : Fin (Nat.clog 2 m),
      Fin.append (BitString.indexBits j) x (Fin.castAdd m b) = BitString.indexBits j b :=
    fun b => Fin.append_left _ _ b
  have hnat : ∀ i : Fin m,
      Fin.append (BitString.indexBits j) x (Fin.natAdd (Nat.clog 2 m) i) = x i :=
    fun i => Fin.append_right _ _ i
  simp only [hcast, hnat]
  constructor
  · rintro ⟨i, hi, hxi⟩
    have hij : j = i := BitString.indexBits_injective hi
    rwa [hij]
  · intro hxj
    exact ⟨j, rfl, hxj⟩

/-- Predicate stating that every internal node feature index in a fixed-topology depth-`d` tree
bitstring is a valid canonical index `< m`. -/
def ValidTreeBits (m : ℕ) : (d : ℕ) → BitString (treeWireCount (Nat.clog 2 m) d) → Prop
  | 0, _ => True
  | d + 1, bits =>
    let kIdx := Nat.clog 2 m
    let idxBits := BitString.fstBits (a := kIdx)
      (b := treeWireCount kIdx d + treeWireCount kIdx d) bits
    let sub := BitString.sndBits (a := kIdx)
      (b := treeWireCount kIdx d + treeWireCount kIdx d) bits
    (BitString.equivFin kIdx idxBits : ℕ) < m ∧
      ValidTreeBits m d (BitString.fstBits sub) ∧
      ValidTreeBits m d (BitString.sndBits sub)

/-- Oblivious encrypted-tree + encrypted-input binary prediction circuit (Section 5,
`main.tex:479-483`): takes `Fin.append treeBits x` (both encrypted!) and evaluates the tree
without revealing the queried features, leaf values, or traversed root-to-leaf path. -/
def obliviousBinaryPredCircuit (m : ℕ) :
    (d : ℕ) → Circuit Boolean.signature (treeWireCount (Nat.clog 2 m) d + m) 1
  | 0 =>
    Circuit.wiring Boolean.signature (fun _ => Fin.castAdd m ⟨0, by simp [treeWireCount]⟩)
  | d + 1 =>
    let kIdx := Nat.clog 2 m
    let tw := treeWireCount kIdx d
    let inp := treeWireCount kIdx (d + 1) + m
    let lookupIn : Circuit Boolean.signature inp (kIdx + m) :=
      Circuit.wiring Boolean.signature
        (Fin.addCases
          (fun b => Fin.castAdd m (Fin.castAdd (tw + tw) b))
          (fun j => Fin.natAdd (treeWireCount kIdx (d + 1)) j))
    let ctrl : Circuit Boolean.signature inp 1 :=
      (obliviousFeatureLookupCircuit m).comp lookupIn
    let leftIn : Circuit Boolean.signature inp (tw + m) :=
      Circuit.wiring Boolean.signature
        (Fin.addCases
          (fun b => Fin.castAdd m (Fin.natAdd kIdx (Fin.castAdd tw b)))
          (fun j => Fin.natAdd (treeWireCount kIdx (d + 1)) j))
    let rightIn : Circuit Boolean.signature inp (tw + m) :=
      Circuit.wiring Boolean.signature
        (Fin.addCases
          (fun b => Fin.castAdd m (Fin.natAdd kIdx (Fin.natAdd tw b)))
          (fun j => Fin.natAdd (treeWireCount kIdx (d + 1)) j))
    let leftVal := (obliviousBinaryPredCircuit m d).comp leftIn
    let rightVal := (obliviousBinaryPredCircuit m d).comp rightIn
    (muxCircuit 1).comp (ctrl.append (rightVal.append leftVal))

/-- Soundness of `obliviousBinaryPredCircuit`: on any valid encoded depth-`d` tree `treeBits`
and binary feature vector `x`, evaluates to `(decodeTree hm (Nat.clog 2 m) d treeBits).eval x`. -/
theorem eval_obliviousBinaryPredCircuit {m : ℕ} (hm : 0 < m) (d : ℕ)
    (treeBits : BitString (treeWireCount (Nat.clog 2 m) d))
    (hvalid : ValidTreeBits m d treeBits) (x : BitString m) :
    (obliviousBinaryPredCircuit m d).eval Boolean.interpretation (Fin.append treeBits x) =
      fun _ => (decodeTree hm (Nat.clog 2 m) d treeBits).eval x := by
  induction d with
  | zero =>
    funext u
    rw [decodeTree_zero]
    simp only [obliviousBinaryPredCircuit, circuit_simps, Function.comp_apply, Fin.append_left,
      DecisionTree.eval_leaf]
  | succ d ih =>
    let idxBits := BitString.fstBits (a := Nat.clog 2 m)
      (b := treeWireCount (Nat.clog 2 m) d + treeWireCount (Nat.clog 2 m) d) treeBits
    let sub := BitString.sndBits (a := Nat.clog 2 m)
      (b := treeWireCount (Nat.clog 2 m) d + treeWireCount (Nat.clog 2 m) d) treeBits
    let leftBits := BitString.fstBits (a := treeWireCount (Nat.clog 2 m) d)
      (b := treeWireCount (Nat.clog 2 m) d) sub
    let rightBits := BitString.sndBits (a := treeWireCount (Nat.clog 2 m) d)
      (b := treeWireCount (Nat.clog 2 m) d) sub
    rcases hvalid with ⟨hidxLt, hleftValid, hrightValid⟩
    let feat : Fin m := ⟨(BitString.equivFin (Nat.clog 2 m) idxBits : ℕ) % m, Nat.mod_lt _ hm⟩
    have hidxEq : idxBits = BitString.indexBits feat := by
      apply (BitString.equivFin (Nat.clog 2 m)).injective
      apply Fin.ext
      simp only [BitString.indexBits, Equiv.apply_symm_apply, Fin.val_castLE, feat]
      exact (Nat.mod_eq_of_lt hidxLt).symm
    have hlookupIn : Fin.append treeBits x ∘ Fin.addCases
        (fun b : Fin (Nat.clog 2 m) => Fin.castAdd m
          (Fin.castAdd (treeWireCount (Nat.clog 2 m) d + treeWireCount (Nat.clog 2 m) d) b))
        (fun j : Fin m => Fin.natAdd (treeWireCount (Nat.clog 2 m) (d + 1)) j) =
        Fin.append (BitString.indexBits feat) x := by
      funext u
      cases u using Fin.addCases with
      | left b =>
        simp only [Function.comp_apply, Fin.addCases_left]
        rw [Fin.append_left, ← hidxEq]
        exact (Fin.append_left treeBits x _).trans (BitString.fstBits_apply treeBits b).symm
      | right j =>
        simp only [Function.comp_apply, Fin.addCases_right]
        rw [Fin.append_right, Fin.append_right]
    have hleftIn : Fin.append treeBits x ∘ Fin.addCases
        (fun b : Fin (treeWireCount (Nat.clog 2 m) d) => Fin.castAdd m
          (Fin.natAdd (Nat.clog 2 m) (Fin.castAdd (treeWireCount (Nat.clog 2 m) d) b)))
        (fun j : Fin m => Fin.natAdd (treeWireCount (Nat.clog 2 m) (d + 1)) j) =
        Fin.append leftBits x := by
      funext u
      cases u using Fin.addCases with
      | left b =>
        simp only [Function.comp_apply, Fin.addCases_left]
        rw [Fin.append_left]
        exact (Fin.append_left treeBits x _).trans
          ((BitString.fstBits_apply sub b).trans (BitString.sndBits_apply treeBits _)).symm
      | right j =>
        simp only [Function.comp_apply, Fin.addCases_right]
        rw [Fin.append_right, Fin.append_right]
    have hrightIn : Fin.append treeBits x ∘ Fin.addCases
        (fun b : Fin (treeWireCount (Nat.clog 2 m) d) => Fin.castAdd m
          (Fin.natAdd (Nat.clog 2 m) (Fin.natAdd (treeWireCount (Nat.clog 2 m) d) b)))
        (fun j : Fin m => Fin.natAdd (treeWireCount (Nat.clog 2 m) (d + 1)) j) =
        Fin.append rightBits x := by
      funext u
      cases u using Fin.addCases with
      | left b =>
        simp only [Function.comp_apply, Fin.addCases_left]
        rw [Fin.append_left]
        exact (Fin.append_left treeBits x _).trans
          ((BitString.sndBits_apply sub b).trans (BitString.sndBits_apply treeBits _)).symm
      | right j =>
        simp only [Function.comp_apply, Fin.addCases_right]
        rw [Fin.append_right, Fin.append_right]
    have hev : (obliviousBinaryPredCircuit m (d + 1)).eval Boolean.interpretation
        (Fin.append treeBits x) =
        fun _ => if x feat then (decodeTree hm (Nat.clog 2 m) d rightBits).eval x
          else (decodeTree hm (Nat.clog 2 m) d leftBits).eval x := by
      simp only [obliviousBinaryPredCircuit, circuit_simps, hlookupIn,
        eval_obliviousFeatureLookupCircuit, hleftIn, hrightIn, ih leftBits hleftValid,
        ih rightBits hrightValid, eval_muxCircuit]
      cases x feat <;> rfl
    rw [hev, decodeTree_succ]
    funext u
    simp only [DecisionTree.eval_node, feat, idxBits, leftBits, rightBits, sub]
    cases x ⟨(BitString.equivFin (Nat.clog 2 m) (BitString.fstBits treeBits) : ℕ) % m,
      Nat.mod_lt _ hm⟩ <;> rfl

/-- The encoded tree output by `trainDecisionTreeCircuit` always satisfies `ValidTreeBits`. -/
private lemma validTreeBits_leafFillCircuit {m : ℕ} (hm : 0 < m) (d : ℕ) (b : Bool) :
    ValidTreeBits m d
      ((leafFillCircuit (Nat.clog 2 m) d).eval Boolean.interpretation (fun _ : Fin 1 => b)) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [eval_leafFillCircuit_succ]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [BitString.fstBits_append, BitString.val_equivFin_false] using hm
    · simpa only [BitString.sndBits_append, BitString.fstBits_append] using ih
    · simpa only [BitString.sndBits_append] using ih

private lemma validTreeBits_treeGrowingCircuit {n m : ℕ} (hm : 0 < m)
    (labels : BitString n) (d r : ℕ) (mask : BitString n)
    (cands : Fin r → BitString (Nat.clog 2 m + n))
    (hcands : ∀ i, (BitString.equivFin (Nat.clog 2 m) (BitString.fstBits (cands i)) : ℕ) < m) :
    ValidTreeBits m d
      ((treeGrowingCircuit n (Nat.clog 2 (n + 1)) (Nat.clog 2 m) d r).eval Boolean.interpretation
        (Fin.append (Fin.append labels mask) (packRecords cands))) := by
  have hw : n < 2 ^ Nat.clog 2 (n + 1) :=
    Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two (n + 1))
  induction d generalizing r mask with
  | zero => trivial
  | succ d ih =>
    cases r with
    | zero =>
      rw [eval_treeGrowingCircuit_succ_zero hw]
      exact validTreeBits_leafFillCircuit hm (d + 1) _
    | succ r =>
      let kIdx := Nat.clog 2 m
      let w := Nat.clog 2 (n + 1)
      let sorted := blindSortFn true fun i => scoredCandidateRecord hw labels mask (cands i)
      have hperm : (List.ofFn sorted).Perm
          (List.ofFn fun i => scoredCandidateRecord hw labels mask (cands i)) := by
        have h := blindSortCircuit_perm w (kIdx + n) (r + 1) true
          (packRecords fun i => scoredCandidateRecord hw labels mask (cands i))
        rwa [block_eval_blindSortCircuit, packRecords, BitString.block_blocksEquiv_symm] at h
      have hlt_sorted : ∀ idx : Fin (r + 1),
          (BitString.equivFin kIdx
            (BitString.fstBits (BitString.sndBits (sorted idx))) : ℕ) < m := by
        intro idx
        have hmem : sorted idx ∈
            List.ofFn (fun i => scoredCandidateRecord hw labels mask (cands i)) :=
          hperm.subset (List.mem_ofFn.mpr ⟨idx, rfl⟩)
        obtain ⟨t, ht⟩ := List.mem_ofFn.mp hmem
        rw [← ht, sndBits_scoredCandidateRecord]
        exact hcands t
      rw [eval_treeGrowingCircuit_succ_succ hw labels mask d r cands]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [BitString.fstBits_append] using hlt_sorted 0
      · simpa only [BitString.sndBits_append, BitString.fstBits_append] using
          ih r (softPartitionLeft mask _) (fun j => BitString.sndBits (sorted j.succ))
            (fun j => hlt_sorted j.succ)
      · simpa only [BitString.sndBits_append] using
          ih r (softPartitionRight mask _) (fun j => BitString.sndBits (sorted j.succ))
            (fun j => hlt_sorted j.succ)

/-- Every encoded tree emitted by `trainDecisionTreeCircuit` satisfies `ValidTreeBits`. -/
theorem validTreeBits_trainDecisionTreeCircuit {n m : ℕ} (hm : 0 < m)
    (ds : BinaryDataset n m) (d : ℕ) :
    ValidTreeBits m d ((trainDecisionTreeCircuit n m d).eval Boolean.interpretation ds.pack) := by
  rw [eval_trainDecisionTreeCircuit_eq]
  refine validTreeBits_treeGrowingCircuit hm ds.labels d m (fun _ => true)
    (fun j => Fin.append (BitString.indexBits j) (ds.featureColumn j)) fun j => ?_
  simp only [BitString.fstBits_append, BitString.indexBits, Equiv.apply_symm_apply,
    Fin.val_castLE, j.isLt]

/-- **End-to-End Non-Interactive FHE Decision Tree Training + Prediction Theorem
(Sections 4 & 5)**: training on encrypted `ds` via `trainDecisionTreeCircuit` and feeding the
resulting encrypted tree together with an encrypted test vector `x` directly into
`obliviousBinaryPredCircuit` under `FixedKey.scheme D` produces an encrypted prediction bit
decrypting to `(trainHard hm ds d).eval x` in **0 rounds of IRDE**. -/
theorem trainAndPredict_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (sec : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen sec)).support)
    {n m : ℕ} (hm : 0 < m) (ds : BinaryDataset n m) (d : ℕ) (x : BitString m)
    (dsCts treeCts xCts predCts : List (List Bool))
    (hds : (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2 (List.ofFn ds.pack) dsCts)
    (htree : treeCts ∈ (ProbComp.eval
      (blindEvaluate D sec keys.1 (trainDecisionTreeCircuit n m d) dsCts)).support)
    (hx : (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2 (List.ofFn x) xCts)
    (hpred : predCts ∈ (ProbComp.eval
      (blindEvaluate D sec keys.1 (obliviousBinaryPredCircuit m d) (treeCts ++ xCts))).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2
      [(trainHard hm ds d).eval x] predCts := by
  have htreeW := blindEvaluate_correct D hE hwidth hD sec keys hkeys
    (trainDecisionTreeCircuit n m d) ds.pack dsCts hds treeCts htree
  set treeBits := (trainDecisionTreeCircuit n m d).eval Boolean.interpretation ds.pack
  have hcomb : (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2
      (List.ofFn (Fin.append treeBits x)) (treeCts ++ xCts) := by
    have hlist : List.ofFn (Fin.append treeBits x) = List.ofFn treeBits ++ List.ofFn x := by
      simp [List.ofFn_fin_append]
    rw [hlist]
    exact List.rel_append htreeW hx
  have hpredW := blindEvaluate_correct D hE hwidth hD sec keys hkeys
    (obliviousBinaryPredCircuit m d) (Fin.append treeBits x) (treeCts ++ xCts) hcomb predCts hpred
  rw [eval_obliviousBinaryPredCircuit hm d treeBits
    (validTreeBits_trainDecisionTreeCircuit hm ds d) x,
    decodeTree_eval_trainDecisionTreeCircuit hm ds d] at hpredW
  simpa only [List.ofFn_succ, List.ofFn_zero] using hpredW

/-! ### Section 3.5 & Section 5: General Threshold Prediction (Algorithms 7 & 13) -/

/-- General threshold decision tree (Algorithm 7 `algo:decision_tree_eval`, `main.tex:360-376`,
and Algorithm 13 `algo:pred_general`, `main.tex:499-513`): internal nodes compare `w`-bit
unsigned feature `x feature` against `threshold`, branching left if `x feature < threshold` and
right if `x feature ≥ threshold`. -/
inductive ThresholdDecisionTree (ι : Type*) (w : ℕ) (β : Type*) where
  /-- Leaf node returning class label `b`. -/
  | leaf (b : β)
  /-- Internal threshold node branching left when `x feature < threshold`, else right. -/
  | node (feature : ι) (threshold : BitString w) (left right : ThresholdDecisionTree ι w β)

namespace ThresholdDecisionTree

/-- Algorithm 7 (`algo:decision_tree_eval`, `main.tex:360-376`): plaintext evaluation of a
threshold decision tree. -/
def eval {ι β : Type*} {w : ℕ} :
    ThresholdDecisionTree ι w β → (ι → BitString w) → β
  | .leaf b, _ => b
  | .node i thr l r, x =>
    if BitString.equivFin w (x i) < BitString.equivFin w thr then l.eval x else r.eval x

/-- Number of leaves of a `ThresholdDecisionTree`. -/
def leafCount {ι β : Type*} {w : ℕ} : ThresholdDecisionTree ι w β → ℕ
  | .leaf _ => 1
  | .node _ _ l r => l.leafCount + r.leafCount

/-- Number of internal nodes of a `ThresholdDecisionTree`. -/
def internalCount {ι β : Type*} {w : ℕ} : ThresholdDecisionTree ι w β → ℕ
  | .leaf _ => 0
  | .node _ _ l r => 1 + l.internalCount + r.internalCount

/-- Literal pseudocode of Algorithm 13 (`algo:pred_general`, `main.tex:508-509`), which
multiplies both `predict(node.right, x)` and `predict(node.left, x)` by the same scalar
comparison bit `cmp` (parameterized by whether `cmp` represents `x ≥ thr` or `x < thr`). -/
def predictGeneralLiteral {ι R : Type*} [Ring R] {w : ℕ} (useGe : Bool) :
    ThresholdDecisionTree ι w R → (ι → BitString w) → R
  | .leaf v, _ => v
  | .node i thr l r, x =>
    let b : Bool :=
      if useGe then decide (BitString.equivFin w thr ≤ BitString.equivFin w (x i))
      else decide (BitString.equivFin w (x i) < BitString.equivFin w thr)
    let c : R := if b then 1 else 0
    c * predictGeneralLiteral useGe r x + c * predictGeneralLiteral useGe l x

/-- Counterexample to literal Algorithm 13 (`main.tex:508-509`): regardless of whether the
single `blindcomparison` scalar stands for `x ≥ threshold` (`useGe = true`) or `x < threshold`
(`useGe = false`), multiplying both branches by the same indicator disagrees with Algorithm 7
on a depth-1 2-bit threshold tree. -/
theorem predictGeneral_literal_counterexample (useGe : Bool) :
    let thr : BitString 2 := ![true, false]
    let t : ThresholdDecisionTree (Fin 1) 2 ℤ := .node 0 thr (.leaf 1) (.leaf 1)
    let xLo : Fin 1 → BitString 2 := fun _ => ![false, false]
    let xHi : Fin 1 → BitString 2 := fun _ => ![true, false]
    (t.eval xLo = 1 ∧ t.eval xHi = 1) ∧
      (predictGeneralLiteral useGe t xLo ≠ t.eval xLo ∨
        predictGeneralLiteral useGe t xHi ≠ t.eval xHi) := by
  have hlt : BitString.equivFin 2 (![false, false] : BitString 2) <
      BitString.equivFin 2 (![true, false] : BitString 2) := by
    rw [Fin.lt_def, BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
    decide
  refine ⟨⟨by simp [ThresholdDecisionTree.eval, hlt],
    by simp [ThresholdDecisionTree.eval]⟩, ?_⟩
  cases useGe
  · left
    simp [predictGeneralLiteral, ThresholdDecisionTree.eval, hlt]
  · right
    simp [predictGeneralLiteral, ThresholdDecisionTree.eval]

/-- Repaired Algorithm 13 (`algo:pred_general`, `main.tex:481, 499-513`): polynomial threshold
tree evaluation using the complementary `(ge, lt)` comparison indicators from
`blindComparisonGeLtCircuit`: `ge * right + lt * left`. -/
def evalPoly {ι R : Type*} [Ring R] {w : ℕ} :
    ThresholdDecisionTree ι w R → (ι → BitString w) → R
  | .leaf v, _ => v
  | .node i thr l r, x =>
    let cmp := (blindComparisonGeLtCircuit w).eval Boolean.interpretation (Fin.append (x i) thr)
    let ge : R := if cmp 0 then 1 else 0
    let lt : R := if cmp 1 then 1 else 0
    ge * r.evalPoly x + lt * l.evalPoly x

/-- Exact equivalence of repaired polynomial general prediction (Algorithm 13) with Algorithm 7
(`ThresholdDecisionTree.eval`) over any ring `R`. -/
theorem evalPoly_eq_eval {ι R : Type*} [Ring R] {w : ℕ}
    (t : ThresholdDecisionTree ι w R) (x : ι → BitString w) :
    t.evalPoly x = t.eval x := by
  induction t with
  | leaf v => rfl
  | node i thr l r ihl ihr =>
    simp only [evalPoly, eval, eval_blindComparisonGeLtCircuit, Matrix.cons_val_zero,
      Matrix.cons_val_one, ihl, ihr]
    by_cases h : BitString.equivFin w (x i) < BitString.equivFin w thr
    · have hge : ¬ BitString.equivFin w thr ≤ BitString.equivFin w (x i) := not_le.mpr h
      simp [h, hge]
    · have hge : BitString.equivFin w thr ≤ BitString.equivFin w (x i) := not_lt.mp h
      simp [h, hge]

end ThresholdDecisionTree

/-- Repaired Algorithm 13 Boolean circuit compiling a `ThresholdDecisionTree (Fin m) w Bool`
using `blindComparisonGeLtCircuit w` and `blindSelectionPairCircuit 1` at each internal node. -/
def generalPredCircuit {m w : ℕ} :
    ThresholdDecisionTree (Fin m) w Bool → Circuit Boolean.signature (m * w) 1
  | .leaf b => Circuit.oneGate (Boolean.Op.const b) Fin.elim0
  | .node i thr l r =>
    let featW : Circuit Boolean.signature (m * w) w :=
      Circuit.wiring Boolean.signature fun b => finProdFinEquiv (i, b)
    let thrW : Circuit Boolean.signature (m * w) w :=
      Circuit.pi fun b => Circuit.oneGate (Boolean.Op.const (thr b)) Fin.elim0
    let cmp : Circuit Boolean.signature (m * w) 2 :=
      (blindComparisonGeLtCircuit w).comp (featW.append thrW)
    (blindSelectionPairCircuit 1).comp
      (cmp.append ((generalPredCircuit r).append (generalPredCircuit l)))

/-- Soundness of `generalPredCircuit`: evaluates any packed `w`-bit feature vector
`x : BitString (m * w)` to `t.eval (BitString.block x)` (exact agreement with Algorithm 7). -/
@[simp] theorem eval_generalPredCircuit {m w : ℕ} (t : ThresholdDecisionTree (Fin m) w Bool)
    (x : BitString (m * w)) :
    (generalPredCircuit t).eval Boolean.interpretation x =
      fun _ => t.eval (BitString.block x) := by
  induction t with
  | leaf b =>
    funext u; rfl
  | node i thr l r ihl ihr =>
    have hfeat : x ∘ (fun b : Fin w => finProdFinEquiv (i, b)) = BitString.block x i := by
      funext b; exact (BitString.block_apply x i b).symm
    have hthr : (Circuit.pi fun b : Fin w =>
        Circuit.oneGate (Boolean.Op.const (thr b)) Fin.elim0).eval
        Boolean.interpretation x = thr := by
      funext b; rw [Circuit.eval_pi]; rfl
    have hcompl : decide (BitString.equivFin w (BitString.block x i) < BitString.equivFin w thr) =
        !decide (BitString.equivFin w thr ≤ BitString.equivFin w (BitString.block x i)) := by
      by_cases h : BitString.equivFin w thr ≤ BitString.equivFin w (BitString.block x i)
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
    simp only [generalPredCircuit, circuit_simps, hfeat, hthr, eval_blindComparisonGeLtCircuit,
      hcompl, ihl, ihr, eval_blindSelectionPairCircuit_compl, ThresholdDecisionTree.eval]
    by_cases h : BitString.equivFin w (BitString.block x i) < BitString.equivFin w thr
    · have hge : ¬ BitString.equivFin w thr ≤ BitString.equivFin w (BitString.block x i) :=
        not_le.mpr h
      simp [h, hge]
    · have hge : BitString.equivFin w thr ≤ BitString.equivFin w (BitString.block x i) :=
        not_lt.mp h
      simp [h, hge]

/-- Exact gate count of `generalPredCircuit t`:
`t.leafCount + t.internalCount * (6 * w + 5)` (linear in `|T| * w`). -/
theorem size_generalPredCircuit {m w : ℕ} (t : ThresholdDecisionTree (Fin m) w Bool) :
    (generalPredCircuit t).size = t.leafCount + t.internalCount * (6 * w + 5) := by
  induction t with
  | leaf b =>
    simp [generalPredCircuit, ThresholdDecisionTree.leafCount, ThresholdDecisionTree.internalCount,
      circuit_simps]
  | node i thr l r ihl ihr =>
    simp only [generalPredCircuit, ThresholdDecisionTree.leafCount,
      ThresholdDecisionTree.internalCount, circuit_simps, size_blindSelectionPairCircuit,
      size_blindComparisonGeLtCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, ihl, ihr]
    ring

/-- Non-interactive FHE correctness of general threshold decision tree prediction (Algorithm 13,
zero IRDE rounds). -/
theorem generalPred_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (sec : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen sec)).support)
    {m w : ℕ} (t : ThresholdDecisionTree (Fin m) w Bool) (x : Fin m → BitString w)
    (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2
      (List.ofFn (packRecords x)) inputs)
    (houtputs : outputs ∈ (ProbComp.eval
      (blindEvaluate D sec keys.1 (generalPredCircuit t) inputs)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2 [t.eval x] outputs := by
  have h := blindEvaluate_correct D hE hwidth hD sec keys hkeys (generalPredCircuit t)
    (packRecords x) inputs hinputs outputs houtputs
  rw [eval_generalPredCircuit, packRecords, BitString.block_blocksEquiv_symm] at h
  simpa only [List.ofFn_succ, List.ofFn_zero] using h

end Papers.arxiv_2310_13140
