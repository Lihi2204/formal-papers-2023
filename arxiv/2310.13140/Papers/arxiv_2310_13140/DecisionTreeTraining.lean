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

public import Papers.arxiv_2310_13140.Sorting
public import CslibFrontier.Computability.DecisionTree.Basic
import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-!
# Privacy-Preserving Decision Tree Training via Soft-Partitioning (Section 4)

Formalizes Section 3.5 (Algorithm 6, `algo:decision_tree_training`, `main.tex:329-358`),
Section 4 (*Privacy-Preserving Decision Tree Training using Blind Evaluation Framework*,
Algorithms 8--11: `algo:FSP`, `algo:DPP`, `algo:TGP`, `algo:fullTraining`, `main.tex:378-474`),
and the class-loss feature-scoring implementation described in Section 6.2 (`main.tex:619`) of
Lee and Clark (`arXiv:2310.13140`).

## Main definitions

* `Papers.arxiv_2310_13140.BinaryDataset`: binary categorical dataset with `n` rows, `m`
  binary features, and binary class labels (`main.tex:383`).
* `Papers.arxiv_2310_13140.softPartitionLeft`,
  `Papers.arxiv_2310_13140.softPartitionRight`,
  `Papers.arxiv_2310_13140.softPartitionCircuit`: condition-vector soft-partitioning
  (Section 4.2, Algorithm 9 `algo:DPP`).
* `Papers.arxiv_2310_13140.hardClassLoss`, `Papers.arxiv_2310_13140.softClassLoss`,
  `Papers.arxiv_2310_13140.hardGiniSplit`, `Papers.arxiv_2310_13140.softGiniSplit`: hard
  and soft-partitioned feature-scoring functions (class loss and weighted Gini impurity).
* `Papers.arxiv_2310_13140.popcountCircuit`, `Papers.arxiv_2310_13140.majorityLabelCircuit`,
  `Papers.arxiv_2310_13140.classLossCircuit`,
  `Papers.arxiv_2310_13140.featureSelectionCircuit`: Boolean circuits for masked counting,
  majority class, class-loss scoring, and Algorithm 8 (`algo:FSP`).
* `Papers.arxiv_2310_13140.treeWireCount`, `Papers.arxiv_2310_13140.decodeTree`,
  `Papers.arxiv_2310_13140.treeGrowingCircuit`,
  `Papers.arxiv_2310_13140.trainDecisionTreeCircuit`: complete oblivious Boolean circuit
  compiling Algorithms 8--11 (`algo:fullTraining`) to a depth-`d` `Cslib.DecisionTree`.
* `Papers.arxiv_2310_13140.trainHard`, `Papers.arxiv_2310_13140.trainSoft`: plaintext
  hard-partitioned and BEF soft-partitioned depth-bounded decision tree trainers.

## Main results

* `Papers.arxiv_2310_13140.softPartition_disjoint`,
  `Papers.arxiv_2310_13140.softPartition_cover`,
  `Papers.arxiv_2310_13140.hardSubset_softPathMask`: exact equivalence of soft-partitioning
  condition vectors with hard recursive data partitioning along arbitrary root-to-node paths.
* `Papers.arxiv_2310_13140.softClassLoss_eq_hardClassLoss`,
  `Papers.arxiv_2310_13140.softGiniSplit_eq_hardGiniSplit`,
  `Papers.arxiv_2310_13140.softMajorityLabel_eq_hardMajorityLabel`: exact equality of
  blind-selected masked statistics and hard-subset statistics.
* `Papers.arxiv_2310_13140.featureSelectionCircuit_head_isMin`: Algorithm 8's `tupleList[0]`
  selects a minimum-loss feature without decrypting feature scores.
* `Papers.arxiv_2310_13140.trainSoft_eq_trainHard`: BEF soft-partitioning training produces
  the exact same `Cslib.DecisionTree` as hard-partitioning training.
* `Papers.arxiv_2310_13140.decodeTree_eval_trainDecisionTreeCircuit`,
  `Papers.arxiv_2310_13140.trainDecisionTree_fhe`: the fixed-topology training circuit
  compiles `trainHard` faithfully and runs non-interactively under fixed-key FHE with zero IRDE
  rounds and fixed depth `d`.
* `Papers.arxiv_2310_13140.exists_training_nonvacuity_witness`: concrete 4-row, 2-feature
  dataset witness verifying non-degenerate feature selection and exact classification.
-/

public section

namespace Papers.arxiv_2310_13140

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.Homomorphic Cslib.Probability

/-! ### Binary Datasets and Soft-Partitioning (Section 4.2, Algorithm 9) -/

/-- Section 4 (`main.tex:383`): binary categorical dataset with `n` rows, `m` binary attributes,
and binary class labels. -/
@[ext]
structure BinaryDataset (n m : ℕ) where
  /-- Feature matrix: `features r j` is row `r`'s Boolean value on attribute `j`. -/
  features : Fin n → Fin m → Bool
  /-- Class label vector: `labels r` is row `r`'s binary label. -/
  labels : Fin n → Bool

namespace BinaryDataset

/-- Column `j` of a binary dataset as an `n`-bit vector (`feature_j.column`). -/
def featureColumn {n m : ℕ} (ds : BinaryDataset n m) (j : Fin m) : BitString n :=
  fun r => ds.features r j

/-- Packed bitstring encoding of a dataset: `n` label bits followed by `m` feature columns of
`n` bits each (`n + m * n` wires total). -/
def pack {n m : ℕ} (ds : BinaryDataset n m) : BitString (n + m * n) :=
  Fin.append ds.labels (packRecords fun j => ds.featureColumn j)

end BinaryDataset

/-- Hard row subset represented by a soft-partitioning condition vector `mask : BitString n`. -/
def hardSubset {n : ℕ} (mask : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun r => mask r = true

/-- Left-branch condition vector update (`mask r ∧ ¬col r`, Section 4.2 `main.tex:408`): rows
active at the current node whose selected feature value is `false`. -/
def softPartitionLeft {n : ℕ} (mask col : BitString n) : BitString n :=
  fun r => mask r && !col r

/-- Right-branch condition vector update (`mask r ∧ col r`, Section 4.2 `main.tex:408`): rows
active at the current node whose selected feature value is `true`. -/
def softPartitionRight {n : ℕ} (mask col : BitString n) : BitString n :=
  fun r => mask r && col r

/-- Soft-partitioning sends every row to at most one child branch. -/
theorem softPartition_disjoint {n : ℕ} (mask col : BitString n) (r : Fin n) :
    (softPartitionLeft mask col r && softPartitionRight mask col r) = false := by
  simp only [softPartitionLeft, softPartitionRight]
  cases mask r <;> cases col r <;> rfl

/-- Soft-partitioning covers exactly the parent node's active rows. -/
theorem softPartition_cover {n : ℕ} (mask col : BitString n) (r : Fin n) :
    (softPartitionLeft mask col r || softPartitionRight mask col r) = mask r := by
  simp only [softPartitionLeft, softPartitionRight]
  cases mask r <;> cases col r <;> rfl

/-- Soft left-child mask corresponds exactly to hard filtering on `col r = false`. -/
theorem hardSubset_softPartitionLeft {n : ℕ} (mask col : BitString n) :
    hardSubset (softPartitionLeft mask col) =
      (hardSubset mask).filter (fun r => col r = false) := by
  ext r
  simp [hardSubset, softPartitionLeft]

/-- Soft right-child mask corresponds exactly to hard filtering on `col r = true`. -/
theorem hardSubset_softPartitionRight {n : ℕ} (mask col : BitString n) :
    hardSubset (softPartitionRight mask col) =
      (hardSubset mask).filter (fun r => col r = true) := by
  ext r
  simp [hardSubset, softPartitionRight]

/-- Condition vector obtained by iteratively soft-partitioning along a root-to-node path
`path : List (Fin m × Bool)`. -/
def softPathMask {n m : ℕ} (ds : BinaryDataset n m) : List (Fin m × Bool) → BitString n
  | [] => fun _ => true
  | (j, b) :: rest =>
    if b then softPartitionRight (softPathMask ds rest) (ds.featureColumn j)
    else softPartitionLeft (softPathMask ds rest) (ds.featureColumn j)

/-- Exact path-predicate equivalence: a row is active in `softPathMask ds path` iff it matches
every `(feature, value)` condition along `path`. -/
theorem mem_hardSubset_softPathMask {n m : ℕ} (ds : BinaryDataset n m)
    (path : List (Fin m × Bool)) (r : Fin n) :
    r ∈ hardSubset (softPathMask ds path) ↔ ∀ jb ∈ path, ds.features r jb.1 = jb.2 := by
  induction path with
  | nil =>
    simp [hardSubset, softPathMask]
  | cons jb rest ih =>
    rcases jb with ⟨j, b⟩
    cases b
    · simp only [softPathMask, Bool.false_eq_true, ↓reduceIte, hardSubset_softPartitionLeft]
      rw [Finset.mem_filter, ih]
      simp [BinaryDataset.featureColumn, and_comm]
    · simp only [softPathMask, ↓reduceIte, hardSubset_softPartitionRight]
      rw [Finset.mem_filter, ih]
      simp [BinaryDataset.featureColumn, and_comm]

/-- Algorithm 9 (`algo:DPP`, `main.tex:414-425`): Boolean circuit computing both child condition
vectors `(softPartitionLeft mask col, softPartitionRight mask col)` in `3n` gates. -/
def softPartitionCircuit (n : ℕ) : Circuit Boolean.signature (n + n) (n + n) :=
  let leftC : Circuit Boolean.signature (n + n) n :=
    Circuit.pi fun r : Fin n =>
      ((Formula.input (Fin.castAdd n r)).and (Formula.input (Fin.natAdd n r)).not).toCircuit
  let rightC : Circuit Boolean.signature (n + n) n :=
    Circuit.pi fun r : Fin n =>
      ((Formula.input (Fin.castAdd n r)).and (Formula.input (Fin.natAdd n r))).toCircuit
  leftC.append rightC

/-- Exact semantics of `softPartitionCircuit`. -/
@[simp] theorem eval_softPartitionCircuit (n : ℕ) (mask col : BitString n) :
    (softPartitionCircuit n).eval Boolean.interpretation (Fin.append mask col) =
      Fin.append (softPartitionLeft mask col) (softPartitionRight mask col) := by
  funext j
  cases j using Fin.addCases <;>
    simp [circuit_simps, softPartitionCircuit, softPartitionLeft, softPartitionRight,
      -Fin.natAdd_eq_addNat]

/-- Exact gate count of `softPartitionCircuit n`: `3n`. -/
@[simp] theorem size_softPartitionCircuit (n : ℕ) : (softPartitionCircuit n).size = 3 * n := by
  simp only [circuit_simps, softPartitionCircuit, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- Non-interactive FHE correctness of Algorithm 9 (`softPartitionCircuit`, zero IRDE). -/
theorem softPartition_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (sec : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen sec)).support)
    {n : ℕ} (mask col : BitString n) (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2
      (List.ofFn (Fin.append mask col)) inputs)
    (houtputs : outputs ∈ (ProbComp.eval
      (blindEvaluate D sec keys.1 (softPartitionCircuit n) inputs)).support) :
    (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2
      (List.ofFn (Fin.append (softPartitionLeft mask col) (softPartitionRight mask col)))
      outputs := by
  have h := blindEvaluate_correct D hE hwidth hD sec keys hkeys (softPartitionCircuit n)
    (Fin.append mask col) inputs hinputs outputs houtputs
  simpa only [eval_softPartitionCircuit] using h

/-! ### Masked Counting, Majority Class, Class Loss (§6.2), and Gini Impurity (§4.1) -/

/-- Hamming weight (`popcount`) of an `n`-bit vector. -/
def softCount {n : ℕ} (v : BitString n) : ℕ :=
  ∑ r : Fin n, (v r).toNat

/-- `softCount v` equals the cardinality of `hardSubset v`. -/
theorem softCount_eq_card_hardSubset {n : ℕ} (v : BitString n) :
    softCount v = (hardSubset v).card := by
  rw [softCount, hardSubset, Finset.card_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases v r <;> rfl

/-- `softCount v` is bounded above by the number of rows `n`. -/
theorem softCount_le {n : ℕ} (v : BitString n) : softCount v ≤ n := by
  rw [softCount_eq_card_hardSubset]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Hard-subset count of positive (`true`) labels. -/
def hardPosCount {n : ℕ} (labels : BitString n) (S : Finset (Fin n)) : ℕ :=
  (S.filter fun r => labels r = true).card

/-- Hard-subset count of negative (`false`) labels. -/
def hardNegCount {n : ℕ} (labels : BitString n) (S : Finset (Fin n)) : ℕ :=
  (S.filter fun r => labels r = false).card

/-- Hard-subset majority binary label (`true` on ties). -/
def hardMajorityLabel {n : ℕ} (labels : BitString n) (S : Finset (Fin n)) : Bool :=
  decide (hardNegCount labels S ≤ hardPosCount labels S)

/-- Soft-partitioned count of positive (`true`) labels under condition vector `mask`. -/
def softPosCount {n : ℕ} (labels mask : BitString n) : ℕ :=
  softCount fun r => mask r && labels r

/-- Soft-partitioned count of negative (`false`) labels under condition vector `mask`. -/
def softNegCount {n : ℕ} (labels mask : BitString n) : ℕ :=
  softCount fun r => mask r && !labels r

/-- Soft-partitioned majority binary label under condition vector `mask`. -/
def softMajorityLabel {n : ℕ} (labels mask : BitString n) : Bool :=
  decide (softNegCount labels mask ≤ softPosCount labels mask)

/-- Exact equivalence of soft and hard positive label counts. -/
theorem softPosCount_eq_hardPosCount {n : ℕ} (labels mask : BitString n) :
    softPosCount labels mask = hardPosCount labels (hardSubset mask) := by
  rw [softPosCount, softCount_eq_card_hardSubset, hardPosCount]
  congr 1
  ext r
  simp [hardSubset]

/-- Exact equivalence of soft and hard negative label counts. -/
theorem softNegCount_eq_hardNegCount {n : ℕ} (labels mask : BitString n) :
    softNegCount labels mask = hardNegCount labels (hardSubset mask) := by
  rw [softNegCount, softCount_eq_card_hardSubset, hardNegCount]
  congr 1
  ext r
  simp [hardSubset]

/-- Exact equivalence of soft and hard majority labels. -/
theorem softMajorityLabel_eq_hardMajorityLabel {n : ℕ} (labels mask : BitString n) :
    softMajorityLabel labels mask = hardMajorityLabel labels (hardSubset mask) := by
  simp only [softMajorityLabel, hardMajorityLabel, softPosCount_eq_hardPosCount,
    softNegCount_eq_hardNegCount]

/-- Hard-subset class-loss feature score (Section 6.2 `main.tex:619`): total misclassified rows
under majority-class prediction in the two child subsets `S₀, S₁`. -/
def hardClassLoss {n m : ℕ} (ds : BinaryDataset n m) (S : Finset (Fin n)) (j : Fin m) : ℕ :=
  let s0 := S.filter fun r => ds.features r j = false
  let s1 := S.filter fun r => ds.features r j = true
  min (hardPosCount ds.labels s0) (hardNegCount ds.labels s0) +
    min (hardPosCount ds.labels s1) (hardNegCount ds.labels s1)

/-- Soft-partitioned class-loss feature score computed over all `n` rows via `mask` and `col`. -/
def softClassLoss {n : ℕ} (labels mask col : BitString n) : ℕ :=
  let mL := softPartitionLeft mask col
  let mR := softPartitionRight mask col
  min (softPosCount labels mL) (softNegCount labels mL) +
    min (softPosCount labels mR) (softNegCount labels mR)

/-- Exact equivalence of soft and hard class-loss feature scores. -/
theorem softClassLoss_eq_hardClassLoss {n m : ℕ} (ds : BinaryDataset n m)
    (mask : BitString n) (j : Fin m) :
    softClassLoss ds.labels mask (ds.featureColumn j) =
      hardClassLoss ds (hardSubset mask) j := by
  rcases ds with ⟨features, labels⟩
  simp only [softClassLoss, hardClassLoss, softPosCount_eq_hardPosCount,
    softNegCount_eq_hardNegCount, hardSubset_softPartitionLeft, hardSubset_softPartitionRight,
    BinaryDataset.featureColumn]
  rfl

/-- Upper bound `softClassLoss ≤ n` (ensuring exact non-overflowing `⌈log₂(n + 1)⌉`-bit
arithmetic). -/
theorem softClassLoss_le {n : ℕ} (labels mask col : BitString n) :
    softClassLoss labels mask col ≤ n := by
  have hL : min (softPosCount labels (softPartitionLeft mask col))
      (softNegCount labels (softPartitionLeft mask col)) ≤
      (hardSubset (softPartitionLeft mask col)).card := by
    refine (min_le_left _ _).trans ?_
    rw [softPosCount_eq_hardPosCount, hardPosCount]
    exact Finset.card_filter_le _ _
  have hR : min (softPosCount labels (softPartitionRight mask col))
      (softNegCount labels (softPartitionRight mask col)) ≤
      (hardSubset (softPartitionRight mask col)).card := by
    refine (min_le_left _ _).trans ?_
    rw [softPosCount_eq_hardPosCount, hardPosCount]
    exact Finset.card_filter_le _ _
  have hdisj : Disjoint (hardSubset (softPartitionLeft mask col))
      (hardSubset (softPartitionRight mask col)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [hardSubset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hd := softPartition_disjoint mask col r
    simp [h1, h2] at hd
  have hcard : (hardSubset (softPartitionLeft mask col)).card +
      (hardSubset (softPartitionRight mask col)).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  exact (Nat.add_le_add hL hR).trans hcard

/-- Weighted Gini impurity of a binary split into counts `(p₀, q₀)` and `(p₁, q₁)` (Section 4.1
`main.tex:386`): `(2 p₀ q₀) / ((p₀ + q₀) * N) + (2 p₁ q₁) / ((p₁ + q₁) * N)` with `0 / 0 = 0`. -/
def weightedGiniOfCounts (p0 q0 p1 q1 : ℕ) : ℚ :=
  let n0 : ℚ := (p0 + q0 : ℕ)
  let n1 : ℚ := (p1 + q1 : ℕ)
  let nTot : ℚ := n0 + n1
  (2 * (p0 : ℚ) * (q0 : ℚ)) / (n0 * nTot) + (2 * (p1 : ℚ) * (q1 : ℚ)) / (n1 * nTot)

/-- Hard-subset weighted Gini impurity of splitting `S` on attribute `j` (Section 4.1). -/
def hardGiniSplit {n m : ℕ} (ds : BinaryDataset n m) (S : Finset (Fin n)) (j : Fin m) : ℚ :=
  let s0 := S.filter fun r => ds.features r j = false
  let s1 := S.filter fun r => ds.features r j = true
  weightedGiniOfCounts (hardPosCount ds.labels s0) (hardNegCount ds.labels s0)
    (hardPosCount ds.labels s1) (hardNegCount ds.labels s1)

/-- Soft-partitioned weighted Gini impurity of splitting `mask` on column `col` (Section 4.1). -/
def softGiniSplit {n : ℕ} (labels mask col : BitString n) : ℚ :=
  let mL := softPartitionLeft mask col
  let mR := softPartitionRight mask col
  weightedGiniOfCounts (softPosCount labels mL) (softNegCount labels mL)
    (softPosCount labels mR) (softNegCount labels mR)

/-- Exact equivalence of soft-partitioned and hard-partitioned weighted Gini impurity. -/
theorem softGiniSplit_eq_hardGiniSplit {n m : ℕ} (ds : BinaryDataset n m)
    (mask : BitString n) (j : Fin m) :
    softGiniSplit ds.labels mask (ds.featureColumn j) =
      hardGiniSplit ds (hardSubset mask) j := by
  rcases ds with ⟨features, labels⟩
  simp only [softGiniSplit, hardGiniSplit, softPosCount_eq_hardPosCount,
    softNegCount_eq_hardNegCount, hardSubset_softPartitionLeft, hardSubset_softPartitionRight,
    BinaryDataset.featureColumn]
  rfl

/-! ### Boolean Circuits for Counting, Majority Class, Class Loss, and Feature Selection -/

/-- Pack `m` circuits of shared input width `inp` and output width `r` side by side without
duplicating any subcircuit gates, outputting `packRecords (fun i => (cs i).eval x)`. -/
private def packCircuits {inp r : ℕ} :
    {m : ℕ} → (Fin m → Circuit Boolean.signature inp r) →
      Circuit Boolean.signature inp (m * r)
  | 0, _ =>
    Circuit.wiring Boolean.signature fun w => False.elim (by have := w.isLt; simp at this)
  | m + 1, cs =>
    let hd := cs 0
    let tl := packCircuits (fun i : Fin m => cs i.succ)
    let route : Fin ((m + 1) * r) → Fin (r + m * r) := fun w =>
      let pair := finProdFinEquiv.symm w
      Fin.cases (Fin.castAdd (m * r) pair.2)
        (fun j => Fin.natAdd r (finProdFinEquiv (j, pair.2))) pair.1
    (Circuit.wiring Boolean.signature route).comp (hd.append tl)

private lemma block_eval_packCircuits {inp r m : ℕ}
    (cs : Fin m → Circuit Boolean.signature inp r) (x : BitString inp) :
    BitString.block ((packCircuits cs).eval Boolean.interpretation x) =
      fun i => (cs i).eval Boolean.interpretation x := by
  induction m with
  | zero =>
    funext i
    exact i.elim0
  | succ m ih =>
    funext i b
    simp only [BitString.block_apply, packCircuits, circuit_simps, Equiv.symm_apply_apply]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, Fin.append_left]
    | succ j =>
      simp only [Fin.cases_succ, Fin.append_right]
      have h := congrFun (congrFun (ih (fun t => cs t.succ)) j) b
      simpa only [BitString.block_apply] using h

private lemma size_packCircuits {inp r m : ℕ} (cs : Fin m → Circuit Boolean.signature inp r) :
    (packCircuits cs).size = ∑ i : Fin m, (cs i).size := by
  induction m with
  | zero => simp [packCircuits, circuit_simps]
  | succ m ih =>
    simp only [packCircuits, circuit_simps, ih (fun t => cs t.succ), Fin.sum_univ_succ, add_zero]

/-- `w`-bit population-count circuit summing `n` Boolean wires modulo `2^w`. -/
def popcountCircuit : (n w : ℕ) → Circuit Boolean.signature n w
  | 0, w =>
    Circuit.pi fun _ : Fin w => Circuit.oneGate (Boolean.Op.const false) Fin.elim0
  | n + 1, w =>
    let headBit : Circuit Boolean.signature (n + 1) 1 :=
      Circuit.wiring Boolean.signature (fun _ => (0 : Fin (n + 1)))
    let tailCount : Circuit Boolean.signature (n + 1) w :=
      (popcountCircuit n w).comp (Circuit.wiring Boolean.signature Fin.succ)
    (addBitCircuit w).comp (headBit.append tailCount)

/-- Semantics of `popcountCircuit`: computes `softCount x % 2^w`. -/
theorem equivFin_eval_popcountCircuit (n w : ℕ) (x : BitString n) :
    (BitString.equivFin w ((popcountCircuit n w).eval Boolean.interpretation x) : ℕ) =
      softCount x % 2 ^ w := by
  induction n with
  | zero =>
    have h0 : (popcountCircuit 0 w).eval Boolean.interpretation x = fun _ => false := by
      funext i
      rw [popcountCircuit, Circuit.eval_pi]
      rfl
    rw [h0, BitString.val_equivFin_false]
    simp [softCount]
  | succ n ih =>
    have hhead : (Circuit.wiring Boolean.signature (fun _ : Fin 1 => (0 : Fin (n + 1)))).eval
        Boolean.interpretation x = fun _ => x 0 := rfl
    have htail : x ∘ Fin.succ = Fin.tail x := rfl
    simp only [popcountCircuit, circuit_simps, hhead, htail, equivFin_eval_addBitCircuit, ih]
    rw [Nat.mod_add_mod, Nat.add_comm]
    simp only [softCount, Fin.sum_univ_succ, Fin.tail]

/-- Non-overflowing `popcountCircuit`: whenever `n < 2^w`, outputs exact `softCount x`. -/
theorem equivFin_eval_popcountCircuit_of_lt {n w : ℕ} (hw : n < 2 ^ w) (x : BitString n) :
    (BitString.equivFin w ((popcountCircuit n w).eval Boolean.interpretation x) : ℕ) =
      softCount x := by
  rw [equivFin_eval_popcountCircuit, Nat.mod_eq_of_lt ((softCount_le x).trans_lt hw)]

/-- Exact gate count of `popcountCircuit n w`: `w + n * (6 * w)`. -/
@[simp] theorem size_popcountCircuit (n w : ℕ) :
    (popcountCircuit n w).size = w + n * (6 * w) := by
  induction n with
  | zero =>
    simp [popcountCircuit, circuit_simps]
  | succ n ih =>
    simp only [popcountCircuit, circuit_simps, size_addBitCircuit, ih]
    ring

/-- Boolean circuit computing `softMajorityLabel labels mask` from `Fin.append labels mask` in
`w`-bit precision. -/
def majorityLabelCircuit (n w : ℕ) : Circuit Boolean.signature (n + n) 1 :=
  let posMask : Circuit Boolean.signature (n + n) n :=
    Circuit.pi fun r : Fin n =>
      ((Formula.input (Fin.natAdd n r)).and (Formula.input (Fin.castAdd n r))).toCircuit
  let negMask : Circuit Boolean.signature (n + n) n :=
    Circuit.pi fun r : Fin n =>
      ((Formula.input (Fin.natAdd n r)).and (Formula.input (Fin.castAdd n r)).not).toCircuit
  let posCnt := (popcountCircuit n w).comp posMask
  let negCnt := (popcountCircuit n w).comp negMask
  (leCircuit w).comp (negCnt.append posCnt)

/-- When `n < 2^w`, `majorityLabelCircuit` computes exact `softMajorityLabel labels mask`. -/
theorem eval_majorityLabelCircuit {n w : ℕ} (hw : n < 2 ^ w) (labels mask : BitString n) :
    (majorityLabelCircuit n w).eval Boolean.interpretation (Fin.append labels mask) =
      fun _ => softMajorityLabel labels mask := by
  have hpos : (Circuit.pi fun r : Fin n =>
      ((Formula.input (Fin.natAdd n r)).and (Formula.input (Fin.castAdd n r))).toCircuit).eval
      Boolean.interpretation (Fin.append labels mask) = fun r => mask r && labels r := by
    funext r
    simp [circuit_simps, -Fin.natAdd_eq_addNat]
  have hneg : (Circuit.pi fun r : Fin n =>
      ((Formula.input (Fin.natAdd n r)).and (Formula.input (Fin.castAdd n r)).not).toCircuit).eval
      Boolean.interpretation (Fin.append labels mask) = fun r => mask r && !labels r := by
    funext r
    simp [circuit_simps, -Fin.natAdd_eq_addNat]
  funext j
  simp only [majorityLabelCircuit, circuit_simps, hpos, hneg, eval_leCircuit, softMajorityLabel]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, Fin.le_def,
    equivFin_eval_popcountCircuit_of_lt hw, equivFin_eval_popcountCircuit_of_lt hw]
  rfl

/-- Boolean circuit computing `softClassLoss labels mask col` from
`Fin.append (Fin.append labels mask) col` in `w`-bit precision. -/
def classLossCircuit (n w : ℕ) : Circuit Boolean.signature ((n + n) + n) w :=
  let lbl (r : Fin n) : Formula Boolean.signature ((n + n) + n) :=
    .input (Fin.castAdd n (Fin.castAdd n r))
  let msk (r : Fin n) : Formula Boolean.signature ((n + n) + n) :=
    .input (Fin.castAdd n (Fin.natAdd n r))
  let col (r : Fin n) : Formula Boolean.signature ((n + n) + n) :=
    .input (Fin.natAdd (n + n) r)
  let p0M : Circuit Boolean.signature ((n + n) + n) n :=
    Circuit.pi fun r => (((msk r).and (col r).not).and (lbl r)).toCircuit
  let q0M : Circuit Boolean.signature ((n + n) + n) n :=
    Circuit.pi fun r => (((msk r).and (col r).not).and (lbl r).not).toCircuit
  let p1M : Circuit Boolean.signature ((n + n) + n) n :=
    Circuit.pi fun r => (((msk r).and (col r)).and (lbl r)).toCircuit
  let q1M : Circuit Boolean.signature ((n + n) + n) n :=
    Circuit.pi fun r => (((msk r).and (col r)).and (lbl r).not).toCircuit
  let leftLoss := (minCircuit w).comp (((popcountCircuit n w).comp p0M).append
    ((popcountCircuit n w).comp q0M))
  let rightLoss := (minCircuit w).comp (((popcountCircuit n w).comp p1M).append
    ((popcountCircuit n w).comp q1M))
  (addCircuit w).comp (leftLoss.append rightLoss)

/-- When `n < 2^w`, `classLossCircuit` outputs the exact `w`-bit binary representation of
`softClassLoss labels mask col`. -/
theorem equivFin_eval_classLossCircuit {n w : ℕ} (hw : n < 2 ^ w)
    (labels mask col : BitString n) :
    (BitString.equivFin w ((classLossCircuit n w).eval Boolean.interpretation
      (Fin.append (Fin.append labels mask) col)) : ℕ) =
      softClassLoss labels mask col := by
  have hp0 : (Circuit.pi fun r : Fin n =>
      (((Formula.input (Fin.castAdd n (Fin.natAdd n r))).and
        (Formula.input (Fin.natAdd (n + n) r)).not).and
        (Formula.input (Fin.castAdd n (Fin.castAdd n r)))).toCircuit).eval Boolean.interpretation
      (Fin.append (Fin.append labels mask) col) =
      fun r => softPartitionLeft mask col r && labels r := by
    funext r; simp [circuit_simps, softPartitionLeft, -Fin.natAdd_eq_addNat]
  have hq0 : (Circuit.pi fun r : Fin n =>
      (((Formula.input (Fin.castAdd n (Fin.natAdd n r))).and
        (Formula.input (Fin.natAdd (n + n) r)).not).and
        (Formula.input (Fin.castAdd n (Fin.castAdd n r))).not).toCircuit).eval
      Boolean.interpretation (Fin.append (Fin.append labels mask) col) =
      fun r => softPartitionLeft mask col r && !labels r := by
    funext r; simp [circuit_simps, softPartitionLeft, -Fin.natAdd_eq_addNat]
  have hp1 : (Circuit.pi fun r : Fin n =>
      (((Formula.input (Fin.castAdd n (Fin.natAdd n r))).and
        (Formula.input (Fin.natAdd (n + n) r))).and
        (Formula.input (Fin.castAdd n (Fin.castAdd n r)))).toCircuit).eval Boolean.interpretation
      (Fin.append (Fin.append labels mask) col) =
      fun r => softPartitionRight mask col r && labels r := by
    funext r; simp [circuit_simps, softPartitionRight, -Fin.natAdd_eq_addNat]
  have hq1 : (Circuit.pi fun r : Fin n =>
      (((Formula.input (Fin.castAdd n (Fin.natAdd n r))).and
        (Formula.input (Fin.natAdd (n + n) r))).and
        (Formula.input (Fin.castAdd n (Fin.castAdd n r))).not).toCircuit).eval
      Boolean.interpretation (Fin.append (Fin.append labels mask) col) =
      fun r => softPartitionRight mask col r && !labels r := by
    funext r; simp [circuit_simps, softPartitionRight, -Fin.natAdd_eq_addNat]
  simp only [classLossCircuit, circuit_simps, hp0, hq0, hp1, hq1, eval_minCircuit,
    equivFin_eval_addCircuit]
  have hmin0 : (BitString.equivFin w (if BitString.equivFin w
      ((popcountCircuit n w).eval Boolean.interpretation
        fun r => softPartitionLeft mask col r && labels r) ≤
      BitString.equivFin w ((popcountCircuit n w).eval Boolean.interpretation
        fun r => softPartitionLeft mask col r && !labels r)
      then (popcountCircuit n w).eval Boolean.interpretation
        fun r => softPartitionLeft mask col r && labels r
      else (popcountCircuit n w).eval Boolean.interpretation
        fun r => softPartitionLeft mask col r && !labels r) : ℕ) =
      min (softPosCount labels (softPartitionLeft mask col))
        (softNegCount labels (softPartitionLeft mask col)) := by
    split_ifs with h
    · rw [Fin.le_def, equivFin_eval_popcountCircuit_of_lt hw,
        equivFin_eval_popcountCircuit_of_lt hw] at h
      rw [equivFin_eval_popcountCircuit_of_lt hw]
      exact (min_eq_left h).symm
    · rw [Fin.le_def, equivFin_eval_popcountCircuit_of_lt hw,
        equivFin_eval_popcountCircuit_of_lt hw] at h
      rw [equivFin_eval_popcountCircuit_of_lt hw]
      exact (min_eq_right (le_of_not_ge h)).symm
  have hmin1 : (BitString.equivFin w (if BitString.equivFin w
      ((popcountCircuit n w).eval Boolean.interpretation
        fun r => softPartitionRight mask col r && labels r) ≤
      BitString.equivFin w ((popcountCircuit n w).eval Boolean.interpretation
        fun r => softPartitionRight mask col r && !labels r)
      then (popcountCircuit n w).eval Boolean.interpretation
        fun r => softPartitionRight mask col r && labels r
      else (popcountCircuit n w).eval Boolean.interpretation
        fun r => softPartitionRight mask col r && !labels r) : ℕ) =
      min (softPosCount labels (softPartitionRight mask col))
        (softNegCount labels (softPartitionRight mask col)) := by
    split_ifs with h
    · rw [Fin.le_def, equivFin_eval_popcountCircuit_of_lt hw,
        equivFin_eval_popcountCircuit_of_lt hw] at h
      rw [equivFin_eval_popcountCircuit_of_lt hw]
      exact (min_eq_left h).symm
    · rw [Fin.le_def, equivFin_eval_popcountCircuit_of_lt hw,
        equivFin_eval_popcountCircuit_of_lt hw] at h
      rw [equivFin_eval_popcountCircuit_of_lt hw]
      exact (min_eq_right (le_of_not_ge h)).symm
  rw [hmin0, hmin1]
  exact Nat.mod_eq_of_lt ((softClassLoss_le labels mask col).trans_lt hw)

/-- Algorithm 8 (`algo:FSP`, `main.tex:388-401`): blind feature selection circuit over `r + 1`
candidate features. Scores each candidate via `classLossCircuit`, packs `(score_i, cand_i)`,
and executes `blindSortCircuit` (Algorithm 5) in ascending order so block `0` is `tupleList[0]`
(minimum-loss feature) and blocks `1..r` are the remaining `r` candidate features. -/
def featureSelectionCircuit (n w kIdx r : ℕ) :
    Circuit Boolean.signature ((n + n) + (r + 1) * (kIdx + n)) ((r + 1) * (w + (kIdx + n))) :=
  let inp := (n + n) + (r + 1) * (kIdx + n)
  let recordOf (i : Fin (r + 1)) : Circuit Boolean.signature inp (w + (kIdx + n)) :=
    let candWires : Circuit Boolean.signature inp (kIdx + n) :=
      Circuit.wiring Boolean.signature fun b => Fin.natAdd (n + n) (finProdFinEquiv (i, b))
    let lossInputs : Circuit Boolean.signature inp ((n + n) + n) :=
      Circuit.wiring Boolean.signature
        (Fin.addCases
          (fun a => Fin.castAdd ((r + 1) * (kIdx + n)) a)
          (fun row => Fin.natAdd (n + n) (finProdFinEquiv (i, Fin.natAdd kIdx row))))
    ((classLossCircuit n w).comp lossInputs).append candWires
  (blindSortCircuit w (kIdx + n) (r + 1) true).comp (packCircuits recordOf)

/-- Plaintext record construction matching `featureSelectionCircuit` before blind sorting. -/
def scoredCandidateRecord {n w kIdx : ℕ} (hw : n < 2 ^ w)
    (labels mask : BitString n) (cand : BitString (kIdx + n)) : BitString (w + (kIdx + n)) :=
  let loss := softClassLoss labels mask (BitString.sndBits cand)
  Fin.append ((BitString.equivFin w).symm ⟨loss, (softClassLoss_le _ _ _).trans_lt hw⟩) cand

/-- The payload suffix of a scored candidate record recovers the original candidate payload. -/
@[simp] theorem sndBits_scoredCandidateRecord {n w kIdx : ℕ} (hw : n < 2 ^ w)
    (labels mask : BitString n) (cand : BitString (kIdx + n)) :
    BitString.sndBits (scoredCandidateRecord hw labels mask cand) = cand := by
  simp [scoredCandidateRecord]

/-- Exact block-level semantics of Algorithm 8 (`featureSelectionCircuit`). -/
theorem block_eval_featureSelectionCircuit {n w kIdx r : ℕ} (hw : n < 2 ^ w)
    (labels mask : BitString n) (cands : Fin (r + 1) → BitString (kIdx + n)) :
    BitString.block ((featureSelectionCircuit n w kIdx r).eval Boolean.interpretation
      (Fin.append (Fin.append labels mask) (packRecords cands))) =
      blindSortFn true fun i => scoredCandidateRecord hw labels mask (cands i) := by
  have hpack : BitString.block
      ((packCircuits fun i : Fin (r + 1) =>
        ((classLossCircuit n w).comp (Circuit.wiring Boolean.signature
          (Fin.addCases
            (fun a => Fin.castAdd ((r + 1) * (kIdx + n)) a)
            (fun row => Fin.natAdd (n + n) (finProdFinEquiv (i, Fin.natAdd kIdx row)))))).append
        (Circuit.wiring Boolean.signature
          fun b => Fin.natAdd (n + n) (finProdFinEquiv (i, b)))).eval Boolean.interpretation
        (Fin.append (Fin.append labels mask) (packRecords cands))) =
      fun i => scoredCandidateRecord hw labels mask (cands i) := by
    rw [block_eval_packCircuits]
    funext i
    have hcand : Fin.append (Fin.append labels mask) (packRecords cands) ∘
        (fun b => Fin.natAdd (n + n) (finProdFinEquiv (i, b))) = cands i := by
      funext b
      simp only [Function.comp_apply, Fin.append_right]
      exact congrFun (packRecords_comp cands i) b
    have hlossIn : Fin.append (Fin.append labels mask) (packRecords cands) ∘
        Fin.addCases
          (fun a => Fin.castAdd ((r + 1) * (kIdx + n)) a)
          (fun row => Fin.natAdd (n + n) (finProdFinEquiv (i, Fin.natAdd kIdx row))) =
        Fin.append (Fin.append labels mask) (BitString.sndBits (cands i)) := by
      funext u
      cases u using Fin.addCases with
      | left a => simp [-Fin.natAdd_eq_addNat]
      | right row =>
        simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right,
          BitString.sndBits_apply]
        exact congrFun (packRecords_comp cands i) (Fin.natAdd kIdx row)
    simp only [circuit_simps, hcand, hlossIn, scoredCandidateRecord]
    congr 1
    apply (BitString.equivFin w).injective
    apply Fin.ext
    rw [Equiv.apply_symm_apply]
    exact equivFin_eval_classLossCircuit hw labels mask (BitString.sndBits (cands i))
  simp only [featureSelectionCircuit, circuit_simps, block_eval_blindSortCircuit, hpack]

/-- Algorithm 8 optimality theorem: `tupleList[0]` (block `0`) output by `featureSelectionCircuit`
is a candidate feature achieving the minimum `softClassLoss` among all `r + 1` candidates. -/
theorem featureSelectionCircuit_head_isMin {n w kIdx r : ℕ} (hw : n < 2 ^ w)
    (labels mask : BitString n) (cands : Fin (r + 1) → BitString (kIdx + n)) :
    let out := BitString.block ((featureSelectionCircuit n w kIdx r).eval Boolean.interpretation
      (Fin.append (Fin.append labels mask) (packRecords cands)))
    ∃ i : Fin (r + 1), BitString.sndBits (out 0) = cands i ∧
      ∀ j : Fin (r + 1),
        softClassLoss labels mask (BitString.sndBits (cands i)) ≤
          softClassLoss labels mask (BitString.sndBits (cands j)) := by
  set recs : Fin (r + 1) → BitString (w + (kIdx + n)) :=
    fun i => scoredCandidateRecord hw labels mask (cands i)
  have hout : BitString.block ((featureSelectionCircuit n w kIdx r).eval Boolean.interpretation
      (Fin.append (Fin.append labels mask) (packRecords cands))) =
      BitString.block ((blindSortCircuit w (kIdx + n) (r + 1) true).eval Boolean.interpretation
        (packRecords recs)) := by
    rw [block_eval_featureSelectionCircuit hw, block_eval_blindSortCircuit, packRecords,
      BitString.block_blocksEquiv_symm]
  obtain ⟨i, hi, hmin⟩ := exists_blindSortCircuit_head_isMin w (kIdx + n) r recs
  refine ⟨i, ?_, fun j => ?_⟩
  · rw [hout, hi]
    exact BitString.sndBits_append _ _
  · have hj := hmin j
    rw [hi] at hj
    simpa only [recs, scoredCandidateRecord, recordKey, BitString.fstBits_append,
      Equiv.apply_symm_apply, Fin.le_def] using hj

/-- Non-interactive FHE correctness of Algorithm 8 (`featureSelectionCircuit`, zero IRDE). -/
theorem featureSelection_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (sec : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen sec)).support)
    {n w kIdx r : ℕ} (hw : n < 2 ^ w)
    (labels mask : BitString n) (cands : Fin (r + 1) → BitString (kIdx + n))
    (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2
      (List.ofFn (Fin.append (Fin.append labels mask) (packRecords cands))) inputs)
    (houtputs : outputs ∈ (ProbComp.eval
      (blindEvaluate D sec keys.1 (featureSelectionCircuit n w kIdx r) inputs)).support) :
    let sorted := blindSortFn true fun i => scoredCandidateRecord hw labels mask (cands i)
    (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2
      (List.ofFn (packRecords sorted)) outputs := by
  have heval := blindEvaluate_correct D hE hwidth hD sec keys hkeys
    (featureSelectionCircuit n w kIdx r)
    (Fin.append (Fin.append labels mask) (packRecords cands)) inputs hinputs outputs houtputs
  have hpack : packRecords (blindSortFn true fun i =>
      scoredCandidateRecord hw labels mask (cands i)) =
      (featureSelectionCircuit n w kIdx r).eval Boolean.interpretation
        (Fin.append (Fin.append labels mask) (packRecords cands)) := by
    rw [← block_eval_featureSelectionCircuit hw, packRecords, BitString.blocksEquiv_symm_block]
  dsimp only
  rwa [hpack]

/-! ### Algorithms 6, 10, 11: Tree Growing, Depth Termination, and Full Training Circuit -/

/-- Exact wire width of a fixed-topology complete binary decision tree of depth `d` with
`kIdx`-bit feature indices at internal nodes and 1-bit class labels at leaves. -/
@[expose] def treeWireCount (kIdx : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => kIdx + (treeWireCount kIdx d + treeWireCount kIdx d)

/-- Decode a fixed-topology depth-`d` bitstring representation into a canonical
`Cslib.DecisionTree (Fin m) Bool`. -/
def decodeTree {m : ℕ} (hm : 0 < m) (kIdx : ℕ) :
    (d : ℕ) → BitString (treeWireCount kIdx d) → Cslib.DecisionTree (Fin m) Bool
  | 0, bits => .leaf (bits ⟨0, by simp [treeWireCount]⟩)
  | d + 1, bits =>
    let idxBits := BitString.fstBits (a := kIdx)
      (b := treeWireCount kIdx d + treeWireCount kIdx d) bits
    let sub := BitString.sndBits (a := kIdx)
      (b := treeWireCount kIdx d + treeWireCount kIdx d) bits
    let leftBits := BitString.fstBits (a := treeWireCount kIdx d) (b := treeWireCount kIdx d) sub
    let rightBits := BitString.sndBits (a := treeWireCount kIdx d) (b := treeWireCount kIdx d) sub
    let feat : Fin m := ⟨(BitString.equivFin kIdx idxBits : ℕ) % m, Nat.mod_lt _ hm⟩
    .node feat (decodeTree hm kIdx d leftBits) (decodeTree hm kIdx d rightBits)

/-- Every decoded fixed-topology tree has exact structural depth `d` (Termination Phase §4.4). -/
@[simp] theorem depth_decodeTree {m : ℕ} (hm : 0 < m) (kIdx d : ℕ)
    (bits : BitString (treeWireCount kIdx d)) :
    (decodeTree hm kIdx d bits).depth = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [decodeTree, ih]

/-- Decoding a depth-0 fixed-topology bitstring yields its single leaf bit. -/
theorem decodeTree_zero {m : ℕ} (hm : 0 < m) (kIdx : ℕ)
    (bits : BitString (treeWireCount kIdx 0)) :
    decodeTree hm kIdx 0 bits = .leaf (bits ⟨0, by simp [treeWireCount]⟩) := by rfl

/-- Decoding a depth-`(d + 1)` fixed-topology bitstring splits into root index and subtrees. -/
theorem decodeTree_succ {m : ℕ} (hm : 0 < m) (kIdx d : ℕ)
    (bits : BitString (treeWireCount kIdx (d + 1))) :
    let idxBits := BitString.fstBits (a := kIdx)
      (b := treeWireCount kIdx d + treeWireCount kIdx d) bits
    let sub := BitString.sndBits (a := kIdx)
      (b := treeWireCount kIdx d + treeWireCount kIdx d) bits
    decodeTree hm kIdx (d + 1) bits =
      .node ⟨(BitString.equivFin kIdx idxBits : ℕ) % m, Nat.mod_lt _ hm⟩
        (decodeTree hm kIdx d
          (BitString.fstBits (a := treeWireCount kIdx d) (b := treeWireCount kIdx d) sub))
        (decodeTree hm kIdx d
          (BitString.sndBits (a := treeWireCount kIdx d) (b := treeWireCount kIdx d) sub)) := by
  rfl

/-- Decoding a concatenated internal-node bitstring unpacks its feature index and two subtrees. -/
theorem decodeTree_succ_append {m : ℕ} (hm : 0 < m) (kIdx d : ℕ)
    (idxBits : BitString kIdx) (leftBits rightBits : BitString (treeWireCount kIdx d)) :
    decodeTree hm kIdx (d + 1) (Fin.append idxBits (Fin.append leftBits rightBits)) =
      .node ⟨(BitString.equivFin kIdx idxBits : ℕ) % m, Nat.mod_lt _ hm⟩
        (decodeTree hm kIdx d leftBits) (decodeTree hm kIdx d rightBits) := by
  simp only [decodeTree, BitString.fstBits_append, BitString.sndBits_append]

/-- Constant-output complete binary tree of depth `d` outputting leaf value `b` on every input
(used to pad nodes when all features are exhausted before reaching max depth `d`, preserving
oblivious complete-tree topology). -/
def leafFillTree {m : ℕ} (hm : 0 < m) : (d : ℕ) → Bool → Cslib.DecisionTree (Fin m) Bool
  | 0, b => .leaf b
  | d + 1, b => .node ⟨0, hm⟩ (leafFillTree hm d b) (leafFillTree hm d b)

/-- Evaluating `leafFillTree` always returns `b`. -/
@[simp] theorem eval_leafFillTree {m : ℕ} (hm : 0 < m) (d : ℕ) (b : Bool) (x : Fin m → Bool) :
    (leafFillTree hm d b).eval x = b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [leafFillTree, DecisionTree.eval_node, ih]
    cases x ⟨0, hm⟩ <;> rfl

/-- Circuit producing the bitstring encoding of `leafFillTree` from a single majority-label wire.
-/
def leafFillCircuit (kIdx : ℕ) : (d : ℕ) → Circuit Boolean.signature 1 (treeWireCount kIdx d)
  | 0 => Circuit.id Boolean.signature 1
  | d + 1 =>
    let zeroIdx : Circuit Boolean.signature 1 kIdx :=
      Circuit.pi fun _ => Circuit.oneGate (Boolean.Op.const false) Fin.elim0
    let sub := leafFillCircuit kIdx d
    zeroIdx.append (sub.append sub)

/-- Step evaluation equation for `leafFillCircuit`. -/
theorem eval_leafFillCircuit_succ (kIdx d : ℕ) (b : Bool) :
    (leafFillCircuit kIdx (d + 1)).eval Boolean.interpretation (fun _ : Fin 1 => b) =
      Fin.append (fun _ : Fin kIdx => false)
        (Fin.append ((leafFillCircuit kIdx d).eval Boolean.interpretation (fun _ : Fin 1 => b))
          ((leafFillCircuit kIdx d).eval Boolean.interpretation (fun _ : Fin 1 => b))) := by
  have hz : (Circuit.pi fun _ : Fin kIdx =>
      Circuit.oneGate (Boolean.Op.const false) Fin.elim0).eval Boolean.interpretation
      (fun _ : Fin 1 => b) = fun _ : Fin kIdx => false := by
    funext i
    rw [Circuit.eval_pi]
    rfl
  change ((Circuit.pi fun _ : Fin kIdx =>
    Circuit.oneGate (Boolean.Op.const false) Fin.elim0).append
    ((leafFillCircuit kIdx d).append (leafFillCircuit kIdx d))).eval
      Boolean.interpretation (fun _ : Fin 1 => b) = _
  rw [Circuit.eval_append, Circuit.eval_append, hz]

private lemma decodeTree_eval_leafFillCircuit {m : ℕ} (hm : 0 < m) (kIdx d : ℕ) (b : Bool) :
    decodeTree hm kIdx d
      ((leafFillCircuit kIdx d).eval Boolean.interpretation (fun _ : Fin 1 => b)) =
      leafFillTree hm d b := by
  induction d with
  | zero =>
    rfl
  | succ d ih =>
    rw [eval_leafFillCircuit_succ]
    simp only [decodeTree, BitString.fstBits_append, BitString.sndBits_append,
      BitString.val_equivFin_false, Nat.zero_mod, ih, leafFillTree]

/-- Algorithm 10 (`algo:TGP`, `main.tex:430-442`): recursive oblivious tree-growing circuit.
Given `(labels, mask, remaining_r_features)` and depth budget `d`:
- if `d = 0` or `r = 0`, outputs the majority label leaf (padded to depth `d`);
- if `d + 1` and `r + 1`, executes Algorithm 8 (`featureSelectionCircuit`), extracts `tupleList[0]`
  and the remaining `r` features, runs Algorithm 9 (`softPartitionCircuit`), and recurses on the
  left and right children with depth `d` and `r` remaining features. -/
def treeGrowingCircuit (n w kIdx : ℕ) :
    (d r : ℕ) → Circuit Boolean.signature ((n + n) + r * (kIdx + n)) (treeWireCount kIdx d)
  | 0, r =>
    (majorityLabelCircuit n w).comp
      (Circuit.wiring Boolean.signature (Fin.castAdd (r * (kIdx + n))))
  | d + 1, 0 =>
    (leafFillCircuit kIdx (d + 1)).comp
      ((majorityLabelCircuit n w).comp
        (Circuit.wiring Boolean.signature (Fin.castAdd (0 * (kIdx + n)))))
  | d + 1, r + 1 =>
    let inp := (n + n) + (r + 1) * (kIdx + n)
    let recW := w + (kIdx + n)
    let fsp := featureSelectionCircuit n w kIdx r
    -- Carry `(labels, mask)` alongside the sorted feature records.
    let stage1 : Circuit Boolean.signature inp ((n + n) + (r + 1) * recW) :=
      (Circuit.wiring Boolean.signature (Fin.castAdd ((r + 1) * (kIdx + n)))).append fsp
    let mid := (n + n) + (r + 1) * recW
    -- Extract selected feature index `bestIdx : kIdx` from block `0` of `fsp`.
    let bestIdx : Circuit Boolean.signature mid kIdx :=
      Circuit.wiring Boolean.signature fun b =>
        Fin.natAdd (n + n) (finProdFinEquiv ((0 : Fin (r + 1)), Fin.natAdd w (Fin.castAdd n b)))
    -- Soft-partition `mask` by `bestCol` (block `0`'s column) via Algorithm 9.
    let partIn : Circuit Boolean.signature mid (n + n) :=
      Circuit.wiring Boolean.signature
        (Fin.addCases
          (fun row => Fin.castAdd ((r + 1) * recW) (Fin.natAdd n row))
          (fun row => Fin.natAdd (n + n)
            (finProdFinEquiv ((0 : Fin (r + 1)), Fin.natAdd w (Fin.natAdd kIdx row)))))
    let partOut : Circuit Boolean.signature mid (n + n) := (softPartitionCircuit n).comp partIn
    -- Remaining `r` features are blocks `1..r` stripped of their `w`-bit score prefixes.
    let restFeats : Circuit Boolean.signature mid (r * (kIdx + n)) :=
      Circuit.wiring Boolean.signature fun u =>
        let pair := finProdFinEquiv.symm u
        Fin.natAdd (n + n) (finProdFinEquiv (pair.1.succ, Fin.natAdd w pair.2))
    let labelsW : Circuit Boolean.signature mid n :=
      Circuit.wiring Boolean.signature fun row =>
        Fin.castAdd ((r + 1) * recW) (Fin.castAdd n row)
    let maskLeftW : Circuit Boolean.signature mid n :=
      (Circuit.wiring Boolean.signature (Fin.castAdd n)).comp partOut
    let maskRightW : Circuit Boolean.signature mid n :=
      (Circuit.wiring Boolean.signature (Fin.natAdd n)).comp partOut
    let leftChild := (treeGrowingCircuit n w kIdx d r).comp
      ((labelsW.append maskLeftW).append restFeats)
    let rightChild := (treeGrowingCircuit n w kIdx d r).comp
      ((labelsW.append maskRightW).append restFeats)
    (bestIdx.append (leftChild.append rightChild)).comp stage1

/-- Algorithm 11 (`algo:fullTraining`, `main.tex:451-474`): complete end-to-end oblivious
decision tree training circuit taking packed dataset `(labels, features)` (`n + m * n` wires)
and outputting a depth-`d` decision tree (`treeWireCount (Nat.clog 2 m) d` wires) with fixed
data-independent topology. -/
def trainDecisionTreeCircuit (n m d : ℕ) :
    Circuit Boolean.signature (n + m * n) (treeWireCount (Nat.clog 2 m) d) :=
  let kIdx := Nat.clog 2 m
  let w := Nat.clog 2 (n + 1)
  let labelsW : Circuit Boolean.signature (n + m * n) n :=
    Circuit.wiring Boolean.signature (Fin.castAdd (m * n))
  let allTrueMask : Circuit Boolean.signature (n + m * n) n :=
    Circuit.pi fun _ => Circuit.oneGate (Boolean.Op.const true) Fin.elim0
  let initCand (j : Fin m) : Circuit Boolean.signature (n + m * n) (kIdx + n) :=
    let idxConst : Circuit Boolean.signature (n + m * n) kIdx :=
      Circuit.pi fun b => Circuit.oneGate (Boolean.Op.const (BitString.indexBits j b)) Fin.elim0
    let colW : Circuit Boolean.signature (n + m * n) n :=
      Circuit.wiring Boolean.signature fun row => Fin.natAdd n (finProdFinEquiv (j, row))
    idxConst.append colW
  let initInputs : Circuit Boolean.signature (n + m * n) ((n + n) + m * (kIdx + n)) :=
    (labelsW.append allTrueMask).append (packCircuits initCand)
  (treeGrowingCircuit n w kIdx d m).comp initInputs

/-! ### Exact Plaintext Soft-vs-Hard Training Equivalence & FHE Correctness -/

/-- Auxiliary plaintext BEF soft-partitioning tree trainer mirroring `treeGrowingCircuit` step
for step. -/
def trainSoftAux {n m : ℕ} (hm : 0 < m) (labels : BitString n) :
    (d r : ℕ) → BitString n → (Fin r → Fin m × BitString n) → Cslib.DecisionTree (Fin m) Bool
  | 0, _, mask, _ => .leaf (softMajorityLabel labels mask)
  | d + 1, 0, mask, _ => leafFillTree hm (d + 1) (softMajorityLabel labels mask)
  | d + 1, r + 1, mask, cands =>
    let kIdx := Nat.clog 2 m
    let w := Nat.clog 2 (n + 1)
    have hw : n < 2 ^ w := Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two (n + 1))
    let recs : Fin (r + 1) → BitString (w + (kIdx + n)) := fun i =>
      scoredCandidateRecord hw labels mask
        (Fin.append (BitString.indexBits (cands i).1) (cands i).2)
    let sorted := blindSortFn true recs
    let bestPayload := BitString.sndBits (sorted 0)
    let bestFeat : Fin m :=
      ⟨(BitString.equivFin kIdx (BitString.fstBits bestPayload) : ℕ) % m, Nat.mod_lt _ hm⟩
    let bestCol : BitString n := BitString.sndBits bestPayload
    let restCands : Fin r → Fin m × BitString n := fun j =>
      let pl := BitString.sndBits (sorted j.succ)
      (⟨(BitString.equivFin kIdx (BitString.fstBits pl) : ℕ) % m, Nat.mod_lt _ hm⟩,
        BitString.sndBits pl)
    .node bestFeat
      (trainSoftAux hm labels d r (softPartitionLeft mask bestCol) restCands)
      (trainSoftAux hm labels d r (softPartitionRight mask bestCol) restCands)

/-- Auxiliary plaintext hard-partitioning tree trainer (Algorithm 6 with depth bound `d`)
operating directly on explicit row subsets `S : Finset (Fin n)`. -/
def trainHardAux {n m : ℕ} (hm : 0 < m) (ds : BinaryDataset n m) :
    (d r : ℕ) → Finset (Fin n) → (Fin r → Fin m) → Cslib.DecisionTree (Fin m) Bool
  | 0, _, S, _ => .leaf (hardMajorityLabel ds.labels S)
  | d + 1, 0, S, _ => leafFillTree hm (d + 1) (hardMajorityLabel ds.labels S)
  | d + 1, r + 1, S, cands =>
    let kIdx := Nat.clog 2 m
    let w := Nat.clog 2 (n + 1)
    have hw : n < 2 ^ w := Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two (n + 1))
    let recs : Fin (r + 1) → BitString (w + (kIdx + n)) := fun i =>
      let loss := hardClassLoss ds S (cands i)
      have hle : loss ≤ n := by
        dsimp only [loss]
        have hS : S = hardSubset (fun r => decide (r ∈ S)) := by
          ext r; simp [hardSubset]
        rw [hS, ← softClassLoss_eq_hardClassLoss]
        exact softClassLoss_le _ _ _
      Fin.append ((BitString.equivFin w).symm ⟨loss, hle.trans_lt hw⟩)
        (Fin.append (BitString.indexBits (cands i)) (ds.featureColumn (cands i)))
    let sorted := blindSortFn true recs
    let bestPayload := BitString.sndBits (sorted 0)
    let bestFeat : Fin m :=
      ⟨(BitString.equivFin kIdx (BitString.fstBits bestPayload) : ℕ) % m, Nat.mod_lt _ hm⟩
    let restCands : Fin r → Fin m := fun j =>
      let pl := BitString.sndBits (sorted j.succ)
      ⟨(BitString.equivFin kIdx (BitString.fstBits pl) : ℕ) % m, Nat.mod_lt _ hm⟩
    .node bestFeat
      (trainHardAux hm ds d r (S.filter fun row => ds.features row bestFeat = false) restCands)
      (trainHardAux hm ds d r (S.filter fun row => ds.features row bestFeat = true) restCands)

/-- Plaintext BEF soft-partitioning decision tree training (Algorithms 8--11). -/
def trainSoft {n m : ℕ} (hm : 0 < m) (ds : BinaryDataset n m) (d : ℕ) :
    Cslib.DecisionTree (Fin m) Bool :=
  trainSoftAux hm ds.labels d m (fun _ => true) (fun j => (j, ds.featureColumn j))

/-- Plaintext hard-partitioning depth-bounded decision tree training (Algorithm 6). -/
def trainHard {n m : ℕ} (hm : 0 < m) (ds : BinaryDataset n m) (d : ℕ) :
    Cslib.DecisionTree (Fin m) Bool :=
  trainHardAux hm ds d m Finset.univ id

private lemma decode_indexBits {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (⟨(BitString.equivFin (Nat.clog 2 m) (BitString.indexBits j) : ℕ) % m,
      Nat.mod_lt _ hm⟩ : Fin m) = j := by
  apply Fin.ext
  simp only [BitString.indexBits, Equiv.apply_symm_apply, Fin.val_castLE,
    Nat.mod_eq_of_lt j.isLt]

private lemma trainSoftAux_eq_trainHardAux {n m : ℕ} (hm : 0 < m) (ds : BinaryDataset n m)
    (d r : ℕ) (mask : BitString n) (cands : Fin r → Fin m) :
    trainSoftAux hm ds.labels d r mask (fun i => (cands i, ds.featureColumn (cands i))) =
      trainHardAux hm ds d r (hardSubset mask) cands := by
  induction d generalizing r mask with
  | zero =>
    simp [trainSoftAux, trainHardAux, softMajorityLabel_eq_hardMajorityLabel]
  | succ d ih =>
    cases r with
    | zero =>
      simp [trainSoftAux, trainHardAux, softMajorityLabel_eq_hardMajorityLabel]
    | succ r =>
      have hw : n < 2 ^ Nat.clog 2 (n + 1) :=
        Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two (n + 1))
      let kIdx := Nat.clog 2 m
      let w := Nat.clog 2 (n + 1)
      let recsSoft : Fin (r + 1) → BitString (w + (kIdx + n)) := fun i =>
        scoredCandidateRecord hw ds.labels mask
          (Fin.append (BitString.indexBits (cands i)) (ds.featureColumn (cands i)))
      let recsHard : Fin (r + 1) → BitString (w + (kIdx + n)) := fun i =>
        let loss := hardClassLoss ds (hardSubset mask) (cands i)
        have hle : loss ≤ n := by
          dsimp only [loss]
          rw [← softClassLoss_eq_hardClassLoss]
          exact softClassLoss_le _ _ _
        Fin.append ((BitString.equivFin w).symm ⟨loss, hle.trans_lt hw⟩)
          (Fin.append (BitString.indexBits (cands i)) (ds.featureColumn (cands i)))
      have hrecs : recsSoft = recsHard := by
        funext i
        simp only [recsSoft, recsHard, scoredCandidateRecord, BitString.sndBits_append,
          softClassLoss_eq_hardClassLoss]
      -- Every record in `blindSortFn true recsSoft` equals `recsSoft t` for some `t`, so its
      -- payload column equals `ds.featureColumn` of its decoded feature index!
      have hperm : (List.ofFn (blindSortFn true recsSoft)).Perm (List.ofFn recsSoft) := by
        have h := blindSortCircuit_perm w (kIdx + n) (r + 1) true (packRecords recsSoft)
        rwa [block_eval_blindSortCircuit, packRecords, BitString.block_blocksEquiv_symm] at h
      have hcol_matches : ∀ idx : Fin (r + 1),
          let pl := BitString.sndBits (blindSortFn true recsSoft idx)
          let f : Fin m :=
            ⟨(BitString.equivFin kIdx (BitString.fstBits pl) : ℕ) % m, Nat.mod_lt _ hm⟩
          BitString.sndBits pl = ds.featureColumn f := by
        intro idx
        have hmem : blindSortFn true recsSoft idx ∈ List.ofFn recsSoft :=
          hperm.subset (List.mem_ofFn.mpr ⟨idx, rfl⟩)
        obtain ⟨t, ht⟩ := List.mem_ofFn.mp hmem
        dsimp only
        rw [← ht]
        simp only [recsSoft, scoredCandidateRecord, BitString.sndBits_append,
          BitString.fstBits_append, kIdx, decode_indexBits hm]
      simp only [trainSoftAux, trainHardAux]
      -- Align the two `blindSortFn` calls via `hrecs`.
      change DecisionTree.node _ (trainSoftAux hm ds.labels d r _ _)
          (trainSoftAux hm ds.labels d r _ _) =
        DecisionTree.node _ (trainHardAux hm ds d r _ _) (trainHardAux hm ds d r _ _)
      have hbestCol := hcol_matches 0
      have hrest : (fun j : Fin r =>
          let pl := BitString.sndBits (blindSortFn true recsSoft j.succ)
          (⟨(BitString.equivFin kIdx (BitString.fstBits pl) : ℕ) % m, Nat.mod_lt _ hm⟩,
            BitString.sndBits pl)) =
          fun j : Fin r =>
            let f : Fin m :=
              ⟨(BitString.equivFin kIdx
                (BitString.fstBits (BitString.sndBits (blindSortFn true recsHard j.succ))) : ℕ) % m,
                Nat.mod_lt _ hm⟩
            (f, ds.featureColumn f) := by
        funext j
        have hj := hcol_matches j.succ
        dsimp only at hj ⊢
        rw [hj, hrecs]
      have hbestFeat : (⟨(BitString.equivFin kIdx
          (BitString.fstBits (BitString.sndBits (blindSortFn true recsSoft 0))) : ℕ) % m,
          Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨(BitString.equivFin kIdx
            (BitString.fstBits (BitString.sndBits (blindSortFn true recsHard 0))) : ℕ) % m,
            Nat.mod_lt _ hm⟩ := by
        rw [hrecs]
      dsimp only at hbestCol
      rw [hrest, hbestCol, hbestFeat]
      congr 1
      · rw [ih r (softPartitionLeft mask (ds.featureColumn _)) _,
          hardSubset_softPartitionLeft]
        rfl
      · rw [ih r (softPartitionRight mask (ds.featureColumn _)) _,
          hardSubset_softPartitionRight]
        rfl

/-- **Exact Soft-vs-Hard Training Equivalence Theorem (Section 4)**: BEF soft-partitioning
decision tree training produces the exact same `Cslib.DecisionTree` as classical
hard-partitioning decision tree training. -/
theorem trainSoft_eq_trainHard {n m : ℕ} (hm : 0 < m) (ds : BinaryDataset n m) (d : ℕ) :
    trainSoft hm ds d = trainHard hm ds d := by
  have h := trainSoftAux_eq_trainHardAux hm ds d m (fun _ => true) id
  have huniv : hardSubset (fun _ : Fin n => true) = Finset.univ := by
    ext r; simp [hardSubset]
  simpa only [trainSoft, trainHard, id, huniv] using h

/-- Exhausted-feature step equation for `treeGrowingCircuit`. -/
theorem eval_treeGrowingCircuit_succ_zero {n w kIdx : ℕ} (hw : n < 2 ^ w)
    (labels mask : BitString n) (d : ℕ) (cands : Fin 0 → BitString (kIdx + n)) :
    (treeGrowingCircuit n w kIdx (d + 1) 0).eval Boolean.interpretation
        (Fin.append (Fin.append labels mask) (packRecords cands)) =
      (leafFillCircuit kIdx (d + 1)).eval Boolean.interpretation
        (fun _ => softMajorityLabel labels mask) := by
  have hproj : Fin.append (Fin.append labels mask) (packRecords cands) ∘
      Fin.castAdd (0 * (kIdx + n)) = Fin.append labels mask := by
    funext u; simp
  simp only [treeGrowingCircuit, circuit_simps, hproj, eval_majorityLabelCircuit hw]

/-- Recursive step equation for `treeGrowingCircuit`: evaluates Algorithm 8
(`featureSelectionCircuit`), extracts the winning feature index and column, soft-partitions via
Algorithm 9 (`softPartitionCircuit`), and recurses on the remaining `r` candidate payloads. -/
theorem eval_treeGrowingCircuit_succ_succ {n w kIdx : ℕ} (hw : n < 2 ^ w)
    (labels mask : BitString n) (d r : ℕ) (cands : Fin (r + 1) → BitString (kIdx + n)) :
    let sorted := blindSortFn true fun i => scoredCandidateRecord hw labels mask (cands i)
    let bestIdx := BitString.fstBits (BitString.sndBits (sorted 0))
    let bestCol := BitString.sndBits (BitString.sndBits (sorted 0))
    let restCands : Fin r → BitString (kIdx + n) := fun j => BitString.sndBits (sorted j.succ)
    (treeGrowingCircuit n w kIdx (d + 1) (r + 1)).eval Boolean.interpretation
        (Fin.append (Fin.append labels mask) (packRecords cands)) =
      Fin.append bestIdx
        (Fin.append
          ((treeGrowingCircuit n w kIdx d r).eval Boolean.interpretation
            (Fin.append (Fin.append labels (softPartitionLeft mask bestCol))
              (packRecords restCands)))
          ((treeGrowingCircuit n w kIdx d r).eval Boolean.interpretation
            (Fin.append (Fin.append labels (softPartitionRight mask bestCol))
              (packRecords restCands)))) := by
  set sorted := blindSortFn true fun i => scoredCandidateRecord hw labels mask (cands i)
  have hfsp : (featureSelectionCircuit n w kIdx r).eval Boolean.interpretation
      (Fin.append (Fin.append labels mask) (packRecords cands)) = packRecords sorted := by
    have hb := block_eval_featureSelectionCircuit hw labels mask cands
    symm
    change BitString.blocksEquiv.symm (blindSortFn true fun i =>
      scoredCandidateRecord hw labels mask (cands i)) = _
    rw [← hb]
    exact BitString.blocksEquiv_symm_block _
  have hlm : Fin.append (Fin.append labels mask) (packRecords cands) ∘
      Fin.castAdd ((r + 1) * (kIdx + n)) = Fin.append labels mask := by
    funext u; simp
  set state := Fin.append (Fin.append labels mask) (packRecords sorted)
  have hbestIdx : state ∘ (fun b : Fin kIdx => Fin.natAdd (n + n)
      (finProdFinEquiv ((0 : Fin (r + 1)), Fin.natAdd w (Fin.castAdd n b)))) =
      BitString.fstBits (BitString.sndBits (sorted 0)) := by
    funext b
    simp only [state, Function.comp_apply, Fin.append_right]
    have hc := congrFun (packRecords_comp sorted 0) (Fin.natAdd w (Fin.castAdd n b))
    simpa only [Function.comp_apply, BitString.fstBits_apply, BitString.sndBits_apply] using hc
  have hpartIn : state ∘ Fin.addCases
      (fun row => Fin.castAdd ((r + 1) * (w + (kIdx + n))) (Fin.natAdd n row))
      (fun row => Fin.natAdd (n + n)
        (finProdFinEquiv ((0 : Fin (r + 1)), Fin.natAdd w (Fin.natAdd kIdx row)))) =
      Fin.append mask (BitString.sndBits (BitString.sndBits (sorted 0))) := by
    funext u
    cases u using Fin.addCases with
    | left row => simp [state, -Fin.natAdd_eq_addNat]
    | right row =>
      simp only [state, Function.comp_apply, Fin.addCases_right, Fin.append_right]
      have hc := congrFun (packRecords_comp sorted 0) (Fin.natAdd w (Fin.natAdd kIdx row))
      simpa only [Function.comp_apply, BitString.sndBits_apply] using hc
  have hlabels : state ∘ (fun row : Fin n =>
      Fin.castAdd ((r + 1) * (w + (kIdx + n))) (Fin.castAdd n row)) = labels := by
    funext row; simp [state, -Fin.natAdd_eq_addNat]
  let restCands : Fin r → BitString (kIdx + n) := fun j => BitString.sndBits (sorted j.succ)
  have hrest : state ∘ (fun u : Fin (r * (kIdx + n)) =>
      let pair := finProdFinEquiv.symm u
      Fin.natAdd (n + n) (finProdFinEquiv (pair.1.succ, Fin.natAdd w pair.2))) =
      packRecords restCands := by
    apply BitString.blocksEquiv.injective
    funext j b
    simp only [BitString.blocksEquiv_apply, BitString.block_apply, state,
      Function.comp_apply, Equiv.symm_apply_apply, Fin.append_right]
    have hc : packRecords sorted (finProdFinEquiv (j.succ, Fin.natAdd w b)) =
        sorted j.succ (Fin.natAdd w b) :=
      congrFun (packRecords_comp sorted j.succ) (Fin.natAdd w b)
    have hr : packRecords restCands (finProdFinEquiv (j, b)) = restCands j b :=
      congrFun (packRecords_comp restCands j) b
    rw [hc, hr]
    rfl
  have hpartL : Fin.append
      (softPartitionLeft mask (BitString.sndBits (BitString.sndBits (sorted 0))))
      (softPartitionRight mask (BitString.sndBits (BitString.sndBits (sorted 0)))) ∘
      Fin.castAdd n =
      softPartitionLeft mask (BitString.sndBits (BitString.sndBits (sorted 0))) := by
    funext row; simp
  have hpartR : Fin.append
      (softPartitionLeft mask (BitString.sndBits (BitString.sndBits (sorted 0))))
      (softPartitionRight mask (BitString.sndBits (BitString.sndBits (sorted 0)))) ∘
      Fin.natAdd n =
      softPartitionRight mask (BitString.sndBits (BitString.sndBits (sorted 0))) := by
    funext row; simp [-Fin.natAdd_eq_addNat]
  have hst : ((Circuit.wiring Boolean.signature (Fin.castAdd ((r + 1) * (kIdx + n)))).append
      (featureSelectionCircuit n w kIdx r)).eval Boolean.interpretation
      (Fin.append (Fin.append labels mask) (packRecords cands)) = state := by
    rw [Circuit.eval_append, Circuit.eval_wiring, hlm, hfsp]
  refine (Circuit.eval_comp _ _ _).trans ?_
  rw [hst]
  refine (Circuit.eval_append _ _ _).trans ?_
  refine congrArg₂ Fin.append ?_ ?_
  · rw [Circuit.eval_wiring]; exact hbestIdx
  · refine (Circuit.eval_append _ _ _).trans ?_
    refine congrArg₂ Fin.append ?_ ?_
    · rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append, Circuit.eval_wiring,
        hlabels, Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_wiring,
        Circuit.eval_wiring, hpartIn, eval_softPartitionCircuit, hpartL,
        Circuit.eval_wiring, hrest]
    · rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append, Circuit.eval_wiring,
        hlabels, Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_wiring,
        Circuit.eval_wiring, hpartIn, eval_softPartitionCircuit, hpartR,
        Circuit.eval_wiring, hrest]

private lemma decodeTree_eval_treeGrowingCircuit {n m : ℕ} (hm : 0 < m)
    (labels : BitString n) (d r : ℕ) (mask : BitString n)
    (cands : Fin r → Fin m × BitString n) :
    let kIdx := Nat.clog 2 m
    let w := Nat.clog 2 (n + 1)
    let encCands : Fin r → BitString (kIdx + n) :=
      fun i => Fin.append (BitString.indexBits (cands i).1) (cands i).2
    decodeTree hm kIdx d
      ((treeGrowingCircuit n w kIdx d r).eval Boolean.interpretation
        (Fin.append (Fin.append labels mask) (packRecords encCands))) =
      trainSoftAux hm labels d r mask cands := by
  have hw : n < 2 ^ Nat.clog 2 (n + 1) :=
    Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two (n + 1))
  induction d generalizing r mask with
  | zero =>
    have hproj : Fin.append (Fin.append labels mask)
        (packRecords fun i : Fin r => Fin.append (BitString.indexBits (cands i).1) (cands i).2) ∘
        Fin.castAdd (r * (Nat.clog 2 m + n)) = Fin.append labels mask := by
      funext u; simp
    dsimp only
    rw [decodeTree, trainSoftAux]
    congr 1
    have hev : ((majorityLabelCircuit n (Nat.clog 2 (n + 1))).comp
        (Circuit.wiring Boolean.signature (Fin.castAdd (r * (Nat.clog 2 m + n))))).eval
        Boolean.interpretation
        (Fin.append (Fin.append labels mask)
          (packRecords fun i : Fin r =>
            Fin.append (BitString.indexBits (cands i).1) (cands i).2)) =
        fun _ => softMajorityLabel labels mask := by
      rw [Circuit.eval_comp, Circuit.eval_wiring, hproj, eval_majorityLabelCircuit hw]
    exact congrFun hev 0
  | succ d ih =>
    cases r with
    | zero =>
      dsimp only
      rw [eval_treeGrowingCircuit_succ_zero hw, decodeTree_eval_leafFillCircuit]
      rfl
    | succ r =>
      set kIdx := Nat.clog 2 m
      set w := Nat.clog 2 (n + 1)
      set encCands : Fin (r + 1) → BitString (kIdx + n) :=
        fun i => Fin.append (BitString.indexBits (cands i).1) (cands i).2
      set sorted := blindSortFn true fun i => scoredCandidateRecord hw labels mask (encCands i)
      have hperm : (List.ofFn sorted).Perm
          (List.ofFn fun i => scoredCandidateRecord hw labels mask (encCands i)) := by
        have h := blindSortCircuit_perm w (kIdx + n) (r + 1) true
          (packRecords fun i => scoredCandidateRecord hw labels mask (encCands i))
        rwa [block_eval_blindSortCircuit, packRecords, BitString.block_blocksEquiv_symm] at h
      have hidx_canon : ∀ idx : Fin (r + 1),
          let pl := BitString.sndBits (sorted idx)
          let f : Fin m :=
            ⟨(BitString.equivFin kIdx (BitString.fstBits pl) : ℕ) % m, Nat.mod_lt _ hm⟩
          BitString.indexBits f = BitString.fstBits pl := by
        intro idx
        have hmem : sorted idx ∈
            List.ofFn (fun i => scoredCandidateRecord hw labels mask (encCands i)) :=
          hperm.subset (List.mem_ofFn.mpr ⟨idx, rfl⟩)
        obtain ⟨t, ht⟩ := List.mem_ofFn.mp hmem
        dsimp only
        rw [← ht]
        simp only [scoredCandidateRecord, encCands, BitString.sndBits_append,
          BitString.fstBits_append, kIdx, decode_indexBits hm]
      let restCands : Fin r → Fin m × BitString n := fun j =>
        let pl := BitString.sndBits (sorted j.succ)
        (⟨(BitString.equivFin kIdx (BitString.fstBits pl) : ℕ) % m, Nat.mod_lt _ hm⟩,
          BitString.sndBits pl)
      have hrestEq : (fun j : Fin r => BitString.sndBits (sorted j.succ)) =
          fun j : Fin r => Fin.append (BitString.indexBits (restCands j).1) (restCands j).2 := by
        funext j
        dsimp only [restCands]
        rw [hidx_canon j.succ, BitString.append_fstBits_sndBits]
      dsimp only
      rw [eval_treeGrowingCircuit_succ_succ hw labels mask d r encCands, decodeTree_succ_append,
        hrestEq]
      have ihL := ih r (softPartitionLeft mask (BitString.sndBits (BitString.sndBits (sorted 0))))
        restCands
      have ihR := ih r (softPartitionRight mask (BitString.sndBits (BitString.sndBits (sorted 0))))
        restCands
      dsimp only at ihL ihR
      rw [ihL, ihR]
      rfl

/-- Evaluation of `trainDecisionTreeCircuit` reduces directly to `treeGrowingCircuit` initialized
with the all-`true` condition vector and canonically indexed feature columns. -/
theorem eval_trainDecisionTreeCircuit_eq {n m : ℕ} (ds : BinaryDataset n m) (d : ℕ) :
    (trainDecisionTreeCircuit n m d).eval Boolean.interpretation ds.pack =
      (treeGrowingCircuit n (Nat.clog 2 (n + 1)) (Nat.clog 2 m) d m).eval Boolean.interpretation
        (Fin.append (Fin.append ds.labels (fun _ => true))
          (packRecords fun j : Fin m =>
            Fin.append (BitString.indexBits j) (ds.featureColumn j))) := by
  have hlabels : ds.pack ∘ Fin.castAdd (m * n) = ds.labels := by
    funext row; simp [BinaryDataset.pack]
  have hmask : (Circuit.pi fun _ : Fin n =>
      Circuit.oneGate (Boolean.Op.const true) Fin.elim0).eval Boolean.interpretation ds.pack =
      fun _ => true := by
    funext row
    rw [Circuit.eval_pi]
    rfl
  have hcands : (packCircuits fun j : Fin m =>
      (Circuit.pi fun b : Fin (Nat.clog 2 m) =>
        Circuit.oneGate (Boolean.Op.const (BitString.indexBits j b)) Fin.elim0).append
      (Circuit.wiring Boolean.signature fun row =>
        Fin.natAdd n (finProdFinEquiv (j, row)))).eval Boolean.interpretation ds.pack =
      packRecords fun j : Fin m => Fin.append (BitString.indexBits j) (ds.featureColumn j) := by
    apply BitString.blocksEquiv.injective
    rw [BitString.blocksEquiv_apply, block_eval_packCircuits, packRecords,
      BitString.blocksEquiv_apply, BitString.block_blocksEquiv_symm]
    funext j u
    simp only [Circuit.eval_append]
    cases u using Fin.addCases with
    | left b =>
      simp only [Fin.append_left]
      rw [Circuit.eval_pi]
      rfl
    | right row =>
      simp only [Fin.append_right, Circuit.eval_wiring, Function.comp_apply, BinaryDataset.pack]
      exact congrFun (packRecords_comp (fun t => ds.featureColumn t) j) row
  rw [trainDecisionTreeCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_wiring, hlabels, hmask, hcands]

/-- **Circuit Compilation Soundness (Algorithms 8--11)**: evaluating the fixed-topology Boolean
circuit `trainDecisionTreeCircuit n m d` on `ds.pack` and decoding yields the exact trained
decision tree `trainHard hm ds d`. -/
theorem decodeTree_eval_trainDecisionTreeCircuit {n m : ℕ} (hm : 0 < m)
    (ds : BinaryDataset n m) (d : ℕ) :
    decodeTree hm (Nat.clog 2 m) d
      ((trainDecisionTreeCircuit n m d).eval Boolean.interpretation ds.pack) =
      trainHard hm ds d := by
  rw [eval_trainDecisionTreeCircuit_eq,
    decodeTree_eval_treeGrowingCircuit hm ds.labels d m (fun _ => true)
      (fun j => (j, ds.featureColumn j))]
  exact trainSoft_eq_trainHard hm ds d

/-- Termination guarantee (Section 4.4): `trainHard` terminates with exact depth `d`. -/
theorem depth_trainHard {n m : ℕ} (hm : 0 < m) (ds : BinaryDataset n m) (d : ℕ) :
    (trainHard hm ds d).depth = d := by
  rw [← decodeTree_eval_trainDecisionTreeCircuit hm ds d]
  exact depth_decodeTree hm (Nat.clog 2 m) d _

/-- **Headline Non-Interactive FHE Decision Tree Training Theorem (Section 4, Algorithm 11)**:
evaluating `trainDecisionTreeCircuit n m d` non-interactively via `blindEvaluate` under a
bootstrapped fixed-key FHE scheme executes complete decision tree training in **0 rounds of
IRDE**, returning encrypted tree wires of fixed length `treeWireCount (Nat.clog 2 m) d` whose
decryption decodes to the exact plaintext-trained `Cslib.DecisionTree` `trainHard hm ds d`. -/
theorem trainDecisionTree_fhe {E : FHEScheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (sec : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen sec)).support)
    {n m : ℕ} (hm : 0 < m) (ds : BinaryDataset n m) (d : ℕ)
    (inputs outputs : List (List Bool))
    (hinputs : (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2
      (List.ofFn ds.pack) inputs)
    (houtputs : outputs ∈ (ProbComp.eval
      (blindEvaluate D sec keys.1 (trainDecisionTreeCircuit n m d) inputs)).support) :
    let treeBits := (trainDecisionTreeCircuit n m d).eval Boolean.interpretation ds.pack
    (FixedKey.scheme D).EncryptedWires ciphertextWidth sec keys.2 (List.ofFn treeBits) outputs ∧
      decodeTree hm (Nat.clog 2 m) d treeBits = trainHard hm ds d :=
  ⟨blindEvaluate_correct D hE hwidth hD sec keys hkeys (trainDecisionTreeCircuit n m d)
      ds.pack inputs hinputs outputs houtputs,
    decodeTree_eval_trainDecisionTreeCircuit hm ds d⟩

/-- Concrete non-vacuity witness for Section 4 training: on a 4-row, 2-feature binary dataset
where feature `0` perfectly separates labels (`labels r = features r 0`) and feature `1` is
constant `false`, depth-1 training (`trainHard` / `trainDecisionTreeCircuit`) achieves zero
training error on all 4 rows. -/
theorem exists_training_nonvacuity_witness :
    ∃ ds : BinaryDataset 4 2,
      softClassLoss ds.labels (fun _ => true) (ds.featureColumn 0) = 0 ∧
      softClassLoss ds.labels (fun _ => true) (ds.featureColumn 1) = 2 ∧
      ∀ r : Fin 4, (trainHard (by omega : 0 < 2) ds 1).eval (ds.features r) = ds.labels r := by
  let ds : BinaryDataset 4 2 :=
    { features := fun r j => if j = 0 then decide (2 ≤ r.val) else false
      labels := fun r => decide (2 ≤ r.val) }
  have hloss0 : softClassLoss ds.labels (fun _ => true) (ds.featureColumn 0) = 0 := by decide
  have hloss1 : softClassLoss ds.labels (fun _ => true) (ds.featureColumn 1) = 2 := by decide
  refine ⟨ds, hloss0, hloss1, ?_⟩
  have hsel : (trainSoft (by omega : 0 < 2) ds 1) =
      Cslib.DecisionTree.node (0 : Fin 2) (.leaf false) (.leaf true) := by
    have hw : 4 < 2 ^ Nat.clog 2 (4 + 1) :=
      Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two 5)
    let cands : Fin 2 → BitString (Nat.clog 2 2 + 4) := fun j =>
      Fin.append (BitString.indexBits j) (ds.featureColumn j)
    obtain ⟨i, hi, hmin⟩ := featureSelectionCircuit_head_isMin hw ds.labels (fun _ => true) cands
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · have hle := hmin 0
        change softClassLoss ds.labels (fun _ => true) (BitString.sndBits (cands 1)) ≤
          softClassLoss ds.labels (fun _ => true) (BitString.sndBits (cands 0)) at hle
        simp only [cands, BitString.sndBits_append, hloss0, hloss1] at hle
        omega
    subst hi0
    rw [block_eval_featureSelectionCircuit hw] at hi
    dsimp only [trainSoft, trainSoftAux]
    have hpl : BitString.sndBits
        (blindSortFn true (fun j => scoredCandidateRecord hw ds.labels (fun _ => true) (cands j))
          0) = cands 0 := hi
    have hL : softMajorityLabel ds.labels
        (softPartitionLeft (fun _ => true) (BitString.sndBits (cands 0))) = false := by
      simp only [cands, BitString.sndBits_append]
      decide
    have hR : softMajorityLabel ds.labels
        (softPartitionRight (fun _ => true) (BitString.sndBits (cands 0))) = true := by
      simp only [cands, BitString.sndBits_append]
      decide
    congr 1
    · apply Fin.ext
      change (BitString.equivFin (Nat.clog 2 2)
        (BitString.fstBits (BitString.sndBits (blindSortFn true
          (fun j => scoredCandidateRecord hw ds.labels (fun _ => true) (cands j)) 0))) : ℕ) % 2 = 0
      rw [hpl]
      have hf0 := congrArg Fin.val (decode_indexBits (by omega : 0 < 2) (0 : Fin 2))
      simpa only [cands, BitString.fstBits_append, Fin.val_zero] using hf0
    · congr 1
      change softMajorityLabel ds.labels
        (softPartitionLeft (fun _ => true) (BitString.sndBits (BitString.sndBits (blindSortFn true
          (fun j => scoredCandidateRecord hw ds.labels (fun _ => true) (cands j)) 0)))) = false
      rw [hpl]
      exact hL
    · congr 1
      change softMajorityLabel ds.labels
        (softPartitionRight (fun _ => true) (BitString.sndBits (BitString.sndBits (blindSortFn true
          (fun j => scoredCandidateRecord hw ds.labels (fun _ => true) (cands j)) 0)))) = true
      rw [hpl]
      exact hR
  rw [← trainSoft_eq_trainHard, hsel]
  intro r
  fin_cases r <;> rfl

end Papers.arxiv_2310_13140
