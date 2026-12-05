module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhou Fan, Wenyue Hua, Lingyao Li, Haoyang
   Ling, Yongfeng Zhang, "NPHardEval: Dynamic Benchmark on Reasoning Ability of Large Language
   Models via Complexity Classes", arXiv:2312.14890, https://arxiv.org/abs/2312.14890. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Algorithms.Lean.Knapsack.ProfitDP
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Problems.Knapsack
public import CslibFrontier.Computability.Complexity.Problems.TSP
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ENat.Lattice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.FinCases

/-!
# NPHardEval Benchmark Definitions and Task Carriers (`arXiv:2312.14890`)

Core complexity-class aliases, problem instance structures, binary encodings, objective functions,
decision languages, and evaluation metrics from *NPHardEval: Dynamic Benchmark on Reasoning
Ability of Large Language Models via Complexity Classes* (`arXiv:2312.14890`), proved under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2312_14890.PNeNPConjecture`, `NPNeCoNPConjecture`: standard complexity-separation
  hypotheses (`P ≠ NP` and `NP ≠ coNP`) on multi-tape Turing-machine classes.
* `Papers.arxiv_2312_14890.SASInstance`, `sasSortedArray`, `sasSearch`, `SASDecision`:
  Sorted Array Search (`SAS`, `paper.tex:264-267`).
* `Papers.arxiv_2312_14890.EDPInstance`, `EDPDecisionInstance`, `edpDistance`, `EDPDecision`:
  unit-cost Levenshtein Edit Distance Problem (`EDP`, `paper.tex:269-273`).
* `Papers.arxiv_2312_14890.WeightedEdge`, `SPPInstance`, `SPPDecisionInstance`,
  `IsSPPWalk`, `sppEdgeListWeight`, `sppDist`, `SPPDecision`: non-negative weighted Shortest Path
  Problem (`SPP`, `paper.tex:275-277`).
* `Papers.arxiv_2312_14890.TSPDecision`, `GCPDInstance`, `GCPDecision`, `KSPDecision`,
  `KSPOptInstance`, `kspOptValue`: the three `NP-complete` benchmark tasks (`TSP-D`, `GCP-D`,
  `KSP`, `paper.tex:288-300`).
* `Papers.arxiv_2312_14890.TSPOptInstance`, `tspOptCost`, `IsProperVertexColoring`,
  `IsOptimalGraphColoring`, `gcpChromaticNumber`, `MSPInstance`, `mspAttendingCount`,
  `MSPBudgetedInstance`, `mspBudgetedOpt`, `MSPBudgetedDecision`, `MSPConflictInstance`,
  `MSPConflictDecision`: the three `NP-hard` benchmark tasks (`TSP-O`, `GCP-O`, `MSP`,
  `paper.tex:308-320`), including both literal unconstrained formulations and repaired
  palette-minimizing / budgeted / conflict-free formulations.
* `Papers.arxiv_2312_14890.gcpDifficultyNodes`, `gcpDifficultyEdges`: difficulty-progression
  parameters (`paper.tex:326`). Evaluation metrics (`WA` and `FR`, `paper.tex:413-419`) live in
  `BenchmarkMetrics.lean`.

## References

* L. Fan, W. Hua, L. Li, H. Ling, Y. Zhang, *NPHardEval: Dynamic Benchmark on Reasoning Ability
  of Large Language Models via Complexity Classes*, `arXiv:2312.14890` (2023).
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979).
-/

public section

namespace Papers.arxiv_2312_14890

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Complexity classes and separation hypotheses (`paper.tex:207-212, 241-250, 288-311`) -/

/-- Polynomial-time decision problems on instances encoded by `enc` (`paper.tex:245, 259`),
recalling `Cslib.Complexity.P`. -/
public abbrev PClass {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  Cslib.Complexity.P enc

/-- Nondeterministic polynomial-time decision problems on instances encoded by `enc`
(`paper.tex:247-250`), recalling `Cslib.Complexity.NP`. -/
public abbrev NPClass {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  Cslib.Complexity.NP enc

/-- Polynomial-time many-one `NP`-completeness (`paper.tex:290`), recalling
`Cslib.Complexity.NPComplete`. -/
public abbrev NPCompletePred {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  Cslib.Complexity.NPComplete encB B

/-- Polynomial-time many-one `NP`-hardness (`paper.tex:310`), recalling
`Cslib.Complexity.NPHard`. -/
public abbrev NPHardPred {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  Cslib.Complexity.NPHard encB B

/-- The open conjecture `P ≠ NP` depicted in Figure 1 (`paper.tex:209`, `(P != NP)`): there exists
an instance encoding under which `P` does not coincide with `NP`. -/
public def PNeNPConjecture : Prop :=
  ∃ (α : Type) (enc : α ↪ List Bool), Cslib.Complexity.P enc ≠ Cslib.Complexity.NP enc

/-- The open conjecture `NP ≠ coNP`: there exists an instance encoding under which `NP` does not
coincide with `coNP`. -/
public def NPNeCoNPConjecture : Prop :=
  ∃ (α : Type) (enc : α ↪ List Bool), Cslib.Complexity.NP enc ≠ Cslib.Complexity.coNP enc

/-- `PNeNPConjecture` holds if and only if `P` and `NP` do not coincide on every encoding. -/
public theorem pNeNPConjecture_iff_not_forall_eq :
    PNeNPConjecture ↔ ¬ ∀ {α : Type} (enc : α ↪ List Bool), PClass enc = NPClass enc := by
  rw [PNeNPConjecture]
  exact ⟨fun ⟨α, enc, hne⟩ hAll => hne (hAll enc),
    fun hNot => by
      by_contra hNone
      apply hNot
      intro α enc
      by_contra hne
      exact hNone ⟨α, enc, hne⟩⟩

/-- `NPNeCoNPConjecture` holds if and only if `NP` and `coNP` do not coincide on every encoding. -/
public theorem npNeCoNPConjecture_iff_not_forall_eq :
    NPNeCoNPConjecture ↔
      ¬ ∀ {α : Type} (enc : α ↪ List Bool), NPClass enc = Cslib.Complexity.coNP enc := by
  rw [NPNeCoNPConjecture]
  exact ⟨fun ⟨α, enc, hne⟩ hAll => hne (hAll enc),
    fun hNot => by
      by_contra hNone
      apply hNot
      intro α enc
      by_contra hne
      exact hNone ⟨α, enc, hne⟩⟩

/-! ### Section 3.1.1: Polynomial-time (`P`) tasks (`SAS`, `EDP`, `SPP`) -/

private theorem equiv_toEmbedding_trans_polyTime {α β γ : Type} {enc : γ ↪ List Bool}
    {encB : β ↪ List Bool} (e : α ≃ β) {f : γ → α}
    (hf : ComputableInPolyTime f enc (e.toEmbedding.trans encB)) :
    ComputableInPolyTime (fun x => e (f x)) enc encB :=
  hf.of_enc_eq fun _ => rfl

private theorem equiv_symm_polyTime {α β γ : Type} {enc : γ ↪ List Bool}
    {encB : β ↪ List Bool} (e : α ≃ β) {g : γ → β}
    (hg : ComputableInPolyTime g enc encB) :
    ComputableInPolyTime (fun x => e.symm (g x)) enc (e.toEmbedding.trans encB) :=
  hg.of_enc_eq fun x => by simp

/-- An instance of **Sorted Array Search (`SAS`, `paper.tex:264-267`)**: an array `array` of
natural numbers and a target value `target` to locate after sorting. -/
@[ext]
public structure SASInstance where
  /-- Input array of natural numbers. -/
  array : List ℕ
  /-- Target value to locate after sorting `array`. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `SASInstance` and its underlying pair `List ℕ × ℕ`. -/
@[expose]
public def sasInstanceEquiv : SASInstance ≃ List ℕ × ℕ where
  toFun x := (x.array, x.target)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Binary encoding of `SASInstance` as a framed list of binary naturals paired with the binary
target value. -/
@[expose]
public def encSAS : SASInstance ↪ List Bool :=
  sasInstanceEquiv.toEmbedding.trans (encPair (encList encNat) encNat)

/-- Reading `SASInstance.array` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_sasArray {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → SASInstance} (hf : ComputableInPolyTime f enc encSAS) :
    ComputableInPolyTime (fun x => (f x).array) enc (encList encNat) :=
  fst' (equiv_toEmbedding_trans_polyTime sasInstanceEquiv hf)

/-- Reading `SASInstance.target` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_sasTarget {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → SASInstance} (hf : ComputableInPolyTime f enc encSAS) :
    ComputableInPolyTime (fun x => (f x).target) enc encNat :=
  snd' (equiv_toEmbedding_trans_polyTime sasInstanceEquiv hf)

/-- Constructing `SASInstance` from polynomial-time components is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_sasMk {γ : Type} {enc : γ ↪ List Bool}
    {arr : γ → List ℕ} {tgt : γ → ℕ}
    (harr : ComputableInPolyTime arr enc (encList encNat))
    (htgt : ComputableInPolyTime tgt enc encNat) :
    ComputableInPolyTime (fun x => SASInstance.mk (arr x) (tgt x)) enc encSAS :=
  equiv_symm_polyTime sasInstanceEquiv (harr.prod htgt)

/-- The nondecreasingly sorted array of an `SASInstance` (`paper.tex:265`). -/
@[expose]
public def sasSortedArray (x : SASInstance) : List ℕ :=
  x.array.insertionSort (· ≤ ·)

/-- Exact solver for **Sorted Array Search (`SAS`, `paper.tex:265-267`)**: returns `some i` for the
first position `i` in `sasSortedArray x` equal to `x.target`, or `none` if `x.target` does not
appear. -/
@[expose]
public def sasSearch (x : SASInstance) : Option ℕ :=
  let s := sasSortedArray x
  let idx := s.idxOf x.target
  if idx < s.length then some idx else none

/-- Binary-search lower-bound index on a pre-sorted array `arr` (`paper.tex:265, 343`): the first
index `i ≤ arr.length` whose entry is not strictly below `target`, via
`Cslib.Algorithms.Lean.lowerBound`. -/
@[expose]
public def sasBinarySearchIndex (arr : List ℕ) (target : ℕ) : ℕ :=
  Cslib.Algorithms.Lean.lowerBound (fun i => decide (arr.getD i 0 < target)) 0 arr.length

/-- Comparison-query oracle for binary search on `arr` against `target` (`paper.tex:265, 630`). -/
@[expose]
public def sasBinarySearchOracle (arr : List ℕ) (target : ℕ) :
    {ι : Type} → Cslib.Query.ProbeQuery ι → ι :=
  Cslib.Query.ProbeQuery.oracleOf fun i => decide (arr.getD i 0 < target)

/-- Decision version of **Sorted Array Search (`SAS`, `paper.tex:267`)**: instances for which there
exists an index `i` in the sorted array satisfying `(sasSortedArray x)[i] = x.target`. -/
public def SASDecision : Set SASInstance :=
  {x | ∃ (i : ℕ) (hi : i < (sasSortedArray x).length), (sasSortedArray x)[i]'hi = x.target}

/-- When `x.target` occurs in `sasSortedArray x`, `sasSearch x` returns `some` of its first
index. -/
public theorem sasSearch_eq_some_of_lt {x : SASInstance}
    (hlt : (sasSortedArray x).idxOf x.target < (sasSortedArray x).length) :
    sasSearch x = some ((sasSortedArray x).idxOf x.target) := by
  simp [sasSearch, hlt]

/-- When `(sasSortedArray x).length ≤ (sasSortedArray x).idxOf x.target`, `sasSearch x = none`. -/
public theorem sasSearch_eq_none_of_le {x : SASInstance}
    (hle : (sasSortedArray x).length ≤ (sasSortedArray x).idxOf x.target) :
    sasSearch x = none := by
  have hNotLt : ¬ (sasSortedArray x).idxOf x.target < (sasSortedArray x).length :=
    Nat.not_lt.mpr hle
  simp [sasSearch, hNotLt]

/-- `x ∈ SASDecision` if and only if `(sasSearch x).isSome = true`. -/
public theorem mem_SASDecision_iff_isSome (x : SASInstance) :
    x ∈ SASDecision ↔ (sasSearch x).isSome = true := by
  simp only [SASDecision, Set.mem_ofPred_eq, sasSearch]
  split_ifs with hlt
  · simp only [Option.isSome_some, iff_true]
    exact ⟨_, hlt, List.getElem_idxOf hlt⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, iff_false, not_exists]
    intro i hi hEq
    exact hlt (List.idxOf_lt_length_iff.mpr (hEq ▸ List.getElem_mem hi))

/-- An instance of the **Edit Distance Problem (`EDP`, `paper.tex:269-273`)**: two strings over an
encoded alphabet `ℕ`. -/
@[ext]
public structure EDPInstance where
  /-- Source string `A`. -/
  stringA : List ℕ
  /-- Target string `B`. -/
  stringB : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `EDPInstance` and `List ℕ × List ℕ`. -/
@[expose]
public def edpInstanceEquiv : EDPInstance ≃ List ℕ × List ℕ where
  toFun x := (x.stringA, x.stringB)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Binary encoding of `EDPInstance`. -/
@[expose]
public def encEDP : EDPInstance ↪ List Bool :=
  edpInstanceEquiv.toEmbedding.trans (encPair (encList encNat) (encList encNat))

/-- Reading `EDPInstance.stringA` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_edpStringA {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → EDPInstance} (hf : ComputableInPolyTime f enc encEDP) :
    ComputableInPolyTime (fun x => (f x).stringA) enc (encList encNat) :=
  fst' (equiv_toEmbedding_trans_polyTime edpInstanceEquiv hf)

/-- Reading `EDPInstance.stringB` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_edpStringB {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → EDPInstance} (hf : ComputableInPolyTime f enc encEDP) :
    ComputableInPolyTime (fun x => (f x).stringB) enc (encList encNat) :=
  snd' (equiv_toEmbedding_trans_polyTime edpInstanceEquiv hf)

/-- Constructing `EDPInstance` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_edpMk {γ : Type} {enc : γ ↪ List Bool}
    {a b : γ → List ℕ}
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc (encList encNat)) :
    ComputableInPolyTime (fun x => EDPInstance.mk (a x) (b x)) enc encEDP :=
  equiv_symm_polyTime edpInstanceEquiv (ha.prod hb)

/-- Threshold decision instance for the **Edit Distance Problem (`EDP`, `paper.tex:270`)**: a pair
of strings together with an operation budget `bound`. -/
@[ext]
public structure EDPDecisionInstance where
  /-- Underlying pair of strings `(A, B)`. -/
  edp : EDPInstance
  /-- Maximum allowed number of edit operations `d`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `EDPDecisionInstance` and `EDPInstance × ℕ`. -/
@[expose]
public def edpDecisionEquiv : EDPDecisionInstance ≃ EDPInstance × ℕ where
  toFun x := (x.edp, x.bound)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Binary encoding of `EDPDecisionInstance`. -/
@[expose]
public def encEDPDecision : EDPDecisionInstance ↪ List Bool :=
  edpDecisionEquiv.toEmbedding.trans (encPair encEDP encNat)

/-- Reading `EDPDecisionInstance.edp` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_edpDecisionEdp {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → EDPDecisionInstance} (hf : ComputableInPolyTime f enc encEDPDecision) :
    ComputableInPolyTime (fun x => (f x).edp) enc encEDP :=
  fst' (equiv_toEmbedding_trans_polyTime edpDecisionEquiv hf)

/-- Reading `EDPDecisionInstance.bound` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_edpDecisionBound {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → EDPDecisionInstance} (hf : ComputableInPolyTime f enc encEDPDecision) :
    ComputableInPolyTime (fun x => (f x).bound) enc encNat :=
  snd' (equiv_toEmbedding_trans_polyTime edpDecisionEquiv hf)

/-- Unit-cost Levenshtein edit distance (`paper.tex:270`): minimum number of single-character
insertions, deletions, and substitutions converting `A` into `B`, recalling
`Cslib.Algorithms.Lean.EditDistance.editDist` under `Costs.unit`. -/
@[expose]
public def edpDistance {α : Type*} [DecidableEq α] (A B : List α) : ℕ :=
  Cslib.Algorithms.Lean.EditDistance.editDist Cslib.Algorithms.Lean.EditDistance.Costs.unit A B

/-- Decision version of the **Edit Distance Problem (`EDP`, `paper.tex:270`)**: instances
`(A, B, d)` such that `A` transforms into `B` using at most `d` single-character edits. -/
public def EDPDecision : Set EDPDecisionInstance :=
  {x | edpDistance x.edp.stringA x.edp.stringB ≤ x.bound}

/-- `p.stringA.length` is at most the encoded length of `p : EDPInstance`. -/
public theorem length_stringA_le_encEDP (p : EDPInstance) :
    p.stringA.length ≤ (encEDP p).length := by
  have h1 := length_le_length_encList encNat p.stringA
  have hEq : encEDP p = encPair (encList encNat) (encList encNat) (p.stringA, p.stringB) := rfl
  have h2 : (encList encNat p.stringA).length ≤ (encEDP p).length := by
    rw [hEq]; simp only [length_encPair]; omega
  exact h1.trans h2

/-- `p.stringB.length` is at most the encoded length of `p : EDPInstance`. -/
public theorem length_stringB_le_encEDP (p : EDPInstance) :
    p.stringB.length ≤ (encEDP p).length := by
  have h1 := length_le_length_encList encNat p.stringB
  have hEq : encEDP p = encPair (encList encNat) (encList encNat) (p.stringA, p.stringB) := rfl
  have h2 : (encList encNat p.stringB).length ≤ (encEDP p).length := by
    rw [hEq]; simp only [length_encPair]; omega
  exact h1.trans h2

/-- Membership characterization for `EDPDecision`. -/
@[simp]
public theorem mem_EDPDecision (x : EDPDecisionInstance) :
    x ∈ EDPDecision ↔ edpDistance x.edp.stringA x.edp.stringB ≤ x.bound :=
  Iff.rfl

/-- A directed non-negative weighted edge `(src, dst, weight)` for the **Shortest Path Problem
(`SPP`, `paper.tex:275-277`)**. -/
@[ext]
public structure WeightedEdge where
  /-- Tail vertex `u`. -/
  src : ℕ
  /-- Head vertex `v`. -/
  dst : ℕ
  /-- Non-negative edge weight `w(u, v)`. -/
  weight : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `WeightedEdge` and `(ℕ × ℕ) × ℕ`. -/
@[expose]
public def weightedEdgeEquiv : WeightedEdge ≃ (ℕ × ℕ) × ℕ where
  toFun e := ((e.src, e.dst), e.weight)
  invFun t := ⟨t.1.1, t.1.2, t.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Binary encoding of `WeightedEdge`. -/
@[expose]
public def encWeightedEdge : WeightedEdge ↪ List Bool :=
  weightedEdgeEquiv.toEmbedding.trans (encPair (encPair encNat encNat) encNat)

/-- Reading `WeightedEdge.src` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_weightedEdgeSrc {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → WeightedEdge} (hf : ComputableInPolyTime f enc encWeightedEdge) :
    ComputableInPolyTime (fun x => (f x).src) enc encNat :=
  fst' (fst' (equiv_toEmbedding_trans_polyTime weightedEdgeEquiv hf))

/-- Reading `WeightedEdge.dst` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_weightedEdgeDst {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → WeightedEdge} (hf : ComputableInPolyTime f enc encWeightedEdge) :
    ComputableInPolyTime (fun x => (f x).dst) enc encNat :=
  snd' (fst' (equiv_toEmbedding_trans_polyTime weightedEdgeEquiv hf))

/-- Reading `WeightedEdge.weight` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_weightedEdgeWeight {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → WeightedEdge} (hf : ComputableInPolyTime f enc encWeightedEdge) :
    ComputableInPolyTime (fun x => (f x).weight) enc encNat :=
  snd' (equiv_toEmbedding_trans_polyTime weightedEdgeEquiv hf)

/-- An instance of the non-negative weighted **Shortest Path Problem (`SPP`, `paper.tex:275-277`)**:
declared vertices `vertices`, weighted edges `edges`, start vertex `source`, and destination vertex
`target`. -/
@[ext]
public structure SPPInstance where
  /-- Declared vertices `V` of the graph. -/
  vertices : List ℕ
  /-- Non-negative weighted directed edges `E`. -/
  edges : List WeightedEdge
  /-- Source vertex `u`. -/
  source : ℕ
  /-- Target vertex `v`. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `SPPInstance` and `((List ℕ × List WeightedEdge) × ℕ) × ℕ`. -/
@[expose]
public def sppInstanceEquiv : SPPInstance ≃ ((List ℕ × List WeightedEdge) × ℕ) × ℕ where
  toFun G := (((G.vertices, G.edges), G.source), G.target)
  invFun t := ⟨t.1.1.1, t.1.1.2, t.1.2, t.2⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl

/-- Binary encoding of `SPPInstance`. -/
@[expose]
public def encSPP : SPPInstance ↪ List Bool :=
  sppInstanceEquiv.toEmbedding.trans
    (encPair (encPair (encPair (encList encNat) (encList encWeightedEdge)) encNat) encNat)

/-- Reading `SPPInstance.vertices` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_sppVertices {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → SPPInstance} (hf : ComputableInPolyTime f enc encSPP) :
    ComputableInPolyTime (fun x => (f x).vertices) enc (encList encNat) :=
  fst' (fst' (fst' (equiv_toEmbedding_trans_polyTime sppInstanceEquiv hf)))

/-- Reading `SPPInstance.edges` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_sppEdges {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → SPPInstance} (hf : ComputableInPolyTime f enc encSPP) :
    ComputableInPolyTime (fun x => (f x).edges) enc (encList encWeightedEdge) :=
  snd' (fst' (fst' (equiv_toEmbedding_trans_polyTime sppInstanceEquiv hf)))

/-- Reading `SPPInstance.source` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_sppSource {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → SPPInstance} (hf : ComputableInPolyTime f enc encSPP) :
    ComputableInPolyTime (fun x => (f x).source) enc encNat :=
  snd' (fst' (equiv_toEmbedding_trans_polyTime sppInstanceEquiv hf))

/-- Reading `SPPInstance.target` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_sppTarget {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → SPPInstance} (hf : ComputableInPolyTime f enc encSPP) :
    ComputableInPolyTime (fun x => (f x).target) enc encNat :=
  snd' (equiv_toEmbedding_trans_polyTime sppInstanceEquiv hf)

/-- Decision instance for the **Shortest Path Problem (`SPP`, `paper.tex:276`)**: an `SPPInstance`
together with a total-weight budget `bound`. -/
@[ext]
public structure SPPDecisionInstance where
  /-- Underlying shortest-path instance. -/
  spp : SPPInstance
  /-- Maximum allowed path weight. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `SPPDecisionInstance` and `SPPInstance × ℕ`. -/
@[expose]
public def sppDecisionEquiv : SPPDecisionInstance ≃ SPPInstance × ℕ where
  toFun x := (x.spp, x.bound)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Binary encoding of `SPPDecisionInstance`. -/
@[expose]
public def encSPPDecision : SPPDecisionInstance ↪ List Bool :=
  sppDecisionEquiv.toEmbedding.trans (encPair encSPP encNat)

/-- Reading `SPPDecisionInstance.spp` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_sppDecisionSpp {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → SPPDecisionInstance} (hf : ComputableInPolyTime f enc encSPPDecision) :
    ComputableInPolyTime (fun x => (f x).spp) enc encSPP :=
  fst' (equiv_toEmbedding_trans_polyTime sppDecisionEquiv hf)

/-- Reading `SPPDecisionInstance.bound` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_sppDecisionBound {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → SPPDecisionInstance} (hf : ComputableInPolyTime f enc encSPPDecision) :
    ComputableInPolyTime (fun x => (f x).bound) enc encNat :=
  snd' (equiv_toEmbedding_trans_polyTime sppDecisionEquiv hf)

/-- An edge chain `es : List WeightedEdge` forms a valid directed walk from `u` to `v` inside the
declared vertices and edges of `G` (`paper.tex:276`). -/
public inductive IsSPPWalk (G : SPPInstance) : ℕ → ℕ → List WeightedEdge → Prop
  | nil {u : ℕ} (hu : u ∈ G.vertices) : IsSPPWalk G u u []
  | cons {u w v : ℕ} {e : WeightedEdge} {es : List WeightedEdge}
      (he : e ∈ G.edges) (hu : u ∈ G.vertices) (hsrc : e.src = u) (hdst : e.dst = w)
      (hrest : IsSPPWalk G w v es) : IsSPPWalk G u v (e :: es)

/-- Total weight `∑_{i=1}^{k-1} w(v_i, v_{i+1})` of a sequence of edges (`paper.tex:276`). -/
@[expose]
public def sppEdgeListWeight (es : List WeightedEdge) : ℕ :=
  (es.map WeightedEdge.weight).sum

/-- Exact shortest-path distance in `ℕ∞` from `G.source` to `G.target` (`paper.tex:276`): infimum
of `sppEdgeListWeight es` over all valid walks `es` from `G.source` to `G.target`, or `⊤` when no
such walk exists. -/
public noncomputable def sppDist (G : SPPInstance) : ℕ∞ :=
  ⨅ (es : {es : List WeightedEdge // IsSPPWalk G G.source G.target es}),
    (sppEdgeListWeight es.1 : ℕ∞)

/-- Lower-bound characterization of `sppDist`: `d ≤ sppDist G` iff `d` is bounded above by the
weight of every valid walk from `G.source` to `G.target`. -/
public theorem le_sppDist_iff (G : SPPInstance) (d : ℕ∞) :
    d ≤ sppDist G ↔
      ∀ es : List WeightedEdge, IsSPPWalk G G.source G.target es →
        d ≤ (sppEdgeListWeight es : ℕ∞) := by
  simp [sppDist]

/-- Any valid walk `es` from `G.source` to `G.target` upper-bounds `sppDist G`. -/
public theorem sppDist_le_of_walk {G : SPPInstance} {es : List WeightedEdge}
    (hw : IsSPPWalk G G.source G.target es) :
    sppDist G ≤ (sppEdgeListWeight es : ℕ∞) :=
  iInf_le_of_le ⟨es, hw⟩ le_rfl

/-- When no valid walk exists from `G.source` to `G.target`, `sppDist G = ⊤`. -/
public theorem sppDist_eq_top_of_no_walk {G : SPPInstance}
    (h : ∀ es : List WeightedEdge, ¬ IsSPPWalk G G.source G.target es) :
    sppDist G = ⊤ := by
  rw [sppDist, iInf_eq_top]
  rintro ⟨es, hw⟩
  exact (h es hw).elim

/-- Decision version of the **Shortest Path Problem (`SPP`, `paper.tex:276`)**: instances where
some valid path from `source` to `target` has total weight at most `bound`. -/
public def SPPDecision : Set SPPDecisionInstance :=
  {x | sppDist x.spp ≤ (x.bound : ℕ∞)}

/-- Empty edge list has zero `sppEdgeListWeight`. -/
@[simp]
public theorem sppEdgeListWeight_nil : sppEdgeListWeight [] = 0 := rfl

/-- Prepending an edge adds `e.weight` to `sppEdgeListWeight`. -/
@[simp]
public theorem sppEdgeListWeight_cons (e : WeightedEdge) (es : List WeightedEdge) :
    sppEdgeListWeight (e :: es) = e.weight + sppEdgeListWeight es := by
  simp [sppEdgeListWeight]

/-- `sppEdgeListWeight` distributes over list concatenation. -/
@[simp]
public theorem sppEdgeListWeight_append (es₁ es₂ : List WeightedEdge) :
    sppEdgeListWeight (es₁ ++ es₂) = sppEdgeListWeight es₁ + sppEdgeListWeight es₂ := by
  simp [sppEdgeListWeight, List.map_append, List.sum_append]

/-- Binary size of any edge weight in `G.edges` is bounded by `(encSPP G).length`. -/
public theorem size_weight_le_encSPP {G : SPPInstance} {e : WeightedEdge} (he : e ∈ G.edges) :
    e.weight.size ≤ (encSPP G).length := by
  have hEqE : encWeightedEdge e =
      encPair (encPair encNat encNat) encNat ((e.src, e.dst), e.weight) := rfl
  have h1 : (encNat e.weight).length ≤ (encWeightedEdge e).length := by
    rw [hEqE]; simp only [length_encPair]; omega
  have h2 := length_le_encList_of_mem encWeightedEdge he
  have hEqG : encSPP G =
      encPair (encPair (encPair (encList encNat) (encList encWeightedEdge)) encNat) encNat
        (((G.vertices, G.edges), G.source), G.target) := rfl
  have h3 : (encList encWeightedEdge G.edges).length ≤ (encSPP G).length := by
    rw [hEqG]; simp only [length_encPair]; omega
  simpa [encNat_apply, Nat.size_eq_bits_len] using h1.trans (h2.trans h3)

/-- Number of declared vertices in `G` is bounded by `(encSPP G).length`. -/
public theorem length_vertices_le_encSPP (G : SPPInstance) :
    G.vertices.length ≤ (encSPP G).length := by
  have h1 := length_le_length_encList encNat G.vertices
  have hEqG : encSPP G =
      encPair (encPair (encPair (encList encNat) (encList encWeightedEdge)) encNat) encNat
        (((G.vertices, G.edges), G.source), G.target) := rfl
  have h2 : (encList encNat G.vertices).length ≤ (encSPP G).length := by
    rw [hEqG]; simp only [length_encPair]; omega
  exact h1.trans h2

/-- Membership characterization for `SPPDecision`. -/
@[simp]
public theorem mem_SPPDecision (x : SPPDecisionInstance) :
    x ∈ SPPDecision ↔ sppDist x.spp ≤ (x.bound : ℕ∞) :=
  Iff.rfl

/-! ### Section 3.1.2: `NP-complete` tasks (`TSP-D`, `GCP-D`, `KSP`) -/

/-- Instance of **Traveling Salesman Decision (`TSP-D`, `paper.tex:292-294`)**, recalling
`Cslib.Complexity.TSPInstance`. -/
public abbrev TSPDInstance : Type := Cslib.Complexity.TSPInstance

/-- Binary encoding of `TSPDInstance`, recalling `Cslib.Complexity.encTSP`. -/
public abbrev encTSPD : TSPDInstance ↪ List Bool := Cslib.Complexity.encTSP

/-- **Traveling Salesman Problem (Decision Version, `TSP-D`, `paper.tex:293`)**: existence of a
permutation tour of all cities with total closed-tour distance `≤ D`, recalling
`Cslib.Complexity.TSP`. -/
public abbrev TSPDecision : Set TSPDInstance := Cslib.Complexity.TSP

/-- Uniform instance `(G, k)` of **Graph Coloring Decision (`GCP-D`, `paper.tex:295-297`)**: an
undirected graph `graph` together with a palette size `k` given in the input. -/
@[ext]
public structure GCPDInstance where
  /-- Input undirected graph `G = (V, E)`. -/
  graph : Cslib.Complexity.Graph
  /-- Number of available colors `k`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `GCPDInstance` and `Cslib.Complexity.Graph × ℕ`. -/
@[expose]
public def gcpdInstanceEquiv : GCPDInstance ≃ Cslib.Complexity.Graph × ℕ where
  toFun x := (x.graph, x.k)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Binary encoding of `GCPDInstance` (`encGraph` paired with binary `encNat`). -/
@[expose]
public def encGCPD : GCPDInstance ↪ List Bool :=
  gcpdInstanceEquiv.toEmbedding.trans (encPair Cslib.Complexity.encGraph encNat)

/-- Reading `GCPDInstance.graph` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_gcpdGraph {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → GCPDInstance} (hf : ComputableInPolyTime f enc encGCPD) :
    ComputableInPolyTime (fun x => (f x).graph) enc Cslib.Complexity.encGraph :=
  fst' (equiv_toEmbedding_trans_polyTime gcpdInstanceEquiv hf)

/-- Reading `GCPDInstance.k` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_gcpdK {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → GCPDInstance} (hf : ComputableInPolyTime f enc encGCPD) :
    ComputableInPolyTime (fun x => (f x).k) enc encNat :=
  snd' (equiv_toEmbedding_trans_polyTime gcpdInstanceEquiv hf)

/-- Constructing `GCPDInstance` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_gcpdMk {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → Cslib.Complexity.Graph} {k : γ → ℕ}
    (hg : ComputableInPolyTime g enc Cslib.Complexity.encGraph)
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => GCPDInstance.mk (g x) (k x)) enc encGCPD :=
  equiv_symm_polyTime gcpdInstanceEquiv (hg.prod hk)

/-- **Graph Coloring Problem (Decision Version, `GCP-D`, `paper.tex:296`)**: pairs `(G, k)`
admitting a coloring `c : V → {0, …, k - 1}` giving adjacent declared vertices distinct colors. -/
@[expose]
public def GCPDecision : Set GCPDInstance :=
  {x | x.graph ∈ Cslib.Complexity.KColoring x.k}

/-- Number of declared vertices in `x.graph` is bounded by `(encGCPD x).length`. -/
public theorem length_vertices_le_encGCPD (x : GCPDInstance) :
    x.graph.vertices.length ≤ (encGCPD x).length := by
  have h1 := x.graph.length_vertices_le_encGraph
  have hEq : encGCPD x = encPair Cslib.Complexity.encGraph encNat (x.graph, x.k) := rfl
  have h2 : (Cslib.Complexity.encGraph x.graph).length ≤ (encGCPD x).length := by
    rw [hEq]; simp only [length_encPair]; omega
  exact h1.trans h2

/-- Membership characterization for `GCPDecision`. -/
@[simp]
public theorem mem_GCPDecision (x : GCPDInstance) :
    x ∈ GCPDecision ↔ x.graph ∈ Cslib.Complexity.KColoring x.k :=
  Iff.rfl

/-- Decision instance of **0-1 Knapsack (`KSP`, `paper.tex:298-300`)**, recalling
`Cslib.Complexity.KnapsackInstance`. -/
public abbrev KSPDecisionInstance : Type := Cslib.Complexity.KnapsackInstance

/-- Binary encoding of `KSPDecisionInstance`, recalling `Cslib.Complexity.encKnapsack`. -/
public abbrev encKSPDecision : KSPDecisionInstance ↪ List Bool := Cslib.Complexity.encKnapsack

/-- Decision version of **0-1 Knapsack (`KSP`, `paper.tex:299`)**, recalling
`Cslib.Complexity.Knapsack`. -/
public abbrev KSPDecision : Set KSPDecisionInstance := Cslib.Complexity.Knapsack

/-- Optimization instance of **0-1 Knapsack (`KSP`, `paper.tex:299`)**: items with weights `w_i`
and values `v_i`, together with a knapsack weight capacity `capacity`. -/
@[ext]
public structure KSPOptInstance where
  /-- Available items with weights and values. -/
  items : List Cslib.Complexity.Knapsack.Item
  /-- Maximum total weight capacity `W`. -/
  capacity : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `KSPOptInstance` and `List Cslib.Complexity.Knapsack.Item × ℕ`. -/
@[expose]
public def kspOptEquiv : KSPOptInstance ≃ List Cslib.Complexity.Knapsack.Item × ℕ where
  toFun x := (x.items, x.capacity)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Binary encoding of `KSPOptInstance`. -/
@[expose]
public def encKSPOpt : KSPOptInstance ↪ List Bool :=
  kspOptEquiv.toEmbedding.trans (encPair (encList Cslib.Complexity.Knapsack.encItem) encNat)

/-- Reading `KSPOptInstance.items` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_kspOptItems {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → KSPOptInstance} (hf : ComputableInPolyTime f enc encKSPOpt) :
    ComputableInPolyTime (fun x => (f x).items) enc
      (encList Cslib.Complexity.Knapsack.encItem) :=
  fst' (equiv_toEmbedding_trans_polyTime kspOptEquiv hf)

/-- Reading `KSPOptInstance.capacity` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_kspOptCapacity {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → KSPOptInstance} (hf : ComputableInPolyTime f enc encKSPOpt) :
    ComputableInPolyTime (fun x => (f x).capacity) enc encNat :=
  snd' (equiv_toEmbedding_trans_polyTime kspOptEquiv hf)

/-- Constructing `KSPOptInstance` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_kspOptMk {γ : Type} {enc : γ ↪ List Bool}
    {it : γ → List Cslib.Complexity.Knapsack.Item} {cap : γ → ℕ}
    (hit : ComputableInPolyTime it enc (encList Cslib.Complexity.Knapsack.encItem))
    (hcap : ComputableInPolyTime cap enc encNat) :
    ComputableInPolyTime (fun x => KSPOptInstance.mk (it x) (cap x)) enc encKSPOpt :=
  equiv_symm_polyTime kspOptEquiv (hit.prod hcap)

/-- Optimal total value `max { ∑_{i ∈ s} v_i | s <+ items, ∑_{i ∈ s} w_i ≤ W }` for the
0-1 Knapsack optimization problem (`paper.tex:299`), computed via
`Cslib.Algorithms.Lean.Knapsack.profitDP`. -/
@[expose]
public def kspOptValue (x : KSPOptInstance) : ℕ :=
  ((Cslib.Algorithms.Lean.Knapsack.profitDP
      Cslib.Complexity.Knapsack.Item.weight
      Cslib.Complexity.Knapsack.Item.value
      x.capacity x.items).map Cslib.Complexity.Knapsack.Item.value).sum

/-! ### Section 3.1.3: `NP-hard` tasks (`TSP-O`, `GCP-O`, `MSP`) -/

/-- Instance of **Traveling Salesman Optimization (`TSP-O`, `paper.tex:312-314`)**: a distance
matrix `dist` on `n = dist.length` cities. -/
@[ext]
public structure TSPOptInstance where
  /-- Matrix of pairwise non-negative city distances. -/
  dist : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `TSPOptInstance` and `List (List ℕ)`. -/
@[expose]
public def tspOptEquiv : TSPOptInstance ≃ List (List ℕ) where
  toFun x := x.dist
  invFun d := ⟨d⟩
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Binary encoding of `TSPOptInstance`. -/
@[expose]
public def encTSPOpt : TSPOptInstance ↪ List Bool :=
  tspOptEquiv.toEmbedding.trans (encList (encList encNat))

/-- Reading `TSPOptInstance.dist` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_tspOptDist {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → TSPOptInstance} (hf : ComputableInPolyTime f enc encTSPOpt) :
    ComputableInPolyTime (fun x => (f x).dist) enc (encList (encList encNat)) :=
  equiv_toEmbedding_trans_polyTime tspOptEquiv hf

/-- Constructing `TSPOptInstance` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_tspOptMk {γ : Type} {enc : γ ↪ List Bool}
    {d : γ → List (List ℕ)} (hd : ComputableInPolyTime d enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x => TSPOptInstance.mk (d x)) enc encTSPOpt :=
  equiv_symm_polyTime tspOptEquiv hd

/-- `p` is a valid Hamiltonian tour permutation of the cities `{0, …, n - 1}` (`paper.tex:313`). -/
@[expose]
public def IsTSPTour (n : ℕ) (p : List ℕ) : Prop :=
  p.Perm (List.range n)

/-- `p` is an optimal (minimum-cost) TSP tour for `x` (`paper.tex:313`). -/
@[expose]
public def IsOptimalTSPTour (x : TSPOptInstance) (p : List ℕ) : Prop :=
  IsTSPTour x.dist.length p ∧
    ∀ q : List ℕ, IsTSPTour x.dist.length q →
      Cslib.Complexity.TSP.tourLength x.dist p ≤ Cslib.Complexity.TSP.tourLength x.dist q

/-- Minimum closed-tour cost `min_P f(P)` for `TSPOptInstance` (`paper.tex:313`). -/
@[expose]
public noncomputable def tspOptCost (x : TSPOptInstance) : ℕ :=
  sInf {c : ℕ | ∃ p : List ℕ, IsTSPTour x.dist.length p ∧
    Cslib.Complexity.TSP.tourLength x.dist p = c}

/-- Literal unconstrained proper vertex coloring predicate from `paper.tex:316`: a coloring
`c : ℕ → ℕ` assigns distinct colors to adjacent declared vertices, without bounding or minimizing
the number of colors used. -/
@[expose]
public def IsProperVertexColoring (G : Cslib.Complexity.Graph) (c : ℕ → ℕ) : Prop :=
  ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → c u ≠ c v

/-- Number of distinct colors assigned to the declared vertices of `G` by `c`. -/
@[expose]
public def coloringPaletteSize (G : Cslib.Complexity.Graph) (c : ℕ → ℕ) : ℕ :=
  (G.vertices.map c).toFinset.card

/-- When `G` has no declared vertices, `coloringPaletteSize G c = 0`. -/
public theorem coloringPaletteSize_of_vertices_nil {G : Cslib.Complexity.Graph}
    (h : G.vertices = []) (c : ℕ → ℕ) :
    coloringPaletteSize G c = 0 := by
  simp [coloringPaletteSize, h]

/-- Repaired **Graph Coloring Optimization (`GCP-O`, `paper.tex:315-316`)**: `c` is a proper
coloring of `G` that minimizes `coloringPaletteSize G c` over all proper colorings of `G`. -/
@[expose]
public def IsOptimalGraphColoring (G : Cslib.Complexity.Graph) (c : ℕ → ℕ) : Prop :=
  IsProperVertexColoring G c ∧
    ∀ c' : ℕ → ℕ, IsProperVertexColoring G c' →
      coloringPaletteSize G c ≤ coloringPaletteSize G c'

/-- Chromatic number `χ(G)` on the declared vertices of `G` (`paper.tex:315-316`): the minimum `k`
for which `G ∈ Cslib.Complexity.KColoring k`. -/
@[expose]
public noncomputable def gcpChromaticNumber (G : Cslib.Complexity.Graph) : ℕ :=
  sInf {k : ℕ | G ∈ Cslib.Complexity.KColoring k}

/-- Instance of the literal unconstrained **Meeting Scheduling Problem (`MSP`, `paper.tex:319`)**:
available time slots `T` (`slots`) and per-participant availability subsets `S_1, …, S_n ⊆ T`
(`availabilities`). -/
@[ext]
public structure MSPInstance where
  /-- Available time slots `T = {t_1, …, t_m}`. -/
  slots : List ℕ
  /-- Per-participant availability lists `S_1, …, S_n`. -/
  availabilities : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `MSPInstance` and `List ℕ × List (List ℕ)`. -/
@[expose]
public def mspInstanceEquiv : MSPInstance ≃ List ℕ × List (List ℕ) where
  toFun x := (x.slots, x.availabilities)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Binary encoding of `MSPInstance`. -/
@[expose]
public def encMSP : MSPInstance ↪ List Bool :=
  mspInstanceEquiv.toEmbedding.trans (encPair (encList encNat) (encList (encList encNat)))

/-- Reading `MSPInstance.slots` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspSlots {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MSPInstance} (hf : ComputableInPolyTime f enc encMSP) :
    ComputableInPolyTime (fun x => (f x).slots) enc (encList encNat) :=
  fst' (equiv_toEmbedding_trans_polyTime mspInstanceEquiv hf)

/-- Reading `MSPInstance.availabilities` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspAvailabilities {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MSPInstance} (hf : ComputableInPolyTime f enc encMSP) :
    ComputableInPolyTime (fun x => (f x).availabilities) enc (encList (encList encNat)) :=
  snd' (equiv_toEmbedding_trans_polyTime mspInstanceEquiv hf)

/-- Constructing `MSPInstance` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspMk {γ : Type} {enc : γ ↪ List Bool}
    {sl : γ → List ℕ} {av : γ → List (List ℕ)}
    (hsl : ComputableInPolyTime sl enc (encList encNat))
    (hav : ComputableInPolyTime av enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x => MSPInstance.mk (sl x) (av x)) enc encMSP :=
  equiv_symm_polyTime mspInstanceEquiv (hsl.prod hav)

/-- Number of participants `|{a_i ∈ A | (S_i ∩ T) ∩ S ≠ ∅}|` able to attend at least one selected
time slot in `S ⊆ T` (`paper.tex:319`). -/
@[expose]
public def mspAttendingCount (x : MSPInstance) (S : List ℕ) : ℕ :=
  x.availabilities.countP fun Si => Si.any fun t => decide (t ∈ x.slots) && decide (t ∈ S)

/-- Repaired **Budgeted Meeting Scheduling / Maximum Coverage (`MSP`, `paper.tex:319`)**: an
`MSPInstance` together with a slot budget `maxSlots` bounding `|S| ≤ maxSlots`. -/
@[ext]
public structure MSPBudgetedInstance where
  /-- Underlying availability system `(T, (S_i)_{i=1}^n)`. -/
  msp : MSPInstance
  /-- Maximum number `k` of scheduled time slots (`|S| ≤ k`). -/
  maxSlots : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `MSPBudgetedInstance` and `MSPInstance × ℕ`. -/
@[expose]
public def mspBudgetedEquiv : MSPBudgetedInstance ≃ MSPInstance × ℕ where
  toFun x := (x.msp, x.maxSlots)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Binary encoding of `MSPBudgetedInstance`. -/
@[expose]
public def encMSPBudgeted : MSPBudgetedInstance ↪ List Bool :=
  mspBudgetedEquiv.toEmbedding.trans (encPair encMSP encNat)

/-- Reading `MSPBudgetedInstance.msp` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspBudgetedMsp {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MSPBudgetedInstance} (hf : ComputableInPolyTime f enc encMSPBudgeted) :
    ComputableInPolyTime (fun x => (f x).msp) enc encMSP :=
  fst' (equiv_toEmbedding_trans_polyTime mspBudgetedEquiv hf)

/-- Reading `MSPBudgetedInstance.maxSlots` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspBudgetedMaxSlots {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MSPBudgetedInstance} (hf : ComputableInPolyTime f enc encMSPBudgeted) :
    ComputableInPolyTime (fun x => (f x).maxSlots) enc encNat :=
  snd' (equiv_toEmbedding_trans_polyTime mspBudgetedEquiv hf)

/-- Constructing `MSPBudgetedInstance` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspBudgetedMk {γ : Type} {enc : γ ↪ List Bool}
    {m : γ → MSPInstance} {k : γ → ℕ}
    (hm : ComputableInPolyTime m enc encMSP)
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => MSPBudgetedInstance.mk (m x) (k x)) enc encMSPBudgeted :=
  equiv_symm_polyTime mspBudgetedEquiv (hm.prod hk)

/-- Optimal attendance `max { mspAttendingCount x.msp S | S ⊆ T, |S| ≤ k }` for Budgeted MSP. -/
@[expose]
public noncomputable def mspBudgetedOpt (x : MSPBudgetedInstance) : ℕ :=
  sSup {r : ℕ | ∃ S : Finset ℕ, (∀ t ∈ S, t ∈ x.msp.slots) ∧ S.card ≤ x.maxSlots ∧
    mspAttendingCount x.msp S.toList = r}

/-- Decision instance `(msp, maxSlots, minAttendees)` for **Budgeted MSP / Maximum Coverage**. -/
@[ext]
public structure MSPBudgetedDecisionInstance where
  /-- Underlying budgeted MSP instance. -/
  budgeted : MSPBudgetedInstance
  /-- Minimum required number of attending participants. -/
  minAttendees : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `MSPBudgetedDecisionInstance` and `MSPBudgetedInstance × ℕ`. -/
@[expose]
public def mspBudgetedDecisionEquiv : MSPBudgetedDecisionInstance ≃ MSPBudgetedInstance × ℕ where
  toFun x := (x.budgeted, x.minAttendees)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Binary encoding of `MSPBudgetedDecisionInstance`. -/
@[expose]
public def encMSPBudgetedDecision : MSPBudgetedDecisionInstance ↪ List Bool :=
  mspBudgetedDecisionEquiv.toEmbedding.trans (encPair encMSPBudgeted encNat)

/-- Reading `MSPBudgetedDecisionInstance.budgeted` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspBudgetedDecisionBudgeted {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MSPBudgetedDecisionInstance}
    (hf : ComputableInPolyTime f enc encMSPBudgetedDecision) :
    ComputableInPolyTime (fun x => (f x).budgeted) enc encMSPBudgeted :=
  fst' (equiv_toEmbedding_trans_polyTime mspBudgetedDecisionEquiv hf)

/-- Reading `MSPBudgetedDecisionInstance.minAttendees` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspBudgetedDecisionMin {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MSPBudgetedDecisionInstance}
    (hf : ComputableInPolyTime f enc encMSPBudgetedDecision) :
    ComputableInPolyTime (fun x => (f x).minAttendees) enc encNat :=
  snd' (equiv_toEmbedding_trans_polyTime mspBudgetedDecisionEquiv hf)

/-- Constructing `MSPBudgetedDecisionInstance` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspBudgetedDecisionMk {γ : Type} {enc : γ ↪ List Bool}
    {b : γ → MSPBudgetedInstance} {r : γ → ℕ}
    (hb : ComputableInPolyTime b enc encMSPBudgeted)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun x => MSPBudgetedDecisionInstance.mk (b x) (r x))
      enc encMSPBudgetedDecision :=
  equiv_symm_polyTime mspBudgetedDecisionEquiv (hb.prod hr)

/-- Decision language for **Budgeted MSP / Maximum Coverage**: instances where at most `maxSlots`
chosen slots from `slots` cover at least `minAttendees` participants. -/
@[expose]
public def MSPBudgetedDecision : Set MSPBudgetedDecisionInstance :=
  {x | ∃ S : Finset ℕ, (∀ t ∈ S, t ∈ x.budgeted.msp.slots) ∧
    S.card ≤ x.budgeted.maxSlots ∧
    x.minAttendees ≤ mspAttendingCount x.budgeted.msp S.toList}

/-- With no declared available slots, `mspAttendingCount` is `0`. -/
@[simp]
public theorem mspAttendingCount_empty_slots (av : List (List ℕ)) (S : List ℕ) :
    mspAttendingCount ⟨[], av⟩ S = 0 := by
  simp [mspAttendingCount]

/-- `mspAttendingCount x S` depends only on membership in `S` (`paper.tex:319`). -/
public theorem mspAttendingCount_congr_mem (x : MSPInstance) {S₁ S₂ : List ℕ}
    (hEq : ∀ t, t ∈ S₁ ↔ t ∈ S₂) :
    mspAttendingCount x S₁ = mspAttendingCount x S₂ := by
  unfold mspAttendingCount
  congr 1; funext Si; congr 1; funext t; simp [hEq t]

/-- Monotonicity of `mspAttendingCount` under slot-set inclusion (`paper.tex:319`). -/
public theorem mspAttendingCount_mono_subset (x : MSPInstance) {S₁ S₂ : List ℕ}
    (hSub : ∀ t ∈ S₁, t ∈ S₂) :
    mspAttendingCount x S₁ ≤ mspAttendingCount x S₂ := by
  unfold mspAttendingCount
  induction x.availabilities with
  | nil => rfl
  | cons Si rest ih =>
    simp only [List.countP_cons]
    have hImp : (Si.any fun t => decide (t ∈ x.slots) && decide (t ∈ S₁)) = true →
        (Si.any fun t => decide (t ∈ x.slots) && decide (t ∈ S₂)) = true := by
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨t, htSi, htSlots, htS₁⟩
      exact ⟨t, htSi, htSlots, hSub t htS₁⟩
    cases h1 : (Si.any fun t => decide (t ∈ x.slots) && decide (t ∈ S₁)) <;>
      cases h2 : (Si.any fun t => decide (t ∈ x.slots) && decide (t ∈ S₂))
    · simp [ih]
    · simp; omega
    · exact absurd (hImp h1) (by simp [h2])
    · simp [ih]

/-- Selecting **all** available time slots `x.slots` achieves the global maximum attendance over
all `S : List ℕ` (`paper.tex:319`). -/
public theorem mspAttendingCount_le_allSlots (x : MSPInstance) (S : List ℕ) :
    mspAttendingCount x S ≤ mspAttendingCount x x.slots := by
  have hFilterEq : mspAttendingCount x S = mspAttendingCount x (S.filter (· ∈ x.slots)) := by
    unfold mspAttendingCount
    congr 1; funext Si; congr 1; funext t
    by_cases ht : t ∈ x.slots <;> simp [ht]
  rw [hFilterEq]
  exact mspAttendingCount_mono_subset x fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2

/-- `mspAttendingCount x S` never exceeds `x.availabilities.length`. -/
public theorem mspAttendingCount_le_availabilities_length (x : MSPInstance) (S : List ℕ) :
    mspAttendingCount x S ≤ x.availabilities.length :=
  List.countP_le_length

/-- Every participant attends iff `mspAttendingCount x S = x.availabilities.length`. -/
public theorem mspAttendingCount_eq_availabilities_length_iff (x : MSPInstance) (S : List ℕ) :
    mspAttendingCount x S = x.availabilities.length ↔
      ∀ Si ∈ x.availabilities, (Si.any fun t => decide (t ∈ x.slots) && decide (t ∈ S)) = true :=
  List.countP_eq_length

/-- Finset-cardinality form of `mspAttendingCount`. -/
public theorem mspAttendingCount_eq_card_filter (x : MSPInstance) (S : List ℕ) :
    mspAttendingCount x S =
      ((Finset.univ : Finset (Fin x.availabilities.length)).filter fun i =>
        x.availabilities[i.1].any fun t => decide (t ∈ x.slots) && decide (t ∈ S)).card := by
  have hCountP : ∀ (avs : List (List ℕ)) (p : List ℕ → Bool),
      avs.countP p = ((Finset.univ : Finset (Fin avs.length)).filter fun i => p avs[i.1]).card := by
    intro avs p
    induction avs with
    | nil => simp
    | cons a rest ih =>
      rw [List.countP_cons, ih]
      rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
      have hMap : (Finset.univ.map ⟨Fin.succ, Fin.succ_injective rest.length⟩).filter
          (fun i : Fin (a :: rest).length => p (a :: rest)[i.1]) =
          (Finset.univ.filter fun i : Fin rest.length => p rest[i.1]).map
            ⟨Fin.succ, Fin.succ_injective rest.length⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨k, rfl⟩, hk⟩
          exact ⟨k, hk, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨⟨k, rfl⟩, hk⟩
      have hNotMem : (0 : Fin (a :: rest).length) ∉
          (Finset.univ.filter fun i : Fin rest.length => p rest[i.1]).map
            ⟨Fin.succ, Fin.succ_injective rest.length⟩ := by
        simp [Fin.succ_ne_zero]
      cases hp : p a
      · simp only [List.getElem_cons_zero, Fin.val_zero, hp, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero, hMap, Finset.card_map]
      · simp only [List.getElem_cons_zero, Fin.val_zero, hp, ↓reduceIte, hMap,
          Finset.card_insert_of_notMem hNotMem, Finset.card_map, Nat.add_comm]
  exact hCountP x.availabilities _

/-- Attendance count on the two-participant disjoint-slot instance `⟨[0, 1], [[0], [1]]⟩`. -/
public theorem mspAttendingCount_two_disjoint (S : List ℕ) :
    mspAttendingCount ⟨[0, 1], [[0], [1]]⟩ S =
      (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 1 else 0) := by
  simp only [mspAttendingCount, List.countP_cons, List.countP_nil, List.any_cons, List.any_nil,
    Bool.or_false]
  by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S <;> simp [h0, h1]

/-- Membership characterization for `MSPBudgetedDecision`. -/
public theorem mem_MSPBudgetedDecision (x : MSPBudgetedDecisionInstance) :
    x ∈ MSPBudgetedDecision ↔
      ∃ S : Finset ℕ, (∀ t ∈ S, t ∈ x.budgeted.msp.slots) ∧
        S.card ≤ x.budgeted.maxSlots ∧
        x.minAttendees ≤ mspAttendingCount x.budgeted.msp S.toList :=
  Iff.rfl

/-- Per-participant constraints `(S_i, m_i)` for conflict-free multi-meeting scheduling
(`paper.tex:318-319`): available time slots `S_i` and required meetings `m_i`. -/
@[ext]
public structure ParticipantScheduleReq where
  /-- Time slots `S_i ⊆ T` when participant `a_i` is available. -/
  availableSlots : List ℕ
  /-- Meetings `m_i` that participant `a_i` is required to attend without time-slot overlaps. -/
  requiredMeetings : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `ParticipantScheduleReq` and `List ℕ × List ℕ`. -/
@[expose]
public def participantReqEquiv : ParticipantScheduleReq ≃ List ℕ × List ℕ where
  toFun p := (p.availableSlots, p.requiredMeetings)
  invFun q := ⟨q.1, q.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Binary encoding of `ParticipantScheduleReq`. -/
@[expose]
public def encParticipantReq : ParticipantScheduleReq ↪ List Bool :=
  participantReqEquiv.toEmbedding.trans (encPair (encList encNat) (encList encNat))

/-- Reading `ParticipantScheduleReq.availableSlots` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_participantAvail {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → ParticipantScheduleReq} (hf : ComputableInPolyTime f enc encParticipantReq) :
    ComputableInPolyTime (fun x => (f x).availableSlots) enc (encList encNat) :=
  fst' (equiv_toEmbedding_trans_polyTime participantReqEquiv hf)

/-- Reading `ParticipantScheduleReq.requiredMeetings` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_participantReqMeetings {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → ParticipantScheduleReq} (hf : ComputableInPolyTime f enc encParticipantReq) :
    ComputableInPolyTime (fun x => (f x).requiredMeetings) enc (encList encNat) :=
  snd' (equiv_toEmbedding_trans_polyTime participantReqEquiv hf)

/-- Constructing `ParticipantScheduleReq` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_participantReqMk {γ : Type} {enc : γ ↪ List Bool}
    {av rm : γ → List ℕ}
    (hav : ComputableInPolyTime av enc (encList encNat))
    (hrm : ComputableInPolyTime rm enc (encList encNat)) :
    ComputableInPolyTime (fun x => ParticipantScheduleReq.mk (av x) (rm x))
      enc encParticipantReq :=
  equiv_symm_polyTime participantReqEquiv (hav.prod hrm)

/-- Repaired **Conflict-Free Multi-Meeting Scheduling (`MSP`, `paper.tex:318-319`)**: meetings `M`,
available time slots `T`, participant requirements `(S_i, m_i)`, and target satisfied-participant
count `minSatisfied`. -/
@[ext]
public structure MSPConflictInstance where
  /-- Declared meetings to allocate to time slots. -/
  meetings : List ℕ
  /-- Available time slots `T`. -/
  slots : List ℕ
  /-- Participant availability and required-meeting pairs `(S_i, m_i)`. -/
  participants : List ParticipantScheduleReq
  /-- Minimum number of participants whose availability and non-overlap constraints hold. -/
  minSatisfied : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `MSPConflictInstance` and its tuple of fields. -/
@[expose]
public def mspConflictEquiv :
    MSPConflictInstance ≃ ((List ℕ × List ℕ) × List ParticipantScheduleReq) × ℕ where
  toFun x := (((x.meetings, x.slots), x.participants), x.minSatisfied)
  invFun t := ⟨t.1.1.1, t.1.1.2, t.1.2, t.2⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl

/-- Binary encoding of `MSPConflictInstance`. -/
@[expose]
public def encMSPConflict : MSPConflictInstance ↪ List Bool :=
  mspConflictEquiv.toEmbedding.trans
    (encPair (encPair (encPair (encList encNat) (encList encNat)) (encList encParticipantReq))
      encNat)

/-- Reading `MSPConflictInstance.meetings` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspConflictMeetings {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MSPConflictInstance} (hf : ComputableInPolyTime f enc encMSPConflict) :
    ComputableInPolyTime (fun x => (f x).meetings) enc (encList encNat) :=
  fst' (fst' (fst' (equiv_toEmbedding_trans_polyTime mspConflictEquiv hf)))

/-- Reading `MSPConflictInstance.slots` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspConflictSlots {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MSPConflictInstance} (hf : ComputableInPolyTime f enc encMSPConflict) :
    ComputableInPolyTime (fun x => (f x).slots) enc (encList encNat) :=
  snd' (fst' (fst' (equiv_toEmbedding_trans_polyTime mspConflictEquiv hf)))

/-- Reading `MSPConflictInstance.participants` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspConflictParticipants {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MSPConflictInstance} (hf : ComputableInPolyTime f enc encMSPConflict) :
    ComputableInPolyTime (fun x => (f x).participants) enc (encList encParticipantReq) :=
  snd' (fst' (equiv_toEmbedding_trans_polyTime mspConflictEquiv hf))

/-- Reading `MSPConflictInstance.minSatisfied` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspConflictMin {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MSPConflictInstance} (hf : ComputableInPolyTime f enc encMSPConflict) :
    ComputableInPolyTime (fun x => (f x).minSatisfied) enc encNat :=
  snd' (equiv_toEmbedding_trans_polyTime mspConflictEquiv hf)

/-- Constructing `MSPConflictInstance` is computable in polynomial time. -/
@[fun_prop]
public theorem computableInPolyTime_mspConflictMk {γ : Type} {enc : γ ↪ List Bool}
    {mt sl : γ → List ℕ} {ps : γ → List ParticipantScheduleReq} {ms : γ → ℕ}
    (hmt : ComputableInPolyTime mt enc (encList encNat))
    (hsl : ComputableInPolyTime sl enc (encList encNat))
    (hps : ComputableInPolyTime ps enc (encList encParticipantReq))
    (hms : ComputableInPolyTime ms enc encNat) :
    ComputableInPolyTime (fun x => MSPConflictInstance.mk (mt x) (sl x) (ps x) (ms x))
      enc encMSPConflict :=
  equiv_symm_polyTime mspConflictEquiv (((hmt.prod hsl).prod hps).prod hms)

/-- Participant `p` can attend all of their required meetings in `x.meetings` under slot assignment
`σ : ℕ → ℕ` without overlaps (`paper.tex:318-319`): every required meeting is assigned to an
available slot in `p.availableSlots ∩ x.slots`, and distinct required meetings receive distinct
time slots. -/
public def ParticipantSatisfied (x : MSPConflictInstance) (σ : ℕ → ℕ)
    (p : ParticipantScheduleReq) : Prop :=
  (∀ m ∈ p.requiredMeetings, m ∈ x.meetings → σ m ∈ x.slots ∧ σ m ∈ p.availableSlots) ∧
    ∀ m₁ ∈ p.requiredMeetings, ∀ m₂ ∈ p.requiredMeetings,
      m₁ ∈ x.meetings → m₂ ∈ x.meetings → m₁ ≠ m₂ → σ m₁ ≠ σ m₂

/-- Availability component of `ParticipantSatisfied`. -/
public theorem ParticipantSatisfied.avail {x : MSPConflictInstance} {σ : ℕ → ℕ}
    {p : ParticipantScheduleReq} (h : ParticipantSatisfied x σ p) :
    ∀ m ∈ p.requiredMeetings, m ∈ x.meetings → σ m ∈ x.slots ∧ σ m ∈ p.availableSlots :=
  h.1

/-- Non-overlap component of `ParticipantSatisfied`. -/
public theorem ParticipantSatisfied.noOverlap {x : MSPConflictInstance} {σ : ℕ → ℕ}
    {p : ParticipantScheduleReq} (h : ParticipantSatisfied x σ p) :
    ∀ m₁ ∈ p.requiredMeetings, ∀ m₂ ∈ p.requiredMeetings,
      m₁ ∈ x.meetings → m₂ ∈ x.meetings → m₁ ≠ m₂ → σ m₁ ≠ σ m₂ :=
  h.2

/-- Constructor lemma for `ParticipantSatisfied`. -/
public theorem participantSatisfied_of {x : MSPConflictInstance} {σ : ℕ → ℕ}
    {p : ParticipantScheduleReq}
    (h₁ : ∀ m ∈ p.requiredMeetings, m ∈ x.meetings → σ m ∈ x.slots ∧ σ m ∈ p.availableSlots)
    (h₂ : ∀ m₁ ∈ p.requiredMeetings, ∀ m₂ ∈ p.requiredMeetings,
      m₁ ∈ x.meetings → m₂ ∈ x.meetings → m₁ ≠ m₂ → σ m₁ ≠ σ m₂) :
    ParticipantSatisfied x σ p :=
  ⟨h₁, h₂⟩

/-- Decision language for **Conflict-Free Multi-Meeting Scheduling (`MSP`, `paper.tex:318-319`)**:
existence of a meeting-to-slot schedule `σ : ℕ → ℕ` mapping every declared meeting into `x.slots`
and satisfying at least `x.minSatisfied` participants without overlaps. -/
@[expose]
public def MSPConflictDecision : Set MSPConflictInstance :=
  {x | ∃ σ : ℕ → ℕ, (∀ m ∈ x.meetings, σ m ∈ x.slots) ∧
    ∃ I : Finset (Fin x.participants.length),
      x.minSatisfied ≤ I.card ∧ ∀ i ∈ I, ParticipantSatisfied x σ x.participants[i]}

/-- `x.meetings.length` is bounded by `(encMSPConflict x).length`. -/
public theorem length_meetings_le_encMSPConflict (x : MSPConflictInstance) :
    x.meetings.length ≤ (encMSPConflict x).length := by
  have h1 := length_le_length_encList encNat x.meetings
  have hEq : encMSPConflict x =
      encPair (encPair (encPair (encList encNat) (encList encNat)) (encList encParticipantReq))
        encNat (((x.meetings, x.slots), x.participants), x.minSatisfied) := rfl
  have h2 : (encList encNat x.meetings).length ≤ (encMSPConflict x).length := by
    rw [hEq]; simp only [length_encPair]; omega
  exact h1.trans h2

/-- `x.slots.length` is bounded by `(encMSPConflict x).length`. -/
public theorem length_slots_le_encMSPConflict (x : MSPConflictInstance) :
    x.slots.length ≤ (encMSPConflict x).length := by
  have h1 := length_le_length_encList encNat x.slots
  have hEq : encMSPConflict x =
      encPair (encPair (encPair (encList encNat) (encList encNat)) (encList encParticipantReq))
        encNat (((x.meetings, x.slots), x.participants), x.minSatisfied) := rfl
  have h2 : (encList encNat x.slots).length ≤ (encMSPConflict x).length := by
    rw [hEq]; simp only [length_encPair]; omega
  exact h1.trans h2

/-- Membership characterization for `MSPConflictDecision`. -/
public theorem mem_MSPConflictDecision (x : MSPConflictInstance) :
    x ∈ MSPConflictDecision ↔
      ∃ σ : ℕ → ℕ, (∀ m ∈ x.meetings, σ m ∈ x.slots) ∧
        ∃ I : Finset (Fin x.participants.length),
          x.minSatisfied ≤ I.card ∧ ∀ i ∈ I, ParticipantSatisfied x σ x.participants[i] :=
  Iff.rfl

/-! ### Section 3.2: Difficulty progression (`paper.tex:326`) -/

/-- Number of vertices `6, 7, …, 15` at difficulty level `level` (`0`-indexed for levels `1..10`)
in the `GCP-D` benchmark specification (`paper.tex:326`). -/
@[expose]
public def gcpDifficultyNodes (level : Fin 10) : ℕ :=
  level.1 + 6

/-- Average/target number of edges `6, 8, …, 24` at difficulty level `level` (`0`-indexed for
levels `1..10`) in the `GCP-D` benchmark specification (`paper.tex:326`). -/
@[expose]
public def gcpDifficultyEdges (level : Fin 10) : ℕ :=
  2 * level.1 + 6

/-- Each subsequent `GCP-D` difficulty level adds `1` vertex and `2` edges (`paper.tex:326`). -/
public theorem gcpDifficulty_step_eq (i : Fin 9) :
    gcpDifficultyNodes i.succ = gcpDifficultyNodes i.castSucc + 1 ∧
      gcpDifficultyEdges i.succ = gcpDifficultyEdges i.castSucc + 2 := by
  fin_cases i <;> decide

end Papers.arxiv_2312_14890
