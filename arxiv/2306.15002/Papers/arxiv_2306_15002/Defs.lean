module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Abbas, Oscar Gustafsson, "Integer
   Linear Programming Modeling of Addition Sequences With Additional Constraints for Evaluation
   of Power Terms", arXiv:2306.15002, https://arxiv.org/abs/2306.15002. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Core Definitions for ILP Modeling of Addition Sequences (`arXiv:2306.15002`)

Defines the mathematical objects from Muhammad Abbas and Oscar Gustafsson,
*Integer Linear Programming Modeling of Addition Sequences With Additional Constraints for
Evaluation of Power Terms* (`arXiv:2306.15002`, `main.tex`):

* **Section II (`main.tex:46-79`)**: strictly increasing addition chains (`AdditionChain`),
  addition sequences (`AdditionChain.IsAdditionSequence`), minimal chain/sequence lengths
  `minChainLength` ($l(n)$) and `minSeqLength` ($l(T)$), binary popcount `binaryOnes` ($g(n)$),
  and parent-assigned addition DAGs (`AdditionDAG`) tracking squarers, multipliers, weighted cost,
  depth, and monoid power evaluation.
* **Section III.A (`main.tex:85-123`)**: index sets $K = \{1, \dots, n_r\}$ (`indexSetK`),
  $K \setminus \{1\}$ (`indexSetKGeTwo`), and $P = \{(i, j) \in K^2 : i \le j,\, i + j \le n_r\}$
  (`pairSetP`), both the literal (`IsLiteralBasicILPFeasible`, `SatisfiesLiteralCut`) and
  repaired (`IsBasicILPFeasible`, `SatisfiesCut`) basic ILP formulations, and their linear
  programming relaxations (`IsBasicLPFeasible`, `SatisfiesLPCut`).
* **Section III.B (`main.tex:124-141`)**: multiplier count $N_m$ (`ilpNumMultipliers`),
  squarer count $N_s$ (`ilpNumSquarers`), and weighted objective $C_m N_m + C_s N_s$
  (`ilpWeightedCost`).
* **Section III.C (`main.tex:142-163`)**: depth-constrained ILP formulation
  (`IsDepthILPFeasible`) with big-$M$ depth inequalities, unused-variable zeroing, and both the
  literal (`SatisfiesLiteralDepthLowerBound`) and repaired per-term (`SatisfiesDepthLowerBound`)
  minimum-depth lower-bound constraints.

All definitions and theorems live under `namespace Papers.arxiv_2306_15002` and rely strictly
on standard Lean axioms.
-/

namespace Papers.arxiv_2306_15002

public section

/-! ### Section II: Addition Chains, Addition Sequences, and Addition DAGs -/

/-- An addition chain (`main.tex:47-54`): a strictly increasing list of positive integers
$v_1 = 1 < v_2 < \dots < v_s$ such that every element after $v_1$ is the sum of two earlier
elements $v_j + v_k$ ($1 \le j \le k < i$). -/
@[ext]
structure AdditionChain where
  /-- The strictly increasing list of positive integers in the chain. -/
  elems : List ℕ
  /-- The chain is strictly increasing. -/
  strictMono : elems.Pairwise (· < ·)
  /-- The chain starts at `1`. -/
  head_eq_one : elems.head? = some 1
  /-- Every entry after index `0` is the sum of two earlier entries. -/
  step_add : ∀ i (hi : i < elems.length), 0 < i →
    ∃ (j k : ℕ) (_hjk : j ≤ k) (_hki : k < i),
      elems[i] = elems[j]'(by omega) + elems[k]'(by omega)

/-- The trivial addition chain `[1]` of length `0`. -/
def AdditionChain.trivial : AdditionChain where
  elems := [1]
  strictMono := by simp
  head_eq_one := rfl
  step_add := by
    intro i hi hpos
    simp at hi
    omega

instance : Inhabited AdditionChain := ⟨AdditionChain.trivial⟩

/-- The underlying list of an addition chain is nonempty. -/
theorem AdditionChain.elems_ne_nil (c : AdditionChain) : c.elems ≠ [] := by
  intro h
  have h1 := c.head_eq_one
  simp [h] at h1

/-- The underlying list of an addition chain has positive length. -/
theorem AdditionChain.elems_length_pos (c : AdditionChain) : 0 < c.elems.length :=
  List.length_pos_of_ne_nil c.elems_ne_nil

/-- The initial entry of an addition chain is `1`. -/
theorem AdditionChain.getElem_zero (c : AdditionChain) :
    c.elems[0]'c.elems_length_pos = 1 := by
  have h := c.head_eq_one
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem c.elems_length_pos] at h
  exact Option.some.inj h

/-- `1` belongs to every addition chain. -/
theorem AdditionChain.one_mem (c : AdditionChain) : 1 ∈ c.elems := by
  rw [← c.getElem_zero]
  exact List.getElem_mem c.elems_length_pos

/-- Elements of an addition chain are strictly increasing in their index. -/
theorem AdditionChain.getElem_strictMono (c : AdditionChain) {i j : ℕ}
    (hi : i < c.elems.length) (hj : j < c.elems.length) (hij : i < j) :
    c.elems[i] < c.elems[j] :=
  List.pairwise_iff_getElem.mp c.strictMono i j hi hj hij

/-- Elements of an addition chain are monotone in their index. -/
theorem AdditionChain.getElem_mono (c : AdditionChain) {i j : ℕ}
    (hi : i < c.elems.length) (hj : j < c.elems.length) (hij : i ≤ j) :
    c.elems[i] ≤ c.elems[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (c.getElem_strictMono hi hj hlt)

/-- Every element in an addition chain is a positive integer (`≥ 1`). -/
theorem AdditionChain.pos_of_mem (c : AdditionChain) {k : ℕ} (hk : k ∈ c.elems) : 1 ≤ k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  rw [← c.getElem_zero]
  exact c.getElem_mono c.elems_length_pos hi (Nat.zero_le i)

/-- The list of elements of an addition chain has no duplicates. -/
theorem AdditionChain.nodup (c : AdditionChain) : c.elems.Nodup :=
  c.strictMono.imp ne_of_lt

/-- The length of an addition chain or sequence: the number of additions apart from the initial
`1` (`main.tex:69, 90`). -/
def AdditionChain.length (c : AdditionChain) : ℕ :=
  c.elems.length - 1

/-- The length of the trivial chain `[1]` is `0`. -/
@[simp]
theorem AdditionChain.length_trivial : AdditionChain.trivial.length = 0 := by
  rfl

/-- `c.length + 1 = c.elems.length`. -/
theorem AdditionChain.length_add_one (c : AdditionChain) : c.length + 1 = c.elems.length := by
  have h := c.elems_length_pos
  dsimp [AdditionChain.length]
  omega

/-- An addition chain computes `n` if its final entry is `n` (`main.tex:49, 69`). -/
def AdditionChain.Computes (c : AdditionChain) (n : ℕ) : Prop :=
  c.elems.getLast? = some n

/-- Characterization of `AdditionChain.Computes`. -/
theorem AdditionChain.computes_iff (c : AdditionChain) (n : ℕ) :
    c.Computes n ↔ c.elems.getLast? = some n := Iff.rfl

/-- If an addition chain computes `n`, then `n` is a member of the chain. -/
theorem AdditionChain.mem_of_computes {c : AdditionChain} {n : ℕ} (h : c.Computes n) :
    n ∈ c.elems :=
  List.mem_of_getLast? h

/-- If an addition chain computes `n`, then every element of the chain is at most `n`. -/
theorem AdditionChain.le_of_computes {c : AdditionChain} {n k : ℕ}
    (h : c.Computes n) (hk : k ∈ c.elems) : k ≤ n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  have hlast : c.elems[c.elems.length - 1]'(by have := c.elems_length_pos; omega) = n := by
    have hg : c.elems.getLast? = some (c.elems[c.elems.length - 1]'(by
        have := c.elems_length_pos; omega)) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by
        have := c.elems_length_pos; omega)]
    rw [h] at hg
    exact Option.some.inj hg.symm
  rw [← hlast]
  exact c.getElem_mono hi (by have := c.elems_length_pos; omega) (by omega)

/-- An addition chain is an addition sequence for a target set `T` if it contains every element
of `T` (`main.tex:71`). -/
def AdditionChain.IsAdditionSequence (c : AdditionChain) (T : Finset ℕ) : Prop :=
  ∀ n ∈ T, n ∈ c.elems

/-- Characterization of `AdditionChain.IsAdditionSequence`. -/
theorem AdditionChain.isAdditionSequence_iff (c : AdditionChain) (T : Finset ℕ) :
    c.IsAdditionSequence T ↔ ∀ n ∈ T, n ∈ c.elems := Iff.rfl

/-- The minimum length $l(n)$ of an addition chain computing `n` (`main.tex:55, 69`). -/
noncomputable def minChainLength (n : ℕ) : ℕ :=
  sInf { l : ℕ | ∃ c : AdditionChain, c.Computes n ∧ c.length = l }

/-- Every addition chain computing `n` has length at least `minChainLength n`. -/
theorem minChainLength_le {c : AdditionChain} {n : ℕ} (hc : c.Computes n) :
    minChainLength n ≤ c.length :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- If every addition chain computing `n` has length at least `b` and at least one exists, then
`b ≤ minChainLength n`. -/
theorem le_minChainLength {n b : ℕ} (hne : ∃ c : AdditionChain, c.Computes n)
    (hb : ∀ c : AdditionChain, c.Computes n → b ≤ c.length) :
    b ≤ minChainLength n := by
  obtain ⟨c₀, hc₀⟩ := hne
  exact le_csInf ⟨c₀.length, c₀, hc₀, rfl⟩ (by rintro _ ⟨c, hc, rfl⟩; exact hb c hc)

/-- Whenever `n` is computable by some addition chain, an optimal chain attains
`minChainLength n`. -/
theorem exists_computes_length_eq_minChainLength {n : ℕ}
    (hne : ∃ c : AdditionChain, c.Computes n) :
    ∃ c : AdditionChain, c.Computes n ∧ c.length = minChainLength n := by
  obtain ⟨c₀, hc₀⟩ := hne
  exact Nat.sInf_mem (s := { l : ℕ | ∃ c : AdditionChain, c.Computes n ∧ c.length = l })
    ⟨c₀.length, c₀, hc₀, rfl⟩

/-- The minimum length $l(T)$ of an addition sequence computing the target set `T`
(`main.tex:73, 90`). -/
noncomputable def minSeqLength (T : Finset ℕ) : ℕ :=
  sInf { l : ℕ | ∃ c : AdditionChain, c.IsAdditionSequence T ∧ c.length = l }

/-- Every addition sequence for `T` has length at least `minSeqLength T`. -/
theorem minSeqLength_le {c : AdditionChain} {T : Finset ℕ} (hc : c.IsAdditionSequence T) :
    minSeqLength T ≤ c.length :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- Lower-bound principle for `minSeqLength T`. -/
theorem le_minSeqLength {T : Finset ℕ} {b : ℕ}
    (hne : ∃ c : AdditionChain, c.IsAdditionSequence T)
    (hb : ∀ c : AdditionChain, c.IsAdditionSequence T → b ≤ c.length) :
    b ≤ minSeqLength T := by
  obtain ⟨c₀, hc₀⟩ := hne
  exact le_csInf ⟨c₀.length, c₀, hc₀, rfl⟩ (by rintro _ ⟨c, hc, rfl⟩; exact hb c hc)

/-- Whenever `T` admits an addition sequence, an optimal chain attains `minSeqLength T`. -/
theorem exists_additionSequence_length_eq_minSeqLength {T : Finset ℕ}
    (hne : ∃ c : AdditionChain, c.IsAdditionSequence T) :
    ∃ c : AdditionChain, c.IsAdditionSequence T ∧ c.length = minSeqLength T := by
  obtain ⟨c₀, hc₀⟩ := hne
  exact Nat.sInf_mem (s := { l : ℕ | ∃ c : AdditionChain, c.IsAdditionSequence T ∧ c.length = l })
    ⟨c₀.length, c₀, hc₀, rfl⟩

/-- Number of ones `g(n)` in the binary representation of `n` (`main.tex:63`). -/
def binaryOnes (n : ℕ) : ℕ :=
  (Nat.digits 2 n).count 1

/-- `binaryOnes 0 = 0`. -/
@[simp]
theorem binaryOnes_zero : binaryOnes 0 = 0 := by
  rfl

/-- `binaryOnes 1 = 1`. -/
@[simp]
theorem binaryOnes_one : binaryOnes 1 = 1 := by
  rfl

/-- Doubling a positive integer preserves the number of ones in its binary representation. -/
theorem binaryOnes_two_mul {n : ℕ} (hn : 0 < n) : binaryOnes (2 * n) = binaryOnes n := by
  dsimp [binaryOnes]
  rw [Nat.digits_def' (by decide) (by omega)]
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [hmod, hdiv]

/-- Appending a `1` bit increments the binary popcount by `1`. -/
theorem binaryOnes_two_mul_add_one (n : ℕ) :
    binaryOnes (2 * n + 1) = binaryOnes n + 1 := by
  dsimp [binaryOnes]
  rw [Nat.digits_def' (by decide) (by omega)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hmod, hdiv]

/-- Every positive integer has at least one `1` bit in its binary expansion. -/
theorem binaryOnes_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ binaryOnes n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp
    · by_cases heven : n % 2 = 0
      · have hhalf : 1 ≤ n / 2 := by omega
        have hlt : n / 2 < n := by omega
        have hmul : n = 2 * (n / 2) := by omega
        rw [hmul, binaryOnes_two_mul (by omega)]
        exact ih (n / 2) hlt hhalf
      · have hmul : n = 2 * (n / 2) + 1 := by omega
        rw [hmul, binaryOnes_two_mul_add_one]
        omega

/-- An addition sequence with explicit ordered parent choices `(i, j)` ($i \le j$, $i + j = k$)
for each computed term $k \neq 1$. This is the direct combinatorial counterpart of a feasible
solution `(x, y)` of the proposed ILP model (`main.tex:86, 127-152`). -/
@[ext]
structure AdditionDAG where
  /-- The finite set of positive integers computed in the sequence. -/
  nodes : Finset ℕ
  /-- The initial input `1` is present. -/
  one_mem : 1 ∈ nodes
  /-- All computed integers are positive (`≥ 1`). -/
  pos_of_mem : ∀ k ∈ nodes, 1 ≤ k
  /-- Chosen ordered parent pair `(i, j)` for each non-unit node `k`. -/
  parents : ℕ → ℕ × ℕ
  /-- Every non-unit node `k` is formed from two nodes `i ≤ j` with `i + j = k`. -/
  parents_valid : ∀ k ∈ nodes, k ≠ 1 →
    (parents k).1 ∈ nodes ∧ (parents k).2 ∈ nodes ∧
    (parents k).1 ≤ (parents k).2 ∧ (parents k).1 + (parents k).2 = k
  /-- Canonical zero default outside `nodes \ {1}` so extensionality holds cleanly. -/
  parents_default : ∀ k, (k ∉ nodes ∨ k = 1) → parents k = (0, 0)

/-- The trivial addition DAG computing only `{1}` with `0` operations. -/
def AdditionDAG.trivial : AdditionDAG where
  nodes := {1}
  one_mem := by simp
  pos_of_mem := by
    intro k hk
    simp at hk
    omega
  parents := fun _ ↦ (0, 0)
  parents_valid := by
    intro k hk hne
    simp only [Finset.mem_singleton] at hk
    exact absurd hk hne
  parents_default := fun _ _ ↦ rfl

instance : Inhabited AdditionDAG := ⟨AdditionDAG.trivial⟩

/-- The node set of `AdditionDAG.trivial` is `{1}`. -/
@[simp]
theorem AdditionDAG.trivial_nodes : AdditionDAG.trivial.nodes = {1} := by
  rfl

/-- An addition DAG computes a target set `T` if `T ⊆ G.nodes`. -/
def AdditionDAG.ComputesSet (G : AdditionDAG) (T : Finset ℕ) : Prop :=
  T ⊆ G.nodes

/-- Characterization of `AdditionDAG.ComputesSet`. -/
theorem AdditionDAG.computesSet_iff (G : AdditionDAG) (T : Finset ℕ) :
    G.ComputesSet T ↔ T ⊆ G.nodes := Iff.rfl

/-- Total number of operations (additions / multiplications + squarings) in `G`. -/
def AdditionDAG.ops (G : AdditionDAG) : ℕ :=
  G.nodes.card - 1

/-- The operation count equals the cardinality of `G.nodes.erase 1`. -/
theorem AdditionDAG.ops_eq_card_erase_one (G : AdditionDAG) :
    G.ops = (G.nodes.erase 1).card := by
  dsimp [AdditionDAG.ops]
  exact (Finset.card_erase_of_mem G.one_mem).symm

/-- `G.ops + 1 = G.nodes.card`. -/
theorem AdditionDAG.ops_add_one (G : AdditionDAG) : G.ops + 1 = G.nodes.card := by
  have hpos : 0 < G.nodes.card := Finset.card_pos.mpr ⟨1, G.one_mem⟩
  dsimp [AdditionDAG.ops]
  omega

/-- `AdditionDAG.trivial` performs `0` operations. -/
@[simp]
theorem AdditionDAG.trivial_ops : AdditionDAG.trivial.ops = 0 := by
  rfl

/-- Number of squarers ($i = j$) in `G` (`main.tex:127, 137`). -/
def AdditionDAG.numSquarers (G : AdditionDAG) : ℕ :=
  ((G.nodes.erase 1).filter fun k ↦ (G.parents k).1 = (G.parents k).2).card

/-- Card formula for `AdditionDAG.numSquarers`. -/
theorem AdditionDAG.numSquarers_eq_card (G : AdditionDAG) :
    G.numSquarers = ((G.nodes.erase 1).filter fun k ↦ (G.parents k).1 = (G.parents k).2).card := by
  rfl

/-- Number of general multipliers ($i \neq j$) in `G` (`main.tex:127, 136`). -/
def AdditionDAG.numMultipliers (G : AdditionDAG) : ℕ :=
  ((G.nodes.erase 1).filter fun k ↦ (G.parents k).1 ≠ (G.parents k).2).card

/-- Card formula for `AdditionDAG.numMultipliers`. -/
theorem AdditionDAG.numMultipliers_eq_card (G : AdditionDAG) :
    G.numMultipliers =
      ((G.nodes.erase 1).filter fun k ↦ (G.parents k).1 ≠ (G.parents k).2).card := by
  rfl

/-- Every non-unit operation is either a general multiplier or a squarer. -/
theorem AdditionDAG.numMultipliers_add_numSquarers (G : AdditionDAG) :
    G.numMultipliers + G.numSquarers = G.ops := by
  rw [AdditionDAG.numMultipliers, AdditionDAG.numSquarers, G.ops_eq_card_erase_one]
  simpa [add_comm] using
    Finset.card_filter_add_card_filter_not (s := G.nodes.erase 1)
      (p := fun k ↦ (G.parents k).1 = (G.parents k).2)

/-- Weighted cost $C_m N_m + C_s N_s$ of an addition DAG (`main.tex:128`). -/
def AdditionDAG.weightedCost (G : AdditionDAG) (Cm Cs : ℕ) : ℕ :=
  Cm * G.numMultipliers + Cs * G.numSquarers

/-- Expansion of `AdditionDAG.weightedCost`. -/
theorem AdditionDAG.weightedCost_eq (G : AdditionDAG) (Cm Cs : ℕ) :
    G.weightedCost Cm Cs = Cm * G.numMultipliers + Cs * G.numSquarers := by
  rfl

/-- For any non-unit node `k ∈ G.nodes`, both parents are strictly smaller than `k`. -/
theorem AdditionDAG.parents_lt (G : AdditionDAG) {k : ℕ} (hk : k ∈ G.nodes) (hne : k ≠ 1) :
    (G.parents k).1 < k ∧ (G.parents k).2 < k := by
  have hv := G.parents_valid k hk hne
  have h1 := G.pos_of_mem _ hv.1
  have h2 := G.pos_of_mem _ hv.2.1
  omega

/-- Recursive operation depth of a node `k` in an addition DAG (`main.tex:143-152`):
`nodeDepth 1 = 0` and `nodeDepth k = 1 + max (nodeDepth i) (nodeDepth j)` for `k = i + j`. -/
def AdditionDAG.nodeDepth (G : AdditionDAG) (k : ℕ) : ℕ :=
  if hk : k ∈ G.nodes ∧ k ≠ 1 then
    1 + max (G.nodeDepth (G.parents k).1) (G.nodeDepth (G.parents k).2)
  else 0
termination_by k
decreasing_by
  · exact (G.parents_lt hk.1 hk.2).1
  · exact (G.parents_lt hk.1 hk.2).2

/-- The depth of the input `1` is `0`. -/
@[simp]
theorem AdditionDAG.nodeDepth_one (G : AdditionDAG) : G.nodeDepth 1 = 0 := by
  rw [AdditionDAG.nodeDepth]
  simp

/-- Nodes outside `G.nodes` have canonical depth `0`. -/
theorem AdditionDAG.nodeDepth_of_not_mem (G : AdditionDAG) {k : ℕ} (hk : k ∉ G.nodes) :
    G.nodeDepth k = 0 := by
  rw [AdditionDAG.nodeDepth]
  simp [hk]

/-- Recursive equation for `nodeDepth` at every non-unit node `k ∈ G.nodes`. -/
theorem AdditionDAG.nodeDepth_of_mem_ne_one (G : AdditionDAG) {k : ℕ}
    (hk : k ∈ G.nodes) (hne : k ≠ 1) :
    G.nodeDepth k = 1 + max (G.nodeDepth (G.parents k).1) (G.nodeDepth (G.parents k).2) := by
  rw [AdditionDAG.nodeDepth]
  simp [hk, hne]

/-- The depth (longest cascade of operations) of an addition DAG (`main.tex:43, 143`). -/
def AdditionDAG.depth (G : AdditionDAG) : ℕ :=
  G.nodes.sup G.nodeDepth

/-- Every node's depth is bounded by `G.depth`. -/
theorem AdditionDAG.nodeDepth_le_depth (G : AdditionDAG) {k : ℕ} (hk : k ∈ G.nodes) :
    G.nodeDepth k ≤ G.depth :=
  Finset.le_sup (f := G.nodeDepth) hk

/-- `G.depth ≤ d` iff every node in `G` has depth at most `d`. -/
theorem AdditionDAG.depth_le_iff (G : AdditionDAG) {d : ℕ} :
    G.depth ≤ d ↔ ∀ k ∈ G.nodes, G.nodeDepth k ≤ d :=
  Finset.sup_le_iff

/-- Monoid evaluation of an addition DAG starting from an element `a : M`: computes `a ^ k`
by multiplying the already-evaluated parent powers (`main.tex:26, 33-39`). -/
def AdditionDAG.evalMonoid {M : Type*} [Monoid M] (G : AdditionDAG) (a : M) (k : ℕ) : M :=
  WellFounded.fix Nat.lt_wfRel.wf (fun n ih =>
    if hn : n ∈ G.nodes ∧ n ≠ 1 then
      have hlt := G.parents_lt hn.1 hn.2
      ih (G.parents n).1 hlt.1 * ih (G.parents n).2 hlt.2
    else if n = 1 then a
    else 1) k

/-- `evalMonoid` returns `a` at the input node `1`. -/
@[simp]
theorem AdditionDAG.evalMonoid_one {M : Type*} [Monoid M] (G : AdditionDAG) (a : M) :
    G.evalMonoid a 1 = a := by
  rw [AdditionDAG.evalMonoid, WellFounded.fix_eq]
  simp

/-- `evalMonoid` satisfies the multiplicative recurrence at every non-unit node. -/
theorem AdditionDAG.evalMonoid_of_mem_ne_one {M : Type*} [Monoid M] (G : AdditionDAG) (a : M)
    {k : ℕ} (hk : k ∈ G.nodes) (hne : k ≠ 1) :
    G.evalMonoid a k = G.evalMonoid a (G.parents k).1 * G.evalMonoid a (G.parents k).2 := by
  rw [AdditionDAG.evalMonoid, WellFounded.fix_eq]
  simp [hk, hne, AdditionDAG.evalMonoid]

/-- Convert an `AdditionDAG` into a strictly increasing `AdditionChain` by sorting `G.nodes`. -/
def AdditionDAG.toAdditionChain (G : AdditionDAG) : AdditionChain where
  elems := G.nodes.sort (· ≤ ·)
  strictMono := by
    have hnd := G.nodes.sort_nodup (· ≤ ·)
    have hp := G.nodes.pairwise_sort (· ≤ ·)
    exact (List.pairwise_and_iff.mpr ⟨hp, hnd⟩).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  head_eq_one := by
    have hne : G.nodes.sort (· ≤ ·) ≠ [] := by
      intro h
      have hmem : 1 ∈ G.nodes.sort (· ≤ ·) := (G.nodes.mem_sort (· ≤ ·)).mpr G.one_mem
      simp [h] at hmem
    cases hs : G.nodes.sort (· ≤ ·) with
    | nil => exact absurd hs hne
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq]
      have ha_mem : a ∈ G.nodes := (G.nodes.mem_sort (· ≤ ·)).mp (by simp [hs])
      have h1_mem : 1 ∈ a :: t := by
        rw [← hs]
        exact (G.nodes.mem_sort (· ≤ ·)).mpr G.one_mem
      have h1_le_a : 1 ≤ a := G.pos_of_mem a ha_mem
      have hp : (a :: t).Pairwise (· ≤ ·) := by
        rw [← hs]
        exact G.nodes.pairwise_sort (· ≤ ·)
      have ha_le_1 : a ≤ 1 := by
        rcases List.mem_cons.mp h1_mem with rfl | h1t
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp).1 1 h1t
      omega
  step_add := by
    intro i hi hpos
    set L := G.nodes.sort (· ≤ ·)
    have hp : L.Pairwise (· < ·) := by
      have hnd := G.nodes.sort_nodup (· ≤ ·)
      have hle := G.nodes.pairwise_sort (· ≤ ·)
      exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun h ↦ lt_of_le_of_ne h.1 h.2
    have hmem : L[i] ∈ G.nodes := (G.nodes.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hne1 : L[i] ≠ 1 := by
      have h0_lt : 0 < L.length := by omega
      have h0_mem : L[0] ∈ G.nodes := (G.nodes.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_lt)
      have h1_le : 1 ≤ L[0] := G.pos_of_mem _ h0_mem
      have hlt : L[0] < L[i] := List.pairwise_iff_getElem.mp hp 0 i h0_lt hi hpos
      omega
    have hv := G.parents_valid L[i] hmem hne1
    have hp1_mem : (G.parents L[i]).1 ∈ L := (G.nodes.mem_sort (· ≤ ·)).mpr hv.1
    have hp2_mem : (G.parents L[i]).2 ∈ L := (G.nodes.mem_sort (· ≤ ·)).mpr hv.2.1
    obtain ⟨j, hj, hLj⟩ := List.mem_iff_getElem.mp hp1_mem
    obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp hp2_mem
    have hlt_vals := G.parents_lt hmem hne1
    have hjk : j ≤ k := by
      by_contra hkj
      have hlt : L[k] < L[j] := List.pairwise_iff_getElem.mp hp k j hk hj (by omega)
      omega
    have hki : k < i := by
      by_contra hik
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hik) with rfl | hlt_idx
      · omega
      · have hlt : L[i] < L[k] := List.pairwise_iff_getElem.mp hp i k hi hk hlt_idx
        omega
    refine ⟨j, k, hjk, hki, ?_⟩
    rw [hLj, hLk, hv.2.2.2]

/-- Membership in `G.toAdditionChain.elems` coincides with membership in `G.nodes`. -/
theorem AdditionDAG.mem_toAdditionChain_iff (G : AdditionDAG) (k : ℕ) :
    k ∈ G.toAdditionChain.elems ↔ k ∈ G.nodes :=
  G.nodes.mem_sort (· ≤ ·)

/-- The length of `G.toAdditionChain` equals `G.ops`. -/
theorem AdditionDAG.toAdditionChain_length (G : AdditionDAG) :
    G.toAdditionChain.length = G.ops := by
  dsimp [AdditionChain.length, AdditionDAG.toAdditionChain, AdditionDAG.ops]
  rw [Finset.length_sort]

/-- Convert any `AdditionChain` into an `AdditionDAG` with the same node set and length. -/
noncomputable def AdditionChain.toAdditionDAG (c : AdditionChain) : AdditionDAG := by
  classical
  have hstep : ∀ k ∈ c.elems.toFinset, k ≠ 1 →
      ∃ p : ℕ × ℕ, p.1 ∈ c.elems.toFinset ∧ p.2 ∈ c.elems.toFinset ∧
        p.1 ≤ p.2 ∧ p.1 + p.2 = k := by
    intro k hk hne
    have hk' : k ∈ c.elems := List.mem_toFinset.mp hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk'
    have hpos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      exact hne c.getElem_zero
    obtain ⟨j, l, hjl, hli, heq⟩ := c.step_add i hi hpos
    refine ⟨(c.elems[j]'(by omega), c.elems[l]'(by omega)), ?_, ?_, ?_, heq.symm⟩
    · exact List.mem_toFinset.mpr (List.getElem_mem _)
    · exact List.mem_toFinset.mpr (List.getElem_mem _)
    · exact c.getElem_mono (by omega) (by omega) hjl
  exact
    { nodes := c.elems.toFinset
      one_mem := List.mem_toFinset.mpr c.one_mem
      pos_of_mem := fun k hk ↦ c.pos_of_mem (List.mem_toFinset.mp hk)
      parents := fun k ↦
        if hk : k ∈ c.elems.toFinset ∧ k ≠ 1 then
          Classical.choose (hstep k hk.1 hk.2)
        else (0, 0)
      parents_valid := fun k hk hne ↦ by
        split_ifs with hc
        · exact Classical.choose_spec (hstep k hk hne)
        · exact absurd ⟨hk, hne⟩ hc
      parents_default := fun k hk ↦ by
        split_ifs with hc
        · rcases hk with h | h
          · exact absurd hc.1 h
          · exact absurd h hc.2
        · rfl }

/-- The node set of `c.toAdditionDAG` is `c.elems.toFinset`. -/
theorem AdditionChain.toAdditionDAG_nodes (c : AdditionChain) :
    c.toAdditionDAG.nodes = c.elems.toFinset := by
  rfl

/-- The operation count of `c.toAdditionDAG` equals `c.length`. -/
theorem AdditionChain.toAdditionDAG_ops (c : AdditionChain) :
    c.toAdditionDAG.ops = c.length := by
  dsimp [AdditionDAG.ops, AdditionChain.length]
  rw [c.toAdditionDAG_nodes, List.toFinset_card_of_nodup c.nodup]

/-- Truncating an `AdditionDAG` to nodes at most `nMax` (`1 ≤ nMax`) preserves validity and
cannot increase operation count, multipliers, squarers, weighted cost, or depth. -/
def AdditionDAG.truncate (G : AdditionDAG) (nMax : ℕ) (hn : 1 ≤ nMax) : AdditionDAG where
  nodes := G.nodes.filter (· ≤ nMax)
  one_mem := Finset.mem_filter.mpr ⟨G.one_mem, hn⟩
  pos_of_mem := fun k hk ↦ G.pos_of_mem k (Finset.mem_filter.mp hk).1
  parents := fun k ↦ if k ∈ G.nodes ∧ k ≤ nMax ∧ k ≠ 1 then G.parents k else (0, 0)
  parents_valid := fun k hk hne ↦ by
    have hmem : k ∈ G.nodes := (Finset.mem_filter.mp hk).1
    have hkle : k ≤ nMax := (Finset.mem_filter.mp hk).2
    have hv := G.parents_valid k hmem hne
    have hlt := G.parents_lt hmem hne
    split_ifs with hc
    · exact ⟨Finset.mem_filter.mpr ⟨hv.1, by omega⟩, Finset.mem_filter.mpr ⟨hv.2.1, by omega⟩,
        hv.2.2.1, hv.2.2.2⟩
    · exact absurd ⟨hmem, hkle, hne⟩ hc
  parents_default := fun k hk ↦ by
    split_ifs with hc
    · rcases hk with h | h
      · exact absurd (Finset.mem_filter.mpr ⟨hc.1, hc.2.1⟩) h
      · exact absurd h hc.2.2
    · rfl

/-- Nodes of `G.truncate nMax hn` are the nodes of `G` bounded by `nMax`. -/
theorem AdditionDAG.truncate_nodes (G : AdditionDAG) (nMax : ℕ) (hn : 1 ≤ nMax) :
    (G.truncate nMax hn).nodes = G.nodes.filter (· ≤ nMax) := by
  rfl

/-- If `G` computes `T` and all elements of `T` are at most `nMax`, then `G.truncate nMax hn`
still computes `T`. -/
theorem AdditionDAG.truncate_computesSet (G : AdditionDAG) {T : Finset ℕ} {nMax : ℕ}
    (hn : 1 ≤ nMax) (hT : G.ComputesSet T) (hbound : ∀ t ∈ T, t ≤ nMax) :
    (G.truncate nMax hn).ComputesSet T := by
  intro t ht
  rw [G.truncate_nodes]
  exact Finset.mem_filter.mpr ⟨hT ht, hbound t ht⟩

/-- Truncation does not increase the operation count. -/
theorem AdditionDAG.truncate_ops_le (G : AdditionDAG) (nMax : ℕ) (hn : 1 ≤ nMax) :
    (G.truncate nMax hn).ops ≤ G.ops := by
  dsimp [AdditionDAG.ops]
  rw [G.truncate_nodes]
  have hcard : (G.nodes.filter (· ≤ nMax)).card ≤ G.nodes.card := Finset.card_filter_le _ _
  omega

/-- Truncation does not increase the number of general multipliers. -/
theorem AdditionDAG.truncate_numMultipliers_le (G : AdditionDAG) (nMax : ℕ) (hn : 1 ≤ nMax) :
    (G.truncate nMax hn).numMultipliers ≤ G.numMultipliers := by
  dsimp [AdditionDAG.numMultipliers, AdditionDAG.truncate]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_erase] at hk ⊢
  obtain ⟨⟨hne, hmem, hle⟩, hneq⟩ := hk
  split_ifs at hneq with hc
  · exact ⟨⟨hne, hmem⟩, hneq⟩
  · exact absurd ⟨hmem, hle, hne⟩ hc

/-- Truncation does not increase the number of squarers. -/
theorem AdditionDAG.truncate_numSquarers_le (G : AdditionDAG) (nMax : ℕ) (hn : 1 ≤ nMax) :
    (G.truncate nMax hn).numSquarers ≤ G.numSquarers := by
  dsimp [AdditionDAG.numSquarers, AdditionDAG.truncate]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_erase] at hk ⊢
  obtain ⟨⟨hne, hmem, hle⟩, heq⟩ := hk
  split_ifs at heq with hc
  · exact ⟨⟨hne, hmem⟩, heq⟩
  · exact absurd ⟨hmem, hle, hne⟩ hc

/-- Truncation does not increase weighted cost. -/
theorem AdditionDAG.truncate_weightedCost_le (G : AdditionDAG) (nMax : ℕ) (hn : 1 ≤ nMax)
    (Cm Cs : ℕ) :
    (G.truncate nMax hn).weightedCost Cm Cs ≤ G.weightedCost Cm Cs := by
  dsimp [AdditionDAG.weightedCost]
  exact Nat.add_le_add (Nat.mul_le_mul_left Cm (G.truncate_numMultipliers_le nMax hn))
    (Nat.mul_le_mul_left Cs (G.truncate_numSquarers_le nMax hn))

/-- Truncation preserves exact node depths on surviving nodes. -/
theorem AdditionDAG.truncate_nodeDepth_eq (G : AdditionDAG) (nMax : ℕ) (hn : 1 ≤ nMax) :
    ∀ k, k ∈ (G.truncate nMax hn).nodes → (G.truncate nMax hn).nodeDepth k = G.nodeDepth k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases h1 : k = 1
    · subst h1
      simp
    · have hk' : k ∈ G.nodes.filter (· ≤ nMax) := by
        rwa [G.truncate_nodes] at hk
      have hkG : k ∈ G.nodes := (Finset.mem_filter.mp hk').1
      have hkle : k ≤ nMax := (Finset.mem_filter.mp hk').2
      rw [(G.truncate nMax hn).nodeDepth_of_mem_ne_one hk h1, G.nodeDepth_of_mem_ne_one hkG h1]
      have hpar : (G.truncate nMax hn).parents k = G.parents k := by
        dsimp only [AdditionDAG.truncate]
        split_ifs with hc
        · rfl
        · exact absurd ⟨hkG, hkle, h1⟩ hc
      rw [hpar]
      have hlt := G.parents_lt hkG h1
      have hv := G.parents_valid k hkG h1
      have hp1 : (G.parents k).1 ∈ (G.truncate nMax hn).nodes := by
        rw [G.truncate_nodes]
        exact Finset.mem_filter.mpr ⟨hv.1, by omega⟩
      have hp2 : (G.parents k).2 ∈ (G.truncate nMax hn).nodes := by
        rw [G.truncate_nodes]
        exact Finset.mem_filter.mpr ⟨hv.2.1, by omega⟩
      rw [ih _ hlt.1 hp1, ih _ hlt.2 hp2]

/-- Truncation does not increase DAG depth. -/
theorem AdditionDAG.truncate_depth_le (G : AdditionDAG) (nMax : ℕ) (hn : 1 ≤ nMax) :
    (G.truncate nMax hn).depth ≤ G.depth := by
  rw [AdditionDAG.depth_le_iff]
  intro k hk
  rw [G.truncate_nodeDepth_eq nMax hn k hk]
  rw [G.truncate_nodes] at hk
  exact G.nodeDepth_le_depth (Finset.mem_filter.mp hk).1

/-- Minimum weighted cost over all `AdditionDAG`s computing `T` (`main.tex:128`). -/
noncomputable def minWeightedDAGCost (T : Finset ℕ) (Cm Cs : ℕ) : ℕ :=
  sInf { c : ℕ | ∃ G : AdditionDAG, G.ComputesSet T ∧ G.weightedCost Cm Cs = c }

/-- Upper bound for `minWeightedDAGCost`. -/
theorem minWeightedDAGCost_le {G : AdditionDAG} {T : Finset ℕ} (hG : G.ComputesSet T)
    (Cm Cs : ℕ) :
    minWeightedDAGCost T Cm Cs ≤ G.weightedCost Cm Cs :=
  Nat.sInf_le ⟨G, hG, rfl⟩

/-- Lower-bound principle for `minWeightedDAGCost`. -/
theorem le_minWeightedDAGCost {T : Finset ℕ} {Cm Cs b : ℕ}
    (hne : ∃ G : AdditionDAG, G.ComputesSet T)
    (hb : ∀ G : AdditionDAG, G.ComputesSet T → b ≤ G.weightedCost Cm Cs) :
    b ≤ minWeightedDAGCost T Cm Cs := by
  obtain ⟨G₀, hG₀⟩ := hne
  exact le_csInf ⟨G₀.weightedCost Cm Cs, G₀, hG₀, rfl⟩ (by rintro _ ⟨G, hG, rfl⟩; exact hb G hG)

/-- Existence of an optimal `AdditionDAG` achieving `minWeightedDAGCost`. -/
theorem exists_dag_weightedCost_eq_min {T : Finset ℕ} {Cm Cs : ℕ}
    (hne : ∃ G : AdditionDAG, G.ComputesSet T) :
    ∃ G : AdditionDAG, G.ComputesSet T ∧ G.weightedCost Cm Cs = minWeightedDAGCost T Cm Cs := by
  obtain ⟨G₀, hG₀⟩ := hne
  exact Nat.sInf_mem
    (s := { c : ℕ | ∃ G : AdditionDAG, G.ComputesSet T ∧ G.weightedCost Cm Cs = c })
    ⟨G₀.weightedCost Cm Cs, G₀, hG₀, rfl⟩

/-- Minimum operation count over all `AdditionDAG`s computing `T` of depth at most `dMax`
(`main.tex:142-157`). -/
noncomputable def minDepthBoundedOps (T : Finset ℕ) (dMax : ℕ) : ℕ :=
  sInf { l : ℕ | ∃ G : AdditionDAG, G.ComputesSet T ∧ G.depth ≤ dMax ∧ G.ops = l }

/-- Upper bound for `minDepthBoundedOps`. -/
theorem minDepthBoundedOps_le {G : AdditionDAG} {T : Finset ℕ} {dMax : ℕ}
    (hG : G.ComputesSet T) (hd : G.depth ≤ dMax) :
    minDepthBoundedOps T dMax ≤ G.ops :=
  Nat.sInf_le ⟨G, hG, hd, rfl⟩

/-- Lower-bound principle for `minDepthBoundedOps`. -/
theorem le_minDepthBoundedOps {T : Finset ℕ} {dMax b : ℕ}
    (hne : ∃ G : AdditionDAG, G.ComputesSet T ∧ G.depth ≤ dMax)
    (hb : ∀ G : AdditionDAG, G.ComputesSet T → G.depth ≤ dMax → b ≤ G.ops) :
    b ≤ minDepthBoundedOps T dMax := by
  obtain ⟨G₀, hG₀, hd₀⟩ := hne
  exact le_csInf ⟨G₀.ops, G₀, hG₀, hd₀, rfl⟩ (by rintro _ ⟨G, hG, hd, rfl⟩; exact hb G hG hd)

/-- Existence of an optimal depth-bounded `AdditionDAG` achieving `minDepthBoundedOps`. -/
theorem exists_dag_depth_ops_eq_min {T : Finset ℕ} {dMax : ℕ}
    (hne : ∃ G : AdditionDAG, G.ComputesSet T ∧ G.depth ≤ dMax) :
    ∃ G : AdditionDAG, G.ComputesSet T ∧ G.depth ≤ dMax ∧
      G.ops = minDepthBoundedOps T dMax := by
  obtain ⟨G₀, hG₀, hd₀⟩ := hne
  exact Nat.sInf_mem
    (s := { l : ℕ | ∃ G : AdditionDAG, G.ComputesSet T ∧ G.depth ≤ dMax ∧ G.ops = l })
    ⟨G₀.ops, G₀, hG₀, hd₀, rfl⟩

/-! ### Section III: Index Sets, Objectives, and ILP / LP Formulations -/

/-- The integer domain $K = \{1, 2, \dots, n_r\}$ (`main.tex:86`). -/
def indexSetK (nMax : ℕ) : Finset ℕ :=
  Finset.Icc 1 nMax

/-- The non-unit integer domain $K \setminus \{1\} = \{2, \dots, n_r\}$. -/
def indexSetKGeTwo (nMax : ℕ) : Finset ℕ :=
  Finset.Icc 2 nMax

/-- Membership characterization for `indexSetK`. -/
theorem mem_indexSetK_iff {nMax k : ℕ} : k ∈ indexSetK nMax ↔ 1 ≤ k ∧ k ≤ nMax :=
  Finset.mem_Icc

/-- Explicit `Finset.Icc` form of `indexSetK`. -/
theorem indexSetK_eq_Icc (nMax : ℕ) : indexSetK nMax = Finset.Icc 1 nMax := by
  rfl

/-- Membership characterization for `indexSetKGeTwo`. -/
theorem mem_indexSetKGeTwo_iff {nMax k : ℕ} : k ∈ indexSetKGeTwo nMax ↔ 2 ≤ k ∧ k ≤ nMax :=
  Finset.mem_Icc

/-- Explicit `Finset.Icc` form of `indexSetKGeTwo`. -/
theorem indexSetKGeTwo_eq_Icc (nMax : ℕ) : indexSetKGeTwo nMax = Finset.Icc 2 nMax := by
  rfl

/-- The non-redundant pair set $P = \{(i, j) \in K \times K : i \le j,\, i + j \le n_r\}$
(`main.tex:86`). -/
def pairSetP (nMax : ℕ) : Finset (ℕ × ℕ) :=
  (indexSetK nMax ×ˢ indexSetK nMax).filter fun p ↦ p.1 ≤ p.2 ∧ p.1 + p.2 ≤ nMax

/-- Membership characterization for `pairSetP`. -/
theorem mem_pairSetP_iff {nMax : ℕ} {p : ℕ × ℕ} :
    p ∈ pairSetP nMax ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 + p.2 ≤ nMax := by
  simp only [pairSetP, Finset.mem_filter, Finset.mem_product, mem_indexSetK_iff]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨_, _⟩⟩, hle, hsum⟩
    exact ⟨h1, hle, hsum⟩
  · rintro ⟨h1, hle, hsum⟩
    exact ⟨⟨⟨h1, by omega⟩, ⟨by omega, by omega⟩⟩, hle, hsum⟩

/-- Pairs $(i, j) \in P$ summing to $k$ (`main.tex:100`). -/
def pairsSummingTo (nMax k : ℕ) : Finset (ℕ × ℕ) :=
  (pairSetP nMax).filter fun p ↦ p.1 + p.2 = k

/-- Membership characterization for `pairsSummingTo`. -/
theorem mem_pairsSummingTo_iff {nMax k : ℕ} {p : ℕ × ℕ} :
    p ∈ pairsSummingTo nMax k ↔ p ∈ pairSetP nMax ∧ p.1 + p.2 = k :=
  Finset.mem_filter

/-- Filter form of `pairsSummingTo`. -/
theorem pairsSummingTo_eq_filter (nMax k : ℕ) :
    pairsSummingTo nMax k = (pairSetP nMax).filter fun p ↦ p.1 + p.2 = k := by
  rfl

/-- Explicit filter form of `pairSetP`. -/
theorem pairSetP_eq_filter (nMax : ℕ) :
    pairSetP nMax =
      (Finset.Icc 1 nMax ×ˢ Finset.Icc 1 nMax).filter fun p ↦ p.1 ≤ p.2 ∧ p.1 + p.2 ≤ nMax := by
  rfl

/-- No pair in `pairSetP nMax` sums to `1`. -/
theorem pairsSummingTo_one_eq_empty (nMax : ℕ) : pairsSummingTo nMax 1 = ∅ := by
  ext p
  simp only [mem_pairsSummingTo_iff, mem_pairSetP_iff, Finset.notMem_empty, iff_false]
  omega

/-- Primary ILP objective $\sum_{(i,j) \in P} y_{i,j}$ (`main.tex:90`). -/
def ilpObjY (nMax : ℕ) (y : ℕ × ℕ → ℕ) : ℕ :=
  ∑ p ∈ pairSetP nMax, y p

/-- Sum formula for `ilpObjY`. -/
theorem ilpObjY_eq_sum (nMax : ℕ) (y : ℕ × ℕ → ℕ) :
    ilpObjY nMax y = ∑ p ∈ pairSetP nMax, y p := by
  rfl

/-- Equivalent node-count objective $\sum_{k \in K} x_k$ (`main.tex:94`). -/
def ilpObjX (nMax : ℕ) (x : ℕ → ℕ) : ℕ :=
  ∑ k ∈ indexSetK nMax, x k

/-- Sum formula for `ilpObjX`. -/
theorem ilpObjX_eq_sum (nMax : ℕ) (x : ℕ → ℕ) :
    ilpObjX nMax x = ∑ k ∈ indexSetK nMax, x k := by
  rfl

/-- Number of multipliers $N_m = \sum_{(i,j) \in P : i \neq j} y_{i,j}$ (`main.tex:136`). -/
def ilpNumMultipliers (nMax : ℕ) (y : ℕ × ℕ → ℕ) : ℕ :=
  ∑ p ∈ (pairSetP nMax).filter fun p ↦ p.1 ≠ p.2, y p

/-- Sum formula for `ilpNumMultipliers`. -/
theorem ilpNumMultipliers_eq_sum (nMax : ℕ) (y : ℕ × ℕ → ℕ) :
    ilpNumMultipliers nMax y = ∑ p ∈ (pairSetP nMax).filter fun p ↦ p.1 ≠ p.2, y p := by
  rfl

/-- Number of squarers $N_s = \sum_{(i,j) \in P : i = j} y_{i,j}$ (`main.tex:137`). -/
def ilpNumSquarers (nMax : ℕ) (y : ℕ × ℕ → ℕ) : ℕ :=
  ∑ p ∈ (pairSetP nMax).filter fun p ↦ p.1 = p.2, y p

/-- Sum formula for `ilpNumSquarers`. -/
theorem ilpNumSquarers_eq_sum (nMax : ℕ) (y : ℕ × ℕ → ℕ) :
    ilpNumSquarers nMax y = ∑ p ∈ (pairSetP nMax).filter fun p ↦ p.1 = p.2, y p := by
  rfl

/-- Weighted ILP objective $C_m N_m + C_s N_s$ (`main.tex:128`). -/
def ilpWeightedCost (nMax Cm Cs : ℕ) (y : ℕ × ℕ → ℕ) : ℕ :=
  Cm * ilpNumMultipliers nMax y + Cs * ilpNumSquarers nMax y

/-- Formula for `ilpWeightedCost`. -/
theorem ilpWeightedCost_eq (nMax Cm Cs : ℕ) (y : ℕ × ℕ → ℕ) :
    ilpWeightedCost nMax Cm Cs y = Cm * ilpNumMultipliers nMax y + Cs * ilpNumSquarers nMax y := by
  rfl

/-- Linear-relaxation objective $\sum_{(i,j) \in P} y_{i,j}$ over `ℝ`. -/
def lpObjY (nMax : ℕ) (y : ℕ × ℕ → ℝ) : ℝ :=
  ∑ p ∈ pairSetP nMax, y p

/-- Sum formula for `lpObjY`. -/
theorem lpObjY_eq_sum (nMax : ℕ) (y : ℕ × ℕ → ℝ) :
    lpObjY nMax y = ∑ p ∈ pairSetP nMax, y p := by
  rfl

/-- Linear-relaxation node-count objective $\sum_{k \in K} x_k$ over `ℝ`. -/
def lpObjX (nMax : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ k ∈ indexSetK nMax, x k

/-- Sum formula for `lpObjX`. -/
theorem lpObjX_eq_sum (nMax : ℕ) (x : ℕ → ℝ) :
    lpObjX nMax x = ∑ k ∈ indexSetK nMax, x k := by
  rfl

private theorem cast_sum_real {α : Type*} (s : Finset α) (f : α → ℕ) :
    ((∑ a ∈ s, f a : ℕ) : ℝ) = ∑ a ∈ s, (f a : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

/-- Cast identity connecting `ilpObjY` and `lpObjY`. -/
theorem ilpObjY_cast_eq_lpObjY (nMax : ℕ) (y : ℕ × ℕ → ℕ) :
    (ilpObjY nMax y : ℝ) = lpObjY nMax (fun p ↦ (y p : ℝ)) := by
  rw [ilpObjY_eq_sum, lpObjY_eq_sum]
  exact cast_sum_real _ _

/-- Literal Basic ILP constraints from `main.tex:86-115` with Eq. (3) quantified over all
$k \in K = \{1, \dots, n_r\}$ (shown in `BasicILP.lean` to force $x_k = 0$ for all $k \in K$
and hence to be infeasible for every nonempty target set $T \subseteq K$). -/
structure IsLiteralBasicILPFeasible (nMax : ℕ) (T : Finset ℕ)
    (x : ℕ → ℕ) (y : ℕ × ℕ → ℕ) : Prop where
  /-- Binary constraint $x_k \in \{0, 1\}$ for all $k \in K$. -/
  x_binary : ∀ k ∈ indexSetK nMax, x k ≤ 1
  /-- Binary constraint $y_{i,j} \in \{0, 1\}$ for all $(i, j) \in P$. -/
  y_binary : ∀ p ∈ pairSetP nMax, y p ≤ 1
  /-- Literal Eq. (3) (`main.tex:100`): $\sum_{(i,j) \in P : i+j = k} y_{i,j} = x_k$ for all
  $k \in K$. -/
  gen_eq : ∀ k ∈ indexSetK nMax, ∑ p ∈ pairsSummingTo nMax k, y p = x k
  /-- Availability constraint $y_{i,j} \le x_i$ (`main.tex:104`). -/
  avail_fst : ∀ p ∈ pairSetP nMax, y p ≤ x p.1
  /-- Availability constraint $y_{i,j} \le x_j$ (`main.tex:108`). -/
  avail_snd : ∀ p ∈ pairSetP nMax, y p ≤ x p.2
  /-- Target coverage $x_k = 1$ for all $k \in T$ (`main.tex:114`). -/
  target_eq : ∀ k ∈ T, x k = 1

/-- Repaired Basic ILP constraints (`main.tex:86-115`): fixes the initial input $x_1 = 1$ and
quantifies Eq. (3) over $k \in K \setminus \{1\} = \{2, \dots, n_r\}$. -/
structure IsBasicILPFeasible (nMax : ℕ) (T : Finset ℕ)
    (x : ℕ → ℕ) (y : ℕ × ℕ → ℕ) : Prop where
  /-- Binary constraint $x_k \in \{0, 1\}$ for all $k \in K$. -/
  x_binary : ∀ k ∈ indexSetK nMax, x k ≤ 1
  /-- Binary constraint $y_{i,j} \in \{0, 1\}$ for all $(i, j) \in P$. -/
  y_binary : ∀ p ∈ pairSetP nMax, y p ≤ 1
  /-- The initial input $1$ is present in the addition sequence: $x_1 = 1$. -/
  x_one : x 1 = 1
  /-- Repaired Eq. (3): $\sum_{(i,j) \in P : i+j = k} y_{i,j} = x_k$ for all $2 \le k \le n_r$. -/
  gen_eq : ∀ k ∈ indexSetKGeTwo nMax, ∑ p ∈ pairsSummingTo nMax k, y p = x k
  /-- Availability constraint $y_{i,j} \le x_i$ (`main.tex:104`). -/
  avail_fst : ∀ p ∈ pairSetP nMax, y p ≤ x p.1
  /-- Availability constraint $y_{i,j} \le x_j$ (`main.tex:108`). -/
  avail_snd : ∀ p ∈ pairSetP nMax, y p ≤ x p.2
  /-- Target coverage $x_k = 1$ for all $k \in T$ (`main.tex:114`). -/
  target_eq : ∀ k ∈ T, x k = 1

/-- Literal proposed cut (`main.tex:119`): $\sum_{m = \lceil k/2 \rceil}^{k-1} x_m \ge 1$ for
all $k \in K$ (empty sum at $k = 1$). -/
def SatisfiesLiteralCut (nMax : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ k ∈ indexSetK nMax, 1 ≤ ∑ m ∈ Finset.Icc ((k + 1) / 2) (k - 1), x m

/-- Repaired proposed cut (`main.tex:119`): $\sum_{m = \lceil k/2 \rceil}^{k-1} x_m \ge 1$ for
all $k \in K \setminus \{1\} = \{2, \dots, n_r\}$. -/
def SatisfiesCut (nMax : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ k ∈ indexSetKGeTwo nMax, 1 ≤ ∑ m ∈ Finset.Icc ((k + 1) / 2) (k - 1), x m

/-- Characterization of `SatisfiesLiteralCut`. -/
theorem satisfiesLiteralCut_iff (nMax : ℕ) (x : ℕ → ℕ) :
    SatisfiesLiteralCut nMax x ↔
      ∀ k ∈ indexSetK nMax, 1 ≤ ∑ m ∈ Finset.Icc ((k + 1) / 2) (k - 1), x m := Iff.rfl

/-- Characterization of `SatisfiesCut`. -/
theorem satisfiesCut_iff (nMax : ℕ) (x : ℕ → ℕ) :
    SatisfiesCut nMax x ↔
      ∀ k ∈ indexSetKGeTwo nMax, 1 ≤ ∑ m ∈ Finset.Icc ((k + 1) / 2) (k - 1), x m := Iff.rfl

/-- Continuous linear programming relaxation of the repaired Basic ILP (`main.tex:122`). -/
structure IsBasicLPFeasible (nMax : ℕ) (T : Finset ℕ)
    (x : ℕ → ℝ) (y : ℕ × ℕ → ℝ) : Prop where
  /-- Nonnegativity $0 \le x_k$ for all $k \in K$. -/
  x_nonneg : ∀ k ∈ indexSetK nMax, 0 ≤ x k
  /-- Upper bound $x_k \le 1$ for all $k \in K$. -/
  x_le_one : ∀ k ∈ indexSetK nMax, x k ≤ 1
  /-- Nonnegativity $0 \le y_{i,j}$ for all $(i, j) \in P$. -/
  y_nonneg : ∀ p ∈ pairSetP nMax, 0 ≤ y p
  /-- Upper bound $y_{i,j} \le 1$ for all $(i, j) \in P$. -/
  y_le_one : ∀ p ∈ pairSetP nMax, y p ≤ 1
  /-- Initial input $x_1 = 1$. -/
  x_one : x 1 = 1
  /-- Generation equality $\sum_{(i,j) \in P : i+j = k} y_{i,j} = x_k$ for $2 \le k \le n_r$. -/
  gen_eq : ∀ k ∈ indexSetKGeTwo nMax, ∑ p ∈ pairsSummingTo nMax k, y p = x k
  /-- Availability $y_{i,j} \le x_i$. -/
  avail_fst : ∀ p ∈ pairSetP nMax, y p ≤ x p.1
  /-- Availability $y_{i,j} \le x_j$. -/
  avail_snd : ∀ p ∈ pairSetP nMax, y p ≤ x p.2
  /-- Target coverage $x_k = 1$ for $k \in T$. -/
  target_eq : ∀ k ∈ T, x k = 1

/-- Repaired cut inequality in the continuous LP relaxation (`main.tex:119, 122`). -/
def SatisfiesLPCut (nMax : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ k ∈ indexSetKGeTwo nMax, (1 : ℝ) ≤ ∑ m ∈ Finset.Icc ((k + 1) / 2) (k - 1), x m

/-- Characterization of `SatisfiesLPCut`. -/
theorem satisfiesLPCut_iff (nMax : ℕ) (x : ℕ → ℝ) :
    SatisfiesLPCut nMax x ↔
      ∀ k ∈ indexSetKGeTwo nMax, (1 : ℝ) ≤ ∑ m ∈ Finset.Icc ((k + 1) / 2) (k - 1), x m := Iff.rfl

/-- Every feasible integer solution casts to a feasible solution of the LP relaxation. -/
theorem IsBasicILPFeasible.toLP {nMax : ℕ} {T : Finset ℕ} {x : ℕ → ℕ} {y : ℕ × ℕ → ℕ}
    (h : IsBasicILPFeasible nMax T x y) :
    IsBasicLPFeasible nMax T (fun k ↦ (x k : ℝ)) (fun p ↦ (y p : ℝ)) where
  x_nonneg := fun k _ ↦ Nat.cast_nonneg _
  x_le_one := fun k hk ↦ by exact_mod_cast h.x_binary k hk
  y_nonneg := fun p _ ↦ Nat.cast_nonneg _
  y_le_one := fun p hp ↦ by exact_mod_cast h.y_binary p hp
  x_one := by exact_mod_cast h.x_one
  gen_eq := fun k hk ↦ by
    rw [← cast_sum_real]
    exact congrArg Nat.cast (h.gen_eq k hk)
  avail_fst := fun p hp ↦ by exact_mod_cast h.avail_fst p hp
  avail_snd := fun p hp ↦ by exact_mod_cast h.avail_snd p hp
  target_eq := fun k hk ↦ by exact_mod_cast h.target_eq k hk

/-- Integer cut satisfaction casts to LP cut satisfaction. -/
theorem SatisfiesCut.toLP {nMax : ℕ} {x : ℕ → ℕ} (h : SatisfiesCut nMax x) :
    SatisfiesLPCut nMax (fun k ↦ (x k : ℝ)) := fun k hk ↦ by
  change (1 : ℝ) ≤ ∑ m ∈ Finset.Icc ((k + 1) / 2) (k - 1), (x m : ℝ)
  rw [← cast_sum_real]
  exact_mod_cast h k hk

/-- Depth-constrained ILP formulation (`main.tex:142-157`): extends `IsBasicILPFeasible` with
integer depth variables $d_k$ ($d_1 = 0$, $0 \le d_k \le d_{\max} x_k$ for $2 \le k \le n_r$)
and the big-$M$ precedence inequalities (`main.tex:146, 150`). -/
structure IsDepthILPFeasible (nMax dMax : ℕ) (T : Finset ℕ)
    (x : ℕ → ℕ) (y : ℕ × ℕ → ℕ) (d : ℕ → ℤ) : Prop where
  /-- The underlying `(x, y)` is feasible for the repaired Basic ILP. -/
  basic : IsBasicILPFeasible nMax T x y
  /-- Depth variables are nonnegative on $K$. -/
  d_nonneg : ∀ k ∈ indexSetK nMax, 0 ≤ d k
  /-- Depth of the input `1` is `0` (`main.tex:144`). -/
  d_one : d 1 = 0
  /-- Big-$M$ depth inequality for the first summand (`main.tex:146`). -/
  depth_fst : ∀ k ∈ indexSetK nMax, ∀ p ∈ pairsSummingTo nMax k,
    d p.1 ≤ d k + (1 - (y p : ℤ)) * ((dMax : ℤ) + 1) - 1
  /-- Big-$M$ depth inequality for the second summand (`main.tex:150`). -/
  depth_snd : ∀ k ∈ indexSetK nMax, ∀ p ∈ pairsSummingTo nMax k,
    d p.2 ≤ d k + (1 - (y p : ℤ)) * ((dMax : ℤ) + 1) - 1
  /-- Upper bound and unused-variable zeroing $d_k \le d_{\max} x_k$ (`main.tex:156`). -/
  d_le_dMax_mul_x : ∀ k ∈ indexSetKGeTwo nMax, d k ≤ (dMax : ℤ) * (x k : ℤ)

/-- Literal depth lower bound (`main.tex:160-162`): $x_k d_{\min} \le d_k$ for all $k \in K$
with global constant $d_{\min} = \lceil \log_2 n_r \rceil$. -/
def SatisfiesLiteralDepthLowerBound (nMax : ℕ) (x : ℕ → ℕ) (d : ℕ → ℤ) : Prop :=
  ∀ k ∈ indexSetK nMax, (x k : ℤ) * (Nat.clog 2 nMax : ℤ) ≤ d k

/-- Literal depth lower bound restricted to $2 \le k \le n_r$, still using the global constant
$d_{\min} = \lceil \log_2 n_r \rceil$. -/
def SatisfiesLiteralDepthLowerBoundGeTwo (nMax : ℕ) (x : ℕ → ℕ) (d : ℕ → ℤ) : Prop :=
  ∀ k ∈ indexSetKGeTwo nMax, (x k : ℤ) * (Nat.clog 2 nMax : ℤ) ≤ d k

/-- Repaired per-term depth lower bound (`main.tex:160-162`):
$x_k \lceil \log_2 k \rceil \le d_k$ for all $k \in K$. -/
def SatisfiesDepthLowerBound (nMax : ℕ) (x : ℕ → ℕ) (d : ℕ → ℤ) : Prop :=
  ∀ k ∈ indexSetK nMax, (x k : ℤ) * (Nat.clog 2 k : ℤ) ≤ d k

/-- Characterization of `SatisfiesLiteralDepthLowerBound`. -/
theorem satisfiesLiteralDepthLowerBound_iff (nMax : ℕ) (x : ℕ → ℕ) (d : ℕ → ℤ) :
    SatisfiesLiteralDepthLowerBound nMax x d ↔
      ∀ k ∈ indexSetK nMax, (x k : ℤ) * (Nat.clog 2 nMax : ℤ) ≤ d k := Iff.rfl

/-- Characterization of `SatisfiesLiteralDepthLowerBoundGeTwo`. -/
theorem satisfiesLiteralDepthLowerBoundGeTwo_iff (nMax : ℕ) (x : ℕ → ℕ) (d : ℕ → ℤ) :
    SatisfiesLiteralDepthLowerBoundGeTwo nMax x d ↔
      ∀ k ∈ indexSetKGeTwo nMax, (x k : ℤ) * (Nat.clog 2 nMax : ℤ) ≤ d k := Iff.rfl

/-- Characterization of `SatisfiesDepthLowerBound`. -/
theorem satisfiesDepthLowerBound_iff (nMax : ℕ) (x : ℕ → ℕ) (d : ℕ → ℤ) :
    SatisfiesDepthLowerBound nMax x d ↔
      ∀ k ∈ indexSetK nMax, (x k : ℤ) * (Nat.clog 2 k : ℤ) ≤ d k := Iff.rfl

end

end Papers.arxiv_2306_15002
