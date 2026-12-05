module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Rafael C. S.
   Schouery, "Solving Cutting Stock Problems via an Extended Ryan-Foster Branching Scheme and
   Fast Column Generation", arXiv:2308.03595, https://arxiv.org/abs/2308.03595. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cutting Stock Core Formulations, Weak SRIs, Dual LM, and Ryan-Foster Affinity

Core mathematical definitions and foundational theorems for Section 2 (`sec::prem`) of
`article.tex` (`arXiv:2308.03595`):

1. **CSP instances, conflict specifications, and valid patterns**:
   `CspInstance`, `ConflictSpec` (combining an off-diagonal `SimpleGraph` with self-conflicts),
   `CspPattern`, `IsValidPattern`, `ValidPattern`, and `patternWaste`.
2. **Set Covering Formulation (SCF), Weak Subset-Row Inequalities (SRI), and Dual of LM**:
   `IsScfIntFeasible`, `IsScfExactIntFeasible`, `sriTriples`, `sriPatterns`,
   `scfMatrix`, `scfRhs`, `IsLmPrimalFeasible`, `IsLmDualFeasible`, `lmDualObj`,
   `reducedCost`, weak/strong duality bridges via `LinearProgramming.IsIneqPrimalFeasible` and
   `LinearProgramming.IsIneqDualFeasible`, exact-cover validity of weak SRIs, and Rank-1 CG
   closure membership via `elemCGClosure`.
3. **Extended Ryan-Foster affinity**:
   `affinity`, Vance et al. (1994) binary Ryan-Foster integrality theorem, and a concrete
   non-binary CSP counterexample showing all affinities can be integral on a fractional solution.

## Main declarations

- `Papers.arxiv_2308_03595.CspInstance`, `Papers.arxiv_2308_03595.ConflictSpec`,
  `Papers.arxiv_2308_03595.CspPattern`, `Papers.arxiv_2308_03595.IsValidPattern`,
  `Papers.arxiv_2308_03595.ValidPattern`, `Papers.arxiv_2308_03595.patternWaste`.
- `Papers.arxiv_2308_03595.sriTriples`, `Papers.arxiv_2308_03595.sriPatterns`,
  `Papers.arxiv_2308_03595.IsLmPrimalFeasible`, `Papers.arxiv_2308_03595.IsLmDualFeasible`,
  `Papers.arxiv_2308_03595.lmDualObj`, `Papers.arxiv_2308_03595.reducedCost`,
  `Papers.arxiv_2308_03595.lm_weak_duality`, `Papers.arxiv_2308_03595.lm_strong_duality`,
  `Papers.arxiv_2308_03595.sri_valid_of_exactIntFeasible`.
- `Papers.arxiv_2308_03595.affinity`,
  `Papers.arxiv_2308_03595.exists_nonInt_affinity_of_binary_fractional`,
  `Papers.arxiv_2308_03595.exists_nonBinary_fractional_with_int_affinity`.

## Source correspondence

- `article.tex:126-135`: `CspInstance`, `ConflictSpec`, `CspPattern`, `IsValidPattern`,
  `IsScfIntFeasible`.
- `article.tex:136-142` (`eq::cuts`): `sriTriples`, `sriPatterns`,
  `sri_valid_of_exactIntFeasible`, `sri_le_one_of_mem_elemCGClosure`.
- `article.tex:144-154`: `IsLmPrimalFeasible`, `IsLmDualFeasible`, `lmDualObj`, `reducedCost`,
  `lm_weak_duality`, `lm_strong_duality`.
- `article.tex:163-168` (`sec::scheme`): `affinity`,
  `exists_nonInt_affinity_of_binary_fractional`,
  `exists_nonBinary_fractional_with_int_affinity`.

## Formalization notes

- In `article.tex:146`, the dual objective of `LM` omits the demand weights `d_i` (writing
  `\sum \pi_i + \sum \rho_T` instead of `\sum d_i \pi_i + \sum \rho_T`). Witnessed by
  `lm_dualObj_without_demand_unsound` and repaired in `lmDualObj`.
- In `article.tex:136`, `\mathcal{P}(T)` writes `P \in \mathcal{T}` as a typographical slip for
  `P \in \mathcal{P}`.
-/

public section

namespace Papers.arxiv_2308_03595

open scoped Matrix

/-! ### 1. CSP Instances, Conflict Specifications, and Valid Patterns -/

section CoreStructures

/-- A one-dimensional Cutting Stock Problem instance over item index type `ι` with stock roll
capacity `capacity`, positive item sizes `size`, and item demands `demand`. -/
@[ext]
structure CspInstance (ι : Type*) where
  /-- Stock roll capacity `W > 0`. -/
  capacity : ℕ
  /-- Size `w_i` of each item `i`. -/
  size : ι → ℕ
  /-- Demand `d_i` of each item `i`. -/
  demand : ι → ℕ
  /-- Positivity of stock roll capacity `W`. -/
  cap_pos : 0 < capacity
  /-- Positivity of every item size `w_i`. -/
  size_pos : ∀ i, 0 < size i
  /-- Every item fits inside a stock roll (`w_i ≤ W`). -/
  size_le : ∀ i, size i ≤ capacity

/-- Symmetric conflict specification on item type `ι`, separating off-diagonal conflicts
(`SimpleGraph ι`) from self-conflicts forbidding two copies of the same item in one pattern. -/
@[ext]
structure ConflictSpec (ι : Type*) where
  /-- Off-diagonal conflict graph `G`. -/
  graph : SimpleGraph ι
  /-- Items conflicting with themselves (allowing at most one copy per pattern). -/
  selfConflict : Set ι

/-- A cutting pattern on `ι`, recording the nonnegative integer multiplicity `count i` of each
item `i` in the roll. -/
@[ext]
structure CspPattern (ι : Type*) where
  /-- Number of copies `a_i^P` of item `i` in the pattern. -/
  count : ι → ℕ

variable {ι : Type*}

/-- The empty conflict specification with no edges and no self-conflicts. -/
def ConflictSpec.empty (ι : Type*) : ConflictSpec ι where
  graph := ⊥
  selfConflict := ∅

@[simp]
lemma ConflictSpec.empty_graph (ι : Type*) : (ConflictSpec.empty ι).graph = ⊥ := by rfl

@[simp]
lemma ConflictSpec.empty_selfConflict (ι : Type*) :
    (ConflictSpec.empty ι).selfConflict = ∅ := by rfl

/-- Two items `i, j` are in conflict under `C` if either `i = j ∈ C.selfConflict` or `i ≠ j` and
`C.graph.Adj i j`. -/
def ConflictSpec.HasConflict (C : ConflictSpec ι) (i j : ι) : Prop :=
  (i = j ∧ i ∈ C.selfConflict) ∨ (i ≠ j ∧ C.graph.Adj i j)

lemma ConflictSpec.hasConflict_def (C : ConflictSpec ι) (i j : ι) :
    C.HasConflict i j = ((i = j ∧ i ∈ C.selfConflict) ∨ (i ≠ j ∧ C.graph.Adj i j)) := by rfl

@[simp]
lemma ConflictSpec.hasConflict_self_iff (C : ConflictSpec ι) (i : ι) :
    C.HasConflict i i ↔ i ∈ C.selfConflict := by
  simp [ConflictSpec.hasConflict_def]

lemma ConflictSpec.hasConflict_iff_of_ne (C : ConflictSpec ι) {i j : ι} (hij : i ≠ j) :
    C.HasConflict i j ↔ C.graph.Adj i j := by
  simp [ConflictSpec.hasConflict_def, hij]

/-- Conflict symmetry: `C.HasConflict i j ↔ C.HasConflict j i`. -/
theorem ConflictSpec.hasConflict_symm {C : ConflictSpec ι} {i j : ι} :
    C.HasConflict i j → C.HasConflict j i := by
  rw [ConflictSpec.hasConflict_def, ConflictSpec.hasConflict_def]
  rintro (⟨rfl, hi⟩ | ⟨hij, hadj⟩)
  · exact Or.inl ⟨rfl, hi⟩
  · exact Or.inr ⟨hij.symm, hadj.symm⟩

/-- Total item weight `∑ i, P.count i * inst.size i` packed into pattern `P`. -/
def patternWeight [Fintype ι] (inst : CspInstance ι) (P : CspPattern ι) : ℕ :=
  ∑ i : ι, P.count i * inst.size i

lemma patternWeight_def [Fintype ι] (inst : CspInstance ι) (P : CspPattern ι) :
    patternWeight inst P = ∑ i : ι, P.count i * inst.size i := by rfl

@[simp]
lemma patternWeight_apply [Fintype ι] (inst : CspInstance ι) (P : CspPattern ι) :
    patternWeight inst P = ∑ i : ι, P.count i * inst.size i := by rfl

/-- Waste `W - ∑ i, a_i^P w_i` of pattern `P` with respect to `inst`. -/
def patternWaste [Fintype ι] (inst : CspInstance ι) (P : CspPattern ι) : ℕ :=
  inst.capacity - patternWeight inst P

lemma patternWaste_def [Fintype ι] (inst : CspInstance ι) (P : CspPattern ι) :
    patternWaste inst P = inst.capacity - patternWeight inst P := by rfl

/-- Total size `W_sum = ∑ i, d_i w_i` of all demanded items in `inst`. -/
def totalSize [Fintype ι] (inst : CspInstance ι) : ℕ :=
  ∑ i : ι, inst.demand i * inst.size i

lemma totalSize_def [Fintype ι] (inst : CspInstance ι) :
    totalSize inst = ∑ i : ι, inst.demand i * inst.size i := by rfl

/-- Validity of pattern `P` for `(inst, C)`: weight fits within capacity, multiplicities respect
`demand`, distinct conflicting items do not coexist, and self-conflicting items appear at most
once. -/
def IsValidPattern [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (P : CspPattern ι) : Prop :=
  patternWeight inst P ≤ inst.capacity ∧
    (∀ i, P.count i ≤ inst.demand i) ∧
    (∀ i j, i ≠ j → C.graph.Adj i j → P.count i = 0 ∨ P.count j = 0) ∧
    (∀ i ∈ C.selfConflict, P.count i ≤ 1)

lemma isValidPattern_def [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (P : CspPattern ι) :
    IsValidPattern inst C P =
      (patternWeight inst P ≤ inst.capacity ∧
        (∀ i, P.count i ≤ inst.demand i) ∧
        (∀ i j, i ≠ j → C.graph.Adj i j → P.count i = 0 ∨ P.count j = 0) ∧
        (∀ i ∈ C.selfConflict, P.count i ≤ 1)) := by rfl

@[simp]
lemma isValidPattern_iff [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    {P : CspPattern ι} :
    IsValidPattern inst C P ↔
      (patternWeight inst P ≤ inst.capacity ∧
        (∀ i, P.count i ≤ inst.demand i) ∧
        (∀ i j, i ≠ j → C.graph.Adj i j → P.count i = 0 ∨ P.count j = 0) ∧
        (∀ i ∈ C.selfConflict, P.count i ≤ 1)) := by
  rw [isValidPattern_def]

/-- Type of valid patterns for `(inst, C)`. -/
@[expose]
def ValidPattern [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι) : Type _ :=
  {P : CspPattern ι // IsValidPattern inst C P}

@[ext]
theorem ValidPattern.ext [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    {P Q : ValidPattern inst C} (h : P.1 = Q.1) : P = Q :=
  Subtype.ext h

theorem patternWeight_add_waste_eq [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    {P : CspPattern ι} (hP : IsValidPattern inst C P) :
    patternWeight inst P + patternWaste inst P = inst.capacity := by
  rw [patternWaste_def]
  exact Nat.add_sub_cancel' ((isValidPattern_iff.mp hP).1)

/-- The singleton pattern containing one copy of item `i`. -/
def singletonPattern [DecidableEq ι] (i : ι) : CspPattern ι :=
  ⟨fun j ↦ if j = i then 1 else 0⟩

lemma singletonPattern_count [DecidableEq ι] (i j : ι) :
    (singletonPattern i).count j = if j = i then 1 else 0 := by rfl

@[simp]
lemma singletonPattern_count_self [DecidableEq ι] (i : ι) :
    (singletonPattern i).count i = 1 := by
  simp [singletonPattern_count]

lemma singletonPattern_count_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) :
    (singletonPattern i).count j = 0 := by
  simp [singletonPattern_count, h]

/-- If `inst.demand i ≥ 1`, the singleton pattern `{i}` is valid under any conflict spec `C`. -/
theorem isValidPattern_singleton [Fintype ι] [DecidableEq ι] {inst : CspInstance ι}
    (C : ConflictSpec ι) {i : ι} (hdi : 1 ≤ inst.demand i) :
    IsValidPattern inst C (singletonPattern i) := by
  rw [isValidPattern_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [singletonPattern_count, inst.size_le i]
  · intro j; simp only [singletonPattern_count]; split_ifs with h
    · exact h ▸ hdi
    · exact Nat.zero_le _
  · intro a b hab _; simp only [singletonPattern_count]; split_ifs with ha hb
    · exact absurd (ha.trans hb.symm) hab
    · right; rfl
    · left; rfl
    · left; rfl
  · intro a _; simp only [singletonPattern_count]; split_ifs <;> omega

/-- Every valid pattern bounded by `inst.demand` injects into `∀ i, Fin (inst.demand i + 1)`, so
`ValidPattern inst C` is finite. -/
noncomputable scoped instance instFiniteValidPattern [Fintype ι] (inst : CspInstance ι)
    (C : ConflictSpec ι) : Finite (ValidPattern inst C) := by
  let f : ValidPattern inst C → (∀ i : ι, Fin (inst.demand i + 1)) :=
    fun P i ↦ ⟨P.1.count i, Nat.lt_succ_of_le (P.2.2.1 i)⟩
  refine Finite.of_injective f fun P Q hPQ ↦ ?_
  ext i
  have hi := congr_fun hPQ i
  exact congrArg Fin.val hi

/-- Noncomputable `Fintype` instance on `ValidPattern inst C`. -/
noncomputable scoped instance instFintypeValidPattern [Fintype ι] (inst : CspInstance ι)
    (C : ConflictSpec ι) : Fintype (ValidPattern inst C) :=
  Fintype.ofFinite (ValidPattern inst C)

end CoreStructures

/-! ### 2. Weak SRIs, Set Covering Master Problem (M / LM), and Dual LP -/

section MasterAndDual

variable {ι : Type*}

/-- Set `T` of all triples `T ⊆ ι` of items with unitary demand (`d_i = 1`). -/
def sriTriples [Fintype ι] (inst : CspInstance ι) : Finset (Finset ι) :=
  Finset.univ.filter fun T : Finset ι ↦ T.card = 3 ∧ ∀ i ∈ T, inst.demand i = 1

lemma sriTriples_def [Fintype ι] (inst : CspInstance ι) :
    sriTriples inst =
      Finset.univ.filter fun T : Finset ι ↦ T.card = 3 ∧ ∀ i ∈ T, inst.demand i = 1 := by rfl

@[simp]
lemma mem_sriTriples_iff [Fintype ι] {inst : CspInstance ι} {T : Finset ι} :
    T ∈ sriTriples inst ↔ T.card = 3 ∧ ∀ i ∈ T, inst.demand i = 1 := by
  simp [sriTriples_def]

/-- Predicate `P ∈ P(T)` expressing that pattern `P` uses at least two items from triple `T`. -/
def sriPatterns (T : Finset ι) (P : CspPattern ι) : Prop :=
  2 ≤ (T.filter fun i ↦ 0 < P.count i).card

lemma sriPatterns_def (T : Finset ι) (P : CspPattern ι) :
    sriPatterns T P = (2 ≤ (T.filter fun i ↦ 0 < P.count i).card) := by rfl

@[simp]
lemma sriPatterns_iff {T : Finset ι} {P : CspPattern ι} :
    sriPatterns T P ↔ 2 ≤ (T.filter fun i ↦ 0 < P.count i).card := by
  rw [sriPatterns_def]

/-- Scoped decidability instance for `sriPatterns T P`. -/
scoped instance instDecidableSriPatterns (T : Finset ι) (P : CspPattern ι) :
    Decidable (sriPatterns T P) :=
  inferInstanceAs (Decidable (2 ≤ (T.filter fun i ↦ 0 < P.count i).card))

/-- When `∀ i ∈ T, P.count i ≤ 1`, `(T.filter (0 < P.count ·)).card = ∑ i ∈ T, P.count i`. -/
theorem card_filter_sri_eq_sum {T : Finset ι} {P : CspPattern ι}
    (h1 : ∀ i ∈ T, P.count i ≤ 1) :
    (T.filter fun i ↦ 0 < P.count i).card = ∑ i ∈ T, P.count i := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle := h1 i hi
  split_ifs with hpos <;> omega

/-- Integer feasibility for SCF (1)–(3) with active SRI cuts `cuts`. -/
def IsScfIntFeasible [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (x : ValidPattern inst C → ℕ) : Prop :=
  (∀ i, inst.demand i ≤ ∑ P : ValidPattern inst C, P.1.count i * x P) ∧
    (∀ T ∈ cuts, ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then x P else 0) ≤ 1)

lemma isScfIntFeasible_def [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (x : ValidPattern inst C → ℕ) :
    IsScfIntFeasible inst C cuts x =
      ((∀ i, inst.demand i ≤ ∑ P : ValidPattern inst C, P.1.count i * x P) ∧
        (∀ T ∈ cuts, ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then x P else 0) ≤ 1)) := by
  rfl

/-- Exact-coverage integer feasibility (`= d_i` instead of `≥ d_i`) for Set Partitioning. -/
def IsScfExactIntFeasible [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (x : ValidPattern inst C → ℕ) : Prop :=
  ∀ i, ∑ P : ValidPattern inst C, P.1.count i * x P = inst.demand i

lemma isScfExactIntFeasible_def [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (x : ValidPattern inst C → ℕ) :
    IsScfExactIntFeasible inst C x =
      (∀ i, ∑ P : ValidPattern inst C, P.1.count i * x P = inst.demand i) := by rfl

/-- Objective value `∑ P, x P` of an integer solution `x`. -/
noncomputable def scfIntObj [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    (x : ValidPattern inst C → ℕ) : ℕ :=
  ∑ P : ValidPattern inst C, x P

lemma scfIntObj_def [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    (x : ValidPattern inst C → ℕ) :
    scfIntObj x = ∑ P : ValidPattern inst C, x P := by rfl

/-- **Weak SRI validity for exact-coverage integer solutions**: for every `T ∈ sriTriples inst`
and every exact-coverage integer solution `x`, `∑_{P ∈ P(T)} x_P ≤ 1`. -/
theorem sri_valid_of_exactIntFeasible [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    {x : ValidPattern inst C → ℕ} (hx : IsScfExactIntFeasible inst C x)
    {T : Finset ι} (hT : T ∈ sriTriples inst) :
    ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then x P else 0) ≤ 1 := by
  rw [mem_sriTriples_iff] at hT
  have hsumT : ∑ i ∈ T, ∑ P : ValidPattern inst C, P.1.count i * x P = 3 := by
    calc ∑ i ∈ T, ∑ P : ValidPattern inst C, P.1.count i * x P
        = ∑ i ∈ T, inst.demand i := Finset.sum_congr rfl fun i _ ↦ hx i
      _ = ∑ _i ∈ T, 1 := Finset.sum_congr rfl fun i hi ↦ hT.2 i hi
      _ = 3 := by simp [hT.1]
  rw [Finset.sum_comm] at hsumT
  have hterm : ∀ P : ValidPattern inst C,
      (if sriPatterns T P.1 then 2 * x P else 0) ≤
        ∑ i ∈ T, P.1.count i * x P := fun P ↦ by
    split_ifs with hsri
    · have h1 : ∀ i ∈ T, P.1.count i ≤ 1 := fun i hi ↦ (hT.2 i hi) ▸ P.2.2.1 i
      have hcard : 2 ≤ ∑ i ∈ T, P.1.count i := by
        rw [← card_filter_sri_eq_sum h1]; exact hsri
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right (x P) hcard
    · exact Nat.zero_le _
  have h2 : 2 * ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then x P else 0) ≤ 3 := by
    rw [Finset.mul_sum]
    calc ∑ P : ValidPattern inst C, 2 * (if sriPatterns T P.1 then x P else 0)
        = ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then 2 * x P else 0) := by
            refine Finset.sum_congr rfl fun P _ ↦ ?_; split_ifs <;> simp
      _ ≤ ∑ P : ValidPattern inst C, ∑ i ∈ T, P.1.count i * x P :=
            Finset.sum_le_sum fun P _ ↦ hterm P
      _ = 3 := hsumT
  omega

/-- **Rank-1 Chvátal-Gomory characterization (`elemCGClosure`)**: on the Set Partitioning
polytope `{x ≥ 0 | ∀ i ∈ T, ∑_P a_i^P x_P ≤ 1}`, the weak SRI `∑_{P ∈ P(T)} x_P ≤ 1` is valid for
every point of the elementary Chvátal-Gomory closure `elemCGClosure`. -/
theorem sri_le_one_of_mem_elemCGClosure [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    {T : Finset ι} (hT : T ∈ sriTriples inst)
    {x : ValidPattern inst C → ℝ}
    (hx : x ∈ elemCGClosure {y : ValidPattern inst C → ℝ |
      (∀ P, 0 ≤ y P) ∧ ∀ i ∈ T, ∑ P : ValidPattern inst C, (P.1.count i : ℝ) * y P ≤ 1}) :
    ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then x P else 0) ≤ 1 := by
  rw [mem_sriTriples_iff] at hT
  rw [mem_elemCGClosure_iff] at hx
  let c : ValidPattern inst C → ℤ := fun P ↦ if sriPatterns T P.1 then 1 else 0
  have hbound : ∀ y ∈ {y : ValidPattern inst C → ℝ |
      (∀ P, 0 ≤ y P) ∧ ∀ i ∈ T, ∑ P : ValidPattern inst C, (P.1.count i : ℝ) * y P ≤ 1},
      (fun P ↦ (c P : ℝ)) ⬝ᵥ y ≤ (3 : ℝ) / 2 := fun y hy ↦ by
    have hcoeff : ∀ P : ValidPattern inst C,
        (c P : ℝ) * y P ≤ ((∑ i ∈ T, (P.1.count i : ℝ)) / 2) * y P := fun P ↦ by
      have hyP := hy.1 P
      simp only [c]; split_ifs with hsri
      · have h1 : ∀ i ∈ T, P.1.count i ≤ 1 := fun i hi ↦ (hT.2 i hi) ▸ P.2.2.1 i
        have hcard : 2 ≤ ∑ i ∈ T, P.1.count i := by
          rw [← card_filter_sri_eq_sum h1]; exact hsri
        have hreal : (1 : ℝ) ≤ (∑ i ∈ T, (P.1.count i : ℝ)) / 2 := by
          have : (2 : ℝ) ≤ ∑ i ∈ T, (P.1.count i : ℝ) := by exact_mod_cast hcard
          linarith
        simpa using mul_le_mul_of_nonneg_right hreal hyP
      · have hnn : 0 ≤ (∑ i ∈ T, (P.1.count i : ℝ)) / 2 :=
          div_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _) (by norm_num)
        simpa using mul_le_mul_of_nonneg_right hnn hyP
    calc (fun P ↦ (c P : ℝ)) ⬝ᵥ y
        = ∑ P, (c P : ℝ) * y P := rfl
      _ ≤ ∑ P, ((∑ i ∈ T, (P.1.count i : ℝ)) / 2) * y P :=
          Finset.sum_le_sum fun P _ ↦ hcoeff P
      _ = (∑ i ∈ T, ∑ P, (P.1.count i : ℝ) * y P) / 2 := by
          have h1 : (∑ P : ValidPattern inst C, ((∑ i ∈ T, (P.1.count i : ℝ)) / 2) * y P) =
              (∑ P : ValidPattern inst C, (∑ i ∈ T, (P.1.count i : ℝ) * y P) / 2) := by
            refine Finset.sum_congr rfl fun P _ ↦ ?_
            rw [div_mul_eq_mul_div, Finset.sum_mul]
          rw [h1, ← Finset.sum_div, Finset.sum_comm]
      _ ≤ (∑ _i ∈ T, (1 : ℝ)) / 2 := by
          gcongr with i hi; exact hy.2 i hi
      _ = (3 : ℝ) / 2 := by simp [hT.1]
  have hcg := hx.2 c ((3 : ℝ) / 2) hbound
  have hfl : ⌊(3 : ℝ) / 2⌋ = 1 := by norm_num
  rw [hfl] at hcg
  norm_num at hcg
  have hdot : (fun P ↦ (c P : ℝ)) ⬝ᵥ x =
      ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then x P else 0) := by
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    dsimp [c]; split_ifs <;> simp
  linarith

/-- Constraint matrix `A` for LM `(1)-(4)` indexed by rows `ι ⊕ cuts` and columns
`ValidPattern inst C`: item demand rows have entries `a_i^P ≥ 0`, and SRI rows use `-1` so
`A *ᵥ λ ≥ b` encodes `∑_{P ∈ P(T)} λ_P ≤ 1` (`-∑ λ_P ≥ -1`). -/
noncomputable def scfMatrix [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) : Matrix (ι ⊕ cuts) (ValidPattern inst C) ℝ :=
  Matrix.of fun r P ↦
    match r with
    | .inl i => (P.1.count i : ℝ)
    | .inr T => if sriPatterns T.1 P.1 then (-1 : ℝ) else 0

lemma scfMatrix_inl [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (i : ι) (P : ValidPattern inst C) :
    scfMatrix inst C cuts (.inl i) P = (P.1.count i : ℝ) := by rfl

lemma scfMatrix_inr [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (T : cuts) (P : ValidPattern inst C) :
    scfMatrix inst C cuts (.inr T) P = if sriPatterns T.1 P.1 then (-1 : ℝ) else 0 := by rfl

/-- Right-hand side vector for LM `(1)-(4)` in `≥` inequality form: `d_i` for item rows and `-1`
for SRI cut rows. -/
def scfRhs (inst : CspInstance ι) (cuts : Finset (Finset ι)) : ι ⊕ cuts → ℝ :=
  Sum.elim (fun i ↦ (inst.demand i : ℝ)) (fun _ ↦ (-1 : ℝ))

@[simp]
lemma scfRhs_inl (inst : CspInstance ι) (cuts : Finset (Finset ι)) (i : ι) :
    scfRhs inst cuts (.inl i) = (inst.demand i : ℝ) := by rfl

@[simp]
lemma scfRhs_inr (inst : CspInstance ι) (cuts : Finset (Finset ι)) (T : cuts) :
    scfRhs inst cuts (.inr T) = -1 := by rfl

/-- Primal feasibility of `λ` for the linear relaxation `LM` (1)–(4). -/
def IsLmPrimalFeasible [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (lam : ValidPattern inst C → ℝ) : Prop :=
  (∀ P, 0 ≤ lam P) ∧
    (∀ i, (inst.demand i : ℝ) ≤ ∑ P : ValidPattern inst C, (P.1.count i : ℝ) * lam P) ∧
    (∀ T ∈ cuts, ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then lam P else 0) ≤ 1)

lemma isLmPrimalFeasible_def [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (lam : ValidPattern inst C → ℝ) :
    IsLmPrimalFeasible inst C cuts lam =
      ((∀ P, 0 ≤ lam P) ∧
        (∀ i, (inst.demand i : ℝ) ≤ ∑ P : ValidPattern inst C, (P.1.count i : ℝ) * lam P) ∧
        (∀ T ∈ cuts,
          ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then lam P else 0) ≤ 1)) := by
  rfl

/-- Exact equivalence between `IsLmPrimalFeasible` and `LinearProgramming.IsIneqPrimalFeasible`
for `(scfMatrix, scfRhs)`. -/
theorem isLmPrimalFeasible_iff_ineq [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (lam : ValidPattern inst C → ℝ) :
    IsLmPrimalFeasible inst C cuts lam ↔
      LinearProgramming.IsIneqPrimalFeasible (scfMatrix inst C cuts) (scfRhs inst cuts) lam := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isLmPrimalFeasible_def]
  constructor
  · rintro ⟨hnn, hdem, hsri⟩
    refine ⟨?_, hnn⟩
    rintro (i | T)
    · simpa [scfMatrix_inl, Matrix.mulVec, dotProduct] using hdem i
    · have hT := hsri T.1 T.2
      simp only [scfMatrix_inr, scfRhs_inr, Matrix.mulVec, dotProduct, ite_mul, neg_mul, one_mul,
        zero_mul]
      have hneg : -∑ P : ValidPattern inst C, (if sriPatterns T.1 P.1 then lam P else 0) =
          ∑ P : ValidPattern inst C, (if sriPatterns T.1 P.1 then -lam P else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        split_ifs <;> simp
      linarith
  · rintro ⟨hineq, hnn⟩
    refine ⟨hnn, fun i ↦ ?_, fun T hT ↦ ?_⟩
    · simpa [scfMatrix_inl, Matrix.mulVec, dotProduct] using hineq (.inl i)
    · have h := hineq (.inr ⟨T, hT⟩)
      simp only [scfMatrix_inr, scfRhs_inr, Matrix.mulVec, dotProduct, ite_mul, neg_mul, one_mul,
        zero_mul] at h
      have hneg : -∑ P : ValidPattern inst C, (if sriPatterns T P.1 then lam P else 0) =
          ∑ P : ValidPattern inst C, (if sriPatterns T P.1 then -lam P else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        split_ifs <;> simp
      linarith

/-- Primal objective `z(λ) = ∑ P, λ_P`. -/
noncomputable def lmPrimalObj [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    (lam : ValidPattern inst C → ℝ) : ℝ :=
  ∑ P : ValidPattern inst C, lam P

lemma lmPrimalObj_def [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    (lam : ValidPattern inst C → ℝ) :
    lmPrimalObj lam = ∑ P : ValidPattern inst C, lam P := by rfl

/-- Reduced cost `\overline{c}_P(π, ρ, b) = b - ∑_i a_i^P π_i - ∑_{T ∈ cuts, P ∈ P(T)} ρ_T`. -/
def reducedCost [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (pi : ι → ℝ) (rho : Finset ι → ℝ) (b : ℝ)
    (P : ValidPattern inst C) : ℝ :=
  b - (∑ i : ι, (P.1.count i : ℝ) * pi i) -
    (∑ T ∈ cuts, if sriPatterns T P.1 then rho T else 0)

lemma reducedCost_def [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (pi : ι → ℝ) (rho : Finset ι → ℝ) (b : ℝ)
    (P : ValidPattern inst C) :
    reducedCost inst C cuts pi rho b P =
      b - (∑ i : ι, (P.1.count i : ℝ) * pi i) -
        (∑ T ∈ cuts, if sriPatterns T P.1 then rho T else 0) := by rfl

/-- Dual feasibility for LM `(5)-(8)`: `π_i ≥ 0`, `ρ_T ≤ 0`, and
`∑_i a_i^P π_i + ∑_{T ∈ cuts, P ∈ P(T)} ρ_T ≤ 1` for every valid pattern `P`. -/
def IsLmDualFeasible [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (pi : ι → ℝ) (rho : Finset ι → ℝ) : Prop :=
  (∀ i, 0 ≤ pi i) ∧ (∀ T ∈ cuts, rho T ≤ 0) ∧
    (∀ P : ValidPattern inst C,
      (∑ i : ι, (P.1.count i : ℝ) * pi i) +
        (∑ T ∈ cuts, if sriPatterns T P.1 then rho T else 0) ≤ 1)

lemma isLmDualFeasible_def [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (pi : ι → ℝ) (rho : Finset ι → ℝ) :
    IsLmDualFeasible inst C cuts pi rho =
      ((∀ i, 0 ≤ pi i) ∧ (∀ T ∈ cuts, rho T ≤ 0) ∧
        (∀ P : ValidPattern inst C,
          (∑ i : ι, (P.1.count i : ℝ) * pi i) +
            (∑ T ∈ cuts, if sriPatterns T P.1 then rho T else 0) ≤ 1)) := by rfl

lemma IsLmDualFeasible.reducedCost_nonneg [Fintype ι] {inst : CspInstance ι}
    {C : ConflictSpec ι} {cuts : Finset (Finset ι)} {pi : ι → ℝ} {rho : Finset ι → ℝ}
    (h : IsLmDualFeasible inst C cuts pi rho) (P : ValidPattern inst C) :
    0 ≤ reducedCost inst C cuts pi rho 1 P := by
  have hP := h.2.2 P
  rw [reducedCost_def]
  linarith

/-- Corrected dual objective `∑ i, d_i π_i + ∑ T ∈ cuts, ρ_T` (repairing the missing `d_i`
factor in `article.tex:146`). -/
def lmDualObj [Fintype ι] (inst : CspInstance ι) (cuts : Finset (Finset ι))
    (pi : ι → ℝ) (rho : Finset ι → ℝ) : ℝ :=
  (∑ i : ι, (inst.demand i : ℝ) * pi i) + ∑ T ∈ cuts, rho T

lemma lmDualObj_def [Fintype ι] (inst : CspInstance ι) (cuts : Finset (Finset ι))
    (pi : ι → ℝ) (rho : Finset ι → ℝ) :
    lmDualObj inst cuts pi rho =
      (∑ i : ι, (inst.demand i : ℝ) * pi i) + ∑ T ∈ cuts, rho T := by rfl

/-- Helper vector `y : ι ⊕ cuts → ℝ` realizing `(pi, rho)` in `scfMatrix` inequality dual. -/
noncomputable def lmDualToIneqVec (cuts : Finset (Finset ι)) (pi : ι → ℝ)
    (rho : Finset ι → ℝ) : ι ⊕ cuts → ℝ :=
  Sum.elim pi (fun T ↦ -rho T.1)

theorem isLmDualFeasible_iff_ineq [Fintype ι] (inst : CspInstance ι) (C : ConflictSpec ι)
    (cuts : Finset (Finset ι)) (pi : ι → ℝ) (rho : Finset ι → ℝ) :
    IsLmDualFeasible inst C cuts pi rho ↔
      LinearProgramming.IsIneqDualFeasible (scfMatrix inst C cuts)
        (fun _ : ValidPattern inst C ↦ (1 : ℝ)) (lmDualToIneqVec cuts pi rho) := by
  rw [LinearProgramming.isIneqDualFeasible_iff, isLmDualFeasible_def]
  have hrow : ∀ P : ValidPattern inst C,
      ((scfMatrix inst C cuts)ᵀ *ᵥ lmDualToIneqVec cuts pi rho) P =
        (∑ i : ι, (P.1.count i : ℝ) * pi i) +
          (∑ T ∈ cuts, if sriPatterns T P.1 then rho T else 0) := fun P ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type, lmDualToIneqVec, Sum.elim_inl, Sum.elim_inr]
    congr 1
    have hsum : (∑ T : cuts, (if sriPatterns T.1 P.1 then (-1 : ℝ) else 0) * (-rho T.1)) =
        ∑ T ∈ cuts, if sriPatterns T P.1 then rho T else 0 := by
      rw [← Finset.sum_attach (s := cuts)]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      split_ifs <;> ring
    exact hsum
  constructor
  · rintro ⟨hpi, hrho, hpat⟩
    refine ⟨fun P ↦ (hrow P).trans_le (hpat P), ?_⟩
    rintro (i | T)
    · exact hpi i
    · exact neg_nonneg.mpr (hrho T.1 T.2)
  · rintro ⟨hpat, hnn⟩
    refine ⟨fun i ↦ hnn (.inl i), fun T hT ↦ ?_, fun P ↦ (hrow P).symm.trans_le (hpat P)⟩
    have := hnn (.inr ⟨T, hT⟩)
    simpa [lmDualToIneqVec] using this

theorem scfRhs_dot_lmDualToIneqVec [Fintype ι] (inst : CspInstance ι)
    (cuts : Finset (Finset ι)) (pi : ι → ℝ) (rho : Finset ι → ℝ) :
    scfRhs inst cuts ⬝ᵥ lmDualToIneqVec cuts pi rho = lmDualObj inst cuts pi rho := by
  simp only [dotProduct, Fintype.sum_sum_type, scfRhs_inl, scfRhs_inr, lmDualToIneqVec,
    Sum.elim_inl, Sum.elim_inr, neg_one_mul, neg_neg, lmDualObj_def]
  congr 1
  exact Finset.sum_attach cuts (fun T ↦ rho T)

/-- **Weak LP duality for LM (1)–(8)**, deduced directly from
`LinearProgramming.ineq_weak_duality`. -/
theorem lm_weak_duality [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    {cuts : Finset (Finset ι)} {lam : ValidPattern inst C → ℝ}
    {pi : ι → ℝ} {rho : Finset ι → ℝ}
    (hP : IsLmPrimalFeasible inst C cuts lam)
    (hD : IsLmDualFeasible inst C cuts pi rho) :
    lmDualObj inst cuts pi rho ≤ lmPrimalObj lam := by
  have hP' := (isLmPrimalFeasible_iff_ineq inst C cuts lam).mp hP
  have hD' := (isLmDualFeasible_iff_ineq inst C cuts pi rho).mp hD
  have hwd := LinearProgramming.ineq_weak_duality hP' hD'
  rw [scfRhs_dot_lmDualToIneqVec] at hwd
  simpa [lmPrimalObj_def, dotProduct] using hwd

/-- **Strong LP duality for LM (1)–(8)**, deduced from
`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`: whenever
primal and dual feasible solutions exist, there exist primal and dual optima with zero gap. -/
theorem lm_strong_duality [Fintype ι] {inst : CspInstance ι} {C : ConflictSpec ι}
    {cuts : Finset (Finset ι)}
    (hP : ∃ lam, IsLmPrimalFeasible inst C cuts lam)
    (hD : ∃ pi rho, IsLmDualFeasible inst C cuts pi rho) :
    ∃ (lam : ValidPattern inst C → ℝ) (pi : ι → ℝ) (rho : Finset ι → ℝ),
      IsLmPrimalFeasible inst C cuts lam ∧
      IsLmDualFeasible inst C cuts pi rho ∧
      (∀ lam', IsLmPrimalFeasible inst C cuts lam' → lmPrimalObj lam ≤ lmPrimalObj lam') ∧
      (∀ pi' rho', IsLmDualFeasible inst C cuts pi' rho' →
        lmDualObj inst cuts pi' rho' ≤ lmDualObj inst cuts pi rho) ∧
      lmPrimalObj lam = lmDualObj inst cuts pi rho := by
  classical
  obtain ⟨lam0, hlam0⟩ := hP
  obtain ⟨pi0, rho0, hpirho0⟩ := hD
  have hP' : ∃ x, LinearProgramming.IsIneqPrimalFeasible
      (scfMatrix inst C cuts) (scfRhs inst cuts) x :=
    ⟨lam0, (isLmPrimalFeasible_iff_ineq inst C cuts lam0).mp hlam0⟩
  have hD' : ∃ y, LinearProgramming.IsIneqDualFeasible
      (scfMatrix inst C cuts) (fun _ ↦ (1 : ℝ)) y :=
    ⟨lmDualToIneqVec cuts pi0 rho0, (isLmDualFeasible_iff_ineq inst C cuts pi0 rho0).mp hpirho0⟩
  obtain ⟨x, y, hxopt, hyopt, hgap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP' hD'
  let pi : ι → ℝ := fun i ↦ y (.inl i)
  let rho : Finset ι → ℝ := fun T ↦ if hT : T ∈ cuts then -y (.inr ⟨T, hT⟩) else 0
  have hy_eq : lmDualToIneqVec cuts pi rho = y := by
    ext (i | T)
    · rfl
    · simp [lmDualToIneqVec, pi, rho]
  have hx' : IsLmPrimalFeasible inst C cuts x :=
    (isLmPrimalFeasible_iff_ineq inst C cuts x).mpr hxopt.isIneqPrimalFeasible
  have hy' : IsLmDualFeasible inst C cuts pi rho := by
    rw [isLmDualFeasible_iff_ineq, hy_eq]; exact hyopt.isIneqDualFeasible
  refine ⟨x, pi, rho, hx', hy', ?_, ?_, ?_⟩
  · intro lam' hlam'
    have h := hxopt.le_dotProduct ((isLmPrimalFeasible_iff_ineq inst C cuts lam').mp hlam')
    simpa [lmPrimalObj_def, dotProduct] using h
  · intro pi' rho' hpirho'
    have h := hyopt.dotProduct_le ((isLmDualFeasible_iff_ineq inst C cuts pi' rho').mp hpirho')
    rw [scfRhs_dot_lmDualToIneqVec, ← hy_eq, scfRhs_dot_lmDualToIneqVec] at h
    exact h
  · rw [← hy_eq, scfRhs_dot_lmDualToIneqVec] at hgap
    simpa [lmPrimalObj_def, dotProduct] using hgap

/-- **Case 1 formalization note (`article.tex:146`)**: without the demand factor `d_i` in the dual
objective `\sum π_i + \sum ρ_T`, dual maximization can strictly fall below the primal LP minimum
even with no cuts (`cuts = ∅`). Witness: 1 item with `w_0 = 1`, `d_0 = 2`, `W = 2`. -/
theorem lm_dualObj_without_demand_unsound :
    ∃ (inst : CspInstance (Fin 1)) (pi : Fin 1 → ℝ) (rho : Finset (Fin 1) → ℝ)
      (lam : ValidPattern inst (ConflictSpec.empty (Fin 1)) → ℝ),
      IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 1)) ∅ lam ∧
      IsLmDualFeasible inst (ConflictSpec.empty (Fin 1)) ∅ pi rho ∧
      (∀ lam', IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 1)) ∅ lam' →
        lmPrimalObj lam ≤ lmPrimalObj lam') ∧
      (∀ pi' rho', IsLmDualFeasible inst (ConflictSpec.empty (Fin 1)) ∅ pi' rho' →
        (∑ i, pi' i) + (∑ T ∈ (∅ : Finset (Finset (Fin 1))), rho' T) < lmPrimalObj lam) := by
  classical
  let inst : CspInstance (Fin 1) :=
    ⟨2, fun _ ↦ 1, fun _ ↦ 2, by decide, fun _ ↦ by decide, fun _ ↦ by decide⟩
  let P2 : ValidPattern inst (ConflictSpec.empty (Fin 1)) :=
    ⟨⟨fun _ ↦ 2⟩, by
      rw [isValidPattern_iff]
      refine ⟨by simp [inst], fun _ ↦ by simp [inst],
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun _ h ↦ False.elim h⟩⟩
  let lam : ValidPattern inst (ConflictSpec.empty (Fin 1)) → ℝ :=
    fun P ↦ if P = P2 then 1 else 0
  have hP : IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 1)) ∅ lam := by
    rw [isLmPrimalFeasible_def]
    refine ⟨fun P ↦ by dsimp [lam]; split_ifs <;> norm_num, fun i ↦ ?_,
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hsum : ∑ P : ValidPattern inst (ConflictSpec.empty (Fin 1)),
        (P.1.count 0 : ℝ) * lam P = (P2.1.count 0 : ℝ) * 1 := by
      simp [lam]
    rw [hsum]
    simp [inst, P2]
  have hopt : ∀ lam', IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 1)) ∅ lam' →
      lmPrimalObj lam ≤ lmPrimalObj lam' := fun lam' hlam' ↦ by
    have hobj : lmPrimalObj lam = 1 := by simp [lmPrimalObj_def, lam]
    rw [hobj]
    have h0 := hlam'.2.1 0
    have hsum_le : ∑ P : ValidPattern inst (ConflictSpec.empty (Fin 1)),
        (P.1.count 0 : ℝ) * lam' P ≤
        ∑ P : ValidPattern inst (ConflictSpec.empty (Fin 1)), 2 * lam' P := by
      refine Finset.sum_le_sum fun P _ ↦ ?_
      have hcnt : (P.1.count 0 : ℝ) ≤ 2 := by exact_mod_cast P.2.2.1 0
      exact mul_le_mul_of_nonneg_right hcnt (hlam'.1 P)
    have hdem : (2 : ℝ) ≤ 2 * ∑ P : ValidPattern inst (ConflictSpec.empty (Fin 1)), lam' P := by
      rw [Finset.mul_sum]
      calc (2 : ℝ) = (inst.demand 0 : ℝ) := by simp [inst]
        _ ≤ _ := h0.trans hsum_le
    rw [lmPrimalObj_def]
    linarith
  have hD : IsLmDualFeasible inst (ConflictSpec.empty (Fin 1)) ∅ (fun _ ↦ 1 / 2) (fun _ ↦ 0) := by
    rw [isLmDualFeasible_def]
    refine ⟨fun _ ↦ by norm_num, fun _ h ↦ absurd h (Finset.notMem_empty _), fun P ↦ ?_⟩
    have hcnt : (P.1.count 0 : ℝ) ≤ 2 := by exact_mod_cast P.2.2.1 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_empty,
      add_zero]
    linarith
  refine ⟨inst, fun _ ↦ 1 / 2, fun _ ↦ 0, lam, hP, hD, hopt, fun pi' rho' hD' ↦ ?_⟩
  have hobj : lmPrimalObj lam = 1 := by simp [lmPrimalObj_def, lam]
  rw [hobj]
  have hpat := hD'.2.2 P2
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_empty,
    add_zero, P2] at hpat ⊢
  norm_num at hpat
  linarith

end MasterAndDual

/-! ### 3. Affinity δ_{ij}, Binary Ryan-Foster Lemma, and Non-Binary Counterexample -/

section Affinity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Affinity `δ_{ij}` between items `i` and `j` under solution `λ` (`article.tex:163`). -/
noncomputable def affinity {inst : CspInstance ι} {C : ConflictSpec ι}
    (lam : ValidPattern inst C → ℝ) (i j : ι) : ℝ :=
  if i = j then
    ∑ P : ValidPattern inst C, ((P.1.count i * (P.1.count i - 1) : ℕ) : ℝ) / 2 * lam P
  else
    ∑ P : ValidPattern inst C, (P.1.count i : ℝ) * (P.1.count j : ℝ) * lam P

lemma affinity_def {inst : CspInstance ι} {C : ConflictSpec ι}
    (lam : ValidPattern inst C → ℝ) (i j : ι) :
    affinity lam i j =
      if i = j then
        ∑ P : ValidPattern inst C, ((P.1.count i * (P.1.count i - 1) : ℕ) : ℝ) / 2 * lam P
      else
        ∑ P : ValidPattern inst C, (P.1.count i : ℝ) * (P.1.count j : ℝ) * lam P := by rfl

lemma affinity_self {inst : CspInstance ι} {C : ConflictSpec ι}
    (lam : ValidPattern inst C → ℝ) (i : ι) :
    affinity lam i i =
      ∑ P : ValidPattern inst C, ((P.1.count i * (P.1.count i - 1) : ℕ) : ℝ) / 2 * lam P := by
  simp [affinity_def]

lemma affinity_ne {inst : CspInstance ι} {C : ConflictSpec ι}
    (lam : ValidPattern inst C → ℝ) {i j : ι} (hij : i ≠ j) :
    affinity lam i j =
      ∑ P : ValidPattern inst C, (P.1.count i : ℝ) * (P.1.count j : ℝ) * lam P := by
  simp [affinity_def, hij]

/-- **Binary Ryan-Foster Lemma (Vance et al., 1994, `article.tex:163`)**: for a binary Set
Partitioning instance (`d_i = 1`, `∑_P a_i^P λ_P = 1`, `λ_P ≥ 0`, with positive weight only on
non-empty patterns), if `λ` has a fractional component (`∃ P, ¬ ∃ z : ℤ, λ_P = z`), then there
exists a pair of items `(i, j)` with fractional affinity `δ_{ij} ∉ ℤ`. -/
theorem exists_nonInt_affinity_of_binary_fractional
    {inst : CspInstance ι} {C : ConflictSpec ι}
    (hbin : ∀ i, inst.demand i = 1)
    {lam : ValidPattern inst C → ℝ}
    (hnn : ∀ P, 0 ≤ lam P)
    (hnonempty : ∀ P, 0 < lam P → ∃ i, 0 < P.1.count i)
    (hexact : ∀ i, ∑ P : ValidPattern inst C, (P.1.count i : ℝ) * lam P = 1)
    (hfrac : ∃ P : ValidPattern inst C, ¬ ∃ z : ℤ, (z : ℝ) = lam P) :
    ∃ i j : ι, ¬ ∃ z : ℤ, (z : ℝ) = affinity lam i j := by
  by_contra hAllInt
  push Not at hAllInt
  obtain ⟨P₀, hP₀⟩ := hfrac
  have hP₀_pos : 0 < lam P₀ := by
    rcases eq_or_lt_of_le (hnn P₀) with h0 | hpos
    · exact False.elim (hP₀ ⟨0, by simp [← h0]⟩)
    · exact hpos
  obtain ⟨i, hi_pos⟩ := hnonempty P₀ hP₀_pos
  have hcount_le_one : ∀ (P : ValidPattern inst C) (j : ι), P.1.count j ≤ 1 := fun P j ↦
    (hbin j) ▸ P.2.2.1 j
  have hP₀_i : P₀.1.count i = 1 := by
    have := hcount_le_one P₀ i; omega
  have hagree : ∀ (P : ValidPattern inst C), 0 < lam P → P.1.count i = 1 → ∀ j : ι,
      P.1.count j = P₀.1.count j := by
    intro P hPpos hPi j
    by_cases hij : i = j
    · subst hij; exact hPi.trans hP₀_i.symm
    · have hδ_nn : 0 ≤ affinity lam i j := by
        rw [affinity_ne lam hij]
        exact Finset.sum_nonneg fun Q _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)) (hnn Q)
      have hδ_le : affinity lam i j ≤ 1 := by
        rw [affinity_ne lam hij, ← hexact i]
        refine Finset.sum_le_sum fun Q _ ↦ ?_
        have hj1 : (Q.1.count j : ℝ) ≤ 1 := by exact_mod_cast hcount_le_one Q j
        have hi_nn : (0 : ℝ) ≤ Q.1.count i := Nat.cast_nonneg _
        calc (Q.1.count i : ℝ) * (Q.1.count j : ℝ) * lam Q
            = (Q.1.count j : ℝ) * ((Q.1.count i : ℝ) * lam Q) := by ring
          _ ≤ 1 * ((Q.1.count i : ℝ) * lam Q) :=
              mul_le_mul_of_nonneg_right hj1 (mul_nonneg hi_nn (hnn Q))
          _ = (Q.1.count i : ℝ) * lam Q := one_mul _
      obtain ⟨z, hz⟩ := hAllInt i j
      have hz_cases : z = 0 ∨ z = 1 := by
        have h0 : (0 : ℝ) ≤ (z : ℝ) := hz ▸ hδ_nn
        have h1 : (z : ℝ) ≤ 1 := hz ▸ hδ_le
        have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0
        have hz1 : z ≤ 1 := by exact_mod_cast h1
        omega
      rcases hz_cases with rfl | rfl
      · have hzero : affinity lam i j = 0 := hz.symm.trans (by norm_num)
        rw [affinity_ne lam hij] at hzero
        have hterm0 : ∀ Q : ValidPattern inst C,
            (Q.1.count i : ℝ) * (Q.1.count j : ℝ) * lam Q = 0 := fun Q ↦ by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun R _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hnn R))).mp
            hzero Q (Finset.mem_univ Q)
          exact this
        have hPj0 : P.1.count j = 0 := by
          have hPeq := hterm0 P
          rw [hPi] at hPeq
          simp only [Nat.cast_one, one_mul, mul_eq_zero] at hPeq
          rcases hPeq with hcj | hl
          · exact Nat.cast_eq_zero.mp hcj
          · linarith
        have hP₀j0 : P₀.1.count j = 0 := by
          have hPeq := hterm0 P₀
          rw [hP₀_i] at hPeq
          simp only [Nat.cast_one, one_mul, mul_eq_zero] at hPeq
          rcases hPeq with hcj | hl
          · exact Nat.cast_eq_zero.mp hcj
          · linarith
        omega
      · have hone : affinity lam i j = 1 := hz.symm.trans (by norm_num)
        rw [affinity_ne lam hij] at hone
        have hdiff : ∑ Q : ValidPattern inst C,
            (Q.1.count i : ℝ) * (1 - (Q.1.count j : ℝ)) * lam Q = 0 := by
          have hsub : (∑ Q : ValidPattern inst C,
              (Q.1.count i : ℝ) * (1 - (Q.1.count j : ℝ)) * lam Q) =
              (∑ Q : ValidPattern inst C, (Q.1.count i : ℝ) * lam Q) -
                ∑ Q : ValidPattern inst C, (Q.1.count i : ℝ) * (Q.1.count j : ℝ) * lam Q := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun Q _ ↦ by ring
          rw [hsub, hexact i, hone, sub_self]
        have hterm0 : ∀ Q : ValidPattern inst C,
            (Q.1.count i : ℝ) * (1 - (Q.1.count j : ℝ)) * lam Q = 0 := fun Q ↦ by
          refine (Finset.sum_eq_zero_iff_of_nonneg fun R _ ↦ ?_).mp hdiff Q (Finset.mem_univ Q)
          have hj1 : (R.1.count j : ℝ) ≤ 1 := by exact_mod_cast hcount_le_one R j
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (hnn R)
        have hPj1 : P.1.count j = 1 := by
          have hPeq := hterm0 P
          rw [hPi] at hPeq
          simp only [Nat.cast_one, one_mul, mul_eq_zero] at hPeq
          rcases hPeq with hcj | hl
          · have : (P.1.count j : ℝ) = 1 := by linarith
            exact Nat.cast_eq_one.mp this
          · linarith
        have hP₀j1 : P₀.1.count j = 1 := by
          have hPeq := hterm0 P₀
          rw [hP₀_i] at hPeq
          simp only [Nat.cast_one, one_mul, mul_eq_zero] at hPeq
          rcases hPeq with hcj | hl
          · have : (P₀.1.count j : ℝ) = 1 := by linarith
            exact Nat.cast_eq_one.mp this
          · linarith
        omega
  have hsingle : ∑ P : ValidPattern inst C, (P.1.count i : ℝ) * lam P = lam P₀ := by
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P₀)]
    have hrest : ∑ P ∈ Finset.univ.erase P₀, (P.1.count i : ℝ) * lam P = 0 := by
      refine Finset.sum_eq_zero fun P hPmem ↦ ?_
      have hne : P ≠ P₀ := (Finset.mem_erase.mp hPmem).1
      rcases eq_or_lt_of_le (hnn P) with hl0 | hlpos
      · simp [← hl0]
      · have hPi0 : P.1.count i = 0 := by
          by_contra hnz
          have hPi1 : P.1.count i = 1 := by have := hcount_le_one P i; omega
          exact hne (ValidPattern.ext (CspPattern.ext (funext (hagree P hlpos hPi1))))
        simp [hPi0]
    rw [hrest, add_zero, hP₀_i, Nat.cast_one, one_mul]
  have hlam1 : lam P₀ = 1 := hsingle.symm.trans (hexact i)
  exact hP₀ ⟨1, by simp [hlam1]⟩

/-- **Non-binary fractional solution with integral affinities (`article.tex:168`)**: unlike the
binary case, for general Cutting Stock (`d_i > 1`) there exist fractional feasible solutions
`λ` (`λ_P ∉ ℤ`) whose affinities `δ_{ij}` are all nonnegative integers. -/
theorem exists_nonBinary_fractional_with_int_affinity :
    ∃ (inst : CspInstance (Fin 1)) (lam : ValidPattern inst (ConflictSpec.empty (Fin 1)) → ℝ),
      IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 1)) ∅ lam ∧
      (∀ i, ∑ P : ValidPattern inst (ConflictSpec.empty (Fin 1)),
        (P.1.count i : ℝ) * lam P = inst.demand i) ∧
      (∃ P, ¬ ∃ z : ℤ, (z : ℝ) = lam P) ∧
      (∀ i j, ∃ n : ℕ, (n : ℝ) = affinity lam i j) := by
  classical
  let inst : CspInstance (Fin 1) :=
    ⟨3, fun _ ↦ 1, fun _ ↦ 3, by decide, fun _ ↦ by decide, fun _ ↦ by decide⟩
  let P3 : ValidPattern inst (ConflictSpec.empty (Fin 1)) :=
    ⟨⟨fun _ ↦ 3⟩, by
      rw [isValidPattern_iff]
      refine ⟨by simp [inst], fun _ ↦ by simp [inst],
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun _ h ↦ False.elim h⟩⟩
  let P2 : ValidPattern inst (ConflictSpec.empty (Fin 1)) :=
    ⟨⟨fun _ ↦ 2⟩, by
      rw [isValidPattern_iff]
      refine ⟨by simp [inst], fun _ ↦ by simp [inst],
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun _ h ↦ False.elim h⟩⟩
  have hP32 : P3 ≠ P2 := by
    intro heq
    have h := congrArg (fun P : ValidPattern inst (ConflictSpec.empty (Fin 1)) ↦ P.1.count 0) heq
    simp [P3, P2] at h
  let lam : ValidPattern inst (ConflictSpec.empty (Fin 1)) → ℝ :=
    fun P ↦ if P = P3 then 1 / 3 else if P = P2 then 1 else 0
  have hexact : ∀ i, ∑ P : ValidPattern inst (ConflictSpec.empty (Fin 1)),
      (P.1.count i : ℝ) * lam P = inst.demand i := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hsum : (∑ P : ValidPattern inst (ConflictSpec.empty (Fin 1)),
        (P.1.count 0 : ℝ) * lam P) =
        (P3.1.count 0 : ℝ) * (1 / 3) + (P2.1.count 0 : ℝ) * 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P3)]
      have hmem2 : P2 ∈ Finset.univ.erase P3 := Finset.mem_erase.mpr ⟨hP32.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem2]
      have hrest : ∑ P ∈ (Finset.univ.erase P3).erase P2, (P.1.count 0 : ℝ) * lam P = 0 := by
        refine Finset.sum_eq_zero fun P hP ↦ ?_
        have hp2 : P ≠ P2 := (Finset.mem_erase.mp hP).1
        have hp3 : P ≠ P3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).1
        simp [lam, hp2, hp3]
      rw [hrest, add_zero]
      simp [lam, hP32.symm]
    rw [hsum]
    simp only [P3, P2, inst]
    norm_num
  have hP : IsLmPrimalFeasible inst (ConflictSpec.empty (Fin 1)) ∅ lam := by
    rw [isLmPrimalFeasible_def]
    refine ⟨fun P ↦ by dsimp [lam]; split_ifs <;> norm_num,
      fun i ↦ (hexact i).ge, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  have hfrac : ∃ P, ¬ ∃ z : ℤ, (z : ℝ) = lam P := ⟨P3, by
    rintro ⟨z, hz⟩
    simp only [lam, ↓reduceIte] at hz
    have h3 : (3 : ℝ) * (z : ℝ) = 1 := by linarith
    have h3z : 3 * z = 1 := by exact_mod_cast h3
    omega⟩
  have haff : ∀ i j, ∃ n : ℕ, (n : ℝ) = affinity lam i j := fun i j ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    rw [affinity_self]
    have hsum : (∑ P : ValidPattern inst (ConflictSpec.empty (Fin 1)),
        ((P.1.count 0 * (P.1.count 0 - 1) : ℕ) : ℝ) / 2 * lam P) =
        ((P3.1.count 0 * (P3.1.count 0 - 1) : ℕ) : ℝ) / 2 * (1 / 3) +
          ((P2.1.count 0 * (P2.1.count 0 - 1) : ℕ) : ℝ) / 2 * 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P3)]
      have hmem2 : P2 ∈ Finset.univ.erase P3 := Finset.mem_erase.mpr ⟨hP32.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem2]
      have hrest : ∑ P ∈ (Finset.univ.erase P3).erase P2,
          ((P.1.count 0 * (P.1.count 0 - 1) : ℕ) : ℝ) / 2 * lam P = 0 := by
        refine Finset.sum_eq_zero fun P hP ↦ ?_
        have hp2 : P ≠ P2 := (Finset.mem_erase.mp hP).1
        have hp3 : P ≠ P3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).1
        simp [lam, hp2, hp3]
      rw [hrest, add_zero]
      simp [lam, hP32.symm]
    refine ⟨2, ?_⟩
    rw [hsum]
    simp only [P3, P2]
    norm_num
  exact ⟨inst, lam, hP, hexact, hfrac, haff⟩

end Affinity

end Papers.arxiv_2308_03595
