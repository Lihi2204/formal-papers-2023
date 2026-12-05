module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Jones, David McCune, Jennifer M.
   Wilson, "Proportional Consistency of Apportionment Methods", arXiv:2311.06969 (v1),
   https://arxiv.org/abs/2311.06969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Find
public import Papers.arxiv_2311_06969.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quotatone Foundations and Balinski–Young Characterization

This module formalizes the eligibility criteria, inductive quotatone apportionment methods, and
the Balinski–Young characterization from Jones, McCune, and Wilson, *Proportional Consistency of
Apportionment Methods* (`arXiv:2311.06969v1`), working under standard Lean axioms.

## Main declarations

- `upperEligibleSet`, `lowerLookaheadSet`, `lowerDeficitSum`, `lowerEligibleSet`, `eligibleSet`:
  upper-quota and multi-step lower-quota eligibility sets for inductive apportionment.
- `IsHouseMonotoneSeq`, `IsEligStepSeq`, `IsQuotatoneSeq`, `quotatoneMethod`: house-monotone
  apportionment sequences, eligible-step sequences, and divisor-priority quotatone methods.
- `upperEligibleSet_nonempty`, `eligibleSet_nonempty`: Balinski–Young nonemptiness of eligible
  state sets.
- `alphaMin_le_max_ceil_of_lowerEligibleSet_ne_univ`, `exists_alphaMin_gt_max_ceil`: upper bound
  on the minimal lookahead horizon when the lower-eligible set is proper, together with a
  counterexample showing why the proper-subset guard is necessary.
- `isEligStepSeq_iff_isHouseMonotone_and_satisfiesQuota`, `quotatoneMethod_sum_eq`,
  `quotatoneMethod_satisfiesQuota`, `quotatoneMethod_nonempty`: Balinski–Young equivalence between
  eligible-step sequences and house-monotone quota-satisfying sequences, and quota satisfaction
  and nonemptiness of quotatone methods.

## Source correspondence

- Upper/lower eligibility sets, `eligibleSet`, `quotatoneMethod`, nonemptiness, and lookahead
  horizon bound: Stationary Quotatone Methods section.
- Characterization of house-monotone quota-satisfying sequences: Balinski–Young proposition in the
  Stationary Quotatone Methods section.
-/

@[expose] public section

namespace Papers.arxiv_2311_06969

/-! ### Eligibility Sets and Quotatone Definitions -/

/-- States eligible to receive the `(H + 1)`-st seat without violating upper quota. -/
noncomputable def upperEligibleSet {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (h i : ℝ) < ((H : ℝ) + 1) * popProp v i

/-- States whose lower quota at house size `H + α` strictly exceeds their current allocation
`h i`. -/
noncomputable def lowerLookaheadSet {n : ℕ} (v : Fin n → ℝ) (H α : ℕ) (h : Fin n → ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ h i + 1 ≤ ⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊

/-- Total lower-quota seat deficit across `lowerLookaheadSet v H α h` over the next `α` steps. -/
noncomputable def lowerDeficitSum {n : ℕ} (v : Fin n → ℝ) (H α : ℕ) (h : Fin n → ℕ) : ℕ :=
  ∑ i ∈ lowerLookaheadSet v H α h, (⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ - h i)

/-- Lower-quota eligibility set `L(v, h)`, using the minimal `α ≥ 1` with `α ≤ lowerDeficitSum` if
one exists, and `Finset.univ` otherwise. -/
noncomputable def lowerEligibleSet {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    Finset (Fin n) := by
  classical
  exact if h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h then
    lowerLookaheadSet v H (Nat.find h_ex) h
  else Finset.univ

/-- States eligible to receive the `(H + 1)`-st seat under both lower- and upper-quota criteria. -/
noncomputable def eligibleSet {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    Finset (Fin n) :=
  lowerEligibleSet v H h ∩ upperEligibleSet v H h

/-- A sequence of seat allocations `seq : ℕ → Fin n → ℕ` is house monotone if it starts at `0`
and increments exactly one state's allocation by `1` at each step. -/
def IsHouseMonotoneSeq {n : ℕ} (seq : ℕ → Fin n → ℕ) : Prop :=
  seq 0 = 0 ∧ ∀ H : ℕ, ∃ i : Fin n, seq (H + 1) = Function.update (seq H) i (seq H i + 1)

/-- A sequence of allocations `seq : ℕ → Fin n → ℕ` is an eligible-step sequence for `v` if it
starts at `0` and each step awards the next seat to a state in `eligibleSet v H (seq H)`. -/
def IsEligStepSeq {n : ℕ} (v : Fin n → ℝ) (seq : ℕ → Fin n → ℕ) : Prop :=
  seq 0 = 0 ∧
    ∀ H : ℕ, ∃ i ∈ eligibleSet v H (seq H),
      seq (H + 1) = Function.update (seq H) i (seq H i + 1)

/-- A sequence of allocations `seq : ℕ → Fin n → ℕ` is a quotatone sequence for rounding rule `f`
and population profile `v` if it starts at `0` and at every step `H` awards seat `H + 1` to an
eligible state maximizing priority `v i / f (seq H i)` (cross-multiplied to avoid division by
zero). -/
def IsQuotatoneSeq (f : ℕ → ℝ) {n : ℕ} (v : Fin n → ℝ) (seq : ℕ → Fin n → ℕ) : Prop :=
  seq 0 = 0 ∧
    ∀ H : ℕ, ∃ i ∈ eligibleSet v H (seq H),
      (∀ j ∈ eligibleSet v H (seq H), v j * f (seq H i) ≤ v i * f (seq H j)) ∧
      seq (H + 1) = Function.update (seq H) i (seq H i + 1)

/-- The quotatone apportionment method associated with rounding rule `f`. -/
noncomputable def quotatoneMethod (f : ℕ → ℝ) : ApportionmentMethod :=
  fun {n} v H ↦ {h | ∃ seq : ℕ → Fin n → ℕ, IsQuotatoneSeq f v seq ∧ seq H = h}

theorem upperEligibleSet_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    upperEligibleSet v H h = Finset.univ.filter fun i ↦ (h i : ℝ) < ((H : ℝ) + 1) * popProp v i :=
  rfl

@[simp, grind =]
theorem mem_upperEligibleSet_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) (i : Fin n) :
    i ∈ upperEligibleSet v H h ↔ (h i : ℝ) < ((H : ℝ) + 1) * popProp v i := by
  simp [upperEligibleSet_def]

theorem lowerLookaheadSet_def {n : ℕ} (v : Fin n → ℝ) (H α : ℕ) (h : Fin n → ℕ) :
    lowerLookaheadSet v H α h =
      Finset.univ.filter fun i ↦ h i + 1 ≤ ⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ :=
  rfl

@[simp, grind =]
theorem mem_lowerLookaheadSet_iff {n : ℕ} (v : Fin n → ℝ) (H α : ℕ) (h : Fin n → ℕ) (i : Fin n) :
    i ∈ lowerLookaheadSet v H α h ↔ h i + 1 ≤ ⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ := by
  simp [lowerLookaheadSet_def]

theorem lowerDeficitSum_def {n : ℕ} (v : Fin n → ℝ) (H α : ℕ) (h : Fin n → ℕ) :
    lowerDeficitSum v H α h =
      ∑ i ∈ lowerLookaheadSet v H α h, (⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ - h i) :=
  rfl

/-- `lowerLookaheadSet` is monotone in the lookahead step `α` when all populations are
positive. -/
theorem lowerLookaheadSet_mono {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (H : ℕ)
    {α₁ α₂ : ℕ} (hα : α₁ ≤ α₂) (h : Fin n → ℕ) :
    lowerLookaheadSet v H α₁ h ⊆ lowerLookaheadSet v H α₂ h := by
  intro i hi
  rw [mem_lowerLookaheadSet_iff] at hi ⊢
  have hαR : (α₁ : ℝ) ≤ (α₂ : ℝ) := Nat.cast_le.mpr hα
  have hmul : ((H : ℝ) + (α₁ : ℝ)) * popProp v i ≤ ((H : ℝ) + (α₂ : ℝ)) * popProp v i :=
    mul_le_mul_of_nonneg_right (by linarith) (popProp_pos hv i).le
  exact le_trans hi (Nat.floor_mono hmul)

/-- Positive deficit at state `i` characterizes membership in `lowerLookaheadSet`. -/
theorem mem_lowerLookaheadSet_of_pos_deficit {n : ℕ} {v : Fin n → ℝ} {H α : ℕ} {h : Fin n → ℕ}
    {i : Fin n} (hpos : 0 < ⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ - h i) :
    i ∈ lowerLookaheadSet v H α h := by
  rw [mem_lowerLookaheadSet_iff]
  omega

/-- Membership in `lowerLookaheadSet` is equivalent to having positive deficit. -/
theorem mem_lowerLookaheadSet_iff_pos_deficit {n : ℕ} (v : Fin n → ℝ) (H α : ℕ) (h : Fin n → ℕ)
    (i : Fin n) :
    i ∈ lowerLookaheadSet v H α h ↔ 0 < ⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ - h i := by
  rw [mem_lowerLookaheadSet_iff]
  omega

/-- `lowerDeficitSum` equals the sum of truncated deficits over all states `Fin n`. -/
theorem lowerDeficitSum_eq_sum_univ {n : ℕ} (v : Fin n → ℝ) (H α : ℕ) (h : Fin n → ℕ) :
    lowerDeficitSum v H α h = ∑ i : Fin n, (⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ - h i) := by
  rw [lowerDeficitSum_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_lowerLookaheadSet_iff] at hi
  omega

/-- When some `α ≥ 1` has `α ≤ lowerDeficitSum v H α h`, `lowerEligibleSet` equals
`lowerLookaheadSet` at the minimal such `α`. -/
theorem lowerEligibleSet_eq_of_exists {n : ℕ} {v : Fin n → ℝ} {H : ℕ} {h : Fin n → ℕ}
    (h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h) :
    lowerEligibleSet v H h = lowerLookaheadSet v H (Nat.find h_ex) h := by
  classical
  rw [lowerEligibleSet, dite_eq_left h_ex]

/-- When no `α ≥ 1` satisfies `α ≤ lowerDeficitSum v H α h`, `lowerEligibleSet` is `Finset.univ`. -/
theorem lowerEligibleSet_eq_univ_of_not_exists {n : ℕ} {v : Fin n → ℝ} {H : ℕ} {h : Fin n → ℕ}
    (h_nex : ¬ ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h) :
    lowerEligibleSet v H h = Finset.univ := by
  classical
  rw [lowerEligibleSet, dite_eq_right h_nex]

/-- `lowerEligibleSet v H h = Finset.univ` holds if and only if either no qualifying `α` exists
or the minimal lookahead set itself equals `Finset.univ`. -/
theorem lowerEligibleSet_eq_univ_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    lowerEligibleSet v H h = Finset.univ ↔
      ∀ h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h,
        lowerLookaheadSet v H (Nat.find h_ex) h = Finset.univ := by
  by_cases h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h
  · rw [lowerEligibleSet_eq_of_exists h_ex]
    constructor
    · intro heq _
      exact heq
    · intro hall
      exact hall h_ex
  · rw [lowerEligibleSet_eq_univ_of_not_exists h_ex]
    exact iff_of_true rfl fun h' ↦ absurd h' h_ex

/-- `lowerEligibleSet v H h ≠ Finset.univ` holds if and only if a qualifying `α` exists and its
minimal lookahead set is a proper subset of `Finset.univ`. -/
theorem lowerEligibleSet_ne_univ_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    lowerEligibleSet v H h ≠ Finset.univ ↔
      ∃ h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h,
        lowerLookaheadSet v H (Nat.find h_ex) h ≠ Finset.univ := by
  rw [ne_eq, lowerEligibleSet_eq_univ_iff, not_forall]

/-- Membership characterization for `lowerEligibleSet`. -/
theorem mem_lowerEligibleSet_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) (i : Fin n) :
    i ∈ lowerEligibleSet v H h ↔
      ∀ h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h,
        i ∈ lowerLookaheadSet v H (Nat.find h_ex) h := by
  by_cases h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h
  · rw [lowerEligibleSet_eq_of_exists h_ex]
    exact ⟨fun hi _ ↦ hi, fun hall ↦ hall h_ex⟩
  · rw [lowerEligibleSet_eq_univ_of_not_exists h_ex]
    exact iff_of_true (Finset.mem_univ i) fun h' ↦ absurd h' h_ex

theorem eligibleSet_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    eligibleSet v H h = lowerEligibleSet v H h ∩ upperEligibleSet v H h :=
  rfl

@[simp, grind =]
theorem mem_eligibleSet_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) (i : Fin n) :
    i ∈ eligibleSet v H h ↔ i ∈ lowerEligibleSet v H h ∧ i ∈ upperEligibleSet v H h := by
  simp [eligibleSet_def]

theorem isHouseMonotoneSeq_def {n : ℕ} (seq : ℕ → Fin n → ℕ) :
    IsHouseMonotoneSeq seq ↔
      seq 0 = 0 ∧ ∀ H : ℕ, ∃ i : Fin n, seq (H + 1) = Function.update (seq H) i (seq H i + 1) :=
  Iff.rfl

theorem isEligStepSeq_def {n : ℕ} (v : Fin n → ℝ) (seq : ℕ → Fin n → ℕ) :
    IsEligStepSeq v seq ↔
      seq 0 = 0 ∧
        ∀ H : ℕ, ∃ i ∈ eligibleSet v H (seq H),
          seq (H + 1) = Function.update (seq H) i (seq H i + 1) :=
  Iff.rfl

theorem isQuotatoneSeq_def (f : ℕ → ℝ) {n : ℕ} (v : Fin n → ℝ) (seq : ℕ → Fin n → ℕ) :
    IsQuotatoneSeq f v seq ↔
      seq 0 = 0 ∧
        ∀ H : ℕ, ∃ i ∈ eligibleSet v H (seq H),
          (∀ j ∈ eligibleSet v H (seq H), v j * f (seq H i) ≤ v i * f (seq H j)) ∧
          seq (H + 1) = Function.update (seq H) i (seq H i + 1) :=
  Iff.rfl

theorem quotatoneMethod_def (f : ℕ → ℝ) {n : ℕ} (v : Fin n → ℝ) (H : ℕ) :
    quotatoneMethod f v H = {h | ∃ seq : ℕ → Fin n → ℕ, IsQuotatoneSeq f v seq ∧ seq H = h} :=
  rfl

@[simp, grind =]
theorem mem_quotatoneMethod_iff (f : ℕ → ℝ) {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    h ∈ quotatoneMethod f v H ↔ ∃ seq : ℕ → Fin n → ℕ, IsQuotatoneSeq f v seq ∧ seq H = h :=
  Iff.rfl

/-- Every quotatone sequence is an eligible-step sequence. -/
theorem isEligStepSeq_of_isQuotatoneSeq {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ}
    {seq : ℕ → Fin n → ℕ} (hseq : IsQuotatoneSeq f v seq) : IsEligStepSeq v seq := by
  refine ⟨hseq.1, fun H ↦ ?_⟩
  obtain ⟨i, hi, _, hupd⟩ := hseq.2 H
  exact ⟨i, hi, hupd⟩

/-- Every eligible-step sequence is house monotone. -/
theorem isHouseMonotoneSeq_of_isEligStepSeq {n : ℕ} {v : Fin n → ℝ} {seq : ℕ → Fin n → ℕ}
    (hseq : IsEligStepSeq v seq) : IsHouseMonotoneSeq seq := by
  refine ⟨hseq.1, fun H ↦ ?_⟩
  obtain ⟨i, _, hupd⟩ := hseq.2 H
  exact ⟨i, hupd⟩

/-- Cross-multiplication equivalence for quotatone priority comparisons when `0 < fk` and
`0 < fm` (in particular, `v j / f (h j) ≤ v i / f (h i) ↔ v j * f (h i) ≤ v i * f (h j)`). -/
theorem quotatone_priority_div_iff {vi vj fk fm : ℝ} (hfk : 0 < fk) (hfm : 0 < fm) :
    vj / fm ≤ vi / fk ↔ vj * fk ≤ vi * fm :=
  div_le_div_iff₀ hfm hfk

/-- Strict cross-multiplication equivalence for quotatone priority comparisons when `0 < fk` and
`0 < fm`. -/
theorem quotatone_priority_div_lt_iff {vi vj fk fm : ℝ} (hfk : 0 < fk) (hfm : 0 < fm) :
    vj / fm < vi / fk ↔ vj * fk < vi * fm :=
  div_lt_div_iff₀ hfm hfk

private theorem sum_update_add_one {n : ℕ} (h : Fin n → ℕ) (i : Fin n) :
    ∑ j : Fin n, Function.update h i (h i + 1) j = (∑ j : Fin n, h j) + 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ i)]
  rw [Function.update_self]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, Function.update h i (h i + 1) j =
        ∑ j ∈ Finset.univ.erase i, h j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ h
  rw [hrest]
  omega

/-- Every house-monotone sequence allocates `H` total seats at step `H`. -/
theorem sum_eq_of_isHouseMonotoneSeq {n : ℕ} {seq : ℕ → Fin n → ℕ}
    (hm : IsHouseMonotoneSeq seq) (H : ℕ) : ∑ i, seq H i = H := by
  induction H with
  | zero =>
      rw [hm.1]
      simp
  | succ H ih =>
      obtain ⟨i, hupd⟩ := hm.2 H
      rw [hupd, sum_update_add_one, ih]

/-- Every house-monotone sequence is componentwise monotone in the house size. -/
theorem mono_of_isHouseMonotoneSeq {n : ℕ} {seq : ℕ → Fin n → ℕ}
    (hm : IsHouseMonotoneSeq seq) {H₁ H₂ : ℕ} (hH : H₁ ≤ H₂) (i : Fin n) :
    seq H₁ i ≤ seq H₂ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hH
  clear hH
  induction k with
  | zero => simp
  | succ k ih =>
      obtain ⟨j, hupd⟩ := hm.2 (H₁ + k)
      have hstep : seq (H₁ + k) i ≤ seq (H₁ + k + 1) i := by
        rw [hupd]
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hij]
      exact le_trans ih (by simpa [Nat.add_assoc] using hstep)

/-! ### Balinski–Young Nonemptiness and Lookahead Horizon Bound -/

/-- Under positive populations and `∑ i, h i = H`, at least one state is upper-eligible for the
`(H + 1)`-st seat. -/
theorem upperEligibleSet_nonempty {n : ℕ} {v : Fin n → ℝ} {H : ℕ} {h : Fin n → ℕ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hsum : ∑ i, h i = H) :
    (upperEligibleSet v H h).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hge : ∀ i : Fin n, ((H : ℝ) + 1) * popProp v i ≤ (h i : ℝ) := by
    intro i
    have hi : i ∉ upperEligibleSet v H h := hempty ▸ Finset.notMem_empty i
    rw [mem_upperEligibleSet_iff] at hi
    exact le_of_not_gt hi
  have hsumR : (H : ℝ) + 1 ≤ (H : ℝ) := by
    calc
      (H : ℝ) + 1
          = ((H : ℝ) + 1) * ∑ i, popProp v i := by rw [sum_popProp hn hv, mul_one]
      _ = ∑ i, ((H : ℝ) + 1) * popProp v i := by rw [Finset.mul_sum]
      _ ≤ ∑ i, (h i : ℝ) := Finset.sum_le_sum fun i _ ↦ hge i
      _ = ((∑ i, h i : ℕ) : ℝ) := by push_cast; rfl
      _ = (H : ℝ) := by rw [hsum]
  linarith

/-- Under positive populations and `∑ i, h i = H`, the set of eligible states is nonempty. -/
theorem eligibleSet_nonempty {n : ℕ} {v : Fin n → ℝ} {H : ℕ} {h : Fin n → ℕ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hsum : ∑ i, h i = H) :
    (eligibleSet v H h).Nonempty := by
  by_cases h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h
  · let α := Nat.find h_ex
    have hspec : 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h := Nat.find_spec h_ex
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, eligibleSet_def,
      lowerEligibleSet_eq_of_exists h_ex] at hempty
    have hsumR : ((lowerDeficitSum v H α h : ℕ) : ℝ) ≤ ((α : ℝ) - 1) := by
      have hterm :
          ∀ i ∈ lowerLookaheadSet v H α h,
            ((⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ - h i : ℕ) : ℝ) ≤
              ((α : ℝ) - 1) * popProp v i := by
        intro i hi
        have hiL := (mem_lowerLookaheadSet_iff v H α h i).mp hi
        have hiU : i ∉ upperEligibleSet v H h := by
          intro hu
          have hinter : i ∈ lowerLookaheadSet v H α h ∩ upperEligibleSet v H h :=
            Finset.mem_inter.mpr ⟨hi, hu⟩
          rw [hempty] at hinter
          exact Finset.notMem_empty i hinter
        rw [mem_upperEligibleSet_iff] at hiU
        have hle_h : ((H : ℝ) + 1) * popProp v i ≤ (h i : ℝ) := le_of_not_gt hiU
        have hfl_le : (⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ : ℝ) ≤
            ((H : ℝ) + (α : ℝ)) * popProp v i :=
          Nat.floor_le (mul_nonneg (by positivity) (popProp_pos hv i).le)
        have hcast : ((⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ - h i : ℕ) : ℝ) =
            (⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ : ℝ) - (h i : ℝ) :=
          Nat.cast_sub (by omega)
        rw [hcast]
        linarith
      have hα1 : (0 : ℝ) ≤ (α : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hspec.1
        linarith
      calc
        ((lowerDeficitSum v H α h : ℕ) : ℝ)
            = ∑ i ∈ lowerLookaheadSet v H α h,
                ((⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ - h i : ℕ) : ℝ) := by
              rw [lowerDeficitSum_def]
              push_cast
              rfl
        _ ≤ ∑ i ∈ lowerLookaheadSet v H α h, ((α : ℝ) - 1) * popProp v i :=
            Finset.sum_le_sum hterm
        _ = ((α : ℝ) - 1) * ∑ i ∈ lowerLookaheadSet v H α h, popProp v i :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((α : ℝ) - 1) * ∑ i : Fin n, popProp v i := by
            refine mul_le_mul_of_nonneg_left ?_ hα1
            exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ (popProp_pos hv i).le
        _ = (α : ℝ) - 1 := by rw [sum_popProp hn hv, mul_one]
    have hlt : lowerDeficitSum v H α h < α := by
      exact_mod_cast (lt_of_le_of_lt hsumR (by linarith : (α : ℝ) - 1 < (α : ℝ)))
    omega
  · rw [eligibleSet_def, lowerEligibleSet_eq_univ_of_not_exists h_ex, Finset.univ_inter]
    exact upperEligibleSet_nonempty hn hv hsum

/-- When the minimal lookahead set `lowerLookaheadSet v H (Nat.find h_ex) h` is a proper subset of
`Finset.univ`, the minimal lookahead step `Nat.find h_ex` is bounded above by
`max_i ⌈(h i - quota v H i) / popProp v i⌉₊`. -/
theorem alphaMin_le_max_ceil_of_lowerEligibleSet_ne_univ {n : ℕ} {v : Fin n → ℝ} {H : ℕ}
    {h : Fin n → ℕ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (hsum : ∑ i, h i = H)
    (h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h)
    (hne : lowerLookaheadSet v H (Nat.find h_ex) h ≠ Finset.univ) :
    ∃ i : Fin n, Nat.find h_ex ≤ ⌈((h i : ℝ) - quota v H i) / popProp v i⌉₊ := by
  let α := Nat.find h_ex
  have hspec : 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h := Nat.find_spec h_ex
  by_contra hno
  push Not at hno
  have hlt_all : ∀ i : Fin n, (h i : ℝ) < ((H : ℝ) + (α : ℝ)) * popProp v i := by
    intro i
    have hi_ceil : ((h i : ℝ) - quota v H i) / popProp v i ≤
        (⌈((h i : ℝ) - quota v H i) / popProp v i⌉₊ : ℝ) := Nat.le_ceil _
    have hi_lt : (⌈((h i : ℝ) - quota v H i) / popProp v i⌉₊ : ℝ) < (α : ℝ) :=
      Nat.cast_lt.mpr (hno i)
    have hdiv : ((h i : ℝ) - quota v H i) / popProp v i < (α : ℝ) := lt_of_le_of_lt hi_ceil hi_lt
    have hpi : 0 < popProp v i := popProp_pos hv i
    have hmul : (h i : ℝ) - quota v H i < (α : ℝ) * popProp v i := (div_lt_iff₀ hpi).mp hdiv
    rw [quota_def] at hmul
    linarith
  have hle_fl : ∀ i : Fin n, h i ≤ ⌊((H : ℝ) + (α : ℝ)) * popProp v i⌋₊ := by
    intro i
    exact Nat.le_floor (hlt_all i).le
  have hex_not : ∃ i₀ : Fin n, i₀ ∉ lowerLookaheadSet v H α h := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_of_forall hall)
  obtain ⟨i₀, hi₀⟩ := hex_not
  rw [mem_lowerLookaheadSet_iff] at hi₀
  have hi₀_eq : ⌊((H : ℝ) + (α : ℝ)) * popProp v i₀⌋₊ = h i₀ := by
    have := hle_fl i₀
    omega
  have hi₀_lt : (⌊((H : ℝ) + (α : ℝ)) * popProp v i₀⌋₊ : ℝ) <
      ((H : ℝ) + (α : ℝ)) * popProp v i₀ := by
    rw [hi₀_eq]
    exact hlt_all i₀
  have hsum_lt :
      ((∑ j : Fin n, ⌊((H : ℝ) + (α : ℝ)) * popProp v j⌋₊ : ℕ) : ℝ) <
        ((H + α : ℕ) : ℝ) := by
    calc
      ((∑ j : Fin n, ⌊((H : ℝ) + (α : ℝ)) * popProp v j⌋₊ : ℕ) : ℝ)
          = ∑ j : Fin n, (⌊((H : ℝ) + (α : ℝ)) * popProp v j⌋₊ : ℝ) := by push_cast; rfl
      _ < ∑ j : Fin n, ((H : ℝ) + (α : ℝ)) * popProp v j := by
          refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hi₀_lt⟩
          exact Nat.floor_le (mul_nonneg (by positivity) (popProp_pos hv j).le)
      _ = ((H : ℝ) + (α : ℝ)) * ∑ j : Fin n, popProp v j := (Finset.mul_sum _ _ _).symm
      _ = ((H + α : ℕ) : ℝ) := by rw [sum_popProp hn hv, mul_one]; push_cast; rfl
  have hsum_nat : ∑ j : Fin n, ⌊((H : ℝ) + (α : ℝ)) * popProp v j⌋₊ < H + α := by
    exact_mod_cast hsum_lt
  have hsplit : lowerDeficitSum v H α h + ∑ j : Fin n, h j =
      ∑ j : Fin n, ⌊((H : ℝ) + (α : ℝ)) * popProp v j⌋₊ := by
    rw [lowerDeficitSum_eq_sum_univ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := hle_fl j
    omega
  omega

/-- Without the condition `lowerLookaheadSet v H (Nat.find h_ex) h ≠ Finset.univ`, the lookahead
step `Nat.find h_ex` can strictly exceed `max_i ⌈(h i - quota v H i) / popProp v i⌉₊`, even for
positive antitone populations and a quota-satisfying allocation summing to `H > 0`. -/
theorem exists_alphaMin_gt_max_ceil :
    ∃ (n : ℕ) (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ),
      0 < n ∧ (∀ i, 0 < v i) ∧ Antitone v ∧ 0 < H ∧ ∑ i, h i = H ∧
        SatisfiesQuotaAlloc v H h ∧
        ∃ h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α h,
          ∀ i : Fin n, ⌈((h i : ℝ) - quota v H i) / popProp v i⌉₊ < Nat.find h_ex := by
  let v : Fin 3 → ℝ := ![2, 1, 1]
  let h : Fin 3 → ℕ := ![1, 0, 0]
  have hv_pos : ∀ i : Fin 3, 0 < v i := by
    intro i
    fin_cases i <;> norm_num [v]
  have hv_anti : Antitone v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [v]
  have htot : totalPop v = 4 := by
    rw [totalPop_def, Fin.sum_univ_three]
    norm_num [v]
  have hp0 : popProp v 0 = 1 / 2 := by
    rw [popProp_def, htot]; norm_num [v]
  have hp1 : popProp v 1 = 1 / 4 := by
    rw [popProp_def, htot]; norm_num [v]
  have hp2 : popProp v 2 = 1 / 4 := by
    rw [popProp_def, htot]; norm_num [v]
  have hsum : ∑ i : Fin 3, h i = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [h]
  have hquota : SatisfiesQuotaAlloc v 1 h := by
    rw [satisfiesQuotaAlloc_def]
    intro i
    fin_cases i
    · right
      rw [quota_def, popProp_def, htot]
      norm_num [v, h]
      exact (Nat.ceil_eq_iff (by norm_num)).mpr (by constructor <;> norm_num) |>.symm
    · left
      rw [quota_def, popProp_def, htot]
      norm_num [v, h]
      exact (Nat.floor_eq_zero.mpr (by norm_num)).symm
    · left
      rw [quota_def, popProp_def, htot]
      norm_num [v, h]
      exact (Nat.floor_eq_zero.mpr (by norm_num)).symm
  have hdef1 : lowerDeficitSum v 1 1 h = 0 := by
    rw [lowerDeficitSum_eq_sum_univ, Fin.sum_univ_three, hp0, hp1, hp2]
    push_cast
    have h0 : ⌊((1 : ℝ) + 1) * (1 / 2)⌋₊ = 1 :=
      (Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num)
    have h1 : ⌊((1 : ℝ) + 1) * (1 / 4)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    rw [h0, h1]
    norm_num [h]
  have hdef2 : lowerDeficitSum v 1 2 h = 0 := by
    rw [lowerDeficitSum_eq_sum_univ, Fin.sum_univ_three, hp0, hp1, hp2]
    push_cast
    have h0 : ⌊((1 : ℝ) + 2) * (1 / 2)⌋₊ = 1 :=
      (Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num)
    have h1 : ⌊((1 : ℝ) + 2) * (1 / 4)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    rw [h0, h1]
    norm_num [h]
  have hdef3 : lowerDeficitSum v 1 3 h = 3 := by
    rw [lowerDeficitSum_eq_sum_univ, Fin.sum_univ_three, hp0, hp1, hp2]
    push_cast
    have h0 : ⌊((1 : ℝ) + 3) * (1 / 2)⌋₊ = 2 :=
      (Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num)
    have h1 : ⌊((1 : ℝ) + 3) * (1 / 4)⌋₊ = 1 :=
      (Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num)
    rw [h0, h1]
    norm_num [h]
  have h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v 1 α h := ⟨3, by omega, by omega⟩
  have hfind : Nat.find h_ex = 3 := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, by omega⟩, fun k hk ↦ ?_⟩
    interval_cases k
    · omega
    · rw [hdef1]; omega
    · rw [hdef2]; omega
  refine ⟨3, v, 1, h, by omega, hv_pos, hv_anti, by omega, hsum, hquota, h_ex, fun i ↦ ?_⟩
  rw [hfind]
  fin_cases i
  · rw [quota_def, popProp_def, htot]
    norm_num [v, h]
  · rw [quota_def, popProp_def, htot]
    norm_num [v, h]
    rw [Nat.ceil_eq_zero.mpr (by norm_num)]
    omega
  · rw [quota_def, popProp_def, htot]
    norm_num [v, h]
    rw [Nat.ceil_eq_zero.mpr (by norm_num)]
    omega

/-! ### Balinski–Young Characterization of Eligible-Step and Quotatone Methods -/

private theorem lowerDeficitSum_le_self_of_isEligStepSeq {n : ℕ} {v : Fin n → ℝ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) {seq : ℕ → Fin n → ℕ} (hseq : IsEligStepSeq v seq) :
    ∀ H α : ℕ, 1 ≤ α → lowerDeficitSum v H α (seq H) ≤ α := by
  intro H
  induction H with
  | zero =>
      intro α hα
      have hR : ((lowerDeficitSum v 0 α (seq 0) : ℕ) : ℝ) ≤ (α : ℝ) := by
        calc
          ((lowerDeficitSum v 0 α (seq 0) : ℕ) : ℝ)
              = ∑ i ∈ lowerLookaheadSet v 0 α (seq 0),
                  ((⌊((0 : ℝ) + (α : ℝ)) * popProp v i⌋₊ - seq 0 i : ℕ) : ℝ) := by
                rw [lowerDeficitSum_def]; push_cast; rfl
          _ = ∑ i ∈ lowerLookaheadSet v 0 α (seq 0), (⌊(α : ℝ) * popProp v i⌋₊ : ℝ) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hseq.1]
                simp
          _ ≤ ∑ i ∈ lowerLookaheadSet v 0 α (seq 0), (α : ℝ) * popProp v i := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg α) (popProp_pos hv i).le)
          _ ≤ ∑ i : Fin n, (α : ℝ) * popProp v i :=
                Finset.sum_le_univ_sum_of_nonneg fun i ↦
                  mul_nonneg (Nat.cast_nonneg α) (popProp_pos hv i).le
          _ = (α : ℝ) * ∑ i : Fin n, popProp v i := (Finset.mul_sum _ _ _).symm
          _ = (α : ℝ) := by rw [sum_popProp hn hv, mul_one]
      exact_mod_cast hR
  | succ H ih =>
      intro α hα
      obtain ⟨i₀, hi₀, hupd⟩ := hseq.2 H
      have hi₀L : i₀ ∈ lowerEligibleSet v H (seq H) :=
        (mem_eligibleSet_iff v H (seq H) i₀).mp hi₀ |>.1
      let q : Fin n → ℕ := fun j ↦ ⌊((H : ℝ) + ((α + 1 : ℕ) : ℝ)) * popProp v j⌋₊
      have hcast_H : ∀ j : Fin n,
          ⌊(((H + 1 : ℕ) : ℝ) + (α : ℝ)) * popProp v j⌋₊ = q j := by
        intro j
        congr 2
        push_cast
        ring
      have hnew_eq : lowerDeficitSum v (H + 1) α (seq (H + 1)) =
          ∑ j : Fin n, (q j - seq (H + 1) j) := by
        rw [lowerDeficitSum_eq_sum_univ]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hcast_H j]
      have hold_eq : lowerDeficitSum v H (α + 1) (seq H) = ∑ j : Fin n, (q j - seq H j) :=
        lowerDeficitSum_eq_sum_univ v H (α + 1) (seq H)
      have hstep_le : ∀ j : Fin n, seq H j ≤ seq (H + 1) j := by
        intro j
        rw [hupd]
        by_cases hj : j = i₀
        · subst hj; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hj]
      have hdef_le : lowerDeficitSum v (H + 1) α (seq (H + 1)) ≤
          lowerDeficitSum v H (α + 1) (seq H) := by
        rw [hnew_eq, hold_eq]
        exact Finset.sum_le_sum fun j _ ↦ Nat.sub_le_sub_left (hstep_le j) (q j)
      have hih : lowerDeficitSum v H (α + 1) (seq H) ≤ α + 1 := ih (α + 1) (by omega)
      by_cases hle : lowerDeficitSum v H (α + 1) (seq H) ≤ α
      · exact le_trans hdef_le hle
      · have heq : lowerDeficitSum v H (α + 1) (seq H) = α + 1 := by omega
        have h_ex : ∃ γ : ℕ, 1 ≤ γ ∧ γ ≤ lowerDeficitSum v H γ (seq H) :=
          ⟨α + 1, by omega, by omega⟩
        have hmin_le : Nat.find h_ex ≤ α + 1 := Nat.find_min' h_ex ⟨by omega, by omega⟩
        rw [lowerEligibleSet_eq_of_exists h_ex] at hi₀L
        have hi₀_next : i₀ ∈ lowerLookaheadSet v H (α + 1) (seq H) :=
          lowerLookaheadSet_mono hv H hmin_le (seq H) hi₀L
        rw [mem_lowerLookaheadSet_iff] at hi₀_next
        have hq_i₀ : seq H i₀ + 1 ≤ q i₀ := hi₀_next
        have hrest :
            ∑ j ∈ Finset.univ.erase i₀, (q j - seq (H + 1) j) =
              ∑ j ∈ Finset.univ.erase i₀, (q j - seq H j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hupd, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hadd : lowerDeficitSum v (H + 1) α (seq (H + 1)) + 1 =
            lowerDeficitSum v H (α + 1) (seq H) := by
          rw [hnew_eq, hold_eq]
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ q j - seq (H + 1) j)
            (Finset.mem_univ i₀)]
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ q j - seq H j)
            (Finset.mem_univ i₀)]
          rw [hrest, hupd, Function.update_self]
          omega
        omega

/-- Balinski–Young characterization: for `0 < n` and positive populations, a sequence of
allocations is an eligible-step sequence if and only if it is house monotone and satisfies quota
at every house size. -/
theorem isEligStepSeq_iff_isHouseMonotone_and_satisfiesQuota {n : ℕ} {v : Fin n → ℝ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (seq : ℕ → Fin n → ℕ) :
    IsEligStepSeq v seq ↔
      IsHouseMonotoneSeq seq ∧ ∀ H : ℕ, SatisfiesQuotaAlloc v H (seq H) := by
  constructor
  · intro hseq
    refine ⟨isHouseMonotoneSeq_of_isEligStepSeq hseq, fun H ↦ ?_⟩
    rw [satisfiesQuotaAlloc_def]
    have hupper : ∀ K : ℕ, ∀ i : Fin n, seq K i ≤ ⌈quota v K i⌉₊ := by
      intro K
      induction K with
      | zero =>
          intro i
          rw [hseq.1]
          simp
      | succ K ihK =>
          intro i
          obtain ⟨i₀, hi₀, hupd⟩ := hseq.2 K
          have hi₀U : i₀ ∈ upperEligibleSet v K (seq K) :=
            (mem_eligibleSet_iff v K (seq K) i₀).mp hi₀ |>.2
          rw [hupd]
          by_cases hi : i = i₀
          · subst hi
            rw [Function.update_self]
            rw [mem_upperEligibleSet_iff] at hi₀U
            have hlt : (seq K i : ℝ) < quota v (K + 1) i := by
              rw [quota_def]; push_cast; exact hi₀U
            exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr hlt)
          · rw [Function.update_of_ne hi]
            have hmono : quota v K i ≤ quota v (K + 1) i := by
              rw [quota_def, quota_def]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ K))
                (popProp_pos hv i).le
            exact le_trans (ihK i) (Nat.ceil_mono hmono)
    have hlower : ∀ K : ℕ, ∀ i : Fin n, ⌊quota v K i⌋₊ ≤ seq K i := by
      intro K
      cases K with
      | zero =>
          intro i
          rw [hseq.1, quota_def]
          simp
      | succ K =>
          intro i
          have hdef1 := lowerDeficitSum_le_self_of_isEligStepSeq hn hv hseq K 1 le_rfl
          by_cases hle : ⌊quota v (K + 1) i⌋₊ ≤ seq K i
          · obtain ⟨i₀, _, hupd⟩ := hseq.2 K
            have hstep : seq K i ≤ seq (K + 1) i := by
              rw [hupd]
              by_cases hi : i = i₀
              · subst hi; rw [Function.update_self]; omega
              · rw [Function.update_of_ne hi]
            exact le_trans hle hstep
          · let d : Fin n → ℕ := fun j ↦ ⌊((K : ℝ) + (1 : ℕ)) * popProp v j⌋₊ - seq K j
            have hlt : seq K i + 1 ≤ ⌊((K : ℝ) + (1 : ℕ)) * popProp v i⌋₊ := by
              have hq : quota v (K + 1) i = ((K : ℝ) + (1 : ℕ)) * popProp v i := by
                rw [quota_def]; push_cast; rfl
              rw [← hq]
              omega
            have hiL1 : i ∈ lowerLookaheadSet v K 1 (seq K) :=
              (mem_lowerLookaheadSet_iff v K 1 (seq K) i).mpr hlt
            have hle_sum : d i ≤ lowerDeficitSum v K 1 (seq K) := by
              rw [lowerDeficitSum_def]
              exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) hiL1
            have hpos_def : 1 ≤ lowerDeficitSum v K 1 (seq K) := by
              have hterm : 1 ≤ d i := by simp only [d]; omega
              omega
            have h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v K α (seq K) := ⟨1, le_rfl, hpos_def⟩
            have hfind : Nat.find h_ex = 1 := by
              rw [Nat.find_eq_iff]
              exact ⟨⟨le_rfl, hpos_def⟩, fun k hk ↦ by omega⟩
            obtain ⟨i₀, hi₀, hupd⟩ := hseq.2 K
            have hi₀L : i₀ ∈ lowerLookaheadSet v K 1 (seq K) := by
              have h1 := (mem_eligibleSet_iff v K (seq K) i₀).mp hi₀ |>.1
              rwa [lowerEligibleSet_eq_of_exists h_ex, hfind] at h1
            have hii₀ : i = i₀ := by
              by_contra hne
              have h2 : d i + d i₀ ≤ lowerDeficitSum v K 1 (seq K) := by
                rw [lowerDeficitSum_def]
                have hpair : {i, i₀} ⊆ lowerLookaheadSet v K 1 (seq K) := by
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                calc
                  d i + d i₀
                      = ∑ x ∈ ({i, i₀} : Finset (Fin n)), d x := (Finset.sum_pair hne).symm
                  _ ≤ ∑ x ∈ lowerLookaheadSet v K 1 (seq K), d x :=
                      Finset.sum_le_sum_of_subset hpair
              have hi₀_pos := (mem_lowerLookaheadSet_iff v K 1 (seq K) i₀).mp hi₀L
              have hd_i : 1 ≤ d i := by simp only [d]; omega
              have hd_i₀ : 1 ≤ d i₀ := by simp only [d]; omega
              omega
            subst hii₀
            have hsingle : d i ≤ 1 := by omega
            rw [hupd, Function.update_self]
            have hq : quota v (K + 1) i = ((K : ℝ) + (1 : ℕ)) * popProp v i := by
              rw [quota_def]; push_cast; rfl
            rw [hq]
            simp only [d] at hsingle
            omega
    intro i
    have hu := hupper H i
    have hl := hlower H i
    have hgap := Nat.ceil_le_floor_add_one (quota v H i)
    omega
  · rintro ⟨hm, hq⟩
    refine ⟨hm.1, fun H ↦ ?_⟩
    obtain ⟨i₀, hupd⟩ := hm.2 H
    refine ⟨i₀, ?_, hupd⟩
    rw [mem_eligibleSet_iff]
    constructor
    · by_cases h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum v H α (seq H)
      · rw [lowerEligibleSet_eq_of_exists h_ex]
        let α := Nat.find h_ex
        have hspec : 1 ≤ α ∧ α ≤ lowerDeficitSum v H α (seq H) := Nat.find_spec h_ex
        by_contra hi₀_not
        have hno_change : ∀ j ∈ lowerLookaheadSet v H α (seq H), seq (H + 1) j = seq H j := by
          intro j hj
          have hj_ne : j ≠ i₀ := fun heq ↦ hi₀_not (heq ▸ hj)
          rw [hupd, Function.update_of_ne hj_ne]
        have hfl_le : ∀ j : Fin n, ⌊quota v (H + α) j⌋₊ ≤ seq (H + α) j := by
          intro j
          rcases hq (H + α) j with heq | heq
          · exact heq.symm.le
          · rw [heq]; exact Nat.floor_le_ceil _
        have hdef_le : lowerDeficitSum v H α (seq H) ≤
            ∑ j : Fin n, (seq (H + α) j - seq (H + 1) j) := by
          rw [lowerDeficitSum_def]
          calc
            ∑ j ∈ lowerLookaheadSet v H α (seq H),
                (⌊((H : ℝ) + (α : ℝ)) * popProp v j⌋₊ - seq H j)
                = ∑ j ∈ lowerLookaheadSet v H α (seq H),
                    (⌊quota v (H + α) j⌋₊ - seq (H + 1) j) := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  rw [hno_change j hj, quota_def]
                  push_cast
                  rfl
            _ ≤ ∑ j ∈ lowerLookaheadSet v H α (seq H), (seq (H + α) j - seq (H + 1) j) :=
                  Finset.sum_le_sum fun j _ ↦ Nat.sub_le_sub_right (hfl_le j) _
            _ ≤ ∑ j : Fin n, (seq (H + α) j - seq (H + 1) j) :=
                  Finset.sum_le_univ_sum_of_nonneg fun j ↦ Nat.zero_le _
        have hmono : ∀ j : Fin n, seq (H + 1) j ≤ seq (H + α) j := fun j ↦
          mono_of_isHouseMonotoneSeq hm (by omega) j
        have hsum_diff : (∑ j : Fin n, (seq (H + α) j - seq (H + 1) j)) + (H + 1) = H + α := by
          calc
            (∑ j : Fin n, (seq (H + α) j - seq (H + 1) j)) + (H + 1)
                = ∑ j : Fin n, (seq (H + α) j - seq (H + 1) j) + ∑ j : Fin n, seq (H + 1) j := by
                  rw [sum_eq_of_isHouseMonotoneSeq hm (H + 1)]
            _ = ∑ j : Fin n, ((seq (H + α) j - seq (H + 1) j) + seq (H + 1) j) :=
                  Finset.sum_add_distrib.symm
            _ = ∑ j : Fin n, seq (H + α) j :=
                  Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hmono j)
            _ = H + α := sum_eq_of_isHouseMonotoneSeq hm (H + α)
        omega
      · rw [lowerEligibleSet_eq_univ_of_not_exists h_ex]
        exact Finset.mem_univ i₀
    · rw [mem_upperEligibleSet_iff]
      have hi₀_ceil : seq (H + 1) i₀ ≤ ⌈quota v (H + 1) i₀⌉₊ := by
        rcases hq (H + 1) i₀ with heq | heq
        · rw [heq]; exact Nat.floor_le_ceil _
        · exact heq.le
      have hi₀_lt : seq H i₀ < ⌈quota v (H + 1) i₀⌉₊ := by
        rw [hupd, Function.update_self] at hi₀_ceil
        omega
      have hltR : (seq H i₀ : ℝ) < quota v (H + 1) i₀ := Nat.lt_ceil.mp hi₀_lt
      rw [quota_def] at hltR
      push_cast at hltR
      exact hltR

/-- Every allocation produced by `quotatoneMethod f` at house size `H` sums to `H`. -/
theorem quotatoneMethod_sum_eq {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ} {H : ℕ} {h : Fin n → ℕ}
    (hh : h ∈ quotatoneMethod f v H) : ∑ i, h i = H := by
  rw [mem_quotatoneMethod_iff] at hh
  obtain ⟨seq, hseq, rfl⟩ := hh
  exact sum_eq_of_isHouseMonotoneSeq
    (isHouseMonotoneSeq_of_isEligStepSeq (isEligStepSeq_of_isQuotatoneSeq hseq)) H

/-- Every quotatone method satisfies quota. -/
theorem quotatoneMethod_satisfiesQuota (f : ℕ → ℝ) : SatisfiesQuota (quotatoneMethod f) := by
  rw [satisfiesQuota_def]
  intro n v H hn hv _ _ h hh
  rw [mem_quotatoneMethod_iff] at hh
  obtain ⟨seq, hseq, rfl⟩ := hh
  have hchar := (isEligStepSeq_iff_isHouseMonotone_and_satisfiesQuota hn hv seq).mp
    (isEligStepSeq_of_isQuotatoneSeq hseq)
  exact hchar.2 H

private theorem exists_quotatone_step {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ} {H : ℕ}
    {h : Fin n → ℕ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (hf : ∀ k, 0 ≤ f k)
    (hsum : ∑ i, h i = H) :
    ∃ i ∈ eligibleSet v H h, ∀ j ∈ eligibleSet v H h, v j * f (h i) ≤ v i * f (h j) := by
  have hne : (eligibleSet v H h).Nonempty := eligibleSet_nonempty hn hv hsum
  by_cases hzero : ∃ i ∈ eligibleSet v H h, f (h i) = 0
  · obtain ⟨i, hi, hfi⟩ := hzero
    refine ⟨i, hi, fun j _ ↦ ?_⟩
    rw [hfi, mul_zero]
    exact mul_nonneg (hv i).le (hf (h j))
  · push Not at hzero
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (eligibleSet v H h) (fun j ↦ v j / f (h j)) hne
    have hfi : 0 < f (h i) := lt_of_le_of_ne (hf (h i)) (Ne.symm (hzero i hi))
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    have hfj : 0 < f (h j) := lt_of_le_of_ne (hf (h j)) (Ne.symm (hzero j hj))
    exact (quotatone_priority_div_iff hfi hfj).mp (hmax j hj)

/-- For `0 < n`, positive populations, and any nonnegative rounding function `f : ℕ → ℝ`, the
quotatone method `quotatoneMethod f v H` is nonempty for every house size `H`. -/
theorem quotatoneMethod_nonempty {f : ℕ → ℝ} {n : ℕ} {v : Fin n → ℝ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hf : ∀ k, 0 ≤ f k) (H : ℕ) :
    (quotatoneMethod f v H).Nonempty := by
  let next : ℕ → (Fin n → ℕ) → Fin n → ℕ := fun K h ↦
    if hsum : ∑ i, h i = K then
      let i := Classical.choose (exists_quotatone_step hn hv hf hsum)
      Function.update h i (h i + 1)
    else h
  let seq : ℕ → Fin n → ℕ := Nat.rec 0 next
  have hseq_sum : ∀ K : ℕ, ∑ i, seq K i = K := by
    intro K
    induction K with
    | zero =>
        change ∑ i, (0 : Fin n → ℕ) i = 0
        simp
    | succ K ih =>
        change next K (seq K) |> fun h ↦ ∑ i, h i = K + 1
        dsimp only [next]
        rw [dite_eq_left ih, sum_update_add_one, ih]
  have hseq : IsQuotatoneSeq f v seq := by
    refine ⟨rfl, fun K ↦ ?_⟩
    have hsumK := hseq_sum K
    let hstep := exists_quotatone_step hn hv hf hsumK
    refine ⟨Classical.choose hstep, (Classical.choose_spec hstep).1,
      (Classical.choose_spec hstep).2, ?_⟩
    change next K (seq K) = _
    dsimp only [next]
    rw [dite_eq_left hsumK]
  exact ⟨seq H, (mem_quotatoneMethod_iff f v H (seq H)).mpr ⟨seq, hseq, rfl⟩⟩

end Papers.arxiv_2311_06969
