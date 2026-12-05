module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski,
   Agnieszka Tatarczuk, "An Improved Deterministic Algorithm for the Online Min-Sum Set Cover
   Problem", arXiv:2306.17755, https://arxiv.org/abs/2306.17755. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17755.Defs
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algorithm DLM, Parameterized DLM_c, Termination, and Budget Invariants

This module formalizes Routine 1 (`\fetch`), Algorithm 2 (`\DLM`), the parameterized variant
`\DLM_c` (Appendix A), Lemma 1 (`lem:budgets_controlled`), and Observation 2
(`obs:budget_invariant`) from Basiak, Bienkowski, and Tatarczuk (`arXiv:2306.17755`).

## Main definitions

* `Papers.arxiv_2306_17755.DLMState`: internal state `(list, budget)` of `DLM` / `DLM_c`.
* `Papers.arxiv_2306_17755.dlmFetch`: Routine 1 (`\fetch(z)`), moving `z` to position 1 and
  resetting `b(z) ← 0`.
* `Papers.arxiv_2306_17755.eligible`: set `C = {z ∈ α | b(z) ≥ π(z)}` of fetch-eligible items.
* `Papers.arxiv_2306_17755.TieBreaker`, `Papers.arxiv_2306_17755.rightmostTieBreaker`:
  arbitrary deterministic tie-breaking rules for the `while` loop, and the canonical rightmost
  tie-breaker (which preserves relative order of simultaneously eligible items).
* `Papers.arxiv_2306_17755.dlmWhileWith`, `Papers.arxiv_2306_17755.dlmStepWith`,
  `Papers.arxiv_2306_17755.dlmWith`, `Papers.arxiv_2306_17755.dlm`,
  `Papers.arxiv_2306_17755.dlmC`: deterministic online strategies for `msscProblem α r`.
* `Papers.arxiv_2306_17755.BudgetLtPos`, `Papers.arxiv_2306_17755.BudgetLtThreeHalvesPos`:
  post-reordering and mid-reordering budget invariants.

## Main results

* `Papers.arxiv_2306_17755.eligible_dlmFetch_ssubset`,
  `Papers.arxiv_2306_17755.dlmWhileRel_wellFounded`: Lemma 1 (`lem:budgets_controlled`) —
  the `while` loop strictly shrinks `C` on each iteration and terminates for any tie-breaking rule.
* `Papers.arxiv_2306_17755.budgetLtThreeHalvesPos_dlmPreWhile`,
  `Papers.arxiv_2306_17755.budgetLtThreeHalvesPos_dlmFetch`,
  `Papers.arxiv_2306_17755.budgetLtPos_dlmStepWith`: Observation 2 (`obs:budget_invariant`) —
  `b(z) < π(z)` after each step and `b(z) < (3/2) π(z)` throughout list reordering.
-/

public section

namespace Papers.arxiv_2306_17755

open Cslib.DataStructure.Online Cslib.DataStructure.ListUpdate

/-! ### DLM state and Routine 1 (`\fetch`) -/

/-- Internal state of `DLM` (and `DLM_c`): a current list arrangement and rational budgets. -/
@[ext]
structure DLMState (α : Type) where
  /-- Current list ordering of the universe `α`. -/
  list : List α
  /-- Current non-negative budget `b(z)` of each element `z ∈ α`. -/
  budget : α → ℚ

/-- Initial `DLM` state from an initial list `l`: all budgets set to zero. -/
@[expose]
def DLMState.init {α : Type} (l : List α) : DLMState α where
  list := l
  budget := fun _ => 0

/-- The list of `DLMState.init l` is `l`. -/
@[simp]
theorem DLMState.init_list {α : Type} (l : List α) : (DLMState.init l).list = l := rfl

/-- Every budget in `DLMState.init l` is `0`. -/
@[simp]
theorem DLMState.init_budget {α : Type} (l : List α) (w : α) : (DLMState.init l).budget w = 0 := rfl

/-- Initial budgets are nonnegative. -/
theorem zero_le_init_budget {α : Type} (l : List α) (w : α) : 0 ≤ (DLMState.init l).budget w :=
  le_refl (0 : ℚ)

section FetchAndTermination

variable {α : Type} [DecidableEq α]

/-- Routine 1 (`\fetch(z)`, `alg:fetch`): move `z` to the front of the list via adjacent swaps
and reset `b(z) ← 0`. -/
@[expose]
def dlmFetch (st : DLMState α) (z : α) : DLMState α where
  list := moveToFront z st.list
  budget := Function.update st.budget z 0

/-- The list after `dlmFetch st z` is `moveToFront z st.list`. -/
@[simp]
theorem list_dlmFetch (st : DLMState α) (z : α) : (dlmFetch st z).list = moveToFront z st.list :=
  rfl

/-- `dlmFetch` preserves `IsArrangement`. -/
theorem isArrangement_dlmFetch {st : DLMState α} (h : IsArrangement st.list) (z : α) :
    IsArrangement (dlmFetch st z).list :=
  isArrangement_moveToFront h z

/-- After `dlmFetch st z`, the budget of `z` is `0`. -/
@[simp]
theorem budget_dlmFetch_self (st : DLMState α) (z : α) : (dlmFetch st z).budget z = 0 :=
  Function.update_self z 0 st.budget

/-- After `dlmFetch st z`, the budget of every element `w ≠ z` is unchanged. -/
theorem budget_dlmFetch_of_ne (st : DLMState α) {w z : α} (hwz : w ≠ z) :
    (dlmFetch st z).budget w = st.budget w :=
  Function.update_of_ne hwz 0 st.budget

/-- Nonnegativity of all budgets is preserved by `dlmFetch`. -/
theorem budget_nonneg_dlmFetch {st : DLMState α} (hb : ∀ w, 0 ≤ st.budget w) (z w : α) :
    0 ≤ (dlmFetch st z).budget w := by
  by_cases hwz : w = z
  · subst hwz
    simp only [budget_dlmFetch_self, le_refl]
  · rw [budget_dlmFetch_of_ne st hwz]
    exact hb w

variable [Fintype α]

/-- Set `C = {z ∈ α | b(z) ≥ π(z)}` of elements eligible for fetching in the `while` loop. -/
@[expose]
def eligible (st : DLMState α) : Finset α :=
  Finset.univ.filter fun z => (pos st.list z : ℚ) ≤ st.budget z

/-- Membership characterization for `eligible`. -/
theorem mem_eligible {st : DLMState α} {z : α} :
    z ∈ eligible st ↔ (pos st.list z : ℚ) ≤ st.budget z := by
  simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and]

/-- One nondeterministic iteration of the `while` loop in Algorithm 2: fetch some `z ∈ eligible st`.
-/
@[expose]
def DLMWhileRel (st st' : DLMState α) : Prop :=
  ∃ z ∈ eligible st, st' = dlmFetch st z

/-- **Lemma 1 (core step, `lem:budgets_controlled`)**: Executing `fetch(z)` for `z ∈ eligible st`
strictly shrinks the eligible set `C`: `eligible (dlmFetch st z) ⊂ eligible st`. -/
theorem eligible_dlmFetch_ssubset {st : DLMState α} (hl : IsArrangement st.list) {z : α}
    (hz : z ∈ eligible st) : eligible (dlmFetch st z) ⊂ eligible st := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
  · intro w hw
    rw [mem_eligible] at hw ⊢
    by_cases hwz : w = z
    · subst hwz
      simp only [dlmFetch, pos_moveToFront_self, Function.update_self, Nat.cast_one] at hw
      linarith
    · rw [budget_dlmFetch_of_ne st hwz] at hw
      have hle : (pos st.list w : ℚ) ≤ (pos (dlmFetch st z).list w : ℚ) := by
        exact_mod_cast pos_le_pos_moveToFront hl hwz
      exact hle.trans hw
  · intro heq
    have hz' : z ∈ eligible (dlmFetch st z) := heq ▸ hz
    rw [mem_eligible] at hz'
    simp only [dlmFetch, pos_moveToFront_self, Function.update_self, Nat.cast_one] at hz'
    linarith

/-- Executing `fetch(z)` for any `z ∈ eligible st` strictly decreases `(eligible st).card`. -/
theorem card_eligible_dlmFetch_lt {st : DLMState α} (hl : IsArrangement st.list) {z : α}
    (hz : z ∈ eligible st) : (eligible (dlmFetch st z)).card < (eligible st).card :=
  Finset.card_lt_card (eligible_dlmFetch_ssubset hl hz)

/-- **Lemma 1 (`lem:budgets_controlled`)**: The `while` loop of `DLM` terminates on every
arrangement state under arbitrary tie-breaking — the reverse transition relation restricted to
arrangements is well-founded. -/
theorem dlmWhileRel_wellFounded :
    WellFounded (fun st' st : { s : DLMState α // IsArrangement s.list } =>
      DLMWhileRel st.1 st'.1) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun s => (eligible s.1).card) ?_
    (InvImage.wf _ Nat.lt_wfRel.wf)
  rintro ⟨st', hst'⟩ ⟨st, hst⟩ ⟨z, hz, rfl⟩
  exact card_eligible_dlmFetch_lt hst hz

end FetchAndTermination

/-! ### Tie-breaking rules and computable `while` loop -/

/-- A deterministic tie-breaking rule selecting an element of `eligible st` whenever one exists. -/
structure TieBreaker (α : Type) [Fintype α] [DecidableEq α] where
  /-- Select an eligible element to fetch, or `none` if no element is eligible. -/
  choose : DLMState α → Option α
  /-- `choose st = none` if and only if `eligible st = ∅` on any arrangement state. -/
  choose_eq_none_iff : ∀ st, IsArrangement st.list → (choose st = none ↔ eligible st = ∅)
  /-- Whenever `choose st = some z` on an arrangement state, `z ∈ eligible st`. -/
  choose_mem_eligible : ∀ st z, IsArrangement st.list → choose st = some z → z ∈ eligible st

section TieBreakerAndWhile

variable {α : Type} [DecidableEq α] [Fintype α]

/-- Canonical tie-breaker picking the rightmost eligible element on the list (maximum `pos`).
When multiple elements have budgets exceeding `n`, fetching the rightmost eligible element first
brings them to the front preserving their relative order (Appendix A). -/
def rightmostTieBreaker : TieBreaker α where
  choose st := st.list.reverse.find? (fun z => decide ((pos st.list z : ℚ) ≤ st.budget z))
  choose_eq_none_iff st hl := by
    rw [List.find?_eq_none, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h z hz
      have hmem : z ∈ st.list.reverse := List.mem_reverse.2 (hl.2 z)
      have hfalse := h z hmem
      simp only [decide_eq_true_eq] at hfalse
      exact hfalse (mem_eligible.1 hz)
    · intro h z _
      simp only [decide_eq_true_eq]
      intro hle
      exact h z (mem_eligible.2 hle)
  choose_mem_eligible st z _ hsome := by
    have hpred := List.find?_some hsome
    simp only [decide_eq_true_eq] at hpred
    exact mem_eligible.2 hpred

/-- Evaluation of `rightmostTieBreaker.choose`. -/
theorem rightmostTieBreaker_choose (st : DLMState α) :
    rightmostTieBreaker.choose st =
      st.list.reverse.find? (fun z => decide ((pos st.list z : ℚ) ≤ st.budget z)) := by rfl

/-- If `rightmostTieBreaker.choose st = some z`, then every element appearing strictly after `z`
in `st.list` is not eligible. -/
theorem rightmostTieBreaker_max_pos {st : DLMState α} (hl : IsArrangement st.list) {z : α}
    (hsome : rightmostTieBreaker.choose st = some z) {w : α} (hw : w ∈ eligible st) :
    pos st.list w ≤ pos st.list z := by
  by_contra hlt
  push Not at hlt
  have hlt_rev : st.list.reverse.idxOf w < st.list.reverse.idxOf z := by
    have hw_rev := idxOf_reverse_add_idxOf hl.1 (hl.2 w)
    have hz_rev := idxOf_reverse_add_idxOf hl.1 (hl.2 z)
    rw [pos_lt_iff_idxOf_lt] at hlt
    omega
  have hmem_z : z ∈ st.list.reverse := List.mem_reverse.2 (hl.2 z)
  have hz_idx_lt : st.list.reverse.idxOf z < st.list.reverse.length :=
    List.idxOf_lt_length_iff.2 hmem_z
  have hget_z : st.list.reverse[st.list.reverse.idxOf z]'hz_idx_lt = z :=
    List.getElem_idxOf hz_idx_lt
  have hw_idx_lt : st.list.reverse.idxOf w < st.list.reverse.length :=
    lt_trans hlt_rev hz_idx_lt
  have hget_w : st.list.reverse[st.list.reverse.idxOf w]'hw_idx_lt = w :=
    List.getElem_idxOf hw_idx_lt
  have hfind := List.find?_eq_some_iff_getElem.1 hsome
  rcases hfind with ⟨_, i, hi, hget_i, hfirst⟩
  have hi_eq : i = st.list.reverse.idxOf z := by
    have hnd := hl.reverse.1
    rw [← hget_i]
    exact (List.Nodup.idxOf_getElem hnd i hi).symm
  have hlt_i : st.list.reverse.idxOf w < i := hi_eq ▸ hlt_rev
  have hfalse := hfirst (st.list.reverse.idxOf w) hlt_i
  rw [hget_w] at hfalse
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hfalse
  exact hfalse (mem_eligible.1 hw)

/-- Fuel-bounded execution of the `while` loop returning `(finalState, totalFetchSwaps)`. -/
def dlmWhileFuel (tb : TieBreaker α) : ℕ → DLMState α → DLMState α × ℕ
  | 0, st => (st, 0)
  | fuel + 1, st =>
    match tb.choose st with
    | none => (st, 0)
    | some z =>
      let res := dlmWhileFuel tb fuel (dlmFetch st z)
      (res.1, st.list.idxOf z + res.2)

/-- The `while` loop of Algorithm 2 (Lines 5–6) run with sufficient fuel `Fintype.card α`,
returning `(finalState, totalFetchSwaps)`. -/
def dlmWhileWithCost (tb : TieBreaker α) (st : DLMState α) : DLMState α × ℕ :=
  dlmWhileFuel tb (Fintype.card α) st

/-- Final state of the `while` loop of Algorithm 2 (Lines 5–6). -/
def dlmWhileWith (tb : TieBreaker α) (st : DLMState α) : DLMState α :=
  (dlmWhileWithCost tb st).1

/-- Total number of swaps performed across all `fetch` calls in the `while` loop. -/
def dlmWhileSwapCost (tb : TieBreaker α) (st : DLMState α) : ℕ :=
  (dlmWhileWithCost tb st).2

/-- Fuel invariance: once `fuel ≥ (eligible st).card`, `dlmWhileFuel` gives the same result for any
larger fuel. -/
theorem dlmWhileFuel_eq_of_card_le (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) {f₁ f₂ : ℕ}
    (hf₁ : (eligible st).card ≤ f₁) (hf₂ : (eligible st).card ≤ f₂) :
    dlmWhileFuel tb f₁ st = dlmWhileFuel tb f₂ st := by
  induction hcard : (eligible st).card using Nat.strong_induction_on generalizing st f₁ f₂ with
  | _ k ih =>
    subst hcard
    cases hch : tb.choose st with
    | none =>
      have hempty : eligible st = ∅ := (tb.choose_eq_none_iff st hl).1 hch
      cases f₁ with
      | zero =>
        cases f₂ with
        | zero => rfl
        | succ f₂' => simp only [dlmWhileFuel, hch]
      | succ f₁' =>
        cases f₂ with
        | zero => simp only [dlmWhileFuel, hch]
        | succ f₂' => simp only [dlmWhileFuel, hch]
    | some z =>
      have hz : z ∈ eligible st := tb.choose_mem_eligible st z hl hch
      have hpos : 0 < (eligible st).card := Finset.card_pos.2 ⟨z, hz⟩
      cases f₁ with
      | zero => omega
      | succ f₁' =>
        cases f₂ with
        | zero => omega
        | succ f₂' =>
          simp only [dlmWhileFuel, hch]
          have hlt := card_eligible_dlmFetch_lt hl hz
          have heq := ih (eligible (dlmFetch st z)).card hlt (isArrangement_dlmFetch hl z)
            (f₁ := f₁') (f₂ := f₂') (by omega) (by omega) rfl
          rw [heq]

/-- Unfolding equation when no element is eligible: `dlmWhileWithCost` terminates immediately. -/
theorem dlmWhileWithCost_of_choose_none (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) (hnone : tb.choose st = none) :
    dlmWhileWithCost tb st = (st, 0) := by
  have hcard : (eligible st).card = 0 := by
    rw [Finset.card_eq_zero]
    exact (tb.choose_eq_none_iff st hl).1 hnone
  rw [dlmWhileWithCost,
    dlmWhileFuel_eq_of_card_le tb hl (f₂ := 0) (Finset.card_le_univ _) (by omega)]
  rfl

/-- Unfolding equation when `tb.choose st = some z`: `dlmWhileWithCost` executes `dlmFetch st z`,
adds `st.list.idxOf z` swaps, and recurses. -/
theorem dlmWhileWithCost_of_choose_some (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) {z : α} (hsome : tb.choose st = some z) :
    dlmWhileWithCost tb st =
      let res := dlmWhileWithCost tb (dlmFetch st z)
      (res.1, st.list.idxOf z + res.2) := by
  have hz : z ∈ eligible st := tb.choose_mem_eligible st z hl hsome
  have hpos : 0 < (eligible st).card := Finset.card_pos.2 ⟨z, hz⟩
  have hcard_le : (eligible st).card ≤ Fintype.card α := Finset.card_le_univ _
  have hlt := card_eligible_dlmFetch_lt hl hz
  have hfuel : Fintype.card α = (Fintype.card α - 1) + 1 := by omega
  rw [dlmWhileWithCost]
  conv_lhs => rw [hfuel]
  simp only [dlmWhileFuel, hsome]
  have heq := dlmWhileFuel_eq_of_card_le tb (isArrangement_dlmFetch hl z)
    (by omega : (eligible (dlmFetch st z)).card ≤ Fintype.card α - 1)
    (Finset.card_le_univ _)
  rw [heq]
  rfl

/-- Unfolding of `dlmWhileWith` when no element is eligible. -/
theorem dlmWhileWith_of_choose_none (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) (hnone : tb.choose st = none) :
    dlmWhileWith tb st = st := by
  simp only [dlmWhileWith, dlmWhileWithCost_of_choose_none tb hl hnone]

/-- Unfolding of `dlmWhileSwapCost` when no element is eligible. -/
theorem dlmWhileSwapCost_of_choose_none (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) (hnone : tb.choose st = none) :
    dlmWhileSwapCost tb st = 0 := by
  simp only [dlmWhileSwapCost, dlmWhileWithCost_of_choose_none tb hl hnone]

/-- Unfolding of `dlmWhileWith` when `tb.choose st = some z`. -/
theorem dlmWhileWith_of_choose_some (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) {z : α} (hsome : tb.choose st = some z) :
    dlmWhileWith tb st = dlmWhileWith tb (dlmFetch st z) := by
  simp only [dlmWhileWith, dlmWhileWithCost_of_choose_some tb hl hsome]

/-- Unfolding of `dlmWhileSwapCost` when `tb.choose st = some z`. -/
theorem dlmWhileSwapCost_of_choose_some (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) {z : α} (hsome : tb.choose st = some z) :
    dlmWhileSwapCost tb st = st.list.idxOf z + dlmWhileSwapCost tb (dlmFetch st z) := by
  simp only [dlmWhileSwapCost, dlmWhileWithCost_of_choose_some tb hl hsome]

/-- Strong induction principle along `dlmWhileWithCost` for arrangement states. -/
theorem dlmWhileWithCost_induction (tb : TieBreaker α)
    {P : DLMState α → DLMState α → ℕ → Prop}
    (hbase : ∀ st, IsArrangement st.list → tb.choose st = none → P st st 0)
    (hstep : ∀ st z, IsArrangement st.list → tb.choose st = some z →
      P (dlmFetch st z) (dlmWhileWith tb (dlmFetch st z)) (dlmWhileSwapCost tb (dlmFetch st z)) →
      P st (dlmWhileWith tb (dlmFetch st z))
        (st.list.idxOf z + dlmWhileSwapCost tb (dlmFetch st z)))
    {st : DLMState α} (hl : IsArrangement st.list) :
    P st (dlmWhileWith tb st) (dlmWhileSwapCost tb st) := by
  induction hcard : (eligible st).card using Nat.strong_induction_on generalizing st with
  | _ k ih =>
    subst hcard
    cases hch : tb.choose st with
    | none =>
      have heq := dlmWhileWithCost_of_choose_none tb hl hch
      simp only [dlmWhileWith, dlmWhileSwapCost, heq]
      exact hbase st hl hch
    | some z =>
      have hz := tb.choose_mem_eligible st z hl hch
      have hlt := card_eligible_dlmFetch_lt hl hz
      have hrec := ih _ hlt (isArrangement_dlmFetch hl z) rfl
      have heq := dlmWhileWithCost_of_choose_some tb hl hch
      simp only [dlmWhileWith, dlmWhileSwapCost, heq]
      exact hstep st z hl hch hrec

/-- `dlmWhileWith` preserves `IsArrangement`. -/
theorem isArrangement_dlmWhileWith (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) : IsArrangement (dlmWhileWith tb st).list :=
  dlmWhileWithCost_induction tb (P := fun _ st' _ => IsArrangement st'.list)
    (fun _ h _ => h) (fun _ _ _ _ ih => ih) hl

/-- Upon termination of `dlmWhileWith`, no element is eligible: `b(z) < π(z)` for all `z`. -/
theorem eligible_dlmWhileWith_eq_empty (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) : eligible (dlmWhileWith tb st) = ∅ :=
  dlmWhileWithCost_induction tb (P := fun _ st' _ => eligible st' = ∅)
    (fun st h hnone => (tb.choose_eq_none_iff st h).1 hnone) (fun _ _ _ _ ih => ih) hl

/-- `dlmWhileWith` preserves nonnegativity of all budgets. -/
theorem budget_nonneg_dlmWhileWith (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) (hb : ∀ w, 0 ≤ st.budget w) :
    ∀ w, 0 ≤ (dlmWhileWith tb st).budget w := by
  induction hcard : (eligible st).card using Nat.strong_induction_on generalizing st with
  | _ k ih =>
    subst hcard
    cases hch : tb.choose st with
    | none =>
      have heq := dlmWhileWithCost_of_choose_none tb hl hch
      simp only [dlmWhileWith, heq]
      exact hb
    | some z =>
      have hz := tb.choose_mem_eligible st z hl hch
      have hlt := card_eligible_dlmFetch_lt hl hz
      have heq := dlmWhileWithCost_of_choose_some tb hl hch
      simp only [dlmWhileWith, heq]
      exact ih _ hlt (isArrangement_dlmFetch hl z) (budget_nonneg_dlmFetch hb z) rfl

/-- The inversion distance between `st.list` and `(dlmWhileWith tb st).list` is at most the total
number of swaps performed during the `while` loop. -/
theorem inversions_dlmWhileWith_le_swapCost (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) :
    inversions st.list (dlmWhileWith tb st).list ≤ dlmWhileSwapCost tb st := by
  refine dlmWhileWithCost_induction tb
    (P := fun st st' cost => inversions st.list st'.list ≤ cost) ?_ ?_ hl
  · intro st _ _
    rw [inversions_self]
  · intro st z hl _ ih
    have htri := inversions_triangle st.list (isArrangement_dlmFetch hl z)
      (dlmWhileWith tb (dlmFetch st z)).list
    have hfetch : inversions st.list (dlmFetch st z).list = st.list.idxOf z :=
      inversions_moveToFront hl z
    omega

end TieBreakerAndWhile

/-! ### Budget increase, single step of `DLM` and `DLM_c`, and Observation 2 -/

section PreWhileAndInvariants

variable {α : Type} [DecidableEq α]

/-- Lines 3–4 of Algorithm 2: add `δ` to the budgets of all elements of `R \ {x}`. -/
@[expose]
def increaseBudgets (st : DLMState α) (R : Finset α) (x : α) (δ : ℚ) : DLMState α where
  list := st.list
  budget := fun z => if z ∈ R ∧ z ≠ x then st.budget z + δ else st.budget z

/-- `increaseBudgets` leaves the list unchanged. -/
@[simp]
theorem list_increaseBudgets (st : DLMState α) (R : Finset α) (x : α) (δ : ℚ) :
    (increaseBudgets st R x δ).list = st.list := rfl

/-- Budget update under `increaseBudgets` for `z ∈ R \ {x}`. -/
theorem budget_increaseBudgets_of_mem (st : DLMState α) {R : Finset α} {x z : α} (δ : ℚ)
    (hzR : z ∈ R) (hzx : z ≠ x) :
    (increaseBudgets st R x δ).budget z = st.budget z + δ := by
  simp only [increaseBudgets, hzR, hzx, ne_eq, not_false_eq_true, and_self, ↓reduceIte]

/-- Budget invariance under `increaseBudgets` for `z ∉ R \ {x}`. -/
theorem budget_increaseBudgets_of_not (st : DLMState α) {R : Finset α} {x z : α} (δ : ℚ)
    (h : ¬ (z ∈ R ∧ z ≠ x)) :
    (increaseBudgets st R x δ).budget z = st.budget z := by
  simp only [increaseBudgets, h, ↓reduceIte]

/-- Lines 1–4 of Algorithm 2 (before the `while` loop), with budget increment denominator `denom`
(`denom = R.items.card` for `DLM`, and `denom = c` for `DLM_c`). -/
@[expose]
def dlmPreWhile {r : ℕ} (st : DLMState α) (R : MSSCRequest α r) (denom : ℕ) : DLMState α :=
  match firstElem? st.list R with
  | none => st
  | some x =>
    let ℓ : ℚ := (pos st.list x : ℚ)
    increaseBudgets (dlmFetch st x) R.items x (ℓ / (denom : ℚ))

/-- Characterization of `dlmPreWhile` given `firstElem? st.list R = some x`. -/
theorem dlmPreWhile_of_firstElem?_eq_some {r : ℕ} {st : DLMState α} {R : MSSCRequest α r} {x : α}
    (hx : firstElem? st.list R = some x) (denom : ℕ) :
    dlmPreWhile st R denom =
      increaseBudgets (dlmFetch st x) R.items x ((pos st.list x : ℚ) / (denom : ℚ)) := by
  simp only [dlmPreWhile, hx]

/-- Characterization of `dlmPreWhile` on an arrangement state using `firstElem`. -/
theorem dlmPreWhile_eq {r : ℕ} {st : DLMState α} (hl : IsArrangement st.list)
    (R : MSSCRequest α r) (denom : ℕ) :
    dlmPreWhile st R denom =
      increaseBudgets (dlmFetch st (firstElem st.list R)) R.items (firstElem st.list R)
        ((pos st.list (firstElem st.list R) : ℚ) / (denom : ℚ)) := by
  simp only [dlmPreWhile, firstElem?_eq_some hl R]

/-- `dlmPreWhile` preserves `IsArrangement`. -/
theorem isArrangement_dlmPreWhile {r : ℕ} {st : DLMState α} (hl : IsArrangement st.list)
    (R : MSSCRequest α r) (denom : ℕ) :
    IsArrangement (dlmPreWhile st R denom).list := by
  rw [dlmPreWhile_eq hl R denom]
  exact isArrangement_dlmFetch hl (firstElem st.list R)

/-- `dlmPreWhile` preserves nonnegativity of all budgets. -/
theorem budget_nonneg_dlmPreWhile {r : ℕ} {st : DLMState α} (hl : IsArrangement st.list)
    (hb : ∀ w, 0 ≤ st.budget w) (R : MSSCRequest α r) (denom : ℕ) :
    ∀ w, 0 ≤ (dlmPreWhile st R denom).budget w := by
  rw [dlmPreWhile_eq hl R denom]
  intro w
  simp only [increaseBudgets]
  split_ifs
  · have h1 := budget_nonneg_dlmFetch hb (firstElem st.list R) w
    have h2 : (0 : ℚ) ≤ (pos st.list (firstElem st.list R) : ℚ) / (denom : ℚ) := by positivity
    linarith
  · exact budget_nonneg_dlmFetch hb (firstElem st.list R) w

/-- Post-reordering budget invariant (Observation 2, first part): `0 ≤ b(z) < π(z)` for all `z`. -/
def BudgetLtPos (st : DLMState α) : Prop :=
  ∀ z, 0 ≤ st.budget z ∧ st.budget z < pos st.list z

/-- Nonnegativity of budgets from `BudgetLtPos`. -/
theorem BudgetLtPos.nonneg {st : DLMState α} (h : BudgetLtPos st) (z : α) : 0 ≤ st.budget z :=
  (h z).1

/-- Strict upper bound `b(z) < π(z)` from `BudgetLtPos`. -/
theorem BudgetLtPos.lt_pos {st : DLMState α} (h : BudgetLtPos st) (z : α) :
    st.budget z < pos st.list z :=
  (h z).2

/-- Mid-reordering budget invariant (Observation 2, second part): `0 ≤ b(z) < (3/2) π(z)` for all
`z`. -/
def BudgetLtThreeHalvesPos (st : DLMState α) : Prop :=
  ∀ z, 0 ≤ st.budget z ∧ st.budget z < (3 / 2 : ℚ) * pos st.list z

/-- Nonnegativity of budgets from `BudgetLtThreeHalvesPos`. -/
theorem BudgetLtThreeHalvesPos.nonneg {st : DLMState α} (h : BudgetLtThreeHalvesPos st) (z : α) :
    0 ≤ st.budget z :=
  (h z).1

/-- Strict upper bound `b(z) < (3/2) π(z)` from `BudgetLtThreeHalvesPos`. -/
theorem BudgetLtThreeHalvesPos.lt_three_halves {st : DLMState α} (h : BudgetLtThreeHalvesPos st)
    (z : α) : st.budget z < (3 / 2 : ℚ) * pos st.list z :=
  (h z).2

/-- `BudgetLtPos` holds on every initial state `DLMState.init l`. -/
theorem budgetLtPos_init (l : List α) : BudgetLtPos (DLMState.init l) := by
  intro z
  simp only [DLMState.init]
  refine ⟨le_refl 0, ?_⟩
  have h1 : (1 : ℚ) ≤ pos l z := by exact_mod_cast pos_ge_one l z
  linarith

/-- `BudgetLtPos` implies `BudgetLtThreeHalvesPos`. -/
theorem BudgetLtPos.toThreeHalves {st : DLMState α} (h : BudgetLtPos st) :
    BudgetLtThreeHalvesPos st := by
  intro z
  obtain ⟨h0, hlt⟩ := h z
  have h1 : (1 : ℚ) ≤ pos st.list z := by exact_mod_cast pos_ge_one st.list z
  exact ⟨h0, by linarith⟩

/-- **Observation 2 (Lines 1–4, `obs:budget_invariant`)**: Starting from `BudgetLtPos st`,
after `fetch(x)` and increasing the budgets of `y ∈ R \ {x}` by `π(x) / |R|`, every element
satisfies `0 ≤ b(z) < (3/2) π(z)`. -/
theorem budgetLtThreeHalvesPos_dlmPreWhile {r : ℕ} {st : DLMState α}
    (hl : IsArrangement st.list) (hb : BudgetLtPos st) (R : MSSCRequest α r) :
    BudgetLtThreeHalvesPos (dlmPreWhile st R R.items.card) := by
  rw [dlmPreWhile_eq hl R R.items.card]
  set x := firstElem st.list R
  intro z
  refine ⟨?_, ?_⟩
  · have hnn := budget_nonneg_dlmPreWhile hl (fun w => (hb w).1) R R.items.card z
    rw [dlmPreWhile_eq hl R R.items.card] at hnn
    exact hnn
  · simp only [increaseBudgets]
    split_ifs with hz
    · obtain ⟨hzR, hzx⟩ := hz
      have hxR : x ∈ R.items := firstElem_mem hl R
      have hcard_ge_two : 2 ≤ R.items.card := by
        have hpair : ({x, z} : Finset α) ⊆ R.items := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have h2 : ({x, z} : Finset α).card = 2 := Finset.card_pair (Ne.symm hzx)
        have hle := Finset.card_le_card hpair
        omega
      have hpos_lt : pos st.list x < pos st.list z := pos_firstElem_lt_of_mem_ne hl R hzR hzx
      have hpos_eq : pos (dlmFetch st x).list z = pos st.list z :=
        pos_moveToFront_of_gt hl hpos_lt
      rw [budget_dlmFetch_of_ne st hzx, hpos_eq]
      have hbz : st.budget z < pos st.list z := (hb z).2
      have h2q : (2 : ℚ) ≤ (R.items.card : ℚ) := by exact_mod_cast hcard_ge_two
      have hxq : (pos st.list x : ℚ) < (pos st.list z : ℚ) := by exact_mod_cast hpos_lt
      have hx0 : (0 : ℚ) ≤ (pos st.list x : ℚ) := by positivity
      have hdiv : (pos st.list x : ℚ) / (R.items.card : ℚ) ≤ (pos st.list x : ℚ) / 2 :=
        div_le_div_of_nonneg_left hx0 (by norm_num) h2q
      linarith
    · by_cases hzx : z = x
      · subst hzx
        simp only [dlmFetch, pos_moveToFront_self, Function.update_self, Nat.cast_one]
        norm_num
      · rw [budget_dlmFetch_of_ne st hzx]
        have hbz : st.budget z < pos st.list z := (hb z).2
        have hle : (pos st.list z : ℚ) ≤ (pos (dlmFetch st x).list z : ℚ) := by
          exact_mod_cast pos_le_pos_moveToFront hl hzx
        have h1 : (1 : ℚ) ≤ pos st.list z := by exact_mod_cast pos_ge_one st.list z
        linarith

/-- **Observation 2 (`while` step, `obs:budget_invariant`)**: Every `fetch(z)` preserves
`BudgetLtThreeHalvesPos`. -/
theorem budgetLtThreeHalvesPos_dlmFetch {st : DLMState α} (hl : IsArrangement st.list)
    (hb : BudgetLtThreeHalvesPos st) (z : α) :
    BudgetLtThreeHalvesPos (dlmFetch st z) := by
  intro w
  refine ⟨budget_nonneg_dlmFetch (fun u => (hb u).1) z w, ?_⟩
  by_cases hwz : w = z
  · subst hwz
    simp only [dlmFetch, pos_moveToFront_self, Function.update_self, Nat.cast_one]
    norm_num
  · rw [budget_dlmFetch_of_ne st hwz]
    have hbw : st.budget w < (3 / 2 : ℚ) * pos st.list w := (hb w).2
    have hle : (pos st.list w : ℚ) ≤ (pos (dlmFetch st z).list w : ℚ) := by
      exact_mod_cast pos_le_pos_moveToFront hl hwz
    linarith

end PreWhileAndInvariants

section StepAndStrategies

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Single step of Algorithm 2 (`\DLM`) with tie-breaking rule `tb`. -/
@[expose]
def dlmStepWith (tb : TieBreaker α) {r : ℕ} (st : DLMState α) (R : MSSCRequest α r) :
    DLMState α :=
  dlmWhileWith tb (dlmPreWhile st R R.items.card)

/-- `dlmStepWith` preserves `IsArrangement`. -/
theorem isArrangement_dlmStepWith (tb : TieBreaker α) {r : ℕ} {st : DLMState α}
    (hl : IsArrangement st.list) (R : MSSCRequest α r) :
    IsArrangement (dlmStepWith tb st R).list :=
  isArrangement_dlmWhileWith tb (isArrangement_dlmPreWhile hl R R.items.card)

/-- Single step of parameterized `\DLM_c` (Appendix A) with canonical rightmost tie-breaker. -/
@[expose]
def dlmCStep (c : ℕ) {r : ℕ} (st : DLMState α) (R : MSSCRequest α r) : DLMState α :=
  dlmWhileWith rightmostTieBreaker (dlmPreWhile st R c)

/-- **Observation 2 (post-`while`, `obs:budget_invariant`)**: After `dlmWhileWith`, every element
satisfies `0 ≤ b(z) < π(z)`. -/
theorem budgetLtPos_dlmWhileWith (tb : TieBreaker α) {st : DLMState α}
    (hl : IsArrangement st.list) (hb : ∀ w, 0 ≤ st.budget w) :
    BudgetLtPos (dlmWhileWith tb st) := by
  have hempty := eligible_dlmWhileWith_eq_empty tb hl
  have hnn := budget_nonneg_dlmWhileWith tb hl hb
  intro z
  refine ⟨hnn z, ?_⟩
  have hnot : z ∉ eligible (dlmWhileWith tb st) := by
    rw [hempty]
    exact Finset.notMem_empty z
  rw [mem_eligible, not_le] at hnot
  exact hnot

/-- **Observation 2 (full step, `obs:budget_invariant`)**: `dlmStepWith` preserves `BudgetLtPos`. -/
theorem budgetLtPos_dlmStepWith (tb : TieBreaker α) {r : ℕ} {st : DLMState α}
    (hl : IsArrangement st.list) (hb : BudgetLtPos st) (R : MSSCRequest α r) :
    BudgetLtPos (dlmStepWith tb st R) :=
  budgetLtPos_dlmWhileWith tb (isArrangement_dlmPreWhile hl R R.items.card)
    (budget_nonneg_dlmPreWhile hl (fun w => (hb w).1) R R.items.card)

/-- Inversion distance of a full `DLM` step is bounded by the swaps of `fetch(x)` plus the swaps
of the `while` loop. -/
theorem inversions_dlmStepWith_le (tb : TieBreaker α) {r : ℕ} {st : DLMState α}
    (hl : IsArrangement st.list) (R : MSSCRequest α r) :
    inversions st.list (dlmStepWith tb st R).list ≤
      st.list.idxOf (firstElem st.list R) +
        dlmWhileSwapCost tb (dlmPreWhile st R R.items.card) := by
  set pre := dlmPreWhile st R R.items.card
  have hpre_list : pre.list = moveToFront (firstElem st.list R) st.list := by
    simp only [pre, dlmPreWhile_eq hl R R.items.card, increaseBudgets, dlmFetch]
  have hpre_arr : IsArrangement pre.list := isArrangement_dlmPreWhile hl R R.items.card
  have htri := inversions_triangle st.list hpre_arr (dlmWhileWith tb pre).list
  have h1 : inversions st.list pre.list = st.list.idxOf (firstElem st.list R) := by
    rw [hpre_list]
    exact inversions_moveToFront hl (firstElem st.list R)
  have h2 : inversions pre.list (dlmWhileWith tb pre).list ≤ dlmWhileSwapCost tb pre :=
    inversions_dlmWhileWith_le_swapCost tb hpre_arr
  change inversions st.list (dlmWhileWith tb pre).list ≤ _
  omega

end StepAndStrategies

/-! ### `DetStrategy` packaging for `DLM` and `DLM_c` -/

/-- Algorithm 2 (`\DLM`) packaged as a `Cslib.DataStructure.Online.DetStrategy` for
`msscProblem α r`, parameterized by an arbitrary deterministic tie-breaking rule `tb`. -/
abbrev dlmWith (α : Type) [Fintype α] [DecidableEq α] (r : ℕ) (tb : TieBreaker α) :
    DetStrategy (msscProblem α r) where
  Mem := DLMState α
  ValidMem st := IsArrangement st.list ∧ BudgetLtPos st
  project := DLMState.list
  init := DLMState.init
  step st R := dlmStepWith tb st R
  valid_init hs₀ := ⟨⟨hs₀, budgetLtPos_init _⟩, rfl⟩
  valid_step R h := by
    have hfin := isArrangement_dlmStepWith tb h.1 R
    exact ⟨⟨hfin, budgetLtPos_dlmStepWith tb h.1 h.2 R⟩, h.1, hfin⟩

/-- Canonical deterministic algorithm `\DLM` (Algorithm 2 with rightmost tie-breaking). -/
abbrev dlm (α : Type) [Fintype α] [DecidableEq α] (r : ℕ) :
    DetStrategy (msscProblem α r) :=
  dlmWith α r rightmostTieBreaker

/-- Parameterized deterministic algorithm `\DLM_c` (Appendix A) packaged as a
`Cslib.DataStructure.Online.DetStrategy` for `msscProblem α r`. -/
abbrev dlmC (α : Type) [Fintype α] [DecidableEq α] (r c : ℕ) :
    DetStrategy (msscProblem α r) where
  Mem := DLMState α
  ValidMem st := IsArrangement st.list ∧ ∀ w, 0 ≤ st.budget w
  project := DLMState.list
  init := DLMState.init
  step st R := dlmCStep c st R
  valid_init hs₀ := ⟨⟨hs₀, zero_le_init_budget _⟩, rfl⟩
  valid_step R h := by
    have hpre := isArrangement_dlmPreWhile h.1 R c
    have hfin := isArrangement_dlmWhileWith rightmostTieBreaker hpre
    have hnn := budget_nonneg_dlmWhileWith rightmostTieBreaker hpre
      (budget_nonneg_dlmPreWhile h.1 h.2 R c)
    exact ⟨⟨hfin, hnn⟩, h.1, hfin⟩

end Papers.arxiv_2306_17755
