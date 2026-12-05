module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Data Summarization beyond
   Monotonicity: Non-monotone Two-Stage Submodular Maximization", arXiv:2309.05183,
   https://arxiv.org/abs/2309.05183. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05183.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `Trim` and `Sampling-Greedy` Algorithms

This module formalizes Algorithm 1 (`Sampling-Greedy`), Algorithm 2 (`Trim`), Lemma 1, state
invariants, cardinality feasibility, per-round gain lower bounds, and
element inclusion probability bounds from Section 3 of Shaojie Tang, *Data Summarization beyond
Monotonicity: Non-monotone Two-Stage Submodular Maximization* (`arXiv:2309.05183`,
`main.tex:154-220,304`).

## Main definitions

- `trimStep`, `trimAlong`, `trim`: Algorithm 2 (`Trim`, `main.tex:185-197`).
- `IsTrimmed`: predicate expressing nonnegative reverse marginal utility for every element.
- `SamplingGreedyState`: state `(S, T₁, ..., Tₘ)` of Algorithm 1.
- `combinedGain`, `topLSet`, `updateSubSol`, `updateState`: deterministic sub-steps of
  Algorithm 1 (`main.tex:166-183`).
- `samplingGreedyStep`, `samplingGreedyRounds`, `samplingGreedyStatePMF`, `samplingGreedy`:
  the randomized `Sampling-Greedy` algorithm as a `PMF`.

## Main results

- `lemma_trim`: Lemma 1 (, `main.tex:199-202`), showing `f B ≤ f (trim f B)` and
  `IsTrimmed f (trim f B)` for every submodular `f`.
- `isValidState_of_mem_support_rounds`: every reachable state satisfies `|S| ≤ t`, `T_i ⊆ S`,
  `|T_i| ≤ k`, and `IsTrimmed (extendDummy (f i)) T_i`.
- `samplingGreedy_card_le`: every output `S` in the support of `samplingGreedy` has `|S| ≤ l`.
- `notMemProb_rounds_ge`, `memSubSolProb_rounds_le`: inclusion probability upper bound
  `Pr[x ∈ T_i^{(t)}] ≤ 1 - (1 - 1/l)^t` (`main.tex:304`).
-/

public section

namespace Papers.arxiv_2309_05183

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Algorithm 2 (`Trim`) and Lemma 1 -/

section Trim

variable {α : Type*} [DecidableEq α]

/-- Predicate asserting that no element of `A` has negative marginal contribution to `A`. -/
def IsTrimmed (f : Finset α → ℝ) (A : Finset α) : Prop :=
  ∀ x ∈ A, 0 ≤ f A - f (A.erase x)

/-- Extract nonnegativity of the reverse marginal gain at `x ∈ A` from `IsTrimmed`. -/
theorem IsTrimmed.sub_erase_nonneg {f : Finset α → ℝ} {A : Finset α}
    (hA : IsTrimmed f A) {x : α} (hx : x ∈ A) : 0 ≤ f A - f (A.erase x) :=
  hA x hx

/-- The empty set is vacuously trimmed. -/
theorem isTrimmed_empty (f : Finset α → ℝ) : IsTrimmed f ∅ :=
  fun _ hx ↦ (notMem_empty _ hx).elim

/-- Single iteration of the loop in Algorithm 2 (`main.tex:190-194`): remove `x` from `A` if it
lies in `A` and has strictly negative marginal contribution. -/
noncomputable def trimStep (f : Finset α → ℝ) (A : Finset α) (x : α) : Finset α :=
  if x ∈ A ∧ f A - f (A.erase x) < 0 then A.erase x else A

/-- Iterated trimming pass over a list of candidate elements (`main.tex:189-195`). -/
noncomputable def trimAlong (f : Finset α → ℝ) (B : Finset α) (xs : List α) : Finset α :=
  xs.foldl (trimStep f) B

/-- Algorithm 2 (`Trim(B, f)`, `main.tex:185-197`), iterating over the elements of `B`. -/
noncomputable def trim (f : Finset α → ℝ) (B : Finset α) : Finset α :=
  trimAlong f B B.toList

/-- Each trimming step produces a subset of its input. -/
theorem trimStep_subset (f : Finset α → ℝ) (A : Finset α) (x : α) :
    trimStep f A x ⊆ A := by
  unfold trimStep
  split_ifs
  · exact erase_subset x A
  · exact Subset.rfl

/-- Each trimming step does not decrease the objective value. -/
theorem le_trimStep (f : Finset α → ℝ) (A : Finset α) (x : α) :
    f A ≤ f (trimStep f A x) := by
  unfold trimStep
  split_ifs with h
  · linarith [h.2]
  · exact le_rfl

/-- `trimAlong` returns a subset of `B`. -/
theorem trimAlong_subset (f : Finset α → ℝ) (B : Finset α) (xs : List α) :
    trimAlong f B xs ⊆ B := by
  induction xs generalizing B with
  | nil => exact Subset.rfl
  | cons x xs ih =>
    exact (ih (trimStep f B x)).trans (trimStep_subset f B x)

/-- `trimAlong` does not decrease the value of `f`. -/
theorem le_trimAlong (f : Finset α → ℝ) (B : Finset α) (xs : List α) :
    f B ≤ f (trimAlong f B xs) := by
  induction xs generalizing B with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact (le_trimStep f B x).trans (ih (trimStep f B x))

private theorem trimAlong_isTrimmed_aux {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f) :
    ∀ (xs : List α) (A : Finset α),
      (∀ y ∈ A, y ∉ xs → 0 ≤ f A - f (A.erase y)) →
      IsTrimmed f (trimAlong f A xs) := by
  intro xs
  induction xs with
  | nil =>
    intro A hA y hy
    exact hA y hy (by simp only [List.not_mem_nil, not_false_eq_true])
  | cons x xs ih =>
    intro A hA
    refine ih (trimStep f A x) fun y hy hy_not ↦ ?_
    by_cases hyx : y = x
    · subst hyx
      have hnot : ¬ (y ∈ A ∧ f A - f (A.erase y) < 0) := by
        intro hcond
        have hy' : y ∈ A.erase y := by
          unfold trimStep at hy
          rwa [ite_eq_left hcond] at hy
        exact notMem_erase y A hy'
      have heq : trimStep f A y = A := by
        simp only [trimStep, hnot, ↓reduceIte]
      rw [heq]
      have hyA : y ∈ A := by rwa [heq] at hy
      by_contra hlt
      exact hnot ⟨hyA, lt_of_not_ge hlt⟩
    · have hy_not_cons : y ∉ x :: xs := by
        simp only [List.mem_cons, not_or]
        exact ⟨hyx, hy_not⟩
      have hsub : trimStep f A x ⊆ A := trimStep_subset f A x
      have hyA : y ∈ A := hsub hy
      have hprev : 0 ≤ f A - f (A.erase y) := hA y hyA hy_not_cons
      exact hprev.trans (marginalGain_erase_le hf hsub hy)

/-- If `f` is submodular and `xs` contains every element of `B`, then `trimAlong f B xs`
is trimmed. -/
theorem trimAlong_isTrimmed {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f)
    {B : Finset α} {xs : List α} (hxs : ∀ x ∈ B, x ∈ xs) :
    IsTrimmed f (trimAlong f B xs) :=
  trimAlong_isTrimmed_aux hf xs B fun y hy hy_not ↦ (hy_not (hxs y hy)).elim

/-- `trim f B` is a subset of `B`. -/
theorem trim_subset (f : Finset α → ℝ) (B : Finset α) : trim f B ⊆ B :=
  trimAlong_subset f B B.toList

/-- `trim f B` does not decrease `f`. -/
theorem le_trim (f : Finset α → ℝ) (B : Finset α) : f B ≤ f (trim f B) :=
  le_trimAlong f B B.toList

/-- `trim f B` is trimmed whenever `f` is submodular. -/
theorem trim_isTrimmed {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f) (B : Finset α) :
    IsTrimmed f (trim f B) :=
  trimAlong_isTrimmed hf fun _ hx ↦ mem_toList.mpr hx

/-- **Lemma 1** (, `main.tex:199-202`): for any submodular `f` and set `B`,
`A = Trim(B, f)` satisfies `f A ≥ f B` and `f A - f (A \ {x}) ≥ 0` for all `x ∈ A`. -/
theorem lemma_trim {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f) (B : Finset α) :
    f B ≤ f (trim f B) ∧ ∀ x ∈ trim f B, 0 ≤ f (trim f B) - f ((trim f B).erase x) :=
  ⟨le_trim f B, trim_isTrimmed hf B⟩

end Trim

/-! ### 2. Algorithm 1 (`Sampling-Greedy`) -/

section SamplingGreedy

variable {Ω ι : Type*}

/-- State maintained by `Sampling-Greedy` (Algorithm 1, `main.tex:166-183`): the current
reduced ground set `selected ⊆ Ω ⊕ Fin l` and the feasible subsets `subSols i ⊆ selected`. -/
@[ext]
structure SamplingGreedyState (Ω : Type*) (ι : Type*) (l : ℕ) where
  /-- Selected subset `S ⊆ Ω' = Ω ⊕ Fin l`. -/
  selected : Finset (Ω ⊕ Fin l)
  /-- Maintained feasible solution `T_i ⊆ S` for each `i ∈ ι`. -/
  subSols : ι → Finset (Ω ⊕ Fin l)

/-- Equivalence between `SamplingGreedyState` and its product of fields. -/
def samplingGreedyStateEquiv (Ω ι : Type*) (l : ℕ) :
    SamplingGreedyState Ω ι l ≃ Finset (Ω ⊕ Fin l) × (ι → Finset (Ω ⊕ Fin l)) where
  toFun st := (st.selected, st.subSols)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `SamplingGreedyState Ω ι l` is finite whenever `Ω` and `ι` are finite. -/
noncomputable instance instFintypeSamplingGreedyState [Fintype Ω] [Fintype ι] {l : ℕ} :
    Fintype (SamplingGreedyState Ω ι l) := by
  have hfin : Finite (SamplingGreedyState Ω ι l) :=
    Finite.of_equiv _ (samplingGreedyStateEquiv Ω ι l).symm
  exact Fintype.ofFinite _

/-- Initial state `(∅, fun _ ↦ ∅)` of Algorithm 1 (`main.tex:170`). -/
def initState (Ω ι : Type*) (l : ℕ) : SamplingGreedyState Ω ι l where
  selected := ∅
  subSols _ := ∅

/-- Combined local-search contribution `∑ i, ∇_i(x, T_i)` of item `x` at state `st`
(`main.tex:156-159`). -/
noncomputable def combinedGain [Fintype ι] [DecidableEq Ω] (f : ι → Finset Ω → ℝ) (k l : ℕ)
    (st : SamplingGreedyState Ω ι l) (x : Ω ⊕ Fin l) : ℝ :=
  ∑ i : ι, localGain (extendDummy (f i)) k x (st.subSols i)

/-- Sum formula for `combinedGain`. -/
theorem combinedGain_eq_sum [Fintype ι] [DecidableEq Ω] (f : ι → Finset Ω → ℝ) (k l : ℕ)
    (st : SamplingGreedyState Ω ι l) (x : Ω ⊕ Fin l) :
    combinedGain f k l st x = ∑ i : ι, localGain (extendDummy (f i)) k x (st.subSols i) := by
  rfl

/-- Nonnegativity of `combinedGain`. -/
theorem combinedGain_nonneg [Fintype ι] [DecidableEq Ω] (f : ι → Finset Ω → ℝ) (k l : ℕ)
    (st : SamplingGreedyState Ω ι l) (x : Ω ⊕ Fin l) :
    0 ≤ combinedGain f k l st x :=
  sum_nonneg fun _ _ ↦ localGain_nonneg _ _ _ _

/-- The family of all size-`l` subsets of the extended ground set `Ω ⊕ Fin l`. -/
def lSubsets (Ω : Type*) [Fintype Ω] (l : ℕ) : Finset (Finset (Ω ⊕ Fin l)) :=
  (Finset.univ : Finset (Ω ⊕ Fin l)).powersetCard l

/-- `lSubsets Ω l` is always nonempty because `Ω ⊕ Fin l` contains `l` dummy items. -/
theorem lSubsets_nonempty (Ω : Type*) [Fintype Ω] (l : ℕ) :
    (lSubsets Ω l).Nonempty := by
  refine ⟨(Finset.univ : Finset (Fin l)).map ⟨Sum.inr, Sum.inr_injective⟩, ?_⟩
  simp only [lSubsets, mem_powersetCard, subset_univ, true_and, card_map, card_univ,
    Fintype.card_fin]

/-- Maximizing size-`l` candidate set `M ∈ argmax_{A ⊆ Ω', |A| = l} ∑_{x ∈ A} ∑_i ∇_i(x, T_i)`
(Line 3 of Algorithm 1, `main.tex:172`). -/
noncomputable def topLSet [Fintype Ω] [Fintype ι] [DecidableEq Ω] (f : ι → Finset Ω → ℝ)
    (k l : ℕ) (st : SamplingGreedyState Ω ι l) : Finset (Ω ⊕ Fin l) :=
  Classical.choose
    (exists_max_image (lSubsets Ω l) (fun A ↦ ∑ x ∈ A, combinedGain f k l st x)
      (lSubsets_nonempty Ω l))

/-- `topLSet` has cardinality `l`. -/
theorem topLSet_card [Fintype Ω] [Fintype ι] [DecidableEq Ω] (f : ι → Finset Ω → ℝ)
    (k l : ℕ) (st : SamplingGreedyState Ω ι l) :
    (topLSet f k l st).card = l := by
  have hmem := (Classical.choose_spec
    (exists_max_image (lSubsets Ω l) (fun A ↦ ∑ x ∈ A, combinedGain f k l st x)
      (lSubsets_nonempty Ω l))).1
  exact (mem_powersetCard.mp hmem).2

/-- `topLSet` is nonempty whenever `0 < l`. -/
theorem topLSet_nonempty [Fintype Ω] [Fintype ι] [DecidableEq Ω] (f : ι → Finset Ω → ℝ)
    (k l : ℕ) (hl : 0 < l) (st : SamplingGreedyState Ω ι l) :
    (topLSet f k l st).Nonempty :=
  card_pos.mp (by rw [topLSet_card]; exact hl)

/-- Maximality of `topLSet` over all size-`l` subsets of `Ω ⊕ Fin l`. -/
theorem sum_le_sum_topLSet [Fintype Ω] [Fintype ι] [DecidableEq Ω] (f : ι → Finset Ω → ℝ)
    (k l : ℕ) (st : SamplingGreedyState Ω ι l) {A : Finset (Ω ⊕ Fin l)} (hA : A.card = l) :
    ∑ x ∈ A, combinedGain f k l st x ≤ ∑ x ∈ topLSet f k l st, combinedGain f k l st x := by
  have hmax := (Classical.choose_spec
    (exists_max_image (lSubsets Ω l) (fun B ↦ ∑ x ∈ B, combinedGain f k l st x)
      (lSubsets_nonempty Ω l))).2
  exact hmax A (mem_powersetCard.mpr ⟨subset_univ A, hA⟩)

/-- Single-objective update rule (Lines 6–8 of Algorithm 1, `main.tex:175-178`): if
`∇(x, T) > 0`, replace `Rep(x, T)` with `x` and trim the resulting set. -/
noncomputable def updateSubSol {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (x : α) (T : Finset α) : Finset α :=
  if 0 < localGain f k x T then trim f (insert x (T \ repSet f k x T)) else T

/-- Deterministic state transition after sampling `x` (Lines 4–9 of Algorithm 1,
`main.tex:173-179`). -/
noncomputable def updateState [DecidableEq Ω] (f : ι → Finset Ω → ℝ) (k l : ℕ)
    (st : SamplingGreedyState Ω ι l) (x : Ω ⊕ Fin l) : SamplingGreedyState Ω ι l where
  selected := insert x st.selected
  subSols i := updateSubSol (extendDummy (f i)) k x (st.subSols i)

/-- Single randomized round of `Sampling-Greedy` (Lines 3–9 of Algorithm 1, `main.tex:172-179`). -/
noncomputable def samplingGreedyStep [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (f : ι → Finset Ω → ℝ) (k l : ℕ) (hl : 0 < l)
    (st : SamplingGreedyState Ω ι l) : PMF (SamplingGreedyState Ω ι l) :=
  (Cslib.Probability.PMF.uniformOfFinset (topLSet f k l st)
    (topLSet_nonempty f k l hl st)).map (updateState f k l st)

/-- State distribution after `t` rounds of `Sampling-Greedy`. -/
noncomputable def samplingGreedyRounds [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (f : ι → Finset Ω → ℝ) (k l : ℕ) (hl : 0 < l) :
    ℕ → PMF (SamplingGreedyState Ω ι l)
  | 0 => PMF.pure (initState Ω ι l)
  | t + 1 => (samplingGreedyRounds f k l hl t).bind (samplingGreedyStep f k l hl)

/-- Final state distribution of `Sampling-Greedy` after `l` rounds (Algorithm 1,
`main.tex:166-183`). -/
noncomputable def samplingGreedyStatePMF [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (f : ι → Finset Ω → ℝ) (k l : ℕ) : PMF (SamplingGreedyState Ω ι l) :=
  if hl : 0 < l then samplingGreedyRounds f k l hl l else PMF.pure (initState Ω ι l)

/-- Output distribution of `Sampling-Greedy` over reduced ground sets `S ⊆ Ω` obtained by
removing dummy items (`main.tex:154,181`). -/
noncomputable def samplingGreedy [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (f : ι → Finset Ω → ℝ) (k l : ℕ) : PMF (Finset Ω) :=
  (samplingGreedyStatePMF f k l).map (fun st ↦ realItems st.selected)

/-- At round `0`, `samplingGreedyRounds` is the point mass on `initState`. -/
@[simp]
theorem samplingGreedyRounds_zero [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (f : ι → Finset Ω → ℝ) (k l : ℕ) (hl : 0 < l) :
    samplingGreedyRounds f k l hl 0 = PMF.pure (initState Ω ι l) := by
  rfl

/-- Recursive step equation for `samplingGreedyRounds`. -/
@[simp]
theorem samplingGreedyRounds_succ [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (f : ι → Finset Ω → ℝ) (k l : ℕ) (hl : 0 < l) (t : ℕ) :
    samplingGreedyRounds f k l hl (t + 1) =
      (samplingGreedyRounds f k l hl t).bind (samplingGreedyStep f k l hl) := by
  rfl

/-- Expectation over a single `samplingGreedyStep` averages over `topLSet`. -/
theorem pmfExpect_samplingGreedyStep [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (f : ι → Finset Ω → ℝ) (k l : ℕ) (hl : 0 < l)
    (st : SamplingGreedyState Ω ι l) (g : SamplingGreedyState Ω ι l → ℝ) :
    pmfExpect (samplingGreedyStep f k l hl st) g =
      (1 / (l : ℝ)) * ∑ x ∈ topLSet f k l st, g (updateState f k l st x) := by
  simp only [samplingGreedyStep, pmfExpect_map, pmfExpect_uniformOfFinset, topLSet_card]

/-- When `l = 0`, `samplingGreedy` returns `∅` with probability `1`. -/
@[simp]
theorem samplingGreedy_zero [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (f : ι → Finset Ω → ℝ) (k : ℕ) :
    samplingGreedy f k 0 = PMF.pure ∅ := by
  simp only [samplingGreedy, samplingGreedyStatePMF, lt_irrefl, ↓reduceDIte, PMF.pure_map,
    initState, realItems_empty]

/-- When `0 < l`, `samplingGreedy` pushes `samplingGreedyRounds` at round `l` forward along
`realItems`. -/
theorem samplingGreedy_of_pos [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (f : ι → Finset Ω → ℝ) (k l : ℕ) (hl : 0 < l) :
    samplingGreedy f k l =
      (samplingGreedyRounds f k l hl l).map (fun st ↦ realItems st.selected) := by
  simp only [samplingGreedy, samplingGreedyStatePMF, hl, ↓reduceDIte]

end SamplingGreedy

/-! ### 3. Invariants, Per-Round Gains, and Inclusion Probability Bounds -/

section Invariants

variable {Ω ι : Type*}

/-- Loop invariant holding at the end of round `t` of `Sampling-Greedy`. -/
structure IsValidState [DecidableEq Ω] (f : ι → Finset Ω → ℝ) (k l t : ℕ)
    (st : SamplingGreedyState Ω ι l) : Prop where
  /-- At most `t` elements have been selected after `t` rounds. -/
  selected_card_le : st.selected.card ≤ t
  /-- Every maintained subset `T_i` is contained in `S`. -/
  subSols_subset_selected : ∀ i, st.subSols i ⊆ st.selected
  /-- Every maintained subset `T_i` respects the cardinality constraint `|T_i| ≤ k`. -/
  subSols_card_le : ∀ i, (st.subSols i).card ≤ k
  /-- Every maintained subset `T_i` is trimmed. -/
  subSols_trimmed : ∀ i, IsTrimmed (extendDummy (f i)) (st.subSols i)

/-- The initial state satisfies `IsValidState` at round `0`. -/
theorem isValidState_initState [DecidableEq Ω] (f : ι → Finset Ω → ℝ) (k l : ℕ) :
    IsValidState f k l 0 (initState Ω ι l) where
  selected_card_le := by simp only [initState, card_empty, le_refl]
  subSols_subset_selected _ := empty_subset _
  subSols_card_le _ := by simp only [initState, card_empty, Nat.zero_le]
  subSols_trimmed _ := isTrimmed_empty _

/-- Updating `T` via `updateSubSol` preserves `|T| ≤ k`, subset inclusion into `insert x S`,
and trimmedness. -/
theorem updateSubSol_subset {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (x : α) (T : Finset α) :
    updateSubSol f k x T ⊆ insert x T := by
  unfold updateSubSol
  split_ifs
  · refine (trim_subset f _).trans ?_
    exact insert_subset_insert x sdiff_subset
  · exact subset_insert x T

/-- `updateSubSol` preserves cardinality `≤ k`. -/
theorem updateSubSol_card_le {α : Type*} [DecidableEq α] (f : Finset α → ℝ) {k : ℕ}
    (x : α) {T : Finset α} (hcard : T.card ≤ k) :
    (updateSubSol f k x T).card ≤ k := by
  unfold updateSubSol
  split_ifs with hpos
  · exact (card_le_card (trim_subset f _)).trans (repSet_card_update_le f hcard hpos)
  · exact hcard

/-- `updateSubSol` preserves trimmedness for any submodular `f`. -/
theorem updateSubSol_isTrimmed {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) (k : ℕ) (x : α) {T : Finset α} (htrim : IsTrimmed f T) :
    IsTrimmed f (updateSubSol f k x T) := by
  unfold updateSubSol
  split_ifs
  · exact trim_isTrimmed hf _
  · exact htrim

/-- `updateSubSol` increases `f` by at least `localGain f k x T` whenever `|T| ≤ k`. -/
theorem add_localGain_le_updateSubSol {α : Type*} [DecidableEq α] (f : Finset α → ℝ) {k : ℕ}
    (x : α) {T : Finset α} (hcard : T.card ≤ k) :
    f T + localGain f k x T ≤ f (updateSubSol f k x T) := by
  unfold updateSubSol
  split_ifs with hpos
  · have hgain := repSet_gain_eq f hcard hpos
    have htrim := le_trim f (insert x (T \ repSet f k x T))
    linarith
  · have hzero : localGain f k x T = 0 :=
      le_antisymm (not_lt.mp hpos) (localGain_nonneg f k x T)
    rw [hzero, add_zero]

/-- `updateSubSol` never decreases `f` whenever `|T| ≤ k`. -/
theorem le_updateSubSol {α : Type*} [DecidableEq α] (f : Finset α → ℝ) {k : ℕ}
    (x : α) {T : Finset α} (hcard : T.card ≤ k) :
    f T ≤ f (updateSubSol f k x T) := by
  have h1 := add_localGain_le_updateSubSol f x hcard
  have h2 := localGain_nonneg f k x T
  linarith

/-- One step `updateState` advances `IsValidState` from round `t` to `t + 1`. -/
theorem isValidState_updateState [DecidableEq Ω] {f : ι → Finset Ω → ℝ}
    (hf : ∀ i, TauCeti.IsSubmodular (f i)) {k l t : ℕ} {st : SamplingGreedyState Ω ι l}
    (hst : IsValidState f k l t st) (x : Ω ⊕ Fin l) :
    IsValidState f k l (t + 1) (updateState f k l st x) where
  selected_card_le :=
    (card_insert_le x st.selected).trans (Nat.add_le_add_right hst.selected_card_le 1)
  subSols_subset_selected i :=
    (updateSubSol_subset _ k x (st.subSols i)).trans
      (insert_subset_insert x (hst.subSols_subset_selected i))
  subSols_card_le i := updateSubSol_card_le _ x (hst.subSols_card_le i)
  subSols_trimmed i :=
    updateSubSol_isTrimmed (isSubmodular_extendDummy (hf i)) k x (hst.subSols_trimmed i)

/-- Every state in the support of `samplingGreedyRounds` at round `t` satisfies `IsValidState`. -/
theorem isValidState_of_mem_support_rounds [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    {f : ι → Finset Ω → ℝ} (hf : ∀ i, TauCeti.IsSubmodular (f i)) (k l : ℕ) (hl : 0 < l) :
    ∀ (t : ℕ) (st : SamplingGreedyState Ω ι l),
      st ∈ (samplingGreedyRounds f k l hl t).support → IsValidState f k l t st := by
  intro t
  induction t with
  | zero =>
    intro st hst
    simp only [samplingGreedyRounds, PMF.support_pure, Set.mem_singleton_iff] at hst
    rw [hst]
    exact isValidState_initState f k l
  | succ t ih =>
    intro st hst
    simp only [samplingGreedyRounds, PMF.mem_support_bind_iff, samplingGreedyStep,
      PMF.mem_support_map_iff] at hst
    obtain ⟨st', hst', x, _, rfl⟩ := hst
    exact isValidState_updateState hf (ih st' hst') x

/-- Every state in the support of `samplingGreedyStatePMF` satisfies `IsValidState` at round `l`. -/
theorem isValidState_of_mem_support_statePMF [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    {f : ι → Finset Ω → ℝ} (hf : ∀ i, TauCeti.IsSubmodular (f i)) (k l : ℕ)
    {st : SamplingGreedyState Ω ι l} (hst : st ∈ (samplingGreedyStatePMF f k l).support) :
    IsValidState f k l l st := by
  unfold samplingGreedyStatePMF at hst
  split_ifs at hst with hl
  · exact isValidState_of_mem_support_rounds hf k l hl l st hst
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hst
    rw [hst]
    have hl0 : l = 0 := Nat.eq_zero_of_not_pos hl
    rw [hl0]
    exact isValidState_initState f k 0

/-- Every output set `S` in the support of `samplingGreedy f k l` has cardinality at most `l`
(`main.tex:208`). -/
theorem samplingGreedy_card_le [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    {f : ι → Finset Ω → ℝ} (hf : ∀ i, TauCeti.IsSubmodular (f i)) (k l : ℕ)
    {S : Finset Ω} (hS : S ∈ (samplingGreedy f k l).support) :
    S.card ≤ l := by
  simp only [samplingGreedy, PMF.mem_support_map_iff] at hS
  obtain ⟨st, hst, rfl⟩ := hS
  exact (card_realItems_le st.selected).trans
    (isValidState_of_mem_support_statePMF hf k l hst).selected_card_le

/-- Sum of objective values of the maintained subsets `T_i` at a state `st`. -/
noncomputable def stateValue [Fintype ι] (f : ι → Finset Ω → ℝ) {l : ℕ}
    (st : SamplingGreedyState Ω ι l) : ℝ :=
  ∑ i : ι, extendDummy (f i) (st.subSols i)

/-- Sum formula for `stateValue`. -/
theorem stateValue_eq_sum [Fintype ι] (f : ι → Finset Ω → ℝ) {l : ℕ}
    (st : SamplingGreedyState Ω ι l) :
    stateValue f st = ∑ i : ι, extendDummy (f i) (st.subSols i) := by
  rfl

/-- Initial state value equals `∑ i, f i ∅`. -/
@[simp]
theorem stateValue_initState [Fintype ι] (f : ι → Finset Ω → ℝ) (l : ℕ) :
    stateValue f (initState Ω ι l) = ∑ i : ι, f i ∅ := by
  simp only [stateValue, initState, extendDummy_eq, realItems_empty]

/-- At any valid state, `stateValue f st ≤ F(realItems st.selected)`. -/
theorem stateValue_le_twoStageObj [Fintype ι] [DecidableEq Ω] (f : ι → Finset Ω → ℝ)
    {k l t : ℕ} {st : SamplingGreedyState Ω ι l} (hst : IsValidState f k l t st) :
    stateValue f st ≤ twoStageObj f k (realItems st.selected) := by
  simpa only [stateValue, extendDummy_eq] using
    sum_le_twoStageObj f (fun i ↦ realItems (st.subSols i))
      (fun i ↦ realItems_mono (hst.subSols_subset_selected i))
      (fun i ↦ (card_realItems_le _).trans (hst.subSols_card_le i))

/-- Updating a valid state increases `stateValue` by at least `combinedGain`. -/
theorem stateValue_add_combinedGain_le [Fintype ι] [DecidableEq Ω] (f : ι → Finset Ω → ℝ)
    {k l t : ℕ} {st : SamplingGreedyState Ω ι l} (hst : IsValidState f k l t st)
    (x : Ω ⊕ Fin l) :
    stateValue f st + combinedGain f k l st x ≤ stateValue f (updateState f k l st x) := by
  simp only [stateValue, combinedGain, updateState, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ add_localGain_le_updateSubSol (extendDummy (f i)) x
    (hst.subSols_card_le i)

/-- Updating a valid state never decreases `stateValue`. -/
theorem stateValue_le_updateState [Fintype ι] [DecidableEq Ω] (f : ι → Finset Ω → ℝ)
    {k l t : ℕ} {st : SamplingGreedyState Ω ι l} (hst : IsValidState f k l t st)
    (x : Ω ⊕ Fin l) :
    stateValue f st ≤ stateValue f (updateState f k l st x) := by
  have h1 := stateValue_add_combinedGain_le f hst x
  have h2 := combinedGain_nonneg f k l st x
  linarith

/-- Probability that item `x` has NOT been included in `selected`. -/
noncomputable def notMemProb [Fintype Ω] [Fintype ι] [DecidableEq Ω] {l : ℕ}
    (μ : PMF (SamplingGreedyState Ω ι l)) (x : Ω ⊕ Fin l) : ℝ :=
  pmfExpect μ (fun st ↦ if x ∉ st.selected then 1 else 0)

/-- Probability that item `x` lies in `subSols i`. -/
noncomputable def memSubSolProb [Fintype Ω] [Fintype ι] [DecidableEq Ω] {l : ℕ}
    (μ : PMF (SamplingGreedyState Ω ι l)) (i : ι) (x : Ω ⊕ Fin l) : ℝ :=
  pmfExpect μ (fun st ↦ if x ∈ st.subSols i then 1 else 0)

/-- Expectation formula for `memSubSolProb`. -/
theorem memSubSolProb_eq_pmfExpect [Fintype Ω] [Fintype ι] [DecidableEq Ω] {l : ℕ}
    (μ : PMF (SamplingGreedyState Ω ι l)) (i : ι) (x : Ω ⊕ Fin l) :
    memSubSolProb μ i x = pmfExpect μ (fun st ↦ if x ∈ st.subSols i then 1 else 0) := by
  rfl

/-- After `t` rounds of `Sampling-Greedy`, every item `x ∈ Ω ⊕ Fin l` remains unselected with
probability at least `(1 - 1 / l)^t` (`main.tex:304`). -/
theorem notMemProb_rounds_ge [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (f : ι → Finset Ω → ℝ) (k l : ℕ) (hl : 0 < l) (x : Ω ⊕ Fin l) :
    ∀ t : ℕ, (1 - 1 / (l : ℝ)) ^ t ≤ notMemProb (samplingGreedyRounds f k l hl t) x := by
  intro t
  induction t with
  | zero =>
    simp only [pow_zero, notMemProb, samplingGreedyRounds, pmfExpect_pure, initState,
      notMem_empty, not_false_eq_true, ↓reduceIte, le_refl]
  | succ t ih =>
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    have h1_nonneg : 0 ≤ 1 - 1 / (l : ℝ) := by
      have h1le : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      rw [sub_nonneg, div_le_one hl_pos]
      exact h1le
    have hstep : (1 - 1 / (l : ℝ)) * notMemProb (samplingGreedyRounds f k l hl t) x ≤
        notMemProb (samplingGreedyRounds f k l hl (t + 1)) x := by
      simp only [notMemProb, samplingGreedyRounds, pmfExpect_bind, ← pmfExpect_const_mul]
      refine pmfExpect_mono fun st ↦ ?_
      simp only [samplingGreedyStep, pmfExpect_map, pmfExpect_uniformOfFinset,
        topLSet_card, updateState]
      by_cases hx : x ∈ st.selected
      · have hnot : ¬ (x ∉ st.selected) := not_not.mpr hx
        simp only [hnot, ↓reduceIte, mul_zero]
        refine mul_nonneg (by positivity) (sum_nonneg fun y _ ↦ ?_)
        have hmem_ins : x ∈ insert y st.selected := mem_insert_of_mem hx
        simp only [hmem_ins, not_true_eq_false, ↓reduceIte, le_refl]
      · simp only [hx, not_false_eq_true, ↓reduceIte, mul_one]
        have hsum_ge : ((l : ℝ) - 1) ≤
            ∑ y ∈ topLSet f k l st, if x ∉ insert y st.selected then (1 : ℝ) else 0 := by
          have heq : ∀ y ∈ topLSet f k l st,
              (if x ∉ insert y st.selected then (1 : ℝ) else 0) = if y ≠ x then 1 else 0 := by
            intro y _
            simp only [mem_insert, hx, or_false, ne_eq, eq_comm (a := x)]
          rw [sum_congr rfl heq]
          by_cases hxM : x ∈ topLSet f k l st
          · have hsplit :
                ∑ y ∈ topLSet f k l st, (if y ≠ x then (1 : ℝ) else 0) =
                  ((topLSet f k l st).erase x).card := by
              rw [← sum_filter]
              have hfilt : (topLSet f k l st).filter (fun y ↦ y ≠ x) =
                  (topLSet f k l st).erase x := by
                ext y
                simp only [mem_filter, mem_erase, ne_eq, and_comm]
              rw [hfilt, sum_const, nsmul_eq_mul, mul_one]
            rw [hsplit, card_erase_of_mem hxM, topLSet_card]
            have h1le : 1 ≤ l := hl
            rw [Nat.cast_sub h1le, Nat.cast_one]
          · have hsplit :
                ∑ y ∈ topLSet f k l st, (if y ≠ x then (1 : ℝ) else 0) = (l : ℝ) := by
              have hall : ∀ y ∈ topLSet f k l st, (if y ≠ x then (1 : ℝ) else 0) = 1 := by
                intro y hy
                have hne : y ≠ x := fun h ↦ hxM (h ▸ hy)
                simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
              rw [sum_congr rfl hall, sum_const, topLSet_card, nsmul_eq_mul, mul_one]
            rw [hsplit]
            linarith
        calc
          1 - 1 / (l : ℝ) = (1 / (l : ℝ)) * ((l : ℝ) - 1) := by field_simp
          _ ≤ (1 / (l : ℝ)) *
              ∑ y ∈ topLSet f k l st, if x ∉ insert y st.selected then (1 : ℝ) else 0 :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    calc
      (1 - 1 / (l : ℝ)) ^ (t + 1) = (1 - 1 / (l : ℝ)) * (1 - 1 / (l : ℝ)) ^ t := by
        rw [pow_succ']
      _ ≤ (1 - 1 / (l : ℝ)) * notMemProb (samplingGreedyRounds f k l hl t) x :=
        mul_le_mul_of_nonneg_left ih h1_nonneg
      _ ≤ notMemProb (samplingGreedyRounds f k l hl (t + 1)) x := hstep

/-- After `t` rounds of `Sampling-Greedy`, every item `x ∈ Ω ⊕ Fin l` lies in `T_i^{(t)}`
with probability at most `1 - (1 - 1 / l)^t` (`main.tex:304`). -/
theorem memSubSolProb_rounds_le [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    {f : ι → Finset Ω → ℝ} (hf : ∀ i, TauCeti.IsSubmodular (f i))
    (k l : ℕ) (hl : 0 < l) (t : ℕ) (i : ι) (x : Ω ⊕ Fin l) :
    memSubSolProb (samplingGreedyRounds f k l hl t) i x ≤ 1 - (1 - 1 / (l : ℝ)) ^ t := by
  have hsum : memSubSolProb (samplingGreedyRounds f k l hl t) i x +
      notMemProb (samplingGreedyRounds f k l hl t) x ≤ 1 := by
    simp only [memSubSolProb, notMemProb, ← pmfExpect_add]
    calc
      pmfExpect (samplingGreedyRounds f k l hl t)
          (fun st ↦ (if x ∈ st.subSols i then (1 : ℝ) else 0) +
            (if x ∉ st.selected then (1 : ℝ) else 0))
          ≤ pmfExpect (samplingGreedyRounds f k l hl t) (fun _ ↦ 1) := by
        refine pmfExpect_mono_of_support fun st hst ↦ ?_
        have hsub :=
          (isValidState_of_mem_support_rounds hf k l hl t st hst).subSols_subset_selected i
        by_cases hmem : x ∈ st.subSols i
        · have hxS : x ∈ st.selected := hsub hmem
          simp only [hmem, ↓reduceIte, hxS, not_true_eq_false, add_zero, le_refl]
        · simp only [hmem, ↓reduceIte, zero_add]
          split_ifs <;> norm_num
      _ = 1 := pmfExpect_const _ 1
  have hge := notMemProb_rounds_ge f k l hl x t
  linarith

end Invariants

end Papers.arxiv_2309_05183
