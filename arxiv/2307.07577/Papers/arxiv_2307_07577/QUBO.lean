module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krish Matta, Xiaoyuan Liu, Ilya Safro,
   "Decomposition Based Refinement for the Network Interdiction Problem", arXiv:2307.07577,
   https://arxiv.org/abs/2307.07577. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2307_07577.Formulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full and Subproblem QUBO Formulations for SPNI

This module formalizes the QUBO penalty formulations from Section 3 (`main.tex:110-139`) of Matta,
Liu, and Safro (`arXiv:2307.07577`): the full-network QUBO (`main.tex:112-122`), the Karimi–Ronagh
binary encoding of bounded integer variables (`main.tex:110, 122`), the continuous quadratic-penalty
non-exactness note, and the connected-partition subproblem QUBO formulation (Eq. `(3)`, `eq:form`,
`main.tex:124-139`).

## Main definitions

* `Papers.arxiv_2307_07577.QUBOAssignment`, `IsInQUBOBounds`, `quboPenaltySum`,
  `quboObjective`: full SPNI QUBO objective and box constraints (`main.tex:112-121`).
* `Papers.arxiv_2307_07577.karimiWeight`, `karimiDecode`: bounded-integer binary decomposition
  covering `[0, U]` with `Nat.log 2 (U + 1) + 1` binary variables (`main.tex:110, 122`).
* `Papers.arxiv_2307_07577.subBudget`, `recombineSolution`, `SubproblemAssignment`,
  `IsInSubproblemBounds`, `subproblemPenaltySum`, `subproblemQUBOObjective`: subproblem QUBO
  formulation over `N_p ⊆ N` with target `t' ∈ N_p` and fixed external shortest-path constants
  `Γ_i` (`eq:form`, `main.tex:124-138`).

## Main results

* `Papers.arxiv_2307_07577.qubo_max_eq_spniOptimum`: over integer variables (`K = ℤ`), for any
  penalty `P > |N| max_{k'}(c_{k'} + d_{k'})`, the QUBO maximum over `IsInQUBOBounds` equals
  `spniOptimum` exactly, and every maximizer yields an optimal SPNI interdiction set.
* `Papers.arxiv_2307_07577.karimiDecode_le` and
  `Papers.arxiv_2307_07577.exists_karimiDecode_eq`: soundness and surjectivity of the bounded
  integer binary encoding on `[0, U]`.
* `Papers.arxiv_2307_07577.continuous_qubo_penalty_not_exact`: over continuous reals (`K = ℝ`),
  no finite penalty `P > 0` makes the quadratic penalty exact.
* `Papers.arxiv_2307_07577.recombineSolution_feasible` and `recombineSolution_outside_iff`:
  subproblem solutions recombine into budget-feasible global solutions preserving external arcs
  (`main.tex:127, 154`).
* `Papers.arxiv_2307_07577.subproblem_eq_full_qubo_of_univ`: when `N_p = Finset.univ` and
  `t' = P.sink`, Eq. `(3)` reduces identically to the full QUBO.
* `Papers.arxiv_2307_07577.subproblem_qubo_exact_penalty`: over `ℤ` with `P > M`, any maximizer
  of Eq. `(3)` has zero penalty, recombines into a feasible global solution, and improves or
  matches `Γ_{t'}`.
-/

public section

namespace Papers.arxiv_2307_07577

open TauCeti

universe u v w

/-! ### Full-Network QUBO Formulation (`main.tex:112-122`) -/

section FullQUBO

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- Variable assignment `(x, π, m, n)` for the full-network SPNI QUBO formulation
(`main.tex:112-120`). -/
@[ext]
structure QUBOAssignment {V : Type u} (Q : V → V → Type v) (K : Type w) where
  /-- Interdicted arc subset `x ∈ {0, 1}^{|A|}`. -/
  interdict : InterdictionSet Q
  /-- Node potential variables `π_i`. -/
  potential : V → K
  /-- Per-arc inequality slack variables `m_k`. -/
  arcSlack : Assignment Q K
  /-- Budget inequality slack variable `n`. -/
  budgetSlack : K

/-- Box constraints for the full-network QUBO (`main.tex:116-119`):
`π_i ∈ [0, M]`, `m_k ∈ [0, M + d_k]`, and `n ∈ [0, r_0]`, where `M = |N| max_{k'}(c_{k'} + d_{k'})`.
-/
def IsInQUBOBounds [Fintype V] [∀ u v, Fintype (Q u v)] [Semiring K] [LinearOrder K]
    (P : SPNIInstance Q K) (q : QUBOAssignment Q K) : Prop :=
  (∀ i : V, 0 ≤ q.potential i ∧ q.potential i ≤ maxPotentialBound P) ∧
  (∀ (i j : V) (e : Q i j),
    0 ≤ q.arcSlack e ∧ q.arcSlack e ≤ maxPotentialBound P + P.interdictLength e) ∧
  (0 ≤ q.budgetSlack ∧ q.budgetSlack ≤ (P.budget : K))

/-- Squared constraint violation sum in the full-network QUBO (`main.tex:114-115`):
`∑_{k=(i,j) ∈ A} (c_k - (m_k + π_j - π_i - d_k x_k))^2 + π_s^2 + (r_0 - (n + ∑ x_k))^2`. -/
def quboPenaltySum [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq (Arc Q)]
    [CommRing K] [LE K] (P : SPNIInstance Q K) (q : QUBOAssignment Q K) : K :=
  (∑ a : Arc Q,
      (P.arcLength a.2.2 -
        (q.arcSlack a.2.2 + q.potential a.2.1 - q.potential a.1 -
          if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2) +
    (q.potential P.source) ^ 2 +
    ((P.budget : K) - (q.budgetSlack + (q.interdict.card : K))) ^ 2

/-- Full-network QUBO objective (`main.tex:114-115`):
`π_t - P * quboPenaltySum`. -/
def quboObjective [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq (Arc Q)]
    [CommRing K] [LE K] (P : SPNIInstance Q K) (penalty : K) (q : QUBOAssignment Q K) : K :=
  q.potential P.sink - penalty * quboPenaltySum P q

/-- The quadratic penalty sum is always nonnegative. -/
theorem quboPenaltySum_nonneg [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq (Arc Q)]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : SPNIInstance Q K) (q : QUBOAssignment Q K) :
    0 ≤ quboPenaltySum P q := by
  unfold quboPenaltySum
  have h1 : 0 ≤ ∑ a : Arc Q,
      (P.arcLength a.2.2 -
        (q.arcSlack a.2.2 + q.potential a.2.1 - q.potential a.1 -
          if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact add_nonneg (add_nonneg h1 (sq_nonneg _)) (sq_nonneg _)

/-- Zero penalty implies exact satisfaction of every dual constraint, `π_s = 0`, and budget
feasibility (`|A'| ≤ r_0`). -/
theorem feasible_of_quboPenaltySum_eq_zero [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq (Arc Q)] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : SPNIInstance Q K} {q : QUBOAssignment Q K}
    (hb : IsInQUBOBounds P q) (hzero : quboPenaltySum P q = 0) :
    IsFeasibleInterdiction P q.interdict ∧ IsBoundedDualFeasible P q.interdict q.potential := by
  unfold quboPenaltySum at hzero
  have hsum_nonneg : 0 ≤ ∑ a : Arc Q,
      (P.arcLength a.2.2 -
        (q.arcSlack a.2.2 + q.potential a.2.1 - q.potential a.1 -
          if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpair : (∑ a : Arc Q,
      (P.arcLength a.2.2 -
        (q.arcSlack a.2.2 + q.potential a.2.1 - q.potential a.1 -
          if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2) +
      (q.potential P.source) ^ 2 = 0 ∧
      ((P.budget : K) - (q.budgetSlack + (q.interdict.card : K))) ^ 2 = 0 :=
    (add_eq_zero_iff_of_nonneg (add_nonneg hsum_nonneg (sq_nonneg _)) (sq_nonneg _)).1 hzero
  have hpair2 : (∑ a : Arc Q,
      (P.arcLength a.2.2 -
        (q.arcSlack a.2.2 + q.potential a.2.1 - q.potential a.1 -
          if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2) = 0 ∧
      (q.potential P.source) ^ 2 = 0 :=
    (add_eq_zero_iff_of_nonneg hsum_nonneg (sq_nonneg _)).1 hpair.1
  have hsrc : q.potential P.source = 0 := sq_eq_zero_iff.1 hpair2.2
  have hbud_eq : (P.budget : K) = q.budgetSlack + (q.interdict.card : K) :=
    sub_eq_zero.1 (sq_eq_zero_iff.1 hpair.2)
  have hbud : IsFeasibleInterdiction P q.interdict := by
    rw [isFeasibleInterdiction_iff]
    have hle : (q.interdict.card : K) ≤ (P.budget : K) := by
      rw [hbud_eq]
      exact le_add_of_nonneg_left hb.2.2.1
    exact Nat.cast_le.1 hle
  have harcs : ∀ (i j : V) (e : Q i j),
      q.potential j - q.potential i ≤ effectiveWeight P q.interdict e := by
    intro i j e
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hpair2.1
      ⟨i, j, e⟩ (Finset.mem_univ _)
    have heq : P.arcLength e =
        q.arcSlack e + q.potential j - q.potential i -
          if (⟨i, j, e⟩ : Arc Q) ∈ q.interdict then P.interdictLength e else 0 :=
      sub_eq_zero.1 (sq_eq_zero_iff.1 hall)
    have hslack0 : 0 ≤ q.arcSlack e := (hb.2.1 i j e).1
    by_cases hmem : (⟨i, j, e⟩ : Arc Q) ∈ q.interdict
    · rw [effectiveWeight_apply_of_mem hmem]
      simp only [hmem, ↓reduceIte] at heq
      linarith
    · rw [effectiveWeight_apply_of_notMem hmem]
      simp only [hmem, ↓reduceIte] at heq
      linarith
  exact ⟨hbud, isBoundedDualFeasible_iff.2 ⟨isDualFeasible_iff.2 ⟨hsrc, harcs⟩, hb.1⟩⟩

/-- Any optimal interdiction set `A'` with finite `CALC-LENGTH(P, A') = val` embeds into
`IsInQUBOBounds P` with zero penalty and QUBO objective equal to `val`. -/
theorem exists_zero_penalty_qubo_eq_calcLength [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq V] [DecidableEq (Arc Q)] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : SPNIInstance Q K) {A' : InterdictionSet Q} (hA' : IsFeasibleInterdiction P A')
    {val : K} (hval : calcLength P A' = (val : WithTop K)) (penalty : K) :
    ∃ q : QUBOAssignment Q K,
      IsInQUBOBounds P q ∧
      quboPenaltySum P q = 0 ∧
      quboObjective P penalty q = val := by
  obtain ⟨π, hπ, hsink, hslack⟩ := exists_boundedDual_eq_calcLength P A' hval
  let q : QUBOAssignment Q K :=
    { interdict := A'
      potential := π
      arcSlack := fun i j e ↦ effectiveWeight P A' e - (π j - π i)
      budgetSlack := (P.budget : K) - (A'.card : K) }
  have hbud_le : (A'.card : K) ≤ (P.budget : K) :=
    Nat.cast_le.2 (isFeasibleInterdiction_iff.1 hA')
  have hbounds : IsInQUBOBounds P q := by
    refine ⟨hπ.mem_bounds, hslack, ?_, ?_⟩
    · exact sub_nonneg.2 hbud_le
    · exact sub_le_self (P.budget : K) (Nat.cast_nonneg A'.card)
  have hzero : quboPenaltySum P q = 0 := by
    unfold quboPenaltySum
    have hsum0 : (∑ a : Arc Q,
        (P.arcLength a.2.2 -
          (q.arcSlack a.2.2 + q.potential a.2.1 - q.potential a.1 -
            if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      change (P.arcLength a.2.2 -
        ((effectiveWeight P A' a.2.2 - (π a.2.1 - π a.1)) + π a.2.1 - π a.1 -
          if a ∈ A' then P.interdictLength a.2.2 else 0)) ^ 2 = 0
      by_cases ha : a ∈ A'
      · rw [effectiveWeight_apply_of_mem ha]
        simp only [ha, ↓reduceIte]
        ring
      · rw [effectiveWeight_apply_of_notMem ha]
        simp only [ha, ↓reduceIte]
        ring
    have hsrc0 : (q.potential P.source) ^ 2 = 0 := by
      change (π P.source) ^ 2 = 0
      rw [hπ.toDualFeasible.source_eq]
      ring
    have hbud0 : ((P.budget : K) - (q.budgetSlack + (q.interdict.card : K))) ^ 2 = 0 := by
      change ((P.budget : K) - (((P.budget : K) - (A'.card : K)) + (A'.card : K))) ^ 2 = 0
      ring
    rw [hsum0, hsrc0, hbud0]
    ring
  refine ⟨q, hbounds, hzero, ?_⟩
  unfold quboObjective
  rw [hzero, mul_zero, sub_zero]
  exact hsink

/-- **Exact Penalty Theorem for Integer QUBO (`main.tex:112-122`)**: over integer variables
(`K = ℤ`), whenever the penalty weight satisfies `|N| max_{k'}(c_{k'} + d_{k'}) < penalty`:
1. Every infeasible assignment in `IsInQUBOBounds` has strictly negative QUBO objective.
2. The maximum of `quboObjective P penalty` over `IsInQUBOBounds P` equals `spniOptimum P`.
3. Every maximizer `q` in `IsInQUBOBounds P` has zero penalty, is budget- and dual-feasible, and
   its interdiction set `q.interdict` attains `spniOptimum P`. -/
theorem qubo_max_eq_spniOptimum [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] (P : SPNIInstance Q ℤ) {opt : ℤ}
    (hopt : spniOptimum P = (opt : WithTop ℤ)) {penalty : ℤ}
    (hpen : maxPotentialBound P < penalty) :
    (∀ q : QUBOAssignment Q ℤ, IsInQUBOBounds P q → quboPenaltySum P q ≠ 0 →
      quboObjective P penalty q < 0) ∧
    IsGreatest {val : ℤ | ∃ q : QUBOAssignment Q ℤ,
      IsInQUBOBounds P q ∧ quboObjective P penalty q = val} opt ∧
    (∀ q : QUBOAssignment Q ℤ, IsInQUBOBounds P q → quboObjective P penalty q = opt →
      quboPenaltySum P q = 0 ∧ IsFeasibleInterdiction P q.interdict ∧
      IsBoundedDualFeasible P q.interdict q.potential ∧
      calcLength P q.interdict = (opt : WithTop ℤ)) := by
  have hopt_nonneg : 0 ≤ opt := by
    have h0 := (calcLength_nonneg P ∅).trans
      (calcLength_le_spniOptimum (isFeasibleInterdiction_empty P))
    rw [hopt] at h0
    exact WithTop.coe_le_coe.1 h0
  have hinfeas : ∀ q : QUBOAssignment Q ℤ, IsInQUBOBounds P q → quboPenaltySum P q ≠ 0 →
      quboObjective P penalty q < 0 := by
    intro q hb hne
    have hpos : 1 ≤ quboPenaltySum P q := by
      have hge0 := quboPenaltySum_nonneg P q
      omega
    have hpen_pos : 0 < penalty := (maxPotentialBound_nonneg P).trans_lt hpen
    have hmul : penalty ≤ penalty * quboPenaltySum P q := by
      nlinarith
    have hsink_le : q.potential P.sink ≤ maxPotentialBound P := (hb.1 P.sink).2
    unfold quboObjective
    linarith
  have hle_opt : ∀ q : QUBOAssignment Q ℤ, IsInQUBOBounds P q →
      quboObjective P penalty q ≤ opt := by
    intro q hb
    by_cases hzero : quboPenaltySum P q = 0
    · obtain ⟨hfeas, hdual⟩ := feasible_of_quboPenaltySum_eq_zero hb hzero
      have hobj : quboObjective P penalty q = q.potential P.sink := by
        unfold quboObjective
        rw [hzero, mul_zero, sub_zero]
      rw [hobj]
      have h1 := dual_sink_le_calcLength hdual.toDualFeasible
      have h2 := calcLength_le_spniOptimum hfeas
      rw [hopt] at h2
      exact WithTop.coe_le_coe.1 (h1.trans h2)
    · exact (hinfeas q hb hzero).le.trans hopt_nonneg
  refine ⟨hinfeas, ?_, ?_⟩
  · constructor
    · obtain ⟨Aopt, hAopt, hlen⟩ := exists_feasible_calcLength_eq_spniOptimum P
      rw [hopt] at hlen
      obtain ⟨q, hb, _, hobj⟩ := exists_zero_penalty_qubo_eq_calcLength P hAopt hlen penalty
      exact ⟨q, hb, hobj⟩
    · rintro _ ⟨q, hb, rfl⟩
      exact hle_opt q hb
  · intro q hb hobj
    have hzero : quboPenaltySum P q = 0 := by
      by_contra hne
      have hlt := hinfeas q hb hne
      linarith
    obtain ⟨hfeas, hdual⟩ := feasible_of_quboPenaltySum_eq_zero hb hzero
    have hsink : q.potential P.sink = opt := by
      unfold quboObjective at hobj
      rw [hzero, mul_zero, sub_zero] at hobj
      exact hobj
    have hcalc : calcLength P q.interdict = (opt : WithTop ℤ) := by
      apply le_antisymm
      · exact hopt ▸ calcLength_le_spniOptimum hfeas
      · rw [← hsink]
        exact dual_sink_le_calcLength hdual.toDualFeasible
    exact ⟨hzero, hfeas, hdual, hcalc⟩

end FullQUBO

/-! ### Bounded-Integer Binary Decomposition (`Karimi_2019`, `main.tex:110, 122`) -/

section KarimiBinaryEncoding

/-- Bit weights for the Karimi–Ronagh bounded-integer binary encoding of `[0, U]`:
the first `k = Nat.log 2 (U + 1)` bits have weights `2^0, ..., 2^(k-1)`, and the final bit has
weight `U - (2^k - 1)`. -/
def karimiWeight (U : ℕ) (i : Fin (Nat.log 2 (U + 1) + 1)) : ℕ :=
  if i.val < Nat.log 2 (U + 1) then 2 ^ i.val else U - (2 ^ Nat.log 2 (U + 1) - 1)

/-- Decode a binary vector `b : Fin (Nat.log 2 (U + 1) + 1) → Bool` into a bounded integer in
`[0, U]`. -/
def karimiDecode (U : ℕ) (b : Fin (Nat.log 2 (U + 1) + 1) → Bool) : ℕ :=
  ∑ i : Fin (Nat.log 2 (U + 1) + 1), if b i then karimiWeight U i else 0

/-- Sum of `2^i` over `i < k` equals `2^k - 1`. -/
private theorem sum_pow_two_fin (k : ℕ) :
    ∑ i : Fin k, 2 ^ i.val = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

/-- Standard binary expansion of any natural number `m < 2^k` in `k` bits. -/
private theorem sum_testBit_pow_two (k : ℕ) :
    ∀ m : ℕ, m < 2 ^ k → (∑ i : Fin k, if m.testBit i.val then 2 ^ i.val else 0) = m := by
  induction k with
  | zero =>
    intro m hm
    simp at hm ⊢
    omega
  | succ k ih =>
    intro m hm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hrem : m % 2 ^ k < 2 ^ k := Nat.mod_lt m (by positivity)
    have hlow : (∑ i : Fin k, if m.testBit i.val then 2 ^ i.val else 0) = m % 2 ^ k := by
      have hcongr : ∀ i : Fin k, m.testBit i.val = (m % 2 ^ k).testBit i.val := by
        intro i
        rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
      simp_rw [hcongr]
      exact ih (m % 2 ^ k) hrem
    rw [hlow]
    have hdiv : m / 2 ^ k = 0 ∨ m / 2 ^ k = 1 := by
      have hlt2 : m / 2 ^ k < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [Nat.pow_succ, mul_comm] using hm
      cases hd : m / 2 ^ k with
      | zero => exact Or.inl rfl
      | succ n =>
        cases n with
        | zero => exact Or.inr rfl
        | succ _ =>
          rw [hd] at hlt2
          omega
    have hbit : m.testBit k = decide (m / 2 ^ k = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases hdiv with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hbit]
    have hdivmod := Nat.div_add_mod m (2 ^ k)
    rcases hdiv with h0 | h1
    · rw [h0] at hdivmod ⊢
      simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    · rw [h1] at hdivmod ⊢
      simp only [decide_true, ↓reduceIte]
      omega

/-- **Soundness of Bounded-Integer Binary Encoding (`main.tex:110, 122`)**: every binary vector
decodes to an integer in `[0, U]`. -/
theorem karimiDecode_le (U : ℕ) (b : Fin (Nat.log 2 (U + 1) + 1) → Bool) :
    karimiDecode U b ≤ U := by
  let k := Nat.log 2 (U + 1)
  have hpow_le : 2 ^ k ≤ U + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero U)
  have h1 : karimiDecode U b ≤ ∑ i : Fin (k + 1), karimiWeight U i := by
    unfold karimiDecode
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hb : b i <;> simp [hb]
  have hsum : ∑ i : Fin (k + 1), karimiWeight U i = U := by
    rw [Fin.sum_univ_castSucc]
    have hleft : (∑ i : Fin k, karimiWeight U i.castSucc) = 2 ^ k - 1 := by
      have hcongr : ∀ i : Fin k, karimiWeight U i.castSucc = 2 ^ i.val := by
        intro i
        simp [karimiWeight, k, i.isLt]
      simp_rw [hcongr]
      exact sum_pow_two_fin k
    have hlast : karimiWeight U (Fin.last k) = U - (2 ^ k - 1) := by
      unfold karimiWeight
      simp [k]
    rw [hleft, hlast]
    omega
  exact h1.trans hsum.le

/-- **Completeness of Bounded-Integer Binary Encoding (`main.tex:110, 122`)**: every integer
`z ∈ [0, U]` is represented by some binary vector of length `Nat.log 2 (U + 1) + 1`. -/
theorem exists_karimiDecode_eq {U z : ℕ} (hz : z ≤ U) :
    ∃ b : Fin (Nat.log 2 (U + 1) + 1) → Bool, karimiDecode U b = z := by
  let k := Nat.log 2 (U + 1)
  have hpow_le : 2 ^ k ≤ U + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero U)
  have hpow_gt : U + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (U + 1)
  by_cases hsmall : z < 2 ^ k
  · let b : Fin (k + 1) → Bool := fun i ↦ if i.val < k then z.testBit i.val else false
    refine ⟨b, ?_⟩
    unfold karimiDecode
    rw [Fin.sum_univ_castSucc]
    have hlast : (if b (Fin.last k) then karimiWeight U (Fin.last k) else 0) = 0 := by
      simp [b]
    rw [hlast, add_zero]
    have hcongr : ∀ i : Fin k,
        (if b i.castSucc then karimiWeight U i.castSucc else 0) =
          if z.testBit i.val then 2 ^ i.val else 0 := by
      intro i
      have hbi : b i.castSucc = z.testBit i.val := by simp [b, i.isLt]
      have hwi : karimiWeight U i.castSucc = 2 ^ i.val := by
        simp [karimiWeight, k, i.isLt]
      rw [hbi, hwi]
    simp_rw [hcongr]
    exact sum_testBit_pow_two k z hsmall
  · let rem := U - (2 ^ k - 1)
    have hrem_le : rem ≤ z := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    let m := z - rem
    have hm_lt : m < 2 ^ k := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    let b : Fin (k + 1) → Bool := fun i ↦ if i.val < k then m.testBit i.val else true
    refine ⟨b, ?_⟩
    unfold karimiDecode
    rw [Fin.sum_univ_castSucc]
    have hlast : (if b (Fin.last k) then karimiWeight U (Fin.last k) else 0) = rem := by
      simp [b, karimiWeight, rem, k]
    rw [hlast]
    have hcongr : ∀ i : Fin k,
        (if b i.castSucc then karimiWeight U i.castSucc else 0) =
          if m.testBit i.val then 2 ^ i.val else 0 := by
      intro i
      have hbi : b i.castSucc = m.testBit i.val := by simp [b, i.isLt]
      have hwi : karimiWeight U i.castSucc = 2 ^ i.val := by
        simp [karimiWeight, k, i.isLt]
      rw [hbi, hwi]
    simp_rw [hcongr]
    rw [sum_testBit_pow_two k m hm_lt]
    omega

end KarimiBinaryEncoding

/-! ### Formalization Note: Continuous Quadratic Penalty Non-Exactness -/

section ContinuousPenaltyNote

/-- A 2-node single-arc graph `0 → 1` used to demonstrate non-exactness of quadratic penalties
over continuous real variables. -/
inductive Edge2Arc : Fin 2 → Fin 2 → Type
  | e01 : Edge2Arc 0 1
deriving DecidableEq

/-- `Fintype` instance on `Edge2Arc`. -/
instance instFintypeEdge2Arc : ∀ u v : Fin 2, Fintype (Edge2Arc u v)
  | 0, 1 => ⟨{Edge2Arc.e01}, fun | .e01 => Finset.mem_singleton_self _⟩
  | 0, 0 | 1, 0 | 1, 1 => ⟨∅, fun e ↦ nomatch e⟩

/-- The 2-node unit-weight SPNI instance over `ℝ` (`c = 1`, `d = 0`, `s = 0`, `t = 1`,
`budget = 0`). -/
def edge2RealInstance : SPNIInstance Edge2Arc ℝ where
  arcLength := fun _ _ _ ↦ 1
  interdictLength := fun _ _ _ ↦ 0
  arcLength_nonneg := fun _ _ _ ↦ zero_le_one
  interdictLength_nonneg := fun _ _ _ ↦ le_rfl
  source := 0
  sink := 1
  budget := 0

/-- **Non-Exactness of Continuous Quadratic Penalties (`main.tex:112-122`)**: over continuous real
variables `π_i, m_k, n ∈ ℝ`, for every finite penalty `penalty > 0`, there exists an infeasible
bounded assignment strictly beating the true SPNI optimum `1` (by an `O(1/penalty)` perturbation).
This confirms that the integer/binary discretization of `π, m, n` (`main.tex:122`) is required for
exact penalty equivalence. -/
theorem continuous_qubo_penalty_not_exact :
    spniOptimum edge2RealInstance = (1 : WithTop ℝ) ∧
    ∀ penalty : ℝ, 0 < penalty →
      ∃ q : QUBOAssignment Edge2Arc ℝ,
        IsInQUBOBounds edge2RealInstance q ∧
        ¬ IsDualFeasible edge2RealInstance q.interdict q.potential ∧
        1 < quboObjective edge2RealInstance penalty q := by
  have hmaxArc : maxArcBound edge2RealInstance = 1 := by
    apply le_antisymm
    · rw [maxArcBound_le_iff]
      refine ⟨zero_le_one, fun u v e ↦ ?_⟩
      cases e
      simp [edge2RealInstance]
    · have h := add_le_maxArcBound edge2RealInstance Edge2Arc.e01
      simpa [edge2RealInstance] using h
  have hmaxPot : maxPotentialBound edge2RealInstance = 2 := by
    have h := maxArcBound_add_pred_eq_maxPotentialBound edge2RealInstance
    rw [hmaxArc, Fintype.card_fin] at h
    norm_num at h
    linarith
  constructor
  · have hcalc : calcLength edge2RealInstance ∅ = (1 : WithTop ℝ) := by
      let w : ArrowWalk Edge2Arc edge2RealInstance.source edge2RealInstance.sink :=
        (ArrowWalk.nil (0 : Fin 2)).cons Edge2Arc.e01
      apply le_antisymm
      · have hle := calcLength_le_walkLength edge2RealInstance ∅ w
        simpa [w, edge2RealInstance] using hle
      · have hπ : IsDualFeasible edge2RealInstance ∅ (fun i : Fin 2 ↦ (i : ℝ)) := by
          rw [isDualFeasible_iff]
          refine ⟨by simp [edge2RealInstance], fun i j e ↦ ?_⟩
          rw [effectiveWeight_empty]
          cases e
          simp [edge2RealInstance]
        have hle := dual_sink_le_calcLength hπ
        simpa [edge2RealInstance] using hle
    apply le_antisymm
    · rw [spniOptimum_le_iff]
      intro A' hA'
      have hA0 : A' = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (isFeasibleInterdiction_iff.1 hA'))
      rw [hA0, hcalc]
    · rw [← hcalc]
      exact calcLength_le_spniOptimum (isFeasibleInterdiction_empty edge2RealInstance)
  · intro penalty hpen
    let ε : ℝ := min (1 / (2 * penalty)) 1
    have hε_pos : 0 < ε := lt_min (by positivity) zero_lt_one
    have hε_le1 : ε ≤ 1 := min_le_right _ _
    have hε_le_pen : ε ≤ 1 / (2 * penalty) := min_le_left _ _
    let q : QUBOAssignment Edge2Arc ℝ :=
      { interdict := ∅
        potential := fun i ↦ if i = 0 then 0 else 1 + ε
        arcSlack := fun _ _ _ ↦ 0
        budgetSlack := 0 }
    refine ⟨q, ?_, ?_, ?_⟩
    · refine ⟨fun i ↦ ?_, fun i j e ↦ ?_, by simp [q], by simp [q, edge2RealInstance]⟩
      · fin_cases i
        · simp [q, hmaxPot]
        · have hne : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
          simp only [q, hne, ↓reduceIte, hmaxPot]
          constructor <;> linarith
      · cases e
        change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ maxPotentialBound edge2RealInstance + 0
        rw [hmaxPot]
        norm_num
    · intro hdual
      have h01 := hdual.arc_le Edge2Arc.e01
      rw [effectiveWeight_empty] at h01
      simp only [q, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, edge2RealInstance] at h01
      linarith
    · have hpenSum : quboPenaltySum edge2RealInstance q = ε ^ 2 := by
        unfold quboPenaltySum
        have huniv : (Finset.univ : Finset (Arc Edge2Arc)) = {⟨0, 1, Edge2Arc.e01⟩} := by
          ext ⟨u, v, e⟩
          cases e
          simp
        rw [huniv, Finset.sum_singleton]
        simp [q, edge2RealInstance]
      unfold quboObjective
      rw [hpenSum]
      have hmul : penalty * ε ≤ 1 / 2 := by
        have h2 : 2 * penalty * ε ≤ 1 := by
          have hne : 2 * penalty ≠ 0 := by positivity
          calc
            2 * penalty * ε ≤ 2 * penalty * (1 / (2 * penalty)) :=
              mul_le_mul_of_nonneg_left hε_le_pen (by positivity)
            _ = 1 := mul_one_div_cancel hne
        linarith
      have hquad : penalty * ε ^ 2 ≤ ε / 2 := by
        have : penalty * ε * ε ≤ (1 / 2) * ε :=
          mul_le_mul_of_nonneg_right hmul hε_pos.le
        nlinarith
      change (if (1 : Fin 2) = 0 then (0 : ℝ) else 1 + ε) - penalty * ε ^ 2 > 1
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      linarith

end ContinuousPenaltyNote

/-! ### Subproblem QUBO Formulation (`eq:form`, `main.tex:124-139`) -/

section SubproblemQUBO

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- Remaining interdiction budget available within partition `N_p`: `r_0 - |A' \ A_p|`
(`main.tex:127, 133`). -/
def subBudget [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    [Zero K] [LE K] (P : SPNIInstance Q K) (A' : InterdictionSet Q) (N_p : Finset V) : ℕ :=
  P.budget - (A' \ associatedArcs Q N_p).card

/-- Recombine a subproblem interdiction set `X_p ⊆ A_p` with the external part of the working
solution `A'`: `A'' = (A' \ A_p) ∪ (X_p ∩ A_p)` (`main.tex:154`). -/
def recombineSolution [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    (A' : InterdictionSet Q) (N_p : Finset V) (X_p : InterdictionSet Q) :
    InterdictionSet Q :=
  (A' \ associatedArcs Q N_p) ∪ (X_p ∩ associatedArcs Q N_p)

/-- Arcs outside `A_p` keep their exact membership from `A'` after recombination (`main.tex:154`).
-/
theorem recombineSolution_outside_iff [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] {A' X_p : InterdictionSet Q} {N_p : Finset V} {a : Arc Q}
    (ha : a ∉ associatedArcs Q N_p) :
    a ∈ recombineSolution A' N_p X_p ↔ a ∈ A' := by
  simp [recombineSolution, ha]

/-- Arcs inside `A_p` take their membership from `X_p` after recombination. -/
theorem recombineSolution_inside_iff [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] {A' X_p : InterdictionSet Q} {N_p : Finset V} {a : Arc Q}
    (ha : a ∈ associatedArcs Q N_p) :
    a ∈ recombineSolution A' N_p X_p ↔ a ∈ X_p := by
  simp [recombineSolution, ha]

/-- Recombining any subproblem-feasible `X_p ⊆ A_p` (`|X_p| ≤ r_0 - |A' \ A_p|`) with a globally
feasible `A'` yields a globally feasible solution `A''` (`|A''| ≤ r_0`, `main.tex:127`). -/
theorem recombineSolution_feasible [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [Zero K] [LE K] {P : SPNIInstance Q K}
    {A' X_p : InterdictionSet Q} {N_p : Finset V}
    (hA' : IsFeasibleInterdiction P A') (hXp : X_p.card ≤ subBudget P A' N_p) :
    IsFeasibleInterdiction P (recombineSolution A' N_p X_p) := by
  rw [isFeasibleInterdiction_iff] at hA' ⊢
  have hdisj : Disjoint (A' \ associatedArcs Q N_p) (X_p ∩ associatedArcs Q N_p) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).2
  have hcard : (recombineSolution A' N_p X_p).card =
      (A' \ associatedArcs Q N_p).card + (X_p ∩ associatedArcs Q N_p).card :=
    Finset.card_union_of_disjoint hdisj
  have hle1 : (A' \ associatedArcs Q N_p).card ≤ P.budget :=
    (Finset.card_le_card Finset.sdiff_subset).trans hA'
  have hle2 : (X_p ∩ associatedArcs Q N_p).card ≤ P.budget - (A' \ associatedArcs Q N_p).card :=
    (Finset.card_le_card Finset.inter_subset_left).trans hXp
  omega

/-- Variable assignment for the subproblem QUBO (`eq:form`, `main.tex:129-138`) over partition
`N_p`. -/
@[ext]
structure SubproblemAssignment {V : Type u} (Q : V → V → Type v) (K : Type w) where
  /-- Interdicted arcs within `A_p`. -/
  interdict : InterdictionSet Q
  /-- Node potentials `π_i` (active for `i ∈ N_p`). -/
  potential : V → K
  /-- Per-arc slack variables `m_k` (active for `k ∈ A_p`). -/
  arcSlack : Assignment Q K
  /-- Subproblem budget slack `n`. -/
  budgetSlack : K

/-- Convert a `SubproblemAssignment` into a full `QUBOAssignment` (used when `N_p = univ`). -/
@[expose, simps]
def SubproblemAssignment.toQUBO (q : SubproblemAssignment Q K) : QUBOAssignment Q K where
  interdict := q.interdict
  potential := q.potential
  arcSlack := q.arcSlack
  budgetSlack := q.budgetSlack

/-- Convert a full `QUBOAssignment` into a `SubproblemAssignment`. -/
@[expose, simps]
def QUBOAssignment.toSubproblem (q : QUBOAssignment Q K) : SubproblemAssignment Q K where
  interdict := q.interdict
  potential := q.potential
  arcSlack := q.arcSlack
  budgetSlack := q.budgetSlack

/-- Round-trip identity `q.toSubproblem.toQUBO = q`. -/
@[simp]
theorem QUBOAssignment.toSubproblem_toQUBO (q : QUBOAssignment Q K) :
    q.toSubproblem.toQUBO = q := by
  rfl

/-- Box and support constraints for the subproblem QUBO (`eq:form`, `main.tex:134-136`). -/
def IsInSubproblemBounds [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [Semiring K] [LinearOrder K]
    (P : SPNIInstance Q K) (N_p : Finset V) (q : SubproblemAssignment Q K) : Prop :=
  q.interdict ⊆ associatedArcs Q N_p ∧
  (∀ i ∈ N_p, 0 ≤ q.potential i ∧ q.potential i ≤ maxPotentialBound P) ∧
  (∀ a ∈ associatedArcs Q N_p,
    0 ≤ q.arcSlack a.2.2 ∧ q.arcSlack a.2.2 ≤ maxPotentialBound P + P.interdictLength a.2.2) ∧
  (0 ≤ q.budgetSlack ∧ q.budgetSlack ≤ (P.budget : K))

/-- On `N_p = Finset.univ`, `IsInSubproblemBounds` coincides with `IsInQUBOBounds` on `q.toQUBO`. -/
theorem isInSubproblemBounds_univ_iff [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [Semiring K] [LinearOrder K]
    {P : SPNIInstance Q K} {q : SubproblemAssignment Q K} :
    IsInSubproblemBounds P Finset.univ q ↔ IsInQUBOBounds P q.toQUBO := by
  unfold IsInSubproblemBounds IsInQUBOBounds
  simp only [associatedArcs_univ, Finset.subset_univ, Finset.mem_univ, forall_true_left, true_and,
    SubproblemAssignment.toQUBO_potential, SubproblemAssignment.toQUBO_arcSlack,
    SubproblemAssignment.toQUBO_budgetSlack]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i j e ↦ h2 ⟨i, j, e⟩, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun a ↦ h2 a.1 a.2.1 a.2.2, h3⟩⟩

/-- Squared constraint violation sum in the subproblem QUBO (`eq:form`, `main.tex:131-133`):
internal arcs `A_{p,1}`, boundary incoming arcs `A_{p,2}` with fixed external distances `Γ_i`,
source potential penalty `π_s^2` (when `s ∈ N_p`), and remaining-budget penalty
`((r_0 - |A' \ A_p|) - (n + ∑_{k ∈ A_p} x_k))^2`. -/
def subproblemPenaltySum [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    [CommRing K] [LE K] (P : SPNIInstance Q K) (A' : InterdictionSet Q) (N_p : Finset V)
    (Γ : V → K) (q : SubproblemAssignment Q K) : K :=
  (∑ a ∈ internalArcs Q N_p,
      (P.arcLength a.2.2 -
        (q.arcSlack a.2.2 + q.potential a.2.1 - q.potential a.1 -
          if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2) +
    (∑ a ∈ boundaryArcs Q N_p,
      (P.arcLength a.2.2 -
        (q.arcSlack a.2.2 + q.potential a.2.1 - Γ a.1 -
          if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2) +
    (if P.source ∈ N_p then (q.potential P.source) ^ 2 else 0) +
    ((subBudget P A' N_p : K) - (q.budgetSlack + (q.interdict.card : K))) ^ 2

/-- Subproblem QUBO objective (`eq:form`, `main.tex:129-138`):
`π_{t'} - P * subproblemPenaltySum`. -/
def subproblemQUBOObjective [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [CommRing K] [LE K] (P : SPNIInstance Q K) (A' : InterdictionSet Q)
    (N_p : Finset V) (t' : V) (Γ : V → K) (penalty : K) (q : SubproblemAssignment Q K) : K :=
  q.potential t' - penalty * subproblemPenaltySum P A' N_p Γ q

/-- The subproblem penalty sum is always nonnegative. -/
theorem subproblemPenaltySum_nonneg [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) (N_p : Finset V)
    (Γ : V → K) (q : SubproblemAssignment Q K) :
    0 ≤ subproblemPenaltySum P A' N_p Γ q := by
  unfold subproblemPenaltySum
  have h1 : 0 ≤ ∑ a ∈ internalArcs Q N_p,
      (P.arcLength a.2.2 -
        (q.arcSlack a.2.2 + q.potential a.2.1 - q.potential a.1 -
          if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ a ∈ boundaryArcs Q N_p,
      (P.arcLength a.2.2 -
        (q.arcSlack a.2.2 + q.potential a.2.1 - Γ a.1 -
          if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ if P.source ∈ N_p then (q.potential P.source) ^ 2 else 0 := by
    by_cases hs : P.source ∈ N_p
    · simp only [hs, ↓reduceIte]
      exact sq_nonneg _
    · simp [hs]
  exact add_nonneg (add_nonneg (add_nonneg h1 h2) h3) (sq_nonneg _)

/-- **Reduction to Full QUBO when `N_p = univ` and `t' = t`**: Eq. `(3)` coincides identically
with the full-network QUBO (`main.tex:112-121`) when the partition covers the entire graph. -/
theorem subproblem_eq_full_qubo_of_univ [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [CommRing K] [LE K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) (Γ : V → K) (penalty : K)
    (q : SubproblemAssignment Q K) :
    subproblemQUBOObjective P A' Finset.univ P.sink Γ penalty q =
      quboObjective P penalty q.toQUBO := by
  unfold subproblemQUBOObjective subproblemPenaltySum quboObjective quboPenaltySum
  have hbud : subBudget P A' Finset.univ = P.budget := by
    unfold subBudget
    have hsdiff : A' \ associatedArcs Q (Finset.univ : Finset V) = ∅ := by
      ext a
      simp
    rw [hsdiff, Finset.card_empty, Nat.sub_zero]
  rw [internalArcs_univ, boundaryArcs_univ, Finset.sum_empty, add_zero, hbud]
  simp only [Finset.mem_univ, ↓reduceIte, SubproblemAssignment.toQUBO]
  rfl

/-- Zero subproblem penalty implies subproblem budget feasibility, global feasibility after
recombination, source constraint (when `s ∈ N_p`), and all `A_{p,1}` / `A_{p,2}` dual constraints.
-/
theorem subproblem_feasible_of_penalty_eq_zero [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} (hA' : IsFeasibleInterdiction P A')
    {N_p : Finset V} {Γ : V → K} {q : SubproblemAssignment Q K}
    (hb : IsInSubproblemBounds P N_p q)
    (hzero : subproblemPenaltySum P A' N_p Γ q = 0) :
    q.interdict.card ≤ subBudget P A' N_p ∧
    IsFeasibleInterdiction P (recombineSolution A' N_p q.interdict) ∧
    (P.source ∈ N_p → q.potential P.source = 0) ∧
    (∀ a ∈ internalArcs Q N_p,
      q.potential a.2.1 - q.potential a.1 ≤
        effectiveWeight P (recombineSolution A' N_p q.interdict) a.2.2) ∧
    (∀ a ∈ boundaryArcs Q N_p,
      q.potential a.2.1 - Γ a.1 ≤
        effectiveWeight P (recombineSolution A' N_p q.interdict) a.2.2) := by
  unfold subproblemPenaltySum at hzero
  have h1_nn : 0 ≤ ∑ a ∈ internalArcs Q N_p,
      (P.arcLength a.2.2 -
        (q.arcSlack a.2.2 + q.potential a.2.1 - q.potential a.1 -
          if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2_nn : 0 ≤ ∑ a ∈ boundaryArcs Q N_p,
      (P.arcLength a.2.2 -
        (q.arcSlack a.2.2 + q.potential a.2.1 - Γ a.1 -
          if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3_nn : 0 ≤ if P.source ∈ N_p then (q.potential P.source) ^ 2 else 0 := by
    by_cases hs : P.source ∈ N_p
    · simp only [hs, ↓reduceIte]
      exact sq_nonneg _
    · simp [hs]
  have hp1 := (add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg h1_nn h2_nn) h3_nn)
    (sq_nonneg _)).1 hzero
  have hp2 := (add_eq_zero_iff_of_nonneg (add_nonneg h1_nn h2_nn) h3_nn).1 hp1.1
  have hp3 := (add_eq_zero_iff_of_nonneg h1_nn h2_nn).1 hp2.1
  have hbud_le : q.interdict.card ≤ subBudget P A' N_p := by
    have heq : (subBudget P A' N_p : K) = q.budgetSlack + (q.interdict.card : K) :=
      sub_eq_zero.1 (sq_eq_zero_iff.1 hp1.2)
    have hle : (q.interdict.card : K) ≤ (subBudget P A' N_p : K) := by
      rw [heq]
      exact le_add_of_nonneg_left hb.2.2.2.1
    exact Nat.cast_le.1 hle
  refine ⟨hbud_le, recombineSolution_feasible hA' hbud_le, ?_, ?_, ?_⟩
  · intro hs
    have hsq := hp2.2
    simp only [hs, ↓reduceIte] at hsq
    exact sq_eq_zero_iff.1 hsq
  · intro a ha
    have ha_ap : a ∈ associatedArcs Q N_p := by
      rw [associatedArcs_eq_union]
      exact Finset.mem_union_left _ ha
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hp3.1 a ha
    have heq := sub_eq_zero.1 (sq_eq_zero_iff.1 hall)
    have hslack0 : 0 ≤ q.arcSlack a.2.2 := (hb.2.2.1 a ha_ap).1
    have hmem_iff : a ∈ recombineSolution A' N_p q.interdict ↔ a ∈ q.interdict :=
      recombineSolution_inside_iff ha_ap
    by_cases hmem : a ∈ q.interdict
    · rw [effectiveWeight_apply_of_mem (hmem_iff.2 hmem)]
      simp only [hmem, ↓reduceIte] at heq
      linarith
    · rw [effectiveWeight_apply_of_notMem (mt hmem_iff.1 hmem)]
      simp only [hmem, ↓reduceIte] at heq
      linarith
  · intro a ha
    have ha_ap : a ∈ associatedArcs Q N_p := by
      rw [associatedArcs_eq_union]
      exact Finset.mem_union_right _ ha
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hp3.2 a ha
    have heq := sub_eq_zero.1 (sq_eq_zero_iff.1 hall)
    have hslack0 : 0 ≤ q.arcSlack a.2.2 := (hb.2.2.1 a ha_ap).1
    have hmem_iff : a ∈ recombineSolution A' N_p q.interdict ↔ a ∈ q.interdict :=
      recombineSolution_inside_iff ha_ap
    by_cases hmem : a ∈ q.interdict
    · rw [effectiveWeight_apply_of_mem (hmem_iff.2 hmem)]
      simp only [hmem, ↓reduceIte] at heq
      linarith
    · rw [effectiveWeight_apply_of_notMem (mt hmem_iff.1 hmem)]
      simp only [hmem, ↓reduceIte] at heq
      linarith

/-- **Current-Solution Feasibility in Eq. `(3)`**: given any globally feasible `A'` and any
potential `Γ` satisfying bounded dual feasibility and slack bounds under `A'` (such as the clamped
shortest-path potential from `exists_boundedDual_eq_calcLength`), restricting `A'` to `A_p` yields
a zero-penalty feasible solution to Eq. `(3)` achieving objective `Γ t'`. -/
theorem currentSolution_subproblem_zero_penalty [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq V] [DecidableEq (Arc Q)] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : SPNIInstance Q K) {A' : InterdictionSet Q} (hA' : IsFeasibleInterdiction P A')
    (N_p : Finset V) (t' : V) {Γ : V → K}
    (hΓ : IsBoundedDualFeasible P A' Γ)
    (hslack : ∀ (i j : V) (e : Q i j),
      0 ≤ effectiveWeight P A' e - (Γ j - Γ i) ∧
      effectiveWeight P A' e - (Γ j - Γ i) ≤ maxPotentialBound P + P.interdictLength e)
    (penalty : K) :
    ∃ q : SubproblemAssignment Q K,
      IsInSubproblemBounds P N_p q ∧
      subproblemPenaltySum P A' N_p Γ q = 0 ∧
      subproblemQUBOObjective P A' N_p t' Γ penalty q = Γ t' := by
  let X_p := A' ∩ associatedArcs Q N_p
  have hcard_split : (A' \ associatedArcs Q N_p).card + X_p.card = A'.card :=
    Finset.card_sdiff_add_card_inter A' (associatedArcs Q N_p)
  have hXp_le : X_p.card ≤ subBudget P A' N_p := by
    unfold subBudget
    have hA'_card : A'.card ≤ P.budget := isFeasibleInterdiction_iff.1 hA'
    omega
  let q : SubproblemAssignment Q K :=
    { interdict := X_p
      potential := Γ
      arcSlack := fun i j e ↦ effectiveWeight P A' e - (Γ j - Γ i)
      budgetSlack := (subBudget P A' N_p : K) - (X_p.card : K) }
  have hbounds : IsInSubproblemBounds P N_p q := by
    refine ⟨Finset.inter_subset_right, fun i _ ↦ hΓ.mem_bounds i,
      fun a _ ↦ hslack a.1 a.2.1 a.2.2, ?_, ?_⟩
    · exact sub_nonneg.2 (Nat.cast_le.2 hXp_le)
    · have hsub_le : (subBudget P A' N_p : K) ≤ (P.budget : K) :=
        Nat.cast_le.2 (Nat.sub_le _ _)
      exact (sub_le_self _ (Nat.cast_nonneg X_p.card)).trans hsub_le
  have hzero : subproblemPenaltySum P A' N_p Γ q = 0 := by
    unfold subproblemPenaltySum
    have h1 : (∑ a ∈ internalArcs Q N_p,
        (P.arcLength a.2.2 -
          (q.arcSlack a.2.2 + q.potential a.2.1 - q.potential a.1 -
            if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha_ap : a ∈ associatedArcs Q N_p := by
        rw [associatedArcs_eq_union]
        exact Finset.mem_union_left _ ha
      change (P.arcLength a.2.2 -
        ((effectiveWeight P A' a.2.2 - (Γ a.2.1 - Γ a.1)) + Γ a.2.1 - Γ a.1 -
          if a ∈ X_p then P.interdictLength a.2.2 else 0)) ^ 2 = 0
      have hmem : a ∈ X_p ↔ a ∈ A' := by
        simp [X_p, ha_ap]
      by_cases hA : a ∈ A'
      · rw [effectiveWeight_apply_of_mem hA]
        simp only [hmem.2 hA, ↓reduceIte]
        ring
      · rw [effectiveWeight_apply_of_notMem hA]
        simp only [mt hmem.1 hA, ↓reduceIte]
        ring
    have h2 : (∑ a ∈ boundaryArcs Q N_p,
        (P.arcLength a.2.2 -
          (q.arcSlack a.2.2 + q.potential a.2.1 - Γ a.1 -
            if a ∈ q.interdict then P.interdictLength a.2.2 else 0)) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha_ap : a ∈ associatedArcs Q N_p := by
        rw [associatedArcs_eq_union]
        exact Finset.mem_union_right _ ha
      change (P.arcLength a.2.2 -
        ((effectiveWeight P A' a.2.2 - (Γ a.2.1 - Γ a.1)) + Γ a.2.1 - Γ a.1 -
          if a ∈ X_p then P.interdictLength a.2.2 else 0)) ^ 2 = 0
      have hmem : a ∈ X_p ↔ a ∈ A' := by
        simp [X_p, ha_ap]
      by_cases hA : a ∈ A'
      · rw [effectiveWeight_apply_of_mem hA]
        simp only [hmem.2 hA, ↓reduceIte]
        ring
      · rw [effectiveWeight_apply_of_notMem hA]
        simp only [mt hmem.1 hA, ↓reduceIte]
        ring
    have h3 : (if P.source ∈ N_p then (q.potential P.source) ^ 2 else 0) = 0 := by
      by_cases hs : P.source ∈ N_p
      · change (if P.source ∈ N_p then (Γ P.source) ^ 2 else 0) = 0
        simp [hs, hΓ.toDualFeasible.source_eq]
      · simp [hs]
    have h4 : ((subBudget P A' N_p : K) - (q.budgetSlack + (q.interdict.card : K))) ^ 2 = 0 := by
      change ((subBudget P A' N_p : K) -
        (((subBudget P A' N_p : K) - (X_p.card : K)) + (X_p.card : K))) ^ 2 = 0
      ring
    rw [h1, h2, h3, h4]
    ring
  refine ⟨q, hbounds, hzero, ?_⟩
  unfold subproblemQUBOObjective
  rw [hzero, mul_zero, sub_zero]

/-- **Exact Penalty Theorem for Subproblem QUBO (`eq:form`, `main.tex:129-138`)**: over integer
variables (`K = ℤ`), whenever `maxPotentialBound P < penalty`, `t' ∈ N_p`, and `Γ` is a bounded
dual-feasible potential for `A'` (with slacks in bounds):
1. Every infeasible subproblem assignment has strictly negative objective (`< 0 ≤ Γ t'`).
2. Every maximizer `q*` of Eq. `(3)` over `IsInSubproblemBounds P N_p` has zero penalty,
   recombines into a globally budget-feasible interdiction set, and achieves `q*.potential t' ≥
   Γ t'`. -/
theorem subproblem_qubo_exact_penalty [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] (P : SPNIInstance Q ℤ) {A' : InterdictionSet Q}
    (hA' : IsFeasibleInterdiction P A') {N_p : Finset V} {t' : V} (ht' : t' ∈ N_p)
    {Γ : V → ℤ} (hΓ : IsBoundedDualFeasible P A' Γ)
    (hslack : ∀ (i j : V) (e : Q i j),
      0 ≤ effectiveWeight P A' e - (Γ j - Γ i) ∧
      effectiveWeight P A' e - (Γ j - Γ i) ≤ maxPotentialBound P + P.interdictLength e)
    {penalty : ℤ} (hpen : maxPotentialBound P < penalty)
    {qstar : SubproblemAssignment Q ℤ} (hb : IsInSubproblemBounds P N_p qstar)
    (hmax : ∀ q : SubproblemAssignment Q ℤ, IsInSubproblemBounds P N_p q →
      subproblemQUBOObjective P A' N_p t' Γ penalty q ≤
        subproblemQUBOObjective P A' N_p t' Γ penalty qstar) :
    subproblemPenaltySum P A' N_p Γ qstar = 0 ∧
    IsFeasibleInterdiction P (recombineSolution A' N_p qstar.interdict) ∧
    Γ t' ≤ qstar.potential t' := by
  obtain ⟨q0, hb0, _, hobj0⟩ :=
    currentSolution_subproblem_zero_penalty P hA' N_p t' hΓ hslack penalty
  have hge_base : Γ t' ≤ subproblemQUBOObjective P A' N_p t' Γ penalty qstar := by
    rw [← hobj0]
    exact hmax q0 hb0
  have hΓ_nn : 0 ≤ Γ t' := (hΓ.mem_bounds t').1
  have hzero : subproblemPenaltySum P A' N_p Γ qstar = 0 := by
    by_contra hne
    have hpos : 1 ≤ subproblemPenaltySum P A' N_p Γ qstar := by
      have h0 := subproblemPenaltySum_nonneg P A' N_p Γ qstar
      omega
    have hpen_pos : 0 < penalty := (maxPotentialBound_nonneg P).trans_lt hpen
    have hmul : penalty ≤ penalty * subproblemPenaltySum P A' N_p Γ qstar := by
      nlinarith
    have hpot_le : qstar.potential t' ≤ maxPotentialBound P := (hb.2.1 t' ht').2
    unfold subproblemQUBOObjective at hge_base
    linarith
  obtain ⟨_, hfeas, _, _, _⟩ := subproblem_feasible_of_penalty_eq_zero hA' hb hzero
  have hpot_ge : Γ t' ≤ qstar.potential t' := by
    unfold subproblemQUBOObjective at hge_base
    rw [hzero, mul_zero, sub_zero] at hge_base
    exact hge_base
  exact ⟨hzero, hfeas, hpot_ge⟩

end SubproblemQUBO

end Papers.arxiv_2307_07577
