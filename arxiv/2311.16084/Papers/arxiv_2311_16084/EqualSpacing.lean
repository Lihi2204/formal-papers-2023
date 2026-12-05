module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Nick Vogel, "Blind Number
   Sequencing", arXiv:2311.16084, https://arxiv.org/abs/2311.16084. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16084/README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2311_16084.BlindGame
public import TauCeti.Probability.Distributions.Multinomial.Basic

/-!
# Blind Number Sequencing: Equal-Spacing Strategy and Greedy Optimality

Formalizes the equal-spacing strategy (`α_{k,j} = j / k`), exact small-`n` equal-spacing win
probabilities (`p_0 = p_1 = 1`, `p_2 = 3 / 4`, `p_3 = 83 / 162`), partial states `PartialState n`
with multinomial `probCorrectSoFar` (`p̃(v_n)`), greedy optimality of equal spacing, and Table 1
from Sections 3–4 of Kuklinski and Vogel, *Blind Number Sequencing* (`arXiv:2311.16084`).

## Main declarations

- `equalSpacingCutoff`, `equalSpacingCutoffStrategy`, `equalSpacingStrategy`, `esWinProb`,
  `esWinProb_zero`, `esWinProb_one`, `esWinProb_two`, `esWinProb_three`.
- `PartialState`, `placedCount`, `remainingCount`, `placedPos`, `binBoundaries`, `binLengths`,
  `binSizes`, `remainingFits`, `probCorrectSoFar`, `probCorrectSoFar_eq_multinomial`.
- `probCorrectSoFar_insertEmpty`, `probCorrectSoFar_insertEmpty_succ_div`,
  `probCorrectSoFar_insertEmpty_lt_succ_iff`, `equalSpacing_maximizes_probCorrectSoFar_empty`,
  `equalSpacing_maximizes_probCorrectSoFar`.
- `table1State`, `table1_slot_strict_decreasing`, `table1_slot4_maximizes`.

## Source correspondence & errata

`main.tex` (Section 3, lines 65–73; Section 4, lines 84, 107–156).
No errata in this module.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat
open TauCeti.Probability (uniformMeasure uniformMeasure_apply multinomialWeight
  multinomialWeight_def multinomialWeight_toReal multinomialWeightReal
  multinomialWeightReal_def)

namespace Papers.arxiv_2311_16084

/-! ### Equal-Spacing Strategy and Exact Small-`n` Win Probabilities -/

/-- Equal-spacing cutoff nodes `α_{k+1,j} = j / (k + 1)` for `j : Fin (k + 2)`. -/
def equalSpacingCutoff (k : ℕ) (j : Fin (k + 2)) : ℝ := (j : ℝ) / ((k + 1 : ℕ) : ℝ)

theorem equalSpacingCutoff_def (k : ℕ) (j : Fin (k + 2)) :
    equalSpacingCutoff k j = (j : ℝ) / ((k + 1 : ℕ) : ℝ) := by rfl
@[simp] theorem equalSpacingCutoff_apply (k : ℕ) (j : Fin (k + 2)) :
    equalSpacingCutoff k j = (j : ℝ) / ((k + 1 : ℕ) : ℝ) := by rfl

/-- For every `k : ℕ`, `equalSpacingCutoff k` is a strict interval subdivision of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_equalSpacingCutoff (k : ℕ) :
    Order.IsStrictIntervalSubdivision (equalSpacingCutoff k) 0 1 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  refine ⟨fun _ _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hk, by simp, ?_⟩
  simp only [equalSpacingCutoff_def, Fin.val_last]; exact div_self hk.ne'

/-- The equal-spacing `CutoffStrategy`. -/
def equalSpacingCutoffStrategy : CutoffStrategy where
  cutoff := equalSpacingCutoff
  isSubdivision k := (isStrictIntervalSubdivision_equalSpacingCutoff k).isIntervalSubdivision

theorem equalSpacingCutoffStrategy_def :
    equalSpacingCutoffStrategy = ⟨equalSpacingCutoff, fun k ↦
      (isStrictIntervalSubdivision_equalSpacingCutoff k).isIntervalSubdivision⟩ := by rfl
@[simp] theorem equalSpacingCutoffStrategy_cutoff (k : ℕ) :
    equalSpacingCutoffStrategy.cutoff k = equalSpacingCutoff k := by rfl

/-- The equal-spacing `BlindStrategy` (`σ^{ES}`). -/
def equalSpacingStrategy : BlindStrategy := equalSpacingCutoffStrategy.toBlindStrategy

theorem equalSpacingStrategy_def :
    equalSpacingStrategy = equalSpacingCutoffStrategy.toBlindStrategy := by rfl

/-- Any `x ∈ Ioo 0 1` falls in `[s / (n + 1), (s + 1) / (n + 1))` for `s = σ^{ES}_n(x)`. -/
theorem equalSpacingStrategy_slot_bounds {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((equalSpacingStrategy.slot n x : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ x ∧
      x < (((equalSpacingStrategy.slot n x : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
  rw [equalSpacingStrategy_def, CutoffStrategy.toBlindStrategy_slot,
    equalSpacingCutoffStrategy_cutoff]
  set s := cutoffSlot n (equalSpacingCutoff n) x
  refine ⟨?_, ?_⟩
  · by_cases hs0 : (s : ℕ) = 0
    · simp [hs0, hx.1.le]
    · have hj : (⟨(s : ℕ) - 1, by omega⟩ : Fin (n + 1)) < s := by
        rw [Fin.lt_def]; dsimp only; omega
      have hle : equalSpacingCutoff n (⟨(s : ℕ) - 1, by omega⟩ : Fin (n + 1)).succ ≤ x := by
        rcases eq_or_lt_of_le (Fin.le_last s) with hs | hs
        · exact (cutoffSlot_eq_last_iff n (equalSpacingCutoff n) x).1 hs _ (hs ▸ hj)
        · exact ((cutoffSlot_eq_of_lt_iff n (equalSpacingCutoff n) x hs).1 rfl).2 _ hj
      simpa only [equalSpacingCutoff_def, Fin.val_succ,
        show (s : ℕ) - 1 + 1 = (s : ℕ) by omega] using hle
  · rcases eq_or_lt_of_le (Fin.le_last s) with hs | hs
    · have hsval : (s : ℕ) = n := by rw [hs, Fin.val_last]
      rw [hsval, show ((n : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) = 1 by
        push_cast; exact div_self (by positivity)]
      exact hx.2
    · simpa only [equalSpacingCutoff_def, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
        ((cutoffSlot_eq_of_lt_iff n (equalSpacingCutoff n) x hs).1 rfl).1

/-- On `(j / (n + 1), (j + 1) / (n + 1))`, `equalSpacingStrategy.slot n` equals `j`. -/
theorem equalSpacingStrategy_slot_eq_of_mem_Ioo {n : ℕ} {j : Fin (n + 1)} {x : ℝ}
    (hx : x ∈ Ioo ((j : ℝ) / ((n + 1 : ℕ) : ℝ)) (((j : ℝ) + 1) / ((n + 1 : ℕ) : ℝ))) :
    equalSpacingStrategy.slot n x = j := by
  rw [equalSpacingStrategy_def, CutoffStrategy.toBlindStrategy_slot,
    equalSpacingCutoffStrategy_cutoff]
  exact cutoffSlot_eq_of_mem_Ioo
    (isStrictIntervalSubdivision_equalSpacingCutoff n).isIntervalSubdivision.monotone
    (by simpa only [equalSpacingCutoff_apply, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one] using hx)

/-- The win probability `p_n^{ES}` of the `n`-number game under `equalSpacingStrategy`. -/
def esWinProb (n : ℕ) : ℝ := winProb n equalSpacingStrategy

theorem esWinProb_def (n : ℕ) : esWinProb n = winProb n equalSpacingStrategy := by rfl
@[simp] theorem esWinProb_zero : esWinProb 0 = 1 := by rw [esWinProb_def, winProb_zero]
@[simp] theorem esWinProb_one : esWinProb 1 = 1 := by rw [esWinProb_def, winProb_one]

/-- Exact win probability for `n = 2` under the equal-spacing strategy: `p_2^{ES} = 3 / 4`. -/
theorem esWinProb_two : esWinProb 2 = 3 / 4 := by
  have hi0 (a b : ℝ) : ∫ x in a..b, (1 - x) = (b - a) - (b ^ 2 - a ^ 2) / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable a b),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_id]
  rw [esWinProb_def, equalSpacingStrategy_def, winProb_cutoff_eq_sum 1 equalSpacingCutoffStrategy,
    Fin.sum_univ_two]
  simp only [equalSpacingCutoffStrategy_cutoff, equalSpacingCutoff_apply, Fin.val_castSucc,
    Fin.val_succ, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_div,
    Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
    one_mul, mul_one, ← equalSpacingStrategy_def, ← esWinProb_def, esWinProb_zero, esWinProb_one]
  norm_num [hi0, integral_id]

/-- Exact win probability for `n = 3` under the equal-spacing strategy: `p_3^{ES} = 83 / 162`. -/
theorem esWinProb_three : esWinProb 3 = 83 / 162 := by
  have hi0 (a b : ℝ) :
      ∫ x in a..b, (1 - x) ^ 2 = (b - a) - 2 * ((b ^ 2 - a ^ 2) / 2) + (b ^ 3 - a ^ 3) / 3 := by
    simp_rw [sub_sq, one_pow, mul_one]
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * x).intervalIntegrable a b)
        ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable a b),
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x).intervalIntegrable a b),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const_mul,
      integral_id, integral_pow 2]; norm_num
  have hi1 (a b : ℝ) : ∫ x in a..b, x * (1 - x) = (b ^ 2 - a ^ 2) / 2 - (b ^ 3 - a ^ 3) / 3 := by
    simp_rw [mul_sub, mul_one, ← sq]
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable a b)
        ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable a b),
      integral_id, integral_pow 2]; norm_num
  rw [esWinProb_def, equalSpacingStrategy_def, winProb_cutoff_eq_sum 2 equalSpacingCutoffStrategy,
    Fin.sum_univ_three]
  simp only [equalSpacingCutoffStrategy_cutoff, equalSpacingCutoff_apply, Fin.val_castSucc,
    Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_div, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
    ← equalSpacingStrategy_def, ← esWinProb_def, esWinProb_zero, esWinProb_one, esWinProb_two]
  norm_num [Nat.choose, hi0, hi1, integral_pow]

/-! ### Partial Sequence States and Multinomial Correctness-So-Far Probability -/

/-- A sequence in progress `v_n ∈ ([0, 1] ∪ ∅)^n` with strictly increasing entries in `(0, 1)`. -/
@[ext] structure PartialState (n : ℕ) where
  /-- Slot values (`none` for empty slots, `some x` for placed numbers). -/
  entries : Fin n → Option ℝ
  /-- Every placed value lies in `(0, 1)`. -/
  entries_mem_Ioo : ∀ {i : Fin n} {x : ℝ}, entries i = some x → x ∈ Ioo (0 : ℝ) 1
  /-- Placed values strictly increase with slot index. -/
  entries_strictMono :
    ∀ {i j : Fin n} {x y : ℝ}, i < j → entries i = some x → entries j = some y → x < y

/-- The fully empty sequence state of length `n`. -/
def emptyPartialState (n : ℕ) : PartialState n where
  entries _ := none
  entries_mem_Ioo h := by cases h
  entries_strictMono _ h _ := by cases h

@[simp] theorem emptyPartialState_entries (n : ℕ) (i : Fin n) :
    (emptyPartialState n).entries i = none := by rfl

/-- The finset of occupied slot indices of a partial state `v`. -/
def placedSet {n : ℕ} (v : PartialState n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (v.entries i).isSome

theorem mem_placedSet_iff {n : ℕ} (v : PartialState n) (i : Fin n) :
    i ∈ placedSet v ↔ (v.entries i).isSome := by simp [placedSet]

/-- Number of already-placed entries in `v`. -/
def placedCount {n : ℕ} (v : PartialState n) : ℕ := (placedSet v).card

theorem placedCount_le {n : ℕ} (v : PartialState n) : placedCount v ≤ n := by
  simpa only [placedCount, Fintype.card_fin] using Finset.card_le_univ (placedSet v)

/-- Number of remaining empty slots in `v`. -/
def remainingCount {n : ℕ} (v : PartialState n) : ℕ := n - placedCount v

theorem remainingCount_def {n : ℕ} (v : PartialState n) :
    remainingCount v = n - placedCount v := by rfl
@[simp] theorem placedCount_empty (n : ℕ) : placedCount (emptyPartialState n) = 0 := by
  simp [placedCount, placedSet]
@[simp] theorem remainingCount_empty (n : ℕ) : remainingCount (emptyPartialState n) = n := by
  simp [remainingCount_def]

/-- Strictly monotone enumeration of the occupied slots of `v`. -/
def placedPos {n : ℕ} (v : PartialState n) : Fin (placedCount v) ↪o Fin n :=
  (placedSet v).orderEmbOfFin rfl

theorem placedPos_mem {n : ℕ} (v : PartialState n) (t : Fin (placedCount v)) :
    placedPos v t ∈ placedSet v := Finset.orderEmbOfFin_mem (placedSet v) rfl t
theorem range_placedPos {n : ℕ} (v : PartialState n) :
    Set.range (placedPos v) = (placedSet v : Set (Fin n)) :=
  Finset.range_orderEmbOfFin (placedSet v) rfl

private lemma placedPos_eq_of_mem_strictMono {n m : ℕ} {v : PartialState n}
    (hcard : placedCount v = m) {f : Fin m → Fin n} (hf_mem : ∀ u, f u ∈ placedSet v)
    (hf_mono : StrictMono f) (t : Fin (placedCount v)) : placedPos v t = f (t.cast hcard) := by
  have heq := Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
  have hcast : ⇑(placedPos v) =
      fun a : Fin (placedCount v) ↦ ((placedSet v).orderEmbOfFin hcard) (a.cast hcard) :=
    (Finset.orderEmbOfFin_unique (rfl : (placedSet v).card = _)
      (fun u ↦ Finset.orderEmbOfFin_mem _ hcard (u.cast hcard))
      (fun _ _ hu ↦ ((placedSet v).orderEmbOfFin hcard).strictMono
        (Fin.cast_strictMono hcard hu))).symm
  rw [congrFun hcast t]; exact congrFun heq.symm (t.cast hcard)

/-- The value stored at the `t`-th occupied slot of `v`. -/
def placedVal {n : ℕ} (v : PartialState n) (t : Fin (placedCount v)) : ℝ :=
  (v.entries (placedPos v t)).getD 0

theorem entries_placedPos {n : ℕ} (v : PartialState n) (t : Fin (placedCount v)) :
    v.entries (placedPos v t) = some (placedVal v t) := by
  have hs := (mem_placedSet_iff v _).1 (placedPos_mem v t)
  cases h : v.entries (placedPos v t) <;> simp_all [placedVal]

theorem placedVal_mem_Ioo {n : ℕ} (v : PartialState n) (t : Fin (placedCount v)) :
    placedVal v t ∈ Ioo (0 : ℝ) 1 := v.entries_mem_Ioo (entries_placedPos v t)

theorem placedVal_strictMono {n : ℕ} (v : PartialState n) : StrictMono (placedVal v) :=
  fun _ _ hij ↦ v.entries_strictMono ((placedPos v).strictMono hij)
    (entries_placedPos v _) (entries_placedPos v _)

/-- Boundary nodes `0 = bd 0 < bd 1 < ... < bd (placedCount v + 1) = 1` partitioning `(0, 1)`. -/
def binBoundaries {n : ℕ} (v : PartialState n) : Fin (placedCount v + 2) → ℝ :=
  Fin.cons 0 (Fin.snoc (placedVal v) 1)

@[simp] theorem binBoundaries_zero {n : ℕ} (v : PartialState n) : binBoundaries v 0 = 0 := by
  simp [binBoundaries]
@[simp] theorem binBoundaries_last {n : ℕ} (v : PartialState n) :
    binBoundaries v (Fin.last (placedCount v + 1)) = 1 := by simp [binBoundaries]
@[simp] theorem binBoundaries_castSucc_succ {n : ℕ} (v : PartialState n) (t : Fin (placedCount v)) :
    binBoundaries v t.castSucc.succ = placedVal v t := by
  rw [binBoundaries, Fin.cons_succ, Fin.snoc_castSucc]

theorem binBoundaries_succ_castSucc {n : ℕ} (v : PartialState n) (t : Fin (placedCount v)) :
    binBoundaries v t.succ.castSucc = placedVal v t := by
  rw [Fin.castSucc_succ, binBoundaries_castSucc_succ]

/-- The bin boundary nodes of `v` form a strict interval subdivision of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_binBoundaries {n : ℕ} (v : PartialState n) :
    Order.IsStrictIntervalSubdivision (binBoundaries v) 0 1 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun j ↦ ?_, binBoundaries_zero v, binBoundaries_last v⟩
  cases j using Fin.cases with
  | zero =>
    change binBoundaries v 0 < binBoundaries v (0 : Fin (placedCount v + 1)).succ
    rw [binBoundaries_zero, binBoundaries, Fin.cons_succ]
    by_cases h0 : placedCount v = 0
    · rw [show (0 : Fin (placedCount v + 1)) = Fin.last _ from Fin.ext (by simp [h0]),
        Fin.snoc_last]; exact zero_lt_one
    · let t0 : Fin (placedCount v) := ⟨0, Nat.pos_of_ne_zero h0⟩
      rw [show (0 : Fin (placedCount v + 1)) = t0.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
      exact (placedVal_mem_Ioo v t0).1
  | succ t =>
    rw [binBoundaries_succ_castSucc, binBoundaries, Fin.cons_succ]
    rcases Fin.eq_castSucc_or_eq_last t.succ with ⟨u, hu⟩ | hu
    · rw [hu, Fin.snoc_castSucc]; exact placedVal_strictMono v (Fin.lt_def.2 (by
        have := congrArg Fin.val hu; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega))
    · rw [hu, Fin.snoc_last]; exact (placedVal_mem_Ioo v t).2

/-- Subinterval lengths `(p_0, ..., p_k)` as a probability vector in `StdSimplex NNReal`. -/
def binLengths {n : ℕ} (v : PartialState n) : StdSimplex NNReal (Fin (placedCount v + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    NNReal.mk (binBoundaries v i.succ - binBoundaries v i.castSucc)
      (sub_nonneg.mpr ((isStrictIntervalSubdivision_binBoundaries v).apply_castSucc_lt_succ i).le)
  nonneg _ := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one, Finsupp.coe_equivFunOnFinite_symm, NNReal.coe_mk]
    change ∑ i : Fin (placedCount v + 1),
      (id (binBoundaries v i.succ) - id (binBoundaries v i.castSucc)) = 1
    rw [Order.sum_sub_apply_of_endpoints id (binBoundaries_zero v) (binBoundaries_last v)]; simp

@[simp] theorem binLengths_apply {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1)) :
    ((binLengths v).weights i : ℝ) = binBoundaries v i.succ - binBoundaries v i.castSucc := by rfl

theorem binLengths_pos {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1)) :
    (0 : ℝ) < ((binLengths v).weights i : ℝ) := by
  rw [binLengths_apply]
  exact sub_pos.mpr ((isStrictIntervalSubdivision_binBoundaries v).apply_castSucc_lt_succ i)

/-- Lower slot index (inclusive) in `Fin n` for the `i`-th empty bin of `v`. -/
def binLoIdx {n : ℕ} (v : PartialState n) : Fin (placedCount v + 1) → ℕ :=
  Fin.cons 0 fun t ↦ (placedPos v t : ℕ) + 1

/-- Upper slot index (exclusive) in `Fin n` for the `i`-th empty bin of `v`. -/
def binHiIdx {n : ℕ} (v : PartialState n) : Fin (placedCount v + 1) → ℕ :=
  Fin.snoc (fun t ↦ (placedPos v t : ℕ)) n

@[simp] theorem binLoIdx_zero {n : ℕ} (v : PartialState n) : binLoIdx v 0 = 0 := by simp [binLoIdx]
@[simp] theorem binLoIdx_succ {n : ℕ} (v : PartialState n) (t : Fin (placedCount v)) :
    binLoIdx v t.succ = (placedPos v t : ℕ) + 1 := by simp [binLoIdx]
@[simp] theorem binHiIdx_castSucc {n : ℕ} (v : PartialState n) (t : Fin (placedCount v)) :
    binHiIdx v t.castSucc = (placedPos v t : ℕ) := by simp [binHiIdx]
@[simp] theorem binHiIdx_last {n : ℕ} (v : PartialState n) :
    binHiIdx v (Fin.last (placedCount v)) = n := by simp [binHiIdx]

theorem binLoIdx_le_binHiIdx {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1)) :
    binLoIdx v i ≤ binHiIdx v i := by
  cases i using Fin.cases with
  | zero => rw [binLoIdx_zero]; exact Nat.zero_le _
  | succ t =>
    rw [binLoIdx_succ]
    rcases Fin.eq_castSucc_or_eq_last t.succ with ⟨u, hu⟩ | hu
    · rw [hu, binHiIdx_castSucc]; exact (placedPos v).strictMono (Fin.lt_def.2 (by
        have := congrArg Fin.val hu; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega))
    · rw [hu, binHiIdx_last]; exact (placedPos v t).isLt

theorem binHiIdx_le_n {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1)) :
    binHiIdx v i ≤ n := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨t, rfl⟩ | rfl
  · rw [binHiIdx_castSucc]; exact (placedPos v t).isLt.le
  · rw [binHiIdx_last]

theorem binHiIdx_lt_binLoIdx_of_lt {n : ℕ} (v : PartialState n)
    {i j : Fin (placedCount v + 1)} (hij : i < j) : binHiIdx v i < binLoIdx v j := by
  obtain ⟨_, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hij)
  obtain ⟨_, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hij)
  rw [binHiIdx_castSucc, binLoIdx_succ]
  exact Nat.lt_succ_of_le ((placedPos v).monotone (Fin.castSucc_lt_succ_iff.1 hij))

/-- Number of empty slots in the `i`-th bin of `v`. -/
def binSizes {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1)) : ℕ :=
  binHiIdx v i - binLoIdx v i

theorem binSizes_def {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1)) :
    binSizes v i = binHiIdx v i - binLoIdx v i := by rfl

/-- The bin sizes of `v` sum to `remainingCount v = n - placedCount v`. -/
theorem sum_binSizes {n : ℕ} (v : PartialState n) :
    ∑ i : Fin (placedCount v + 1), binSizes v i = remainingCount v := by
  have hz : ∑ i : Fin (placedCount v + 1), (binSizes v i : ℤ) =
      (∑ i, (binHiIdx v i : ℤ)) - ∑ i, (binLoIdx v i : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [binSizes_def, Int.ofNat_sub (binLoIdx_le_binHiIdx v i)]
  have hhi : ∑ i : Fin (placedCount v + 1), (binHiIdx v i : ℤ) =
      (∑ t : Fin (placedCount v), ((placedPos v t : ℕ) : ℤ)) + n := by
    rw [Fin.sum_univ_castSucc]; simp
  have hlo : ∑ i : Fin (placedCount v + 1), (binLoIdx v i : ℤ) =
      ∑ t : Fin (placedCount v), (((placedPos v t : ℕ) : ℤ) + 1) := by
    rw [Fin.sum_univ_succ]; simp
  rw [hhi, hlo, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hz
  have hrem : (remainingCount v : ℤ) = (n : ℤ) - (placedCount v : ℤ) :=
    Int.ofNat_sub (placedCount_le v)
  exact_mod_cast (by omega : ∑ i : Fin (placedCount v + 1), (binSizes v i : ℤ) =
    (remainingCount v : ℤ))

/-- Slot `k : Fin n` lies inside the `i`-th empty bin of `v`. -/
def InBin {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1)) (k : Fin n) : Prop :=
  binLoIdx v i ≤ (k : ℕ) ∧ (k : ℕ) < binHiIdx v i

theorem inBin_iff {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1)) (k : Fin n) :
    InBin v i k ↔ binLoIdx v i ≤ (k : ℕ) ∧ (k : ℕ) < binHiIdx v i := Iff.rfl

theorem entries_eq_none_of_inBin {n : ℕ} (v : PartialState n)
    {i : Fin (placedCount v + 1)} {k : Fin n} (hik : InBin v i k) : v.entries k = none := by
  by_contra hne
  have hkmem : k ∈ (placedSet v : Set (Fin n)) := by
    rw [Finset.mem_coe, mem_placedSet_iff]; cases h : v.entries k <;> simp_all
  obtain ⟨t, ht⟩ := (range_placedPos v ▸ hkmem : k ∈ Set.range (placedPos v))
  rcases Fin.lt_or_ge t.castSucc i with hti | hti
  · obtain ⟨u, hu⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hti)
    have hle := (placedPos v).monotone (Fin.castSucc_lt_succ_iff.1 (hu ▸ hti))
    have hlo := hik.1; rw [← hu, binLoIdx_succ] at hlo
    have := congrArg Fin.val ht; omega
  · obtain ⟨u, hu⟩ := Fin.eq_castSucc_of_ne_last
      (Fin.ne_last_of_lt (lt_of_le_of_lt hti t.castSucc_lt_last))
    have hle := (placedPos v).monotone (Fin.castSucc_le_castSucc_iff.1 (hu ▸ hti))
    have hhi := hik.2; rw [← hu, binHiIdx_castSucc] at hhi
    have := congrArg Fin.val ht; omega

/-- The canonical bin index assigned to slot `k : Fin n` (count of occupied slots `< k`). -/
def slotBin {n : ℕ} (v : PartialState n) (k : Fin n) : Fin (placedCount v + 1) :=
  ⟨((Finset.univ : Finset (Fin (placedCount v))).filter fun t ↦ placedPos v t < k).card,
    Nat.lt_succ_of_le (by
      simpa using (Finset.univ : Finset (Fin (placedCount v))).card_filter_le _)⟩

theorem placedPos_lt_iff_lt_slotBin {n : ℕ} (v : PartialState n) {k : Fin n}
    (t : Fin (placedCount v)) : placedPos v t < k ↔ (t : ℕ) < (slotBin v k : ℕ) := by
  set S := (Finset.univ : Finset (Fin (placedCount v))).filter fun u ↦ placedPos v u < k
  change _ ↔ (t : ℕ) < S.card
  constructor
  · intro ht
    have hsub : Finset.Iic t ⊆ S := fun u hu ↦ Finset.mem_filter.2 ⟨Finset.mem_univ u,
      lt_of_le_of_lt ((placedPos v).monotone (Finset.mem_Iic.1 hu)) ht⟩
    have := (Finset.card_le_card hsub).trans_eq' (Fin.card_Iic t); omega
  · intro ht; by_contra hnt
    have hsub : S ⊆ Finset.Iio t := fun u hu ↦ Finset.mem_Iio.2 <| by
      by_contra htu
      exact hnt (lt_of_le_of_lt ((placedPos v).monotone (not_lt.1 htu)) (Finset.mem_filter.1 hu).2)
    have := (Finset.card_le_card hsub).trans (Fin.card_Iio t).le; omega

theorem inBin_slotBin_of_none {n : ℕ} (v : PartialState n) {k : Fin n}
    (hk : v.entries k = none) : InBin v (slotBin v k) k := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne (slotBin v k) 0 with hs0 | hs0
    · simp [hs0]
    · obtain ⟨t, ht⟩ := Fin.exists_succ_eq_of_ne_zero hs0
      rw [← ht, binLoIdx_succ]
      exact (placedPos_lt_iff_lt_slotBin v t).2
        (by rw [← ht, Fin.val_succ]; exact Nat.lt_succ_self _)
  · rcases eq_or_ne (slotBin v k) (Fin.last _) with hsl | hsl
    · rw [hsl, binHiIdx_last]; exact k.isLt
    · obtain ⟨t, ht⟩ := Fin.eq_castSucc_of_ne_last hsl
      rw [← ht, binHiIdx_castSucc]
      have hnot : ¬ placedPos v t < k := by
        rw [placedPos_lt_iff_lt_slotBin, ← ht, Fin.val_castSucc]; exact lt_irrefl _
      have hne : placedPos v t ≠ k := fun heq ↦ by
        have hmem := placedPos_mem v t; rw [heq, mem_placedSet_iff, hk] at hmem; simp at hmem
      exact lt_of_le_of_ne (Fin.le_iff_val_le_val.1 (not_lt.1 hnot)) (Fin.val_ne_of_ne hne).symm

theorem inBin_unique {n : ℕ} (v : PartialState n) {i j : Fin (placedCount v + 1)}
    {k : Fin n} (hi : InBin v i k) (hj : InBin v j k) : i = j := by
  rw [inBin_iff] at hi hj
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := binHiIdx_lt_binLoIdx_of_lt v hij; omega
  · rfl
  · have := binHiIdx_lt_binLoIdx_of_lt v hij; omega

/-- The event that future i.i.d. `Uniform(0, 1)` draws `y : Fin (remainingCount v) → ℝ` fit
into the empty bin intervals of `v` with multiplicities matching `binSizes v`. -/
def remainingFits {n : ℕ} (v : PartialState n) (y : Fin (remainingCount v) → ℝ) : Prop :=
  ∃ f : Fin (remainingCount v) → Fin (placedCount v + 1),
    (∀ t, y t ∈ Ioo (binBoundaries v (f t).castSucc) (binBoundaries v (f t).succ)) ∧
    (∀ i, (Finset.univ.filter fun t ↦ f t = i).card = binSizes v i)

/-- The probability `p̃(v_n)` that `v` correctly orders its entries relative to remaining
i.i.d. `Uniform(0, 1)` draws. -/
def probCorrectSoFar {n : ℕ} (v : PartialState n) : ℝ :=
  (uniformPiMeasure (remainingCount v)).real {y | remainingFits v y}

theorem probCorrectSoFar_def {n : ℕ} (v : PartialState n) :
    probCorrectSoFar v = (uniformPiMeasure (remainingCount v)).real {y | remainingFits v y} := by
  rfl

private lemma filter_subtype_compl_card {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (A : Finset α) (f : α → ι) (i : ι) (hdisj : ∀ x ∈ A, f x ≠ i) :
    (Finset.univ.filter fun y : {x : α // x ∉ A} ↦ f y.1 = i).card =
      (Finset.univ.filter fun x : α ↦ f x = i).card := by
  have hmap : (Finset.univ.filter fun y : {x : α // x ∉ A} ↦ f y.1 = i).map
      (Function.Embedding.subtype _) = Finset.univ.filter fun x ↦ f x = i := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hxA ↦ hdisj x hxA h, h⟩⟩
  rw [← hmap, Finset.card_map]

private def fiberSet (α : Type*) {ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (s : Finset ι) (k : ι → ℕ) : Finset (α → ι) :=
  Finset.univ.filter fun f ↦ (∀ a, f a ∈ s) ∧
    ∀ i ∈ s, (Finset.univ.filter fun a ↦ f a = i).card = k i

private lemma mem_fiberSet {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {s : Finset ι} {k : ι → ℕ} {f : α → ι} :
    f ∈ fiberSet α s k ↔ (∀ a, f a ∈ s) ∧
      ∀ i ∈ s, (Finset.univ.filter fun a ↦ f a = i).card = k i := by
  simp [fiberSet]

private lemma card_fiber_eq_multinomial {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (s : Finset ι) (k : ι → ℕ) (hsum : ∑ i ∈ s, k i = Fintype.card α) :
    (fiberSet α s k).card = Nat.multinomial s k := by
  induction s using Finset.induction generalizing α with
  | empty =>
    rw [Finset.sum_empty] at hsum
    have hem : IsEmpty α := Fintype.card_eq_zero_iff.mp hsum.symm
    have h1 : fiberSet α ∅ k = {fun a ↦ hem.elim a} := by
      ext f; simp only [mem_fiberSet, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        and_self, Finset.mem_singleton, true_iff]
      funext a; exact hem.elim a
    rw [h1, Finset.card_singleton, Nat.multinomial_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    let P := (Finset.univ : Finset α).powersetCard (k a)
    let emb (A : Finset α) (g : {x : α // x ∉ A} → ι) : α → ι :=
      fun x ↦ if hx : x ∈ A then a else g ⟨x, hx⟩
    have hemb_inj (A : Finset α) : Function.Injective (emb A) := fun g₁ g₂ h ↦ funext fun ⟨x, hx⟩ ↦
      by simpa [emb, hx] using congrFun h x
    have hemb_fiber {A : Finset α} {g : {x : α // x ∉ A} → ι} (hg : g ∈ fiberSet _ s k) :
        (Finset.univ.filter fun x ↦ emb A g x = a) = A := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb]
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceDIte]
      · simp only [hx, ↓reduceDIte, iff_false]
        exact fun h ↦ absurd (h ▸ (mem_fiberSet.1 hg).1 ⟨x, hx⟩) ha
    have hemb_mem {A : Finset α} (hA : A ∈ P) {g : {x : α // x ∉ A} → ι}
        (hg : g ∈ fiberSet _ s k) : emb A g ∈ fiberSet α (insert a s) k := by
      rw [mem_fiberSet] at hg ⊢
      refine ⟨fun x ↦ ?_, fun i hi ↦ ?_⟩
      · by_cases hx : x ∈ A <;> simp [emb, hx, hg.1]
      · rcases eq_or_ne i a with rfl | hia
        · rw [hemb_fiber (mem_fiberSet.2 hg), (Finset.mem_powersetCard.1 hA).2]
        · have his : i ∈ s := Or.resolve_left (Finset.mem_insert.1 hi) hia
          rw [← filter_subtype_compl_card A (emb A g) i (fun x hx ↦ by
              simp only [emb, hx, ↓reduceDIte]; exact hia.symm)]
          convert hg.2 i his using 2; ext ⟨x, hx⟩; simp [emb, hx]
    have hpart : fiberSet α (insert a s) k =
        P.biUnion fun A ↦ (fiberSet {x : α // x ∉ A} s k).image (emb A) := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_image, mem_fiberSet]; constructor
      · rintro ⟨hf1, hf2⟩
        let A := Finset.univ.filter fun x ↦ f x = a
        have hAP : A ∈ P := Finset.mem_powersetCard.2
          ⟨Finset.subset_univ A, hf2 a (Finset.mem_insert_self a s)⟩
        refine ⟨A, hAP, fun y ↦ f y.1, ⟨fun y ↦
            Or.resolve_left (Finset.mem_insert.1 (hf1 y.1))
              fun hya ↦ y.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hya⟩), fun i hi ↦ ?_⟩, ?_⟩
        · have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
          rw [filter_subtype_compl_card A f i (fun x hx heq ↦
            hia (heq.symm.trans (Finset.mem_filter.1 hx).2))]
          exact hf2 i (Finset.mem_insert_of_mem hi)
        · ext x; by_cases hx : x ∈ A
          · simp only [emb, hx, ↓reduceDIte]; exact (Finset.mem_filter.1 hx).2.symm
          · simp only [emb, hx, ↓reduceDIte]
      · rintro ⟨A, hAP, g, hg, rfl⟩; exact mem_fiberSet.1 (hemb_mem hAP (mem_fiberSet.2 hg))
    have hdisj : (P : Set (Finset α)).PairwiseDisjoint
        fun A ↦ (fiberSet {x : α // x ∉ A} s k).image (emb A) := fun A₁ _ A₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; rintro f hf₁ hf₂
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.1 hf₁
      obtain ⟨g₂, hg₂, heq⟩ := Finset.mem_image.1 hf₂
      exact hne (by rw [← hemb_fiber hg₁, ← hemb_fiber hg₂, heq])
    rw [hpart, Finset.card_biUnion hdisj]
    have hcard_im : ∀ A ∈ P,
        ((fiberSet {x : α // x ∉ A} s k).image (emb A)).card = Nat.multinomial s k :=
      fun A hAP ↦ by
        rw [Finset.card_image_of_injective _ (hemb_inj A)]
        exact ih (α := {x : α // x ∉ A}) (by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, (Finset.mem_powersetCard.1 hAP).2]
          omega)
    rw [Finset.sum_congr rfl hcard_im, Finset.sum_const, smul_eq_mul]
    dsimp only [P]
    rw [Finset.card_powersetCard, Finset.card_univ, ← hsum, Nat.multinomial_insert ha k]

private lemma uniformMeasure_zero_one_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    uniformMeasure 0 1 (Ioo a b) = ENNReal.ofReal (b - a) := by
  have hinter : Ioo a b ∩ Ioc (0 : ℝ) 1 = Ioo a b :=
    inter_eq_left.2 fun x hx ↦ ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩
  rw [uniformMeasure_apply, hinter, Real.volume_Ioo]; norm_num

/-- Multinomial formula (Section 3): `probCorrectSoFar v` equals the multinomial weight of
`binSizes v` under `binLengths v`. -/
theorem probCorrectSoFar_eq_multinomial {n : ℕ} (v : PartialState n) :
    probCorrectSoFar v =
      TauCeti.Probability.multinomialWeightReal (binLengths v).weights (binSizes v) := by
  let N := remainingCount v
  let M := placedCount v + 1
  let F : Finset (Fin N → Fin M) := Finset.univ.filter fun f ↦
    ∀ i : Fin M, (Finset.univ.filter fun t ↦ f t = i).card = binSizes v i
  let box : (Fin N → Fin M) → Set (Fin N → ℝ) := fun f ↦
    Set.univ.pi fun t : Fin N ↦ Ioo (binBoundaries v (f t).castSucc) (binBoundaries v (f t).succ)
  have hevent : {y : Fin N → ℝ | remainingFits v y} = ⋃ f ∈ F, box f := by
    ext y; simp only [mem_ofPred_eq, remainingFits, mem_iUnion, F, Finset.mem_filter,
      Finset.mem_univ, true_and, box, mem_univ_pi]
    exact ⟨fun ⟨f, h1, h2⟩ ↦ ⟨f, h2, h1⟩, fun ⟨f, h2, h1⟩ ↦ ⟨f, h1, h2⟩⟩
  have hsub := isStrictIntervalSubdivision_binBoundaries v
  have hdisj : (F : Set (Fin N → Fin M)).PairwiseDisjoint box := fun f₁ _ f₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
    obtain ⟨t, ht⟩ : ∃ t : Fin N, f₁ t ≠ f₂ t := by_contra fun h ↦ hne (funext (by simpa using h))
    exact Set.disjoint_left.1
      (Order.pairwiseDisjoint_Ioo_castSucc_succ hsub.isIntervalSubdivision.monotone
        trivial trivial ht) (hy₁ t trivial) (hy₂ t trivial)
  have hmeas : ∀ f ∈ F, MeasurableSet (box f) := fun _ _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hbox_meas : ∀ f ∈ F, uniformPiMeasure N (box f) =
      ∏ i : Fin M, ((binLengths v).weights i : ℝ≥0∞) ^ (binSizes v i) := fun f hf ↦ by
    rw [Finset.mem_filter] at hf; dsimp only [box]; rw [uniformPiMeasure_pi]
    have hfactor : ∀ t : Fin N,
        uniformMeasure 0 1 (Ioo (binBoundaries v (f t).castSucc) (binBoundaries v (f t).succ)) =
          ((binLengths v).weights (f t) : ℝ≥0∞) := fun t ↦ by
      rw [uniformMeasure_zero_one_Ioo (hsub.isIntervalSubdivision.mem_Icc (f t).castSucc).1
        (hsub.isIntervalSubdivision.mem_Icc (f t).succ).2, ← binLengths_apply,
        ENNReal.ofReal_coe_nnreal]
    simp_rw [hfactor]
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl (fun t ht ↦ by rw [(Finset.mem_filter.1 ht).2]),
      Finset.prod_const, hf.2 i]
  have hFcard : F.card = Nat.multinomial Finset.univ (binSizes v) := by
    rw [← card_fiber_eq_multinomial (α := Fin N) (ι := Fin M) Finset.univ (binSizes v)
      (by simpa [N] using sum_binSizes v)]
    congr 1; ext f; simp [F, mem_fiberSet]
  rw [probCorrectSoFar_def, measureReal_def]
  change ((uniformPiMeasure N) {y | remainingFits v y}).toReal = _
  rw [hevent, measure_biUnion_finset hdisj hmeas, Finset.sum_congr rfl hbox_meas,
    Finset.sum_const, nsmul_eq_mul, hFcard, ← multinomialWeight_def, multinomialWeight_toReal]

/-! ### Insertion into Empty and General Partial States -/

/-- Compatibility condition for placing incoming `x` into slot `k : Fin n` of partial state `v`. -/
def CanInsert {n : ℕ} (v : PartialState n) (k : Fin n) (x : ℝ) : Prop :=
  v.entries k = none ∧ x ∈ Ioo (0 : ℝ) 1 ∧
    ∀ {j : Fin n} {y : ℝ}, v.entries j = some y → (j < k → y < x) ∧ (k < j → x < y)

theorem canInsert_iff {n : ℕ} (v : PartialState n) (k : Fin n) (x : ℝ) :
    CanInsert v k x ↔ v.entries k = none ∧ x ∈ Ioo (0 : ℝ) 1 ∧
      ∀ {j : Fin n} {y : ℝ}, v.entries j = some y → (j < k → y < x) ∧ (k < j → x < y) := Iff.rfl

theorem canInsert_iff_inBin {n : ℕ} (v : PartialState n) {i : Fin (placedCount v + 1)}
    {k : Fin n} (hik : InBin v i k) (x : ℝ) :
    CanInsert v k x ↔ x ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ) := by
  have hk_none : v.entries k = none := entries_eq_none_of_inBin v hik
  have hsub := isStrictIntervalSubdivision_binBoundaries v
  constructor
  · rintro ⟨_, hx, hord⟩; refine ⟨?_, ?_⟩
    · cases i using Fin.cases with
      | zero => rw [Fin.castSucc_zero, binBoundaries_zero]; exact hx.1
      | succ t =>
        have ht_lt : placedPos v t < k := by
          have := hik.1; rw [binLoIdx_succ] at this; exact Nat.lt_of_succ_le this
        rw [binBoundaries_succ_castSucc]; exact (hord (entries_placedPos v t)).1 ht_lt
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨t, rfl⟩ | rfl
      · have hk_lt : k < placedPos v t := by
          have := hik.2; rw [binHiIdx_castSucc] at this; exact this
        rw [← Fin.castSucc_succ, binBoundaries_succ_castSucc]
        exact (hord (entries_placedPos v t)).2 hk_lt
      · simp [hx.2]
  · intro hx
    have hxIoo : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hsub.isIntervalSubdivision.mem_Icc i.castSucc).1.trans_lt hx.1,
        hx.2.trans_le (hsub.isIntervalSubdivision.mem_Icc i.succ).2⟩
    refine ⟨hk_none, hxIoo, fun {j y} hj ↦ ?_⟩
    have hjmem : j ∈ (placedSet v : Set (Fin n)) := by
      rw [Finset.mem_coe, mem_placedSet_iff, hj]; rfl
    obtain ⟨t, rfl⟩ := (range_placedPos v ▸ hjmem : j ∈ Set.range (placedPos v))
    obtain rfl : y = placedVal v t := Option.some.inj (hj.symm.trans (entries_placedPos v t))
    have hi_eq : slotBin v k = i := inBin_unique v (inBin_slotBin_of_none v hk_none) hik
    refine ⟨fun hjt ↦ ?_, fun hkt ↦ ?_⟩
    · have ht_lt : (t : ℕ) < (i : ℕ) := by
        rw [← hi_eq, ← placedPos_lt_iff_lt_slotBin]; exact hjt
      rw [← binBoundaries_succ_castSucc v t]
      exact (hsub.isIntervalSubdivision.monotone
        (Fin.le_iff_val_le_val.2 (by simp; omega) : t.succ.castSucc ≤ i.castSucc)).trans_lt hx.1
    · have ht_ge : (i : ℕ) ≤ (t : ℕ) := by
        by_contra hlt; rw [not_le] at hlt
        exact lt_irrefl k (hkt.trans ((placedPos_lt_iff_lt_slotBin v t).2 (hi_eq ▸ hlt)))
      rw [← binBoundaries_succ_castSucc v t]
      exact hx.2.trans_le (hsub.isIntervalSubdivision.monotone
        (Fin.le_iff_val_le_val.2 (by simp; omega) : i.succ ≤ t.succ.castSucc))

/-- Inserting `x` at slot `k` of `v` under `CanInsert v k x`. -/
def insertSlot {n : ℕ} (v : PartialState n) (k : Fin n) (x : ℝ) (hkx : CanInsert v k x) :
    PartialState n where
  entries := Function.update v.entries k (some x)
  entries_mem_Ioo {i z} hi := by
    by_cases hik : i = k
    · subst hik; simp only [Function.update_self] at hi; exact Option.some.inj hi ▸ hkx.2.1
    · simp only [Function.update_of_ne hik] at hi; exact v.entries_mem_Ioo hi
  entries_strictMono {i j a b} hij ha hb := by
    by_cases hik : i = k
    · subst hik; simp only [Function.update_self, Function.update_of_ne hij.ne'] at ha hb
      exact Option.some.inj ha ▸ (hkx.2.2 hb).2 hij
    · by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self, Function.update_of_ne hik] at ha hb
        exact Option.some.inj hb ▸ (hkx.2.2 ha).1 hij
      · simp only [Function.update_of_ne hik, Function.update_of_ne hjk] at ha hb
        exact v.entries_strictMono hij ha hb

@[simp] theorem insertSlot_entries {n : ℕ} (v : PartialState n) (k : Fin n) (x : ℝ)
    (hkx : CanInsert v k x) (j : Fin n) :
    (insertSlot v k x hkx).entries j = if j = k then some x else v.entries j := by
  simp [insertSlot, Function.update_apply]

theorem canInsert_empty (n : ℕ) (k : Fin (n + 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    CanInsert (emptyPartialState (n + 1)) k x := ⟨rfl, hx, fun h ↦ by simp at h⟩

/-- Inserting `x ∈ (0, 1)` at slot `k : Fin (n + 1)` into an empty vector of length `n + 1`. -/
def insertEmpty (n : ℕ) (k : Fin (n + 1)) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    PartialState (n + 1) :=
  insertSlot (emptyPartialState (n + 1)) k x (canInsert_empty n k hx)

theorem insertEmpty_def (n : ℕ) (k : Fin (n + 1)) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    insertEmpty n k x hx =
      insertSlot (emptyPartialState (n + 1)) k x (canInsert_empty n k hx) := by rfl

@[simp] theorem insertEmpty_entries (n : ℕ) (k : Fin (n + 1)) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (j : Fin (n + 1)) :
    (insertEmpty n k x hx).entries j = if j = k then some x else none := by
  simp [insertEmpty_def]

/-! ### Structural Reduction of `probCorrectSoFar` Under Insertion -/

private lemma placedSet_insertSlot {n : ℕ} (v : PartialState n) {k : Fin n} {x : ℝ}
    (hkx : CanInsert v k x) : placedSet (insertSlot v k x hkx) = insert k (placedSet v) := by
  ext j; simp only [mem_placedSet_iff, insertSlot_entries, Finset.mem_insert]
  by_cases hjk : j = k <;> simp [hjk]

private lemma placedCount_insertSlot {n : ℕ} (v : PartialState n) {k : Fin n} {x : ℝ}
    (hkx : CanInsert v k x) : placedCount (insertSlot v k x hkx) = placedCount v + 1 := by
  have hk_not : k ∉ placedSet v := by rw [mem_placedSet_iff, hkx.1]; simp
  rw [placedCount, placedSet_insertSlot, Finset.card_insert_of_notMem hk_not, placedCount]

private lemma snoc_insertNth {α : Type*} {n : ℕ} (i : Fin (n + 1)) (x b : α) (p : Fin n → α) :
    Fin.snoc (α := fun _ ↦ α) (i.insertNth x p) b =
      i.castSucc.insertNth x (Fin.snoc (α := fun _ ↦ α) p b) := by
  ext j; cases j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, show Fin.last (n + 1) = i.castSucc.succAbove (Fin.last n) from
      (Fin.succAbove_of_le_castSucc i.castSucc (Fin.last n)
        (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))).symm,
      Fin.insertNth_apply_succAbove, Fin.snoc_last]
  | cast j =>
    rw [Fin.snoc_castSucc]; cases j using Fin.succAboveCases i with
    | x => simp
    | p u => rw [Fin.insertNth_apply_succAbove, ← Fin.castSucc_succAbove_castSucc,
        Fin.insertNth_apply_succAbove, Fin.snoc_castSucc]

private lemma succAbove_succAbove_eq {m : ℕ} (i : Fin (m + 1)) (b : Fin m) :
    i.castSucc.succAbove (i.succAbove b) = i.succ.succAbove (i.succAbove b) := by
  rcases lt_or_ge b.castSucc i with h | h
  · have h1 : (i.succAbove b).castSucc < i.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt i b h]; exact Fin.castSucc_lt_castSucc_iff.2 h
    rw [Fin.succAbove_of_castSucc_lt _ _ h1,
      Fin.succAbove_of_castSucc_lt _ _ (h1.trans (Fin.castSucc_lt_succ (i := i)))]
  · have h1 : i.castSucc ≤ (i.succAbove b).castSucc := by
      rw [Fin.succAbove_of_le_castSucc i b h]; exact h.trans (Fin.castSucc_le_succ b)
    have h2 : i.succ ≤ (i.succAbove b).castSucc := by
      rw [Fin.succAbove_of_le_castSucc i b h, Fin.le_iff_val_le_val]
      have := Fin.le_iff_val_le_val.1 h; simp at this ⊢; omega
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]

private lemma insertSlot_split_data {n : ℕ} (v : PartialState n)
    {i : Fin (placedCount v + 1)} {k : Fin n} (hik : InBin v i k) {x : ℝ}
    (hkx : CanInsert v k x) :
    let v' := insertSlot v k x hkx
    let c := congrArg (· + 1) (placedCount_insertSlot v hkx).symm
    ((binLengths v').weights (i.castSucc.cast c) : ℝ) = x - binBoundaries v i.castSucc ∧
      ((binLengths v').weights (i.succ.cast c) : ℝ) = binBoundaries v i.succ - x ∧
      (∀ b : Fin (placedCount v),
        ((binLengths v').weights ((i.castSucc.succAbove (i.succAbove b)).cast c) : ℝ) =
          ((binLengths v).weights (i.succAbove b) : ℝ)) ∧
      binSizes v' (i.castSucc.cast c) = (k : ℕ) - binLoIdx v i ∧
      binSizes v' (i.succ.cast c) = binHiIdx v i - ((k : ℕ) + 1) ∧
      ∀ b : Fin (placedCount v),
        binSizes v' ((i.castSucc.succAbove (i.succAbove b)).cast c) =
          binSizes v (i.succAbove b) := by
  intro v' c
  have hcard := placedCount_insertSlot v hkx
  have hi_eq : slotBin v k = i := inBin_unique v (inBin_slotBin_of_none v hkx.1) hik
  have hk_not : k ∉ placedSet v := by rw [mem_placedSet_iff, hkx.1]; simp
  have hord : ∀ t : Fin (placedCount v),
      (t.castSucc < i → placedPos v t < k) ∧ (i ≤ t.castSucc → k < placedPos v t) := fun t ↦ by
    refine ⟨fun h ↦ (placedPos_lt_iff_lt_slotBin v t).2 (hi_eq ▸ h), fun h ↦ ?_⟩
    have hnt : ¬ placedPos v t < k := by rw [placedPos_lt_iff_lt_slotBin, hi_eq]; exact not_lt.2 h
    have hne : placedPos v t ≠ k := fun heq ↦ hk_not (heq ▸ placedPos_mem v t)
    exact lt_of_le_of_ne (not_lt.1 hnt) hne.symm
  let insPos : Fin (placedCount v + 1) → Fin n := i.insertNth k ⇑(placedPos v)
  have hmono : StrictMono insPos := fun a b hab ↦ by
    cases a using Fin.succAboveCases i with
    | x => cases b using Fin.succAboveCases i with
      | x => exact absurd hab (lt_irrefl _)
      | p u => simp only [insPos, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
               exact (hord u).2 ((Fin.lt_succAbove_iff_le_castSucc i u).1 hab)
    | p u => cases b using Fin.succAboveCases i with
      | x => simp only [insPos, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
             exact (hord u).1 ((Fin.succAbove_lt_iff_castSucc_lt i u).1 hab)
      | p w => simp only [insPos, Fin.insertNth_apply_succAbove]
               exact (placedPos v).strictMono ((Fin.strictMono_succAbove i).lt_iff_lt.1 hab)
  have hmem : ∀ u, insPos u ∈ placedSet v' := fun u ↦ by
    rw [placedSet_insertSlot]; cases u using Fin.succAboveCases i with
    | x => simp [insPos] | p t => simp [insPos, placedPos_mem v t]
  have hpos : ∀ t : Fin (placedCount v + 1), placedPos v' (t.cast hcard.symm) = insPos t := by
    intro t
    simpa [Fin.cast_cast] using placedPos_eq_of_mem_strictMono hcard hmem hmono (t.cast hcard.symm)
  let insVal : Fin (placedCount v + 1) → ℝ := i.insertNth x (placedVal v)
  have hval : ∀ t : Fin (placedCount v + 1), placedVal v' (t.cast hcard.symm) = insVal t := by
    intro t; rw [placedVal, hpos, insertSlot_entries]
    cases t using Fin.succAboveCases i with
    | x => simp [insPos, insVal]
    | p u =>
      have hne : placedPos v u ≠ k := fun heq ↦ hk_not (heq ▸ placedPos_mem v u)
      change (if insPos (i.succAbove u) = k then some x
        else v.entries (insPos (i.succAbove u))).getD 0 = insVal (i.succAbove u)
      simp [insPos, insVal, hne, placedVal]
  let insBd : Fin (placedCount v + 3) → ℝ := i.succ.castSucc.insertNth x (binBoundaries v)
  have hbd : ∀ j : Fin (placedCount v + 3),
      binBoundaries v' (j.cast (congrArg (· + 2) hcard.symm)) = insBd j := fun j ↦ by
    dsimp only [insBd]
    conv_rhs => rw [binBoundaries, Fin.castSucc_succ, Fin.insertNth_succ_cons, ← snoc_insertNth,
      show i.insertNth x (placedVal v) = fun t ↦ placedVal v' (t.cast hcard.symm) from
        funext fun t ↦ (hval t).symm]
    cases j using Fin.cases with
    | zero => simp [binBoundaries]
    | succ a =>
      rw [show a.succ.cast (congrArg (· + 2) hcard.symm) = (a.cast c).succ from rfl,
        binBoundaries, Fin.cons_succ, Fin.cons_succ]
      cases a using Fin.lastCases with
      | last => rw [show (Fin.last (placedCount v + 1)).cast c = Fin.last (placedCount v') from
          Fin.ext (by simp [v', hcard]), Fin.snoc_last, Fin.snoc_last]
      | cast t => rw [show t.castSucc.cast c = (t.cast hcard.symm).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc]
  let insLo : Fin (placedCount v + 2) → ℕ :=
    Fin.insertNth (α := fun _ ↦ ℕ) i.succ ((k : ℕ) + 1) (binLoIdx v)
  have hlo : ∀ u : Fin (placedCount v + 2), binLoIdx v' (u.cast c) = insLo u := fun u ↦ by
    dsimp only [insLo]; conv_rhs => rw [binLoIdx, Fin.insertNth_succ_cons]
    cases u using Fin.cases with
    | zero => simp [binLoIdx]
    | succ t =>
      rw [show t.succ.cast c = (t.cast hcard.symm).succ from rfl,
        binLoIdx, Fin.cons_succ, Fin.cons_succ, hpos]
      cases t using Fin.succAboveCases i with | x => simp [insPos] | p _ => simp [insPos]
  let insHi : Fin (placedCount v + 2) → ℕ :=
    Fin.insertNth (α := fun _ ↦ ℕ) i.castSucc (k : ℕ) (binHiIdx v)
  have hhi : ∀ u : Fin (placedCount v + 2), binHiIdx v' (u.cast c) = insHi u := fun u ↦ by
    dsimp only [insHi]; conv_rhs => rw [binHiIdx, ← snoc_insertNth]
    cases u using Fin.lastCases with
    | last => rw [show (Fin.last (placedCount v + 1)).cast c = Fin.last (placedCount v') from
        Fin.ext (by simp [v', hcard]), binHiIdx, Fin.snoc_last, Fin.snoc_last]
    | cast t =>
      rw [show t.castSucc.cast c = (t.cast hcard.symm).castSucc from rfl,
        binHiIdx, Fin.snoc_castSucc, Fin.snoc_castSucc, hpos]
      cases t using Fin.succAboveCases i with | x => simp [insPos] | p _ => simp [insPos]
  have hlen (u : Fin (placedCount v + 2)) : ((binLengths v').weights (u.cast c) : ℝ) =
      binBoundaries v' (u.succ.cast (congrArg (· + 2) hcard.symm)) -
        binBoundaries v' (u.castSucc.cast (congrArg (· + 2) hcard.symm)) := binLengths_apply v' _
  have h1 : i.castSucc.castSucc = i.succ.castSucc.succAbove i.castSucc :=
    (Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 Fin.castSucc_lt_succ)).symm
  have h2 : i.succ.succ = i.succ.castSucc.succAbove i.succ :=
    (Fin.succAbove_of_le_castSucc _ _ (by simp)).symm
  refine ⟨?_, ?_, fun b ↦ ?_, ?_, ?_, fun b ↦ ?_⟩
  · rw [hlen, hbd, hbd]; dsimp only [insBd]
    rw [show i.castSucc.succ = i.succ.castSucc from Fin.castSucc_succ i,
      Fin.insertNth_apply_same, h1, Fin.insertNth_apply_succAbove]
  · rw [hlen, hbd, hbd]; dsimp only [insBd]
    rw [h2, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · rw [hlen, hbd, hbd, binLengths_apply]; dsimp only [insBd]
    rw [show (i.castSucc.succAbove (i.succAbove b)).castSucc =
        i.succ.castSucc.succAbove (i.succAbove b).castSucc by
      rw [succAbove_succAbove_eq, Fin.castSucc_succAbove_castSucc],
      show (i.castSucc.succAbove (i.succAbove b)).succ =
        i.succ.castSucc.succAbove (i.succAbove b).succ by
        rw [Fin.castSucc_succ, Fin.succ_succAbove_succ],
      Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  · rw [binSizes_def, hhi, hlo]; dsimp only [insHi, insLo]
    rw [Fin.insertNth_apply_same, (Fin.succAbove_succ_self i).symm, Fin.insertNth_apply_succAbove]
  · rw [binSizes_def, hhi, hlo]; dsimp only [insHi, insLo]
    rw [(Fin.succAbove_of_le_castSucc _ _ le_rfl).symm, Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_same]
  · rw [binSizes_def, hhi, hlo]; dsimp only [insHi, insLo]
    rw [Fin.insertNth_apply_succAbove, succAbove_succAbove_eq,
      Fin.insertNth_apply_succAbove, binSizes_def]

private lemma multinomial_insertBin_split {m : ℕ} (i : Fin (m + 1)) (k : Fin (m + 1) → ℕ)
    (g : Fin (m + 2) → ℕ) {q r : ℕ} (hr : r ≤ q) (hqi : k i = q + 1)
    (hg0 : g i.castSucc = r) (hg1 : g i.succ = q - r)
    (hgb : ∀ b : Fin m, g (i.castSucc.succAbove (i.succAbove b)) = k (i.succAbove b)) :
    Nat.multinomial Finset.univ g =
      q.choose r *
        ((q + ∑ b : Fin m, k (i.succAbove b)).choose q *
          Nat.multinomial Finset.univ fun b : Fin m ↦ k (i.succAbove b)) := by
  let S := ∑ b : Fin m, k (i.succAbove b)
  let P := ∏ b : Fin m, (k (i.succAbove b))!
  let Mrest := Nat.multinomial Finset.univ fun b : Fin m ↦ k (i.succAbove b)
  have hsum : ∑ a : Fin (m + 2), g a = q + S := by
    rw [Fin.sum_univ_succAbove g i.castSucc, Fin.sum_univ_succAbove _ i,
      Fin.succAbove_of_le_castSucc i.castSucc i le_rfl, hg0, hg1]
    simp only [hgb, S]; omega
  have hprod : ∏ a : Fin (m + 2), (g a)! = (r ! * (q - r)!) * P := by
    rw [Fin.prod_univ_succAbove (fun a ↦ (g a)!) i.castSucc, Fin.prod_univ_succAbove _ i,
      Fin.succAbove_of_le_castSucc i.castSucc i le_rfl, hg0, hg1]
    simp only [hgb, P, mul_assoc]
  have hpos : 0 < (r ! * (q - r)!) * P :=
    mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc ((r ! * (q - r)!) * P) * Nat.multinomial Finset.univ g
    _ = (∏ a : Fin (m + 2), (g a)!) * Nat.multinomial Finset.univ g := by rw [hprod]
    _ = (∑ a : Fin (m + 2), g a)! := Nat.multinomial_spec Finset.univ g
    _ = (q + S)! := by rw [hsum]
    _ = (q + S).choose q * q ! * S ! := by
        rw [Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial]
    _ = (q + S).choose q * (q.choose r * r ! * (q - r)!) * (P * Mrest) := by
        rw [Nat.choose_mul_factorial_mul_factorial hr, Nat.multinomial_spec Finset.univ _]
    _ = ((r ! * (q - r)!) * P) * (q.choose r * ((q + S).choose q * Mrest)) := by ring

/-- Empty-vector insertion formula (Section 3): inserting `x ∈ (0, 1)` at slot `k : Fin (n + 1)`
of an empty vector yields `C(n, k) * x ^ k * (1 - x) ^ (n - k)`. -/
theorem probCorrectSoFar_insertEmpty (n : ℕ) (k : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    probCorrectSoFar (insertEmpty n k x hx) =
      (n.choose (k : ℕ) : ℝ) * x ^ (k : ℕ) * (1 - x) ^ (n - (k : ℕ)) := by
  let v := insertEmpty n k x hx
  have hset : placedSet v = {k} := by
    ext j; simp only [v, mem_placedSet_iff, insertEmpty_entries, Finset.mem_singleton]
    by_cases hjk : j = k <;> simp [hjk]
  have hcard : placedCount v = 1 := by rw [placedCount, hset, Finset.card_singleton]
  let t0 : Fin (placedCount v) := ⟨0, by rw [hcard]; exact Nat.one_pos⟩
  have hp0 : placedPos v t0 = k := by
    have hmem := placedPos_mem v t0; rwa [hset, Finset.mem_singleton] at hmem
  let e : Fin 2 ≃ Fin (placedCount v + 1) := finCongr (by rw [hcard])
  have hval : placedVal v t0 = x := by simp [placedVal, hp0, v]
  have hsz0 : binSizes v (e 0) = (k : ℕ) := by
    rw [show e 0 = t0.castSucc from Fin.ext rfl, binSizes_def, binHiIdx_castSucc,
      show t0.castSucc = 0 from Fin.ext rfl, binLoIdx_zero, hp0, Nat.sub_zero]
  have hsz1 : binSizes v (e 1) = n - (k : ℕ) := by
    rw [show e 1 = Fin.last (placedCount v) from Fin.ext (by simp [e, hcard]), binSizes_def,
      binHiIdx_last, show Fin.last (placedCount v) = t0.succ from Fin.ext (by simp [t0, hcard]),
      binLoIdx_succ, hp0]; omega
  have hln0 : ((binLengths v).weights (e 0) : ℝ) = x := by
    rw [binLengths_apply, show e 0 = 0 from Fin.ext rfl, Fin.castSucc_zero,
      show (0 : Fin (placedCount v + 1)).succ = t0.succ.castSucc from Fin.ext rfl,
      binBoundaries_zero, binBoundaries_succ_castSucc, hval, sub_zero]
  have hln1 : ((binLengths v).weights (e 1) : ℝ) = 1 - x := by
    have hc : (Fin.last (placedCount v)).castSucc = t0.succ.castSucc :=
      Fin.ext (by simp [t0, hcard])
    rw [binLengths_apply, show e 1 = Fin.last (placedCount v) from Fin.ext (by simp [e, hcard]),
      hc, Fin.succ_last, binBoundaries_succ_castSucc, binBoundaries_last, hval]
  have hmult : Nat.multinomial Finset.univ (binSizes v) = n.choose (k : ℕ) := by
    simp only [Nat.multinomial]
    rw [← e.sum_comp, ← e.prod_comp, Fin.sum_univ_two, Fin.prod_univ_two, hsz0, hsz1,
      Nat.add_sub_of_le (Nat.lt_succ_iff.1 k.isLt),
      Nat.choose_eq_factorial_div_factorial (Nat.lt_succ_iff.1 k.isLt)]
  rw [probCorrectSoFar_eq_multinomial, multinomialWeightReal_def, hmult,
    ← Fintype.prod_equiv e _ _ (fun _ ↦ rfl), Fin.prod_univ_two, hsz0, hsz1, hln0, hln1]
  ring

/-- Adjacent empty-state insertion probability ratio (Section 3). -/
theorem probCorrectSoFar_insertEmpty_succ_div (n : ℕ) (k : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    probCorrectSoFar (insertEmpty n k.succ x hx) /
        probCorrectSoFar (insertEmpty n k.castSucc x hx) =
      ((n - (k : ℕ) : ℝ) * x) / (((k : ℕ) + 1 : ℝ) * (1 - x)) := by
  rw [probCorrectSoFar_insertEmpty n k.succ hx, probCorrectSoFar_insertEmpty n k.castSucc hx]
  have hkn : (k : ℕ) < n := k.isLt
  have hsub : n - (k : ℕ) = (n - ((k : ℕ) + 1)) + 1 := by omega
  have hch_pos : (0 : ℝ) < (n.choose (k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hx_pos : 0 < x := hx.1
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hch_rel : (((k : ℕ) : ℝ) + 1) * (n.choose ((k : ℕ) + 1) : ℝ) =
      ((n : ℝ) - ((k : ℕ) : ℝ)) * (n.choose (k : ℕ) : ℝ) := by
    have hr := congrArg (Nat.cast (R := ℝ)) (by
      linarith [Nat.choose_succ_right_eq n (k : ℕ)] :
      ((k : ℕ) + 1) * n.choose ((k : ℕ) + 1) = (n - (k : ℕ)) * n.choose (k : ℕ))
    push_cast at hr; rwa [Nat.cast_sub hkn.le] at hr
  rw [Fin.val_succ, Fin.val_castSucc, hsub, pow_succ x (k : ℕ),
    pow_succ (1 - x) (n - ((k : ℕ) + 1)), div_eq_div_iff (by positivity) (by positivity)]
  calc (n.choose ((k : ℕ) + 1) : ℝ) * (x ^ (k : ℕ) * x) * (1 - x) ^ (n - ((k : ℕ) + 1)) *
        ((((k : ℕ) : ℝ) + 1) * (1 - x))
    _ = (((((k : ℕ) : ℝ) + 1) * (n.choose ((k : ℕ) + 1) : ℝ)) *
          x ^ (k : ℕ) * x * (1 - x) ^ (n - ((k : ℕ) + 1)) * (1 - x)) := by ring
    _ = ((n : ℝ) - ((k : ℕ) : ℝ)) * x * ((n.choose (k : ℕ) : ℝ) * x ^ (k : ℕ) *
          ((1 - x) ^ (n - ((k : ℕ) + 1)) * (1 - x))) := by rw [hch_rel]; ring

private lemma probCorrectSoFar_insertEmpty_pos (n : ℕ) (k : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < probCorrectSoFar (insertEmpty n k x hx) := by
  rw [probCorrectSoFar_insertEmpty]
  have hch : (0 : ℝ) < (n.choose (k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 k.isLt)
  exact mul_pos (mul_pos hch (pow_pos hx.1 _)) (pow_pos (sub_pos.mpr hx.2) _)

/-- Strict monotonicity threshold (Section 3): `p̃_{k+1} > p̃_k ↔ (k + 1) / (n + 1) < x`. -/
theorem probCorrectSoFar_insertEmpty_lt_succ_iff (n : ℕ) (k : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    probCorrectSoFar (insertEmpty n k.castSucc x hx) <
        probCorrectSoFar (insertEmpty n k.succ x hx) ↔
      (((k : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) < x := by
  rw [← one_lt_div (probCorrectSoFar_insertEmpty_pos n k.castSucc hx),
    probCorrectSoFar_insertEmpty_succ_div]
  have hk1 : (0 : ℝ) < ((k : ℕ) : ℝ) + 1 := by positivity
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ (mul_pos hk1 h1x), one_mul, div_lt_iff₀ hn1]
  constructor <;> intro h <;> nlinarith

/-- Non-strict monotonicity threshold: `p̃_k ≤ p̃_{k+1} ↔ (k + 1) / (n + 1) ≤ x`. -/
theorem probCorrectSoFar_insertEmpty_le_succ_iff (n : ℕ) (k : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    probCorrectSoFar (insertEmpty n k.castSucc x hx) ≤
        probCorrectSoFar (insertEmpty n k.succ x hx) ↔
      (((k : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) ≤ x := by
  rw [← one_le_div (probCorrectSoFar_insertEmpty_pos n k.castSucc hx),
    probCorrectSoFar_insertEmpty_succ_div]
  have hk1 : (0 : ℝ) < ((k : ℕ) : ℝ) + 1 := by positivity
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (mul_pos hk1 h1x), one_mul, div_le_iff₀ hn1]
  constructor <;> intro h <;> nlinarith

/-- **Greedy optimality for the empty vector (Section 3)**: equal spacing maximizes
`probCorrectSoFar` among all slots `k : Fin (n + 1)` on an empty length-`(n + 1)` vector. -/
theorem equalSpacing_maximizes_probCorrectSoFar_empty (n : ℕ) (k : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    probCorrectSoFar (insertEmpty n k x hx) ≤
      probCorrectSoFar (insertEmpty n (equalSpacingStrategy.slot n x) x hx) := by
  set s := equalSpacingStrategy.slot n x
  obtain ⟨hs_lo, hs_hi⟩ := equalSpacingStrategy_slot_bounds hx
  have hstep_le (b : ℕ) (hb : b < (s : ℕ)) :
      probCorrectSoFar (insertEmpty n ⟨b, by omega⟩ x hx) ≤
        probCorrectSoFar (insertEmpty n ⟨b + 1, by omega⟩ x hx) := by
    have hle : ((b : ℝ) + 1) ≤ ((s : ℕ) : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ (s : ℕ))
    exact (probCorrectSoFar_insertEmpty_le_succ_iff n ⟨b, by omega⟩ hx).2 <|
      (div_le_div_of_nonneg_right hle (by positivity)).trans
        (by simpa only [Nat.cast_add, Nat.cast_one] using hs_lo)
  have hstep_ge (b : ℕ) (hbs : (s : ℕ) ≤ b) (hbn : b < n) :
      probCorrectSoFar (insertEmpty n ⟨b + 1, by omega⟩ x hx) ≤
        probCorrectSoFar (insertEmpty n ⟨b, by omega⟩ x hx) := by
    have hle : (((s : ℕ) : ℝ) + 1) ≤ ((b : ℝ) + 1) := by
      exact_mod_cast (by omega : (s : ℕ) + 1 ≤ b + 1)
    have hs_hi' : x ≤ (((s : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hs_hi.le
    exact not_lt.1 ((probCorrectSoFar_insertEmpty_lt_succ_iff n ⟨b, hbn⟩ hx).not.2
      (not_lt.2 (hs_hi'.trans (div_le_div_of_nonneg_right hle (by positivity)))))
  rcases le_total (k : ℕ) (s : ℕ) with hk | hk
  · have hinc : ∀ m (hm : m < n + 1), (k : ℕ) ≤ m → m ≤ (s : ℕ) →
        probCorrectSoFar (insertEmpty n k x hx) ≤
          probCorrectSoFar (insertEmpty n ⟨m, hm⟩ x hx) := by
      intro m hm hkm hms
      induction m, hkm using Nat.le_induction with
      | base => exact le_of_eq (congrArg (fun j ↦ probCorrectSoFar (insertEmpty n j x hx))
          (Fin.ext rfl))
      | succ m hkm ih => exact (ih (by omega) (by omega)).trans (hstep_le m (by omega))
    exact hinc (s : ℕ) s.isLt hk le_rfl
  · have hdec : ∀ m (hm : m < n + 1), (s : ℕ) ≤ m →
        probCorrectSoFar (insertEmpty n ⟨m, hm⟩ x hx) ≤
          probCorrectSoFar (insertEmpty n s x hx) := by
      intro m hm hsm
      induction m, hsm using Nat.le_induction with
      | base => exact le_of_eq (congrArg (fun j ↦ probCorrectSoFar (insertEmpty n j x hx))
          (Fin.ext rfl))
      | succ m hsm ih => exact (hstep_ge m hsm (by omega)).trans (ih (by omega))
    exact hdec (k : ℕ) k.isLt hk

/-- Slot-independent scaling factor `C(v, i)` relating `probCorrectSoFar (insertSlot v k x hkx)`
to the empty-vector insertion probability on bin `i`. -/
def binInsertScale {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1)) : ℝ :=
  let m := binSizes v i - 1
  let S := ∑ b : Fin (placedCount v), binSizes v (i.succAbove b)
  let Mrest := Nat.multinomial Finset.univ fun b : Fin (placedCount v) ↦ binSizes v (i.succAbove b)
  (((m + S).choose m * Mrest : ℕ) : ℝ) * ((binLengths v).weights i : ℝ) ^ m *
    ∏ b : Fin (placedCount v), ((binLengths v).weights (i.succAbove b) : ℝ) ^
      binSizes v (i.succAbove b)

theorem binInsertScale_pos {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1)) :
    0 < binInsertScale v i := by
  dsimp only [binInsertScale]
  refine mul_pos (mul_pos ?_ (pow_pos (binLengths_pos v i) _))
    (Finset.prod_pos fun _ _ ↦ pow_pos (binLengths_pos v _) _)
  exact_mod_cast mul_pos (Nat.choose_pos (Nat.le_add_right _ _)) (Nat.multinomial_pos _ _)

private lemma mem_Ioo_rescale {lo hi x : ℝ} (hlo : lo < hi) (hx : x ∈ Ioo lo hi) :
    (x - lo) / (hi - lo) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hlo),
    (div_lt_one (sub_pos.mpr hlo)).2 (sub_lt_sub_right hx.2 _)⟩

/-- **Product factorization on a general partial state (Section 3)**: inserting `x` in slot `k`
lying in bin `i` (with size `m + 1`) factors `probCorrectSoFar` as `binInsertScale v i` times the
rescaled empty-vector probability `probCorrectSoFar (insertEmpty m r ((x - lo) / (hi - lo)))`. -/
theorem probCorrectSoFar_insertSlot_eq_scale_mul {n : ℕ} (v : PartialState n)
    {i : Fin (placedCount v + 1)} {k : Fin n} (hik : InBin v i k) {x : ℝ}
    (hkx : CanInsert v k x) :
    let m := binSizes v i - 1
    let r : Fin (m + 1) := ⟨(k : ℕ) - binLoIdx v i, by
      have := hik.1; have := hik.2; have hsz := binSizes_def v i; omega⟩
    let u := (x - binBoundaries v i.castSucc) /
      (binBoundaries v i.succ - binBoundaries v i.castSucc)
    have hu : u ∈ Ioo (0 : ℝ) 1 := by
      have hx_mem := (canInsert_iff_inBin v hik x).1 hkx
      have hΔ : 0 < binBoundaries v i.succ - binBoundaries v i.castSucc :=
        sub_pos.mpr ((isStrictIntervalSubdivision_binBoundaries v).apply_castSucc_lt_succ i)
      exact ⟨div_pos (sub_pos.mpr hx_mem.1) hΔ, (div_lt_one hΔ).2 (sub_lt_sub_right hx_mem.2 _)⟩
    probCorrectSoFar (insertSlot v k x hkx) =
      binInsertScale v i * probCorrectSoFar (insertEmpty m r u hu) := by
  intro m r u hu
  have hsz_eq := binSizes_def v i
  have hqi : binSizes v i = m + 1 := by have := hik.1; have := hik.2; omega
  have hr_le : (r : ℕ) ≤ m := Nat.lt_succ_iff.1 r.isLt
  have hsub_r : binHiIdx v i - ((k : ℕ) + 1) = m - (r : ℕ) := by
    have := hik.1; have := hik.2; dsimp only [r]; omega
  let v' := insertSlot v k x hkx
  let c : placedCount v + 2 = placedCount v' + 1 :=
    congrArg (· + 1) (placedCount_insertSlot v hkx).symm
  let e : Fin (placedCount v + 2) ≃ Fin (placedCount v' + 1) := finCongr c
  obtain ⟨hln0, hln1, hlnb, hsz0, hsz1, hszb⟩ := insertSlot_split_data v hik hkx
  have hmult : Nat.multinomial Finset.univ (binSizes v') =
      m.choose (r : ℕ) * ((m + ∑ b : Fin (placedCount v), binSizes v (i.succAbove b)).choose m *
        Nat.multinomial Finset.univ fun b : Fin (placedCount v) ↦ binSizes v (i.succAbove b)) := by
    have he : Nat.multinomial Finset.univ (binSizes v') =
        Nat.multinomial Finset.univ (fun a ↦ binSizes v' (e a)) := by
      simp only [Nat.multinomial]; rw [← e.sum_comp, ← e.prod_comp]
    rw [he]; exact multinomial_insertBin_split i (binSizes v) (fun a ↦ binSizes v' (e a))
      hr_le hqi hsz0 (by rw [show e i.succ = i.succ.cast c from rfl, hsz1, hsub_r]) hszb
  have hΔ : binBoundaries v i.succ - binBoundaries v i.castSucc =
      ((binLengths v).weights i : ℝ) := (binLengths_apply v i).symm
  have hx_eq : x - binBoundaries v i.castSucc = ((binLengths v).weights i : ℝ) * u := by
    dsimp only [u]; rw [hΔ, mul_div_cancel₀ _ (binLengths_pos v i).ne']
  have hy_eq : binBoundaries v i.succ - x = ((binLengths v).weights i : ℝ) * (1 - u) := by
    linear_combination hΔ - hx_eq
  have hprod : (∏ a : Fin (placedCount v' + 1),
        ((binLengths v').weights a : ℝ) ^ binSizes v' a) =
      (((binLengths v).weights i : ℝ) ^ m *
        ∏ b : Fin (placedCount v), ((binLengths v).weights (i.succAbove b) : ℝ) ^
          binSizes v (i.succAbove b)) * (u ^ (r : ℕ) * (1 - u) ^ (m - (r : ℕ))) := by
    rw [← Fintype.prod_equiv e _ _ (fun _ ↦ rfl), Fin.prod_univ_succAbove _ i.castSucc,
      Fin.prod_univ_succAbove _ i, Fin.succAbove_of_le_castSucc i.castSucc i le_rfl]
    change (((binLengths v').weights (i.castSucc.cast c) : ℝ) ^ binSizes v' (i.castSucc.cast c) *
        (((binLengths v').weights (i.succ.cast c) : ℝ) ^ binSizes v' (i.succ.cast c) *
          ∏ b : Fin (placedCount v), ((binLengths v').weights
            ((i.castSucc.succAbove (i.succAbove b)).cast c) : ℝ) ^
            binSizes v' ((i.castSucc.succAbove (i.succAbove b)).cast c))) = _
    have hrest : (∏ b : Fin (placedCount v), ((binLengths v').weights
          ((i.castSucc.succAbove (i.succAbove b)).cast c) : ℝ) ^
          binSizes v' ((i.castSucc.succAbove (i.succAbove b)).cast c)) =
        ∏ b : Fin (placedCount v), ((binLengths v).weights (i.succAbove b) : ℝ) ^
          binSizes v (i.succAbove b) :=
      Finset.prod_congr rfl fun b _ ↦ congrArg₂ (· ^ ·) (hlnb b) (hszb b)
    rw [hln0, hln1, hsz0, hsz1, show (k : ℕ) - binLoIdx v i = (r : ℕ) from rfl,
      hx_eq, hy_eq, hsub_r, mul_pow, mul_pow, hrest]
    calc (((binLengths v).weights i : ℝ) ^ (r : ℕ) * u ^ (r : ℕ)) *
          ((((binLengths v).weights i : ℝ) ^ (m - (r : ℕ)) * (1 - u) ^ (m - (r : ℕ))) *
            ∏ b : Fin (placedCount v), ((binLengths v).weights (i.succAbove b) : ℝ) ^
              binSizes v (i.succAbove b))
      _ = (((binLengths v).weights i : ℝ) ^ (r : ℕ) *
            ((binLengths v).weights i : ℝ) ^ (m - (r : ℕ))) *
          (∏ b : Fin (placedCount v), ((binLengths v).weights (i.succAbove b) : ℝ) ^
            binSizes v (i.succAbove b)) * (u ^ (r : ℕ) * (1 - u) ^ (m - (r : ℕ))) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hr_le]
  rw [probCorrectSoFar_eq_multinomial, multinomialWeightReal_def, hmult, hprod,
    probCorrectSoFar_insertEmpty m r hu]
  dsimp only [binInsertScale]; push_cast; ring

/-- The equal-spacing slot index in `Fin n` inside bin `i` of `v` for incoming `x`. -/
def equalSpacingBinSlot {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1))
    (hbin : 0 < binSizes v i) (x : ℝ) : Fin n :=
  let m := binSizes v i - 1
  let u := (x - binBoundaries v i.castSucc) /
    (binBoundaries v i.succ - binBoundaries v i.castSucc)
  ⟨binLoIdx v i + (equalSpacingStrategy.slot m u : ℕ), by
    have hlt := (equalSpacingStrategy.slot m u).isLt
    have hhi := binHiIdx_le_n v i
    have hsz : binSizes v i = binHiIdx v i - binLoIdx v i := binSizes_def v i
    omega⟩

theorem inBin_equalSpacingBinSlot {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1))
    (hbin : 0 < binSizes v i) (x : ℝ) : InBin v i (equalSpacingBinSlot v i hbin x) := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hlt := (equalSpacingStrategy.slot (binSizes v i - 1)
    ((x - binBoundaries v i.castSucc) /
      (binBoundaries v i.succ - binBoundaries v i.castSucc))).isLt
  have hsz : binSizes v i = binHiIdx v i - binLoIdx v i := binSizes_def v i
  dsimp only [equalSpacingBinSlot]; omega

theorem canInsert_equalSpacingBinSlot {n : ℕ} (v : PartialState n)
    {i : Fin (placedCount v + 1)} (hbin : 0 < binSizes v i) {x : ℝ}
    (hx : x ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ)) :
    CanInsert v (equalSpacingBinSlot v i hbin x) x :=
  (canInsert_iff_inBin v (inBin_equalSpacingBinSlot v i hbin x) x).2 hx

private lemma inBin_of_canInsert {n : ℕ} {v : PartialState n} {i : Fin (placedCount v + 1)}
    {k : Fin n} {x : ℝ} (hkx : CanInsert v k x)
    (hx : x ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ)) : InBin v i k := by
  have hk_in := inBin_slotBin_of_none v hkx.1
  have hx_in := (canInsert_iff_inBin v hk_in x).1 hkx
  rcases eq_or_ne (slotBin v k) i with h | hne
  · exact h ▸ hk_in
  · exfalso; exact Set.disjoint_left.1 (Order.pairwiseDisjoint_Ioo_castSucc_succ
      (isStrictIntervalSubdivision_binBoundaries v).isIntervalSubdivision.monotone
      trivial trivial hne) hx_in hx

/-- **General partial-state greedy optimality (Section 3)**: for any partial state `v` and open
bin `i` of size `binSizes v i > 0` containing `x`, placing `x` at `equalSpacingBinSlot v i`
maximizes `probCorrectSoFar` over all valid placement slots `k : Fin n` for `x` in `v`. -/
theorem equalSpacing_maximizes_probCorrectSoFar {n : ℕ} (v : PartialState n)
    (i : Fin (placedCount v + 1)) (hbin : 0 < binSizes v i) {x : ℝ}
    (hx : x ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ))
    (k : Fin n) (hkx : CanInsert v k x) :
    probCorrectSoFar (insertSlot v k x hkx) ≤
      probCorrectSoFar (insertSlot v (equalSpacingBinSlot v i hbin x) x
        (canInsert_equalSpacingBinSlot v hbin hx)) := by
  have hik := inBin_of_canInsert hkx hx
  have hes := inBin_equalSpacingBinSlot v i hbin x
  rw [probCorrectSoFar_insertSlot_eq_scale_mul v hik hkx,
    probCorrectSoFar_insertSlot_eq_scale_mul v hes (canInsert_equalSpacingBinSlot v hbin hx)]
  refine mul_le_mul_of_nonneg_left ?_ (binInsertScale_pos v i).le
  set u := (x - binBoundaries v i.castSucc) /
    (binBoundaries v i.succ - binBoundaries v i.castSucc)
  have hu := mem_Ioo_rescale
    ((isStrictIntervalSubdivision_binBoundaries v).apply_castSucc_lt_succ i) hx
  have hslot_eq : (⟨(equalSpacingBinSlot v i hbin x : ℕ) - binLoIdx v i, by
      have := hes.1; have := hes.2; have hsz := binSizes_def v i; omega⟩ :
        Fin (binSizes v i - 1 + 1)) = equalSpacingStrategy.slot (binSizes v i - 1) u :=
    Fin.ext (by simp [equalSpacingBinSlot, u])
  rw [hslot_eq]; exact equalSpacing_maximizes_probCorrectSoFar_empty (binSizes v i - 1) _ hu

/-! ### Table 1 Partial-State Verification -/

/-- The 20-number partial sequence state from Table 1 (1-based slots `3, 12, 16` filled with
`130/1000`, `573/1000`, `761/1000`). -/
def table1State : PartialState 20 where
  entries i :=
    if i = ⟨2, by decide⟩ then some ((130 : ℝ) / 1000)
    else if i = ⟨11, by decide⟩ then some ((573 : ℝ) / 1000)
    else if i = ⟨15, by decide⟩ then some ((761 : ℝ) / 1000)
    else none
  entries_mem_Ioo {i x} h := by split_ifs at h <;> cases h <;> norm_num
  entries_strictMono {i j x y} hij hx hy := by
    split_ifs at hx <;> split_ifs at hy <;> cases hx <;> cases hy <;>
      first | (norm_num; done) | (subst_vars; exact absurd hij (by decide))

private lemma table1_placedSet :
    placedSet table1State = {⟨2, by decide⟩, ⟨11, by decide⟩, ⟨15, by decide⟩} := by
  ext i; fin_cases i <;> simp [placedSet, table1State]

private lemma table1_placedCount : placedCount table1State = 3 := by
  rw [placedCount, table1_placedSet]; decide

private lemma table1_bin1_facts :
    let i1 : Fin (placedCount table1State + 1) := ⟨1, by rw [table1_placedCount]; decide⟩
    binLoIdx table1State i1 = 3 ∧ binHiIdx table1State i1 = 11 ∧
      binSizes table1State i1 = 8 ∧
      binBoundaries table1State i1.castSucc = (130 : ℝ) / 1000 ∧
      binBoundaries table1State i1.succ = (573 : ℝ) / 1000 := by
  let f : Fin 3 → Fin 20 := ![⟨2, by decide⟩, ⟨11, by decide⟩, ⟨15, by decide⟩]
  have hf_mem : ∀ u : Fin 3, f u ∈ placedSet table1State := fun u ↦ by
    fin_cases u <;> simp [table1_placedSet, f]
  have hf_mono : StrictMono f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f, Fin.lt_def]
  let t0 : Fin (placedCount table1State) := ⟨0, by rw [table1_placedCount]; decide⟩
  let t1 : Fin (placedCount table1State) := ⟨1, by rw [table1_placedCount]; decide⟩
  let i1 : Fin (placedCount table1State + 1) := ⟨1, by rw [table1_placedCount]; decide⟩
  have hp0 : placedPos table1State t0 = ⟨2, by decide⟩ :=
    placedPos_eq_of_mem_strictMono table1_placedCount hf_mem hf_mono _
  have hp1 : placedPos table1State t1 = ⟨11, by decide⟩ :=
    placedPos_eq_of_mem_strictMono table1_placedCount hf_mem hf_mono _
  have hlo : binLoIdx table1State i1 = 3 := by
    rw [show i1 = t0.succ from Fin.ext rfl, binLoIdx_succ, hp0]
  have hhi : binHiIdx table1State i1 = 11 := by
    rw [show i1 = t1.castSucc from Fin.ext rfl, binHiIdx_castSucc, hp1]
  have hbd1 : binBoundaries table1State i1.castSucc = (130 : ℝ) / 1000 := by
    rw [show i1.castSucc = t0.succ.castSucc from Fin.ext rfl, binBoundaries_succ_castSucc,
      placedVal, hp0]; simp [table1State]
  have hbd2 : binBoundaries table1State i1.succ = (573 : ℝ) / 1000 := by
    rw [show i1.succ = t1.succ.castSucc from Fin.ext rfl, binBoundaries_succ_castSucc,
      placedVal, hp1]; simp [table1State]
  exact ⟨hlo, hhi, by rw [binSizes_def, hlo, hhi], hbd1, hbd2⟩

/-- Incoming value `170/1000` fits into 1-based slots `4..11` of `table1State`. -/
theorem table1_canInsert (j : Fin 8) :
    CanInsert table1State ⟨3 + (j : ℕ), by omega⟩ ((170 : ℝ) / 1000) := by
  obtain ⟨hlo, hhi, _, hbd1, hbd2⟩ := table1_bin1_facts
  let i1 : Fin (placedCount table1State + 1) := ⟨1, by rw [table1_placedCount]; decide⟩
  refine (canInsert_iff_inBin table1State (i := i1) ⟨by dsimp; rw [hlo]; omega,
    by dsimp; rw [hhi]; omega⟩ _).2 ?_
  rw [hbd1, hbd2]; constructor <;> norm_num

/-- Along 1-based slots `4, 5, ..., 11` (0-based indices `3, 4, ..., 10`) in Table 1 for incoming
`170/1000`, `probCorrectSoFar` strictly decreases with every rightward shift. -/
theorem table1_slot_strict_decreasing (k : Fin 7) :
    probCorrectSoFar (insertSlot table1State ⟨3 + (k.succ : ℕ), by omega⟩
        ((170 : ℝ) / 1000) (table1_canInsert k.succ)) <
      probCorrectSoFar (insertSlot table1State ⟨3 + (k.castSucc : ℕ), by omega⟩
        ((170 : ℝ) / 1000) (table1_canInsert k.castSucc)) := by
  obtain ⟨hlo, hhi, hsz, hbd1, hbd2⟩ := table1_bin1_facts
  let i1 : Fin (placedCount table1State + 1) := ⟨1, by rw [table1_placedCount]; decide⟩
  have hk1 : InBin table1State i1 ⟨3 + (k.succ : ℕ), by omega⟩ :=
    ⟨by dsimp; rw [hlo]; omega, by dsimp; rw [hhi]; omega⟩
  have hk0 : InBin table1State i1 ⟨3 + (k.castSucc : ℕ), by omega⟩ :=
    ⟨by dsimp; rw [hlo]; omega, by dsimp; rw [hhi]; omega⟩
  rw [probCorrectSoFar_insertSlot_eq_scale_mul table1State hk1 (table1_canInsert k.succ),
    probCorrectSoFar_insertSlot_eq_scale_mul table1State hk0 (table1_canInsert k.castSucc)]
  refine mul_lt_mul_of_pos_left ?_ (binInsertScale_pos table1State i1)
  have hm : binSizes table1State i1 - 1 = 7 := by rw [hsz]
  set u := ((170 : ℝ) / 1000 - binBoundaries table1State i1.castSucc) /
    (binBoundaries table1State i1.succ - binBoundaries table1State i1.castSucc)
  have hu_val : u = (40 : ℝ) / 443 := by dsimp only [u]; rw [hbd1, hbd2]; norm_num
  have hu : u ∈ Ioo (0 : ℝ) 1 := by rw [hu_val]; constructor <;> norm_num
  have hcongr (m' : ℕ) (hm' : m' = 7) : ∀ {a b : ℕ} (ha : a < m' + 1) (hb : b < 8), a = b →
      probCorrectSoFar (insertEmpty m' ⟨a, ha⟩ u hu) =
        probCorrectSoFar (insertEmpty 7 ⟨b, hb⟩ u hu) := by
    intro a b ha hb hab; subst hm'; subst hab; rfl
  rw [hcongr _ hm _ k.succ.isLt (by dsimp; rw [hlo]; omega),
    hcongr _ hm _ k.castSucc.isLt (by dsimp; rw [hlo]; omega)]
  have hnot := (probCorrectSoFar_insertEmpty_le_succ_iff 7 k hu).not
  rw [not_le, not_le] at hnot
  refine hnot.2 ?_; rw [hu_val]
  have : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos (k : ℕ)
  nlinarith

/-- For Table 1 (`130`, `573`, `761` in 1-based slots `3, 12, 16`) and incoming `170/1000`,
1-based slot `4` (0-based index `3`) strictly maximizes `probCorrectSoFar` over every other
valid placement slot (and in particular over 1-based slots `5..11`). -/
theorem table1_slot4_maximizes (k : Fin 20)
    (hkx : CanInsert table1State k ((170 : ℝ) / 1000)) (hk_ne : k ≠ ⟨3, by decide⟩) :
    probCorrectSoFar (insertSlot table1State k ((170 : ℝ) / 1000) hkx) <
      probCorrectSoFar (insertSlot table1State ⟨3, by decide⟩ ((170 : ℝ) / 1000)
        (table1_canInsert 0)) := by
  obtain ⟨hlo, hhi, _, hbd1, hbd2⟩ := table1_bin1_facts
  let i1 : Fin (placedCount table1State + 1) := ⟨1, by rw [table1_placedCount]; decide⟩
  have hik := inBin_of_canInsert hkx (by rw [hbd1, hbd2]; constructor <;> norm_num :
    (170 : ℝ) / 1000 ∈
      Ioo (binBoundaries table1State i1.castSucc) (binBoundaries table1State i1.succ))
  have hk_range : 4 ≤ (k : ℕ) ∧ (k : ℕ) ≤ 10 := by
    have h1 := hik.1; have h2 := hik.2; rw [hlo] at h1; rw [hhi] at h2
    have h3 := Fin.val_ne_of_ne hk_ne; dsimp only at h3; omega
  have hchain : ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hm7 : m ≤ 7)
      (hm : CanInsert table1State ⟨3 + m, by omega⟩ ((170 : ℝ) / 1000)),
      probCorrectSoFar (insertSlot table1State ⟨3 + m, by omega⟩ ((170 : ℝ) / 1000) hm) <
        probCorrectSoFar (insertSlot table1State ⟨3, by decide⟩ ((170 : ℝ) / 1000)
          (table1_canInsert 0)) := by
    intro m hm1 hm7 hm; revert hm1 hm7 hm
    induction m with
    | zero => intro hm1; omega
    | succ m ih =>
      intro hm1 hm7 hm
      have hstep := table1_slot_strict_decreasing ⟨m, by omega⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm1) with rfl | hm_pos
      · exact hstep
      · exact hstep.trans (ih hm_pos (by omega) _)
  have hslot_eq : (⟨3 + ((k : ℕ) - 3), by omega⟩ : Fin 20) = k := Fin.ext (by dsimp; omega)
  have hfinal := hchain ((k : ℕ) - 3) (by omega) (by omega) (hslot_eq ▸ hkx)
  convert hfinal using 2; congr 1; exact hslot_eq.symm

end Papers.arxiv_2311_16084
