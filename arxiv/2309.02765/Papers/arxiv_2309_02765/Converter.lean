module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Sonja Linghui Shan, "A
   General Approach to Proving Properties of Fibonacci Representations via Automata Theory",
   arXiv:2309.02765, https://arxiv.org/abs/2309.02765, DOI:
   https://doi.org/10.4204/EPTCS.386.18. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02765.Defs
public import Mathlib.Computability.DFA
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod

import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Fibonacci Rewriting, Converter Automata, and Addition DFA

Formalizes Proposition 2 (`main.tex:262-274`), Berstel's converter DFA `C` (`fcanon`,
`main.tex:276-298`), the signed converter DFAs `fcanon2` and `fcanon2_neg`
(`main.tex:490-501, 587-595`), and the Fibonacci addition DFA powering Theorem 1.

## Main definitions

- `Papers.arxiv_2309_02765.rewrite011Step`,
  `Papers.arxiv_2309_02765.normalizeToZeckendorf`: left-to-right `011 → 100` normalization
  algorithm (Proposition 2).
- `Papers.arxiv_2309_02765.FibCarry`, `Papers.arxiv_2309_02765.fibZeroSumDFA`:
  bounded-carry finite automaton deciding `[w]_F = 0` for any integer digit bound `M`.
- `Papers.arxiv_2309_02765.zeckendorfDFA`: 3-state DFA recognizing Zeckendorf words.
- `Papers.arxiv_2309_02765.fcanonDFA`: converter DFA `C` for binary Fibonacci representations.
- `Papers.arxiv_2309_02765.fibAddDFA`: Fibonacci addition DFA recognizing `x + y = z`.
- `Papers.arxiv_2309_02765.posDigits`, `Papers.arxiv_2309_02765.negDigits`,
  `Papers.arxiv_2309_02765.fcanon2DFA`, `Papers.arxiv_2309_02765.fcanon2NegDFA`:
  positive/negative digit selectors and signed converter DFAs.

## Main results

- `Papers.arxiv_2309_02765.fibVal_normalizeToZeckendorf`,
  `Papers.arxiv_2309_02765.isZeckendorfWord_normalizeToZeckendorf`: Proposition 2.
- `Papers.arxiv_2309_02765.mem_fibZeroSumDFA_accepts_iff`: exactness of the bounded-carry
  Fibonacci zero-sum automaton via golden-ratio invariants.
- `Papers.arxiv_2309_02765.mem_fcanonDFA_accepts_iff`,
  `Papers.arxiv_2309_02765.mem_fibAddDFA_accepts_iff`,
  `Papers.arxiv_2309_02765.mem_fcanon2DFA_accepts_iff`,
  `Papers.arxiv_2309_02765.mem_fcanon2NegDFA_accepts_iff`.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Proposition 2: Left-to-right `011 → 100` normalization -/

/-- Perform one left-to-right scan replacing the leftmost occurrence of `011` with `100`
(Proposition 2, `main.tex:262-267`). Returns `none` when no `011` occurs. -/
@[expose]
def rewrite011Step : List Bool → Option (List Bool)
  | false :: true :: true :: xs => some (true :: false :: false :: xs)
  | b :: xs => (rewrite011Step xs).map (b :: ·)
  | [] => none

private theorem rewrite011Step_cons_step {b : Bool} {xs : List Bool}
    (hnot : ¬ (b = false ∧ ∃ ys, xs = true :: true :: ys)) :
    rewrite011Step (b :: xs) = (rewrite011Step xs).map (b :: ·) := by
  cases b with
  | true => rfl
  | false =>
    cases xs with
    | nil => rfl
    | cons c cs =>
      cases c with
      | false => rfl
      | true =>
        cases cs with
        | nil => rfl
        | cons d ds =>
          cases d with
          | false => rfl
          | true => exact False.elim (hnot ⟨rfl, ds, rfl⟩)

/-- Combined invariants of a single `011 → 100` rewrite step (`main.tex:270-271`):
preserves length, preserves `[w]_F`, and lowers the number of `1`s by exactly `1`. -/
theorem rewrite011Step_spec : ∀ {w w' : List Bool},
    rewrite011Step w = some w' →
      w'.length = w.length ∧ fibVal w' = fibVal w ∧ w'.count true + 1 = w.count true := by
  intro w
  induction w with
  | nil =>
    intro w' h
    simp [rewrite011Step] at h
  | cons b xs ih =>
    intro w' h
    by_cases h011 : b = false ∧ ∃ ys, xs = true :: true :: ys
    · obtain ⟨rfl, ys, rfl⟩ := h011
      simp only [rewrite011Step, Option.some.injEq] at h
      subst h
      refine ⟨rfl, ?_, by simp⟩
      simp only [fibVal_cons_true, fibVal_cons_false, List.length_cons]
      have hfib : Nat.fib (ys.length + 1 + 1 + 2) =
          Nat.fib (ys.length + 2) + Nat.fib (ys.length + 1 + 2) := by
        have hidx : ys.length + 1 + 1 + 2 = (ys.length + 2) + 2 := by omega
        have hidx2 : ys.length + 2 + 1 = ys.length + 1 + 2 := by omega
        rw [hidx, Nat.fib_add_two, hidx2]
      omega
    · rw [rewrite011Step_cons_step h011, Option.map_eq_some_iff] at h
      obtain ⟨ys, hys, rfl⟩ := h
      obtain ⟨hlen, hval, hcnt⟩ := ih hys
      refine ⟨by simp [hlen], ?_, ?_⟩
      · cases b <;> simp [hlen, hval]
      · cases b <;> simp <;> omega

/-- A `011 → 100` replacement preserves string length. -/
theorem rewrite011Step_length {w w' : List Bool} (h : rewrite011Step w = some w') :
    w'.length = w.length :=
  (rewrite011Step_spec h).1

/-- Each `011 → 100` replacement preserves `[w]_F` (`main.tex:270`). -/
theorem rewrite011Step_fibVal {w w' : List Bool} (h : rewrite011Step w = some w') :
    fibVal w' = fibVal w :=
  (rewrite011Step_spec h).2.1

/-- Each `011 → 100` replacement lowers the number of `1`s by exactly `1` (`main.tex:271`). -/
theorem rewrite011Step_count_true {w w' : List Bool} (h : rewrite011Step w = some w') :
    w'.count true + 1 = w.count true :=
  (rewrite011Step_spec h).2.2

/-- A string with no `011` is either a valid Zeckendorf word or begins with `11`. -/
theorem isZeckendorfWord_or_prefix_true_true : ∀ {w : List Bool},
    rewrite011Step w = none → IsZeckendorfWord w ∨ ∃ xs, w = true :: true :: xs := by
  intro w
  induction w with
  | nil => intro _; exact .inl isZeckendorfWord_nil
  | cons b xs ih =>
    intro h
    by_cases h011 : b = false ∧ ∃ ys, xs = true :: true :: ys
    · obtain ⟨rfl, ys, rfl⟩ := h011
      simp [rewrite011Step] at h
    · rw [rewrite011Step_cons_step h011, Option.map_eq_none_iff] at h
      rcases ih h with hzk | ⟨ys, rfl⟩
      · cases b with
        | false => exact .inl ((isZeckendorfWord_cons_false xs).mpr hzk)
        | true =>
          cases xs with
          | nil => exact .inl (isZeckendorfWord_singleton true)
          | cons c cs =>
            cases c with
            | false =>
              exact .inl ((isZeckendorfWord_cons_true_false cs).mpr
                ((isZeckendorfWord_cons_false cs).mp hzk))
            | true => exact .inr ⟨cs, rfl⟩
      · cases b with
        | false => exact False.elim (h011 ⟨rfl, ys, rfl⟩)
        | true => exact .inr ⟨true :: ys, rfl⟩

/-- Iteratively apply `rewrite011Step` until no `011` remains, terminating because the count of `1`s
strictly decreases at every step. -/
@[expose]
def normalizeToZeckendorfAux (w : List Bool) : List Bool :=
  match h : rewrite011Step w with
  | none => w
  | some w' =>
    have : w'.count true < w.count true := by
      have := rewrite011Step_count_true h
      omega
    normalizeToZeckendorfAux w'
termination_by w.count true

/-- Convert any binary string `x` to a Zeckendorf representation by prepending `0` and
successively replacing `011` with `100` (Proposition 2, `main.tex:262-267`). -/
@[expose]
def normalizeToZeckendorf (x : List Bool) : List Bool :=
  normalizeToZeckendorfAux (false :: x)

private theorem normalizeToZeckendorfAux_spec (w : List Bool) :
    (normalizeToZeckendorfAux w).length = w.length ∧
    fibVal (normalizeToZeckendorfAux w) = fibVal w ∧
    rewrite011Step (normalizeToZeckendorfAux w) = none := by
  induction hn : w.count true using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    unfold normalizeToZeckendorfAux
    split
    · rename_i hnone
      exact ⟨rfl, rfl, hnone⟩
    · rename_i w' hsome
      have hcnt : w'.count true < k := by
        have := rewrite011Step_count_true hsome
        omega
      obtain ⟨hlen, hval, hnone⟩ := ih (w'.count true) hcnt w' rfl
      exact ⟨hlen.trans (rewrite011Step_length hsome),
        hval.trans (rewrite011Step_fibVal hsome), hnone⟩

/-- **Proposition 2 (value preservation, `main.tex:262-274`)**: `normalizeToZeckendorf x` has the
same Fibonacci value as `x`. -/
theorem fibVal_normalizeToZeckendorf (x : List Bool) :
    fibVal (normalizeToZeckendorf x) = fibVal x := by
  have ⟨_, hval, _⟩ := normalizeToZeckendorfAux_spec (false :: x)
  simpa only [normalizeToZeckendorf, fibVal_cons_false] using hval

/-- `normalizeToZeckendorf x` has length `x.length + 1`. -/
theorem length_normalizeToZeckendorf (x : List Bool) :
    (normalizeToZeckendorf x).length = x.length + 1 := by
  have ⟨hlen, _, _⟩ := normalizeToZeckendorfAux_spec (false :: x)
  simpa only [normalizeToZeckendorf, List.length_cons] using hlen

/-- **Proposition 2 (Zeckendorf output, `main.tex:262-274`)**: `normalizeToZeckendorf x` is a
valid Zeckendorf representation (contains no `11`). -/
theorem isZeckendorfWord_normalizeToZeckendorf (x : List Bool) :
    IsZeckendorfWord (normalizeToZeckendorf x) := by
  have ⟨hlen, hval, hnone⟩ := normalizeToZeckendorfAux_spec (false :: x)
  rcases isZeckendorfWord_or_prefix_true_true hnone with hzk | ⟨ys, hys⟩
  · exact hzk
  · exfalso
    have hlt : fibVal (normalizeToZeckendorfAux (false :: x)) < Nat.fib (x.length + 3) := by
      rw [hval, fibVal_cons_false]
      exact fibVal_lt_fib_add_three x
    have hlen_ys : ys.length + 2 = x.length + 1 := by
      rw [hys] at hlen
      simpa using hlen
    have hge : Nat.fib (x.length + 3) ≤ fibVal (normalizeToZeckendorfAux (false :: x)) := by
      rw [hys, fibVal_cons_true, fibVal_cons_true, List.length_cons]
      have hfib : Nat.fib (x.length + 3) =
          Nat.fib (ys.length + 2) + Nat.fib (ys.length + 1 + 2) := by
        have hidx : x.length + 3 = (ys.length + 2) + 2 := by omega
        have hidx2 : ys.length + 2 + 1 = ys.length + 1 + 2 := by omega
        rw [hidx, Nat.fib_add_two, hidx2]
      omega
    omega

/-- **Proposition 2 (equivalence to canonical Zeckendorf)**: `normalizeToZeckendorf x` agrees with
`(fibVal x)_F` up to leading zeros. -/
theorem equalUpToLeadingZeros_normalizeToZeckendorf (x : List Bool) :
    EqualUpToLeadingZeros (normalizeToZeckendorf x) (zeckendorfWord (fibVal x)) := by
  have h := equalUpToLeadingZeros_zeckendorfWord (isZeckendorfWord_normalizeToZeckendorf x)
  rwa [fibVal_normalizeToZeckendorf] at h

/-! ## Bounded-carry Fibonacci zero-sum automaton -/

/-- Bounded two-register carry state `(p, q)` with `|p|, |q| ≤ 3 * M` tracking
`(fibValℤ, fibShiftℤ)` for words with digits in `[-M, M]`. -/
@[ext]
structure FibCarry (M : ℕ) : Type where
  /-- Current Fibonacci prefix value `P(u) = [u]_F`. -/
  val : ℤ
  /-- Shifted Fibonacci prefix value `Q(u)`. -/
  shift : ℤ
  /-- Bound `|val| ≤ 3 * M`. -/
  abs_val_le : |val| ≤ 3 * (M : ℤ)
  /-- Bound `|shift| ≤ 3 * M`. -/
  abs_shift_le : |shift| ≤ 3 * (M : ℤ)
  deriving DecidableEq

/-- The zero carry state `(0, 0)`. -/
@[expose]
def FibCarry.zero (M : ℕ) : FibCarry M where
  val := 0
  shift := 0
  abs_val_le := by simp
  abs_shift_le := by simp

instance FibCarry.instInhabited (M : ℕ) : Inhabited (FibCarry M) := ⟨FibCarry.zero M⟩

/-- Finite-type instance on `FibCarry M` via `Fin (6 * M + 1) × Fin (6 * M + 1)`. -/
instance FibCarry.instFintype (M : ℕ) : Fintype (FibCarry M) :=
  Fintype.ofEquiv (Fin (6 * M + 1) × Fin (6 * M + 1))
    { toFun := fun pq ↦
        ⟨(pq.1.val : ℤ) - 3 * (M : ℤ), (pq.2.val : ℤ) - 3 * (M : ℤ),
          abs_le.mpr ⟨by omega, by have := pq.1.isLt; omega⟩,
          abs_le.mpr ⟨by omega, by have := pq.2.isLt; omega⟩⟩
      invFun := fun c ↦
        (⟨(c.val + 3 * (M : ℤ)).toNat, by have := abs_le.mp c.abs_val_le; omega⟩,
         ⟨(c.shift + 3 * (M : ℤ)).toNat, by have := abs_le.mp c.abs_shift_le; omega⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        ext <;> simp
      right_inv := fun c ↦ by
        have h1 := abs_le.mp c.abs_val_le
        have h2 := abs_le.mp c.abs_shift_le
        ext <;> dsimp only <;> omega }

/-- Golden-ratio contracting invariant: for any word `u` with digits in `[-M, M]`,
`|P(u) * ψ + Q(u)| ≤ M`. -/
private theorem abs_goldenConj_combo_le (M : ℕ) : ∀ (u : List ℤ), (∀ d ∈ u, |d| ≤ (M : ℤ)) →
    |(fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)| ≤ (M : ℝ) := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro _
    simp only [fibValℤ_nil, fibShiftℤ_nil, Int.cast_zero, zero_mul, add_zero, abs_zero]
    positivity
  | append_singleton u d ih =>
    intro hbd
    have hu : ∀ a ∈ u, |a| ≤ (M : ℤ) := fun a ha ↦ hbd a (by simp [ha])
    have hd_int : |d| ≤ (M : ℤ) := hbd d (by simp)
    have hd : |(d : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hd_int
    have hih := ih hu
    have hsq : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
    have hstep :
        (fibValℤ (u ++ [d]) : ℝ) * Real.goldenConj + (fibShiftℤ (u ++ [d]) : ℝ) =
        Real.goldenConj * ((fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)) +
          (d : ℝ) * Real.goldenConj ^ 2 := by
      rw [fibValℤ_append_singleton, fibShiftℤ_append_singleton]
      push_cast
      calc
        ((fibValℤ u : ℝ) + (fibShiftℤ u : ℝ) + (d : ℝ)) * Real.goldenConj +
            ((fibValℤ u : ℝ) + (d : ℝ))
          = (fibValℤ u : ℝ) * (Real.goldenConj + 1) + (fibShiftℤ u : ℝ) * Real.goldenConj +
              (d : ℝ) * (Real.goldenConj + 1) := by ring
        _ = (fibValℤ u : ℝ) * Real.goldenConj ^ 2 + (fibShiftℤ u : ℝ) * Real.goldenConj +
              (d : ℝ) * Real.goldenConj ^ 2 := by rw [← hsq]
        _ = Real.goldenConj * ((fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)) +
              (d : ℝ) * Real.goldenConj ^ 2 := by ring
    rw [hstep]
    have hpsi_neg : Real.goldenConj < 0 := Real.goldenConj_neg
    have hpsi_abs : |Real.goldenConj| = -Real.goldenConj := abs_of_neg hpsi_neg
    calc
      |Real.goldenConj * ((fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)) +
          (d : ℝ) * Real.goldenConj ^ 2|
        ≤ |Real.goldenConj * ((fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ))| +
            |(d : ℝ) * Real.goldenConj ^ 2| := abs_add_le _ _
      _ = |Real.goldenConj| * |(fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)| +
            |(d : ℝ)| * |Real.goldenConj ^ 2| := by rw [abs_mul, abs_mul]
      _ = (-Real.goldenConj) * |(fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)| +
            |(d : ℝ)| * Real.goldenConj ^ 2 := by
          rw [hpsi_abs, abs_of_nonneg (sq_nonneg Real.goldenConj)]
      _ ≤ (-Real.goldenConj) * (M : ℝ) + (M : ℝ) * Real.goldenConj ^ 2 := by
          nlinarith [sq_nonneg Real.goldenConj]
      _ = (M : ℝ) := by nlinarith

/-- Golden-ratio expanding invariant: once `|P(u) * φ + Q(u)| > M * φ ^ 3`, appending digits in
`[-M, M]` keeps the quantity strictly above `M * φ ^ 3`. -/
private theorem goldenRatio_combo_gt_of_append (M : ℕ) (u v : List ℤ)
    (hv : ∀ d ∈ v, |d| ≤ (M : ℤ))
    (hu : (M : ℝ) * Real.goldenRatio ^ 3 <
      |(fibValℤ u : ℝ) * Real.goldenRatio + (fibShiftℤ u : ℝ)|) :
    (M : ℝ) * Real.goldenRatio ^ 3 <
      |(fibValℤ (u ++ v) : ℝ) * Real.goldenRatio + (fibShiftℤ (u ++ v) : ℝ)| := by
  induction v using List.reverseRecOn with
  | nil => simpa using hu
  | append_singleton v d ih =>
    have hv' : ∀ a ∈ v, |a| ≤ (M : ℤ) := fun a ha ↦ hv a (by simp [ha])
    have hd_int : |d| ≤ (M : ℤ) := hv d (by simp)
    have hd : |(d : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hd_int
    have hih := ih hv'
    rw [← List.append_assoc]
    have hphi_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hstep :
        (fibValℤ ((u ++ v) ++ [d]) : ℝ) * Real.goldenRatio + (fibShiftℤ ((u ++ v) ++ [d]) : ℝ) =
        Real.goldenRatio * ((fibValℤ (u ++ v) : ℝ) * Real.goldenRatio + (fibShiftℤ (u ++ v) : ℝ)) +
          (d : ℝ) * Real.goldenRatio ^ 2 := by
      rw [fibValℤ_append_singleton, fibShiftℤ_append_singleton]
      push_cast
      calc
        ((fibValℤ (u ++ v) : ℝ) + (fibShiftℤ (u ++ v) : ℝ) + (d : ℝ)) * Real.goldenRatio +
            ((fibValℤ (u ++ v) : ℝ) + (d : ℝ))
          = (fibValℤ (u ++ v) : ℝ) * (Real.goldenRatio + 1) +
              (fibShiftℤ (u ++ v) : ℝ) * Real.goldenRatio + (d : ℝ) * (Real.goldenRatio + 1) := by
            ring
        _ = (fibValℤ (u ++ v) : ℝ) * Real.goldenRatio ^ 2 +
              (fibShiftℤ (u ++ v) : ℝ) * Real.goldenRatio + (d : ℝ) * Real.goldenRatio ^ 2 := by
            rw [← hphi_sq]
        _ = Real.goldenRatio *
              ((fibValℤ (u ++ v) : ℝ) * Real.goldenRatio + (fibShiftℤ (u ++ v) : ℝ)) +
              (d : ℝ) * Real.goldenRatio ^ 2 := by ring
    rw [hstep]
    have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have htri :
        |Real.goldenRatio * ((fibValℤ (u ++ v) : ℝ) * Real.goldenRatio +
            (fibShiftℤ (u ++ v) : ℝ))| - |(d : ℝ) * Real.goldenRatio ^ 2| ≤
        |Real.goldenRatio * ((fibValℤ (u ++ v) : ℝ) * Real.goldenRatio +
            (fibShiftℤ (u ++ v) : ℝ)) + (d : ℝ) * Real.goldenRatio ^ 2| := by
      have := abs_sub_abs_le_abs_sub
        (Real.goldenRatio * ((fibValℤ (u ++ v) : ℝ) * Real.goldenRatio + (fibShiftℤ (u ++ v) : ℝ)))
        (-(d : ℝ) * Real.goldenRatio ^ 2)
      simpa [sub_neg_eq_add, neg_mul, abs_neg] using this
    rw [abs_mul, abs_mul, abs_of_pos hphi_pos, abs_of_nonneg (sq_nonneg Real.goldenRatio)] at htri
    have h1 : Real.goldenRatio * ((M : ℝ) * Real.goldenRatio ^ 3) <
        Real.goldenRatio * |(fibValℤ (u ++ v) : ℝ) * Real.goldenRatio +
          (fibShiftℤ (u ++ v) : ℝ)| :=
      mul_lt_mul_of_pos_left hih hphi_pos
    have h2 : |(d : ℝ)| * Real.goldenRatio ^ 2 ≤ (M : ℝ) * Real.goldenRatio ^ 2 :=
      mul_le_mul_of_nonneg_right hd (sq_nonneg Real.goldenRatio)
    have h3 : (M : ℝ) * Real.goldenRatio ^ 3 =
        Real.goldenRatio * ((M : ℝ) * Real.goldenRatio ^ 3) - (M : ℝ) * Real.goldenRatio ^ 2 := by
      calc
        (M : ℝ) * Real.goldenRatio ^ 3
          = (M : ℝ) * Real.goldenRatio ^ 2 * Real.goldenRatio := by ring
        _ = (M : ℝ) * Real.goldenRatio ^ 2 * (Real.goldenRatio ^ 2 - 1) := by rw [hphi_sq]; ring
        _ = Real.goldenRatio * ((M : ℝ) * Real.goldenRatio ^ 3) -
              (M : ℝ) * Real.goldenRatio ^ 2 := by ring
    linarith

/-- If a word `u ++ v` with digits in `[-M, M]` evaluates to `0`, then the prefix carry
`(P(u), Q(u))` satisfies `|P(u)| ≤ 3 * M` and `|Q(u)| ≤ 3 * M`. -/
theorem fibCarry_bounds_of_prefix_zero (M : ℕ) (u v : List ℤ)
    (hbd : ∀ d ∈ u ++ v, |d| ≤ (M : ℤ)) (hzero : fibValℤ (u ++ v) = 0) :
    |fibValℤ u| ≤ 3 * (M : ℤ) ∧ |fibShiftℤ u| ≤ 3 * (M : ℤ) := by
  have hu_bd : ∀ d ∈ u, |d| ≤ (M : ℤ) := fun d hd ↦ hbd d (by simp [hd])
  have hv_bd : ∀ d ∈ v, |d| ≤ (M : ℤ) := fun d hd ↦ hbd d (by simp [hd])
  have hLs_u : |(fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)| ≤ (M : ℝ) :=
    abs_goldenConj_combo_le M u hu_bd
  have hLs_uv : |(fibValℤ (u ++ v) : ℝ) * Real.goldenConj + (fibShiftℤ (u ++ v) : ℝ)| ≤ (M : ℝ) :=
    abs_goldenConj_combo_le M (u ++ v) hbd
  have hL_u : |(fibValℤ u : ℝ) * Real.goldenRatio + (fibShiftℤ u : ℝ)| ≤
      (M : ℝ) * Real.goldenRatio ^ 3 := by
    by_contra hgt
    push Not at hgt
    have hgt_uv := goldenRatio_combo_gt_of_append M u v hv_bd hgt
    rw [hzero] at hgt_uv hLs_uv
    simp only [Int.cast_zero, zero_mul, zero_add] at hgt_uv hLs_uv
    have hphi3 : (1 : ℝ) ≤ Real.goldenRatio ^ 3 := one_le_pow₀ Real.one_lt_goldenRatio.le
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith
  have hsqrt5_lt73 : Real.sqrt 5 < 7 / 3 := by nlinarith
  have hdiff : Real.goldenRatio - Real.goldenConj = Real.sqrt 5 :=
    Real.goldenRatio_sub_goldenConj
  have hphi_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hphi_eq : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  have hpsi_eq : Real.goldenConj = (1 - Real.sqrt 5) / 2 := rfl
  have hphi3_eq : Real.goldenRatio ^ 3 + 1 = 3 + Real.sqrt 5 := by
    calc
      Real.goldenRatio ^ 3 + 1 = Real.goldenRatio * Real.goldenRatio ^ 2 + 1 := by ring
      _ = Real.goldenRatio * (Real.goldenRatio + 1) + 1 := by rw [hphi_sq]
      _ = Real.goldenRatio ^ 2 + Real.goldenRatio + 1 := by ring
      _ = (Real.goldenRatio + 1) + Real.goldenRatio + 1 := by rw [hphi_sq]
      _ = 3 + Real.sqrt 5 := by rw [hphi_eq]; ring
  have hp_real : |(fibValℤ u : ℝ)| ≤ 3 * (M : ℝ) := by
    have h1 : Real.sqrt 5 * |(fibValℤ u : ℝ)| =
        |((fibValℤ u : ℝ) * Real.goldenRatio + (fibShiftℤ u : ℝ)) -
         ((fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ))| := by
      have heq : ((fibValℤ u : ℝ) * Real.goldenRatio + (fibShiftℤ u : ℝ)) -
          ((fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)) =
          Real.sqrt 5 * (fibValℤ u : ℝ) := by
        calc
          ((fibValℤ u : ℝ) * Real.goldenRatio + (fibShiftℤ u : ℝ)) -
              ((fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ))
            = (Real.goldenRatio - Real.goldenConj) * (fibValℤ u : ℝ) := by ring
          _ = Real.sqrt 5 * (fibValℤ u : ℝ) := by rw [hdiff]
      rw [heq, abs_mul, abs_of_pos hsqrt5_pos]
    have h2 : |((fibValℤ u : ℝ) * Real.goldenRatio + (fibShiftℤ u : ℝ)) -
        ((fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ))| ≤
        (M : ℝ) * (Real.goldenRatio ^ 3 + 1) := by
      calc
        |((fibValℤ u : ℝ) * Real.goldenRatio + (fibShiftℤ u : ℝ)) -
            ((fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ))|
          ≤ |(fibValℤ u : ℝ) * Real.goldenRatio + (fibShiftℤ u : ℝ)| +
              |(fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)| := abs_sub _ _
        _ ≤ (M : ℝ) * Real.goldenRatio ^ 3 + (M : ℝ) := by linarith
        _ = (M : ℝ) * (Real.goldenRatio ^ 3 + 1) := by ring
    have h3 : 3 + Real.sqrt 5 ≤ 3 * Real.sqrt 5 := by linarith
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have hq_real : |(fibShiftℤ u : ℝ)| ≤ 3 * (M : ℝ) := by
    have hpsi_neg : Real.goldenConj < 0 := Real.goldenConj_neg
    have hpsi_bound : -Real.goldenConj < 2 / 3 := by linarith
    have h1 : |(fibShiftℤ u : ℝ)| ≤
        |(fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)| +
        |(fibValℤ u : ℝ)| * (-Real.goldenConj) := by
      calc
        |(fibShiftℤ u : ℝ)|
          = |((fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)) -
              (fibValℤ u : ℝ) * Real.goldenConj| := by ring_nf
        _ ≤ |(fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)| +
              |(fibValℤ u : ℝ) * Real.goldenConj| := abs_sub _ _
        _ = |(fibValℤ u : ℝ) * Real.goldenConj + (fibShiftℤ u : ℝ)| +
              |(fibValℤ u : ℝ)| * (-Real.goldenConj) := by
            rw [abs_mul, abs_of_neg hpsi_neg]
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  exact ⟨by exact_mod_cast hp_real, by exact_mod_cast hq_real⟩

/-- Bounded-carry DFA deciding `[w]_F = 0` for integer digit strings with digits in `[-M, M]`. -/
@[expose]
def fibZeroSumDFA (M : ℕ) : DFA ℤ (Option (FibCarry M)) where
  step s d :=
    match s with
    | none => none
    | some c =>
      let p' := c.val + c.shift + d
      let q' := c.val + d
      if h : |p'| ≤ 3 * (M : ℤ) ∧ |q'| ≤ 3 * (M : ℤ) then
        some ⟨p', q', h.1, h.2⟩
      else
        none
  start := some (FibCarry.zero M)
  accept := {s | ∃ c, s = some c ∧ c.val = 0}

instance instDecidablePredFibZeroSumDFAAccept (M : ℕ) :
    DecidablePred (· ∈ (fibZeroSumDFA M).accept) := fun s ↦ by
  cases s with
  | none => exact isFalse (by simp [fibZeroSumDFA])
  | some c =>
    change Decidable (∃ c', some c = some c' ∧ c'.val = 0)
    exact decidable_of_iff (c.val = 0) (by simp)

/-- Whenever `(fibZeroSumDFA M).eval u = some c`, `c` tracks `(fibValℤ u, fibShiftℤ u)`. -/
theorem fibZeroSumDFA_eval_some {M : ℕ} {u : List ℤ} {c : FibCarry M}
    (h : (fibZeroSumDFA M).eval u = some c) :
    c.val = fibValℤ u ∧ c.shift = fibShiftℤ u := by
  induction u using List.reverseRecOn generalizing c with
  | nil =>
    simp only [DFA.eval_nil, fibZeroSumDFA, Option.some.injEq] at h
    subst h
    simp [FibCarry.zero]
  | append_singleton u d ih =>
    rw [DFA.eval_append_singleton] at h
    cases hu : (fibZeroSumDFA M).eval u with
    | none =>
      rw [hu] at h
      simp [fibZeroSumDFA] at h
    | some c0 =>
      rw [hu] at h
      obtain ⟨hv0, hs0⟩ := ih hu
      simp only [fibZeroSumDFA] at h
      split_ifs at h with hbd
      simp only [Option.some.injEq] at h
      subst h
      dsimp only
      rw [fibValℤ_append_singleton, fibShiftℤ_append_singleton, hv0, hs0]
      exact ⟨rfl, rfl⟩

/-- If every prefix of `w` stays within `|P(u)|, |Q(u)| ≤ 3 * M`, then `(fibZeroSumDFA M).eval w`
reaches `some` with value `fibValℤ w`. -/
theorem fibZeroSumDFA_eval_of_prefix_bounds {M : ℕ} (w : List ℤ)
    (hpre : ∀ u v, u ++ v = w → |fibValℤ u| ≤ 3 * (M : ℤ) ∧ |fibShiftℤ u| ≤ 3 * (M : ℤ)) :
    ∃ c : FibCarry M,
      (fibZeroSumDFA M).eval w = some c ∧ c.val = fibValℤ w ∧ c.shift = fibShiftℤ w := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨FibCarry.zero M, rfl, rfl, rfl⟩
  | append_singleton u d ih =>
    have hpre_u : ∀ u1 v1, u1 ++ v1 = u →
        |fibValℤ u1| ≤ 3 * (M : ℤ) ∧ |fibShiftℤ u1| ≤ 3 * (M : ℤ) := by
      intro u1 v1 huv
      exact hpre u1 (v1 ++ [d]) (by rw [← List.append_assoc, huv])
    obtain ⟨c0, hc0, hv0, hs0⟩ := ih hpre_u
    have hbd_all := hpre (u ++ [d]) [] (by simp)
    rw [fibValℤ_append_singleton, fibShiftℤ_append_singleton, ← hv0, ← hs0] at hbd_all
    refine ⟨⟨c0.val + c0.shift + d, c0.val + d, hbd_all.1, hbd_all.2⟩, ?_, ?_, ?_⟩
    · rw [DFA.eval_append_singleton, hc0]
      simp [fibZeroSumDFA, hbd_all.1, hbd_all.2]
    · dsimp only
      rw [fibValℤ_append_singleton, hv0, hs0]
    · dsimp only
      rw [fibShiftℤ_append_singleton, hv0]

/-- **Exactness of `fibZeroSumDFA M`**: for any integer digit word `w` with all digits in `[-M, M]`,
`fibZeroSumDFA M` accepts `w` iff `[w]_F = 0`. -/
theorem mem_fibZeroSumDFA_accepts_iff {M : ℕ} {w : List ℤ} (hbd : ∀ d ∈ w, |d| ≤ (M : ℤ)) :
    w ∈ (fibZeroSumDFA M).accepts ↔ fibValℤ w = 0 := by
  rw [DFA.mem_accepts]
  constructor
  · rintro ⟨c, hc, hval⟩
    obtain ⟨hcv, _⟩ := fibZeroSumDFA_eval_some hc
    omega
  · intro hzero
    have hpre : ∀ u v, u ++ v = w →
        |fibValℤ u| ≤ 3 * (M : ℤ) ∧ |fibShiftℤ u| ≤ 3 * (M : ℤ) := by
      intro u v huv
      subst huv
      exact fibCarry_bounds_of_prefix_zero M u v hbd hzero
    obtain ⟨c, hc, hv, _⟩ := fibZeroSumDFA_eval_of_prefix_bounds w hpre
    exact ⟨c, hc, hv.trans hzero⟩

/-! ## Zeckendorf 3-state DFA, Berstel's converter `C` (`fcanon`), addition DFA, and `fcanon2` -/

/-- Exact 3-state DFA recognizing valid Zeckendorf binary strings (no `11`, `main.tex:806`):
state `0` = previous digit not `1`, state `1` = previous digit `1`, state `2` = dead (`11` seen). -/
@[expose]
def zeckendorfDFA : DFA Bool (Fin 3) where
  step s b :=
    match s.val, b with
    | 0, false => 0
    | 0, true => 1
    | 1, false => 0
    | 1, true => 2
    | _, _ => 2
  start := 0
  accept := {s | s.val ≠ 2}

instance instDecidablePredZeckendorfDFAAccept : DecidablePred (· ∈ zeckendorfDFA.accept) :=
  fun s ↦ inferInstanceAs (Decidable (s.val ≠ 2))

private theorem zeckendorfDFA_evalFrom_two (w : List Bool) :
    zeckendorfDFA.evalFrom 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    rw [DFA.evalFrom_cons]
    cases b <;> exact ih

private theorem zeckendorfDFA_evalFrom_spec (w : List Bool) :
    ((zeckendorfDFA.evalFrom 0 w).val ≠ 2 ↔ IsZeckendorfWord w) ∧
    ((zeckendorfDFA.evalFrom 1 w).val ≠ 2 ↔ IsZeckendorfWord (true :: w)) := by
  induction w with
  | nil => simp [zeckendorfDFA]
  | cons b ws ih =>
    cases b with
    | false =>
      constructor
      · rw [DFA.evalFrom_cons]
        change (zeckendorfDFA.evalFrom 0 ws).val ≠ 2 ↔ IsZeckendorfWord (false :: ws)
        rw [isZeckendorfWord_cons_false]
        exact ih.1
      · rw [DFA.evalFrom_cons]
        change (zeckendorfDFA.evalFrom 0 ws).val ≠ 2 ↔ IsZeckendorfWord (true :: false :: ws)
        rw [isZeckendorfWord_cons_true_false]
        exact ih.1
    | true =>
      constructor
      · rw [DFA.evalFrom_cons]
        change (zeckendorfDFA.evalFrom 1 ws).val ≠ 2 ↔ IsZeckendorfWord (true :: ws)
        exact ih.2
      · rw [DFA.evalFrom_cons]
        change (zeckendorfDFA.evalFrom 2 ws).val ≠ 2 ↔ IsZeckendorfWord (true :: true :: ws)
        simp [zeckendorfDFA_evalFrom_two]

/-- `zeckendorfDFA` accepts precisely the valid Zeckendorf words. -/
theorem mem_zeckendorfDFA_accepts_iff (w : List Bool) :
    w ∈ zeckendorfDFA.accepts ↔ IsZeckendorfWord w :=
  (zeckendorfDFA_evalFrom_spec w).1

/-- Digitwise difference `(a, b) ↦ a - b` for binary pairs. -/
@[expose]
def boolPairDiff (p : Bool × Bool) : ℤ :=
  (if p.1 then 1 else 0) - (if p.2 then 1 else 0)

/-- Berstel's converter DFA `C` (`fcanon`, Section 3, `main.tex:276-298`), accepting `(x, y)`
iff `[x]_F = [y]_F` and `y` is a valid Zeckendorf representation. -/
@[expose]
def fcanonDFA : DFA (Bool × Bool) (Option (FibCarry 1) × Fin 3) :=
  ((fibZeroSumDFA 1).comap boolPairDiff).inter (zeckendorfDFA.comap Prod.snd)

/-- **Exactness of Berstel's converter DFA `C` (`fcanon`, `main.tex:276-298`)**:
`fcanonDFA` accepts a paired word `w` iff `[w₁]_F = [w₂]_F` and `w₂` is Zeckendorf. -/
theorem mem_fcanonDFA_accepts_iff (w : List (Bool × Bool)) :
    w ∈ fcanonDFA.accepts ↔
      fibVal (w.map Prod.fst) = fibVal (w.map Prod.snd) ∧ IsZeckendorfWord (w.map Prod.snd) := by
  have hmem : w ∈ fcanonDFA.accepts ↔
      w.map boolPairDiff ∈ (fibZeroSumDFA 1).accepts ∧ w.map Prod.snd ∈ zeckendorfDFA.accepts := by
    rw [fcanonDFA, DFA.accepts_inter, DFA.accepts_comap, DFA.accepts_comap]
    rfl
  rw [hmem, mem_zeckendorfDFA_accepts_iff]
  have hbd : ∀ d ∈ w.map boolPairDiff, |d| ≤ (1 : ℤ) := by
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨⟨a, b⟩, _, rfl⟩ := hd
    cases a <;> cases b <;> simp [boolPairDiff]
  rw [mem_fibZeroSumDFA_accepts_iff hbd]
  have hsub : fibValℤ (w.map boolPairDiff) =
      (fibVal (w.map Prod.fst) : ℤ) - (fibVal (w.map Prod.snd) : ℤ) := by
    have hmap : ∀ xs : List (Bool × Bool), xs.map boolPairDiff =
        List.zipWith (· - ·)
          ((xs.map Prod.fst).map (fun b ↦ if b then (1 : ℤ) else 0))
          ((xs.map Prod.snd).map (fun b ↦ if b then (1 : ℤ) else 0)) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, ih]
        rfl
    rw [hmap w, fibValℤ_zipWith_sub (by simp), fibValℤ_map_bool, fibValℤ_map_bool]
  rw [hsub]
  constructor
  · rintro ⟨h0, hzk⟩
    exact ⟨by omega, hzk⟩
  · rintro ⟨heq, hzk⟩
    exact ⟨by omega, hzk⟩

/-- Concrete example from `main.tex:292-298`: `[0,1][1,0][1,0][1,1][0,0]` (`x = 01110`,
`y = 10010`) is accepted by `fcanonDFA`. -/
theorem fcanonDFA_paper_example :
    [(false, true), (true, false), (true, false), (true, true), (false, false)] ∈
      fcanonDFA.accepts := by
  rw [mem_fcanonDFA_accepts_iff]
  decide

/-- Digitwise ternary difference `(a, b, c) ↦ a + b - c` for Fibonacci addition. -/
@[expose]
def boolTripleAddDiff (p : Bool × Bool × Bool) : ℤ :=
  (if p.1 then 1 else 0) + (if p.2.1 then 1 else 0) - (if p.2.2 then 1 else 0)

/-- Finite DFA recognizing valid Zeckendorf triples `(x, y, z)` satisfying `[x]_F + [y]_F = [z]_F`
(core arithmetic automaton for Theorem 1, Section 2). -/
@[expose]
def fibAddDFA :
    DFA (Bool × Bool × Bool) (((Option (FibCarry 2) × Fin 3) × Fin 3) × Fin 3) :=
  ((((fibZeroSumDFA 2).comap boolTripleAddDiff).inter (zeckendorfDFA.comap Prod.fst)).inter
    (zeckendorfDFA.comap (fun p ↦ p.2.1))).inter (zeckendorfDFA.comap (fun p ↦ p.2.2))

/-- **Exactness of `fibAddDFA`**: accepts `(x, y, z)` iff `[x]_F + [y]_F = [z]_F` and all three
tracks are valid Zeckendorf words. -/
theorem mem_fibAddDFA_accepts_iff (w : List (Bool × Bool × Bool)) :
    w ∈ fibAddDFA.accepts ↔
      fibVal (w.map Prod.fst) + fibVal (w.map (fun p ↦ p.2.1)) =
        fibVal (w.map (fun p ↦ p.2.2)) ∧
      IsZeckendorfWord (w.map Prod.fst) ∧
      IsZeckendorfWord (w.map (fun p ↦ p.2.1)) ∧
      IsZeckendorfWord (w.map (fun p ↦ p.2.2)) := by
  have hmem : w ∈ fibAddDFA.accepts ↔
      ((w.map boolTripleAddDiff ∈ (fibZeroSumDFA 2).accepts ∧
        w.map Prod.fst ∈ zeckendorfDFA.accepts) ∧
        w.map (fun p ↦ p.2.1) ∈ zeckendorfDFA.accepts) ∧
        w.map (fun p ↦ p.2.2) ∈ zeckendorfDFA.accepts := by
    rw [fibAddDFA, DFA.accepts_inter, DFA.accepts_inter, DFA.accepts_inter,
      DFA.accepts_comap, DFA.accepts_comap, DFA.accepts_comap, DFA.accepts_comap]
    rfl
  rw [hmem, mem_zeckendorfDFA_accepts_iff, mem_zeckendorfDFA_accepts_iff,
    mem_zeckendorfDFA_accepts_iff]
  have hbd : ∀ d ∈ w.map boolTripleAddDiff, |d| ≤ (2 : ℤ) := by
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨⟨a, b, c⟩, _, rfl⟩ := hd
    cases a <;> cases b <;> cases c <;> simp [boolTripleAddDiff]
  rw [mem_fibZeroSumDFA_accepts_iff hbd]
  have hsum : fibValℤ (w.map boolTripleAddDiff) =
      (fibVal (w.map Prod.fst) : ℤ) + (fibVal (w.map (fun p ↦ p.2.1)) : ℤ) -
        (fibVal (w.map (fun p ↦ p.2.2)) : ℤ) := by
    have hmap : ∀ xs : List (Bool × Bool × Bool), xs.map boolTripleAddDiff =
        List.zipWith (· - ·)
          (List.zipWith (· + ·)
            ((xs.map Prod.fst).map (fun b ↦ if b then (1 : ℤ) else 0))
            ((xs.map (fun p ↦ p.2.1)).map (fun b ↦ if b then (1 : ℤ) else 0)))
          ((xs.map (fun p ↦ p.2.2)).map (fun b ↦ if b then (1 : ℤ) else 0)) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, ih]
        rfl
    rw [hmap w, fibValℤ_zipWith_sub (by simp), fibValℤ_zipWith_add (by simp),
      fibValℤ_map_bool, fibValℤ_map_bool, fibValℤ_map_bool]
  rw [hsum]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact ⟨by omega, h1, h2, h3⟩
  · rintro ⟨heq, h1, h2, h3⟩
    exact ⟨⟨⟨by omega, h1⟩, h2⟩, h3⟩

/-! ## Positive/negative digit selectors and `fcanon2` / `fcanon2_neg` (Sections 4–5) -/

/-- Select positive (`+1`) digits of a signed-digit word (`posdigits`, `main.tex:495`). -/
@[expose]
def posDigits (x : List SignedDigit) : List Bool :=
  x.map (fun d ↦ decide (d = .pos))

/-- Select negative (`-1`) digits of a signed-digit word (`negdigits`, `main.tex:496`). -/
@[expose]
def negDigits (x : List SignedDigit) : List Bool :=
  x.map (fun d ↦ decide (d = .neg))

/-- Decomposition of `[x]_F` into positive minus negative digit sums (`main.tex:492-498`). -/
theorem fibValSigned_eq_pos_sub_neg (x : List SignedDigit) :
    fibValSigned x = (fibVal (posDigits x) : ℤ) - (fibVal (negDigits x) : ℤ) := by
  induction x with
  | nil => simp [posDigits, negDigits]
  | cons d xs ih =>
    cases d <;> simp only [posDigits, negDigits, List.map_cons, fibValSigned_cons,
      SignedDigit.toInt_neg, SignedDigit.toInt_zero, SignedDigit.toInt_pos,
      decide_true, decide_false, reduceCtorEq, fibVal_cons_true, fibVal_cons_false,
      List.length_map] at ih ⊢ <;> push_cast <;> linarith

/-- Signed-to-Zeckendorf difference `(d, b) ↦ d.toInt - b` for `fcanon2`. -/
@[expose]
def signedBoolDiff (p : SignedDigit × Bool) : ℤ :=
  p.1.toInt - (if p.2 then 1 else 0)

/-- Signed-to-negated-Zeckendorf sum `(d, b) ↦ d.toInt + b` for `fcanon2_neg`. -/
@[expose]
def signedBoolSum (p : SignedDigit × Bool) : ℤ :=
  p.1.toInt + (if p.2 then 1 else 0)

/-- Signed converter DFA `fcanon2` (Section 4, `main.tex:497-501`), accepting `(x, y)` iff
`[x]_F = [y]_F` and `y` is a valid Zeckendorf representation. -/
@[expose]
def fcanon2DFA : DFA (SignedDigit × Bool) (Option (FibCarry 2) × Fin 3) :=
  ((fibZeroSumDFA 2).comap signedBoolDiff).inter (zeckendorfDFA.comap Prod.snd)

/-- Signed negative converter DFA `fcanon2_neg` (Section 5, `main.tex:587-595`), accepting `(x, y)`
iff `[x]_F = -[y]_F` and `y` is a valid Zeckendorf representation. -/
@[expose]
def fcanon2NegDFA : DFA (SignedDigit × Bool) (Option (FibCarry 2) × Fin 3) :=
  ((fibZeroSumDFA 2).comap signedBoolSum).inter (zeckendorfDFA.comap Prod.snd)

/-- Exactness of `fcanon2DFA`. -/
theorem mem_fcanon2DFA_accepts_iff (w : List (SignedDigit × Bool)) :
    w ∈ fcanon2DFA.accepts ↔
      fibValSigned (w.map Prod.fst) = (fibVal (w.map Prod.snd) : ℤ) ∧
        IsZeckendorfWord (w.map Prod.snd) := by
  have hmem : w ∈ fcanon2DFA.accepts ↔
      w.map signedBoolDiff ∈ (fibZeroSumDFA 2).accepts ∧
        w.map Prod.snd ∈ zeckendorfDFA.accepts := by
    rw [fcanon2DFA, DFA.accepts_inter, DFA.accepts_comap, DFA.accepts_comap]
    rfl
  rw [hmem, mem_zeckendorfDFA_accepts_iff]
  have hbd : ∀ d ∈ w.map signedBoolDiff, |d| ≤ (2 : ℤ) := by
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨⟨a, b⟩, _, rfl⟩ := hd
    cases a <;> cases b <;> simp [signedBoolDiff]
  rw [mem_fibZeroSumDFA_accepts_iff hbd]
  have hsub : fibValℤ (w.map signedBoolDiff) =
      fibValSigned (w.map Prod.fst) - (fibVal (w.map Prod.snd) : ℤ) := by
    have hmap : ∀ xs : List (SignedDigit × Bool), xs.map signedBoolDiff =
        List.zipWith (· - ·)
          ((xs.map Prod.fst).map SignedDigit.toInt)
          ((xs.map Prod.snd).map (fun b ↦ if b then (1 : ℤ) else 0)) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, ih]
        rfl
    rw [hmap w, fibValℤ_zipWith_sub (by simp), fibValℤ_map_bool]
    rfl
  rw [hsub]
  constructor
  · rintro ⟨h0, hzk⟩; exact ⟨by omega, hzk⟩
  · rintro ⟨heq, hzk⟩; exact ⟨by omega, hzk⟩

/-- Exactness of `fcanon2NegDFA`. -/
theorem mem_fcanon2NegDFA_accepts_iff (w : List (SignedDigit × Bool)) :
    w ∈ fcanon2NegDFA.accepts ↔
      fibValSigned (w.map Prod.fst) = -(fibVal (w.map Prod.snd) : ℤ) ∧
        IsZeckendorfWord (w.map Prod.snd) := by
  have hmem : w ∈ fcanon2NegDFA.accepts ↔
      w.map signedBoolSum ∈ (fibZeroSumDFA 2).accepts ∧
        w.map Prod.snd ∈ zeckendorfDFA.accepts := by
    rw [fcanon2NegDFA, DFA.accepts_inter, DFA.accepts_comap, DFA.accepts_comap]
    rfl
  rw [hmem, mem_zeckendorfDFA_accepts_iff]
  have hbd : ∀ d ∈ w.map signedBoolSum, |d| ≤ (2 : ℤ) := by
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨⟨a, b⟩, _, rfl⟩ := hd
    cases a <;> cases b <;> simp [signedBoolSum]
  rw [mem_fibZeroSumDFA_accepts_iff hbd]
  have hsum : fibValℤ (w.map signedBoolSum) =
      fibValSigned (w.map Prod.fst) + (fibVal (w.map Prod.snd) : ℤ) := by
    have hmap : ∀ xs : List (SignedDigit × Bool), xs.map signedBoolSum =
        List.zipWith (· + ·)
          ((xs.map Prod.fst).map SignedDigit.toInt)
          ((xs.map Prod.snd).map (fun b ↦ if b then (1 : ℤ) else 0)) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, ih]
        rfl
    rw [hmap w, fibValℤ_zipWith_add (by simp), fibValℤ_map_bool]
    rfl
  rw [hsum]
  constructor
  · rintro ⟨h0, hzk⟩; exact ⟨by omega, hzk⟩
  · rintro ⟨heq, hzk⟩; exact ⟨by omega, hzk⟩

end Papers.arxiv_2309_02765
