/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AJ Bu, Doron Zeilberger, "Using Symbolic
   Computation to Explore Generalized Dyck Paths and Their Areas", arXiv:2305.09030v1,
   https://arxiv.org/abs/2305.09030v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import PaperLib.Combinatorics.Enumerative.Lukasiewicz
public import PaperLib.Combinatorics.LatticePath.Motzkin

import Mathlib.Tactic.Ring

/-!
# Generalized Dyck Walks, Area, and Canonical Bridges

Core definitions for generalized Dyck walks with arbitrary finite integer step sets `S : Finset ℤ`,
strict walks, trapezoidal and intermediate-height areas, unrestricted Laurent-polynomial walk
counts, and canonical equivalences to Mathlib's `DyckWord` and PaperLib's `MotzkinPath`.

## Main declarations

- `Papers.«arxiv-2305.09030».GenDyckWalk`: lattice walks of length `n` from `(0, a)` to `(n, b)`
  with steps in `S` staying weakly above the `x`-axis (`y ≥ 0`).
- `Papers.«arxiv-2305.09030».GenDyckWalk.vertexHeight`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.IsStrict`,
  `Papers.«arxiv-2305.09030».StrictGenDyckWalk`: vertex heights and strict interior positivity.
- `Papers.«arxiv-2305.09030».GenDyckWalk.twiceArea`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.area`,
  `Papers.«arxiv-2305.09030».GenDyckWalk.area_eq_sum_intermediate`: trapezoidal area under a
  generalized Dyck walk and equivalence with the sum of intermediate heights for `a = b = 0`.
- `Papers.«arxiv-2305.09030».dyckEquivDyckWord`,
  `Papers.«arxiv-2305.09030».isEmpty_dyck_odd`,
  `Papers.«arxiv-2305.09030».motzkinEquivLukasiewiczMotzkin`,
  `Papers.«arxiv-2305.09030».motzkinEquivLatticeMotzkinPath`: canonical equivalences to `DyckWord`
  and `MotzkinPath`.
- `Papers.«arxiv-2305.09030».UnrestrictedWalk`,
  `Papers.«arxiv-2305.09030».card_unrestrictedWalk_eq_laurentPolynomial_coeff`: unrestricted walks
  counted by the constant term of `(∑ s ∈ S, t ^ s) ^ n`.

## Source correspondence

Formalizes definitions and remarks from `main.tex`
(`arXiv:2305.09030`):
- Classical Dyck and Motzkin walks and area (`main.tex` lines 137–196).
- Unrestricted `n`-step walk Remark (`main.tex` lines 288–293):
  `card_unrestrictedWalk_eq_laurentPolynomial_coeff`.
- Generalized Dyck walks `f[a, b]`, `g[a, b]`, and trapezoidal area (`main.tex` lines 299–309,
  424–436, 502–526).
-/

public section

namespace Papers.arxiv_2305_09030

open Finset

/-! ### Generalized Dyck walks and vertex heights -/

/-- A generalized Dyck walk of length `n` starting at `(0, a)` and ending at `(n, b)` with
allowable steps `(1, s)` for `s ∈ S`, staying weakly above the `x`-axis (`y ≥ 0`). -/
@[ext]
structure GenDyckWalk (S : Finset ℤ) (n a b : ℕ) where
  /-- The sequence of vertical step displacements `(s_0, ..., s_{n-1})`. -/
  steps : Fin n → ℤ
  /-- Every step belongs to the allowed step set `S`. -/
  step_mem : ∀ i : Fin n, steps i ∈ S
  /-- Every prefix height up to step `k ≤ n` is nonnegative. -/
  height_nonneg : ∀ k ≤ n, (0 : ℤ) ≤ (a : ℤ) + ∑ i : Fin n, if (i : ℕ) < k then steps i else 0
  /-- The terminal height after `n` steps is `b`. -/
  final_eq : (a : ℤ) + ∑ i : Fin n, steps i = (b : ℤ)

namespace GenDyckWalk

private theorem sum_prefix_eq_total {n k : ℕ} (f : Fin n → ℤ) (hk : n ≤ k) :
    (∑ i : Fin n, if (i : ℕ) < k then f i else 0) = ∑ i : Fin n, f i :=
  Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le i.isLt hk) h

private theorem sum_ite_lt_succ {m k : ℕ} (hk : k < m) (f : Fin m → ℤ) :
    (∑ i : Fin m, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin m, if (i : ℕ) < k then f i else 0) + f ⟨k, hk⟩ := by
  rw [show (∑ i : Fin m, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin m, if (i : ℕ) < k then f i else 0) +
        ∑ i : Fin m, if i = ⟨k, hk⟩ then f i else 0 from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (i : ℕ) k with h1 | h2 | h3
    · simp [h1, Nat.lt_succ_of_lt h1, Fin.ext_iff, Nat.ne_of_lt h1]
    · simp [h2, Fin.ext_iff]
    · simp [show ¬(i : ℕ) < k by omega, show ¬(i : ℕ) < k + 1 by omega, Fin.ext_iff,
        Nat.ne_of_gt h3], Finset.sum_ite_eq']
  simp

instance instDecidableEq {S : Finset ℤ} {n a b : ℕ} : DecidableEq (GenDyckWalk S n a b) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.steps = w₂.steps) GenDyckWalk.ext_iff.symm

instance instFintype {S : Finset ℤ} {n a b : ℕ} : Fintype (GenDyckWalk S n a b) :=
  Fintype.ofEquiv
    { f : Fin n → ↥S //
      (∀ k ≤ n, (0 : ℤ) ≤ (a : ℤ) + ∑ i : Fin n, if (i : ℕ) < k then (f i : ℤ) else 0) ∧
      (a : ℤ) + ∑ i : Fin n, (f i : ℤ) = (b : ℤ) }
    { toFun := fun ⟨f, h1, h2⟩ ↦
        ⟨fun i ↦ (f i : ℤ), fun i ↦ (f i).2, h1, h2⟩
      invFun := fun w ↦
        ⟨fun i ↦ ⟨w.steps i, w.step_mem i⟩, w.height_nonneg, w.final_eq⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun w ↦ by ext i; rfl }

/-- The integer height of `w` after `k` steps (`b` for `k ≥ n`). -/
theorem prefixSum_nonneg {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) (k : ℕ) :
    (0 : ℤ) ≤ (a : ℤ) + ∑ i : Fin n, if (i : ℕ) < k then w.steps i else 0 := by
  by_cases hk : k ≤ n
  · exact w.height_nonneg k hk
  · rw [sum_prefix_eq_total w.steps (le_of_not_ge hk), w.final_eq]
    exact Int.natCast_nonneg b

/-- The `y`-coordinate of `w` after `k` steps (`b` for `k ≥ n`). -/
def vertexHeight {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) (k : ℕ) : ℕ :=
  ((a : ℤ) + ∑ i : Fin n, if (i : ℕ) < k then w.steps i else 0).toNat

/-- Unfolding formula for `GenDyckWalk.vertexHeight`. -/
theorem vertexHeight_def {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) (k : ℕ) :
    w.vertexHeight k =
      ((a : ℤ) + ∑ i : Fin n, if (i : ℕ) < k then w.steps i else 0).toNat := by
  rfl

/-- The `ℤ`-cast of `w.vertexHeight k` equals the raw integer height after `k` steps. -/
theorem intCast_vertexHeight {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) (k : ℕ) :
    (w.vertexHeight k : ℤ) = (a : ℤ) + ∑ i : Fin n, if (i : ℕ) < k then w.steps i else 0 := by
  rw [vertexHeight_def, Int.toNat_of_nonneg (w.prefixSum_nonneg k)]

@[simp] theorem vertexHeight_zero {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) :
    w.vertexHeight 0 = a := by
  simp [vertexHeight_def]

theorem vertexHeight_eq_of_le {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    {k : ℕ} (hk : n ≤ k) : w.vertexHeight k = b := by
  rw [vertexHeight_def, sum_prefix_eq_total w.steps hk, w.final_eq, Int.toNat_natCast]

@[simp] theorem vertexHeight_self {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) :
    w.vertexHeight n = b :=
  w.vertexHeight_eq_of_le le_rfl

/-- Step recurrence for `vertexHeight` cast to `ℤ` at index `k < n`. -/
theorem intCast_vertexHeight_succ {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    {k : ℕ} (hk : k < n) :
    (w.vertexHeight (k + 1) : ℤ) = (w.vertexHeight k : ℤ) + w.steps ⟨k, hk⟩ := by
  rw [intCast_vertexHeight, intCast_vertexHeight, sum_ite_lt_succ hk]
  ring

@[simp] theorem vertexHeight_succ {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    (k : ℕ) :
    (w.vertexHeight (k + 1) : ℤ) =
      (w.vertexHeight k : ℤ) + if h : k < n then w.steps ⟨k, h⟩ else 0 := by
  split_ifs with hk
  · exact w.intCast_vertexHeight_succ hk
  · rw [w.vertexHeight_eq_of_le (by omega), w.vertexHeight_eq_of_le (by omega), add_zero]

/-! ### Strict walks and area -/

/-- A generalized Dyck walk is strict if it is nonempty and stays strictly above the `x`-axis
on `(0, n)` (touching `y = 0` at most at the endpoints when `a = 0` or `b = 0`; in particular a
single horizontal step along `y = 0` when `a = 0` and `b = 0` is not strict). -/
def IsStrict {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) : Prop :=
  0 < n ∧ (a = 0 → b = 0 → 2 ≤ n) ∧ ∀ k : ℕ, 0 < k → k < n → 0 < w.vertexHeight k

@[simp] theorem isStrict_iff {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) :
    w.IsStrict ↔
      0 < n ∧ (a = 0 → b = 0 → 2 ≤ n) ∧ ∀ k : ℕ, 0 < k → k < n → 0 < w.vertexHeight k := by
  rfl

instance instDecidableIsStrict {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) :
    Decidable w.IsStrict :=
  decidable_of_iff
    (0 < n ∧ (a = 0 → b = 0 → 2 ≤ n) ∧
      ∀ k : Fin n, 0 < (k : ℕ) → 0 < w.vertexHeight k)
    (by
      rw [isStrict_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k hk1 hk2 ↦ h3 ⟨k, hk2⟩ hk1⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k hk1 ↦ h3 k.1 hk1 k.2⟩⟩)

end GenDyckWalk

/-- Strict generalized Dyck walks of length `n` from `(0, a)` to `(n, b)` with step set `S`. -/
abbrev StrictGenDyckWalk (S : Finset ℤ) (n a b : ℕ) : Type :=
  { w : GenDyckWalk S n a b // w.IsStrict }

namespace GenDyckWalk

/-- Twice the trapezoidal area under a generalized Dyck walk `w`:
`∑ i : Fin n, (w.vertexHeight i + w.vertexHeight (i + 1))`. -/
def twiceArea {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) : ℕ :=
  ∑ i : Fin n, (w.vertexHeight i + w.vertexHeight (i + 1))

/-- Unfolding formula for `twiceArea`. -/
theorem twiceArea_def {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) :
    w.twiceArea = ∑ i : Fin n, (w.vertexHeight i + w.vertexHeight (i + 1)) := by
  rfl

@[simp] theorem twiceArea_zero {S : Finset ℤ} {a b : ℕ} (w : GenDyckWalk S 0 a b) :
    w.twiceArea = 0 := by
  simp [twiceArea_def]

/-- For nonempty walks (`0 < n`), `twiceArea` splits into endpoints plus twice the sum of
interior vertex heights. -/
theorem twiceArea_eq_add_sum_Ico {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b)
    (hn : 0 < n) :
    w.twiceArea = a + b + 2 * ∑ k ∈ Finset.Ico 1 n, w.vertexHeight k := by
  rcases n with _ | m
  · omega
  · rw [twiceArea_def,
      Fin.sum_univ_eq_sum_range (fun i ↦ w.vertexHeight i + w.vertexHeight (i + 1)) (m + 1)]
    have h1 : ∑ i ∈ Finset.range (m + 1), w.vertexHeight i =
        a + ∑ k ∈ Finset.Ico 1 (m + 1), w.vertexHeight k := by
      have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), w.vertexHeight_zero]
    have h2 : ∑ i ∈ Finset.range (m + 1), w.vertexHeight (i + 1) =
        (∑ k ∈ Finset.Ico 1 (m + 1), w.vertexHeight k) + b := by
      have hshift : ∑ i ∈ Finset.range (m + 1), w.vertexHeight (i + 1) =
          ∑ k ∈ Finset.Ico 1 (m + 2), w.vertexHeight k := by
        refine Finset.sum_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega,
            by simp only [Finset.mem_Ico] at hk; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hshift, Finset.sum_Ico_succ_top (by omega), w.vertexHeight_self]
    rw [Finset.sum_add_distrib, h1, h2]
    omega

/-- Geometric characterization of strict walks: a walk is strict iff it has positive trapezoidal
area and positive height at all interior integer vertices. -/
theorem isStrict_iff_twiceArea_pos {S : Finset ℤ} {n a b : ℕ} (w : GenDyckWalk S n a b) :
    w.IsStrict ↔ 0 < w.twiceArea ∧ ∀ k : ℕ, 0 < k → k < n → 0 < w.vertexHeight k := by
  rw [isStrict_iff]
  rcases n with _ | _ | m
  · simp
  · have hta : w.twiceArea = a + b := by
      rw [w.twiceArea_eq_add_sum_Ico (by omega)]
      simp
    rw [hta]
    constructor
    · rintro ⟨_, hab, hint⟩
      refine ⟨by omega, hint⟩
    · rintro ⟨hab, hint⟩
      refine ⟨by omega, fun ha hb ↦ by omega, hint⟩
  · constructor
    · rintro ⟨_, _, hint⟩
      refine ⟨?_, hint⟩
      rw [w.twiceArea_eq_add_sum_Ico (by omega)]
      have h1 : 0 < w.vertexHeight 1 := hint 1 (by omega) (by omega)
      have hle : w.vertexHeight 1 ≤ ∑ k ∈ Finset.Ico 1 (m + 1 + 1), w.vertexHeight k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp)
      omega
    · rintro ⟨_, hint⟩
      exact ⟨by omega, fun _ _ ↦ by omega, hint⟩

/-- For walks starting and ending on the `x`-axis (`a = 0, b = 0`), `twiceArea` is even. -/
theorem even_twiceArea_of_zero_zero {S : Finset ℤ} {n : ℕ} (w : GenDyckWalk S n 0 0) :
    Even w.twiceArea := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [w.twiceArea_eq_add_sum_Ico hn, zero_add, zero_add]
    exact even_two_mul _

/-- The integer area under a generalized Dyck walk starting and ending on the `x`-axis. -/
def area {S : Finset ℤ} {n : ℕ} (w : GenDyckWalk S n 0 0) : ℕ :=
  w.twiceArea / 2

/-- Unfolding formula for `GenDyckWalk.area`. -/
theorem area_def {S : Finset ℤ} {n : ℕ} (w : GenDyckWalk S n 0 0) :
    w.area = w.twiceArea / 2 := by
  rfl

@[simp] theorem two_mul_area {S : Finset ℤ} {n : ℕ} (w : GenDyckWalk S n 0 0) :
    2 * w.area = w.twiceArea :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp w.even_twiceArea_of_zero_zero)

/-- The geometric trapezoidal area equals the sum of all intermediate `y`-coordinates for walks
starting and ending on the `x`-axis (`main.tex` line 195). -/
theorem area_eq_sum_intermediate {S : Finset ℤ} {n : ℕ} (w : GenDyckWalk S n 0 0) :
    w.area = ∑ k ∈ Finset.Ico 1 n, w.vertexHeight k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [area_def]
  · have h := w.twiceArea_eq_add_sum_Ico hn
    rw [zero_add, zero_add] at h
    rw [area_def, h, Nat.mul_div_cancel_left _ (by decide)]

@[simp] theorem area_zero {S : Finset ℤ} (w : GenDyckWalk S 0 0 0) :
    w.area = 0 := by
  simp [area_def]

end GenDyckWalk

/-! ### Canonical bridges to `DyckWord` and `MotzkinPath` -/

private def dyckStepToInt : DyckStep → ℤ
  | .U => 1
  | .D => -1

private theorem dyckStepToInt_mem (s : DyckStep) :
    dyckStepToInt s ∈ ({1, -1} : Finset ℤ) := by
  cases s <;> simp [dyckStepToInt]

private theorem sum_dyckStepToInt_take (l : List DyckStep) (k : ℕ) :
    (∑ i : Fin l.length, if (i : ℕ) < k then dyckStepToInt l[i] else 0) =
      ((l.take k).count DyckStep.U : ℤ) - ((l.take k).count DyckStep.D : ℤ) := by
  induction l generalizing k with
  | nil => simp
  | cons s tl ih =>
    cases k with
    | zero => simp
    | succ k' =>
      change (∑ i : Fin (tl.length + 1),
          if (i : ℕ) < k' + 1 then dyckStepToInt (s :: tl)[i] else 0) = _
      rw [Fin.sum_univ_succ]
      have hhd : (if ((0 : Fin (tl.length + 1)) : ℕ) < k' + 1 then
          dyckStepToInt ((s :: tl)[(0 : Fin (tl.length + 1))]) else 0) = dyckStepToInt s := rfl
      have htl : (∑ i : Fin tl.length,
          if ((i.succ : Fin (tl.length + 1)) : ℕ) < k' + 1 then
            dyckStepToInt (s :: tl)[i.succ] else 0) =
          ∑ i : Fin tl.length, if (i : ℕ) < k' then dyckStepToInt tl[i] else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Fin.val_succ]
      rw [hhd, htl, ih k', List.take_succ_cons]
      cases s <;> simp [dyckStepToInt] <;> omega

/-- If `n` is odd, there are no Dyck walks of length `n` with steps `{1, -1}` from `0` to `0`. -/
theorem isEmpty_dyck_odd (k : ℕ) : IsEmpty (GenDyckWalk ({1, -1} : Finset ℤ) (2 * k + 1) 0 0) := by
  refine ⟨fun w ↦ ?_⟩
  have hdvd : ∀ i : Fin (2 * k + 1), (2 : ℤ) ∣ w.steps i + 1 := fun i ↦ by
    rcases Finset.mem_insert.mp (w.step_mem i) with h | h
    · rw [h]; exact ⟨1, rfl⟩
    · rw [Finset.mem_singleton.mp h]; exact ⟨0, rfl⟩
  have hsum : (2 : ℤ) ∣ ∑ i : Fin (2 * k + 1), (w.steps i + 1) :=
    Finset.dvd_sum fun i _ ↦ hdvd i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hfin := w.final_eq
  rw [Nat.cast_zero, zero_add] at hfin
  rw [hfin, zero_add] at hsum
  omega

/-- Canonical equivalence between generalized Dyck walks of length `2 * n` with step set
`{1, -1}` and Mathlib's `{ p : DyckWord // p.semilength = n }`. -/
def dyckEquivDyckWord (n : ℕ) :
    GenDyckWalk ({1, -1} : Finset ℤ) (2 * n) 0 0 ≃ { p : DyckWord // p.semilength = n } where
  toFun w :=
    let l : List DyckStep := List.ofFn fun i : Fin (2 * n) ↦
      if w.steps i = 1 then DyckStep.U else DyckStep.D
    have hl_len : l.length = 2 * n := List.length_ofFn
    have hsum_l : ∀ k : ℕ, ((l.take k).count DyckStep.U : ℤ) -
        ((l.take k).count DyckStep.D : ℤ) =
        ∑ i : Fin (2 * n), if (i : ℕ) < k then w.steps i else 0 := fun k ↦ by
      rw [← sum_dyckStepToInt_take l k]
      refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ i₂ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        fun i _ ↦ by
          dsimp only
          split_ifs with hlt
          · have hstep : l[i] = if w.steps ⟨i.1, by omega⟩ = 1
                then DyckStep.U else DyckStep.D := by
              simp [l]
            rw [hstep]
            rcases Finset.mem_insert.mp (w.step_mem ⟨i.1, by omega⟩) with hs | hs
            · simp [hs, dyckStepToInt]
            · rw [Finset.mem_singleton.mp hs]; simp [dyckStepToInt]
          · rfl
    have hbal : l.count DyckStep.U = l.count DyckStep.D := by
      have h := hsum_l (2 * n)
      rw [List.take_of_length_le hl_len.le, GenDyckWalk.sum_prefix_eq_total _ le_rfl] at h
      have hfin := w.final_eq
      rw [Nat.cast_zero, zero_add] at hfin
      omega
    let p : DyckWord :=
      { toList := l
        count_U_eq_count_D := hbal
        count_D_le_count_U := fun k ↦ by
          have h := hsum_l k
          have hnn := w.prefixSum_nonneg k
          rw [Nat.cast_zero, zero_add] at hnn
          omega }
    have hsemi : p.semilength = n := by
      have hlen : 2 * p.semilength = p.toList.length := p.two_mul_semilength_eq_length
      have hpl : p.toList.length = 2 * n := hl_len
      omega
    ⟨p, hsemi⟩
  invFun p :=
    have hlen : p.1.toList.length = 2 * n := by
      rw [← p.1.two_mul_semilength_eq_length, p.2]
    { steps := fun i ↦ dyckStepToInt (p.1.toList[i.1]'(by omega))
      step_mem := fun _ ↦ dyckStepToInt_mem _
      height_nonneg := fun k _ ↦ by
        rw [Nat.cast_zero, zero_add]
        have hsum : (∑ i : Fin (2 * n), if (i : ℕ) < k then
            dyckStepToInt (p.1.toList[i.1]'(by omega)) else 0) =
            ((p.1.toList.take k).count DyckStep.U : ℤ) -
              ((p.1.toList.take k).count DyckStep.D : ℤ) := by
          rw [← sum_dyckStepToInt_take p.1.toList k]
          refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ i₂ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
            fun _ _ ↦ rfl
        rw [hsum]
        have hd := p.1.count_D_le_count_U k
        omega
      final_eq := by
        rw [Nat.cast_zero, zero_add]
        have hsum : (∑ i : Fin (2 * n), dyckStepToInt (p.1.toList[i.1]'(by omega))) =
            ((p.1.toList.take (2 * n)).count DyckStep.U : ℤ) -
              ((p.1.toList.take (2 * n)).count DyckStep.D : ℤ) := by
          rw [← GenDyckWalk.sum_prefix_eq_total _ le_rfl,
            ← sum_dyckStepToInt_take p.1.toList (2 * n)]
          refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ i₂ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
            fun _ _ ↦ rfl
        rw [hsum, List.take_of_length_le hlen.le, p.1.count_U_eq_count_D, sub_self] }
  left_inv w := by
    ext i
    dsimp only
    rw [List.getElem_ofFn]
    rcases Finset.mem_insert.mp (w.step_mem i) with h | h
    · simp [h, dyckStepToInt]
    · rw [Finset.mem_singleton.mp h]; simp [dyckStepToInt]
  right_inv p := by
    ext1
    rw [DyckWord.ext_iff]
    refine List.ext_getElem (by simp [← p.1.two_mul_semilength_eq_length, p.2]) fun i hi1 hi2 ↦ ?_
    dsimp only
    rw [List.getElem_ofFn]
    have hs : ∀ s : DyckStep, (if dyckStepToInt s = 1 then DyckStep.U else DyckStep.D) = s :=
      fun s ↦ by cases s <;> rfl
    exact hs _

/-- Canonical equivalence between generalized Dyck walks of length `n` with step set
`{1, 0, -1}` and PaperLib's Łukasiewicz-backed `MotzkinPath n`. -/
def motzkinEquivLukasiewiczMotzkin (n : ℕ) :
    GenDyckWalk ({1, 0, -1} : Finset ℤ) n 0 0 ≃ MotzkinPath n where
  toFun w :=
    ⟨{ steps := w.steps
       step_ge := fun i ↦ by
         have hm := w.step_mem i
         simp only [Finset.mem_insert, Finset.mem_singleton] at hm
         omega
       prefix_nonneg := fun k hk ↦ by
         have hn := w.height_nonneg k hk
         omega
       final_zero := by
         have hf := w.final_eq
         omega },
     fun i ↦ by
       dsimp only
       have hm := w.step_mem i
       simp only [Finset.mem_insert, Finset.mem_singleton] at hm
       omega⟩
  invFun p :=
    { steps := p.1.steps
      step_mem := fun i ↦ by
        have h1 := p.1.step_ge i
        have h2 := p.2 i
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      height_nonneg := fun k hk ↦ by
        have hn := p.1.prefix_nonneg k hk
        omega
      final_eq := by
        have hf := p.1.final_zero
        omega }
  left_inv w := by ext i; rfl
  right_inv p := by apply MotzkinPath.ext; ext i; rfl

private def latticeMotzkinStepToInt : Combinatorics.MotzkinStep → ℤ
  | .up => 1
  | .level => 0
  | .down => -1

private theorem latticeMotzkinStepToInt_mem (s : Combinatorics.MotzkinStep) :
    latticeMotzkinStepToInt s ∈ ({1, 0, -1} : Finset ℤ) := by
  cases s <;> simp [latticeMotzkinStepToInt]

private def intToLatticeMotzkinStep (z : ℤ) : Combinatorics.MotzkinStep :=
  if z = 1 then .up else if z = 0 then .level else .down

private theorem latticeMotzkinStepToInt_intTo {z : ℤ} (hz : z ∈ ({1, 0, -1} : Finset ℤ)) :
    latticeMotzkinStepToInt (intToLatticeMotzkinStep z) = z := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> rfl

private theorem nextHeight_eq_of_steps_ge {S : Finset ℤ} {n a b : ℕ}
    (w : GenDyckWalk S n a b)
    (hS : ∀ s ∈ S, s ∈ ({1, 0, -1} : Finset ℤ)) :
    ∀ k : ℕ, ∀ (j : ℕ), (w : GenDyckWalk S n a b).vertexHeight k = j →
      ∀ hk : k < n,
        (intToLatticeMotzkinStep (w.steps ⟨k, hk⟩)).nextHeight? j =
          some (w.vertexHeight (k + 1)) := by
  intro k j hj hk
  have hs := hS _ (w.step_mem ⟨k, hk⟩)
  have hsucc := w.intCast_vertexHeight_succ hk
  rw [hj] at hsucc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h1 | h0 | hm1
  · rw [h1]; simp [intToLatticeMotzkinStep]; omega
  · rw [h0]; simp [intToLatticeMotzkinStep]; omega
  · rw [hm1] at hsucc ⊢
    have hj_pos : 1 ≤ j := by omega
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj_pos
    simp only [intToLatticeMotzkinStep, reduceCtorEq, ite_false,
      Combinatorics.MotzkinStep.nextHeight?_down_succ, Option.some.injEq]
    omega

private def castMotzkinStart {p j₁ j₂ l : ℕ} (h : j₁ = j₂)
    (ω : Combinatorics.MotzkinPath p j₁ l) : Combinatorics.MotzkinPath p j₂ l :=
  h ▸ ω

private theorem step_castMotzkinStart {p j₁ j₂ l : ℕ} (h : j₁ = j₂)
    (ω : Combinatorics.MotzkinPath p j₁ l) (i : Fin p) :
    (castMotzkinStart h ω).step i = ω.step i := by
  subst h; rfl

private def castMotzkinEnd {p j l₁ l₂ : ℕ} (h : l₁ = l₂)
    (ω : Combinatorics.MotzkinPath p j l₁) : Combinatorics.MotzkinPath p j l₂ :=
  h ▸ ω

private noncomputable def buildMotzkinTail :
    ∀ (m : ℕ) {n a b : ℕ} (w : GenDyckWalk ({1, 0, -1} : Finset ℤ) n a b), m ≤ n →
      Combinatorics.MotzkinPath m (w.vertexHeight (n - m)) b
  | 0, n, _, _, w, _ =>
    castMotzkinEnd (by simp) (Combinatorics.MotzkinPath.nil (w.vertexHeight (n - 0)))
  | m + 1, n, _, _, w, hm => by
    have hk : n - (m + 1) < n := by omega
    have hidx : n - (m + 1) + 1 = n - m := by omega
    let s := intToLatticeMotzkinStep (w.steps ⟨n - (m + 1), hk⟩)
    have hs : s.nextHeight? (w.vertexHeight (n - (m + 1))) =
        some (w.vertexHeight (n - m)) := by
      rw [← hidx]
      exact nextHeight_eq_of_steps_ge w (fun _ h ↦ h) (n - (m + 1)) _ rfl hk
    exact Combinatorics.MotzkinPath.cons s hs (buildMotzkinTail m w (by omega))

private theorem step_buildMotzkinTail :
    ∀ (m : ℕ) {n a b : ℕ} (w : GenDyckWalk ({1, 0, -1} : Finset ℤ) n a b) (hm : m ≤ n)
      (i : Fin m),
      latticeMotzkinStepToInt ((buildMotzkinTail m w hm).step i) =
        w.steps ⟨n - m + i.1, by omega⟩
  | 0, _, _, _, _, _, i => i.elim0
  | m + 1, n, _, _, w, hm, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [buildMotzkinTail, Combinatorics.MotzkinPath.step_cons_zero, Fin.val_zero, add_zero]
      rw [latticeMotzkinStepToInt_intTo (w.step_mem ⟨n - (m + 1), by omega⟩)]
    · simp only [buildMotzkinTail, Combinatorics.MotzkinPath.step_cons_succ, Fin.val_succ]
      rw [step_buildMotzkinTail m w (by omega) j]
      congr 1; ext; simp only; omega

private def latticeMotzkinToGenDyck (n : ℕ) (ω : Combinatorics.MotzkinPath n 0 0) :
    GenDyckWalk ({1, 0, -1} : Finset ℤ) n 0 0 :=
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      (((0 : ℕ) : ℤ) + ∑ i : Fin n, if (i : ℕ) < k then
        latticeMotzkinStepToInt (ω.step i) else 0) = (ω.height ⟨k, by omega⟩ : ℤ) := by
    intro k hk
    induction k with
    | zero =>
      change (((0 : ℕ) : ℤ) + ∑ i : Fin n, if (i : ℕ) < 0 then
        latticeMotzkinStepToInt (ω.step i) else 0) = (ω.height 0 : ℤ)
      simp [ω.height_zero]
    | succ k ih =>
      rw [GenDyckWalk.sum_ite_lt_succ hk]
      have hih := ih (by omega)
      have hnh := ω.nextHeight?_height_castSucc ⟨k, hk⟩
      have hstep_eq : (ω.height ⟨k + 1, by omega⟩ : ℤ) =
          (ω.height ⟨k, by omega⟩ : ℤ) + latticeMotzkinStepToInt (ω.step ⟨k, hk⟩) := by
        cases hs : ω.step ⟨k, hk⟩ <;> rw [hs] at hnh
        · simp only [Combinatorics.MotzkinStep.nextHeight?_up, Option.some.injEq] at hnh
          simp only [latticeMotzkinStepToInt, Fin.castSucc_mk, Fin.succ_mk] at hnh ⊢
          omega
        · simp only [Combinatorics.MotzkinStep.nextHeight?_level, Option.some.injEq] at hnh
          simp only [latticeMotzkinStepToInt, Fin.castSucc_mk, Fin.succ_mk] at hnh ⊢
          omega
        · simp only [Fin.castSucc_mk, Fin.succ_mk] at hnh ⊢
          cases hz : ω.height ⟨k, by omega⟩ with
          | zero => simp [hz] at hnh
          | succ y' =>
            rw [hz, Combinatorics.MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hnh
            simp only [latticeMotzkinStepToInt]
            omega
      linarith
  { steps := fun i ↦ latticeMotzkinStepToInt (ω.step i)
    step_mem := fun _ ↦ latticeMotzkinStepToInt_mem _
    height_nonneg := fun k hk ↦ by rw [hstep k hk]; exact Int.natCast_nonneg _
    final_eq := by
      rw [← GenDyckWalk.sum_prefix_eq_total _ le_rfl, hstep n le_rfl]
      change (ω.height (Fin.last n) : ℤ) = ((0 : ℕ) : ℤ)
      rw [ω.height_last] }

/-- Canonical equivalence between generalized Dyck walks of length `n` with step set
`{1, 0, -1}` and `Combinatorics.MotzkinPath n 0 0`. -/
noncomputable def motzkinEquivLatticeMotzkinPath (n : ℕ) :
    GenDyckWalk ({1, 0, -1} : Finset ℤ) n 0 0 ≃ Combinatorics.MotzkinPath n 0 0 where
  toFun w :=
    castMotzkinStart (by simp) (buildMotzkinTail n w le_rfl)
  invFun := latticeMotzkinToGenDyck n
  left_inv w := by
    ext i
    change latticeMotzkinStepToInt
        ((castMotzkinStart _ (buildMotzkinTail n w le_rfl)).step i) = w.steps i
    rw [step_castMotzkinStart, step_buildMotzkinTail n w le_rfl i]
    congr 1; ext; simp
  right_inv ω := by
    apply Combinatorics.MotzkinPath.step_injective
    ext i
    change (castMotzkinStart _
        (buildMotzkinTail n (latticeMotzkinToGenDyck n ω) le_rfl)).step i = ω.step i
    rw [step_castMotzkinStart]
    have hs := step_buildMotzkinTail n (latticeMotzkinToGenDyck n ω) le_rfl i
    change latticeMotzkinStepToInt
        ((buildMotzkinTail n (latticeMotzkinToGenDyck n ω) le_rfl).step i) =
      latticeMotzkinStepToInt (ω.step ⟨n - n + i.1, _⟩) at hs
    simp only [Nat.sub_self, zero_add, Fin.eta] at hs
    cases h1 : ((buildMotzkinTail n (latticeMotzkinToGenDyck n ω) le_rfl).step i) <;>
      cases h2 : ω.step i <;>
      simp [h1, h2, latticeMotzkinStepToInt] at hs ⊢

/-! ### Unrestricted walks and Laurent polynomial constant term -/

/-- Unrestricted `n`-step walks from `(0, 0)` to `(n, 0)` with steps in `S` (not required to stay
above the `x`-axis). -/
abbrev UnrestrictedWalk (S : Finset ℤ) (n : ℕ) : Type :=
  { steps : Fin n → ℤ // (∀ i : Fin n, steps i ∈ S) ∧ ∑ i : Fin n, steps i = 0 }

instance instFintypeUnrestrictedWalk {S : Finset ℤ} {n : ℕ} :
    Fintype (UnrestrictedWalk S n) :=
  Fintype.ofEquiv
    { f : Fin n → ↥S // ∑ i : Fin n, (f i : ℤ) = 0 }
    { toFun := fun f ↦ ⟨fun i ↦ (f.1 i : ℤ), fun i ↦ (f.1 i).2, f.2⟩
      invFun := fun w ↦ ⟨fun i ↦ ⟨w.1 i, w.2.1 i⟩, w.2.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private theorem sigma_unrestricted_ext {S : Finset ℤ} {n : ℕ} {d : ℤ}
    {s₁ s₂ : ↥S}
    {u₁ : { g : Fin n → ↥S // ∑ i : Fin n, (g i : ℤ) = d - (s₁ : ℤ) }}
    {u₂ : { g : Fin n → ↥S // ∑ i : Fin n, (g i : ℤ) = d - (s₂ : ℤ) }}
    (hs : s₁ = s₂) (hu : u₁.1 = u₂.1) :
    (⟨s₁, u₁⟩ : Σ s : ↥S, { g : Fin n → ↥S // ∑ i : Fin n, (g i : ℤ) = d - (s : ℤ) }) =
      ⟨s₂, u₂⟩ := by
  subst hs
  congr 1
  exact Subtype.ext hu

private def unrestrictedSuccEquiv (S : Finset ℤ) (n : ℕ) (d : ℤ) :
    { f : Fin (n + 1) → ↥S // ∑ i : Fin (n + 1), (f i : ℤ) = d } ≃
      Σ s : ↥S, { g : Fin n → ↥S // ∑ i : Fin n, (g i : ℤ) = d - (s : ℤ) } where
  toFun f :=
    ⟨f.1 (Fin.last n), Fin.init f.1, by
      have h := f.2
      rw [Fin.sum_univ_castSucc] at h
      exact eq_sub_of_add_eq h⟩
  invFun p :=
    ⟨Fin.snoc p.2.1 p.1, by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, p.2.2, sub_add_cancel]⟩
  left_inv f := by
    ext i
    simp [Fin.snoc_init_self]
  right_inv p := by
    rcases p with ⟨s, ⟨g, hg⟩⟩
    exact sigma_unrestricted_ext (by simp [Fin.snoc_last])
      (funext fun i ↦ by simp [Fin.init, Fin.snoc_castSucc])

private theorem coeff_mul_laurentT (f : LaurentPolynomial ℤ) (s d : ℤ) :
    (f * LaurentPolynomial.T s).coeff d = f.coeff (d - s) := by
  refine LaurentPolynomial.induction_on' f
    (fun p q hp hq ↦ by
      rw [add_mul]
      change (p * LaurentPolynomial.T s).coeff d + (q * LaurentPolynomial.T s).coeff d =
        p.coeff (d - s) + q.coeff (d - s)
      rw [hp, hq])
    (fun m a ↦ by
      rw [LaurentPolynomial.mul_T_assoc, ← LaurentPolynomial.single_eq_C_mul_T,
        ← LaurentPolynomial.single_eq_C_mul_T]
      change Finsupp.single (m + s) a d = Finsupp.single m a (d - s)
      simp only [Finsupp.single_apply]
      split_ifs <;> omega)

private theorem coeff_sum_laurent (S : Finset ℤ) (g : ℤ → LaurentPolynomial ℤ) (d : ℤ) :
    (∑ s ∈ S, g s).coeff d = ∑ s ∈ S, (g s).coeff d := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

private theorem laurent_sum_pow_coeff (S : Finset ℤ) (n : ℕ) (d : ℤ) :
    ((∑ s ∈ S, LaurentPolynomial.T s : LaurentPolynomial ℤ) ^ n).coeff d =
      (Fintype.card { f : Fin n → ↥S // ∑ i : Fin n, (f i : ℤ) = d } : ℤ) := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero, ← LaurentPolynomial.C.map_one, LaurentPolynomial.C_apply]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    split_ifs with hd
    · subst hd
      have hcard : Fintype.card { f : Fin 0 → ↥S // (0 : ℤ) = 0 } = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨Fin.elim0, rfl⟩, fun ⟨g, _⟩ ↦ by ext i; exact i.elim0⟩
      rw [hcard, Nat.cast_one]
    · have hempty : IsEmpty { f : Fin 0 → ↥S // (0 : ℤ) = d } :=
        ⟨fun ⟨_, h⟩ ↦ hd h.symm⟩
      rw [Fintype.card_eq_zero, Nat.cast_zero]
  | succ n ih =>
    rw [pow_succ, Finset.mul_sum, coeff_sum_laurent]
    have hlhs :
        ∑ s ∈ S,
          (((∑ s ∈ S, LaurentPolynomial.T s : LaurentPolynomial ℤ) ^ n) *
            LaurentPolynomial.T s).coeff d =
        ∑ s ∈ S, (Fintype.card { f : Fin n → ↥S // ∑ i : Fin n, (f i : ℤ) = d - s } : ℤ) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [coeff_mul_laurentT, ih]
    rw [hlhs, Fintype.card_congr (unrestrictedSuccEquiv S n d), Fintype.card_sigma]
    push_cast
    rw [Finset.sum_coe_sort S fun s ↦
      (Fintype.card { g : Fin n → ↥S // ∑ i : Fin n, (g i : ℤ) = d - s } : ℤ)]

/-- Without the nonnegativity constraint `y ≥ 0`, the number of `n`-step walks from `(0, 0)` to
`(n, 0)` with steps in `S` equals the constant term `[t^0] (∑ s ∈ S, t^s)^n`
(`main.tex` lines 288–293). -/
theorem card_unrestrictedWalk_eq_laurentPolynomial_coeff (S : Finset ℤ) (n : ℕ) :
    (Fintype.card (UnrestrictedWalk S n) : ℤ) =
      ((∑ s ∈ S, LaurentPolynomial.T s : LaurentPolynomial ℤ) ^ n).coeff 0 := by
  rw [laurent_sum_pow_coeff]
  refine congrArg Nat.cast (Fintype.card_congr
    { toFun := fun w ↦ ⟨fun i ↦ ⟨w.1 i, w.2.1 i⟩, w.2.2⟩
      invFun := fun f ↦ ⟨fun i ↦ (f.1 i : ℤ), fun i ↦ (f.1 i).2, f.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl })

end Papers.arxiv_2305_09030
