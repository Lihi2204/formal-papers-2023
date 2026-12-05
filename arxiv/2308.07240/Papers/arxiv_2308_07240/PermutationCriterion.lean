module
/- Source paper attribution (adapted work):
   Original source: Son Nguyen, "The Cactus Group Property for Ordinal Sums of Disjoint Unions
   of Chains", arXiv:2308.07240 (v1), https://arxiv.org/abs/2308.07240v1.
   Copyright © 2023 Son Nguyen, licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without
   warranties per Section 5 of CC BY 4.0).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source
   preprint; nothing herein implies endorsement by the original author or licensor. -/

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Int.ModEq

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric-Group Permutation Model and Cactus-Compatibility Criterion

Formalization of the symmetric-group / modular-arithmetic model of promotion, evacuation, and
interval reversal on ordered set partitions in `Equiv.Perm (Fin n)` and the complete numerical
classification of the permutation cactus-compatibility condition `(t_i q_{j,k})^2 = 1` for
shifted adjacent transpositions.

Given `p n q : ℕ`, we model the action of the `1`-indexed Bender--Knuth involutions on the middle
block of size `n` in an ordinal sum of sizes `(p, n, q)` by the shifted adjacent transpositions
`shiftedAdjPerm n p i : Equiv.Perm (Fin n)`, which act as `swap ⟨i - p - 1, _⟩ ⟨i - p, _⟩` for
`p < i < p + n` and as `1` otherwise. Using the polymorphic Berenstein--Kirillov words
`CactusGroup.bkPromWord`, `CactusGroup.bkEvacWord`, and `CactusGroup.bkIntervalWord`, we establish
explicit closed-form formulas on `Fin n` for promotion, evacuation, shifted evacuation, and cyclic
interval reversal, expressed via the `1`-indexed positive residue `posMod a n ∈ {1, ..., n}`. We
then completely classify `IsPermCactusCompatible p n q` across all regimes `n ≤ 2`, `n = 3`, and
`3 < n`.

## Main declarations

- `posMod`: `1`-indexed positive residue in `{1, ..., n}` (`((a - 1) % n).toNat + 1`), together
  with `posMod_pos`, `posMod_le`, `posMod_modEq`, `posMod_eq_iff`, `posMod_of_mem_Icc`,
  `posMod_nat_eq_ite`, `posMod_congr`, and concrete benchmark evaluations.
- `stdAdjPerm`, `shiftedAdjPerm`: standard and `p`-shifted `1`-indexed adjacent transpositions in
  `Equiv.Perm (Fin n)`, with involution and non-adjacent commutation laws.
- `bkPromWord_stdAdjPerm_apply`, `bkPromWord_stdAdjPerm_pow_apply`,
  `bkPromWord_stdAdjPerm_pow_self`, `bkEvacWord_stdAdjPerm_apply`: explicit formulas for standard
  promotion, its powers, and standard evacuation on `Fin n`.
- `bkEvacWord_shiftedAdjPerm_of_le`, `bkEvacWord_shiftedAdjPerm_of_lt`,
  `bkEvacWord_shiftedAdjPerm_of_ge`: piecewise formula for shifted evacuation words.
- `dihedralReflect`, `cyclicFlipPerm`, `bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm`: dihedral
  reflection, cyclic interval reversal permutation reversing `[m - ℓ, ..., m] mod n`, and the
  dihedral conjugation identity.
- `IsPermCactusCompatible`, `isPermCactusCompatible_iff_commute`,
  `isPermCactusCompatible_of_le_two`, `bkIntervalWord_shiftedAdjPerm_eq_one_of_sub_le`,
  `isPermCactusCompatible_of_gt`, `isPermCactusCompatible_iff_of_eq_sub_four`,
  `isPermCactusCompatible_iff_of_eq_sub_gt_four`, `isPermCactusCompatible_three_iff`,
  `isPermCactusCompatible_of_three_lt_iff`: complete numerical classification of permutation cactus
  compatibility.

## Source correspondence

- `main.tex` (`arXiv:2308.07240v1`):
  - Section 1 Remark (line 167): `posMod`.
  - Section 4, `\label{lem:q_k-neck}`: `bkEvacWord_shiftedAdjPerm_of_le`,
    `bkEvacWord_shiftedAdjPerm_of_lt`, `bkEvacWord_shiftedAdjPerm_of_ge`.
  - Section 4, `\label{cor:q_jk-neck}`: `cyclicFlipPerm`,
    `bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm`.
  - Section 4, `\label{lem:bound}`: `bkIntervalWord_shiftedAdjPerm_eq_one_of_sub_le`.
  - Section 4, `\label{cor:cond1}`: `isPermCactusCompatible_of_gt`.
  - Section 4, `\label{lem:cond2}`: `isPermCactusCompatible_iff_of_eq_sub_four`.
  - Section 4, `\label{lem:cond3}`: `isPermCactusCompatible_iff_of_eq_sub_gt_four`.
  - Section 4, `\label{thm:main-thm}` (permutation form):
    `isPermCactusCompatible_of_le_two`, `isPermCactusCompatible_three_iff`,
    `isPermCactusCompatible_of_three_lt_iff`.

## Formalization Notes

In `arXiv:2308.07240v1`, Proposition `\label{prop:D3}` (and its restated version in Section 1)
asserts as a corollary that if $p \le q - 1$, then $(p, 3, q)$ is not cactus-compatible, which
contradicts case (2) immediately above it whenever $p = q - 1$ and $q \equiv 2 \pmod{3}$; the
permutation criterion `isPermCactusCompatible_three_iff` establishes the sharp condition
`q - 1 < p ∨ ((p : ℤ) = (q : ℤ) - 1 ∧ posMod q 3 ≠ 1 ∧ posMod q 3 ≠ 3)` (equivalently
`posMod q 3 = 2` in the second case).
-/

@[expose] public section

namespace CactusGroup

/-- Descending product `t_m * ... * t_1` of adjacent generators `t`. -/
def bkDescProd {G : Type*} [Monoid G] (t : ℕ → G) : ℕ → G
  | 0 => 1
  | r + 1 => t (r + 1) * bkDescProd t r

@[simp] lemma bkDescProd_zero {G : Type*} [Monoid G] (t : ℕ → G) : bkDescProd t 0 = 1 := rfl
lemma bkDescProd_succ {G : Type*} [Monoid G] (t : ℕ → G) (r : ℕ) :
    bkDescProd t (r + 1) = t (r + 1) * bkDescProd t r := rfl

/-- Promotion word `∂_k = t_{k-1} * ... * t_1`. -/
def bkPromWord {G : Type*} [Monoid G] (t : ℕ → G) (k : ℕ) : G := bkDescProd t (k - 1)

lemma bkPromWord_def {G : Type*} [Monoid G] (t : ℕ → G) (k : ℕ) :
    bkPromWord t k = bkDescProd t (k - 1) := rfl
@[simp] lemma bkPromWord_zero {G : Type*} [Monoid G] (t : ℕ → G) : bkPromWord t 0 = 1 := rfl
@[simp] lemma bkPromWord_one {G : Type*} [Monoid G] (t : ℕ → G) : bkPromWord t 1 = 1 := rfl

/-- Prefix evacuation word `q_m = ∂_2 * ∂_3 * ... * ∂_{m+1}`. -/
def bkEvacWord {G : Type*} [Monoid G] (t : ℕ → G) : ℕ → G
  | 0 => 1
  | m + 1 => bkEvacWord t m * bkDescProd t (m + 1)

@[simp] lemma bkEvacWord_zero {G : Type*} [Monoid G] (t : ℕ → G) : bkEvacWord t 0 = 1 := rfl
lemma bkEvacWord_succ {G : Type*} [Monoid G] (t : ℕ → G) (m : ℕ) :
    bkEvacWord t (m + 1) = bkEvacWord t m * bkDescProd t (m + 1) := rfl

/-- Interval evacuation word `q_{j,k} = q_{k-1} * q_{k-j} * q_{k-1}`. -/
def bkIntervalWord {G : Type*} [Monoid G] (t : ℕ → G) (j k : ℕ) : G :=
  bkEvacWord t (k - 1) * bkEvacWord t (k - j) * bkEvacWord t (k - 1)

lemma bkIntervalWord_def {G : Type*} [Monoid G] (t : ℕ → G) (j k : ℕ) :
    bkIntervalWord t j k =
      bkEvacWord t (k - 1) * bkEvacWord t (k - j) * bkEvacWord t (k - 1) := rfl

lemma mul_comm_of_comm {G : Type*} [Monoid G] {a b g : G}
    (ha : a * g = g * a) (hb : b * g = g * b) : (a * b) * g = g * (a * b) := by
  rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

lemma conj_inv_of_inv {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) : (a * b * a) * (a * b * a) = 1 := by
  calc (a * b * a) * (a * b * a) = a * b * (a * a) * b * a := by group
    _ = a * (b * b) * a := by rw [ha]; group
    _ = 1 := by rw [hb, mul_one, ha]

private lemma bkDescProd_comm_t {G : Type*} [Monoid G] {n : ℕ} {t : ℕ → G}
    (hcomm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {m r : ℕ} (hmr : m + 1 < r) (hr : r < n) : bkDescProd t m * t r = t r * bkDescProd t m := by
  induction m with
  | zero => simp
  | succ d ih =>
    exact mul_comm_of_comm (hcomm (d + 1) r (by omega) (by omega) hr) (ih (by omega))

private lemma bkEvacWord_comm_t {G : Type*} [Monoid G] {n : ℕ} {t : ℕ → G}
    (hcomm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {m r : ℕ} (hmr : m + 1 < r) (hr : r < n) : bkEvacWord t m * t r = t r * bkEvacWord t m := by
  induction m with
  | zero => simp
  | succ d ih =>
    exact mul_comm_of_comm (ih (by omega)) (bkDescProd_comm_t hcomm (by omega) hr)

private lemma bkEvacWord_succ_eq_inv_mul {G : Type*} [Group G] {n : ℕ} {t : ℕ → G}
    (hinv : ∀ k, 1 ≤ k → k < n → t k * t k = 1)
    (hcomm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {m : ℕ} (hm : m + 1 < n) :
    bkEvacWord t (m + 1) = (bkDescProd t (m + 1))⁻¹ * bkEvacWord t m := by
  induction m with
  | zero =>
    simp only [bkEvacWord_succ, bkEvacWord_zero, one_mul, mul_one, bkDescProd_succ, bkDescProd_zero]
    exact (inv_eq_of_mul_eq_one_right (hinv 1 le_rfl hm)).symm
  | succ d ih =>
    have hti : (t (d + 2))⁻¹ = t (d + 2) := inv_eq_of_mul_eq_one_right (hinv (d + 2) (by omega) hm)
    have h1 : bkEvacWord t (d + 2) = ((bkDescProd t (d + 1))⁻¹ * bkEvacWord t d) *
        (t (d + 2) * bkDescProd t (d + 1)) := by
      rw [bkEvacWord_succ (m := d + 1), ih (by omega), bkDescProd_succ (r := d + 1)]
    have h2 : (bkDescProd t (d + 2))⁻¹ = (bkDescProd t (d + 1))⁻¹ * t (d + 2) := by
      rw [bkDescProd_succ (r := d + 1), mul_inv_rev, hti]
    rw [h1, mul_assoc, ← mul_assoc (bkEvacWord t d), bkEvacWord_comm_t hcomm (by omega) hm,
      ← mul_assoc, ← mul_assoc, ← h2, mul_assoc, ← bkEvacWord_succ]

lemma bkEvacWord_mul_self_bounded {G : Type*} [Group G] {n : ℕ} {t : ℕ → G}
    (hinv : ∀ k, 1 ≤ k → k < n → t k * t k = 1)
    (hcomm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {m : ℕ} (hm : m < n) : bkEvacWord t m * bkEvacWord t m = 1 := by
  induction m with
  | zero => simp
  | succ d ih =>
    have h1 : bkEvacWord t (d + 1) * bkEvacWord t (d + 1) =
        (bkEvacWord t d * bkDescProd t (d + 1)) * ((bkDescProd t (d + 1))⁻¹ * bkEvacWord t d) :=
      congr_arg₂ (· * ·) rfl (bkEvacWord_succ_eq_inv_mul hinv hcomm hm)
    rw [h1, mul_assoc, ← mul_assoc (bkDescProd t (d + 1)), mul_inv_cancel, one_mul, ih (by omega)]

/-- Every prefix evacuation word `bkEvacWord t m` is an involution. -/
theorem bkEvacWord_mul_self_of_forall {G : Type*} [Group G] {t : ℕ → G}
    (hinv : ∀ i, t i * t i = 1) (hcomm : ∀ i j, i + 1 < j → t i * t j = t j * t i) (m : ℕ) :
    bkEvacWord t m * bkEvacWord t m = 1 :=
  bkEvacWord_mul_self_bounded (n := m + 1) (fun k _ _ ↦ hinv k)
    (fun i j _ hij _ ↦ hcomm i j hij) (Nat.lt_succ_self m)

/-- Every interval evacuation word `bkIntervalWord t j k` is an involution. -/
theorem bkIntervalWord_mul_self_of_forall {G : Type*} [Group G] {t : ℕ → G}
    (hinv : ∀ i, t i * t i = 1) (hcomm : ∀ i j, i + 1 < j → t i * t j = t j * t i)
    {j k : ℕ} (_hj : 1 ≤ j) (_hjk : j < k) : bkIntervalWord t j k * bkIntervalWord t j k = 1 :=
  conj_inv_of_inv (bkEvacWord_mul_self_of_forall hinv hcomm (k - 1))
    (bkEvacWord_mul_self_of_forall hinv hcomm (k - j))

/-- Recovery of `t i` from prefix evacuation words: `q_{i-1} * q_i * q_{i-1} * q_{i-2} = t i`. -/
theorem bkEvacWord_recover_t {G : Type*} [Group G] {n : ℕ} {t : ℕ → G}
    (hinv : ∀ k, 1 ≤ k → k < n → t k * t k = 1)
    (hcomm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) :
    bkEvacWord t (i - 1) * bkEvacWord t i * bkEvacWord t (i - 1) * bkEvacWord t (i - 2) = t i := by
  rcases i with _ | _ | r
  · omega
  · simp [bkEvacWord_succ, bkDescProd_succ]
  · have hq1 := bkEvacWord_mul_self_bounded hinv hcomm (m := r + 1) (by omega)
    have hq0 := bkEvacWord_mul_self_bounded hinv hcomm (m := r) (by omega)
    have hdual := bkEvacWord_succ_eq_inv_mul hinv hcomm (m := r) (by omega)
    have h1 : bkEvacWord t (r + 1) * bkEvacWord t (r + 2) = t (r + 2) * bkDescProd t (r + 1) := by
      rw [bkEvacWord_succ (m := r + 1), ← mul_assoc, hq1, one_mul, bkDescProd_succ]
    calc bkEvacWord t (r + 1) * bkEvacWord t (r + 2) * bkEvacWord t (r + 1) * bkEvacWord t r
        = t (r + 2) * (bkDescProd t (r + 1) * (bkDescProd t (r + 1))⁻¹) *
            (bkEvacWord t r * bkEvacWord t r) := by rw [h1, hdual]; group
      _ = t (r + 2) := by rw [mul_inv_cancel, mul_one, hq0, mul_one]

private lemma bkDescProd_conj_of_comm {G : Type*} [Group G] {n : ℕ} {t : ℕ → G}
    (hinv : ∀ k, 1 ≤ k → k < n → t k * t k = 1) {a m : ℕ} (ham : a ≤ m) (hm : m < n) {x : G}
    (hx : ∀ i, a < i → i ≤ m → x * t i = t i * x) :
    (bkDescProd t m)⁻¹ * x * bkDescProd t m = (bkDescProd t a)⁻¹ * x * bkDescProd t a := by
  induction m with
  | zero =>
    obtain rfl : a = 0 := by omega
    rfl
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; rfl
    · have hti : (t (k + 1))⁻¹ = t (k + 1) :=
        inv_eq_of_mul_eq_one_right (hinv (k + 1) (by omega) hm)
      have hxt : t (k + 1) * x * t (k + 1) = x := by
        rw [← hx (k + 1) (by omega) le_rfl, mul_assoc, hinv (k + 1) (by omega) hm, mul_one]
      calc (bkDescProd t (k + 1))⁻¹ * x * bkDescProd t (k + 1)
          = (bkDescProd t k)⁻¹ * (t (k + 1) * x * t (k + 1)) * bkDescProd t k := by
              rw [bkDescProd_succ, mul_inv_rev, hti]; group
        _ = (bkDescProd t a)⁻¹ * x * bkDescProd t a := by
              rw [hxt]; exact ih (by omega) (by omega) (fun i h1 h2 ↦ hx i h1 (by omega))

private lemma bkEvacWord_conj_inner {G : Type*} [Group G] {n : ℕ} {t : ℕ → G}
    (hinv : ∀ k, 1 ≤ k → k < n → t k * t k = 1)
    (hcomm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {b m c : ℕ} (hbm : b < m) (hmc : m + c < n) :
    bkEvacWord t (m + c) * (bkEvacWord t m * bkEvacWord t b * bkEvacWord t m) *
      bkEvacWord t (m + c) = bkEvacWord t (b + c) * bkEvacWord t b * bkEvacWord t (b + c) := by
  induction c with
  | zero =>
    have hqm := bkEvacWord_mul_self_bounded hinv hcomm (m := m) (by omega)
    have hqb := bkEvacWord_mul_self_bounded hinv hcomm (m := b) (by omega)
    calc bkEvacWord t m * (bkEvacWord t m * bkEvacWord t b * bkEvacWord t m) * bkEvacWord t m
        = (bkEvacWord t m * bkEvacWord t m) * bkEvacWord t b *
            (bkEvacWord t m * bkEvacWord t m) := by group
      _ = bkEvacWord t (b + 0) * bkEvacWord t b * bkEvacWord t (b + 0) := by
            rw [hqm, one_mul, mul_one, Nat.add_zero, hqb, one_mul]
  | succ d ih =>
    have hstep1 := bkEvacWord_succ_eq_inv_mul hinv hcomm (m := m + d) (by omega)
    have hstep2 := bkEvacWord_succ_eq_inv_mul hinv hcomm (m := b + d) (by omega)
    have hconj := bkDescProd_conj_of_comm hinv (a := b + d + 1) (m := m + d + 1) (by omega)
      (by omega) (x := bkEvacWord t (b + d) * bkEvacWord t b * bkEvacWord t (b + d))
      (fun i hi1 hi2 ↦ mul_comm_of_comm
        (mul_comm_of_comm (bkEvacWord_comm_t hcomm (by omega) (by omega))
          (bkEvacWord_comm_t hcomm (by omega) (by omega)))
        (bkEvacWord_comm_t hcomm (by omega) (by omega)))
    have hsplit : bkEvacWord t (m + (d + 1)) * (bkEvacWord t m * bkEvacWord t b * bkEvacWord t m) *
        bkEvacWord t (m + (d + 1)) = (bkDescProd t (m + d + 1))⁻¹ *
        (bkEvacWord t (m + d) * (bkEvacWord t m * bkEvacWord t b * bkEvacWord t m) *
          bkEvacWord t (m + d)) * bkDescProd t (m + d + 1) := by
      have hm1 : m + (d + 1) = (m + d) + 1 := by omega
      rw [hm1]; conv_lhs => arg 1; arg 1; rw [hstep1]
      conv_lhs => arg 2; rw [bkEvacWord_succ]
      group
    rw [hsplit, ih (by omega), hconj]
    calc (bkDescProd t (b + d + 1))⁻¹ *
            (bkEvacWord t (b + d) * bkEvacWord t b * bkEvacWord t (b + d)) *
            bkDescProd t (b + d + 1)
        = ((bkDescProd t (b + d + 1))⁻¹ * bkEvacWord t (b + d)) * bkEvacWord t b *
            (bkEvacWord t (b + d) * bkDescProd t (b + d + 1)) := by group
      _ = bkEvacWord t (b + (d + 1)) * bkEvacWord t b * bkEvacWord t (b + (d + 1)) := by
            rw [← hstep2, ← bkEvacWord_succ, show b + d + 1 = b + (d + 1) by omega]

lemma bkEvacWord_conj_interval {G : Type*} [Group G] {n : ℕ} {t : ℕ → G}
    (hinv : ∀ k, 1 ≤ k → k < n → t k * t k = 1)
    (hcomm : ∀ i j, 1 ≤ i → i + 1 < j → j < n → t i * t j = t j * t i)
    {r s q : ℕ} (hr : 1 ≤ r) (hrs : r < s) (hsq : s ≤ q) (hq : q ≤ n) :
    bkEvacWord t (q - 1) * bkIntervalWord t r s * bkEvacWord t (q - 1) =
      bkIntervalWord t (1 + q - s) (1 + q - r) := by
  by_cases hr1 : r = 1
  · subst hr1
    have hqs := bkEvacWord_mul_self_bounded hinv hcomm (m := s - 1) (by omega)
    rw [bkIntervalWord_def, bkIntervalWord_def, show 1 + q - 1 - 1 = q - 1 by omega,
      show 1 + q - 1 - (1 + q - s) = s - 1 by omega, hqs, one_mul]
  · have h := bkEvacWord_conj_inner hinv hcomm (b := s - r) (m := s - 1) (c := q - s)
      (by omega) (by omega)
    rw [show s - 1 + (q - s) = q - 1 by omega, show s - r + (q - s) = 1 + q - r - 1 by omega] at h
    rw [bkIntervalWord_def, bkIntervalWord_def, show 1 + q - r - (1 + q - s) = s - r by omega]
    exact h

end CactusGroup

namespace Papers.arxiv_2308_07240

/-! ### 1-indexed positive residue `posMod` -/

section PosMod

/-- The `1`-indexed positive residue of an integer `a` modulo a natural number `n`, taking values
in `{1, ..., n}` whenever `0 < n` (defined as `((a - 1) % n).toNat + 1`). -/
def posMod (a : ℤ) (n : ℕ) : ℕ := ((a - 1) % (n : ℤ)).toNat + 1

lemma posMod_def (a : ℤ) (n : ℕ) : posMod a n = ((a - 1) % (n : ℤ)).toNat + 1 := rfl

/-- `posMod a n` is always at least `1`. -/
lemma posMod_pos (a : ℤ) (n : ℕ) : 1 ≤ posMod a n := by
  rw [posMod_def]; omega

/-- For `0 < n`, `posMod a n` is at most `n`. -/
lemma posMod_le (a : ℤ) {n : ℕ} (hn : 0 < n) : posMod a n ≤ n := by
  rw [posMod_def]
  have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hlt : (a - 1) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos (a - 1) hn'
  have hnn : 0 ≤ (a - 1) % (n : ℤ) := Int.emod_nonneg (a - 1) (ne_of_gt hn')
  omega

/-- For `0 < n`, `posMod a n` is congruent to `a` modulo `n`. -/
lemma posMod_modEq (a : ℤ) {n : ℕ} (hn : 0 < n) : (posMod a n : ℤ) ≡ a [ZMOD n] := by
  rw [posMod_def]
  have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnn : 0 ≤ (a - 1) % (n : ℤ) := Int.emod_nonneg (a - 1) (ne_of_gt hn')
  have hcast : ((((a - 1) % (n : ℤ)).toNat + 1 : ℕ) : ℤ) = (a - 1) % (n : ℤ) + 1 := by
    push_cast; rw [Int.toNat_of_nonneg hnn]
  rw [hcast, Int.ModEq]
  have h1 : ((a - 1) % (n : ℤ) + 1) % (n : ℤ) = (a - 1 + 1) % (n : ℤ) := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  simp [h1]

/-- Characterization of `posMod a n = m` for `0 < n`: `m ∈ {1, ..., n}` and `m ≡ a [ZMOD n]`. -/
lemma posMod_eq_iff {a : ℤ} {n m : ℕ} (hn : 0 < n) :
    posMod a n = m ↔ 1 ≤ m ∧ m ≤ n ∧ (m : ℤ) ≡ a [ZMOD n] := by
  constructor
  · rintro rfl
    exact ⟨posMod_pos a n, posMod_le a hn, posMod_modEq a hn⟩
  · rintro ⟨hm1, hmn, hmod⟩
    have hdiff : ((posMod a n : ℤ) : ℤ) ≡ (m : ℤ) [ZMOD n] :=
      (posMod_modEq a hn).trans hmod.symm
    obtain ⟨k, hk⟩ := Int.ModEq.dvd hdiff.symm
    have h1 : 1 ≤ posMod a n := posMod_pos a n
    have h2 : posMod a n ≤ n := posMod_le a hn
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega

/-- Any natural number `m` with `1 ≤ m ≤ n` satisfies `posMod m n = m`. -/
lemma posMod_of_mem_Icc {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) : posMod m n = m :=
  (posMod_eq_iff (by omega)).mpr ⟨hm1, hmn, Int.ModEq.refl _⟩

/-- For a natural number `q` and `0 < n`, `posMod q n` equals `n` if `q % n = 0` and `q % n`
otherwise. -/
lemma posMod_nat_eq_ite (q : ℕ) {n : ℕ} (hn : 0 < n) :
    posMod q n = if q % n = 0 then n else q % n := by
  split_ifs with h
  · rw [posMod_eq_iff hn]
    refine ⟨by omega, le_rfl, ?_⟩
    rw [Int.ModEq, Int.emod_self]
    have : ((q : ℤ) % (n : ℤ)) = ((q % n : ℕ) : ℤ) := by norm_cast
    rw [this, h]; rfl
  · rw [posMod_eq_iff hn]
    have hlt : q % n < n := Nat.mod_lt q hn
    refine ⟨by omega, by omega, ?_⟩
    rw [Int.ModEq]
    have : ((q % n : ℕ) : ℤ) = (q : ℤ) % (n : ℤ) := by norm_cast
    rw [this, Int.emod_emod]

/-- `posMod a n` depends only on the residue class of `a` modulo `n`. -/
lemma posMod_congr {a b : ℤ} {n : ℕ} (h : a ≡ b [ZMOD n]) : posMod a n = posMod b n := by
  rw [posMod_def, posMod_def]
  have h1 : (a - 1) % (n : ℤ) = (b - 1) % (n : ℤ) := h.sub_right 1
  rw [h1]

/-- Adding a multiple of `n` does not change `posMod`. -/
lemma posMod_add_mul_right (a : ℤ) (k : ℤ) (n : ℕ) : posMod (a + n * k) n = posMod a n :=
  posMod_congr (Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩)

/-- Adding `n` does not change `posMod`. -/
lemma posMod_add_right (a : ℤ) (n : ℕ) : posMod (a + n) n = posMod a n := by
  simpa using posMod_add_mul_right a 1 n

/-- Subtracting `n` does not change `posMod`. -/
lemma posMod_sub_right (a : ℤ) (n : ℕ) : posMod (a - n) n = posMod a n := by
  simpa [sub_eq_add_neg] using posMod_add_mul_right a (-1) n

lemma posMod_zero_four : posMod 0 4 = 4 := by decide
lemma posMod_two_three : posMod 2 3 = 2 := by decide
lemma posMod_six_three : posMod 6 3 = 3 := by decide
lemma posMod_neg_one_six : posMod (-1) 6 = 5 := by decide

end PosMod

/-! ### Standard and shifted adjacent transpositions in `Equiv.Perm (Fin n)` -/

section AdjPerms

/-- The `1`-indexed standard adjacent transposition `t_r` on `Fin n`, swapping `⟨r - 1, _⟩` and
`⟨r, _⟩` when `1 ≤ r < n` and acting as `1` otherwise. -/
def stdAdjPerm (n r : ℕ) : Equiv.Perm (Fin n) :=
  if h : 1 ≤ r ∧ r < n then Equiv.swap ⟨r - 1, by omega⟩ ⟨r, h.2⟩ else 1

lemma stdAdjPerm_def (n r : ℕ) :
    stdAdjPerm n r =
      if h : 1 ≤ r ∧ r < n then Equiv.swap (⟨r - 1, by omega⟩ : Fin n) ⟨r, h.2⟩ else 1 := rfl

lemma stdAdjPerm_of_bounds {n r : ℕ} (h1 : 1 ≤ r) (hr : r < n) :
    stdAdjPerm n r = Equiv.swap ⟨r - 1, by omega⟩ ⟨r, hr⟩ :=
  dite_eq_left ⟨h1, hr⟩

@[simp, grind =] lemma stdAdjPerm_zero (n : ℕ) : stdAdjPerm n 0 = 1 :=
  dite_eq_right (by omega)

lemma stdAdjPerm_of_ge {n r : ℕ} (hr : n ≤ r) : stdAdjPerm n r = 1 :=
  dite_eq_right (by omega)

/-- Every standard adjacent transposition is an involution. -/
@[simp, grind =] theorem stdAdjPerm_mul_self (n r : ℕ) : stdAdjPerm n r * stdAdjPerm n r = 1 := by
  rw [stdAdjPerm_def]
  split_ifs with h
  · exact Equiv.swap_mul_self _ _
  · simp

/-- Any permutation fixing both `a` and `b` commutes with `Equiv.swap a b`. -/
private lemma swap_comm_of_fixes {α : Type*} [DecidableEq α] {a b : α} {π : Equiv.Perm α}
    (ha : π a = a) (hb : π b = b) :
    Equiv.swap a b * π = π * Equiv.swap a b := by
  ext u
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hu1 : u = a
  · subst hu1; rw [ha, Equiv.swap_apply_left, hb]
  · by_cases hu2 : u = b
    · subst hu2; rw [hb, Equiv.swap_apply_right, ha]
    · have hne1 : π u ≠ a := fun h ↦ hu1 (π.injective (h.trans ha.symm))
      have hne2 : π u ≠ b := fun h ↦ hu2 (π.injective (h.trans hb.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hu1 hu2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Non-adjacent standard transpositions commute: `t_r t_s = t_s t_r` for `r + 1 < s`. -/
theorem stdAdjPerm_comm_of_lt (n : ℕ) {r s : ℕ} (hrs : r + 1 < s) :
    stdAdjPerm n r * stdAdjPerm n s = stdAdjPerm n s * stdAdjPerm n r := by
  rw [stdAdjPerm_def, stdAdjPerm_def]
  split_ifs with hr hs
  · refine swap_comm_of_fixes ?_ ?_
    · exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    · exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  · simp
  · simp
  · simp

/-- The `p`-shifted `1`-indexed adjacent transposition on `Fin n`, equal to `stdAdjPerm n (i - p)`
for `p < i` and `1` for `i ≤ p`. -/
def shiftedAdjPerm (n p i : ℕ) : Equiv.Perm (Fin n) :=
  if p < i then stdAdjPerm n (i - p) else 1

lemma shiftedAdjPerm_def (n p i : ℕ) :
    shiftedAdjPerm n p i = if p < i then stdAdjPerm n (i - p) else 1 := rfl

lemma shiftedAdjPerm_of_le {n p i : ℕ} (hi : i ≤ p) : shiftedAdjPerm n p i = 1 :=
  ite_eq_right (by omega)

lemma shiftedAdjPerm_of_gt {n p i : ℕ} (hi : p < i) :
    shiftedAdjPerm n p i = stdAdjPerm n (i - p) :=
  ite_eq_left hi

lemma shiftedAdjPerm_of_ge {n p i : ℕ} (hi : p + n ≤ i) : shiftedAdjPerm n p i = 1 := by
  rw [shiftedAdjPerm_def]
  split_ifs with h
  · exact stdAdjPerm_of_ge (by omega)
  · rfl

@[simp, grind =] lemma shiftedAdjPerm_add (n p r : ℕ) :
    shiftedAdjPerm n p (p + r) = stdAdjPerm n r := by
  rcases r with _ | r
  · simp [shiftedAdjPerm_of_le]
  · rw [shiftedAdjPerm_of_gt (by omega), Nat.add_sub_cancel_left]

/-- Every shifted adjacent transposition is an involution. -/
@[simp, grind =] theorem shiftedAdjPerm_mul_self (n p i : ℕ) :
    shiftedAdjPerm n p i * shiftedAdjPerm n p i = 1 := by
  rw [shiftedAdjPerm_def]
  split_ifs
  · exact stdAdjPerm_mul_self n (i - p)
  · simp

/-- Non-adjacent shifted transpositions commute for `i + 1 < j`. -/
theorem shiftedAdjPerm_comm_of_lt (n p : ℕ) {i j : ℕ} (hij : i + 1 < j) :
    shiftedAdjPerm n p i * shiftedAdjPerm n p j = shiftedAdjPerm n p j * shiftedAdjPerm n p i := by
  rw [shiftedAdjPerm_def, shiftedAdjPerm_def]
  split_ifs with hi hj
  · exact stdAdjPerm_comm_of_lt n (by omega)
  · simp
  · simp
  · simp

end AdjPerms

/-! ### Explicit formulas for promotion, evacuation, and shifted evacuation -/

section PromEvacFormulas

private lemma bkDescProd_stdAdjPerm_apply {n m : ℕ} (hm : m < n) (u : Fin n) :
    (CactusGroup.bkDescProd (stdAdjPerm n) m u).val =
      if u.val = 0 then m else if u.val ≤ m then u.val - 1 else u.val := by
  induction m generalizing u with
  | zero =>
    simp only [CactusGroup.bkDescProd_zero, Equiv.Perm.coe_one, id_eq]
    split_ifs <;> omega
  | succ r ih =>
    rw [CactusGroup.bkDescProd_succ, Equiv.Perm.coe_mul, Function.comp_apply,
      stdAdjPerm_of_bounds (by omega) hm]
    set v := CactusGroup.bkDescProd (stdAdjPerm n) r u
    have hv : v.val = if u.val = 0 then r else if u.val ≤ r then u.val - 1 else u.val :=
      ih (by omega) u
    by_cases hu0 : u.val = 0
    · have hvr : v = ⟨r, by omega⟩ := Fin.ext (by rw [hv, ite_eq_left hu0])
      rw [ite_eq_left hu0, hvr]
      have hsub : r + 1 - 1 = r := by omega
      simp [hsub]
    · by_cases hur : u.val ≤ r
      · have hvv : v.val = u.val - 1 := by rw [hv, ite_eq_right hu0, ite_eq_left hur]
        have hne1 : v ≠ ⟨r + 1 - 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : v ≠ ⟨r + 1, hm⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ite_eq_right hu0, ite_eq_left (by omega), hvv]
      · by_cases hueq : u.val = r + 1
        · have hvv : v = ⟨r + 1, hm⟩ :=
            Fin.ext (by rw [hv, ite_eq_right hu0, ite_eq_right hur, hueq])
          rw [hvv, Equiv.swap_apply_right, ite_eq_right hu0, ite_eq_left (by omega)]
          dsimp; omega
        · have hvv : v.val = u.val := by rw [hv, ite_eq_right hu0, ite_eq_right hur]
          have hne1 : v ≠ ⟨r + 1 - 1, by omega⟩ :=
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : v ≠ ⟨r + 1, hm⟩ :=
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ite_eq_right hu0,
            ite_eq_right (by omega), hvv]

/-- Explicit action of the standard promotion word `∂_k` (`1 ≤ k ≤ n`) on `Fin n`: it sends
`0 ↦ k - 1`, `u ↦ u - 1` for `0 < u < k`, and fixes `u ≥ k`. -/
theorem bkPromWord_stdAdjPerm_apply {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (u : Fin n) :
    (CactusGroup.bkPromWord (stdAdjPerm n) k u).val =
      if u.val = 0 then k - 1 else if u.val < k then u.val - 1 else u.val := by
  rw [CactusGroup.bkPromWord_def, bkDescProd_stdAdjPerm_apply (by omega) u]
  split_ifs <;> omega

/-- Explicit formula for the `r`-th power of the full `n`-cycle promotion `∂_n`: in `1`-indexed
coordinates, `∂_n^r` subtracts `r` modulo `n`. -/
theorem bkPromWord_stdAdjPerm_pow_apply {n : ℕ} (hn : 0 < n) (r : ℕ) (u : Fin n) :
    (((CactusGroup.bkPromWord (stdAdjPerm n) n) ^ r) u).val + 1 =
      posMod ((u.val + 1 : ℤ) - r) n := by
  induction r with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.cast_zero, sub_zero]
    have hu : u.val < n := u.isLt
    have hcast : ((u.val + 1 : ℕ) : ℤ) = (u.val : ℤ) + 1 := by push_cast; rfl
    rw [← hcast]
    exact (posMod_of_mem_Icc (m := u.val + 1) (by omega) (by omega)).symm
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply,
      bkPromWord_stdAdjPerm_apply (by omega) le_rfl]
    set v := ((CactusGroup.bkPromWord (stdAdjPerm n) n) ^ k) u
    have hv : posMod ((u.val + 1 : ℤ) - k) n = v.val + 1 := ih.symm
    have hvlt : v.val < n := v.isLt
    rw [posMod_eq_iff hn] at hv
    obtain ⟨_, _, hmod⟩ := hv
    symm; rw [posMod_eq_iff hn]
    by_cases h0 : v.val = 0
    · rw [ite_eq_left h0]
      refine ⟨by omega, by omega, ?_⟩
      have hv1 : ((v.val + 1 : ℕ) : ℤ) = 1 := by omega
      rw [hv1] at hmod
      have hcast : ((n - 1 + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
      rw [hcast]
      have hstep : (n : ℤ) ≡ 0 [ZMOD n] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
      have hstep2 : (1 : ℤ) - 1 ≡ ((u.val + 1 : ℤ) - k) - 1 [ZMOD n] := hmod.sub_right 1
      have hstep3 : (0 : ℤ) ≡ (u.val + 1 : ℤ) - ((k + 1 : ℕ) : ℤ) [ZMOD n] := by
        simpa [sub_sub, Nat.cast_add] using hstep2
      exact hstep.trans hstep3
    · rw [ite_eq_right h0, ite_eq_left hvlt]
      refine ⟨by omega, by omega, ?_⟩
      have hcast : ((v.val - 1 + 1 : ℕ) : ℤ) = ((v.val + 1 : ℕ) : ℤ) - 1 := by omega
      rw [hcast]
      have hstep2 : ((v.val + 1 : ℕ) : ℤ) - 1 ≡ ((u.val + 1 : ℤ) - k) - 1 [ZMOD n] :=
        hmod.sub_right 1
      simpa [sub_sub, Nat.cast_add] using hstep2

/-- The full promotion word `∂_n` on `Fin n` has order dividing `n`: `∂_n^n = 1`. -/
@[simp, grind =] theorem bkPromWord_stdAdjPerm_pow_self (n : ℕ) :
    (CactusGroup.bkPromWord (stdAdjPerm n) n) ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · ext u
    have h := bkPromWord_stdAdjPerm_pow_apply hn n u
    rw [posMod_sub_right] at h
    have hcast : ((u.val + 1 : ℕ) : ℤ) = (u.val : ℤ) + 1 := by push_cast; rfl
    have h2 : posMod (u.val + 1 : ℤ) n = u.val + 1 := by
      rw [← hcast]; exact posMod_of_mem_Icc (m := u.val + 1) (by omega) (by omega)
    rw [h2] at h
    simp only [Equiv.Perm.coe_one, id_eq]; omega

/-- Explicit action of the standard evacuation word `q_{k-1}` (`1 ≤ k ≤ n`) on `Fin n`: it
reverses `{0, ..., k - 1}` and fixes `{k, ..., n - 1}`. -/
theorem bkEvacWord_stdAdjPerm_apply {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (u : Fin n) :
    (CactusGroup.bkEvacWord (stdAdjPerm n) (k - 1) u).val =
      if u.val < k then k - 1 - u.val else u.val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  clear hk1
  rw [Nat.add_sub_cancel]
  induction m generalizing u with
  | zero =>
    simp only [CactusGroup.bkEvacWord_zero, Equiv.Perm.coe_one, id_eq]
    split_ifs <;> omega
  | succ r ih =>
    rw [CactusGroup.bkEvacWord_succ, Equiv.Perm.coe_mul, Function.comp_apply]
    set v := CactusGroup.bkDescProd (stdAdjPerm n) (r + 1) u
    have hv : v.val = if u.val = 0 then r + 1 else if u.val ≤ r + 1 then u.val - 1 else u.val :=
      bkDescProd_stdAdjPerm_apply (by omega) u
    rw [ih v (by omega)]
    by_cases hu0 : u.val = 0
    · have hvv : v.val = r + 1 := by rw [hv, ite_eq_left hu0]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), hvv]; omega
    · by_cases hur : u.val < r + 2
      · have hvv : v.val = u.val - 1 := by rw [hv, ite_eq_right hu0, ite_eq_left (by omega)]
        rw [ite_eq_left (by omega), ite_eq_left hur, hvv]; omega
      · have hvv : v.val = u.val := by rw [hv, ite_eq_right hu0, ite_eq_right (by omega)]
        rw [ite_eq_right (by omega), ite_eq_right hur, hvv]

private lemma bkDescProd_shiftedAdjPerm_of_le {n p m : ℕ} (hm : m ≤ p) :
    CactusGroup.bkDescProd (shiftedAdjPerm n p) m = 1 := by
  induction m with
  | zero => rfl
  | succ r ih =>
    rw [CactusGroup.bkDescProd_succ, shiftedAdjPerm_of_le (by omega), ih (by omega), one_mul]

private lemma bkDescProd_shiftedAdjPerm_of_gt {n p m : ℕ} (hpm : p < m) (hmn : m < p + n) :
    CactusGroup.bkDescProd (shiftedAdjPerm n p) m =
      CactusGroup.bkDescProd (stdAdjPerm n) (m - p) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hpm
  clear hpm
  have hsub : p + r + 1 - p = r + 1 := by omega
  rw [hsub]; clear hsub
  induction r with
  | zero =>
    rw [Nat.add_zero, CactusGroup.bkDescProd_succ, CactusGroup.bkDescProd_succ,
      CactusGroup.bkDescProd_zero, mul_one, shiftedAdjPerm_of_gt (by omega),
      bkDescProd_shiftedAdjPerm_of_le le_rfl, mul_one]
    have h1 : p + 1 - p = 1 := by omega
    rw [h1]
  | succ s ih =>
    have hstep : p + (s + 1) + 1 = (p + s + 1) + 1 := by omega
    rw [hstep, CactusGroup.bkDescProd_succ, ih (by omega), shiftedAdjPerm_of_gt (by omega)]
    have h2 : p + s + 1 + 1 - p = s + 2 := by omega
    rw [h2]; rfl

private lemma bkDescProd_shiftedAdjPerm_of_ge {n p m : ℕ} (hn : 0 < n) (hm : p + n ≤ m) :
    CactusGroup.bkDescProd (shiftedAdjPerm n p) m =
      CactusGroup.bkPromWord (stdAdjPerm n) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero =>
    rw [Nat.add_zero]
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    rw [← Nat.add_assoc, CactusGroup.bkDescProd_succ, shiftedAdjPerm_of_ge (by omega), one_mul]
    rcases n' with _ | n''
    · simp [bkDescProd_shiftedAdjPerm_of_le le_rfl]
    · rw [bkDescProd_shiftedAdjPerm_of_gt (by omega) (by omega), CactusGroup.bkPromWord_def]
      have hsub : p + (n'' + 1) - p = n'' + 1 := by omega
      have hsub2 : n'' + 1 + 1 - 1 = n'' + 1 := by omega
      rw [hsub, hsub2]
  | succ r ih =>
    rw [← Nat.add_assoc, CactusGroup.bkDescProd_succ, shiftedAdjPerm_of_ge (by omega), one_mul, ih]

/-- If `k - 1 ≤ p`, then the shifted evacuation word `q_{k-1}` is the identity permutation. -/
theorem bkEvacWord_shiftedAdjPerm_of_le {n p k : ℕ} (hk : k - 1 ≤ p) :
    CactusGroup.bkEvacWord (shiftedAdjPerm n p) (k - 1) = 1 := by
  generalize hm : k - 1 = m at hk ⊢
  clear hm
  induction m with
  | zero => rfl
  | succ r ih =>
    rw [CactusGroup.bkEvacWord_succ, ih (by omega), bkDescProd_shiftedAdjPerm_of_le hk, mul_one]

/-- If `p < k - 1 < p + n`, then the shifted evacuation word `q_{k-1}` equals the standard
evacuation word `q_{k - 1 - p}` on `Fin n`. -/
theorem bkEvacWord_shiftedAdjPerm_of_lt {n p k : ℕ} (hp : p < k - 1) (hkn : k - 1 < p + n) :
    CactusGroup.bkEvacWord (shiftedAdjPerm n p) (k - 1) =
      CactusGroup.bkEvacWord (stdAdjPerm n) (k - 1 - p) := by
  generalize hm : k - 1 = m at hp hkn ⊢
  clear hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hp
  clear hp
  have hsub : p + r + 1 - p = r + 1 := by omega
  rw [hsub]; clear hsub
  induction r with
  | zero =>
    rw [Nat.add_zero, CactusGroup.bkEvacWord_succ, CactusGroup.bkEvacWord_succ,
      CactusGroup.bkEvacWord_zero, one_mul]
    have hp0 : CactusGroup.bkEvacWord (shiftedAdjPerm n p) p = 1 := by
      have h := bkEvacWord_shiftedAdjPerm_of_le (n := n) (p := p) (k := p + 1) (by omega)
      simpa only [Nat.add_sub_cancel] using h
    rw [hp0, one_mul, bkDescProd_shiftedAdjPerm_of_gt (by omega) (by omega)]
    have h1 : p + 1 - p = 1 := by omega
    rw [h1]
  | succ s ih =>
    have hstep : p + (s + 1) + 1 = (p + s + 1) + 1 := by omega
    rw [hstep, CactusGroup.bkEvacWord_succ, ih (by omega),
      bkDescProd_shiftedAdjPerm_of_gt (by omega) (by omega)]
    have h2 : p + s + 1 + 1 - p = s + 2 := by omega
    rw [h2]; rfl

/-- If `0 < n` and `p + n ≤ k - 1`, then the shifted evacuation word `q_{k-1}` equals
`q_{n-1} * ∂_n^(k - p - n)` on `Fin n`. -/
theorem bkEvacWord_shiftedAdjPerm_of_ge {n p k : ℕ} (hn : 0 < n) (hk : p + n ≤ k - 1) :
    CactusGroup.bkEvacWord (shiftedAdjPerm n p) (k - 1) =
      CactusGroup.bkEvacWord (stdAdjPerm n) (n - 1) *
        (CactusGroup.bkPromWord (stdAdjPerm n) n) ^ (k - p - n) := by
  have hk_eq : k - p - n = (k - 1) - (p + n) + 1 := by omega
  rw [hk_eq]
  generalize hm : k - 1 = m at hk ⊢
  clear hm hk_eq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  have hsub : p + n + d - (p + n) + 1 = d + 1 := by omega
  rw [hsub]; clear hsub
  induction d with
  | zero =>
    rw [Nat.add_zero, zero_add, pow_one]
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    rw [← Nat.add_assoc, CactusGroup.bkEvacWord_succ, Nat.add_sub_cancel,
      bkDescProd_shiftedAdjPerm_of_ge (by omega) (by omega)]
    congr 1
    rcases n' with _ | n''
    · simp only [Nat.add_zero, CactusGroup.bkEvacWord_zero]
      have h := bkEvacWord_shiftedAdjPerm_of_le (n := 1) (p := p) (k := p + 1) (by omega)
      simpa only [Nat.add_sub_cancel] using h
    · have h := bkEvacWord_shiftedAdjPerm_of_lt (n := n'' + 2) (p := p) (k := p + n'' + 2)
        (by omega) (by omega)
      have h1 : p + n'' + 2 - 1 = p + (n'' + 1) := by omega
      rw [h1] at h
      have h2 : p + (n'' + 1) - p = n'' + 1 := by omega
      rw [h2] at h; exact h
  | succ r ih =>
    rw [← Nat.add_assoc, CactusGroup.bkEvacWord_succ, ih,
      bkDescProd_shiftedAdjPerm_of_ge hn (by omega), mul_assoc, ← pow_succ]

end PromEvacFormulas

/-! ### Cyclic interval reversal and dihedral conjugation -/

section CyclicFlip

/-- The dihedral reflection `ρ_r = q_{n-1} * ∂_n^r` in `Equiv.Perm (Fin n)`. -/
def dihedralReflect (n r : ℕ) : Equiv.Perm (Fin n) :=
  CactusGroup.bkEvacWord (stdAdjPerm n) (n - 1) * (CactusGroup.bkPromWord (stdAdjPerm n) n) ^ r

lemma dihedralReflect_def (n r : ℕ) :
    dihedralReflect n r =
      CactusGroup.bkEvacWord (stdAdjPerm n) (n - 1) *
        (CactusGroup.bkPromWord (stdAdjPerm n) n) ^ r := rfl

private lemma dihedralReflect_apply {n : ℕ} (hn : 0 < n) (r : ℕ) (u : Fin n) :
    (dihedralReflect n r u).val + 1 = posMod ((r : ℤ) - u.val) n := by
  rw [dihedralReflect_def, Equiv.Perm.coe_mul, Function.comp_apply,
    bkEvacWord_stdAdjPerm_apply (by omega) le_rfl]
  set v := ((CactusGroup.bkPromWord (stdAdjPerm n) n) ^ r) u
  have hvlt : v.val < n := v.isLt
  rw [ite_eq_left hvlt]
  have hv : posMod ((u.val + 1 : ℤ) - r) n = v.val + 1 :=
    (bkPromWord_stdAdjPerm_pow_apply hn r u).symm
  rw [posMod_eq_iff hn] at hv
  obtain ⟨_, _, hmod⟩ := hv
  symm; rw [posMod_eq_iff hn]
  refine ⟨by omega, by omega, ?_⟩
  have hcast : ((n - 1 - v.val + 1 : ℕ) : ℤ) = (n : ℤ) + 1 - ((v.val + 1 : ℕ) : ℤ) := by omega
  rw [hcast]
  have h1 : (n : ℤ) + 1 - ((v.val + 1 : ℕ) : ℤ) ≡
      (n : ℤ) + 1 - ((u.val + 1 : ℤ) - r) [ZMOD n] :=
    (Int.ModEq.refl _).sub hmod
  have h2 : (n : ℤ) + 1 - ((u.val + 1 : ℤ) - r) ≡ (r : ℤ) - u.val [ZMOD n] :=
    Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  exact h1.trans h2

private lemma dihedralReflect_mul_self {n : ℕ} (hn : 0 < n) (r : ℕ) :
    dihedralReflect n r * dihedralReflect n r = 1 := by
  ext u
  rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq]
  have h1 := dihedralReflect_apply hn r (dihedralReflect n r u)
  have h2 := dihedralReflect_apply hn r u
  have hmod2 : (((dihedralReflect n r u).val + 1 : ℕ) : ℤ) ≡ (r : ℤ) - u.val [ZMOD n] := by
    rw [h2]; exact posMod_modEq _ hn
  have hsub : (r : ℤ) - (dihedralReflect n r u).val ≡ (u.val + 1 : ℤ) [ZMOD n] := by
    have hstep := (Int.ModEq.refl ((r : ℤ) + 1)).sub hmod2
    have hl : (r : ℤ) + 1 - (((dihedralReflect n r u).val + 1 : ℕ) : ℤ) =
        (r : ℤ) - (dihedralReflect n r u).val := by push_cast; ring
    have hr : (r : ℤ) + 1 - ((r : ℤ) - (u.val : ℤ)) = (u.val + 1 : ℤ) := by ring
    rw [hl, hr] at hstep; exact hstep
  rw [posMod_congr hsub] at h1
  have hcast : ((u.val + 1 : ℕ) : ℤ) = (u.val : ℤ) + 1 := by push_cast; rfl
  have h3 : posMod (u.val + 1 : ℤ) n = u.val + 1 := by
    rw [← hcast]; exact posMod_of_mem_Icc (m := u.val + 1) (by omega) (by omega)
  omega

/-- Cyclic interval reversal permutation on `Fin n`: for `0 < n` and `ℓ < n`, it reverses the
`ℓ + 1` elements with `1`-indexed residues `m - ℓ, m - ℓ + 1, ..., m (mod n)` (sending
`posMod (m - t) n - 1` to `posMod (m - (ℓ - t)) n - 1` for `0 ≤ t ≤ ℓ`) and fixes all other
elements of `Fin n`. Totalized to `1` when `n = 0` or `n ≤ ℓ`. -/
def cyclicFlipPerm (n : ℕ) (m : ℤ) (ℓ : ℕ) : Equiv.Perm (Fin n) :=
  if 0 < n ∧ ℓ < n then
    let r := posMod m n
    dihedralReflect n r * CactusGroup.bkEvacWord (stdAdjPerm n) ℓ * dihedralReflect n r
  else 1

lemma cyclicFlipPerm_def (n : ℕ) (m : ℤ) (ℓ : ℕ) :
    cyclicFlipPerm n m ℓ =
      if 0 < n ∧ ℓ < n then
        let r := posMod m n
        dihedralReflect n r * CactusGroup.bkEvacWord (stdAdjPerm n) ℓ * dihedralReflect n r
      else 1 := rfl

/-- `cyclicFlipPerm n m ℓ` depends only on `m mod n`. -/
lemma cyclicFlipPerm_congr {n : ℕ} {m₁ m₂ : ℤ} (hm : m₁ ≡ m₂ [ZMOD n]) (ℓ : ℕ) :
    cyclicFlipPerm n m₁ ℓ = cyclicFlipPerm n m₂ ℓ := by
  rw [cyclicFlipPerm_def, cyclicFlipPerm_def, posMod_congr hm]

/-- Every cyclic interval reversal is an involution. -/
@[simp, grind =] theorem cyclicFlipPerm_mul_self (n : ℕ) (m : ℤ) (ℓ : ℕ) :
    cyclicFlipPerm n m ℓ * cyclicFlipPerm n m ℓ = 1 := by
  rw [cyclicFlipPerm_def]
  split_ifs with h
  · dsimp only
    have hρ : dihedralReflect n (posMod m n) * dihedralReflect n (posMod m n) = 1 :=
      dihedralReflect_mul_self h.1 _
    have he : CactusGroup.bkEvacWord (stdAdjPerm n) ℓ *
        CactusGroup.bkEvacWord (stdAdjPerm n) ℓ = 1 :=
      CactusGroup.bkEvacWord_mul_self_of_forall (stdAdjPerm_mul_self n)
        (fun i j hij ↦ stdAdjPerm_comm_of_lt n hij) ℓ
    calc (dihedralReflect n (posMod m n) * CactusGroup.bkEvacWord (stdAdjPerm n) ℓ *
            dihedralReflect n (posMod m n)) *
          (dihedralReflect n (posMod m n) * CactusGroup.bkEvacWord (stdAdjPerm n) ℓ *
            dihedralReflect n (posMod m n))
        = dihedralReflect n (posMod m n) * CactusGroup.bkEvacWord (stdAdjPerm n) ℓ *
            (dihedralReflect n (posMod m n) * dihedralReflect n (posMod m n)) *
            CactusGroup.bkEvacWord (stdAdjPerm n) ℓ * dihedralReflect n (posMod m n) := by
            simp only [mul_assoc]
      _ = dihedralReflect n (posMod m n) *
            (CactusGroup.bkEvacWord (stdAdjPerm n) ℓ * CactusGroup.bkEvacWord (stdAdjPerm n) ℓ) *
            dihedralReflect n (posMod m n) := by rw [hρ, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [he, mul_one, hρ]
  · simp

/-- Explicit action of `cyclicFlipPerm n m ℓ` on the `t`-th element (`0 ≤ t ≤ ℓ`) of the reversed
cyclic interval: it sends `posMod (m - t) n - 1` to `posMod (m - (ℓ - t)) n - 1`. -/
theorem cyclicFlipPerm_apply_of_le {n : ℕ} {m : ℤ} {ℓ t : ℕ} (hn : 0 < n) (hℓ : ℓ < n)
    (ht : t ≤ ℓ) :
    cyclicFlipPerm n m ℓ ⟨posMod (m - t) n - 1, by
      have := posMod_le (m - t) hn; have := posMod_pos (m - t) n; omega⟩ =
      ⟨posMod (m - (ℓ - t : ℕ)) n - 1, by
        have := posMod_le (m - (ℓ - t : ℕ)) hn
        have := posMod_pos (m - (ℓ - t : ℕ)) n; omega⟩ := by
  rw [cyclicFlipPerm_def, ite_eq_left ⟨hn, hℓ⟩]
  dsimp only
  set r := posMod m n
  have hr_mod : (r : ℤ) ≡ m [ZMOD n] := posMod_modEq m hn
  have hx_eq : dihedralReflect n r ⟨t, by omega⟩ =
      ⟨posMod (m - t) n - 1, by
        have := posMod_le (m - t) hn; have := posMod_pos (m - t) n; omega⟩ := by
    apply Fin.ext
    have h1 := dihedralReflect_apply hn r ⟨t, by omega⟩
    dsimp at h1 ⊢
    rw [posMod_congr (hr_mod.sub_right (t : ℤ))] at h1; omega
  have hy_eq : dihedralReflect n r ⟨ℓ - t, by omega⟩ =
      ⟨posMod (m - (ℓ - t : ℕ)) n - 1, by
        have := posMod_le (m - (ℓ - t : ℕ)) hn
        have := posMod_pos (m - (ℓ - t : ℕ)) n; omega⟩ := by
    apply Fin.ext
    have h1 := dihedralReflect_apply hn r ⟨ℓ - t, by omega⟩
    dsimp at h1 ⊢
    rw [posMod_congr (hr_mod.sub_right ((ℓ - t : ℕ) : ℤ))] at h1; omega
  have hρ_inv : dihedralReflect n r (dihedralReflect n r ⟨t, by omega⟩) = ⟨t, by omega⟩ := by
    simpa using Equiv.Perm.ext_iff.mp (dihedralReflect_mul_self hn r) ⟨t, by omega⟩
  rw [← hx_eq, ← hy_eq]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, hρ_inv]
  congr 1; apply Fin.ext
  have he := bkEvacWord_stdAdjPerm_apply (n := n) (k := ℓ + 1) (by omega) (by omega) ⟨t, by omega⟩
  rw [Nat.add_sub_cancel] at he
  rw [he, ite_eq_left (show (⟨t, by omega⟩ : Fin n).val < ℓ + 1 by dsimp; omega)]

/-- Value-level evaluation of `cyclicFlipPerm n m ℓ`: if `u.val + 1 = posMod (m - t) n` for some
`t ≤ ℓ`, then `(cyclicFlipPerm n m ℓ u).val + 1 = posMod (m - (ℓ - t)) n`. -/
lemma cyclicFlipPerm_apply_val_of_eq {n : ℕ} {m : ℤ} {ℓ t : ℕ} (hn : 0 < n) (hℓ : ℓ < n)
    (ht : t ≤ ℓ) {u : Fin n} (hu : u.val + 1 = posMod (m - t) n) :
    (cyclicFlipPerm n m ℓ u).val + 1 = posMod (m - (ℓ - t : ℕ)) n := by
  have hu_eq : u = ⟨posMod (m - t) n - 1, by
      have := posMod_le (m - t) hn; have := posMod_pos (m - t) n; omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hu_eq, cyclicFlipPerm_apply_of_le hn hℓ ht]
  dsimp; have := posMod_pos (m - (ℓ - t : ℕ)) n; omega

/-- `cyclicFlipPerm n m ℓ` fixes every `u : Fin n` whose `1`-indexed residue does not lie in
`{m - t mod n | 0 ≤ t ≤ ℓ}`. -/
theorem cyclicFlipPerm_apply_of_not_mem {n : ℕ} {m : ℤ} {ℓ : ℕ} (hn : 0 < n) (hℓ : ℓ < n)
    (u : Fin n) (hu : ∀ t ≤ ℓ, u.val + 1 ≠ posMod (m - t) n) :
    cyclicFlipPerm n m ℓ u = u := by
  rw [cyclicFlipPerm_def, ite_eq_left ⟨hn, hℓ⟩]
  dsimp only
  set r := posMod m n
  set w := dihedralReflect n r u
  have hw_ge : ℓ + 1 ≤ w.val := by
    by_contra hlt; push Not at hlt
    have h1 : dihedralReflect n r w = u := by
      simpa [w] using Equiv.Perm.ext_iff.mp (dihedralReflect_mul_self hn r) u
    have h2 := dihedralReflect_apply hn r w
    rw [h1] at h2
    rw [posMod_congr ((posMod_modEq m hn).sub_right (w.val : ℤ))] at h2
    exact hu w.val (by omega) h2
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  have he : CactusGroup.bkEvacWord (stdAdjPerm n) ℓ w = w := by
    apply Fin.ext
    have h := bkEvacWord_stdAdjPerm_apply (n := n) (k := ℓ + 1) (by omega) (by omega) w
    rw [Nat.add_sub_cancel] at h
    rw [h, ite_eq_right (by omega)]
  change dihedralReflect n r (CactusGroup.bkEvacWord (stdAdjPerm n) ℓ w) = u
  rw [he]
  simpa [w] using Equiv.Perm.ext_iff.mp (dihedralReflect_mul_self hn r) u

private lemma bkEvacWord_shiftedAdjPerm_eq_dihedralReflect {n p r : ℕ} (hn : 0 < n) :
    CactusGroup.bkEvacWord (shiftedAdjPerm n p) (p + n + r - 1) = dihedralReflect n r := by
  rcases r with _ | r'
  · rw [Nat.add_zero, dihedralReflect_def, pow_zero, mul_one]
    rcases Nat.eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
    · simp only [Nat.add_sub_cancel, Nat.sub_self, CactusGroup.bkEvacWord_zero]
      have h := bkEvacWord_shiftedAdjPerm_of_le (n := 1) (p := p) (k := p + 1) (by omega)
      simpa only [Nat.add_sub_cancel] using h
    · have h := bkEvacWord_shiftedAdjPerm_of_lt (n := n) (p := p) (k := p + n) (by omega) (by omega)
      have hsub : p + n - 1 - p = n - 1 := by omega
      rw [hsub] at h; exact h
  · have h := bkEvacWord_shiftedAdjPerm_of_ge (n := n) (p := p) (k := p + n + (r' + 1)) hn
      (by omega)
    have hsub : p + n + (r' + 1) - p - n = r' + 1 := by omega
    rw [hsub] at h; exact h

private lemma dihedralReflect_eq_mod {n r : ℕ} (hn : 0 < n) :
    dihedralReflect n r = dihedralReflect n (posMod r n) := by
  ext u
  have h1 := dihedralReflect_apply hn r u
  have h2 := dihedralReflect_apply hn (posMod r n) u
  rw [posMod_congr ((posMod_modEq r hn).sub_right (u.val : ℤ))] at h2
  omega

/-- If `0 < n`, `k = p + n + r`, and `p < k - j < p + n`, then the shifted interval reversal
word `q_{j,k}` equals `cyclicFlipPerm n (posMod r n) (k - j - p)`. -/
theorem bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm {n p j k r : ℕ} (hn : 0 < n)
    (hk : k = p + n + r) (hlo : p < k - j) (hhi : k - j < p + n) :
    CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k =
      cyclicFlipPerm n (posMod r n) (k - j - p) := by
  have hℓ : k - j - p < n := by omega
  rw [CactusGroup.bkIntervalWord_def, cyclicFlipPerm_def, ite_eq_left ⟨hn, hℓ⟩]
  dsimp only
  have hm_eq : posMod (posMod r n : ℤ) n = posMod r n :=
    posMod_of_mem_Icc (posMod_pos r n) (posMod_le r hn)
  rw [hm_eq, hk, bkEvacWord_shiftedAdjPerm_eq_dihedralReflect hn, dihedralReflect_eq_mod hn]
  have hmid : CactusGroup.bkEvacWord (shiftedAdjPerm n p) (p + n + r - j) =
      CactusGroup.bkEvacWord (stdAdjPerm n) (p + n + r - j - p) := by
    have h := bkEvacWord_shiftedAdjPerm_of_lt (n := n) (p := p) (k := p + n + r - j + 1)
      (by omega) (by omega)
    simpa only [Nat.add_sub_cancel] using h
  rw [hmid]

end CyclicFlip

/-! ### Permutation cactus compatibility and complete classification -/

section Classification

/-- Permutation cactus-compatibility of a triple `(p, n, q)`: every shifted adjacent transposition
`t_i` and shifted interval reversal `q_{j,k}` with `1 ≤ i`, `i + 1 < j < k ≤ p + n + q` satisfy
`(t_i q_{j,k})^2 = 1` in `Equiv.Perm (Fin n)`. -/
def IsPermCactusCompatible (p n q : ℕ) : Prop :=
  ∀ ⦃i j k : ℕ⦄, 1 ≤ i → i + 1 < j → j < k → k ≤ p + n + q →
    (shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) ^ 2 = 1

lemma isPermCactusCompatible_def (p n q : ℕ) :
    IsPermCactusCompatible p n q ↔
      ∀ ⦃i j k : ℕ⦄, 1 ≤ i → i + 1 < j → j < k → k ≤ p + n + q →
        (shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) ^ 2 = 1 :=
  Iff.rfl

/-- Since `t_i` and `q_{j,k}` are involutions, `(t_i q_{j,k})^2 = 1` is equivalent to commutation
`t_i q_{j,k} = q_{j,k} t_i`. -/
theorem isPermCactusCompatible_iff_commute (p n q : ℕ) :
    IsPermCactusCompatible p n q ↔
      ∀ ⦃i j k : ℕ⦄, 1 ≤ i → i + 1 < j → j < k → k ≤ p + n + q →
        shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k =
          CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k * shiftedAdjPerm n p i := by
  constructor
  · intro h i j k hi hij hjk hkn
    have hinv := shiftedAdjPerm_mul_self n p i
    have hqinv := CactusGroup.bkIntervalWord_mul_self_of_forall (shiftedAdjPerm_mul_self n p)
      (fun a b hab ↦ shiftedAdjPerm_comm_of_lt n p hab) (by omega) hjk
    have hsq := h hi hij hjk hkn
    calc shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k
        = shiftedAdjPerm n p i * 1 * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k := by
            rw [mul_one]
      _ = shiftedAdjPerm n p i *
            (shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) ^ 2 *
            CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k := by rw [hsq]
      _ = (shiftedAdjPerm n p i * shiftedAdjPerm n p i) *
            (CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k * shiftedAdjPerm n p i) *
            (CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k *
              CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) := by
            rw [sq]; simp only [mul_assoc]
      _ = CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k * shiftedAdjPerm n p i := by
            rw [hinv, one_mul, hqinv, mul_one]
  · intro h i j k hi hij hjk hkn
    have hinv := shiftedAdjPerm_mul_self n p i
    have hqinv := CactusGroup.bkIntervalWord_mul_self_of_forall (shiftedAdjPerm_mul_self n p)
      (fun a b hab ↦ shiftedAdjPerm_comm_of_lt n p hab) (by omega) hjk
    have hcomm := h hi hij hjk hkn
    calc (shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) ^ 2
        = shiftedAdjPerm n p i *
            (CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k * shiftedAdjPerm n p i) *
            CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k := by
            rw [sq]; simp only [mul_assoc]
      _ = (shiftedAdjPerm n p i * shiftedAdjPerm n p i) *
            (CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k *
              CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) := by
            rw [← hcomm]; simp only [mul_assoc]
      _ = 1 := by rw [hinv, hqinv, mul_one]

/-- Every triple `(p, n, q)` with `n ≤ 2` is permutation cactus-compatible. -/
theorem isPermCactusCompatible_of_le_two {p n q : ℕ} (hn : n ≤ 2) :
    IsPermCactusCompatible p n q := by
  rw [isPermCactusCompatible_iff_commute]
  intro i j k _ _ _ _
  have hcomm : ∀ x y : Equiv.Perm (Fin n), x * y = y * x := by
    interval_cases n
    · intro x y; exact Subsingleton.elim _ _
    · intro x y; exact Subsingleton.elim _ _
    · have hcase : ∀ x : Equiv.Perm (Fin 2), x = 1 ∨ x = Equiv.swap 0 1 := by
        intro x
        by_cases h0 : x 0 = 0
        · left; ext b; fin_cases b
          · simpa using h0
          · have hne : x 1 ≠ x 0 := x.injective.ne (by decide)
            rw [h0] at hne
            have h1 := (x 1).isLt
            have hne' : (x 1).val ≠ 0 := fun h ↦ hne (Fin.ext h)
            dsimp; omega
        · right
          have hx0 : x 0 = 1 := by
            have h0lt := (x 0).isLt
            exact Fin.ext (by have : (x 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h); omega)
          ext b; fin_cases b
          · simp [hx0]
          · have hne : x 1 ≠ x 0 := x.injective.ne (by decide)
            rw [hx0] at hne
            have h1 := (x 1).isLt
            have hx1 : (x 1).val = 0 := by
              have : (x 1).val ≠ 1 := fun h ↦ hne (Fin.ext h); omega
            simp [hx1]
      intro x y
      rcases hcase x with rfl | rfl <;> rcases hcase y with rfl | rfl <;> simp
  exact hcomm _ _

/-- If `k - j ≤ p`, then the shifted interval reversal `q_{j,k}` acts trivially on `Fin n`. -/
theorem bkIntervalWord_shiftedAdjPerm_eq_one_of_sub_le {n p j k : ℕ} (h : k - j ≤ p) :
    CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k = 1 := by
  rw [CactusGroup.bkIntervalWord_def]
  have hmid : CactusGroup.bkEvacWord (shiftedAdjPerm n p) (k - j) = 1 := by
    have h' := bkEvacWord_shiftedAdjPerm_of_le (n := n) (p := p) (k := k - j + 1) (by omega)
    simpa only [Nat.add_sub_cancel] using h'
  rw [hmid, mul_one]
  exact CactusGroup.bkEvacWord_mul_self_of_forall (shiftedAdjPerm_mul_self n p)
    (fun a b hab ↦ shiftedAdjPerm_comm_of_lt n p hab) (k - 1)

/-- If `q + n - 4 < p`, then `(p, n, q)` is permutation cactus-compatible. -/
theorem isPermCactusCompatible_of_gt {p n q : ℕ} (h : (q : ℤ) + n - 4 < p) :
    IsPermCactusCompatible p n q := by
  rw [isPermCactusCompatible_iff_commute]
  intro i j k _ hij _ hkn
  by_cases hip : i ≤ p
  · rw [shiftedAdjPerm_of_le hip, one_mul, mul_one]
  · rw [bkIntervalWord_shiftedAdjPerm_eq_one_of_sub_le (by omega), mul_one, one_mul]

private lemma stdAdjPerm_comm_cyclicFlipPerm_of_disjoint {n s ℓ : ℕ} {m : ℤ}
    (hn : 0 < n) (hs1 : 1 ≤ s) (hsn : s < n) (hℓ : ℓ < n)
    (hdisj1 : ∀ t ≤ ℓ, s ≠ posMod (m - t) n)
    (hdisj2 : ∀ t ≤ ℓ, s + 1 ≠ posMod (m - t) n) :
    stdAdjPerm n s * cyclicFlipPerm n m ℓ = cyclicFlipPerm n m ℓ * stdAdjPerm n s := by
  rw [stdAdjPerm_of_bounds hs1 hsn]
  refine swap_comm_of_fixes ?_ ?_
  · exact cyclicFlipPerm_apply_of_not_mem hn hℓ ⟨s - 1, by omega⟩
      (fun t ht ↦ by dsimp; have := hdisj1 t ht; omega)
  · exact cyclicFlipPerm_apply_of_not_mem hn hℓ ⟨s, hsn⟩
      (fun t ht ↦ by dsimp; exact hdisj2 t ht)

private lemma bkIntervalWord_stdAdjPerm_apply {n a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbn : b ≤ n) (u : Fin n) :
    (CactusGroup.bkIntervalWord (stdAdjPerm n) a b u).val =
      if a - 1 ≤ u.val ∧ u.val ≤ b - 1 then a + b - 2 - u.val else u.val := by
  rw [CactusGroup.bkIntervalWord_def]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  have h1 := bkEvacWord_stdAdjPerm_apply (n := n) (k := b) (by omega) hbn u
  set v := CactusGroup.bkEvacWord (stdAdjPerm n) (b - 1) u
  have h2 := bkEvacWord_stdAdjPerm_apply (n := n) (k := b - a + 1) (by omega) (by omega) v
  rw [Nat.add_sub_cancel] at h2
  set w := CactusGroup.bkEvacWord (stdAdjPerm n) (b - a) v
  rw [bkEvacWord_stdAdjPerm_apply (n := n) (k := b) (by omega) hbn w]
  by_cases hub : u.val < b
  · have hv : v.val = b - 1 - u.val := by rw [h1, ite_eq_left hub]
    by_cases hua : a - 1 ≤ u.val
    · have hw : w.val = b - a - v.val := by rw [h2, ite_eq_left (by omega)]
      rw [ite_eq_left (by omega), ite_eq_left ⟨hua, by omega⟩]; omega
    · have hw : w.val = v.val := by rw [h2, ite_eq_right (by omega)]
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
  · have hv : v.val = u.val := by rw [h1, ite_eq_right hub]
    have hw : w.val = v.val := by rw [h2, ite_eq_right (by omega)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega

private lemma posMod_zero_eq {n : ℕ} (hn : 0 < n) : posMod 0 n = n :=
  (posMod_eq_iff hn).mpr ⟨by omega, le_rfl, Int.modEq_zero_iff_dvd.mpr dvd_rfl⟩

private lemma stdAdjPerm_one_not_comm_cyclicFlip_one_one {n : ℕ} (hn : 3 ≤ n) :
    stdAdjPerm n 1 * cyclicFlipPerm n 1 1 ≠ cyclicFlipPerm n 1 1 * stdAdjPerm n 1 := by
  intro hcomm
  have heq := Equiv.Perm.ext_iff.mp hcomm ⟨0, by omega⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply] at heq
  have hn0 : 0 < n := by omega
  have hcf0 : cyclicFlipPerm n 1 1 ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
    have hval := cyclicFlipPerm_apply_val_of_eq (n := n) (m := 1) (ℓ := 1) (t := 0)
      hn0 (by omega) (by omega) (u := ⟨0, by omega⟩) (by
        dsimp; simpa using (posMod_of_mem_Icc (m := 1) le_rfl (by omega)).symm)
    have hpm : posMod ((1 : ℤ) - ((1 - 0 : ℕ) : ℤ)) n = n := by simpa using posMod_zero_eq hn0
    exact Fin.ext (by dsimp; omega)
  have hcf1 : cyclicFlipPerm n 1 1 ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    apply cyclicFlipPerm_apply_of_not_mem hn0 (by omega)
    intro t ht; dsimp; interval_cases t
    · have : posMod ((1 : ℤ) - (0 : ℕ)) n = 1 := by
        simpa using posMod_of_mem_Icc (m := 1) le_rfl (by omega)
      omega
    · have : posMod ((1 : ℤ) - (1 : ℕ)) n = n := by simpa using posMod_zero_eq hn0
      omega
  rw [hcf0, stdAdjPerm_of_bounds (by omega) (by omega), Equiv.swap_apply_left, hcf1] at heq
  rw [Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)] at heq
  have := congrArg Fin.val heq; dsimp at this; omega

private lemma stdAdjPerm_one_not_comm_cyclicFlip_two_two {n : ℕ} (hn : 3 < n) :
    stdAdjPerm n 1 * cyclicFlipPerm n 2 2 ≠ cyclicFlipPerm n 2 2 * stdAdjPerm n 1 := by
  intro hcomm
  have heq := Equiv.Perm.ext_iff.mp hcomm ⟨0, by omega⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply] at heq
  have hn0 : 0 < n := by omega
  have hcf0 : cyclicFlipPerm n 2 2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    have hval := cyclicFlipPerm_apply_val_of_eq (n := n) (m := 2) (ℓ := 2) (t := 1)
      hn0 (by omega) (by omega) (u := ⟨0, by omega⟩)
      (by dsimp; exact (posMod_of_mem_Icc (m := 1) le_rfl (by omega)).symm)
    have hpm : posMod ((2 : ℤ) - ((2 - 1 : ℕ) : ℤ)) n = 1 := by
      have h1 : (2 : ℤ) - ((2 - 1 : ℕ) : ℤ) = (1 : ℕ) := by norm_num
      rw [h1, posMod_of_mem_Icc (m := 1) le_rfl (by omega)]
    exact Fin.ext (by dsimp; omega)
  have hcf1 : cyclicFlipPerm n 2 2 ⟨1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    have hval := cyclicFlipPerm_apply_val_of_eq (n := n) (m := 2) (ℓ := 2) (t := 0)
      hn0 (by omega) (by omega) (u := ⟨1, by omega⟩)
      (by dsimp; exact (posMod_of_mem_Icc (m := 2) (by omega) (by omega)).symm)
    have hpm : posMod ((2 : ℤ) - ((2 - 0 : ℕ) : ℤ)) n = n := by
      have h0 : (2 : ℤ) - ((2 - 0 : ℕ) : ℤ) = 0 := by norm_num
      rw [h0, posMod_zero_eq hn0]
    exact Fin.ext (by dsimp; omega)
  rw [hcf0, stdAdjPerm_of_bounds (by omega) (by omega), Equiv.swap_apply_left, hcf1] at heq
  have := congrArg Fin.val heq; dsimp at this; omega

private lemma stdAdjPerm_one_not_comm_cyclicFlip_of_three_le {n m : ℕ}
    (hm3 : 3 ≤ m) (hmn : m ≤ n) :
    stdAdjPerm n 1 * cyclicFlipPerm n m (m - 2) ≠
      cyclicFlipPerm n m (m - 2) * stdAdjPerm n 1 := by
  intro hcomm
  have heq := Equiv.Perm.ext_iff.mp hcomm ⟨0, by omega⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply] at heq
  have hn0 : 0 < n := by omega
  have hcf0 : cyclicFlipPerm n m (m - 2) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    apply cyclicFlipPerm_apply_of_not_mem hn0 (by omega)
    intro t ht; dsimp
    have hcast : (m : ℤ) - t = ((m - t : ℕ) : ℤ) := by omega
    rw [hcast, posMod_of_mem_Icc (by omega) (by omega)]; omega
  have hcf1 : cyclicFlipPerm n m (m - 2) ⟨1, by omega⟩ = ⟨m - 1, by omega⟩ := by
    have hval := cyclicFlipPerm_apply_val_of_eq (n := n) (m := m) (ℓ := m - 2) (t := m - 2)
      hn0 (by omega) le_rfl (u := ⟨1, by omega⟩) (by
        dsimp
        have hsub : (m : ℤ) - ((m - 2 : ℕ) : ℤ) = (2 : ℕ) := by omega
        rw [hsub, posMod_of_mem_Icc (m := 2) (by omega) (by omega)])
    have hpm : posMod ((m : ℤ) - ((m - 2 - (m - 2) : ℕ) : ℤ)) n = m := by
      have hsub : (m : ℤ) - ((m - 2 - (m - 2) : ℕ) : ℤ) = (m : ℕ) := by omega
      rw [hsub, posMod_of_mem_Icc (m := m) (by omega) hmn]
    exact Fin.ext (by dsimp; omega)
  rw [hcf0, stdAdjPerm_of_bounds (by omega) (by omega), Equiv.swap_apply_left, hcf1] at heq
  have := congrArg Fin.val heq; dsimp at this; omega

private lemma cyclicFlipPerm_two_one {n : ℕ} (hn : 2 ≤ n) :
    cyclicFlipPerm n 2 1 = stdAdjPerm n 1 := by
  have hn0 : 0 < n := by omega
  ext u
  by_cases hu0 : u = ⟨0, by omega⟩
  · subst hu0
    have hval := cyclicFlipPerm_apply_val_of_eq (n := n) (m := 2) (ℓ := 1) (t := 1)
      hn0 (by omega) le_rfl (u := ⟨0, by omega⟩)
      (by dsimp; exact (posMod_of_mem_Icc (m := 1) le_rfl (by omega)).symm)
    have hpm : posMod ((2 : ℤ) - ((1 - 1 : ℕ) : ℤ)) n = 2 := by
      have h2 : (2 : ℤ) - ((1 - 1 : ℕ) : ℤ) = (2 : ℕ) := by norm_num
      rw [h2, posMod_of_mem_Icc (m := 2) (by omega) hn]
    rw [stdAdjPerm_of_bounds le_rfl (by omega), Equiv.swap_apply_left]; dsimp; omega
  · by_cases hu1 : u = ⟨1, by omega⟩
    · subst hu1
      have hval := cyclicFlipPerm_apply_val_of_eq (n := n) (m := 2) (ℓ := 1) (t := 0)
        hn0 (by omega) (by omega) (u := ⟨1, by omega⟩)
        (by dsimp; exact (posMod_of_mem_Icc (m := 2) (by omega) hn).symm)
      have hpm : posMod ((2 : ℤ) - ((1 - 0 : ℕ) : ℤ)) n = 1 := by
        have h1 : (2 : ℤ) - ((1 - 0 : ℕ) : ℤ) = (1 : ℕ) := by norm_num
        rw [h1, posMod_of_mem_Icc (m := 1) le_rfl (by omega)]
      rw [stdAdjPerm_of_bounds le_rfl (by omega), Equiv.swap_apply_right]; dsimp; omega
    · have hcf : cyclicFlipPerm n 2 1 u = u := by
        apply cyclicFlipPerm_apply_of_not_mem hn0 (by omega)
        intro t ht
        have hu_ge : 2 ≤ u.val := by
          by_contra hlt; push Not at hlt
          rcases (show u.val = 0 ∨ u.val = 1 by omega) with h0 | h1
          · exact hu0 (Fin.ext h0)
          · exact hu1 (Fin.ext h1)
        interval_cases t
        · have hsub : (2 : ℤ) - ((0 : ℕ) : ℤ) = (2 : ℕ) := by norm_num
          rw [hsub, posMod_of_mem_Icc (m := 2) (by omega) hn]; omega
        · have hsub : (2 : ℤ) - ((1 : ℕ) : ℤ) = (1 : ℕ) := by norm_num
          rw [hsub, posMod_of_mem_Icc (m := 1) le_rfl (by omega)]; omega
      rw [hcf, stdAdjPerm_of_bounds le_rfl (by omega), Equiv.swap_apply_of_ne_of_ne hu0 hu1]

/-- For all `3 ≤ n` and `p = q + n - 4`, `(p, n, q)` is permutation cactus-compatible if and only
if `posMod q n ≠ 1 ∧ posMod q n ≠ 3`. -/
theorem isPermCactusCompatible_iff_of_eq_sub_four {p n q : ℕ} (hn : 3 ≤ n)
    (hp : (p : ℤ) = (q : ℤ) + n - 4) :
    IsPermCactusCompatible p n q ↔ posMod q n ≠ 1 ∧ posMod q n ≠ 3 := by
  rw [isPermCactusCompatible_iff_commute]
  have hq_eq : CactusGroup.bkIntervalWord (shiftedAdjPerm n p) (p + 3) (2 * p + 4) =
      cyclicFlipPerm n (posMod q n) 1 := by
    have h := bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm (n := n) (p := p) (j := p + 3)
      (k := 2 * p + 4) (r := q) (by omega) (by omega) (by omega) (by omega)
    have hsub : 2 * p + 4 - (p + 3) - p = 1 := by omega
    rw [hsub] at h; exact h
  have ht_eq : shiftedAdjPerm n p (p + 1) = stdAdjPerm n 1 := shiftedAdjPerm_add n p 1
  constructor
  · intro h
    have hcomm := h (i := p + 1) (j := p + 3) (k := 2 * p + 4) (by omega) (by omega)
      (by omega) (by omega)
    rw [ht_eq, hq_eq] at hcomm
    refine ⟨fun hm1 ↦ ?_, fun hm3 ↦ ?_⟩
    · rw [hm1] at hcomm; exact stdAdjPerm_one_not_comm_cyclicFlip_one_one hn hcomm
    · rw [hm3] at hcomm
      exact stdAdjPerm_one_not_comm_cyclicFlip_of_three_le (n := n) (m := 3) le_rfl hn hcomm
  · rintro ⟨hm1, hm3⟩ i j k _ hij hjk hkn
    by_cases hip : i ≤ p
    · rw [shiftedAdjPerm_of_le hip, one_mul, mul_one]
    · by_cases hkj : k - j ≤ p
      · rw [bkIntervalWord_shiftedAdjPerm_eq_one_of_sub_le hkj, mul_one, one_mul]
      · have hi_eq : i = p + 1 := by omega
        have hj_eq : j = p + 3 := by omega
        have hk_eq : k = 2 * p + 4 := by omega
        subst hi_eq hj_eq hk_eq
        rw [ht_eq, hq_eq]
        set m := posMod q n
        have hm_pos : 1 ≤ m := posMod_pos q n
        have hm_le : m ≤ n := posMod_le q (by omega)
        by_cases hm2 : m = 2
        · rw [hm2, Nat.cast_ofNat, cyclicFlipPerm_two_one (by omega)]
        · apply stdAdjPerm_comm_cyclicFlipPerm_of_disjoint (by omega) le_rfl (by omega) (by omega)
          · intro t ht
            have hcast : (m : ℤ) - t = ((m - t : ℕ) : ℤ) := by omega
            rw [hcast, posMod_of_mem_Icc (by omega) (by omega)]; omega
          · intro t ht
            have hcast : (m : ℤ) - t = ((m - t : ℕ) : ℤ) := by omega
            rw [hcast, posMod_of_mem_Icc (by omega) (by omega)]; omega

/-- For `3 < n`, `4 < r`, and `p = q + n - r`, `(p, n, q)` is permutation cactus-compatible if and
only if `r - 1 < posMod q n`. -/
theorem isPermCactusCompatible_iff_of_eq_sub_gt_four {p n q r : ℕ} (hn : 3 < n) (hr : 4 < r)
    (hp : (p : ℤ) = (q : ℤ) + n - r) :
    IsPermCactusCompatible p n q ↔ r - 1 < posMod q n := by
  rw [isPermCactusCompatible_iff_commute]
  set m := posMod q n
  have hm_pos : 1 ≤ m := posMod_pos q n
  have hm_le : m ≤ n := posMod_le q (by omega)
  constructor
  · intro h
    by_contra hle; push Not at hle
    by_cases hm1 : m = 1
    · have hcomm := h (i := p + 1) (j := p + r - 1) (k := 2 * p + r)
        (by omega) (by omega) (by omega) (by omega)
      rw [shiftedAdjPerm_add, bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm (r := q)
        (by omega) (by omega) (by omega) (by omega)] at hcomm
      have hsub : 2 * p + r - (p + r - 1) - p = 1 := by omega
      rw [hsub] at hcomm
      change stdAdjPerm n 1 * cyclicFlipPerm n m 1 = cyclicFlipPerm n m 1 * stdAdjPerm n 1 at hcomm
      rw [hm1] at hcomm
      exact stdAdjPerm_one_not_comm_cyclicFlip_one_one (by omega) hcomm
    · by_cases hm2 : m = 2
      · have hcomm := h (i := p + 1) (j := p + r - 2) (k := 2 * p + r)
          (by omega) (by omega) (by omega) (by omega)
        rw [shiftedAdjPerm_add, bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm (r := q)
          (by omega) (by omega) (by omega) (by omega)] at hcomm
        have hsub : 2 * p + r - (p + r - 2) - p = 2 := by omega
        rw [hsub] at hcomm
        change stdAdjPerm n 1 * cyclicFlipPerm n m 2 =
          cyclicFlipPerm n m 2 * stdAdjPerm n 1 at hcomm
        rw [hm2] at hcomm
        exact stdAdjPerm_one_not_comm_cyclicFlip_two_two hn hcomm
      · have hcomm := h (i := p + 1) (j := p + r - m + 2) (k := 2 * p + r)
          (by omega) (by omega) (by omega) (by omega)
        rw [shiftedAdjPerm_add, bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm (r := q)
          (by omega) (by omega) (by omega) (by omega)] at hcomm
        have hsub : 2 * p + r - (p + r - m + 2) - p = m - 2 := by omega
        rw [hsub] at hcomm
        change stdAdjPerm n 1 * cyclicFlipPerm n m (m - 2) =
          cyclicFlipPerm n m (m - 2) * stdAdjPerm n 1 at hcomm
        exact stdAdjPerm_one_not_comm_cyclicFlip_of_three_le (by omega) hm_le hcomm
  · intro hrm i j k _ hij hjk hkn
    by_cases hip : i ≤ p
    · rw [shiftedAdjPerm_of_le hip, one_mul, mul_one]
    · by_cases hkj : k - j ≤ p
      · rw [bkIntervalWord_shiftedAdjPerm_eq_one_of_sub_le hkj, mul_one, one_mul]
      · set s := i - p
        have hs1 : 1 ≤ s := by omega
        have hi_eq : i = p + s := by omega
        rw [hi_eq, shiftedAdjPerm_add]
        by_cases hsn : n ≤ s
        · rw [stdAdjPerm_of_ge hsn, one_mul, mul_one]
        · push Not at hsn
          by_cases hk_lt : k < p + n
          · have hq_std : CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k =
                CactusGroup.bkIntervalWord (stdAdjPerm n) j (k - p) := by
              rw [CactusGroup.bkIntervalWord_def, CactusGroup.bkIntervalWord_def]
              have h1 := bkEvacWord_shiftedAdjPerm_of_lt (n := n) (p := p) (k := k)
                (by omega) (by omega)
              have h2 := bkEvacWord_shiftedAdjPerm_of_lt (n := n) (p := p) (k := k - j + 1)
                (by omega) (by omega)
              simp only [Nat.add_sub_cancel] at h2
              have ha1 : k - 1 - p = k - p - 1 := by omega
              have ha2 : k - j - p = k - p - j := by omega
              rw [h1, h2, ha1, ha2]
            rw [hq_std, stdAdjPerm_of_bounds hs1 hsn]
            refine swap_comm_of_fixes ?_ ?_
            · apply Fin.ext
              rw [bkIntervalWord_stdAdjPerm_apply (by omega) (by omega) (by omega)]
              dsimp; rw [ite_eq_right (by omega)]
            · apply Fin.ext
              rw [bkIntervalWord_stdAdjPerm_apply (by omega) (by omega) (by omega)]
              dsimp; rw [ite_eq_right (by omega)]
          · push Not at hk_lt
            set d := p + n + q - k
            have hdk : k = p + n + (q - d) := by omega
            have hℓ_lt : k - j - p < n := by omega
            rw [bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm (r := q - d) (by omega)
              hdk (by omega) (by omega)]
            have hpm_qd : posMod (q - d : ℕ) n = m - d := by
              rw [posMod_eq_iff (by omega)]
              refine ⟨by omega, by omega, ?_⟩
              have hcast1 : ((m - d : ℕ) : ℤ) = (m : ℤ) - d := by omega
              have hcast2 : ((q - d : ℕ) : ℤ) = (q : ℤ) - d := by omega
              rw [hcast1, hcast2]
              exact (posMod_modEq q (by omega)).sub_right (d : ℤ)
            rw [hpm_qd]
            apply stdAdjPerm_comm_cyclicFlipPerm_of_disjoint (by omega) hs1 hsn hℓ_lt
            · intro t ht
              have hcast : ((m - d : ℕ) : ℤ) - t = ((m - d - t : ℕ) : ℤ) := by omega
              rw [hcast, posMod_of_mem_Icc (by omega) (by omega)]; omega
            · intro t ht
              have hcast : ((m - d : ℕ) : ℤ) - t = ((m - d - t : ℕ) : ℤ) := by omega
              rw [hcast, posMod_of_mem_Icc (by omega) (by omega)]; omega

/-- Complete classification of permutation cactus compatibility for `n = 3`: `(p, 3, q)` is
permutation cactus-compatible if and only if `q - 1 < p` or `p = q - 1` with
`posMod q 3 ≠ 1 ∧ posMod q 3 ≠ 3` (equivalently `posMod q 3 = 2`). -/
theorem isPermCactusCompatible_three_iff (p q : ℕ) :
    IsPermCactusCompatible p 3 q ↔
      (q : ℤ) - 1 < p ∨ ((p : ℤ) = (q : ℤ) - 1 ∧ posMod q 3 ≠ 1 ∧ posMod q 3 ≠ 3) := by
  by_cases hgt : (q : ℤ) - 1 < p
  · refine ⟨fun _ ↦ Or.inl hgt, fun _ ↦ isPermCactusCompatible_of_gt (by omega)⟩
  · by_cases heq : (p : ℤ) = (q : ℤ) - 1
    · rw [isPermCactusCompatible_iff_of_eq_sub_four (n := 3) le_rfl (by omega)]
      exact ⟨fun h ↦ Or.inr ⟨heq, h⟩, fun h ↦ h.elim (fun h' ↦ by omega) (fun h' ↦ h'.2)⟩
    · constructor
      · intro hcomp; exfalso
        rw [isPermCactusCompatible_iff_commute] at hcomp
        set m := posMod q 3
        have hm_pos : 1 ≤ m := posMod_pos q 3
        have hm_le : m ≤ 3 := posMod_le q (by omega)
        rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with hm1 | hm2 | hm3
        · have hcomm' := hcomp (i := p + 1) (j := q + 2) (k := p + 3 + q)
            (by omega) (by omega) (by omega) le_rfl
          rw [shiftedAdjPerm_add, bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm (r := q)
            (by omega) rfl (by omega) (by omega)] at hcomm'
          have hsub : p + 3 + q - (q + 2) - p = 1 := by omega
          rw [hsub] at hcomm'
          change stdAdjPerm 3 1 * cyclicFlipPerm 3 m 1 =
            cyclicFlipPerm 3 m 1 * stdAdjPerm 3 1 at hcomm'
          rw [hm1] at hcomm'
          exact stdAdjPerm_one_not_comm_cyclicFlip_one_one le_rfl hcomm'
        · have hcomm' := hcomp (i := p + 1) (j := q + 1) (k := p + 3 + (q - 1))
            (by omega) (by omega) (by omega) (by omega)
          rw [shiftedAdjPerm_add, bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm (r := q - 1)
            (by omega) rfl (by omega) (by omega)] at hcomm'
          have hsub : p + 3 + (q - 1) - (q + 1) - p = 1 := by omega
          rw [hsub] at hcomm'
          have hpm1 : posMod (q - 1 : ℕ) 3 = 1 := by
            rw [posMod_eq_iff (by omega)]
            refine ⟨le_rfl, by omega, ?_⟩
            have hqm : (2 : ℤ) ≡ (q : ℤ) [ZMOD 3] := by
              have := posMod_modEq q (n := 3) (by omega)
              rw [show posMod q 3 = 2 from hm2] at this; exact this
            have hcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
            rw [hcast]; simpa using hqm.sub_right 1
          rw [hpm1] at hcomm'
          exact stdAdjPerm_one_not_comm_cyclicFlip_one_one le_rfl hcomm'
        · have hcomm' := hcomp (i := p + 1) (j := q + 2) (k := p + 3 + q)
            (by omega) (by omega) (by omega) le_rfl
          rw [shiftedAdjPerm_add, bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm (r := q)
            (by omega) rfl (by omega) (by omega)] at hcomm'
          have hsub : p + 3 + q - (q + 2) - p = 1 := by omega
          rw [hsub] at hcomm'
          change stdAdjPerm 3 1 * cyclicFlipPerm 3 m 1 =
            cyclicFlipPerm 3 m 1 * stdAdjPerm 3 1 at hcomm'
          rw [hm3] at hcomm'
          exact stdAdjPerm_one_not_comm_cyclicFlip_of_three_le (n := 3) (m := 3)
            le_rfl le_rfl hcomm'
      · rintro (h | ⟨h, _⟩) <;> omega

/-- Complete classification of permutation cactus compatibility for `3 < n`: `(p, n, q)` is
permutation cactus-compatible if and only if:
1. `q + n - 4 < p`, or
2. `p = q + n - 4` and `posMod q n ≠ 1 ∧ posMod q n ≠ 3`, or
3. `p = q + n - r` for some `r > 4` with `r - 1 < posMod q n`. -/
theorem isPermCactusCompatible_of_three_lt_iff {n : ℕ} (hn : 3 < n) (p q : ℕ) :
    IsPermCactusCompatible p n q ↔
      (q : ℤ) + n - 4 < p ∨
      ((p : ℤ) = (q : ℤ) + n - 4 ∧ posMod q n ≠ 1 ∧ posMod q n ≠ 3) ∨
      ∃ r : ℕ, 4 < r ∧ (p : ℤ) = (q : ℤ) + n - r ∧ r - 1 < posMod q n := by
  by_cases hgt : (q : ℤ) + n - 4 < p
  · refine ⟨fun _ ↦ Or.inl hgt, fun _ ↦ isPermCactusCompatible_of_gt hgt⟩
  · by_cases heq : (p : ℤ) = (q : ℤ) + n - 4
    · rw [isPermCactusCompatible_iff_of_eq_sub_four (by omega) heq]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨heq, h⟩)
      · rintro (h | ⟨_, h⟩ | ⟨r, hr, hpr, _⟩)
        · omega
        · exact h
        · omega
    · set r := q + n - p
      have hr4 : 4 < r := by omega
      have hpr : (p : ℤ) = (q : ℤ) + n - r := by omega
      rw [isPermCactusCompatible_iff_of_eq_sub_gt_four hn hr4 hpr]
      constructor
      · intro h; exact Or.inr (Or.inr ⟨r, hr4, hpr, h⟩)
      · rintro (h | ⟨h, _⟩ | ⟨r', hr', hpr', hmod⟩)
        · omega
        · omega
        · have hrr' : r' = r := by omega
          subst hrr'; exact hmod

end Classification

end Papers.arxiv_2308_07240

