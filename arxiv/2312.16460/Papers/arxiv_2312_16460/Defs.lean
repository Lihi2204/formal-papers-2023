module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Yuka Machino, Pedro
   Soto, "Near-Optimal Fault Tolerance for Efficient Batch Matrix Multiplication via an Additive
   Combinatorics Lens", arXiv:2312.16460, https://arxiv.org/abs/2312.16460. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rook Codes for Batch Matrix Multiplication: Core Definitions

This file defines Rook Codes, their decodability property (Property 1), sumset recovery load
`L_{P, Q} = |P + Q|`, the optimal recovery threshold `Recovery_{Rook-Codes}(n)`, matrix-polynomial
encoding, classical baseline constructions (Polynomial Codes and Base-3 Rook Codes), and
`ℓ`-term arithmetic progressions (Definition 1) from arXiv:2312.16460 (`main.tex`).

## Main definitions

* `Papers.arxiv_2312_16460.IsRookCode`: Property 1 (`property:decodability`, `main.tex:179-182`)
  for exponent sequences `p, q : Fin n → ℕ`.
* `Papers.arxiv_2312_16460.IsRookCodeInt`: Integer-valued version of Property 1 used in
  Theorem 1.2 (`theorem:lower`, `main.tex:226-229`).
* `Papers.arxiv_2312_16460.rookLoad`: Recovery load `L_{P, Q} = |P + Q|` (`main.tex:174`).
* `Papers.arxiv_2312_16460.rookRecoveryThreshold`: Optimal recovery threshold
  `Recovery_{Rook-Codes}(n) = min_{P, Q} L_{P, Q}` (`main.tex:185`).
* `Papers.arxiv_2312_16460.encodeMatrixPoly`: Matrix polynomial encoding
  `∑ i, A_i X^{p_i}` (`eq:code_form`, `main.tex:169-171`).
* `Papers.arxiv_2312_16460.IsArithProg`, `Papers.arxiv_2312_16460.IsNontrivialArithProg`:
  `ℓ`-term arithmetic progressions (Definition 1, `def:AP`, `main.tex:403-406`).

## Main results

* `Papers.arxiv_2312_16460.isRookCode_iff_forall_coeff_mul_eq`: Property 1 is necessary and
  sufficient for `A_k * B_k` to be the exact coefficient of `X^{p_k + q_k}` in `Ã(X) * B̃(X)`.
* `Papers.arxiv_2312_16460.rookRecoveryThreshold_le_sq`: Baseline `n^2` bound via Polynomial
  Codes (`main.tex:188-192`).
* `Papers.arxiv_2312_16460.rookRecoveryThreshold_two_pow_le`: Baseline `3^ℓ` bound for
  `n = 2^ℓ` via Base-3 Rook Codes (`main.tex:196-198`).
* `Papers.arxiv_2312_16460.threeAPFree_iff_no_nontrivial_threeAP`: Equivalence between
  Mathlib's `ThreeAPFree` and having no nontrivial 3-term arithmetic progression subset.
-/

public section

open Finset Polynomial
open scoped Pointwise

namespace Papers.arxiv_2312_16460

/-! ### Decodability property and sumset load -/

/-- Property 1 (`property:decodability`, `main.tex:179-182`): non-negative integer exponent
sequences `p, q : Fin n → ℕ` satisfy the Rook Code decodability property if for all
`i, j, k : Fin n`, `p k + q k = p i + q j` holds if and only if `i = k` and `j = k`. -/
def IsRookCode {n : ℕ} (p q : Fin n → ℕ) : Prop :=
  ∀ i j k : Fin n, p k + q k = p i + q j ↔ i = k ∧ j = k

/-- Integer-valued decodability property (`theorem:lower`, `main.tex:226-229`) for exponent
sequences `p, q : Fin n → ℤ`. -/
def IsRookCodeInt {n : ℕ} (p q : Fin n → ℤ) : Prop :=
  ∀ i j k : Fin n, p k + q k = p i + q j ↔ i = k ∧ j = k

/-- Equivalent one-way characterization of `IsRookCode`. -/
theorem isRookCode_iff {n : ℕ} {p q : Fin n → ℕ} :
    IsRookCode p q ↔ ∀ i j k : Fin n, p k + q k = p i + q j → i = k ∧ j = k := by
  constructor
  · intro h i j k heq
    exact (h i j k).mp heq
  · intro h i j k
    refine ⟨h i j k, ?_⟩
    rintro ⟨rfl, rfl⟩
    rfl

/-- Equivalent one-way characterization of `IsRookCodeInt`. -/
theorem isRookCodeInt_iff {n : ℕ} {p q : Fin n → ℤ} :
    IsRookCodeInt p q ↔ ∀ i j k : Fin n, p k + q k = p i + q j → i = k ∧ j = k := by
  constructor
  · intro h i j k heq
    exact (h i j k).mp heq
  · intro h i j k
    refine ⟨h i j k, ?_⟩
    rintro ⟨rfl, rfl⟩
    rfl

/-- Applying `IsRookCode` to a sum collision yields `i = k ∧ j = k`. -/
theorem IsRookCode.eq_of_add_eq {n : ℕ} {p q : Fin n → ℕ} (h : IsRookCode p q)
    {i j k : Fin n} (heq : p k + q k = p i + q j) : i = k ∧ j = k :=
  (h i j k).mp heq

/-- Applying `IsRookCodeInt` to a sum collision yields `i = k ∧ j = k`. -/
theorem IsRookCodeInt.eq_of_add_eq {n : ℕ} {p q : Fin n → ℤ} (h : IsRookCodeInt p q)
    {i j k : Fin n} (heq : p k + q k = p i + q j) : i = k ∧ j = k :=
  (h i j k).mp heq

/-- The first exponent sequence of a Rook Code is injective. -/
theorem IsRookCode.injective_left {n : ℕ} {p q : Fin n → ℕ} (h : IsRookCode p q) :
    Function.Injective p := by
  intro i k hik
  exact (h.eq_of_add_eq (by rw [hik])).1

/-- The second exponent sequence of a Rook Code is injective. -/
theorem IsRookCode.injective_right {n : ℕ} {p q : Fin n → ℕ} (h : IsRookCode p q) :
    Function.Injective q := by
  intro j k hjk
  exact (h.eq_of_add_eq (by rw [hjk])).2

/-- The diagonal sums `p k + q k` of a Rook Code are pairwise distinct. -/
theorem IsRookCode.injective_diag {n : ℕ} {p q : Fin n → ℕ} (h : IsRookCode p q) :
    Function.Injective (fun k ↦ p k + q k) := by
  intro i k hik
  exact (h.eq_of_add_eq hik.symm).1

/-- The first integer exponent sequence of an integer Rook Code is injective. -/
theorem IsRookCodeInt.injective_left {n : ℕ} {p q : Fin n → ℤ} (h : IsRookCodeInt p q) :
    Function.Injective p := by
  intro i k hik
  exact (h.eq_of_add_eq (by rw [hik])).1

/-- The second integer exponent sequence of an integer Rook Code is injective. -/
theorem IsRookCodeInt.injective_right {n : ℕ} {p q : Fin n → ℤ} (h : IsRookCodeInt p q) :
    Function.Injective q := by
  intro j k hjk
  exact (h.eq_of_add_eq (by rw [hjk])).2

/-- The diagonal sums `p k + q k` of an integer Rook Code are pairwise distinct. -/
theorem IsRookCodeInt.injective_diag {n : ℕ} {p q : Fin n → ℤ} (h : IsRookCodeInt p q) :
    Function.Injective (fun k ↦ p k + q k) := by
  intro i k hik
  exact (h.eq_of_add_eq hik.symm).1

/-- Casting non-negative exponent sequences to `ℤ` preserves the decodability property. -/
theorem isRookCode_iff_int {n : ℕ} {p q : Fin n → ℕ} :
    IsRookCode p q ↔ IsRookCodeInt (fun i ↦ (p i : ℤ)) (fun j ↦ (q j : ℤ)) := by
  simp only [isRookCode_iff, isRookCodeInt_iff]
  constructor
  · intro h i j k heq
    exact h i j k (by exact_mod_cast heq)
  · intro h i j k heq
    exact h i j k (by exact_mod_cast heq)

/-- Shifting `p` and `q` by constants preserves integer Rook Code decodability. -/
theorem IsRookCodeInt.translate {n : ℕ} {p q : Fin n → ℤ} (h : IsRookCodeInt p q) (c₁ c₂ : ℤ) :
    IsRookCodeInt (fun i ↦ p i + c₁) (fun j ↦ q j + c₂) := by
  rw [isRookCodeInt_iff]
  intro i j k heq
  exact h.eq_of_add_eq (by linarith)

/-- Sumset `P + Q` for exponent sequences `p, q : Fin n → ℕ`. -/
def rookSumset {n : ℕ} (p q : Fin n → ℕ) : Finset ℕ :=
  Finset.univ.image p + Finset.univ.image q

/-- Recovery load `L_{P, Q} = |P + Q|` (`main.tex:174`) for non-negative exponent sequences. -/
def rookLoad {n : ℕ} (p q : Fin n → ℕ) : ℕ :=
  (rookSumset p q).card

/-- Integer sumset `P + Q` for exponent sequences `p, q : Fin n → ℤ`. -/
def rookSumsetInt {n : ℕ} (p q : Fin n → ℤ) : Finset ℤ :=
  Finset.univ.image p + Finset.univ.image q

/-- Recovery load `L_{P, Q} = |P + Q|` for integer exponent sequences. -/
def rookLoadInt {n : ℕ} (p q : Fin n → ℤ) : ℕ :=
  (rookSumsetInt p q).card

/-- Membership characterization for `rookSumset`. -/
theorem mem_rookSumset {n : ℕ} {p q : Fin n → ℕ} {s : ℕ} :
    s ∈ rookSumset p q ↔ ∃ i j : Fin n, p i + q j = s := by
  simp only [rookSumset, Finset.mem_add, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨p i, ⟨i, rfl⟩, q j, ⟨j, rfl⟩, rfl⟩

/-- Membership characterization for `rookSumsetInt`. -/
theorem mem_rookSumsetInt {n : ℕ} {p q : Fin n → ℤ} {s : ℤ} :
    s ∈ rookSumsetInt p q ↔ ∃ i j : Fin n, p i + q j = s := by
  simp only [rookSumsetInt, Finset.mem_add, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨p i, ⟨i, rfl⟩, q j, ⟨j, rfl⟩, rfl⟩

/-- Formula for `rookLoad` in terms of `rookSumset`. -/
theorem rookLoad_eq_card_sumset {n : ℕ} (p q : Fin n → ℕ) :
    rookLoad p q = (Finset.univ.image p + Finset.univ.image q).card := by
  rfl

/-- Formula for `rookLoadInt` in terms of `rookSumsetInt`. -/
theorem rookLoadInt_eq_card_sumset {n : ℕ} (p q : Fin n → ℤ) :
    rookLoadInt p q = (Finset.univ.image p + Finset.univ.image q).card := by
  rfl

/-- Casting non-negative exponents to `ℤ` preserves the recovery load `|P + Q|`. -/
theorem rookLoadInt_natCast {n : ℕ} (p q : Fin n → ℕ) :
    rookLoadInt (fun i ↦ (p i : ℤ)) (fun j ↦ (q j : ℤ)) = rookLoad p q := by
  have himg : rookSumsetInt (fun i ↦ (p i : ℤ)) (fun j ↦ (q j : ℤ)) =
      (rookSumset p q).image (fun m : ℕ ↦ (m : ℤ)) := by
    ext z
    simp only [mem_rookSumsetInt, Finset.mem_image, mem_rookSumset]
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨p i + q j, ⟨i, j, rfl⟩, by push_cast; rfl⟩
    · rintro ⟨m, ⟨i, j, rfl⟩, rfl⟩
      exact ⟨i, j, by push_cast; rfl⟩
  rw [rookLoadInt, himg, Finset.card_image_of_injective _ Nat.cast_injective, rookLoad]

/-- Shifting integer exponent sequences preserves the sumset size `|P + Q|`. -/
theorem rookLoadInt_translate {n : ℕ} (p q : Fin n → ℤ) (c₁ c₂ : ℤ) :
    rookLoadInt (fun i ↦ p i + c₁) (fun j ↦ q j + c₂) = rookLoadInt p q := by
  have himg : rookSumsetInt (fun i ↦ p i + c₁) (fun j ↦ q j + c₂) =
      (rookSumsetInt p q).image (fun z ↦ z + (c₁ + c₂)) := by
    ext z
    simp only [mem_rookSumsetInt, Finset.mem_image]
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨p i + q j, ⟨i, j, rfl⟩, by ring⟩
    · rintro ⟨w, ⟨i, j, rfl⟩, rfl⟩
      exact ⟨i, j, by ring⟩
  rw [rookLoadInt, himg, Finset.card_image_of_injective _ (add_left_injective (c₁ + c₂)),
    rookLoadInt]

/-- Every integer Rook Code can be shifted to a non-negative Rook Code with the same load. -/
theorem IsRookCodeInt.exists_nat_eq_load {n : ℕ} {p q : Fin n → ℤ} (h : IsRookCodeInt p q) :
    ∃ p' q' : Fin n → ℕ, IsRookCode p' q' ∧ rookLoad p' q' = rookLoadInt p q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Fin.elim0, Fin.elim0, ?_, ?_⟩
    · rw [isRookCode_iff]; intro i; exact i.elim0
    · simp [rookLoad, rookLoadInt, rookSumset, rookSumsetInt]
  · have hPne : (Finset.univ.image p).Nonempty :=
      ⟨p ⟨0, hn⟩, Finset.mem_image_of_mem p (Finset.mem_univ _)⟩
    have hQne : (Finset.univ.image q).Nonempty :=
      ⟨q ⟨0, hn⟩, Finset.mem_image_of_mem q (Finset.mem_univ _)⟩
    let mp := (Finset.univ.image p).min' hPne
    let mq := (Finset.univ.image q).min' hQne
    have hp_ge : ∀ i : Fin n, 0 ≤ p i - mp := fun i ↦
      sub_nonneg.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))
    have hq_ge : ∀ j : Fin n, 0 ≤ q j - mq := fun j ↦
      sub_nonneg.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem q (Finset.mem_univ j)))
    refine ⟨fun i ↦ (p i - mp).toNat, fun j ↦ (q j - mq).toNat, ?_, ?_⟩
    · rw [isRookCode_iff_int]
      have htr := h.translate (-mp) (-mq)
      convert htr using 1
      · ext i; rw [Int.toNat_of_nonneg (hp_ge i)]; ring
      · ext j; rw [Int.toNat_of_nonneg (hq_ge j)]; ring
    · rw [← rookLoadInt_natCast]
      have heq1 : (fun i ↦ (((p i - mp).toNat : ℕ) : ℤ)) = fun i ↦ p i + (-mp) := by
        ext i; rw [Int.toNat_of_nonneg (hp_ge i)]; ring
      have heq2 : (fun j ↦ (((q j - mq).toNat : ℕ) : ℤ)) = fun j ↦ q j + (-mq) := by
        ext j; rw [Int.toNat_of_nonneg (hq_ge j)]; ring
      rw [heq1, heq2, rookLoadInt_translate]

/-- Every Rook Code of size `n` has recovery load at least `n`. -/
theorem IsRookCode.le_rookLoad {n : ℕ} {p q : Fin n → ℕ} (h : IsRookCode p q) :
    n ≤ rookLoad p q := by
  calc
    n = (Finset.univ.image (fun k : Fin n ↦ p k + q k)).card := by
      rw [Finset.card_image_of_injective _ h.injective_diag, Finset.card_fin]
    _ ≤ (rookSumset p q).card := by
      refine Finset.card_le_card fun s hs ↦ ?_
      rw [Finset.mem_image] at hs
      obtain ⟨k, -, rfl⟩ := hs
      exact mem_rookSumset.mpr ⟨k, k, rfl⟩

/-- Every integer Rook Code of size `n` has recovery load at least `n`. -/
theorem IsRookCodeInt.le_rookLoadInt {n : ℕ} {p q : Fin n → ℤ} (h : IsRookCodeInt p q) :
    n ≤ rookLoadInt p q := by
  obtain ⟨p', q', h', hload⟩ := h.exists_nat_eq_load
  rw [← hload]
  exact h'.le_rookLoad

/-- Cardinality of `image p` for an integer Rook Code equals `n`. -/
theorem IsRookCodeInt.card_image_left {n : ℕ} {p q : Fin n → ℤ} (h : IsRookCodeInt p q) :
    (Finset.univ.image p).card = n := by
  rw [Finset.card_image_of_injective _ h.injective_left, Finset.card_fin]

/-- Cardinality of `image q` for an integer Rook Code equals `n`. -/
theorem IsRookCodeInt.card_image_right {n : ℕ} {p q : Fin n → ℤ} (h : IsRookCodeInt p q) :
    (Finset.univ.image q).card = n := by
  rw [Finset.card_image_of_injective _ h.injective_right, Finset.card_fin]

/-! ### Baseline Polynomial Code and optimal recovery threshold -/

/-- First exponent sequence `p_i = i` of the Polynomial-Code Rook Code (`main.tex:188-192`). -/
def polyRookP (n : ℕ) (i : Fin n) : ℕ := i.val

/-- Second exponent sequence `q_j = n * j` of the Polynomial-Code Rook Code (`main.tex:188-192`). -/
def polyRookQ (n : ℕ) (j : Fin n) : ℕ := n * j.val

/-- The Polynomial-Code exponent choice `p_i = i, q_j = n * j` satisfies Property 1. -/
theorem isRookCode_polyRook (n : ℕ) : IsRookCode (polyRookP n) (polyRookQ n) := by
  rw [isRookCode_iff]
  intro i j k heq
  simp only [polyRookP, polyRookQ] at heq
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hk : k.val < n := k.isLt
  have hmod : k.val = i.val := by
    have h1 := congrArg (· % n) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hi] at h1
    exact h1
  have hdiv : k.val = j.val := by
    have h2 : n * k.val = n * j.val := by omega
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
    exact Nat.eq_of_mul_eq_mul_left hn h2
  exact ⟨Fin.ext hmod.symm, Fin.ext hdiv.symm⟩

/-- The Polynomial-Code Rook Code achieves load `n^2` (`main.tex:191-192`). -/
theorem rookLoad_polyRook (n : ℕ) : rookLoad (polyRookP n) (polyRookQ n) = n ^ 2 := by
  have hset : rookSumset (polyRookP n) (polyRookQ n) = Finset.range (n * n) := by
    ext s
    rw [mem_rookSumset, Finset.mem_range]
    simp only [polyRookP, polyRookQ]
    constructor
    · rintro ⟨i, j, rfl⟩
      calc
        i.val + n * j.val < n + n * j.val := by omega
        _ = n * (j.val + 1) := by ring
        _ ≤ n * n := Nat.mul_le_mul_left n j.isLt
    · intro hs
      have hn : 0 < n := by
        by_contra h0
        have : n = 0 := by omega
        subst this
        omega
      refine ⟨⟨s % n, Nat.mod_lt s hn⟩, ⟨s / n, ?_⟩, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hn).mpr hs
      · simpa [add_comm] using Nat.div_add_mod s n
  rw [rookLoad, hset, Finset.card_range, sq]

/-- Optimal recovery threshold `Recovery_{Rook-Codes}(n) = min_{P, Q} L_{P, Q}` (`main.tex:185`),
defined as the infimum of `|P + Q|` over all Rook Codes `(p, q)` of size `n`. -/
noncomputable def rookRecoveryThreshold (n : ℕ) : ℕ :=
  sInf { L : ℕ | ∃ p q : Fin n → ℕ, IsRookCode p q ∧ rookLoad p q = L }

/-- The recovery threshold is bounded above by the load of any valid Rook Code. -/
theorem rookRecoveryThreshold_le {n : ℕ} {p q : Fin n → ℕ} (h : IsRookCode p q) :
    rookRecoveryThreshold n ≤ rookLoad p q :=
  Nat.sInf_le ⟨p, q, h, rfl⟩

/-- The optimal recovery threshold is attained by an actual Rook Code of size `n`. -/
theorem exists_rookCode_load_eq (n : ℕ) :
    ∃ p q : Fin n → ℕ, IsRookCode p q ∧ rookLoad p q = rookRecoveryThreshold n := by
  have hne : { L : ℕ | ∃ p q : Fin n → ℕ, IsRookCode p q ∧ rookLoad p q = L }.Nonempty :=
    ⟨n ^ 2, polyRookP n, polyRookQ n, isRookCode_polyRook n, rookLoad_polyRook n⟩
  exact Nat.sInf_mem hne

/-- Any universal lower bound on all Rook Codes of size `n` bounds `rookRecoveryThreshold n`. -/
theorem le_rookRecoveryThreshold {n L : ℕ}
    (h : ∀ p q : Fin n → ℕ, IsRookCode p q → L ≤ rookLoad p q) :
    L ≤ rookRecoveryThreshold n := by
  obtain ⟨p, q, hpq, hload⟩ := exists_rookCode_load_eq n
  rw [← hload]
  exact h p q hpq

/-- Trivial lower bound `n ≤ Recovery_{Rook-Codes}(n)`. -/
theorem self_le_rookRecoveryThreshold (n : ℕ) : n ≤ rookRecoveryThreshold n :=
  le_rookRecoveryThreshold fun _ _ h ↦ h.le_rookLoad

/-- Polynomial-Code upper bound `Recovery_{Rook-Codes}(n) ≤ n^2` (`main.tex:191-192`). -/
theorem rookRecoveryThreshold_le_sq (n : ℕ) : rookRecoveryThreshold n ≤ n ^ 2 := by
  rw [← rookLoad_polyRook n]
  exact rookRecoveryThreshold_le (isRookCode_polyRook n)

/-- Taking the infimum over integer Rook Codes yields the same recovery threshold. -/
theorem rookRecoveryThreshold_eq_sInf_int (n : ℕ) :
    rookRecoveryThreshold n =
      sInf { L : ℕ | ∃ p q : Fin n → ℤ, IsRookCodeInt p q ∧ rookLoadInt p q = L } := by
  unfold rookRecoveryThreshold
  congr 1
  ext L
  constructor
  · rintro ⟨p, q, hpq, rfl⟩
    exact ⟨fun i ↦ (p i : ℤ), fun j ↦ (q j : ℤ), isRookCode_iff_int.mp hpq,
      rookLoadInt_natCast p q⟩
  · rintro ⟨p, q, hpq, rfl⟩
    obtain ⟨p', q', hpq', hload⟩ := hpq.exists_nat_eq_load
    exact ⟨p', q', hpq', hload⟩

/-- For `n = 0`, `Recovery_{Rook-Codes}(0) = 0`. -/
theorem rookRecoveryThreshold_zero : rookRecoveryThreshold 0 = 0 := by
  have h := rookRecoveryThreshold_le_sq 0
  omega

/-- For `n = 1`, `Recovery_{Rook-Codes}(1) = 1`. -/
theorem rookRecoveryThreshold_one : rookRecoveryThreshold 1 = 1 := by
  have h1 := self_le_rookRecoveryThreshold 1
  have h2 := rookRecoveryThreshold_le_sq 1
  omega

/-- For `n = 2`, `Recovery_{Rook-Codes}(2) = 3` (`main.tex:143-163`). -/
theorem rookRecoveryThreshold_two : rookRecoveryThreshold 2 = 3 := by
  apply le_antisymm
  · let p : Fin 2 → ℕ := ![0, 1]
    have hp : IsRookCode p p := by
      rw [isRookCode_iff]
      intro i j k heq
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [p] at heq ⊢
    have hload : rookLoad p p ≤ 3 := by
      calc
        rookLoad p p = (rookSumset p p).card := rfl
        _ ≤ (Finset.range 3).card := by
          refine Finset.card_le_card fun s hs ↦ ?_
          rw [mem_rookSumset] at hs
          obtain ⟨i, j, rfl⟩ := hs
          fin_cases i <;> fin_cases j <;> simp [p]
        _ = 3 := Finset.card_range 3
    exact (rookRecoveryThreshold_le hp).trans hload
  · refine le_rookRecoveryThreshold fun p q hpq ↦ ?_
    have hp_ne : p 0 ≠ p 1 := fun h ↦ by
      have := hpq.injective_left h
      exact absurd this (by decide)
    have hq_ne : q 0 ≠ q 1 := fun h ↦ by
      have := hpq.injective_right h
      exact absurd this (by decide)
    have hsub : ({p 0 + q 0, p 0 + q 1, p 1 + q 1} : Finset ℕ) ⊆ rookSumset p q := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact mem_rookSumset.mpr ⟨0, 0, rfl⟩
      · exact mem_rookSumset.mpr ⟨0, 1, rfl⟩
      · exact mem_rookSumset.mpr ⟨1, 1, rfl⟩
    have hcard : ({p 0 + q 0, p 0 + q 1, p 1 + q 1} : Finset ℕ).card = 3 := by
      have h12 : p 0 + q 0 ≠ p 0 + q 1 := by omega
      have h23 : p 0 + q 1 ≠ p 1 + q 1 := by omega
      have h13 : p 0 + q 0 ≠ p 1 + q 1 := fun h ↦ by
        have := (hpq.eq_of_add_eq h).1
        exact absurd this (by decide)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hp_ne]
      · simp [hq_ne, h13]
    calc
      3 = ({p 0 + q 0, p 0 + q 1, p 1 + q 1} : Finset ℕ).card := hcard.symm
      _ ≤ rookLoad p q := Finset.card_le_card hsub

/-! ### Base-3 Rook Code (`main.tex:196-198`, recovery threshold `3^ℓ = n^{log_2 3}`) -/

/-- Base-3 Rook Code exponent map (`main.tex:196-198`): maps `i ∈ [2^ℓ]` with binary digits
`v_r ∈ {0, 1}` to `∑_{r < ℓ} v_r * 3^r`. -/
def base3RookExp (ℓ : ℕ) (i : Fin (2 ^ ℓ)) : ℕ :=
  ∑ r : Fin ℓ, ((i.val / 2 ^ r.val) % 2) * 3 ^ r.val

private lemma base3_sum_inj {ℓ : ℕ} {a b : Fin ℓ → ℕ}
    (ha : ∀ r, a r < 3) (hb : ∀ r, b r < 3)
    (heq : ∑ r : Fin ℓ, a r * 3 ^ r.val = ∑ r : Fin ℓ, b r * 3 ^ r.val) :
    ∀ r : Fin ℓ, a r = b r := by
  induction ℓ with
  | zero => intro r; exact r.elim0
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    have hfac : ∀ f : Fin (m + 1) → ℕ,
        ∑ x : Fin m, f x.succ * 3 ^ x.succ.val =
          3 * ∑ x : Fin m, f x.succ * 3 ^ x.val := by
      intro f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hfac a, hfac b, Fin.val_zero, pow_zero, mul_one, mul_one] at heq
    have h0 : a 0 = b 0 := by
      have hm := congrArg (· % 3) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hm
      exact hm
    have htail : ∑ x : Fin m, a x.succ * 3 ^ x.val = ∑ x : Fin m, b x.succ * 3 ^ x.val := by
      omega
    have ih' := ih (fun x ↦ ha x.succ) (fun x ↦ hb x.succ) htail
    intro r
    refine Fin.cases h0 ih' r

private lemma binary_digits_inj {ℓ : ℕ} {i j : Fin (2 ^ ℓ)}
    (h : ∀ r : Fin ℓ, (i.val / 2 ^ r.val) % 2 = (j.val / 2 ^ r.val) % 2) : i = j := by
  ext
  suffices ∀ m (x y : ℕ), x < 2 ^ m → y < 2 ^ m →
      (∀ r < m, (x / 2 ^ r) % 2 = (y / 2 ^ r) % 2) → x = y by
    exact this ℓ i.val j.val i.isLt j.isLt fun r hr ↦ h ⟨r, hr⟩
  intro m
  induction m with
  | zero => intro x y hx hy _; omega
  | succ m ih =>
    intro x y hx hy hd
    have h0 : x % 2 = y % 2 := by simpa using hd 0 (Nat.zero_lt_succ m)
    have hdiv : x / 2 = y / 2 := by
      apply ih (x / 2) (y / 2)
      · rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [pow_succ'] at hx; omega
      · rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [pow_succ'] at hy; omega
      · intro r hr
        have hstep := hd (r + 1) (Nat.succ_lt_succ hr)
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hstep
        exact hstep
    omega

/-- The Base-3 construction satisfies the Rook Code decodability property (`main.tex:196-198`). -/
theorem isRookCode_base3 (ℓ : ℕ) : IsRookCode (base3RookExp ℓ) (base3RookExp ℓ) := by
  rw [isRookCode_iff]
  intro i j k heq
  simp only [base3RookExp] at heq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at heq
  have heq' : ∑ r : Fin ℓ, (2 * ((k.val / 2 ^ r.val) % 2)) * 3 ^ r.val =
      ∑ r : Fin ℓ, ((i.val / 2 ^ r.val) % 2 + (j.val / 2 ^ r.val) % 2) * 3 ^ r.val := by
    convert heq using 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hdig := base3_sum_inj
    (fun r ↦ by have := Nat.mod_lt (k.val / 2 ^ r.val) (by decide : 0 < 2); omega)
    (fun r ↦ by
      have hi := Nat.mod_lt (i.val / 2 ^ r.val) (by decide : 0 < 2)
      have hj := Nat.mod_lt (j.val / 2 ^ r.val) (by decide : 0 < 2)
      omega)
    heq'
  have hik : ∀ r : Fin ℓ, (i.val / 2 ^ r.val) % 2 = (k.val / 2 ^ r.val) % 2 := fun r ↦ by
    have hr := hdig r
    have hi := Nat.mod_lt (i.val / 2 ^ r.val) (by decide : 0 < 2)
    have hj := Nat.mod_lt (j.val / 2 ^ r.val) (by decide : 0 < 2)
    have hk := Nat.mod_lt (k.val / 2 ^ r.val) (by decide : 0 < 2)
    omega
  have hjk : ∀ r : Fin ℓ, (j.val / 2 ^ r.val) % 2 = (k.val / 2 ^ r.val) % 2 := fun r ↦ by
    have hr := hdig r
    have hi := Nat.mod_lt (i.val / 2 ^ r.val) (by decide : 0 < 2)
    have hj := Nat.mod_lt (j.val / 2 ^ r.val) (by decide : 0 < 2)
    have hk := Nat.mod_lt (k.val / 2 ^ r.val) (by decide : 0 < 2)
    omega
  exact ⟨binary_digits_inj hik, binary_digits_inj hjk⟩

/-- Upper bound `L_{P, Q} ≤ 3^ℓ` for the Base-3 Rook Code (`main.tex:196-198`). -/
theorem rookLoad_base3_le (ℓ : ℕ) :
    rookLoad (base3RookExp ℓ) (base3RookExp ℓ) ≤ 3 ^ ℓ := by
  calc
    rookLoad (base3RookExp ℓ) (base3RookExp ℓ)
      ≤ (Finset.range (3 ^ ℓ)).card := by
        refine Finset.card_le_card fun s hs ↦ ?_
        rw [mem_rookSumset] at hs
        rw [Finset.mem_range]
        obtain ⟨i, j, rfl⟩ := hs
        simp only [base3RookExp]
        rw [← Finset.sum_add_distrib]
        have hle : ∑ r : Fin ℓ,
            (((i.val / 2 ^ r.val) % 2) * 3 ^ r.val + ((j.val / 2 ^ r.val) % 2) * 3 ^ r.val) ≤
            ∑ r : Fin ℓ, 2 * 3 ^ r.val := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hi := Nat.mod_lt (i.val / 2 ^ r.val) (by decide : 0 < 2)
          have hj := Nat.mod_lt (j.val / 2 ^ r.val) (by decide : 0 < 2)
          have hsum : (i.val / 2 ^ r.val) % 2 + (j.val / 2 ^ r.val) % 2 ≤ 2 := by omega
          calc
            ((i.val / 2 ^ r.val) % 2) * 3 ^ r.val + ((j.val / 2 ^ r.val) % 2) * 3 ^ r.val
              = ((i.val / 2 ^ r.val) % 2 + (j.val / 2 ^ r.val) % 2) * 3 ^ r.val := by ring
            _ ≤ 2 * 3 ^ r.val := Nat.mul_le_mul_right _ hsum
        have hgeom : ∑ r : Fin ℓ, 2 * 3 ^ r.val + 1 = 3 ^ ℓ := by
          clear hle i j
          induction ℓ with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc, pow_succ]
            simp only [Fin.val_castSucc, Fin.val_last]
            linarith
        omega
    _ = 3 ^ ℓ := Finset.card_range _

/-- Recovery threshold bound `Recovery_{Rook-Codes}(2^ℓ) ≤ 3^ℓ` (`main.tex:196-198`). -/
theorem rookRecoveryThreshold_two_pow_le (ℓ : ℕ) :
    rookRecoveryThreshold (2 ^ ℓ) ≤ 3 ^ ℓ :=
  (rookRecoveryThreshold_le (isRookCode_base3 ℓ)).trans (rookLoad_base3_le ℓ)

/-! ### Matrix polynomial encoding and decodability equivalence (`main.tex:168-183`) -/

section MatrixPoly

variable {R : Type*} [CommSemiring R]

/-- Matrix polynomial encoding `Ã(X) = ∑_{i ∈ [n]} A_i X^{p_i}` (`eq:code_form`,
`main.tex:169-171`). -/
noncomputable def encodeMatrixPoly {n χ ζ : ℕ} (A : Fin n → Matrix (Fin χ) (Fin ζ) R)
    (p : Fin n → ℕ) : Matrix (Fin χ) (Fin ζ) R[X] :=
  ∑ i : Fin n, ((Polynomial.X : R[X]) ^ p i) • (A i).map Polynomial.C

private lemma matrix_sum_apply {ι α β S : Type*} [AddCommMonoid S] (s : Finset ι)
    (f : ι → Matrix α β S) (r : α) (c : β) :
    (∑ i ∈ s, f i) r c = ∑ i ∈ s, f i r c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]

private lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → R[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma poly_sum_eval {ι : Type*} (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- Entrywise expansion of `encodeMatrixPoly`. -/
theorem encodeMatrixPoly_apply {n χ ζ : ℕ} (A : Fin n → Matrix (Fin χ) (Fin ζ) R)
    (p : Fin n → ℕ) (r : Fin χ) (c : Fin ζ) :
    encodeMatrixPoly A p r c = ∑ i : Fin n, Polynomial.C (A i r c) * Polynomial.X ^ p i := by
  rw [encodeMatrixPoly, matrix_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]

/-- Entrywise polynomial evaluation of `encodeMatrixPoly` at `x : R`. -/
theorem encodeMatrixPoly_eval {n χ ζ : ℕ} (A : Fin n → Matrix (Fin χ) (Fin ζ) R)
    (p : Fin n → ℕ) (x : R) (r : Fin χ) (c : Fin ζ) :
    (encodeMatrixPoly A p r c).eval x = (∑ i : Fin n, (x ^ p i) • A i) r c := by
  rw [encodeMatrixPoly_apply, poly_sum_eval, matrix_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Product expansion of `Ã(X) * B̃(X)` (`main.tex:176`). -/
theorem encodeMatrixPoly_mul_coeff {n χ ζ υ : ℕ}
    (A : Fin n → Matrix (Fin χ) (Fin ζ) R) (B : Fin n → Matrix (Fin ζ) (Fin υ) R)
    (p q : Fin n → ℕ) (r : Fin χ) (c : Fin υ) (d : ℕ) :
    ((encodeMatrixPoly A p * encodeMatrixPoly B q) r c).coeff d =
      ∑ i : Fin n, ∑ j : Fin n, if p i + q j = d then (A i * B j) r c else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [encodeMatrixPoly_apply, Finset.sum_mul, Finset.mul_sum]
  rw [poly_sum_coeff]
  simp_rw [poly_sum_coeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ k : Fin ζ,
      (Polynomial.C (A i r k) * Polynomial.X ^ p i *
        (Polynomial.C (B j k c) * Polynomial.X ^ q j)).coeff d =
      if p i + q j = d then A i r k * B j k c else 0 := by
    intro k
    have hmul : Polynomial.C (A i r k) * Polynomial.X ^ p i *
        (Polynomial.C (B j k c) * Polynomial.X ^ q j) =
        Polynomial.C (A i r k * B j k c) * Polynomial.X ^ (p i + q j) := by
      rw [Polynomial.C_mul, pow_add]
      ring
    rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : p i + q j = d
    · simp [h]
    · have h' : d ≠ p i + q j := Ne.symm h
      simp [h, h']
  simp_rw [hterm, Matrix.mul_apply]
  split_ifs <;> simp

/-- Every nonzero coefficient of `Ã(X) * B̃(X)` has exponent in `P + Q` (`main.tex:178`). -/
theorem encodeMatrixPoly_mul_coeff_eq_zero_of_notMem {n χ ζ υ : ℕ}
    (A : Fin n → Matrix (Fin χ) (Fin ζ) R) (B : Fin n → Matrix (Fin ζ) (Fin υ) R)
    (p q : Fin n → ℕ) (r : Fin χ) (c : Fin υ) {d : ℕ} (hd : d ∉ rookSumset p q) :
    ((encodeMatrixPoly A p * encodeMatrixPoly B q) r c).coeff d = 0 := by
  rw [encodeMatrixPoly_mul_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : p i + q j ≠ d := fun h ↦ hd (mem_rookSumset.mpr ⟨i, j, h⟩)
  simp [hne]

/-- The polynomial support of every entry of `Ã(X) * B̃(X)` is contained in `P + Q`
(`main.tex:178`), so its number of nonzero coefficients is at most `L_{P, Q} = |P + Q|`. -/
theorem encodeMatrixPoly_mul_support_subset {n χ ζ υ : ℕ}
    (A : Fin n → Matrix (Fin χ) (Fin ζ) R) (B : Fin n → Matrix (Fin ζ) (Fin υ) R)
    (p q : Fin n → ℕ) (r : Fin χ) (c : Fin υ) :
    ((encodeMatrixPoly A p * encodeMatrixPoly B q) r c).support ⊆ rookSumset p q := by
  intro d hd
  by_contra hnot
  rw [Polynomial.mem_support_iff] at hd
  exact hd (encodeMatrixPoly_mul_coeff_eq_zero_of_notMem A B p q r c hnot)

/-- Sufficiency of Property 1 (`main.tex:178-182`): if `(p, q)` satisfies `IsRookCode`, then
the coefficient of `X^{p_k + q_k}` in `Ã(X) * B̃(X)` is exactly `A_k * B_k`. -/
theorem encodeMatrixPoly_mul_coeff_of_isRookCode {n χ ζ υ : ℕ}
    (A : Fin n → Matrix (Fin χ) (Fin ζ) R) (B : Fin n → Matrix (Fin ζ) (Fin υ) R)
    {p q : Fin n → ℕ} (hpq : IsRookCode p q) (k : Fin n) (r : Fin χ) (c : Fin υ) :
    ((encodeMatrixPoly A p * encodeMatrixPoly B q) r c).coeff (p k + q k) = (A k * B k) r c := by
  rw [encodeMatrixPoly_mul_coeff]
  have hiff : ∀ i j : Fin n, p i + q j = p k + q k ↔ i = k ∧ j = k := fun i j ↦ by
    rw [eq_comm]; exact hpq i j k
  simp_rw [hiff]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro i _ hik
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Necessity and sufficiency of Property 1 (`property:decodability`, `main.tex:178-182`):
over any nontrivial commutative semiring and positive matrix dimensions, `IsRookCode p q` holds
if and only if `A_k * B_k` is the exact coefficient of `X^{p_k + q_k}` in `Ã(X) * B̃(X)` for all
input batches `A, B`. -/
theorem isRookCode_iff_forall_coeff_mul_eq [Nontrivial R] {n χ ζ υ : ℕ}
    (hχ : 0 < χ) (hζ : 0 < ζ) (hυ : 0 < υ) {p q : Fin n → ℕ} :
    IsRookCode p q ↔
      ∀ (A : Fin n → Matrix (Fin χ) (Fin ζ) R) (B : Fin n → Matrix (Fin ζ) (Fin υ) R)
        (k : Fin n) (r : Fin χ) (c : Fin υ),
        ((encodeMatrixPoly A p * encodeMatrixPoly B q) r c).coeff (p k + q k) =
          (A k * B k) r c := by
  refine ⟨fun hpq A B k r c ↦ encodeMatrixPoly_mul_coeff_of_isRookCode A B hpq k r c, fun h ↦ ?_⟩
  rw [isRookCode_iff]
  intro i j k heq
  by_contra hne
  let r0 : Fin χ := ⟨0, hχ⟩
  let z0 : Fin ζ := ⟨0, hζ⟩
  let c0 : Fin υ := ⟨0, hυ⟩
  let A : Fin n → Matrix (Fin χ) (Fin ζ) R := fun i' ↦
    if i' = i then Matrix.of fun r z ↦ if r = r0 ∧ z = z0 then (1 : R) else 0 else 0
  let B : Fin n → Matrix (Fin ζ) (Fin υ) R := fun j' ↦
    if j' = j then Matrix.of fun z c ↦ if z = z0 ∧ c = c0 then (1 : R) else 0 else 0
  have hspec := h A B k r0 c0
  rw [encodeMatrixPoly_mul_coeff] at hspec
  have hAB : ∀ i' j' : Fin n, (A i' * B j') r0 c0 = if i' = i ∧ j' = j then (1 : R) else 0 := by
    intro i' j'
    by_cases hi' : i' = i <;> by_cases hj' : j' = j
    · subst hi' hj'
      simp only [and_self, ↓reduceIte, Matrix.mul_apply, A, B, Matrix.of_apply, true_and]
      rw [Finset.sum_eq_single z0]
      · simp
      · intro z _ hz; simp [hz]
      · intro hz; exact absurd (Finset.mem_univ z0) hz
    · simp [A, B, hi', hj']
    · simp [A, B, hi', hj']
    · simp [A, B, hi', hj']
  have hlhs :
      (∑ i' : Fin n, ∑ j' : Fin n, if p i' + q j' = p k + q k then (A i' * B j') r0 c0 else 0) =
        (1 : R) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [heq.symm, hAB]
      · intro j' _ hj'
        have : (A i * B j') r0 c0 = 0 := by rw [hAB]; simp [hj']
        simp [this]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have : (A i' * B j') r0 c0 = 0 := by rw [hAB]; simp [hi']
      simp [this]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hrhs : (A k * B k) r0 c0 = 0 := by
    rw [hAB]
    have hnot : ¬ (k = i ∧ k = j) := fun ⟨h1, h2⟩ ↦ hne ⟨h1.symm, h2.symm⟩
    simp [hnot]
  rw [hlhs, hrhs] at hspec
  exact one_ne_zero hspec

end MatrixPoly

/-! ### Arithmetic progressions (Definition 1, `def:AP`, `main.tex:403-406`) -/

/-- Definition 1 (`def:AP`, `main.tex:403-406`): a finite set `A ⊆ ℤ` is an `ℓ`-term arithmetic
progression if there exist `a, d ∈ ℤ` with `A = {a + i * d | 0 ≤ i < ℓ}`. -/
def IsArithProg (ℓ : ℕ) (A : Finset ℤ) : Prop :=
  ∃ a d : ℤ, A = (Finset.range ℓ).image (fun i : ℕ ↦ a + (i : ℤ) * d)

/-- A nontrivial `ℓ`-term arithmetic progression (`d ≠ 0`), consisting of `ℓ` distinct terms. -/
def IsNontrivialArithProg (ℓ : ℕ) (A : Finset ℤ) : Prop :=
  ∃ a d : ℤ, d ≠ 0 ∧ A = (Finset.range ℓ).image (fun i : ℕ ↦ a + (i : ℤ) * d)

/-- Every nontrivial `ℓ`-AP is an `ℓ`-AP. -/
theorem IsNontrivialArithProg.isArithProg {ℓ : ℕ} {A : Finset ℤ}
    (h : IsNontrivialArithProg ℓ A) : IsArithProg ℓ A :=
  let ⟨a, d, _, hA⟩ := h
  ⟨a, d, hA⟩

/-- Every nontrivial `ℓ`-AP has cardinality `ℓ`. -/
theorem IsNontrivialArithProg.card_eq {ℓ : ℕ} {A : Finset ℤ}
    (h : IsNontrivialArithProg ℓ A) : A.card = ℓ := by
  obtain ⟨a, d, hd, rfl⟩ := h
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  have h1 : ((i : ℤ) - (j : ℤ)) * d = 0 := by linarith
  have h2 : (i : ℤ) = (j : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hd)
  exact_mod_cast h2

/-- A finite integer set is `ThreeAPFree` (Mathlib's canonical predicate) if and only if it
contains no nontrivial 3-term arithmetic progression (`def:AP`, `main.tex:403-406`). -/
theorem threeAPFree_iff_no_nontrivial_threeAP (S : Finset ℤ) :
    ThreeAPFree (S : Set ℤ) ↔ ¬ ∃ A ⊆ S, IsNontrivialArithProg 3 A := by
  constructor
  · rintro hS ⟨A, hAS, a, d, hd, rfl⟩
    have ha : a ∈ S := hAS (Finset.mem_image.mpr ⟨0, by simp, by simp⟩)
    have had : a + d ∈ S := hAS (Finset.mem_image.mpr ⟨1, by simp, by simp⟩)
    have ha2d : a + 2 * d ∈ S := hAS (Finset.mem_image.mpr ⟨2, by simp, by ring⟩)
    have heq : a = a + d := hS ha had ha2d (by ring)
    omega
  · intro hno x hx y hy z hz hxyz
    by_contra hxy
    apply hno
    let d : ℤ := y - x
    have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    refine ⟨(Finset.range 3).image (fun i : ℕ ↦ x + (i : ℤ) * d), ?_, x, d, hd, rfl⟩
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    rw [Finset.mem_range] at hi
    interval_cases i
    · simpa using hx
    · simpa [d] using hy
    · have : x + (2 : ℤ) * d = z := by dsimp [d]; linarith
      simpa [this] using hz

/-! ### Non-degenerate concrete witnesses -/

/-- Non-degenerate positive and negative witnesses for `IsNontrivialArithProg`: `{1, 4, 7}` is a
nontrivial 3-AP, while `{1, 2, 4}` is 3-AP-free. -/
theorem arithProg_nondegenerate_witness :
    IsNontrivialArithProg 3 ({1, 4, 7} : Finset ℤ) ∧
      ThreeAPFree (({1, 2, 4} : Finset ℤ) : Set ℤ) := by
  refine ⟨⟨1, 3, by decide, by decide⟩, ?_⟩
  intro a ha b hb c hc habc
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb hc
  omega

/-- Explicit values of the Base-3 Rook Code exponents at `ℓ = 2` (`n = 4`). -/
theorem base3RookExp_two_vals (i : Fin 4) :
    base3RookExp 2 i = match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 4 := by
  fin_cases i <;> decide

/-- Non-degenerate joint witness for integer Rook Codes with `0 ∈ P`, `0 ∈ Q`, and sub-quadratic
sumset load `9 < 16` at `n = 4` (via the Base-3 construction `base3RookExp 2`). -/
theorem rookCodeInt_nondegenerate_witness :
    let p : Fin 4 → ℤ := fun i ↦ (base3RookExp 2 i : ℤ)
    (0 : ℤ) ∈ Finset.univ.image p ∧ IsRookCodeInt p p ∧ rookLoadInt p p ≤ 9 := by
  intro p
  have hp0 : base3RookExp 2 0 = 0 := by simp [base3RookExp]
  have h0 : (0 : ℤ) ∈ Finset.univ.image p :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [p, hp0]⟩
  have hcode : IsRookCodeInt p p := isRookCode_iff_int.mp (isRookCode_base3 2)
  have hload : rookLoadInt p p ≤ 9 := by
    rw [rookLoadInt_natCast]
    exact (rookLoad_base3_le 2).trans (by decide)
  exact ⟨h0, hcode, hload⟩

end Papers.arxiv_2312_16460
