module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhatnagar, Archna Kumari, Michael J.
   Schlosser, "A weighted extension of Fibonacci numbers", arXiv:2301.08016 (v1),
   https://arxiv.org/abs/2301.08016. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2301_08016.Defs
public import Papers.arxiv_2301_08016.ThetaIdentities
public import Papers.arxiv_2301_08016.EllipticWeights
public import Papers.arxiv_2301_08016.WeightedIdentities

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping Identities for Weighted Fibonacci Numbers

Formalization of Section 5 (`\label{sec:telescoping}`, lines 903--1070) of
Bhatnagar--Kumari--Schlosser, *A weighted extension of Fibonacci numbers* (`arXiv:2301.08016v1`),
together with $q$-Fibonacci specializations and joint non-vacuity witnesses across the weighted,
$q$-analogue, and elliptic identities. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_08016.telescoping_lemma2`: algebraic telescoping lemma
  (`\eqref{telescoping-lemma2}`).
- `Papers.arxiv_2301_08016.weightedFib_alternating_div_sum`,
  `Papers.arxiv_2301_08016.weightedFib_alternating_div_sum_via_telescoping`,
  `Papers.arxiv_2301_08016.weightedFib_one_add_prod_inv_sum`,
  `Papers.arxiv_2301_08016.weightedFib_one_add_prod_inv_sum_via_telescoping`,
  `Papers.arxiv_2301_08016.weightedFib_alternating_div_sum_q`,
  `Papers.arxiv_2301_08016.weightedFib_one_add_prod_inv_sum_q`:
  Theorem 9 (`\eqref{Fib-5}`, `\eqref{Fib-6}`) and $q$-Fibonacci specializations.
- `Papers.arxiv_2301_08016.shiftedWeightedFib_telescoping_identity`,
  `Papers.arxiv_2301_08016.shiftedWeightedFib_telescoping_identity_via_telescoping`,
  `Papers.arxiv_2301_08016.shiftedWeightedFib_telescoping_identity_q`:
  Theorem 10 and its $q$-Fibonacci specialization.
- `Papers.arxiv_2301_08016.positive_weights_satisfy_theorems`,
  `Papers.arxiv_2301_08016.half_pow_weights_satisfy_theorems`,
  `Papers.arxiv_2301_08016.exists_elliptic_telescoping_witness`:
  joint non-vacuity checks on `ℂ` and `ℝ`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2301.08016v1`):
  - Section 5 (`\eqref{telescoping-lemma2}`, lines 907--912): `telescoping_lemma2`.
  - Section 5, Theorem 9 (`\eqref{Fib-5}`, `\eqref{Fib-6}`, lines 917--1015):
    `weightedFib_alternating_div_sum`, `weightedFib_alternating_div_sum_via_telescoping`,
    `weightedFib_one_add_prod_inv_sum`, `weightedFib_one_add_prod_inv_sum_via_telescoping`.
  - Section 5, Theorem 10 (`\label{Fib-11}`, lines 1020--1068):
    `shiftedWeightedFib_telescoping_identity`,
    `shiftedWeightedFib_telescoping_identity_via_telescoping`,
    `shiftedWeightedFib_telescoping_identity_q`.
-/

public section

namespace Papers.arxiv_2301_08016

open Finset

/-! ### Section 5: Telescoping Lemma and Theorem 9 (`\eqref{Fib-5}`, `\eqref{Fib-6}`) -/

section TelescopingAndTheorem9

private lemma prod_Icc_succ_eq {M : Type*} [CommMonoid M] (f : ℕ → M) {k : ℕ} (hk : 1 ≤ k) :
    f 1 * ∏ j ∈ Finset.Icc 1 (k - 1), f (j + 1) = ∏ j ∈ Finset.Icc 1 k, f j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), ← mul_assoc, ih (Nat.succ_pos m),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]

private lemma prod_Icc_shift_mul {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    f 1 * ∏ j ∈ Finset.Icc 1 n, f (j + 1) = (∏ j ∈ Finset.Icc 1 n, f j) * f (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ← mul_assoc, ih,
      Finset.prod_Icc_succ_top (Nat.succ_pos n), mul_assoc]

private lemma sum_Icc_add (n i : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, (i + t) = n * i + n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have hdiv' : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
    have htri : n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
      refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
      calc
        2 * (n * (n + 1) / 2 + (n + 1)) = 2 * (n * (n + 1) / 2) + 2 * (n + 1) := by ring
        _ = n * (n + 1) + 2 * (n + 1) := by rw [hdiv]
        _ = (n + 1) * (n + 2) := by ring
        _ = 2 * ((n + 1) * (n + 2) / 2) := hdiv'.symm
    calc
      n * i + n * (n + 1) / 2 + (i + (n + 1)) =
          (n + 1) * i + (n * (n + 1) / 2 + (n + 1)) := by ring
      _ = (n + 1) * i + (n + 1) * (n + 2) / 2 := by rw [htri]

private lemma qPochhammer_neg_eq_prod_Icc {F : Type*} [CommRing F] (q : F) (k : ℕ) :
    QAnalogue.qPochhammer (-q) q k = ∏ j ∈ Finset.Icc 1 k, (1 + q ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [QAnalogue.qPochhammer_succ_right, ih, Finset.prod_Icc_succ_top (Nat.succ_pos k)]
    congr 1
    rw [neg_mul, sub_neg_eq_add, pow_succ']

private lemma neg_one_pow_sq {F : Type*} [CommRing F] (k : ℕ) :
    ((-1 : F) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]

/-- Algebraic telescoping lemma:
$$\sum_{k=1}^n (u_k - v_k) \frac{u_1 \cdots u_{k-1}}{v_1 \cdots v_k}
  = \frac{u_1 \cdots u_n}{v_1 \cdots v_n} - 1.$$ -/
theorem telescoping_lemma2 {F : Type*} [Field F] (u v : ℕ → F) (n : ℕ)
    (hv : ∀ k ∈ Finset.Icc 1 n, v k ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (u k - v k) * (∏ j ∈ Finset.Icc 1 (k - 1), u j) / (∏ j ∈ Finset.Icc 1 k, v j) =
      (∏ j ∈ Finset.Icc 1 n, u j) / (∏ j ∈ Finset.Icc 1 n, v j) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hv_le : ∀ k ∈ Finset.Icc 1 n, v k ≠ 0 := fun k hk ↦
      hv k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2⟩)
    have hvn : (∏ j ∈ Finset.Icc 1 n, v j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦ hv_le k hk
    have hv_succ : v (n + 1) ≠ 0 := hv (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih hv_le, Nat.succ_sub_one,
      Finset.prod_Icc_succ_top (Nat.succ_pos n), Finset.prod_Icc_succ_top (Nat.succ_pos n)]
    field_simp [hvn, hv_succ]
    ring

/-- Alternating weighted Fibonacci sum:
$$\sum_{k=1}^n (-1)^k \frac{f_{k+2}}{w_1 \cdots w_k} =
  (-1)^n \frac{f_{n+1}}{w_1 \cdots w_n} - 1.$$ -/
theorem weightedFib_alternating_div_sum {F : Type*} [Field F] (w : ℕ → F) (n : ℕ)
    (hw : ∀ j ∈ Finset.Icc 1 n, w j ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : F) ^ k * weightedFib w (k + 2) / ∏ j ∈ Finset.Icc 1 k, w j =
      (-1 : F) ^ n * weightedFib w (n + 1) / ∏ j ∈ Finset.Icc 1 n, w j - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hw_le : ∀ j ∈ Finset.Icc 1 n, w j ≠ 0 := fun j hj ↦
      hw j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩)
    have hwn : (∏ j ∈ Finset.Icc 1 n, w j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hw_le j hj
    have hw_succ : w (n + 1) ≠ 0 := hw (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih hw_le,
      Finset.prod_Icc_succ_top (Nat.succ_pos n), pow_succ,
      show n + 1 + 2 = (n + 1) + 2 from rfl, weightedFib_add_two w (n + 1)]
    field_simp [hwn, hw_succ]
    ring

/-- Derivation of the alternating weighted Fibonacci sum directly via `telescoping_lemma2` with
$u_k = f_{k+1}$ and $v_k = -w_k f_k$. -/
theorem weightedFib_alternating_div_sum_via_telescoping {F : Type*} [Field F] (w : ℕ → F)
    (n : ℕ) (hw : ∀ j ∈ Finset.Icc 1 n, w j ≠ 0)
    (hf : ∀ j ∈ Finset.Icc 1 n, weightedFib w j ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : F) ^ k * weightedFib w (k + 2) / ∏ j ∈ Finset.Icc 1 k, w j =
      (-1 : F) ^ n * weightedFib w (n + 1) / ∏ j ∈ Finset.Icc 1 n, w j - 1 := by
  let u : ℕ → F := fun k ↦ weightedFib w (k + 1)
  let v : ℕ → F := fun k ↦ -w k * weightedFib w k
  have hv : ∀ k ∈ Finset.Icc 1 n, v k ≠ 0 := fun k hk ↦
    mul_ne_zero (neg_ne_zero.mpr (hw k hk)) (hf k hk)
  have htel := telescoping_lemma2 u v n hv
  have hu_sub (k : ℕ) : u k - v k = weightedFib w (k + 2) := by
    dsimp only [u, v]
    rw [weightedFib_add_two]
    ring
  have hp_v (k : ℕ) :
      ∏ j ∈ Finset.Icc 1 k, v j =
        (-1 : F) ^ k * (∏ j ∈ Finset.Icc 1 k, w j) * (∏ j ∈ Finset.Icc 1 k, weightedFib w j) := by
    dsimp only [v]
    simp_rw [show ∀ j, -w j * weightedFib w j = (-1 : F) * w j * weightedFib w j by
      intro j; ring]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
  have hp_u_pred {k : ℕ} (hk : 1 ≤ k) :
      ∏ j ∈ Finset.Icc 1 (k - 1), u j = ∏ j ∈ Finset.Icc 1 k, weightedFib w j := by
    dsimp only [u]
    simpa [weightedFib_one] using prod_Icc_succ_eq (fun j ↦ weightedFib w j) hk
  have hp_u_n :
      ∏ j ∈ Finset.Icc 1 n, u j =
        (∏ j ∈ Finset.Icc 1 n, weightedFib w j) * weightedFib w (n + 1) := by
    dsimp only [u]
    simpa [weightedFib_one] using prod_Icc_shift_mul (fun j ↦ weightedFib w j) n
  have hfn : (∏ j ∈ Finset.Icc 1 n, weightedFib w j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf j hj
  have hwn : (∏ j ∈ Finset.Icc 1 n, w j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hw j hj
  have hlhs :
      ∑ k ∈ Finset.Icc 1 n,
          (u k - v k) * (∏ j ∈ Finset.Icc 1 (k - 1), u j) / (∏ j ∈ Finset.Icc 1 k, v j) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : F) ^ k * weightedFib w (k + 2) / ∏ j ∈ Finset.Icc 1 k, w j := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hfk : (∏ j ∈ Finset.Icc 1 k, weightedFib w j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        hf j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hkn⟩)
    have hwk : (∏ j ∈ Finset.Icc 1 k, w j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        hw j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hkn⟩)
    rw [hu_sub k, hp_u_pred hk1, hp_v k]
    field_simp [hfk, hwk, pow_ne_zero k (by norm_num : (-1 : F) ≠ 0)]
    rw [neg_one_pow_sq, mul_one]
  have hrhs :
      (∏ j ∈ Finset.Icc 1 n, u j) / (∏ j ∈ Finset.Icc 1 n, v j) - 1 =
        (-1 : F) ^ n * weightedFib w (n + 1) / ∏ j ∈ Finset.Icc 1 n, w j - 1 := by
    rw [hp_u_n, hp_v n]
    congr 1
    field_simp [hfn, hwn, pow_ne_zero n (by norm_num : (-1 : F) ≠ 0)]
    rw [neg_one_pow_sq, mul_one]
  rw [← hlhs, ← hrhs]
  exact htel

/-- Telescoping weighted Fibonacci sum with denominator $\prod_{j=1}^k (1 + w_j)$:
$$\sum_{k=1}^n w_{k-1} w_k \left(\prod_{j=1}^k \frac{1}{1 + w_j}\right) f_{k-1}
  = 1 - \left(\prod_{j=1}^n \frac{1}{1 + w_j}\right) f_{n+2}.$$ -/
theorem weightedFib_one_add_prod_inv_sum {F : Type*} [Field F] (w : ℕ → F) (n : ℕ)
    (hw : ∀ j ∈ Finset.Icc 1 n, 1 + w j ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        w (k - 1) * w k * (∏ j ∈ Finset.Icc 1 k, (1 + w j)⁻¹) * weightedFib w (k - 1) =
      1 - (∏ j ∈ Finset.Icc 1 n, (1 + w j)⁻¹) * weightedFib w (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hw_le : ∀ j ∈ Finset.Icc 1 n, 1 + w j ≠ 0 := fun j hj ↦
      hw j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩)
    have hw_succ : 1 + w (n + 1) ≠ 0 :=
      hw (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih hw_le, Nat.succ_sub_one,
      Finset.prod_Icc_succ_top (Nat.succ_pos n),
      show n + 1 + 2 = (n + 1) + 2 from rfl,
      weightedFib_add_two w (n + 1), weightedFib_add_two w n]
    field_simp [hw_succ]
    ring

/-- Derivation of the $(1 + w_j)$-product telescoping sum directly via `telescoping_lemma2` with
$u_k = f_{k+2}$ and $v_k = (1 + w_k) f_{k+1}$. -/
theorem weightedFib_one_add_prod_inv_sum_via_telescoping {F : Type*} [Field F] (w : ℕ → F)
    (n : ℕ) (hw : ∀ j ∈ Finset.Icc 1 n, 1 + w j ≠ 0)
    (hf : ∀ j ∈ Finset.Icc 1 n, weightedFib w (j + 1) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        w (k - 1) * w k * (∏ j ∈ Finset.Icc 1 k, (1 + w j)⁻¹) * weightedFib w (k - 1) =
      1 - (∏ j ∈ Finset.Icc 1 n, (1 + w j)⁻¹) * weightedFib w (n + 2) := by
  let u : ℕ → F := fun k ↦ weightedFib w (k + 2)
  let v : ℕ → F := fun k ↦ (1 + w k) * weightedFib w (k + 1)
  have hv : ∀ k ∈ Finset.Icc 1 n, v k ≠ 0 := fun k hk ↦
    mul_ne_zero (hw k hk) (hf k hk)
  have htel := telescoping_lemma2 u v n hv
  have hu_sub {k : ℕ} (hk : 1 ≤ k) :
      u k - v k = -(w (k - 1) * w k * weightedFib w (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    dsimp only [u, v]
    rw [Nat.succ_sub_one, show m + 1 + 2 = (m + 1) + 2 from rfl, weightedFib_add_two w (m + 1),
      show m + 1 + 1 = m + 2 from rfl, weightedFib_add_two w m]
    ring
  have hp_v (k : ℕ) :
      ∏ j ∈ Finset.Icc 1 k, v j =
        (∏ j ∈ Finset.Icc 1 k, (1 + w j)) * (∏ j ∈ Finset.Icc 1 k, weightedFib w (j + 1)) := by
    dsimp only [v]
    rw [Finset.prod_mul_distrib]
  have hp_u_pred {k : ℕ} (hk : 1 ≤ k) :
      ∏ j ∈ Finset.Icc 1 (k - 1), u j = ∏ j ∈ Finset.Icc 1 k, weightedFib w (j + 1) := by
    dsimp only [u]
    simpa [weightedFib_two] using prod_Icc_succ_eq (fun j ↦ weightedFib w (j + 1)) hk
  have hp_u_n :
      ∏ j ∈ Finset.Icc 1 n, u j =
        (∏ j ∈ Finset.Icc 1 n, weightedFib w (j + 1)) * weightedFib w (n + 2) := by
    dsimp only [u]
    simpa [weightedFib_two] using prod_Icc_shift_mul (fun j ↦ weightedFib w (j + 1)) n
  have hfn : (∏ j ∈ Finset.Icc 1 n, weightedFib w (j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf j hj
  have hwn : (∏ j ∈ Finset.Icc 1 n, (1 + w j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hw j hj
  have hlhs :
      -(∑ k ∈ Finset.Icc 1 n,
          (u k - v k) * (∏ j ∈ Finset.Icc 1 (k - 1), u j) / (∏ j ∈ Finset.Icc 1 k, v j)) =
        ∑ k ∈ Finset.Icc 1 n,
          w (k - 1) * w k * (∏ j ∈ Finset.Icc 1 k, (1 + w j)⁻¹) * weightedFib w (k - 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hfk : (∏ j ∈ Finset.Icc 1 k, weightedFib w (j + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        hf j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hkn⟩)
    have hwk : (∏ j ∈ Finset.Icc 1 k, (1 + w j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        hw j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hkn⟩)
    rw [hu_sub hk1, hp_u_pred hk1, hp_v k, Finset.prod_inv_distrib]
    field_simp [hfk, hwk]
  have hrhs :
      -((∏ j ∈ Finset.Icc 1 n, u j) / (∏ j ∈ Finset.Icc 1 n, v j) - 1) =
        1 - (∏ j ∈ Finset.Icc 1 n, (1 + w j)⁻¹) * weightedFib w (n + 2) := by
    rw [hp_u_n, hp_v n, Finset.prod_inv_distrib]
    field_simp [hfn, hwn]
    ring
  rw [← hlhs, ← hrhs, htel]

/-- Specialization of the alternating weighted Fibonacci sum to $w_k = q^k$ with $q \ne 0$. -/
theorem weightedFib_alternating_div_sum_q {F : Type*} [Field F] {q : F} (hq : q ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : F) ^ k * weightedFib (fun m ↦ q ^ m) (k + 2) / q ^ (k * (k + 1) / 2) =
      (-1 : F) ^ n * weightedFib (fun m ↦ q ^ m) (n + 1) / q ^ (n * (n + 1) / 2) - 1 := by
  have hprod (k : ℕ) : ∏ j ∈ Finset.Icc 1 k, q ^ j = q ^ (k * (k + 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum]
    simpa using congrArg (q ^ ·) (sum_Icc_add k 0)
  have hw : ∀ j ∈ Finset.Icc 1 n, q ^ j ≠ 0 := fun j _ ↦ pow_ne_zero j hq
  simpa [hprod] using weightedFib_alternating_div_sum (fun m ↦ q ^ m) n hw

/-- Specialization of the $(1 + w_j)$-product telescoping sum to $w_k = q^k$, expressed via
`QAnalogue.qPochhammer (-q) q`. -/
theorem weightedFib_one_add_prod_inv_sum_q {F : Type*} [Field F] (q : F) (n : ℕ)
    (hq : ∀ j ∈ Finset.Icc 1 n, 1 + q ^ j ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        q ^ (2 * k - 1) * (QAnalogue.qPochhammer (-q) q k)⁻¹ *
          weightedFib (fun m ↦ q ^ m) (k - 1) =
      1 - (QAnalogue.qPochhammer (-q) q n)⁻¹ * weightedFib (fun m ↦ q ^ m) (n + 2) := by
  have h := weightedFib_one_add_prod_inv_sum (fun m ↦ q ^ m) n hq
  have hlhs :
      ∑ k ∈ Finset.Icc 1 n,
          q ^ (k - 1) * q ^ k * (∏ j ∈ Finset.Icc 1 k, (1 + q ^ j)⁻¹) *
            weightedFib (fun m ↦ q ^ m) (k - 1) =
        ∑ k ∈ Finset.Icc 1 n,
          q ^ (2 * k - 1) * (QAnalogue.qPochhammer (-q) q k)⁻¹ *
            weightedFib (fun m ↦ q ^ m) (k - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [← pow_add, show k - 1 + k = 2 * k - 1 by omega, Finset.prod_inv_distrib,
      ← qPochhammer_neg_eq_prod_Icc]
  rw [hlhs, Finset.prod_inv_distrib, ← qPochhammer_neg_eq_prod_Icc] at h
  exact h

end TelescopingAndTheorem9

/-! ### Section 5: Theorem 10 -/

section Theorem10

/-- Telescoping identity for shifted weighted Fibonacci numbers:
$$\sum_{k=1}^n \frac{(-1)^k}{w_{r+1}\cdots w_{r+k}} \frac{f_{r+s+2k+1}}{f_{r+1} f_{s+1}^{(r)}}
    \frac{f_{s+1}^{(r)}\cdots f_{s+k}^{(r+k-1)}}{f_{s+1}^{(r+2)}\cdots f_{s+k}^{(r+k+1)}}
  = \frac{(-1)^n}{w_{r+1}\cdots w_{r+n}} \frac{f_{r+n+1}}{f_{r+1}}
    \frac{f_{s+2}^{(r+1)}\cdots f_{s+n+1}^{(r+n)}}{f_{s+1}^{(r+2)}\cdots f_{s+n}^{(r+n+1)}}
    - 1.$$ -/
theorem shiftedWeightedFib_telescoping_identity {F : Type*} [Field F] (w : ℕ → F)
    (r s n : ℕ) (hw : ∀ j ∈ Finset.Icc 1 n, w (r + j) ≠ 0)
    (hf_r : weightedFib w (r + 1) ≠ 0) (hf_s : shiftedWeightedFib w r (s + 1) ≠ 0)
    (hf_den : ∀ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j + 1) (s + j) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        ((-1 : F) ^ k / ∏ j ∈ Finset.Icc 1 k, w (r + j)) *
          (weightedFib w (r + s + 2 * k + 1) /
            (weightedFib w (r + 1) * shiftedWeightedFib w r (s + 1))) *
          ((∏ j ∈ Finset.Icc 1 k, shiftedWeightedFib w (r + j - 1) (s + j)) /
            (∏ j ∈ Finset.Icc 1 k, shiftedWeightedFib w (r + j + 1) (s + j))) =
      ((-1 : F) ^ n / ∏ j ∈ Finset.Icc 1 n, w (r + j)) *
        (weightedFib w (r + n + 1) / weightedFib w (r + 1)) *
        ((∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j) (s + j + 1)) /
          (∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j + 1) (s + j))) - 1 := by
  induction n with
  | zero => simp [hf_r]
  | succ n ih =>
    have hw_le : ∀ j ∈ Finset.Icc 1 n, w (r + j) ≠ 0 := fun j hj ↦
      hw j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩)
    have hf_den_le : ∀ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j + 1) (s + j) ≠ 0 :=
      fun j hj ↦ hf_den j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩)
    have hwn : (∏ j ∈ Finset.Icc 1 n, w (r + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hw_le j hj
    have hw_succ : w (r + n + 1) ≠ 0 := by
      simpa [Nat.add_assoc] using hw (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)
    have hbn : (∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j + 1) (s + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf_den_le j hj
    have hb_succ : shiftedWeightedFib w (r + n + 2) (s + n + 1) ≠ 0 := by
      simpa [show r + (n + 1) + 1 = r + n + 2 by omega,
        show s + (n + 1) = s + n + 1 by omega] using
        hf_den (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)
    have hnum_shift :
        ∏ j ∈ Finset.Icc 1 (n + 1), shiftedWeightedFib w (r + j - 1) (s + j) =
          shiftedWeightedFib w r (s + 1) *
            ∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j) (s + j + 1) := by
      have h := prod_Icc_succ_eq (fun j ↦ shiftedWeightedFib w (r + j - 1) (s + j))
        (Nat.succ_pos n)
      have hsub : ∀ j : ℕ, r + (j + 1) - 1 = r + j := fun j ↦ by omega
      have hsadd : ∀ j : ℕ, s + (j + 1) = s + j + 1 := fun j ↦ by omega
      simpa [hsub, hsadd] using h.symm
    have hadd :
        weightedFib w (r + s + 2 * (n + 1) + 1) =
          weightedFib w (r + n + 2) * shiftedWeightedFib w (r + n + 1) (s + n + 2) +
            w (r + n + 1) * weightedFib w (r + n + 1) *
              shiftedWeightedFib w (r + n + 2) (s + n + 1) := by
      have h := weightedFib_add_add_one w (r + n + 1) (s + n + 1)
      simpa [show (r + n + 1) + (s + n + 1) + 1 = r + s + 2 * (n + 1) + 1 by omega,
        show (r + n + 1) + 1 = r + n + 2 by omega,
        show (s + n + 1) + 1 = s + n + 2 by omega] using h
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih hw_le hf_den_le, hnum_shift,
      Finset.prod_Icc_succ_top (Nat.succ_pos n),
      Finset.prod_Icc_succ_top (Nat.succ_pos n),
      Finset.prod_Icc_succ_top (Nat.succ_pos n),
      pow_succ, hadd,
      show r + (n + 1) = r + n + 1 by omega,
      show s + (n + 1) = s + n + 1 by omega,
      show r + n + 1 + 1 = r + n + 2 by omega,
      show s + n + 1 + 1 = s + n + 2 by omega]
    set W : F := ∏ j ∈ Finset.Icc 1 n, w (r + j)
    set A : F := ∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j) (s + j + 1)
    set B : F := ∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j + 1) (s + j)
    have hwn' : W ≠ 0 := hwn
    have hbn' : B ≠ 0 := hbn
    field_simp [hwn', hw_succ, hf_r, hf_s, hbn', hb_succ]
    ring

/-- Derivation of the shifted weighted Fibonacci telescoping identity directly via
`telescoping_lemma2` with $u_k = f_{r+k+1} f_{s+k+1}^{(r+k)}$ and
$v_k = -w_{r+k} f_{r+k} f_{s+k}^{(r+k+1)}$. -/
theorem shiftedWeightedFib_telescoping_identity_via_telescoping {F : Type*} [Field F]
    (w : ℕ → F) (r s n : ℕ) (hw : ∀ j ∈ Finset.Icc 1 n, w (r + j) ≠ 0)
    (hf_r : weightedFib w (r + 1) ≠ 0) (hf_s : shiftedWeightedFib w r (s + 1) ≠ 0)
    (hf_fib : ∀ j ∈ Finset.Icc 1 n, weightedFib w (r + j) ≠ 0)
    (hf_den : ∀ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j + 1) (s + j) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        ((-1 : F) ^ k / ∏ j ∈ Finset.Icc 1 k, w (r + j)) *
          (weightedFib w (r + s + 2 * k + 1) /
            (weightedFib w (r + 1) * shiftedWeightedFib w r (s + 1))) *
          ((∏ j ∈ Finset.Icc 1 k, shiftedWeightedFib w (r + j - 1) (s + j)) /
            (∏ j ∈ Finset.Icc 1 k, shiftedWeightedFib w (r + j + 1) (s + j))) =
      ((-1 : F) ^ n / ∏ j ∈ Finset.Icc 1 n, w (r + j)) *
        (weightedFib w (r + n + 1) / weightedFib w (r + 1)) *
        ((∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j) (s + j + 1)) /
          (∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j + 1) (s + j))) - 1 := by
  let u : ℕ → F := fun k ↦ weightedFib w (r + k + 1) * shiftedWeightedFib w (r + k) (s + k + 1)
  let v : ℕ → F := fun k ↦ -w (r + k) * weightedFib w (r + k) *
    shiftedWeightedFib w (r + k + 1) (s + k)
  have hv : ∀ k ∈ Finset.Icc 1 n, v k ≠ 0 := fun k hk ↦
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hw k hk)) (hf_fib k hk)) (hf_den k hk)
  have htel := telescoping_lemma2 u v n hv
  have hu_sub (k : ℕ) : u k - v k = weightedFib w (r + s + 2 * k + 1) := by
    dsimp only [u, v]
    have h := weightedFib_add_add_one w (r + k) (s + k)
    rw [show (r + k) + (s + k) + 1 = r + s + 2 * k + 1 by omega] at h
    linear_combination -h
  have hp_v (k : ℕ) :
      ∏ j ∈ Finset.Icc 1 k, v j =
        (-1 : F) ^ k * (∏ j ∈ Finset.Icc 1 k, w (r + j)) *
          (∏ j ∈ Finset.Icc 1 k, weightedFib w (r + j)) *
          (∏ j ∈ Finset.Icc 1 k, shiftedWeightedFib w (r + j + 1) (s + j)) := by
    dsimp only [v]
    simp_rw [show ∀ j, -w (r + j) * weightedFib w (r + j) *
        shiftedWeightedFib w (r + j + 1) (s + j) =
      (-1 : F) * w (r + j) * weightedFib w (r + j) *
        shiftedWeightedFib w (r + j + 1) (s + j) by intro j; ring]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hp_u_pred {k : ℕ} (hk : 1 ≤ k) :
      weightedFib w (r + 1) * shiftedWeightedFib w r (s + 1) *
          ∏ j ∈ Finset.Icc 1 (k - 1), u j =
        (∏ j ∈ Finset.Icc 1 k, weightedFib w (r + j)) *
          (∏ j ∈ Finset.Icc 1 k, shiftedWeightedFib w (r + j - 1) (s + j)) := by
    dsimp only [u]
    rw [Finset.prod_mul_distrib]
    have hf1 := prod_Icc_succ_eq (fun j ↦ weightedFib w (r + j)) hk
    have hs1 := prod_Icc_succ_eq (fun j ↦ shiftedWeightedFib w (r + j - 1) (s + j)) hk
    have h_r : ∀ j : ℕ, r + (j + 1) - 1 = r + j := fun j ↦ by omega
    have h_s : ∀ j : ℕ, s + (j + 1) = s + j + 1 := fun j ↦ by omega
    have h_r' : ∀ j : ℕ, r + (j + 1) = r + j + 1 := fun j ↦ by omega
    simp_rw [h_r, h_s] at hs1
    simp_rw [h_r'] at hf1
    simp only [add_zero] at hf1 hs1
    calc
      weightedFib w (r + 1) * shiftedWeightedFib w r (s + 1) *
          ((∏ j ∈ Finset.Icc 1 (k - 1), weightedFib w (r + j + 1)) *
            (∏ j ∈ Finset.Icc 1 (k - 1), shiftedWeightedFib w (r + j) (s + j + 1)))
        = (weightedFib w (r + 1) * ∏ j ∈ Finset.Icc 1 (k - 1), weightedFib w (r + j + 1)) *
            (shiftedWeightedFib w r (s + 1) *
              ∏ j ∈ Finset.Icc 1 (k - 1), shiftedWeightedFib w (r + j) (s + j + 1)) := by ring
      _ = _ := by rw [hf1, hs1]
  have hp_u_n :
      weightedFib w (r + 1) * ∏ j ∈ Finset.Icc 1 n, u j =
        (∏ j ∈ Finset.Icc 1 n, weightedFib w (r + j)) * weightedFib w (r + n + 1) *
          (∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j) (s + j + 1)) := by
    dsimp only [u]
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    have hf1 := prod_Icc_shift_mul (fun j ↦ weightedFib w (r + j)) n
    have h_r' : ∀ j : ℕ, r + (j + 1) = r + j + 1 := fun j ↦ by omega
    simp_rw [h_r'] at hf1
    rw [hf1]
  have hwn : (∏ j ∈ Finset.Icc 1 n, w (r + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hw j hj
  have hfn : (∏ j ∈ Finset.Icc 1 n, weightedFib w (r + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf_fib j hj
  have hbn : (∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j + 1) (s + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf_den j hj
  have hlhs :
      ∑ k ∈ Finset.Icc 1 n,
          (u k - v k) * (∏ j ∈ Finset.Icc 1 (k - 1), u j) / (∏ j ∈ Finset.Icc 1 k, v j) =
        ∑ k ∈ Finset.Icc 1 n,
          ((-1 : F) ^ k / ∏ j ∈ Finset.Icc 1 k, w (r + j)) *
            (weightedFib w (r + s + 2 * k + 1) /
              (weightedFib w (r + 1) * shiftedWeightedFib w r (s + 1))) *
            ((∏ j ∈ Finset.Icc 1 k, shiftedWeightedFib w (r + j - 1) (s + j)) /
              (∏ j ∈ Finset.Icc 1 k, shiftedWeightedFib w (r + j + 1) (s + j))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hwk : (∏ j ∈ Finset.Icc 1 k, w (r + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        hw j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hkn⟩)
    have hfk : (∏ j ∈ Finset.Icc 1 k, weightedFib w (r + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf_fib j
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hkn⟩)
    have hbk : (∏ j ∈ Finset.Icc 1 k, shiftedWeightedFib w (r + j + 1) (s + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf_den j
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hkn⟩)
    have hpred := hp_u_pred hk1
    rw [hu_sub k, hp_v k]
    field_simp [hwk, hfk, hbk, hf_r, hf_s, pow_ne_zero k (by norm_num : (-1 : F) ≠ 0)]
    rw [neg_one_pow_sq, mul_one]
    linear_combination weightedFib w (r + s + 2 * k + 1) * hpred
  have hrhs :
      (∏ j ∈ Finset.Icc 1 n, u j) / (∏ j ∈ Finset.Icc 1 n, v j) - 1 =
        ((-1 : F) ^ n / ∏ j ∈ Finset.Icc 1 n, w (r + j)) *
          (weightedFib w (r + n + 1) / weightedFib w (r + 1)) *
          ((∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j) (s + j + 1)) /
            (∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j + 1) (s + j))) - 1 := by
    rw [hp_v n]
    congr 1
    field_simp [hwn, hfn, hbn, hf_r, pow_ne_zero n (by norm_num : (-1 : F) ≠ 0)]
    rw [neg_one_pow_sq, one_mul, mul_comm (∏ j ∈ Finset.Icc 1 n, u j) (weightedFib w (r + 1)),
      hp_u_n]
  rw [← hlhs, ← hrhs]
  exact htel

/-- $q$-Fibonacci specialization of the shifted telescoping identity for $w_k = q^k$ with
$q \ne 0$. -/
theorem shiftedWeightedFib_telescoping_identity_q {F : Type*} [Field F] {q : F} (hq : q ≠ 0)
    (r s n : ℕ) (hf_r : weightedFib (fun m ↦ q ^ m) (r + 1) ≠ 0)
    (hf_s : shiftedWeightedFib (fun m ↦ q ^ m) r (s + 1) ≠ 0)
    (hf_den : ∀ j ∈ Finset.Icc 1 n,
      shiftedWeightedFib (fun m ↦ q ^ m) (r + j + 1) (s + j) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        ((-1 : F) ^ k / q ^ (k * r + k * (k + 1) / 2)) *
          (weightedFib (fun m ↦ q ^ m) (r + s + 2 * k + 1) /
            (weightedFib (fun m ↦ q ^ m) (r + 1) *
              shiftedWeightedFib (fun m ↦ q ^ m) r (s + 1))) *
          ((∏ j ∈ Finset.Icc 1 k, shiftedWeightedFib (fun m ↦ q ^ m) (r + j - 1) (s + j)) /
            (∏ j ∈ Finset.Icc 1 k,
              shiftedWeightedFib (fun m ↦ q ^ m) (r + j + 1) (s + j))) =
      ((-1 : F) ^ n / q ^ (n * r + n * (n + 1) / 2)) *
        (weightedFib (fun m ↦ q ^ m) (r + n + 1) /
          weightedFib (fun m ↦ q ^ m) (r + 1)) *
        ((∏ j ∈ Finset.Icc 1 n, shiftedWeightedFib (fun m ↦ q ^ m) (r + j) (s + j + 1)) /
          (∏ j ∈ Finset.Icc 1 n,
            shiftedWeightedFib (fun m ↦ q ^ m) (r + j + 1) (s + j))) - 1 := by
  have hprod (k : ℕ) : ∏ j ∈ Finset.Icc 1 k, q ^ (r + j) = q ^ (k * r + k * (k + 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_Icc_add]
  have hw : ∀ j ∈ Finset.Icc 1 n, q ^ (r + j) ≠ 0 := fun j _ ↦ pow_ne_zero _ hq
  simpa [hprod] using
    shiftedWeightedFib_telescoping_identity (fun m ↦ q ^ m) r s n hw hf_r hf_s hf_den

end Theorem10

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- For every strictly positive real weight sequence `w : ℕ → ℝ`, all denominator and
nonvanishing hypotheses of `sum_div_odd_prod_mul_weightedFib_even`,
`sum_div_even_prod_mul_weightedFib_odd`, `sum_div_prod_mul_weightedFib_sq`,
`weightedFib_alternating_div_sum_via_telescoping`,
`weightedFib_one_add_prod_inv_sum_via_telescoping`, and
`shiftedWeightedFib_telescoping_identity_via_telescoping` hold simultaneously for all
`r s n : ℕ`. -/
theorem positive_weights_satisfy_theorems (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (r s n : ℕ) :
    (∀ t ∈ Finset.Icc 1 n, w (2 * t - 1) ≠ 0) ∧
    (∀ t ∈ Finset.Icc 1 n, w (2 * t) ≠ 0) ∧
    (∀ t ∈ Finset.Icc 1 n, w t ≠ 0) ∧
    (∀ j ∈ Finset.Icc 1 n, weightedFib w j ≠ 0) ∧
    (∀ j ∈ Finset.Icc 1 n, 1 + w j ≠ 0) ∧
    (∀ j ∈ Finset.Icc 1 n, weightedFib w (j + 1) ≠ 0) ∧
    (∀ j ∈ Finset.Icc 1 n, w (r + j) ≠ 0) ∧
    weightedFib w (r + 1) ≠ 0 ∧
    shiftedWeightedFib w r (s + 1) ≠ 0 ∧
    (∀ j ∈ Finset.Icc 1 n, weightedFib w (r + j) ≠ 0) ∧
    (∀ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j + 1) (s + j) ≠ 0) := by
  have hle : ∀ k, 0 ≤ w k := fun k ↦ (hw k).le
  refine ⟨fun t _ ↦ (hw _).ne', fun t _ ↦ (hw _).ne', fun t _ ↦ (hw _).ne',
    fun j hj ↦ (weightedFib_pos hle (Finset.mem_Icc.mp hj).1).ne',
    fun j _ ↦ (by linarith [hw j] : 0 < 1 + w j).ne',
    fun j _ ↦ (weightedFib_pos hle (Nat.le_add_left 1 j)).ne',
    fun j _ ↦ (hw _).ne',
    (weightedFib_pos hle (Nat.le_add_left 1 r)).ne',
    (shiftedWeightedFib_pos hle r (Nat.le_add_left 1 s)).ne',
    fun j hj ↦ (weightedFib_pos hle (le_trans (Finset.mem_Icc.mp hj).1 (Nat.le_add_left j r))).ne',
    fun j hj ↦ (shiftedWeightedFib_pos hle (r + j + 1)
      (le_trans (Finset.mem_Icc.mp hj).1 (Nat.le_add_left j s))).ne'⟩

/-- Concrete instantiation of `positive_weights_satisfy_theorems` at the $q$-Fibonacci weights
$w_k = (1 / 2)^k$ over `ℝ` for all `r s n : ℕ`, verifying all denominator hypotheses hold
simultaneously. -/
theorem half_pow_weights_satisfy_theorems (r s n : ℕ) :
    let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    (∀ t ∈ Finset.Icc 1 n, w (2 * t - 1) ≠ 0) ∧
    (∀ t ∈ Finset.Icc 1 n, w (2 * t) ≠ 0) ∧
    (∀ t ∈ Finset.Icc 1 n, w t ≠ 0) ∧
    (∀ j ∈ Finset.Icc 1 n, 1 + w j ≠ 0) ∧
    (∀ j ∈ Finset.Icc 1 n, w (r + j) ≠ 0) ∧
    weightedFib w (r + 1) ≠ 0 ∧
    shiftedWeightedFib w r (s + 1) ≠ 0 ∧
    (∀ j ∈ Finset.Icc 1 n, shiftedWeightedFib w (r + j + 1) (s + j) ≠ 0) := by
  have hw : ∀ k : ℕ, 0 < (1 / 2 : ℝ) ^ k := fun k ↦ by positivity
  obtain ⟨h1, h2, h3, _, h5, _, h7, h8, h9, _, h11⟩ :=
    positive_weights_satisfy_theorems (fun k ↦ (1 / 2 : ℝ) ^ k) hw r s n
  exact ⟨h1, h2, h3, h5, h7, h8, h9, h11⟩

/-- Joint non-vacuity witness on `ℂ` using `exists_nondegenerate_elliptic_witness` at
$(a, b, q, p) = (1/5, 1/3, 1/2, 1/101)$ and $(r, s, n) = (0, 0, 1)$, verifying all nonvanishing
hypotheses of `sum_div_odd_prod_mul_weightedFib_even`, `sum_div_even_prod_mul_weightedFib_odd`,
`sum_div_prod_mul_weightedFib_sq`, `weightedFib_alternating_div_sum`,
`weightedFib_alternating_div_sum_via_telescoping`, `weightedFib_one_add_prod_inv_sum`,
`weightedFib_one_add_prod_inv_sum_via_telescoping`, `shiftedWeightedFib_telescoping_identity`, and
`shiftedWeightedFib_telescoping_identity_via_telescoping` hold simultaneously. -/
theorem exists_elliptic_telescoping_witness :
    let w : ℕ → ℂ := fun k ↦ ellipticFibWeight (1 / 5) (1 / 3) (1 / 2) (1 / 101) k
    (∀ t ∈ Finset.Icc 1 1, w (2 * t - 1) ≠ 0) ∧
    (∀ t ∈ Finset.Icc 1 1, w (2 * t) ≠ 0) ∧
    (∀ t ∈ Finset.Icc 1 1, w t ≠ 0) ∧
    (∀ j ∈ Finset.Icc 1 1, 1 + w j ≠ 0) ∧
    (∀ j ∈ Finset.Icc 1 1, weightedFib w (j + 1) ≠ 0) ∧
    (∀ j ∈ Finset.Icc 1 1, w (0 + j) ≠ 0) ∧
    weightedFib w (0 + 1) ≠ 0 ∧
    shiftedWeightedFib w 0 (0 + 1) ≠ 0 ∧
    (∀ j ∈ Finset.Icc 1 1, shiftedWeightedFib w (0 + j + 1) (0 + j) ≠ 0) := by
  have hew := exists_nondegenerate_elliptic_witness
  dsimp only at hew
  have hw1 : ellipticFibWeight (1 / 5) (1 / 3) (1 / 2) (1 / 101) (1 : ℕ) ≠ 0 := hew.2.2.2.2.1
  have hw2 : ellipticFibWeight (1 / 5) (1 / 3) (1 / 2) (1 / 101) (2 : ℤ) ≠ 0 := by
    rw [ellipticFibWeight_def]
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qTheta_101_mem_ne 1 5 1) (qTheta_101_mem_ne 1 5 2)) (qTheta_101_mem_ne 1 3 (-3)))
      (qTheta_101_mem_ne 3 5 1)) (qTheta_101_mem_ne 3 5 0))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (qTheta_101_mem_ne 1 5 (-1)) (qTheta_101_mem_ne 1 5 0)) (qTheta_101_mem_ne 1 3 1))
        (qTheta_101_mem_ne 3 5 3)) (qTheta_101_mem_ne 3 5 2))) (by norm_num)
  have h1w1 : 1 + ellipticFibWeight (1 / 5) (1 / 3) (1 / 2) (1 / 101) (1 : ℕ) ≠ 0 := by
    have h3 := hew.2.2.2.2.2.1
    simpa [ellipticFib_three] using h3
  have hw1_sub : ∀ j ∈ Finset.Icc 1 1,
      (fun k : ℕ ↦ ellipticFibWeight (1 / 5) (1 / 3) (1 / 2) (1 / 101) k) j ≠ 0 := by
    intro j hj
    have hj1 : j = 1 := by
      have := Finset.mem_Icc.mp hj
      omega
    subst hj1
    exact hw1
  refine ⟨?_, ?_, hw1_sub, ?_, ?_, ?_, by simp, by simp, ?_⟩
  · intro t ht
    have ht1 : t = 1 := by
      have := Finset.mem_Icc.mp ht
      omega
    subst ht1
    exact hw1
  · intro t ht
    have ht1 : t = 1 := by
      have := Finset.mem_Icc.mp ht
      omega
    subst ht1
    exact hw2
  · intro j hj
    have hj1 : j = 1 := by
      have := Finset.mem_Icc.mp hj
      omega
    subst hj1
    exact h1w1
  · intro j hj
    have hj1 : j = 1 := by
      have := Finset.mem_Icc.mp hj
      omega
    subst hj1
    simp
  · intro j hj
    have hj1 : j = 1 := by
      have := Finset.mem_Icc.mp hj
      omega
    subst hj1
    exact hw1
  · intro j hj
    have hj1 : j = 1 := by
      have := Finset.mem_Icc.mp hj
      omega
    subst hj1
    simp

end NonVacuity

end Papers.arxiv_2301_08016
