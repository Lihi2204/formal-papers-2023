module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei K. Svinin, "Somos-4 equation and
   related equations", arXiv:2307.05866, https://arxiv.org/abs/2307.05866. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2307_05866.Basic

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Bi-infinite Lucas Sequences, Vajda's Identity, and Degenerate Somos-4 Solutions

Formalization of Sections 2--4 of Andrei K. Svinin, *Somos-4 equation and related equations*
(`arXiv:2307.05866`, `main.tex`), covering:

1. Bi-infinite Lucas sequences `lucasD` (`D_n`) and general second-order linear recurrence
   sequences `linearSeqT` (`T_n`) over any commutative ring `R` with `IsUnit Q`, including
   negative-index reflection laws, two-step linear recurrences, and `[Field K]` specializations.
2. The Lucas convolution identity (`lucasD_add`), shifted subtraction identity
   (`lucasD_sub_add_one`), Vajda's identity for `lucasD` (`lucasD_vajda`), and Vajda's identity for
   `linearSeqT` (`linearSeqT_vajda`) via `lucasD_vajda_cross`.
3. Symmetrical three-term (`lucasD_symm_three`), general `d`-term cyclic (`lucasD_cyclic_sum`),
   three-term four-linear (`lucasD_four_linear`), and `d = 4` cyclic four-linear
   (`lucasD_four_linear_d4`) identities for `lucasD`.
4. Shifted four-linear identities for `lucasD` (`lucasD_four_linear_shift`,
   `lucasD_lucas_identity`, `lucasD_four_linear_alt`) and `linearSeqT` (`linearSeqT_four_linear`),
   proving that every second-order linear sequence is a degenerate Somos-4 solution
   (`linearSeqT_isSomosFour`), that the normalized sequence `lucasW` (`D_n / q^{n - 1}` for
   `q ^ 2 = Q`) agrees with `companionEDS` (`lucasW_eq_companionEDS`) and satisfies the
   Gale--Robinson-type four-linear relation (`linearSeqT_galeRobinson_lucasW`), and that the
   associated Weierstrass invariants `g₂, g₃` satisfy `g₂ ^ 3 - 27 * g₃ ^ 2 = 0` with explicit
   cubic factorization (`somosFourCurve_factor_linearSeqT`), illustrated on the Fibonacci sequence
   over `ℚ` and `ℂ`.

## Main declarations

* `Papers.arxiv_2307_05866.lucasDNat`, `Papers.arxiv_2307_05866.lucasD`,
  `Papers.arxiv_2307_05866.lucasD_def`, `Papers.arxiv_2307_05866.lucasD_ofNat`,
  `Papers.arxiv_2307_05866.lucasD_zero`, `Papers.arxiv_2307_05866.lucasD_one`,
  `Papers.arxiv_2307_05866.lucasD_two`, `Papers.arxiv_2307_05866.lucasD_three`,
  `Papers.arxiv_2307_05866.lucasD_four`, `Papers.arxiv_2307_05866.lucasD_neg`,
  `Papers.arxiv_2307_05866.lucasD_add_two`: bi-infinite Lucas sequence.
* `Papers.arxiv_2307_05866.linearSeqT`, `Papers.arxiv_2307_05866.linearSeqT_def`,
  `Papers.arxiv_2307_05866.linearSeqT_zero`, `Papers.arxiv_2307_05866.linearSeqT_one`,
  `Papers.arxiv_2307_05866.linearSeqT_two`, `Papers.arxiv_2307_05866.linearSeqT_three`,
  `Papers.arxiv_2307_05866.linearSeqT_neg`, `Papers.arxiv_2307_05866.linearSeqT_add_two`: general
  second-order linear sequence.
* `Papers.arxiv_2307_05866.lucasD_add`, `Papers.arxiv_2307_05866.lucasD_sub_add_one`,
  `Papers.arxiv_2307_05866.lucasD_vajda`, `Papers.arxiv_2307_05866.lucasD_vajda_cross`,
  `Papers.arxiv_2307_05866.linearSeqT_vajda`: convolution and Vajda identities.
* `Papers.arxiv_2307_05866.lucasD_symm_three`, `Papers.arxiv_2307_05866.lucasD_cyclic_sum`,
  `Papers.arxiv_2307_05866.lucasD_four_linear`, `Papers.arxiv_2307_05866.lucasD_four_linear_d4`:
  symmetrical, cyclic, and four-linear identities.
* `Papers.arxiv_2307_05866.lucasD_four_linear_shift`,
  `Papers.arxiv_2307_05866.lucasD_lucas_identity`, `Papers.arxiv_2307_05866.lucasD_four_linear_alt`,
  `Papers.arxiv_2307_05866.linearSeqT_four_linear`,
  `Papers.arxiv_2307_05866.linearSeqT_isSomosFour`, `Papers.arxiv_2307_05866.lucasW`,
  `Papers.arxiv_2307_05866.lucasW_eq_companionEDS`,
  `Papers.arxiv_2307_05866.linearSeqT_galeRobinson_lucasW`,
  `Papers.arxiv_2307_05866.somosFourInvariant_linearSeqT`,
  `Papers.arxiv_2307_05866.somosFourCurveG₂_linearSeqT`,
  `Papers.arxiv_2307_05866.somosFourCurveG₃_linearSeqT`,
  `Papers.arxiv_2307_05866.somosFourCurve_disc_linearSeqT`,
  `Papers.arxiv_2307_05866.somosFourCurve_factor_linearSeqT`: degenerate Somos-4, companion EDS,
  Gale--Robinson, and degenerate Weierstrass curve results.
* `Papers.arxiv_2307_05866.lucasFibonacci_values`,
  `Papers.arxiv_2307_05866.lucasFibonacci_isSomosFour`,
  `Papers.arxiv_2307_05866.lucasFibonacci_invariants`,
  `Papers.arxiv_2307_05866.lucasFibonacci_complex_lucasW_companionEDS`,
  `Papers.arxiv_2307_05866.lucasFibonacci_invariant_zero_ne_one`,
  `Papers.arxiv_2307_05866.somosFourCurveG₂_zero_P_ne`: non-vacuity and sharpness witnesses on
  Fibonacci over `ℚ` and `ℂ`.

## Source correspondence

* `main.tex` (`arXiv:2307.05866`):
  * Section 2: `\label{0921}` (`linearSeqT_add_two`), `\label{0921888}` (`linearSeqT`),
    `\label{5544}` (`lucasD_neg`), `\label{60967326}` (`lucasD_add`), `\label{673095426}`
    (`lucasD_sub_add_one`), Lemma `\label{9809}` / `\label{6426}` (`lucasD_vajda`), and
    `\label{6400026}` (`linearSeqT_vajda`, `lucasD_vajda_cross`).
  * Section 3: Lemma `\label{65565}` / `\label{6428756}` (`lucasD_symm_three`), `\label{3421}`
    (`lucasD_cyclic_sum`), Lemma `\label{7765}` / `\label{34211111}` (`lucasD_four_linear`), and
    `\label{31}` at $d = 4$ (`lucasD_four_linear_d4`).
  * Section 4: `\label{870009}` (`lucasD_four_linear_shift`), `\label{809}`
    (`lucasD_lucas_identity`), `\label{09}` (`lucasD_four_linear_alt`), `\label{59084}`
    (`linearSeqT_four_linear` via `\label{094532}`, `\label{8876590}`, `\label{7765498}`),
    `\label{590800084}` / `\label{65420}` / `\label{65765090}` (`linearSeqT_isSomosFour`),
    `\label{763098}` (`lucasW`, `lucasW_eq_companionEDS`), `\label{843009}`
    (`lucasW_isEllipticNet`), Theorem `\label{850987}` / `\label{599964084}`
    (`linearSeqT_isSomosFour`, `linearSeqT_galeRobinson_lucasW`), and degenerate curve invariants
    and factorization (`somosFourInvariant_linearSeqT`, `somosFourCurveG₂_linearSeqT`,
    `somosFourCurveG₃_linearSeqT`, `somosFourCurve_disc_linearSeqT`,
    `somosFourCurve_factor_linearSeqT`).
-/

public section

namespace Papers.arxiv_2307_05866

section UnitHelpers

private lemma unit_zpow_add {R : Type*} [CommRing R] {Q : R} (hQ : IsUnit Q) (a b : ℤ) :
    ((hQ.unit ^ (a + b) : Rˣ) : R) =
      ((hQ.unit ^ a : Rˣ) : R) * ((hQ.unit ^ b : Rˣ) : R) := by rw [zpow_add, Units.val_mul]

private lemma unit_zpow_zero {R : Type*} [CommRing R] {Q : R} (hQ : IsUnit Q) :
    ((hQ.unit ^ (0 : ℤ) : Rˣ) : R) = 1 := by simp

private lemma unit_zpow_one {R : Type*} [CommRing R] {Q : R} (hQ : IsUnit Q) :
    ((hQ.unit ^ (1 : ℤ) : Rˣ) : R) = Q := by simp

private lemma unit_zpow_natCast {R : Type*} [CommRing R] {Q : R} (hQ : IsUnit Q) (n : ℕ) :
    ((hQ.unit ^ (n : ℤ) : Rˣ) : R) = Q ^ n := by simp

private lemma unit_zpow_neg_natCast {R : Type*} [CommRing R] {Q : R} (hQ : IsUnit Q) (n : ℕ) :
    ((hQ.unit ^ (-(n : ℤ)) : Rˣ) : R) = ((hQ.unit⁻¹ : Rˣ) : R) ^ n := by simp

private lemma unit_zpow_mul_inv {R : Type*} [CommRing R] {Q : R} (hQ : IsUnit Q) (a : ℤ) :
    ((hQ.unit ^ a : Rˣ) : R) * ((hQ.unit ^ (-a) : Rˣ) : R) = 1 := by
  rw [← unit_zpow_add hQ, add_neg_cancel, unit_zpow_zero]

private lemma mul_unit_zpow_pred {R : Type*} [CommRing R] {Q : R} (hQ : IsUnit Q) (n : ℤ) :
    Q * ((hQ.unit ^ (n - 1) : Rˣ) : R) = ((hQ.unit ^ n : Rˣ) : R) := by
  calc Q * ((hQ.unit ^ (n - 1) : Rˣ) : R)
      = ((hQ.unit ^ (1 : ℤ) : Rˣ) : R) * ((hQ.unit ^ (n - 1) : Rˣ) : R) := by rw [unit_zpow_one]
    _ = ((hQ.unit ^ n : Rˣ) : R) := by rw [← unit_zpow_add hQ]; congr 2; ring

private lemma eq_zero_of_mul_zpow_neg {R : Type*} [CommRing R] {Q x : R} (hQ : IsUnit Q)
    (b : ℤ) (h : x * ((hQ.unit ^ (-b) : Rˣ) : R) = 0) : x = 0 := by
  have hm := congr_arg (· * ((hQ.unit ^ b : Rˣ) : R)) h
  rw [mul_assoc, ← unit_zpow_add hQ, neg_add_cancel, unit_zpow_zero, mul_one, zero_mul] at hm
  exact hm

private lemma unit_zpow_sq_pow {R : Type*} [CommRing R] {q : R} (hq : IsUnit q) (a : ℤ) :
    (((hq.pow 2).unit ^ a : Rˣ) : R) = ((hq.unit ^ (2 * a) : Rˣ) : R) := by
  have hu : (hq.pow 2).unit = hq.unit ^ 2 := by ext; simp
  rw [hu, ← zpow_natCast, ← zpow_mul]; congr 2

end UnitHelpers

/-! ### Bi-infinite Lucas and second-order linear sequences -/

section LucasSequence

variable {R : Type*} [CommRing R]

/-- Forward (`ℕ`-indexed) Lucas sequence `(D_n)` with parameters `(P, Q)`, satisfying
`D_0 = 0`, `D_1 = 1`, and `D_{n + 2} = P * D_{n + 1} - Q * D_n`. -/
def lucasDNat (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasDNat P Q (n + 1) - Q * lucasDNat P Q n

/-- Base value `lucasDNat P Q 0 = 0`. -/
@[simp]
theorem lucasDNat_zero (P Q : R) : lucasDNat P Q 0 = 0 := by rfl

/-- Base value `lucasDNat P Q 1 = 1`. -/
@[simp]
theorem lucasDNat_one (P Q : R) : lucasDNat P Q 1 = 1 := by rfl

/-- Two-step linear recurrence `D_{n + 2} = P * D_{n + 1} - Q * D_n` for `Somos.lucasDNat`. -/
theorem lucasDNat_add_two (P Q : R) (n : ℕ) :
    lucasDNat P Q (n + 2) = P * lucasDNat P Q (n + 1) - Q * lucasDNat P Q n := by
  rfl

/-- Value `lucasDNat P Q 2 = P`. -/
@[simp]
theorem lucasDNat_two (P Q : R) : lucasDNat P Q 2 = P := by
  rw [lucasDNat_add_two, lucasDNat_one, lucasDNat_zero]; ring

/-- Value `lucasDNat P Q 3 = P ^ 2 - Q`. -/
@[simp]
theorem lucasDNat_three (P Q : R) : lucasDNat P Q 3 = P ^ 2 - Q := by
  rw [lucasDNat_add_two, lucasDNat_two, lucasDNat_one]; ring

/-- Value `lucasDNat P Q 4 = P * (P ^ 2 - 2 * Q)`. -/
@[simp]
theorem lucasDNat_four (P Q : R) : lucasDNat P Q 4 = P * (P ^ 2 - 2 * Q) := by
  rw [lucasDNat_add_two, lucasDNat_three, lucasDNat_two]; ring

/-- Ring-homomorphism functoriality of `Somos.lucasDNat`. -/
theorem map_lucasDNat {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (P Q : R) (n : ℕ) : f (lucasDNat P Q n) = lucasDNat (f P) (f Q) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [lucasDNat_add_two, lucasDNat_add_two, map_sub, map_mul, map_mul,
        ih (n + 1) (by omega), ih n (by omega)]

/-- Bi-infinite (`ℤ`-indexed) Lucas sequence `(D_n)` with parameters `(P, Q)` and unit assumption
`hQ : IsUnit Q`, extending `lucasDNat` to negative indices via `D_{-n} = -D_n * Q⁻¹ ^ n`. -/
noncomputable def lucasD (P Q : R) (hQ : IsUnit Q) (n : ℤ) : R :=
  if 0 ≤ n then lucasDNat P Q n.toNat
  else -lucasDNat P Q (-n).toNat * ((hQ.unit⁻¹ : Rˣ) : R) ^ (-n).toNat

/-- Definitional formula for `Somos.lucasD`. -/
theorem lucasD_def (P Q : R) (hQ : IsUnit Q) (n : ℤ) :
    lucasD P Q hQ n =
      if 0 ≤ n then lucasDNat P Q n.toNat
      else -lucasDNat P Q (-n).toNat * ((hQ.unit⁻¹ : Rˣ) : R) ^ (-n).toNat := by rfl

/-- Compatibility of `Somos.lucasD` with `Somos.lucasDNat` on natural numbers. -/
@[simp]
theorem lucasD_ofNat (P Q : R) (hQ : IsUnit Q) (n : ℕ) :
    lucasD P Q hQ n = lucasDNat P Q n := by simp [lucasD_def]

/-- Base value `lucasD P Q hQ 0 = 0`. -/
@[simp]
theorem lucasD_zero (P Q : R) (hQ : IsUnit Q) : lucasD P Q hQ 0 = 0 := by
  simpa using lucasD_ofNat P Q hQ 0

/-- Base value `lucasD P Q hQ 1 = 1`. -/
@[simp]
theorem lucasD_one (P Q : R) (hQ : IsUnit Q) : lucasD P Q hQ 1 = 1 := by
  simpa using lucasD_ofNat P Q hQ 1

/-- Value `lucasD P Q hQ 2 = P`. -/
@[simp]
theorem lucasD_two (P Q : R) (hQ : IsUnit Q) : lucasD P Q hQ 2 = P := by
  simpa using lucasD_ofNat P Q hQ 2

/-- Value `lucasD P Q hQ 3 = P ^ 2 - Q`. -/
@[simp]
theorem lucasD_three (P Q : R) (hQ : IsUnit Q) : lucasD P Q hQ 3 = P ^ 2 - Q := by
  simpa using lucasD_ofNat P Q hQ 3

/-- Value `lucasD P Q hQ 4 = P * (P ^ 2 - 2 * Q)`. -/
@[simp]
theorem lucasD_four (P Q : R) (hQ : IsUnit Q) : lucasD P Q hQ 4 = P * (P ^ 2 - 2 * Q) := by
  simpa using lucasD_ofNat P Q hQ 4

/-- Negative-index reflection law `D_{-n} = -D_n * Q^{-n}` for all `n : ℤ`. -/
@[simp]
theorem lucasD_neg (P Q : R) (hQ : IsUnit Q) (n : ℤ) :
    lucasD P Q hQ (-n) = -lucasD P Q hQ n * ((hQ.unit ^ (-n) : Rˣ) : R) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have hkn : n = -(k : ℤ) := by omega
    rw [hkn, neg_neg, lucasD_ofNat, lucasD_def, ite_eq_right (fun h ↦ absurd h (by omega)),
      neg_neg, Int.toNat_natCast, unit_zpow_natCast hQ]
    have hinv : ((hQ.unit⁻¹ : Rˣ) : R) ^ k * Q ^ k = 1 := by
      rw [← mul_pow, IsUnit.val_inv_mul, one_pow]
    linear_combination -lucasDNat P Q k * hinv
  · simp
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn.le
    rw [hk, lucasD_ofNat, lucasD_def, ite_eq_right (fun h ↦ absurd h (by omega)),
      neg_neg, Int.toNat_natCast, unit_zpow_neg_natCast hQ]

/-- Field specialization of `Somos.lucasD_neg`: `D_{-n} = -D_n / Q ^ n`. -/
theorem lucasD_neg_field {K : Type*} [Field K] (P Q : K) (hQ : Q ≠ 0) (n : ℤ) :
    lucasD P Q hQ.isUnit (-n) = -lucasD P Q hQ.isUnit n / Q ^ n := by
  rw [lucasD_neg, div_eq_mul_inv, ← zpow_neg]
  congr 1
  simp

private lemma lucasD_zpow_neg_self (P Q : R) (hQ : IsUnit Q) (a : ℤ) :
    ((hQ.unit ^ a : Rˣ) : R) * lucasD P Q hQ (-a) = -lucasD P Q hQ a := by
  rw [lucasD_neg]
  linear_combination -lucasD P Q hQ a * unit_zpow_mul_inv hQ a

private lemma lucasD_zpow_swap (P Q : R) (hQ : IsUnit Q) (c a b : ℤ) :
    ((hQ.unit ^ (a + c) : Rˣ) : R) * lucasD P Q hQ (b - a) =
      -((hQ.unit ^ (b + c) : Rˣ) : R) * lucasD P Q hQ (a - b) := by
  rw [show b - a = -(a - b) by ring, lucasD_neg]
  have hq : ((hQ.unit ^ (a + c) : Rˣ) : R) * ((hQ.unit ^ (-(a - b)) : Rˣ) : R) =
      ((hQ.unit ^ (b + c) : Rˣ) : R) := by rw [← unit_zpow_add hQ]; congr 2; ring
  linear_combination -lucasD P Q hQ (a - b) * hq

/-- Bi-infinite two-step linear recurrence `D_{n + 2} = P * D_{n + 1} - Q * D_n` for all
`n : ℤ`. -/
theorem lucasD_add_two (P Q : R) (hQ : IsUnit Q) (n : ℤ) :
    lucasD P Q hQ (n + 2) = P * lucasD P Q hQ (n + 1) - Q * lucasD P Q hQ n := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
      lucasD_ofNat, lucasD_ofNat, lucasD_ofNat, lucasDNat_add_two]
  · have hlt : n ≤ -1 := by omega
    rcases eq_or_lt_of_le hlt with rfl | hn2
    · have hneg1 : lucasD P Q hQ (-1) = -((hQ.unit⁻¹ : Rˣ) : R) := by simp
      rw [show (-1 : ℤ) + 2 = 1 by ring, show (-1 : ℤ) + 1 = 0 by ring, lucasD_one,
        lucasD_zero, hneg1]; simp [IsUnit.mul_val_inv]
    · have hle : n ≤ -2 := by omega
      rcases eq_or_lt_of_le hle with rfl | hn3
      · have hneg1 : lucasD P Q hQ (-1) = -((hQ.unit⁻¹ : Rˣ) : R) := by simp
        have hneg2 : lucasD P Q hQ (-2) = -P * ((hQ.unit⁻¹ : Rˣ) : R) ^ 2 := by simp
        rw [show (-2 : ℤ) + 2 = 0 by ring, show (-2 : ℤ) + 1 = -1 by ring, lucasD_zero,
          hneg1, hneg2]
        have hinv : Q * ((hQ.unit⁻¹ : Rˣ) : R) ^ 2 = ((hQ.unit⁻¹ : Rˣ) : R) := by
          rw [sq, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
        linear_combination -P * hinv
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 2 by omega)
        have h0 : n = -((k + 2 : ℕ) : ℤ) := by push_cast; omega
        have h1 : n + 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; omega
        have h2 : n + 2 = -((k : ℕ) : ℤ) := by omega
        rw [h2, h1, h0, lucasD_neg, lucasD_neg, lucasD_neg, lucasD_ofNat, lucasD_ofNat,
          lucasD_ofNat]
        have hq0 : Q * ((hQ.unit ^ (-((k + 2 : ℕ) : ℤ)) : Rˣ) : R) =
            ((hQ.unit ^ (-((k + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
          rw [show -((k + 2 : ℕ) : ℤ) = -1 + -((k + 1 : ℕ) : ℤ) by push_cast; ring,
            unit_zpow_add hQ]
          linear_combination ((hQ.unit ^ (-((k + 1 : ℕ) : ℤ)) : Rˣ) : R) *
            (by simp [IsUnit.mul_val_inv] : Q * ((hQ.unit ^ (-1 : ℤ) : Rˣ) : R) = 1)
        have hq1 : ((hQ.unit ^ (-((k : ℕ) : ℤ)) : Rˣ) : R) =
            Q * ((hQ.unit ^ (-((k + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
          rw [show -((k : ℕ) : ℤ) = 1 + -((k + 1 : ℕ) : ℤ) by push_cast; ring,
            unit_zpow_add hQ, unit_zpow_one]
        rw [hq1, show Q * (-lucasDNat P Q (k + 2) *
            ((hQ.unit ^ (-((k + 2 : ℕ) : ℤ)) : Rˣ) : R)) =
            -lucasDNat P Q (k + 2) * (Q * ((hQ.unit ^ (-((k + 2 : ℕ) : ℤ)) : Rˣ) : R)) by ring,
          hq0, lucasDNat_add_two]; ring

/-- Ring-homomorphism functoriality of `Somos.lucasD`. -/
theorem map_lucasD {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (P Q : R) (hQ : IsUnit Q) (n : ℤ) :
    f (lucasD P Q hQ n) = lucasD (f P) (f Q) (hQ.map f) n := by
  rw [lucasD_def, lucasD_def]
  split_ifs
  · exact map_lucasDNat f P Q _
  · have h1 : f Q * f ((hQ.unit⁻¹ : Rˣ) : R) = 1 := by
      rw [← map_mul, IsUnit.mul_val_inv, map_one]
    have hinv : f ((hQ.unit⁻¹ : Rˣ) : R) = (((hQ.map f).unit⁻¹ : Sˣ) : S) := by
      apply (hQ.map f).mul_left_cancel; rw [IsUnit.mul_val_inv]; exact h1
    rw [map_mul, map_neg, map_pow, map_lucasDNat, hinv]

/-- The general bi-infinite second-order linear sequence `(T_n)` with parameters `(P, Q)` and
initial data `(t₀, t₁)` satisfying `T_{n + 2} = P * T_{n + 1} - Q * T_n`, expressed via
`Somos.lucasD` as `T_n = -t₀ * Q * D_{n - 1} + t₁ * D_n`. -/
noncomputable def linearSeqT (P Q t₀ t₁ : R) (hQ : IsUnit Q) (n : ℤ) : R :=
  -t₀ * Q * lucasD P Q hQ (n - 1) + t₁ * lucasD P Q hQ n

/-- Definitional formula for `Somos.linearSeqT`. -/
theorem linearSeqT_def (P Q t₀ t₁ : R) (hQ : IsUnit Q) (n : ℤ) :
    linearSeqT P Q t₀ t₁ hQ n =
      -t₀ * Q * lucasD P Q hQ (n - 1) + t₁ * lucasD P Q hQ n := by rfl

/-- Initial value `linearSeqT P Q t₀ t₁ hQ 0 = t₀`. -/
@[simp]
theorem linearSeqT_zero (P Q t₀ t₁ : R) (hQ : IsUnit Q) :
    linearSeqT P Q t₀ t₁ hQ 0 = t₀ := by
  rw [linearSeqT_def, zero_sub, lucasD_zero, mul_zero, add_zero]
  have hneg1 : lucasD P Q hQ (-1) = -((hQ.unit⁻¹ : Rˣ) : R) := by simp
  rw [hneg1]
  linear_combination t₀ * IsUnit.mul_val_inv hQ

/-- Initial value `linearSeqT P Q t₀ t₁ hQ 1 = t₁`. -/
@[simp]
theorem linearSeqT_one (P Q t₀ t₁ : R) (hQ : IsUnit Q) :
    linearSeqT P Q t₀ t₁ hQ 1 = t₁ := by simp [linearSeqT_def]

/-- Value `linearSeqT P Q t₀ t₁ hQ 2 = -t₀ * Q + t₁ * P`. -/
@[simp]
theorem linearSeqT_two (P Q t₀ t₁ : R) (hQ : IsUnit Q) :
    linearSeqT P Q t₀ t₁ hQ 2 = -t₀ * Q + t₁ * P := by simp [linearSeqT_def]

/-- Value `linearSeqT P Q t₀ t₁ hQ 3 = -t₀ * Q * P + t₁ * (P ^ 2 - Q)`. -/
@[simp]
theorem linearSeqT_three (P Q t₀ t₁ : R) (hQ : IsUnit Q) :
    linearSeqT P Q t₀ t₁ hQ 3 = -t₀ * Q * P + t₁ * (P ^ 2 - Q) := by simp [linearSeqT_def]

/-- Normalization specialization `linearSeqT P Q 0 1 hQ n = lucasD P Q hQ n`. -/
@[simp]
theorem linearSeqT_zero_one (P Q : R) (hQ : IsUnit Q) (n : ℤ) :
    linearSeqT P Q 0 1 hQ n = lucasD P Q hQ n := by simp [linearSeqT_def]

/-- Backward extension formula `T_{-n} = (t₀ * D_{n + 1} - t₁ * D_n) * Q^{-n}` for all
`n : ℤ`. -/
theorem linearSeqT_neg (P Q t₀ t₁ : R) (hQ : IsUnit Q) (n : ℤ) :
    linearSeqT P Q t₀ t₁ hQ (-n) =
      (t₀ * lucasD P Q hQ (n + 1) - t₁ * lucasD P Q hQ n) * ((hQ.unit ^ (-n) : Rˣ) : R) := by
  rw [linearSeqT_def, show -n - 1 = -(n + 1) by ring, lucasD_neg, lucasD_neg]
  have hq : Q * ((hQ.unit ^ (-(n + 1)) : Rˣ) : R) = ((hQ.unit ^ (-n) : Rˣ) : R) := by
    rw [show -(n + 1) = -1 + -n by ring, unit_zpow_add hQ]
    have hq1 : Q * ((hQ.unit ^ (-1 : ℤ) : Rˣ) : R) = 1 := by simp [IsUnit.mul_val_inv]
    linear_combination ((hQ.unit ^ (-n) : Rˣ) : R) * hq1
  linear_combination t₀ * lucasD P Q hQ (n + 1) * hq

/-- Field specialization of `Somos.linearSeqT_neg`:
`T_{-n} = (t₀ * D_{n + 1} - t₁ * D_n) / Q ^ n`. -/
theorem linearSeqT_neg_field {K : Type*} [Field K] (P Q t₀ t₁ : K) (hQ : Q ≠ 0) (n : ℤ) :
    linearSeqT P Q t₀ t₁ hQ.isUnit (-n) =
      (t₀ * lucasD P Q hQ.isUnit (n + 1) - t₁ * lucasD P Q hQ.isUnit n) / Q ^ n := by
  rw [linearSeqT_neg, div_eq_mul_inv, ← zpow_neg]
  congr 1
  simp

/-- Bi-infinite two-step linear recurrence `T_{n + 2} = P * T_{n + 1} - Q * T_n` for all
`n : ℤ`. -/
theorem linearSeqT_add_two (P Q t₀ t₁ : R) (hQ : IsUnit Q) (n : ℤ) :
    linearSeqT P Q t₀ t₁ hQ (n + 2) =
      P * linearSeqT P Q t₀ t₁ hQ (n + 1) - Q * linearSeqT P Q t₀ t₁ hQ n := by
  rw [linearSeqT_def, linearSeqT_def, linearSeqT_def, show n + 2 - 1 = (n - 1) + 2 by ring,
    show n + 1 - 1 = (n - 1) + 1 by ring, lucasD_add_two P Q hQ (n - 1), lucasD_add_two P Q hQ n]
  ring

/-- Ring-homomorphism functoriality of `Somos.linearSeqT`. -/
theorem map_linearSeqT {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (P Q t₀ t₁ : R) (hQ : IsUnit Q) (n : ℤ) :
    f (linearSeqT P Q t₀ t₁ hQ n) = linearSeqT (f P) (f Q) (f t₀) (f t₁) (hQ.map f) n := by
  simp only [linearSeqT_def, map_add, map_mul, map_neg, map_lucasD]

end LucasSequence

/-! ### Convolution and Vajda identities -/

section Vajda

variable {R : Type*} [CommRing R]

/-- Convolution addition identity `D_{n + p} = -Q * D_{p - 1} * D_n + D_p * D_{n + 1}` for all
`p, n : ℤ`. -/
theorem lucasD_add (P Q : R) (hQ : IsUnit Q) (p n : ℤ) :
    lucasD P Q hQ (n + p) =
      -Q * lucasD P Q hQ (p - 1) * lucasD P Q hQ n +
        lucasD P Q hQ p * lucasD P Q hQ (n + 1) := by
  let S : ℤ → Prop := fun k ↦
    (lucasD P Q hQ (k + p) =
      -Q * lucasD P Q hQ (p - 1) * lucasD P Q hQ k +
        lucasD P Q hQ p * lucasD P Q hQ (k + 1)) ∧
    (lucasD P Q hQ (k + 1 + p) =
      -Q * lucasD P Q hQ (p - 1) * lucasD P Q hQ (k + 1) +
        lucasD P Q hQ p * lucasD P Q hQ (k + 2))
  have hS : ∀ k : ℤ, S k := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · refine ⟨by simp, ?_⟩
      have hrec := lucasD_add_two P Q hQ (p - 1)
      rw [show p - 1 + 2 = 1 + p by ring, show p - 1 + 1 = p by ring] at hrec
      rw [zero_add, show (0 : ℤ) + 2 = 2 by rfl, hrec, lucasD_one, lucasD_two]; ring
    · intro m ihm; refine ⟨ihm.2, ?_⟩
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring]
      have hstep : lucasD P Q hQ ((m : ℤ) + 2 + p) =
          P * lucasD P Q hQ ((m : ℤ) + 1 + p) - Q * lucasD P Q hQ ((m : ℤ) + p) := by
        rw [show (m : ℤ) + 2 + p = ((m : ℤ) + p) + 2 by ring,
          show (m : ℤ) + 1 + p = ((m : ℤ) + p) + 1 by ring, lucasD_add_two]
      have hm2 : lucasD P Q hQ ((m : ℤ) + 1 + 2) =
          P * lucasD P Q hQ ((m : ℤ) + 2) - Q * lucasD P Q hQ ((m : ℤ) + 1) := by
        rw [show (m : ℤ) + 1 + 2 = ((m : ℤ) + 1) + 2 by ring, lucasD_add_two,
          show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring]
      have hm1 := lucasD_add_two P Q hQ m
      linear_combination hstep + P * ihm.2 - Q * ihm.1 -
        lucasD P Q hQ p * hm2 + Q * lucasD P Q hQ (p - 1) * hm1
    · intro m ihm
      have ha : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
      have hb : -(m : ℤ) - 1 + 2 = -(m : ℤ) + 1 := by ring
      refine ⟨?_, by rw [ha, hb]; exact ihm.1⟩
      have hrecL := lucasD_add_two P Q hQ (-(m : ℤ) - 1 + p)
      rw [show -(m : ℤ) - 1 + p + 2 = -(m : ℤ) + 1 + p by ring,
        show -(m : ℤ) - 1 + p + 1 = -(m : ℤ) + p by ring] at hrecL
      have hrec1 := lucasD_add_two P Q hQ (-(m : ℤ) - 1); rw [ha, hb] at hrec1
      have hrec2 := lucasD_add_two P Q hQ (-(m : ℤ))
      apply hQ.mul_left_cancel; rw [ha]
      linear_combination hrecL + P * ihm.1 - ihm.2 +
        Q * lucasD P Q hQ (p - 1) * hrec1 - lucasD P Q hQ p * hrec2
  exact (hS n).1

/-- Shifted subtraction identity
`Q^{p - 1} * D_{n - p + 1} = D_p * D_n - D_{p - 1} * D_{n + 1}` for all `p, n : ℤ`. -/
theorem lucasD_sub_add_one (P Q : R) (hQ : IsUnit Q) (p n : ℤ) :
    ((hQ.unit ^ (p - 1) : Rˣ) : R) * lucasD P Q hQ (n - p + 1) =
      lucasD P Q hQ p * lucasD P Q hQ n - lucasD P Q hQ (p - 1) * lucasD P Q hQ (n + 1) := by
  have hadd := lucasD_add P Q hQ (1 - p) n
  rw [show n + (1 - p) = n - p + 1 by ring, show 1 - p - 1 = -p by ring,
    show 1 - p = -(p - 1) by ring, lucasD_neg P Q hQ p, lucasD_neg P Q hQ (p - 1)] at hadd
  have hq : ((hQ.unit ^ (p - 1) : Rˣ) : R) * (Q * ((hQ.unit ^ (-p) : Rˣ) : R)) = 1 := by
    have hq1 : Q * ((hQ.unit ^ (-p) : Rˣ) : R) = ((hQ.unit ^ (-(p - 1)) : Rˣ) : R) := by
      rw [show -(p - 1) = 1 + -p by ring, unit_zpow_add hQ, unit_zpow_one]
    rw [hq1, unit_zpow_mul_inv]
  have hmul := congr_arg (((hQ.unit ^ (p - 1) : Rˣ) : R) * ·) hadd
  linear_combination hmul + lucasD P Q hQ p * lucasD P Q hQ n * hq -
    lucasD P Q hQ (p - 1) * lucasD P Q hQ (n + 1) * unit_zpow_mul_inv hQ (p - 1)

/-- Vajda's identity for `Somos.lucasD`:
`D_{n + p} * D_{n + q} - D_n * D_{n + p + q} = Q ^ n * D_p * D_q` for all `p, q, n : ℤ`. -/
theorem lucasD_vajda (P Q : R) (hQ : IsUnit Q) (p q n : ℤ) :
    lucasD P Q hQ (n + p) * lucasD P Q hQ (n + q) -
        lucasD P Q hQ n * lucasD P Q hQ (n + p + q) =
      ((hQ.unit ^ n : Rˣ) : R) * lucasD P Q hQ p * lucasD P Q hQ q := by
  have h1 := lucasD_add P Q hQ p n
  have h2 := lucasD_add P Q hQ p (n + q)
  rw [show n + q + p = n + p + q by ring] at h2
  have hsub := lucasD_sub_add_one P Q hQ (n + 1) (n + q)
  rw [show n + 1 - 1 = n by ring, show n + q - (n + 1) + 1 = q by ring] at hsub
  linear_combination lucasD P Q hQ (n + q) * h1 - lucasD P Q hQ n * h2 - lucasD P Q hQ p * hsub

/-- Mixed-shift helper identity derived from `Somos.lucasD_vajda` for proving Vajda's identity
for `Somos.linearSeqT`. -/
theorem lucasD_vajda_cross (P Q : R) (hQ : IsUnit Q) (p q n : ℤ) :
    (lucasD P Q hQ (n + p - 1) * lucasD P Q hQ (n + q) +
        lucasD P Q hQ (n + p) * lucasD P Q hQ (n + q - 1)) -
      (lucasD P Q hQ (n - 1) * lucasD P Q hQ (n + p + q) +
        lucasD P Q hQ n * lucasD P Q hQ (n + p + q - 1)) =
      P * ((hQ.unit ^ (n - 1) : Rˣ) : R) * lucasD P Q hQ p * lucasD P Q hQ q := by
  have hv1 := lucasD_vajda P Q hQ (p - 1) q n
  rw [show n + (p - 1) = n + p - 1 by ring, show n + p - 1 + q = n + p + q - 1 by ring] at hv1
  have hv2 := lucasD_vajda P Q hQ (p + 1) q (n - 1)
  rw [show n - 1 + (p + 1) = n + p by ring, show n - 1 + q = n + q - 1 by ring] at hv2
  have hrec := lucasD_add_two P Q hQ (p - 1)
  rw [show p - 1 + 2 = p + 1 by ring, show p - 1 + 1 = p by ring] at hrec
  linear_combination hv1 + hv2 - lucasD P Q hQ (p - 1) * lucasD P Q hQ q * mul_unit_zpow_pred hQ n +
    ((hQ.unit ^ (n - 1) : Rˣ) : R) * lucasD P Q hQ q * hrec

/-- Vajda's identity for `Somos.linearSeqT`:
`T_{n + p} * T_{n + q} - T_n * T_{n + p + q} = c * Q ^ n * D_p * D_q`
with `c = Q * t₀ ^ 2 - P * t₀ * t₁ + t₁ ^ 2` for all `p, q, n : ℤ`. -/
theorem linearSeqT_vajda (P Q t₀ t₁ : R) (hQ : IsUnit Q) (p q n : ℤ) :
    linearSeqT P Q t₀ t₁ hQ (n + p) * linearSeqT P Q t₀ t₁ hQ (n + q) -
        linearSeqT P Q t₀ t₁ hQ n * linearSeqT P Q t₀ t₁ hQ (n + p + q) =
      (Q * t₀ ^ 2 - P * t₀ * t₁ + t₁ ^ 2) *
        ((hQ.unit ^ n : Rˣ) : R) * lucasD P Q hQ p * lucasD P Q hQ q := by
  have hv0 := lucasD_vajda P Q hQ p q (n - 1)
  rw [show n - 1 + p = n + p - 1 by ring, show n - 1 + q = n + q - 1 by ring,
    show n + p - 1 + q = n + p + q - 1 by ring] at hv0
  have hv1 := lucasD_vajda P Q hQ p q n
  have hcross := lucasD_vajda_cross P Q hQ p q n
  rw [linearSeqT_def, linearSeqT_def, linearSeqT_def, linearSeqT_def]
  linear_combination t₀ ^ 2 * Q ^ 2 * hv0 - t₀ * t₁ * Q * hcross + t₁ ^ 2 * hv1 +
    (Q * t₀ ^ 2 - P * t₀ * t₁) * lucasD P Q hQ p * lucasD P Q hQ q * mul_unit_zpow_pred hQ n

/-- Field specialization of `Somos.lucasD_vajda`. -/
theorem lucasD_vajda_field {K : Type*} [Field K] (P Q : K) (hQ : Q ≠ 0) (p q n : ℤ) :
    lucasD P Q hQ.isUnit (n + p) * lucasD P Q hQ.isUnit (n + q) -
        lucasD P Q hQ.isUnit n * lucasD P Q hQ.isUnit (n + p + q) =
      Q ^ n * lucasD P Q hQ.isUnit p * lucasD P Q hQ.isUnit q := by
  simpa using lucasD_vajda P Q hQ.isUnit p q n

/-- Field specialization of `Somos.linearSeqT_vajda`. -/
theorem linearSeqT_vajda_field {K : Type*} [Field K] (P Q t₀ t₁ : K) (hQ : Q ≠ 0)
    (p q n : ℤ) :
    linearSeqT P Q t₀ t₁ hQ.isUnit (n + p) * linearSeqT P Q t₀ t₁ hQ.isUnit (n + q) -
        linearSeqT P Q t₀ t₁ hQ.isUnit n * linearSeqT P Q t₀ t₁ hQ.isUnit (n + p + q) =
      (Q * t₀ ^ 2 - P * t₀ * t₁ + t₁ ^ 2) *
        Q ^ n * lucasD P Q hQ.isUnit p * lucasD P Q hQ.isUnit q := by
  simpa using linearSeqT_vajda P Q t₀ t₁ hQ.isUnit p q n

end Vajda

/-! ### Symmetrical, cyclic, and four-linear identities -/

section SymmCyclicFourLinear

variable {R : Type*} [CommRing R]

private lemma lucasBracket_skew (P Q : R) (hQ : IsUnit Q) (a b : ℤ) :
    lucasD P Q hQ (a - b) * lucasD P Q hQ (a + b) * ((hQ.unit ^ (-a) : Rˣ) : R) =
      -(lucasD P Q hQ (b - a) * lucasD P Q hQ (b + a) * ((hQ.unit ^ (-b) : Rˣ) : R)) := by
  have hsw := lucasD_zpow_swap P Q hQ 0 (-b) (-a)
  rw [show -b - -a = a - b by ring, show -a - -b = b - a by ring,
    show -a + 0 = -a by ring, show -b + 0 = -b by ring] at hsw
  rw [show a + b = b + a by ring]
  linear_combination lucasD P Q hQ (b + a) * hsw

/-- Symmetrical three-term form of Vajda's identity:
`D_{a - b} D_{a + b} Q^{-a} + D_{b - c} D_{b + c} Q^{-b} + D_{c - a} D_{c + a} Q^{-c} = 0`. -/
theorem lucasD_symm_three (P Q : R) (hQ : IsUnit Q) (a b c : ℤ) :
    lucasD P Q hQ (a - b) * lucasD P Q hQ (a + b) * ((hQ.unit ^ (-a) : Rˣ) : R) +
      lucasD P Q hQ (b - c) * lucasD P Q hQ (b + c) * ((hQ.unit ^ (-b) : Rˣ) : R) +
      lucasD P Q hQ (c - a) * lucasD P Q hQ (c + a) * ((hQ.unit ^ (-c) : Rˣ) : R) = 0 := by
  have hv := lucasD_vajda P Q hQ (b + c) (c - b) (a - c)
  rw [show a - c + (b + c) = a + b by ring, show a - c + (c - b) = a - b by ring,
    show a + b + (c - b) = a + c by ring] at hv
  have hq : ((hQ.unit ^ (a - c) : Rˣ) : R) * ((hQ.unit ^ (-a) : Rˣ) : R) =
      ((hQ.unit ^ (-c) : Rˣ) : R) := by
    rw [← unit_zpow_add hQ]; congr 2; ring
  have hca := lucasBracket_skew P Q hQ a c
  have hbc := lucasBracket_skew P Q hQ c b
  rw [show b + c = c + b by ring] at hv hbc ⊢
  linear_combination ((hQ.unit ^ (-a) : Rˣ) : R) * hv +
    lucasD P Q hQ (c + b) * lucasD P Q hQ (c - b) * hq + hca + hbc

private lemma lucasBracket_eq_sub (P Q : R) (hQ : IsUnit Q) (a b : ℤ) :
    lucasD P Q hQ (a - b) * lucasD P Q hQ (a + b) * ((hQ.unit ^ (-a) : Rˣ) : R) =
      lucasD P Q hQ (-b) * lucasD P Q hQ b - lucasD P Q hQ (-a) * lucasD P Q hQ a := by
  have hsym := lucasD_symm_three P Q hQ a b 0
  have hb0 := lucasBracket_skew P Q hQ b 0
  simp only [sub_zero, add_zero, neg_zero, zero_sub, zero_add, unit_zpow_zero,
    mul_one] at hsym hb0
  linear_combination hsym - hb0

/-- Cyclic `d`-term generalization of the symmetrical Vajda identity for `d ≥ 2`:
`∑ j : Fin d, D_{a j - a (j + 1)} * D_{a j + a (j + 1)} * Q^{-a j} = 0`. -/
theorem lucasD_cyclic_sum (P Q : R) (hQ : IsUnit Q) {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (a : Fin d → ℤ) :
    ∑ j : Fin d, lucasD P Q hQ (a j - a (j + 1)) * lucasD P Q hQ (a j + a (j + 1)) *
      ((hQ.unit ^ (-a j) : Rˣ) : R) = 0 := by
  have hsucc : ∀ (k : ℕ) (_hk : 1 ≤ k) (b : Fin (k + 1) → ℤ),
      ∑ j : Fin (k + 1), lucasD P Q hQ (b j - b (j + 1)) * lucasD P Q hQ (b j + b (j + 1)) *
        ((hQ.unit ^ (-b j) : Rˣ) : R) = 0 := by
    intro k hk b
    let φ : ℤ → R := fun x ↦ lucasD P Q hQ (-x) * lucasD P Q hQ x
    have hterm : ∀ j : Fin (k + 1),
        lucasD P Q hQ (b j - b (j + 1)) * lucasD P Q hQ (b j + b (j + 1)) *
            ((hQ.unit ^ (-b j) : Rˣ) : R) =
          φ (b (j + 1)) - φ (b j) := fun j ↦ lucasBracket_eq_sub P Q hQ (b j) (b (j + 1))
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hcast : ∀ j : Fin k, Fin.castSucc j + (1 : Fin (k + 1)) = j.succ := fun j ↦ by
      ext; simp
    have hlast : Fin.last k + (1 : Fin (k + 1)) = 0 := by
      ext; simp
    have hsum1 : ∑ j : Fin (k + 1), φ (b (j + 1)) = (∑ j : Fin k, φ (b j.succ)) + φ (b 0) := by
      rw [Fin.sum_univ_castSucc]; simp_rw [hcast, hlast]
    rw [hsum1, Fin.sum_univ_succ]; ring
  have hgen : ∀ n : ℕ, 2 ≤ n → ∀ [NeZero n] (b : Fin n → ℤ),
      ∑ j : Fin n, lucasD P Q hQ (b j - b (j + 1)) * lucasD P Q hQ (b j + b (j + 1)) *
        ((hQ.unit ^ (-b j) : Rˣ) : R) = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _ b; exact hsucc 1 le_rfl b
    | succ k hk _ => intro _ b; exact hsucc k (by omega) b
  exact hgen d hd a

/-- Three-term four-linear identity for `Somos.lucasD`:
`D_{b - a₃} D_{b + a₃} D_{a₁ - a₂} D_{a₁ + a₂} Q^{-a₁}` + cyclic permutations of `(a₁, a₂, a₃)`
equals `0`. -/
theorem lucasD_four_linear (P Q : R) (hQ : IsUnit Q) (a₁ a₂ a₃ b : ℤ) :
    lucasD P Q hQ (b - a₃) * lucasD P Q hQ (b + a₃) *
        lucasD P Q hQ (a₁ - a₂) * lucasD P Q hQ (a₁ + a₂) * ((hQ.unit ^ (-a₁) : Rˣ) : R) +
      lucasD P Q hQ (b - a₁) * lucasD P Q hQ (b + a₁) *
        lucasD P Q hQ (a₂ - a₃) * lucasD P Q hQ (a₂ + a₃) * ((hQ.unit ^ (-a₂) : Rˣ) : R) +
      lucasD P Q hQ (b - a₂) * lucasD P Q hQ (b + a₂) *
        lucasD P Q hQ (a₃ - a₁) * lucasD P Q hQ (a₃ + a₁) * ((hQ.unit ^ (-a₃) : Rˣ) : R) = 0 := by
  have hscaled :
      (lucasD P Q hQ (b - a₃) * lucasD P Q hQ (b + a₃) * ((hQ.unit ^ (-b) : Rˣ) : R)) *
          (lucasD P Q hQ (a₁ - a₂) * lucasD P Q hQ (a₁ + a₂) * ((hQ.unit ^ (-a₁) : Rˣ) : R)) +
        (lucasD P Q hQ (b - a₁) * lucasD P Q hQ (b + a₁) * ((hQ.unit ^ (-b) : Rˣ) : R)) *
          (lucasD P Q hQ (a₂ - a₃) * lucasD P Q hQ (a₂ + a₃) * ((hQ.unit ^ (-a₂) : Rˣ) : R)) +
        (lucasD P Q hQ (b - a₂) * lucasD P Q hQ (b + a₂) * ((hQ.unit ^ (-b) : Rˣ) : R)) *
          (lucasD P Q hQ (a₃ - a₁) * lucasD P Q hQ (a₃ + a₁) *
            ((hQ.unit ^ (-a₃) : Rˣ) : R)) = 0 := by
    simp_rw [lucasBracket_eq_sub]; ring
  refine eq_zero_of_mul_zpow_neg hQ b ?_
  linear_combination hscaled

/-- Cyclic four-linear identity for `d = 4` with shift index tuple `(4, 4, 1, 3)` (`1`-based). -/
theorem lucasD_four_linear_d4 (P Q : R) (hQ : IsUnit Q) (a₁ a₂ a₃ a₄ b : ℤ) :
    lucasD P Q hQ (b - a₄) * lucasD P Q hQ (b + a₄) *
        lucasD P Q hQ (a₁ - a₂) * lucasD P Q hQ (a₁ + a₂) * ((hQ.unit ^ (-a₁) : Rˣ) : R) +
      lucasD P Q hQ (b - a₄) * lucasD P Q hQ (b + a₄) *
        lucasD P Q hQ (a₂ - a₃) * lucasD P Q hQ (a₂ + a₃) * ((hQ.unit ^ (-a₂) : Rˣ) : R) +
      lucasD P Q hQ (b - a₁) * lucasD P Q hQ (b + a₁) *
        lucasD P Q hQ (a₃ - a₄) * lucasD P Q hQ (a₃ + a₄) * ((hQ.unit ^ (-a₃) : Rˣ) : R) +
      lucasD P Q hQ (b - a₃) * lucasD P Q hQ (b + a₃) *
        lucasD P Q hQ (a₄ - a₁) * lucasD P Q hQ (a₄ + a₁) * ((hQ.unit ^ (-a₄) : Rˣ) : R) = 0 := by
  have hscaled :
      (lucasD P Q hQ (b - a₄) * lucasD P Q hQ (b + a₄) * ((hQ.unit ^ (-b) : Rˣ) : R)) *
          (lucasD P Q hQ (a₁ - a₂) * lucasD P Q hQ (a₁ + a₂) * ((hQ.unit ^ (-a₁) : Rˣ) : R)) +
        (lucasD P Q hQ (b - a₄) * lucasD P Q hQ (b + a₄) * ((hQ.unit ^ (-b) : Rˣ) : R)) *
          (lucasD P Q hQ (a₂ - a₃) * lucasD P Q hQ (a₂ + a₃) * ((hQ.unit ^ (-a₂) : Rˣ) : R)) +
        (lucasD P Q hQ (b - a₁) * lucasD P Q hQ (b + a₁) * ((hQ.unit ^ (-b) : Rˣ) : R)) *
          (lucasD P Q hQ (a₃ - a₄) * lucasD P Q hQ (a₃ + a₄) * ((hQ.unit ^ (-a₃) : Rˣ) : R)) +
        (lucasD P Q hQ (b - a₃) * lucasD P Q hQ (b + a₃) * ((hQ.unit ^ (-b) : Rˣ) : R)) *
          (lucasD P Q hQ (a₄ - a₁) * lucasD P Q hQ (a₄ + a₁) *
            ((hQ.unit ^ (-a₄) : Rˣ) : R)) = 0 := by
    simp_rw [lucasBracket_eq_sub]; ring
  refine eq_zero_of_mul_zpow_neg hQ b ?_
  linear_combination hscaled

end SymmCyclicFourLinear

/-! ### Degenerate Somos-4, companion EDS, Gale--Robinson, and Weierstrass invariants -/

section DegenerateSomosFour

variable {R : Type*} [CommRing R]

/-- Shifted symmetric four-linear identity for `Somos.lucasD`:
`Q^u D_m D_{m+s} D_{n-u} D_{n+u+s}` + cyclic `(u, m, n)` permutations `= 0`
for all `s, m, u, n : ℤ`. -/
theorem lucasD_four_linear_shift (P Q : R) (hQ : IsUnit Q) (s m u n : ℤ) :
    ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ m * lucasD P Q hQ (m + s) *
        lucasD P Q hQ (n - u) * lucasD P Q hQ (n + u + s) +
      ((hQ.unit ^ m : Rˣ) : R) * lucasD P Q hQ n * lucasD P Q hQ (n + s) *
        lucasD P Q hQ (u - m) * lucasD P Q hQ (u + m + s) +
      ((hQ.unit ^ n : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ (u + s) *
        lucasD P Q hQ (m - n) * lucasD P Q hQ (m + n + s) = 0 := by
  have hv1 := lucasD_vajda P Q hQ (n - m) (u + s) m
  rw [show m + (n - m) = n by ring, show m + (u + s) = u + m + s by ring,
    show n + (u + s) = n + u + s by ring] at hv1
  have hv2 := lucasD_vajda P Q hQ (u - n) (m + s) n
  rw [show n + (u - n) = u by ring, show n + (m + s) = m + n + s by ring,
    show u + (m + s) = u + m + s by ring] at hv2
  have hv3 := lucasD_vajda P Q hQ (m - u) (n + s) u
  rw [show u + (m - u) = m by ring, show u + (n + s) = n + u + s by ring,
    show m + (n + s) = m + n + s by ring] at hv3
  have hq1 := lucasD_zpow_swap P Q hQ 0 u n
  have hq2 := lucasD_zpow_swap P Q hQ 0 m u
  have hq3 := lucasD_zpow_swap P Q hQ 0 n m
  simp only [add_zero] at hq1 hq2 hq3
  linear_combination lucasD P Q hQ m * lucasD P Q hQ (n + u + s) * (lucasD P Q hQ (m + s) * hq1 +
    hv2) + lucasD P Q hQ n * lucasD P Q hQ (u + m + s) * (lucasD P Q hQ (n + s) * hq2 + hv3) +
    lucasD P Q hQ u * lucasD P Q hQ (m + n + s) * (lucasD P Q hQ (u + s) * hq3 + hv1)

/-- Lucas's identity
`Q^{u - 1} D_{n - u} D_{n + u} = D_u ^ 2 D_{n - 1} D_{n + 1} - D_{u - 1} D_{u + 1} D_n ^ 2`
for all `u, n : ℤ`. -/
theorem lucasD_lucas_identity (P Q : R) (hQ : IsUnit Q) (u n : ℤ) :
    ((hQ.unit ^ (u - 1) : Rˣ) : R) * lucasD P Q hQ (n - u) * lucasD P Q hQ (n + u) =
      lucasD P Q hQ u ^ 2 * lucasD P Q hQ (n - 1) * lucasD P Q hQ (n + 1) -
        lucasD P Q hQ (u - 1) * lucasD P Q hQ (u + 1) * lucasD P Q hQ n ^ 2 := by
  have hs := lucasD_four_linear_shift P Q hQ 0 1 u n
  simp only [add_zero, lucasD_one, mul_one, unit_zpow_one] at hs
  have hqn := lucasD_zpow_swap P Q hQ 0 n 1; simp only [add_zero, unit_zpow_one] at hqn
  rw [show 1 + n = n + 1 by ring] at hs
  apply hQ.mul_left_cancel
  linear_combination hs - lucasD P Q hQ u ^ 2 * lucasD P Q hQ (n + 1) * hqn +
    lucasD P Q hQ (n - u) * lucasD P Q hQ (n + u) * mul_unit_zpow_pred hQ u

/-- Alternating sign-normalized four-linear identity for `Somos.lucasD` equating
`Q^m D_u D_{u+s} D_{n-m} D_{n+m+s} - Q^u D_m D_{m+s} D_{n-u} D_{n+u+s}` +
`Q^u D_{m-u} D_{u+m+s} D_n D_{n+s}` to `0`. -/
theorem lucasD_four_linear_alt (P Q : R) (hQ : IsUnit Q) (s m u n : ℤ) :
    ((hQ.unit ^ m : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ (u + s) *
        lucasD P Q hQ (n - m) * lucasD P Q hQ (n + m + s) -
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ m * lucasD P Q hQ (m + s) *
        lucasD P Q hQ (n - u) * lucasD P Q hQ (n + u + s) +
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ (m - u) * lucasD P Q hQ (u + m + s) *
        lucasD P Q hQ n * lucasD P Q hQ (n + s) = 0 := by
  have hs := lucasD_four_linear_shift P Q hQ s m u n
  have hq_mn := lucasD_zpow_swap P Q hQ 0 n m
  have hq_um := lucasD_zpow_swap P Q hQ 0 m u
  simp only [add_zero] at hq_mn hq_um
  rw [show m + n + s = n + m + s by ring] at hs
  linear_combination -hs + lucasD P Q hQ u * lucasD P Q hQ (u + s) *
      lucasD P Q hQ (n + m + s) * hq_mn +
    lucasD P Q hQ n * lucasD P Q hQ (n + s) * lucasD P Q hQ (u + m + s) * hq_um

private lemma lucasD_four_linear_coeff_zero (P Q : R) (hQ : IsUnit Q) (s m u : ℤ) :
    ((hQ.unit ^ m : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ (u + s) -
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ m * lucasD P Q hQ (m + s) +
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ (m - u) * lucasD P Q hQ (u + m + s) = 0 := by
  have hv := lucasD_vajda P Q hQ u (u + s) (m - u)
  rw [show m - u + u = m by ring, show m - u + (u + s) = m + s by ring,
    show m + (u + s) = u + m + s by ring] at hv
  have hq : ((hQ.unit ^ (m - u) : Rˣ) : R) * ((hQ.unit ^ u : Rˣ) : R) =
      ((hQ.unit ^ m : Rˣ) : R) := by rw [← unit_zpow_add hQ, sub_add_cancel]
  linear_combination -((hQ.unit ^ u : Rˣ) : R) * hv -
    lucasD P Q hQ u * lucasD P Q hQ (u + s) * hq

/-- First intermediate cross-term identity used in `Somos.linearSeqT_four_linear`,
evaluating the `(n + m + s - 1)`-shifted sum to `-Q^{n+u+s-1} D_u D_m D_{m-u}`. -/
theorem lucasD_four_linear_aux_left (P Q : R) (hQ : IsUnit Q) (s m u n : ℤ) :
    ((hQ.unit ^ m : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ (u + s) *
        lucasD P Q hQ (n - m) * lucasD P Q hQ (n + m + s - 1) -
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ m * lucasD P Q hQ (m + s) *
        lucasD P Q hQ (n - u) * lucasD P Q hQ (n + u + s - 1) +
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ (m - u) * lucasD P Q hQ (u + m + s) *
        lucasD P Q hQ n * lucasD P Q hQ (n + s - 1) =
      -((hQ.unit ^ (n + u + s - 1) : Rˣ) : R) *
        lucasD P Q hQ u * lucasD P Q hQ m * lucasD P Q hQ (m - u) := by
  have hvm := lucasD_vajda P Q hQ (-m) (m + s - 1) n
  rw [show n + -m = n - m by ring, show n + (m + s - 1) = n + m + s - 1 by ring,
    show n - m + (m + s - 1) = n + s - 1 by ring] at hvm
  have hvu := lucasD_vajda P Q hQ (-u) (u + s - 1) n
  rw [show n + -u = n - u by ring, show n + (u + s - 1) = n + u + s - 1 by ring,
    show n - u + (u + s - 1) = n + s - 1 by ring] at hvu
  have hsub := lucasD_sub_add_one P Q hQ (m + s) (u + s - 1)
  rw [show u + s - 1 + 1 = u + s by ring, show u + s - 1 - (m + s) + 1 = u - m by ring] at hsub
  have hum := lucasD_zpow_swap P Q hQ (s - 1) m u
  rw [show m + (s - 1) = m + s - 1 by ring, show u + (s - 1) = u + s - 1 by ring] at hum
  have hqn : ((hQ.unit ^ n : Rˣ) : R) * ((hQ.unit ^ (u + s - 1) : Rˣ) : R) =
      ((hQ.unit ^ (n + u + s - 1) : Rˣ) : R) := by rw [← unit_zpow_add hQ]; congr 2; ring
  linear_combination lucasD P Q hQ n * lucasD P Q hQ (n + s - 1) *
      lucasD_four_linear_coeff_zero P Q hQ s m u +
    ((hQ.unit ^ m : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ (u + s) * hvm -
    ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ m * lucasD P Q hQ (m + s) * hvu +
    ((hQ.unit ^ n : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ (u + s) *
      lucasD P Q hQ (m + s - 1) * lucasD_zpow_neg_self P Q hQ m -
    ((hQ.unit ^ n : Rˣ) : R) * lucasD P Q hQ m * lucasD P Q hQ (m + s) *
      lucasD P Q hQ (u + s - 1) * lucasD_zpow_neg_self P Q hQ u -
    ((hQ.unit ^ n : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ m * (hsub - hum) -
    lucasD P Q hQ u * lucasD P Q hQ m * lucasD P Q hQ (m - u) * hqn

/-- Second intermediate cross-term identity used in `Somos.linearSeqT_four_linear`,
evaluating the `(n - m - 1)`-shifted sum to `Q^{n+u+s-1} D_u D_m D_{m-u}`. -/
theorem lucasD_four_linear_aux_right (P Q : R) (hQ : IsUnit Q) (s m u n : ℤ) :
    ((hQ.unit ^ m : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ (u + s) *
        lucasD P Q hQ (n - m - 1) * lucasD P Q hQ (n + m + s) -
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ m * lucasD P Q hQ (m + s) *
        lucasD P Q hQ (n - u - 1) * lucasD P Q hQ (n + u + s) +
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ (m - u) * lucasD P Q hQ (u + m + s) *
        lucasD P Q hQ (n - 1) * lucasD P Q hQ (n + s) =
      ((hQ.unit ^ (n + u + s - 1) : Rˣ) : R) *
        lucasD P Q hQ u * lucasD P Q hQ m * lucasD P Q hQ (m - u) := by
  have hvm := lucasD_vajda P Q hQ (-m) (m + s + 1) (n - 1)
  rw [show n - 1 + -m = n - m - 1 by ring, show n - 1 + (m + s + 1) = n + m + s by ring,
    show n - m - 1 + (m + s + 1) = n + s by ring] at hvm
  have hvu := lucasD_vajda P Q hQ (-u) (u + s + 1) (n - 1)
  rw [show n - 1 + -u = n - u - 1 by ring, show n - 1 + (u + s + 1) = n + u + s by ring,
    show n - u - 1 + (u + s + 1) = n + s by ring] at hvu
  have hsub := lucasD_sub_add_one P Q hQ (m + s + 1) (u + s)
  rw [show m + s + 1 - 1 = m + s by ring, show u + s - (m + s + 1) + 1 = u - m by ring] at hsub
  have hqn : ((hQ.unit ^ (n - 1) : Rˣ) : R) * ((hQ.unit ^ (u + s) : Rˣ) : R) =
      ((hQ.unit ^ (n + u + s - 1) : Rˣ) : R) := by rw [← unit_zpow_add hQ]; congr 2; ring
  linear_combination lucasD P Q hQ (n - 1) * lucasD P Q hQ (n + s) *
      lucasD_four_linear_coeff_zero P Q hQ s m u +
    ((hQ.unit ^ m : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ (u + s) * hvm -
    ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ m * lucasD P Q hQ (m + s) * hvu +
    ((hQ.unit ^ (n - 1) : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ (u + s) *
      lucasD P Q hQ (m + s + 1) * lucasD_zpow_neg_self P Q hQ m -
    ((hQ.unit ^ (n - 1) : Rˣ) : R) * lucasD P Q hQ m * lucasD P Q hQ (m + s) *
      lucasD P Q hQ (u + s + 1) * lucasD_zpow_neg_self P Q hQ u +
    ((hQ.unit ^ (n - 1) : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ m *
      (hsub - lucasD_zpow_swap P Q hQ s m u) +
    lucasD P Q hQ u * lucasD P Q hQ m * lucasD P Q hQ (m - u) * hqn

/-- Combined cross-term identity obtained by summing `Somos.lucasD_four_linear_aux_left` and
`Somos.lucasD_four_linear_aux_right`. -/
theorem lucasD_four_linear_aux_sum (P Q : R) (hQ : IsUnit Q) (s m u n : ℤ) :
    ((hQ.unit ^ m : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ (u + s) *
        (lucasD P Q hQ (n - m) * lucasD P Q hQ (n + m + s - 1) +
          lucasD P Q hQ (n - m - 1) * lucasD P Q hQ (n + m + s)) -
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ m * lucasD P Q hQ (m + s) *
        (lucasD P Q hQ (n - u) * lucasD P Q hQ (n + u + s - 1) +
          lucasD P Q hQ (n - u - 1) * lucasD P Q hQ (n + u + s)) +
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ (m - u) * lucasD P Q hQ (u + m + s) *
        (lucasD P Q hQ n * lucasD P Q hQ (n + s - 1) +
          lucasD P Q hQ (n - 1) * lucasD P Q hQ (n + s)) = 0 := by
  linear_combination lucasD_four_linear_aux_left P Q hQ s m u n +
    lucasD_four_linear_aux_right P Q hQ s m u n

/-- Four-linear identity for the second-order linear sequence `Somos.linearSeqT`:
`Q^m D_u D_{u+s} T_{n-m} T_{n+m+s} - Q^u D_m D_{m+s} T_{n-u} T_{n+u+s} +`
`Q^u D_{m-u} D_{u+m+s} T_n T_{n+s} = 0`. -/
theorem linearSeqT_four_linear (P Q t₀ t₁ : R) (hQ : IsUnit Q) (s m u n : ℤ) :
    ((hQ.unit ^ m : Rˣ) : R) * lucasD P Q hQ u * lucasD P Q hQ (u + s) *
        linearSeqT P Q t₀ t₁ hQ (n - m) * linearSeqT P Q t₀ t₁ hQ (n + m + s) -
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ m * lucasD P Q hQ (m + s) *
        linearSeqT P Q t₀ t₁ hQ (n - u) * linearSeqT P Q t₀ t₁ hQ (n + u + s) +
      ((hQ.unit ^ u : Rˣ) : R) * lucasD P Q hQ (m - u) * lucasD P Q hQ (u + m + s) *
        linearSeqT P Q t₀ t₁ hQ n * linearSeqT P Q t₀ t₁ hQ (n + s) = 0 := by
  have h1 := lucasD_four_linear_alt P Q hQ s m u n
  have h0 := lucasD_four_linear_alt P Q hQ s m u (n - 1)
  rw [show n - 1 - m = n - m - 1 by ring, show n - 1 + m + s = n + m + s - 1 by ring,
    show n - 1 - u = n - u - 1 by ring, show n - 1 + u + s = n + u + s - 1 by ring,
    show n - 1 + s = n + s - 1 by ring] at h0
  have hcross := lucasD_four_linear_aux_sum P Q hQ s m u n
  rw [linearSeqT_def, linearSeqT_def, linearSeqT_def, linearSeqT_def, linearSeqT_def,
    linearSeqT_def]
  linear_combination t₁ ^ 2 * h1 + t₀ ^ 2 * Q ^ 2 * h0 - t₀ * t₁ * Q * hcross

/-- Every second-order linear sequence `Somos.linearSeqT P Q t₀ t₁ hQ` satisfies the autonomous
Somos-4 recurrence with parameters `(P ^ 2 * Q⁻¹, -(P ^ 2 - Q) * Q⁻¹)`. -/
theorem linearSeqT_isSomosFour (P Q t₀ t₁ : R) (hQ : IsUnit Q) :
    IsSomosFour (P ^ 2 * ((hQ.unit⁻¹ : Rˣ) : R)) (-(P ^ 2 - Q) * ((hQ.unit⁻¹ : Rˣ) : R))
      (linearSeqT P Q t₀ t₁ hQ) := by
  rw [isSomosFour_iff]
  intro n
  have h := linearSeqT_four_linear P Q t₀ t₁ hQ 0 2 1 (n + 2)
  simp only [add_zero] at h
  have hq2 : ((hQ.unit ^ (2 : ℤ) : Rˣ) : R) = Q ^ 2 := by simp
  rw [show (2 : ℤ) - 1 = 1 by ring, show (1 : ℤ) + 2 = 3 by ring,
    show (n + 2 : ℤ) - 2 = n by ring, show (n + 2 : ℤ) + 2 = n + 4 by ring,
    show (n + 2 : ℤ) - 1 = n + 1 by ring, show (n + 2 : ℤ) + 1 = n + 3 by ring,
    lucasD_one, lucasD_two, lucasD_three, hq2, unit_zpow_one hQ] at h
  have hinv := IsUnit.mul_val_inv hQ
  apply hQ.mul_left_cancel; apply hQ.mul_left_cancel
  linear_combination h - Q * P ^ 2 * linearSeqT P Q t₀ t₁ hQ (n + 1) *
      linearSeqT P Q t₀ t₁ hQ (n + 3) * hinv +
    Q * (P ^ 2 - Q) * linearSeqT P Q t₀ t₁ hQ (n + 2) ^ 2 * hinv

/-- Field specialization of `Somos.linearSeqT_isSomosFour`:
`T` satisfies `IsSomosFour (P ^ 2 / Q) (-(P ^ 2 - Q) / Q)`. -/
theorem linearSeqT_isSomosFour_field {K : Type*} [Field K] (P Q t₀ t₁ : K) (hQ : Q ≠ 0) :
    IsSomosFour (P ^ 2 / Q) (-(P ^ 2 - Q) / Q) (linearSeqT P Q t₀ t₁ hQ.isUnit) := by
  have hinv : ((hQ.isUnit.unit⁻¹ : Kˣ) : K) = Q⁻¹ := by
    apply mul_left_cancel₀ hQ; rw [IsUnit.mul_val_inv, mul_inv_cancel₀ hQ]
  simpa only [div_eq_mul_inv, hinv] using linearSeqT_isSomosFour P Q t₀ t₁ hQ.isUnit

/-- The normalized degenerate companion elliptic sequence `W_n = D_n * q^{1 - n}` attached to
parameters `(P, Q)` with `Q = q ^ 2` and `hq : IsUnit q`. -/
noncomputable def lucasW (P q : R) (hq : IsUnit q) (n : ℤ) : R :=
  lucasD P (q ^ 2) (hq.pow 2) n * ((hq.unit ^ (1 - n) : Rˣ) : R)

/-- Definitional formula for `Somos.lucasW`. -/
theorem lucasW_def (P q : R) (hq : IsUnit q) (n : ℤ) :
    lucasW P q hq n = lucasD P (q ^ 2) (hq.pow 2) n * ((hq.unit ^ (1 - n) : Rˣ) : R) := by rfl

/-- Base value `lucasW P q hq 0 = 0`. -/
@[simp]
theorem lucasW_zero (P q : R) (hq : IsUnit q) : lucasW P q hq 0 = 0 := by simp [lucasW_def]

/-- Base value `lucasW P q hq 1 = 1`. -/
@[simp]
theorem lucasW_one (P q : R) (hq : IsUnit q) : lucasW P q hq 1 = 1 := by simp [lucasW_def]

/-- Value `lucasW P q hq 2 = P * q⁻¹`. -/
@[simp]
theorem lucasW_two (P q : R) (hq : IsUnit q) :
    lucasW P q hq 2 = P * ((hq.unit⁻¹ : Rˣ) : R) := by
  simp [lucasW_def, show (1 - 2 : ℤ) = -1 by rfl]

/-- Value `lucasW P q hq 3 = (P ^ 2 - q ^ 2) * q⁻¹ ^ 2`. -/
@[simp]
theorem lucasW_three (P q : R) (hq : IsUnit q) :
    lucasW P q hq 3 = (P ^ 2 - q ^ 2) * ((hq.unit⁻¹ : Rˣ) : R) ^ 2 := by
  rw [lucasW_def, lucasD_three, show (1 - 3 : ℤ) = -(2 : ℕ) by rfl, unit_zpow_neg_natCast hq 2]

/-- Value `lucasW P q hq 4 = P * (P ^ 2 - 2 * q ^ 2) * q⁻¹ ^ 3`. -/
@[simp]
theorem lucasW_four (P q : R) (hq : IsUnit q) :
    lucasW P q hq 4 = P * (P ^ 2 - 2 * q ^ 2) * ((hq.unit⁻¹ : Rˣ) : R) ^ 3 := by
  rw [lucasW_def, lucasD_four, show (1 - 4 : ℤ) = -(3 : ℕ) by rfl, unit_zpow_neg_natCast hq 3]

/-- Anti-symmetry `W (-n) = -W n` of `Somos.lucasW`. -/
@[simp]
theorem lucasW_neg (P q : R) (hq : IsUnit q) (n : ℤ) :
    lucasW P q hq (-n) = -lucasW P q hq n := by
  rw [lucasW_def, lucasW_def, lucasD_neg, unit_zpow_sq_pow hq]
  have h1 : ((hq.unit ^ (2 * -n) : Rˣ) : R) * ((hq.unit ^ (1 - -n) : Rˣ) : R) =
      ((hq.unit ^ (1 - n) : Rˣ) : R) := by rw [← unit_zpow_add hq]; congr 2; ring
  linear_combination -lucasD P (q ^ 2) (hq.pow 2) n * h1

/-- Ring-homomorphism functoriality of `Somos.lucasW`. -/
theorem map_lucasW {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (P q : R) (hq : IsUnit q) (n : ℤ) :
    f (lucasW P q hq n) = lucasW (f P) (f q) (hq.map f) n := by
  rw [lucasW_def, lucasW_def, map_mul, map_lucasD]
  have hu : hq.unit.map (f : R →* S) = (hq.map f).unit := by ext; simp
  have hz : f ((hq.unit ^ (1 - n) : Rˣ) : R) = (((hq.map f).unit ^ (1 - n) : Sˣ) : S) := by
    calc f ((hq.unit ^ (1 - n) : Rˣ) : R)
        = (f : R →* S) ((hq.unit ^ (1 - n) : Rˣ) : R) := rfl
      _ = (((hq.unit.map (f : R →* S)) ^ (1 - n) : Sˣ) : S) := by rw [← Units.coe_map, map_zpow]
      _ = (((hq.map f).unit ^ (1 - n) : Sˣ) : S) := by rw [hu]
  rw [hz]; simp only [map_pow]

private lemma lucasW_mul_lucasW (P q : R) (hq : IsUnit q) (x y : ℤ) :
    lucasW P q hq x * lucasW P q hq y =
      lucasD P (q ^ 2) (hq.pow 2) x * lucasD P (q ^ 2) (hq.pow 2) y *
        ((hq.unit ^ (2 - x - y) : Rˣ) : R) := by
  rw [lucasW_def, lucasW_def]
  have hqxy : ((hq.unit ^ (1 - x) : Rˣ) : R) * ((hq.unit ^ (1 - y) : Rˣ) : R) =
      ((hq.unit ^ (2 - x - y) : Rˣ) : R) := by rw [← unit_zpow_add hq]; congr 2; ring
  linear_combination lucasD P (q ^ 2) (hq.pow 2) x * lucasD P (q ^ 2) (hq.pow 2) y * hqxy

/-- The normalized degenerate companion sequence `Somos.lucasW P q hq` satisfies the four-term
Gale--Robinson-type relation with any second-order linear sequence `T` sharing parameters
`(P, q ^ 2)`. -/
theorem linearSeqT_galeRobinson_lucasW (P q t₀ t₁ : R) (hq : IsUnit q) (s m u n : ℤ) :
    lucasW P q hq u * lucasW P q hq (u + s) *
        linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) (n - m) *
        linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) (n + m + s) -
      lucasW P q hq m * lucasW P q hq (m + s) *
        linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) (n - u) *
        linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) (n + u + s) +
      lucasW P q hq (m - u) * lucasW P q hq (u + m + s) *
        linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) n *
        linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) (n + s) = 0 := by
  have h4 := linearSeqT_four_linear P (q ^ 2) t₀ t₁ (hq.pow 2) s m u n
  have hq1 : ((hq.unit ^ (2 - u - (u + s)) : Rˣ) : R) =
      (((hq.pow 2).unit ^ m : Rˣ) : R) * ((hq.unit ^ (2 - 2 * u - 2 * m - s) : Rˣ) : R) := by
    rw [unit_zpow_sq_pow hq, ← unit_zpow_add hq]; congr 2; ring
  have hq2 : ((hq.unit ^ (2 - m - (m + s)) : Rˣ) : R) =
      (((hq.pow 2).unit ^ u : Rˣ) : R) * ((hq.unit ^ (2 - 2 * u - 2 * m - s) : Rˣ) : R) := by
    rw [unit_zpow_sq_pow hq, ← unit_zpow_add hq]; congr 2; ring
  have hq3 : ((hq.unit ^ (2 - (m - u) - (u + m + s)) : Rˣ) : R) =
      (((hq.pow 2).unit ^ u : Rˣ) : R) * ((hq.unit ^ (2 - 2 * u - 2 * m - s) : Rˣ) : R) := by
    rw [unit_zpow_sq_pow hq, ← unit_zpow_add hq]; congr 2; ring
  rw [lucasW_mul_lucasW P q hq u (u + s), lucasW_mul_lucasW P q hq m (m + s),
    lucasW_mul_lucasW P q hq (m - u) (u + m + s), hq1, hq2, hq3]
  linear_combination ((hq.unit ^ (2 - 2 * u - 2 * m - s) : Rˣ) : R) * h4

/-- Variant of `Somos.linearSeqT_galeRobinson_lucasW` phrased with explicit `Q` and `q ^ 2 = Q`. -/
theorem linearSeqT_galeRobinson_lucasW_of_sq (P Q q t₀ t₁ : R) (hQ : IsUnit Q) (hq : IsUnit q)
    (hqQ : q ^ 2 = Q) (s m u n : ℤ) :
    lucasW P q hq u * lucasW P q hq (u + s) *
        linearSeqT P Q t₀ t₁ hQ (n - m) * linearSeqT P Q t₀ t₁ hQ (n + m + s) -
      lucasW P q hq m * lucasW P q hq (m + s) *
        linearSeqT P Q t₀ t₁ hQ (n - u) * linearSeqT P Q t₀ t₁ hQ (n + u + s) +
      lucasW P q hq (m - u) * lucasW P q hq (u + m + s) *
        linearSeqT P Q t₀ t₁ hQ n * linearSeqT P Q t₀ t₁ hQ (n + s) = 0 := by
  subst hqQ; exact linearSeqT_galeRobinson_lucasW P q t₀ t₁ hq s m u n

/-- Field specialization of `Somos.linearSeqT_galeRobinson_lucasW` with `q ^ 2 = Q`. -/
theorem linearSeqT_galeRobinson_lucasW_field {K : Type*} [Field K] {P Q q t₀ t₁ : K}
    (hQ : Q ≠ 0) (hq : q ≠ 0) (hqQ : q ^ 2 = Q) (s m u n : ℤ) :
    lucasW P q hq.isUnit u * lucasW P q hq.isUnit (u + s) *
        linearSeqT P Q t₀ t₁ hQ.isUnit (n - m) * linearSeqT P Q t₀ t₁ hQ.isUnit (n + m + s) -
      lucasW P q hq.isUnit m * lucasW P q hq.isUnit (m + s) *
        linearSeqT P Q t₀ t₁ hQ.isUnit (n - u) * linearSeqT P Q t₀ t₁ hQ.isUnit (n + u + s) +
      lucasW P q hq.isUnit (m - u) * lucasW P q hq.isUnit (u + m + s) *
        linearSeqT P Q t₀ t₁ hQ.isUnit n * linearSeqT P Q t₀ t₁ hQ.isUnit (n + s) = 0 :=
  linearSeqT_galeRobinson_lucasW_of_sq P Q q t₀ t₁ hQ.isUnit hq.isUnit hqQ s m u n

/-- Reindexed Gale--Robinson bilinear form of `Somos.linearSeqT_galeRobinson_lucasW` in variables
`(N, p, k, n)`. -/
theorem linearSeqT_galeRobinson_lucasW_reindexed (P q t₀ t₁ : R) (hq : IsUnit q)
    (N p k n : ℤ) :
    lucasW P q hq (k - p) * lucasW P q hq (N - p - k) *
        linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) n *
        linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) (n + N) =
      lucasW P q hq k * lucasW P q hq (N - k) *
          linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) (n + p) *
          linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) (n + N - p) -
        lucasW P q hq p * lucasW P q hq (N - p) *
          linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) (n + k) *
          linearSeqT P (q ^ 2) t₀ t₁ (hq.pow 2) (n + N - k) := by
  have h := linearSeqT_galeRobinson_lucasW P q t₀ t₁ hq (N - 2 * k) k (k - p) (n + k)
  rw [show k - p + (N - 2 * k) = N - p - k by ring, show k + (N - 2 * k) = N - k by ring,
    show k - (k - p) = p by ring, show k - p + k + (N - 2 * k) = N - p by ring,
    show n + k - k = n by ring, show n + k + k + (N - 2 * k) = n + N by ring,
    show n + k - (k - p) = n + p by ring, show n + k + (k - p) + (N - 2 * k) = n + N - p by ring,
    show n + k + (N - 2 * k) = n + N - k by ring] at h
  linear_combination h

/-- `IsGaleRobinson` specialization over a field whenever `W (k - p) * W (N - p - k) ≠ 0`. -/
theorem linearSeqT_isGaleRobinson_field {K : Type*} [Field K] {P Q q t₀ t₁ : K}
    (hq : q ≠ 0) (hqQ : q ^ 2 = Q) {N p k : ℤ}
    (hW : lucasW P q hq.isUnit (k - p) * lucasW P q hq.isUnit (N - p - k) ≠ 0) :
    let W := lucasW P q hq.isUnit
    let d := W (k - p) * W (N - p - k)
    IsGaleRobinson (W k * W (N - k) / d) (-W p * W (N - p) / d) N p k
      (linearSeqT P Q t₀ t₁ (hqQ ▸ hq.isUnit.pow 2)) := by
  subst hqQ
  rw [isGaleRobinson_iff]
  intro n
  have hr := linearSeqT_galeRobinson_lucasW_reindexed P q t₀ t₁ hq.isUnit N p k n
  field_simp [left_ne_zero_of_mul hW, right_ne_zero_of_mul hW]
  linear_combination hr

/-- The normalized companion sequence `Somos.lucasW P q hq` is an elliptic net over any commutative
ring `R` with `hq : IsUnit q`. -/
theorem lucasW_isEllipticNet (P q : R) (hq : IsUnit q) : IsEllipticNet (lucasW P q hq) := by
  intro a b c s
  have h := linearSeqT_galeRobinson_lucasW P q 0 1 hq s c b a
  simp only [linearSeqT_zero_one] at h
  have hneg_bc : lucasW P q hq (c - b) = -lucasW P q hq (b - c) := by rw [← lucasW_neg, neg_sub]
  rw [hneg_bc] at h
  have hw1 := lucasW_mul_lucasW P q hq (a - c) (a + c + s)
  have hw2 := lucasW_mul_lucasW P q hq (a - b) (a + b + s)
  have hw3 := lucasW_mul_lucasW P q hq a (a + s)
  rw [show 2 - (a - c) - (a + c + s) = 2 - 2 * a - s by ring] at hw1
  rw [show 2 - (a - b) - (a + b + s) = 2 - 2 * a - s by ring] at hw2
  rw [show 2 - a - (a + s) = 2 - 2 * a - s by ring] at hw3
  rw [IsEllipticNet.rel]
  linear_combination -((hq.unit ^ (2 - 2 * a - s) : Rˣ) : R) * h -
    lucasW P q hq b * lucasW P q hq (b + s) * hw1 +
    lucasW P q hq c * lucasW P q hq (c + s) * hw2 +
    lucasW P q hq (b - c) * lucasW P q hq (b + c + s) * hw3

/-- The normalized companion sequence `Somos.lucasW P q hq` is an elliptic sequence. -/
theorem lucasW_isEllipticSequence (P q : R) (hq : IsUnit q) :
    IsEllipticSequence (lucasW P q hq) :=
  (lucasW_isEllipticNet P q hq).isEllipticSequence

private lemma map_companionEDS {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (b β H : R) (n : ℤ) :
    f (companionEDS b β H n) = companionEDS (f b) (f β) (f H) n := by
  rw [companionEDS_def, companionEDS_def, map_normEDS]; congr 1 <;> simp [somosFourI_def]

private lemma lucasW_eq_companionEDS_universal :
    let R₀ := LaurentPolynomial (Polynomial ℤ)
    let P₀ : R₀ := LaurentPolynomial.C Polynomial.X
    let q₀ : R₀ := LaurentPolynomial.T 1
    let hq₀ : IsUnit q₀ := LaurentPolynomial.isUnit_T 1
    lucasW P₀ q₀ hq₀ =
      companionEDS (P₀ * ((hq₀.unit⁻¹ : R₀ˣ) : R₀))
        (-(P₀ ^ 2 - q₀ ^ 2) * ((hq₀.unit⁻¹ : R₀ˣ) : R₀) ^ 2)
        ((P₀ ^ 2 + 2 * q₀ ^ 2) * ((hq₀.unit⁻¹ : R₀ˣ) : R₀) ^ 2) := by
  intro R₀ P₀ q₀ hq₀
  have h1 : lucasW P₀ q₀ hq₀ 1 ∈ nonZeroDivisors R₀ := by
    rw [lucasW_one]; exact one_mem (nonZeroDivisors R₀)
  have hdom : IsDomain R₀ :=
    IsLocalization.Away.isDomain R₀
      (x := (Polynomial.X : Polynomial (Polynomial ℤ))) Polynomial.X_ne_zero
  have hP0_ne : P₀ ≠ 0 := fun h ↦ by
    have hc := congr_arg (fun p : R₀ ↦ p.coeff 0) h; simp [P₀] at hc
  have h2_ne : lucasW P₀ q₀ hq₀ 2 ≠ 0 := fun h ↦ by
    rw [lucasW_two] at h; apply hP0_ne
    have hx := congr_arg (· * q₀) h
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one, zero_mul] at hx; exact hx
  have h2_mem : lucasW P₀ q₀ hq₀ 2 ∈ nonZeroDivisors R₀ := by
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun _ hx ↦ (hdom.to_noZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero hx).resolve_left
      h2_ne, fun _ hx ↦ (hdom.to_noZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero hx).resolve_right
      h2_ne⟩
  let b₀ : R₀ := P₀ * ((hq₀.unit⁻¹ : R₀ˣ) : R₀)
  let β₀ : R₀ := -(P₀ ^ 2 - q₀ ^ 2) * ((hq₀.unit⁻¹ : R₀ˣ) : R₀) ^ 2
  let H₀ : R₀ := (P₀ ^ 2 + 2 * q₀ ^ 2) * ((hq₀.unit⁻¹ : R₀ˣ) : R₀) ^ 2
  refine (lucasW_isEllipticSequence P₀ q₀ hq₀).ext
    (isEllipticSequence_companionEDS b₀ β₀ H₀) h1 h2_mem (by rw [lucasW_one, companionEDS_one])
    (by rw [lucasW_two, companionEDS_two]) (by rw [lucasW_three, companionEDS_three]; ring) ?_
  rw [lucasW_four, companionEDS_four, somosFourI_def]
  have hq2 : q₀ ^ 2 * ((hq₀.unit⁻¹ : R₀ˣ) : R₀) ^ 2 = 1 := by
    rw [← mul_pow, IsUnit.mul_val_inv, one_pow]
  have hq4 : q₀ ^ 4 * ((hq₀.unit⁻¹ : R₀ˣ) : R₀) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, ← mul_pow, hq2, one_pow]
  linear_combination -P₀ ^ 3 * ((hq₀.unit⁻¹ : R₀ˣ) : R₀) ^ 3 * hq2 -
    2 * P₀ * ((hq₀.unit⁻¹ : R₀ˣ) : R₀) * hq2 + 2 * P₀ * ((hq₀.unit⁻¹ : R₀ˣ) : R₀) * hq4

/-- Over any commutative ring `R` with `hq : IsUnit q`, the normalized Lucas sequence
`Somos.lucasW P q hq` coincides with `Somos.companionEDS` at parameters
`(P * q⁻¹, -(P ^ 2 - q ^ 2) * q⁻², (P ^ 2 + 2 * q ^ 2) * q⁻²)`. -/
theorem lucasW_eq_companionEDS (P q : R) (hq : IsUnit q) :
    lucasW P q hq =
      companionEDS (P * ((hq.unit⁻¹ : Rˣ) : R))
        (-(P ^ 2 - q ^ 2) * ((hq.unit⁻¹ : Rˣ) : R) ^ 2)
        ((P ^ 2 + 2 * q ^ 2) * ((hq.unit⁻¹ : Rˣ) : R) ^ 2) := by
  let R₀ := LaurentPolynomial (Polynomial ℤ)
  let P₀ : R₀ := LaurentPolynomial.C Polynomial.X
  let q₀ : R₀ := LaurentPolynomial.T 1
  let hq₀ : IsUnit q₀ := LaurentPolynomial.isUnit_T 1
  let f : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) P
  let φ : R₀ →+* R := LaurentPolynomial.eval₂ f hq.unit
  have hφP : φ P₀ = P := by
    rw [show φ P₀ = f Polynomial.X from LaurentPolynomial.eval₂_C f hq.unit _,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hφq : φ q₀ = q := by
    rw [show φ q₀ = (hq.unit ^ (1 : ℤ)).val from LaurentPolynomial.eval₂_T f hq.unit 1,
      zpow_one, IsUnit.unit_spec]
  have hφq_inv : φ ((hq₀.unit⁻¹ : R₀ˣ) : R₀) = ((hq.unit⁻¹ : Rˣ) : R) := by
    apply hq.mul_left_cancel; rw [IsUnit.mul_val_inv, ← hφq, ← map_mul, IsUnit.mul_val_inv, map_one]
  ext n
  have hmap := congr_arg φ (congr_fun lucasW_eq_companionEDS_universal n)
  rw [map_lucasW, map_companionEDS] at hmap
  dsimp only [P₀, q₀] at hφP hφq
  simp only [map_mul, map_neg, map_sub, map_add, map_pow, map_ofNat] at hmap
  simp only [hφP, hφq, hφq_inv] at hmap; exact hmap

/-- Field specialization of `Somos.lucasW_eq_companionEDS` with `q ^ 2 = Q`. -/
theorem lucasW_eq_companionEDS_field {K : Type*} [Field K] {P Q q : K}
    (hq : q ≠ 0) (hqQ : q ^ 2 = Q) :
    lucasW P q hq.isUnit = companionEDS (P / q) (-(P ^ 2 - Q) / Q) ((P ^ 2 + 2 * Q) / Q) := by
  subst hqQ
  have hinv : ((hq.isUnit.unit⁻¹ : Kˣ) : K) = q⁻¹ := by
    apply mul_left_cancel₀ hq
    rw [IsUnit.mul_val_inv, mul_inv_cancel₀ hq]
  rw [lucasW_eq_companionEDS]
  simp [div_eq_mul_inv, hinv, inv_pow]

/-! ### Degenerate Somos-4 invariants and Weierstrass curve factorization -/

section FieldInvariants

variable {K : Type*} [Field K]

/-- Over a field `K` with `Q ≠ 0`, the Somos-4 first integral `H` of `Somos.linearSeqT` at index
`n` equals `(P ^ 2 + 2 * Q) / Q` whenever the four consecutive terms `T n, ..., T (n + 3)` are
nonzero. -/
theorem somosFourInvariant_linearSeqT {P Q t₀ t₁ : K} (hQ : Q ≠ 0) {n : ℤ}
    (hn0 : linearSeqT P Q t₀ t₁ hQ.isUnit n ≠ 0)
    (hn1 : linearSeqT P Q t₀ t₁ hQ.isUnit (n + 1) ≠ 0)
    (hn2 : linearSeqT P Q t₀ t₁ hQ.isUnit (n + 2) ≠ 0)
    (hn3 : linearSeqT P Q t₀ t₁ hQ.isUnit (n + 3) ≠ 0) :
    somosFourInvariant (P ^ 2 / Q) (-(P ^ 2 - Q) / Q)
      (linearSeqT P Q t₀ t₁ hQ.isUnit) n = (P ^ 2 + 2 * Q) / Q := by
  have h2 := linearSeqT_add_two P Q t₀ t₁ hQ.isUnit n
  have h3 := linearSeqT_add_two P Q t₀ t₁ hQ.isUnit (n + 1)
  rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at h3
  rw [somosFourInvariant_def]; field_simp [hQ, hn0, hn1, hn2, hn3]; rw [h3, h2]; ring

/-- Evaluation of `Somos.somosFourInvariant_linearSeqT` at `n = 0`. -/
theorem somosFourInvariant_linearSeqT_zero {P Q t₀ t₁ : K} (hQ : Q ≠ 0)
    (ht0 : t₀ ≠ 0) (ht1 : t₁ ≠ 0) (ht2 : -t₀ * Q + t₁ * P ≠ 0)
    (ht3 : -t₀ * Q * P + t₁ * (P ^ 2 - Q) ≠ 0) :
    somosFourInvariant (P ^ 2 / Q) (-(P ^ 2 - Q) / Q)
      (linearSeqT P Q t₀ t₁ hQ.isUnit) 0 = (P ^ 2 + 2 * Q) / Q :=
  somosFourInvariant_linearSeqT hQ (by simpa using ht0) (by simpa using ht1)
    (by simpa using ht2) (by simpa using ht3)

/-- Value of the auxiliary invariant `I = α ^ 2 + β * H = -(P ^ 2 - 2 * Q) / Q` for a
second-order linear sequence. -/
theorem somosFourI_linearSeqT (P Q : K) (hQ : Q ≠ 0) :
    somosFourI (P ^ 2 / Q) (-(P ^ 2 - Q) / Q) ((P ^ 2 + 2 * Q) / Q) = -(P ^ 2 - 2 * Q) / Q := by
  rw [somosFourI_def]; field_simp [hQ]; ring

/-- Closed form `g₂ = (P ^ 2 - 4 * Q) ^ 2 / (12 * Q ^ 2)` for the degenerate Somos-4 curve
invariant attached to `(P, Q)` (`P ≠ 0`, `Q ≠ 0`). -/
theorem somosFourCurveG₂_linearSeqT {P Q : K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    somosFourCurveG₂ (P ^ 2 / Q) (-(P ^ 2 - Q) / Q) ((P ^ 2 + 2 * Q) / Q) =
      (P ^ 2 - 4 * Q) ^ 2 / (12 * Q ^ 2) := by
  rw [somosFourCurveG₂_def]
  by_cases h12 : (12 : K) = 0
  · simp [h12]
  · field_simp [hP, hQ, h12]; ring

/-- Closed form `g₃ = -(P ^ 2 - 4 * Q) ^ 3 / (216 * Q ^ 3)` for the degenerate Somos-4 curve
invariant attached to `(P, Q)` (`P ≠ 0`, `Q ≠ 0`). -/
theorem somosFourCurveG₃_linearSeqT {P Q : K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    somosFourCurveG₃ (P ^ 2 / Q) (-(P ^ 2 - Q) / Q) ((P ^ 2 + 2 * Q) / Q) =
      -(P ^ 2 - 4 * Q) ^ 3 / (216 * Q ^ 3) := by
  rw [somosFourCurveG₃_def]
  by_cases h216 : (216 : K) = 0
  · simp [h216]
  · field_simp [hP, hQ, h216]; ring

private lemma ne_zero_twelve_of_six (h6 : (6 : K) ≠ 0) : (12 : K) ≠ 0 := by
  intro h; apply h6
  have h2 : (2 : K) ≠ 0 := fun h2 ↦ h6 (by linear_combination 3 * h2)
  exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * 6 = 0)).resolve_left h2

private lemma ne_zero_216_of_six (h6 : (6 : K) ≠ 0) : (216 : K) ≠ 0 :=
  fun h ↦ h6 (eq_zero_of_pow_eq_zero (show (6 : K) ^ 3 = 0 by linear_combination h))

/-- Degeneracy relation `g₂ ^ 3 - 27 * g₃ ^ 2 = 0` for the Weierstrass invariants of a
second-order linear sequence (`P ≠ 0`, `Q ≠ 0`). -/
theorem somosFourCurve_disc_linearSeqT {P Q : K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    let α := P ^ 2 / Q
    let β := -(P ^ 2 - Q) / Q
    let H := (P ^ 2 + 2 * Q) / Q
    somosFourCurveG₂ α β H ^ 3 - 27 * somosFourCurveG₃ α β H ^ 2 = 0 := by
  intro α β H
  rw [somosFourCurveG₂_linearSeqT hP hQ, somosFourCurveG₃_linearSeqT hP hQ]
  by_cases h6 : (6 : K) = 0
  · simp [show (12 : K) = 0 by linear_combination 2 * h6,
      show (216 : K) = 0 by linear_combination 36 * h6]
  · field_simp [hQ, ne_zero_twelve_of_six h6, ne_zero_216_of_six h6]; ring

/-- Explicit double-root factorization of the degenerate Weierstrass cubic
`4 x^3 - g₂ x - g₃ = 4 (x - (P^2 - 4Q) / (12Q))^2 (x + (P^2 - 4Q) / (6Q))`
attached to `(P, Q)` (`P ≠ 0`, `Q ≠ 0`). -/
theorem somosFourCurve_factor_linearSeqT {P Q : K} (hP : P ≠ 0) (hQ : Q ≠ 0) (x : K) :
    let α := P ^ 2 / Q
    let β := -(P ^ 2 - Q) / Q
    let H := (P ^ 2 + 2 * Q) / Q
    4 * x ^ 3 - somosFourCurveG₂ α β H * x - somosFourCurveG₃ α β H =
      4 * (x - (P ^ 2 - 4 * Q) / (12 * Q)) ^ 2 * (x + (P ^ 2 - 4 * Q) / (6 * Q)) := by
  intro α β H
  rw [somosFourCurveG₂_linearSeqT hP hQ, somosFourCurveG₃_linearSeqT hP hQ]
  by_cases h6 : (6 : K) = 0
  · have h23 : (2 : K) = 0 ∨ (3 : K) = 0 :=
      mul_eq_zero.mp (by linear_combination h6 : (2 : K) * 3 = 0)
    have h12 : (12 : K) = 0 := by linear_combination 2 * h6
    have h216 : (216 : K) = 0 := by linear_combination 36 * h6
    rcases h23 with h2 | h3
    · simp [show (4 : K) = 0 by linear_combination 2 * h2, h6, h12, h216]
    · simp [h6, h12, h216]; ring
  · field_simp [hQ, h6, ne_zero_twelve_of_six h6, ne_zero_216_of_six h6]; ring

end FieldInvariants

end DegenerateSomosFour

/-! ### Fibonacci non-vacuity and sharpness witnesses -/

section Witness

private lemma linearSeqT_fib_values {K : Type*} [Field K] :
    let T := linearSeqT (1 : K) (-1) 0 1 (by norm_num)
    T 0 = 0 ∧ T 1 = 1 ∧ T 2 = 1 ∧ T 3 = 2 ∧ T 4 = 3 ∧ T 5 = 5 ∧ T 6 = 8 := by
  intro T
  have h0 : T 0 = 0 := linearSeqT_zero 1 (-1) 0 1 _
  have h1 : T 1 = 1 := linearSeqT_one 1 (-1) 0 1 _
  have h2 : T 2 = 1 := by simp [T]
  have h3 : T 3 = 2 := by simp [T]; norm_num
  have h4 : T 4 = 3 := by
    have hr : T 4 = 1 * T 3 - (-1) * T 2 := linearSeqT_add_two (1 : K) (-1) 0 1 (by norm_num) 2
    rw [hr, h2, h3]; norm_num
  have h5 : T 5 = 5 := by
    have hr : T 5 = 1 * T 4 - (-1) * T 3 := linearSeqT_add_two (1 : K) (-1) 0 1 (by norm_num) 3
    rw [hr, h3, h4]; norm_num
  have h6 : T 6 = 8 := by
    have hr : T 6 = 1 * T 5 - (-1) * T 4 := linearSeqT_add_two (1 : K) (-1) 0 1 (by norm_num) 4
    rw [hr, h4, h5]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- Initial values `0, 1, 1, 2, 3, 5, 8` of the Fibonacci sequence `linearSeqT 1 (-1) 0 1`
over `ℚ`. -/
theorem lucasFibonacci_values :
    let T := linearSeqT (1 : ℚ) (-1) 0 1 (by norm_num)
    T 0 = 0 ∧ T 1 = 1 ∧ T 2 = 1 ∧ T 3 = 2 ∧ T 4 = 3 ∧ T 5 = 5 ∧ T 6 = 8 :=
  linearSeqT_fib_values

/-- Over `ℚ`, the Fibonacci sequence satisfies `IsSomosFour (-1) 2`. -/
theorem lucasFibonacci_isSomosFour :
    IsSomosFour (-1 : ℚ) 2 (linearSeqT 1 (-1) 0 1 (by norm_num)) := by
  have hs := linearSeqT_isSomosFour_field (1 : ℚ) (-1) 0 1 (by norm_num)
  rw [show (1 : ℚ) ^ 2 / (-1 : ℚ) = -1 by norm_num,
    show -((1 : ℚ) ^ 2 - (-1 : ℚ)) / (-1 : ℚ) = 2 by norm_num] at hs
  exact hs

/-- Over `ℚ`, the Fibonacci sequence at base index `n = 1` has first integral `H = 1`,
invariants `g₂ = 25 / 12`, `g₃ = 125 / 216`, and vanishing discriminant
`g₂ ^ 3 - 27 * g₃ ^ 2 = 0`. -/
theorem lucasFibonacci_invariants :
    let T := linearSeqT (1 : ℚ) (-1) 0 1 (by norm_num)
    somosFourInvariant (-1 : ℚ) 2 T 1 = 1 ∧
      somosFourCurveG₂ (-1 : ℚ) 2 1 = 25 / 12 ∧
      somosFourCurveG₃ (-1 : ℚ) 2 1 = 125 / 216 ∧
      somosFourCurveG₂ (-1 : ℚ) 2 1 ^ 3 - 27 * somosFourCurveG₃ (-1 : ℚ) 2 1 ^ 2 = 0 := by
  intro T
  obtain ⟨-, h1, h2, h3, h4, -, -⟩ := lucasFibonacci_values
  have ha : (1 : ℚ) ^ 2 / (-1 : ℚ) = -1 := by norm_num
  have hb : -((1 : ℚ) ^ 2 - (-1 : ℚ)) / (-1 : ℚ) = 2 := by norm_num
  have hc : ((1 : ℚ) ^ 2 + 2 * (-1 : ℚ)) / (-1 : ℚ) = 1 := by norm_num
  have hH : somosFourInvariant (-1 : ℚ) 2 T 1 = 1 := by
    have hinv := somosFourInvariant_linearSeqT (P := (1 : ℚ)) (Q := (-1 : ℚ))
      (t₀ := 0) (t₁ := 1) (by norm_num) (n := 1) (by rw [h1]; norm_num)
      (by rw [show (1 : ℤ) + 1 = 2 by rfl, h2]; norm_num)
      (by rw [show (1 : ℤ) + 2 = 3 by rfl, h3]; norm_num)
      (by rw [show (1 : ℤ) + 3 = 4 by rfl, h4]; norm_num)
    rw [ha, hb, hc] at hinv; exact hinv
  have hg2 : somosFourCurveG₂ (-1 : ℚ) 2 1 = 25 / 12 := by
    have hg := somosFourCurveG₂_linearSeqT (P := (1 : ℚ)) (Q := (-1 : ℚ))
      (by norm_num) (by norm_num); norm_num at hg; exact hg
  have hg3 : somosFourCurveG₃ (-1 : ℚ) 2 1 = 125 / 216 := by
    have hg := somosFourCurveG₃_linearSeqT (P := (1 : ℚ)) (Q := (-1 : ℚ))
      (by norm_num) (by norm_num); norm_num at hg; exact hg
  exact ⟨hH, hg2, hg3, by rw [hg2, hg3]; norm_num⟩

/-- Over `ℂ`, the Fibonacci sequence has `T 6 = 8`, satisfies `IsSomosFour (-1) 2`, has
companion EDS equality `lucasW 1 Complex.I _ = companionEDS (-Complex.I) 2 1` with `W 4 = 3 * I`,
and has vanishing curve discriminant `g₂ ^ 3 - 27 * g₃ ^ 2 = 0`. -/
theorem lucasFibonacci_complex_lucasW_companionEDS :
    let T := linearSeqT (1 : ℂ) (-1) 0 1 (by norm_num)
    let W := lucasW (1 : ℂ) Complex.I Complex.I_ne_zero.isUnit
    T 6 = 8 ∧ IsSomosFour (-1 : ℂ) 2 T ∧ W = companionEDS (-Complex.I) 2 1 ∧
      W 4 = 3 * Complex.I ∧
      somosFourCurveG₂ (-1 : ℂ) 2 1 ^ 3 - 27 * somosFourCurveG₃ (-1 : ℂ) 2 1 ^ 2 = 0 := by
  intro T W
  obtain ⟨-, -, -, -, -, -, h6⟩ := linearSeqT_fib_values (K := ℂ)
  have ha : (1 : ℂ) ^ 2 / (-1 : ℂ) = -1 := by norm_num
  have hb : -((1 : ℂ) ^ 2 - (-1 : ℂ)) / (-1 : ℂ) = 2 := by norm_num
  have hc : ((1 : ℂ) ^ 2 + 2 * (-1 : ℂ)) / (-1 : ℂ) = 1 := by norm_num
  have hs4 : IsSomosFour (-1 : ℂ) 2 T := by
    have hs := linearSeqT_isSomosFour_field (1 : ℂ) (-1) 0 1 (by norm_num)
    rw [ha, hb] at hs; exact hs
  have hW : W = companionEDS (-Complex.I) 2 1 := by
    have hw := lucasW_eq_companionEDS_field (P := (1 : ℂ)) (Q := (-1 : ℂ))
      Complex.I_ne_zero Complex.I_sq
    rw [show (1 : ℂ) / Complex.I = -Complex.I by rw [div_eq_mul_inv, one_mul, Complex.inv_I],
      hb, hc] at hw; exact hw
  have hW4 : W 4 = 3 * Complex.I := by
    rw [hW, companionEDS_four, somosFourI_def]
    calc -(((-Complex.I) ^ 2) ^ 2 + 2 * 1) * (-Complex.I)
        = -(((-Complex.I) ^ 2) ^ 2 + 2) * (-Complex.I) := by ring
      _ = 3 * Complex.I := by rw [neg_sq, Complex.I_sq]; ring
  have hdisc : somosFourCurveG₂ (-1 : ℂ) 2 1 ^ 3 -
      27 * somosFourCurveG₃ (-1 : ℂ) 2 1 ^ 2 = 0 := by
    have hd := somosFourCurve_disc_linearSeqT (P := (1 : ℂ)) (Q := (-1 : ℂ))
      (by norm_num) (by norm_num); rw [ha, hb, hc] at hd; exact hd
  exact ⟨h6, hs4, hW, hW4, hdisc⟩

/-- Sharpness witness for nonvanishing in `Somos.somosFourInvariant_linearSeqT`: on Fibonacci
(`T 0 = 0`), evaluating `somosFourInvariant` at `n = 0` yields `-1 / 2 ≠ 1`. -/
theorem lucasFibonacci_invariant_zero_ne_one :
    let T := linearSeqT (1 : ℚ) (-1) 0 1 (by norm_num)
    somosFourInvariant (-1 : ℚ) 2 T 0 = -1 / 2 ∧
      somosFourInvariant (-1 : ℚ) 2 T 0 ≠ 1 := by
  intro T
  obtain ⟨h0, h1, h2, h3, -, -, -⟩ := lucasFibonacci_values
  have hv : somosFourInvariant (-1 : ℚ) 2 T 0 = -1 / 2 := by
    rw [somosFourInvariant_zero, show T 0 = 0 from h0, show T 1 = 1 from h1,
      show T 2 = 1 from h2, show T 3 = 2 from h3]; norm_num
  exact ⟨hv, by rw [hv]; norm_num⟩

/-- Sharpness witness for `P ≠ 0` in `Somos.somosFourCurveG₂_linearSeqT`: at `P = 0, Q = 1`,
`α = 0` forces `somosFourCurveG₂ 0 1 2 = 0 ≠ (0 ^ 2 - 4) ^ 2 / 12`. -/
theorem somosFourCurveG₂_zero_P_ne :
    somosFourCurveG₂ ((0 : ℚ) ^ 2 / 1) (-((0 : ℚ) ^ 2 - 1) / 1) (((0 : ℚ) ^ 2 + 2 * 1) / 1) = 0 ∧
      somosFourCurveG₂ ((0 : ℚ) ^ 2 / 1) (-((0 : ℚ) ^ 2 - 1) / 1) (((0 : ℚ) ^ 2 + 2 * 1) / 1) ≠
        ((0 : ℚ) ^ 2 - 4 * 1) ^ 2 / (12 * 1 ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [somosFourCurveG₂_def]; norm_num
  · rw [somosFourCurveG₂_def]; norm_num

/-- Counterexample witnessing the variable mismatch when substituting `q` for `u` in Lucas's
identity: for Fibonacci parameters `P = 1, Q = -1` over `ℚ` at `n = 4, u = 2, q = 3`,
`(-1) ^ (q - 1) * D (n - u) * D (n + u) = 8 ≠ 22 = D q ^ 2 * D (n - 1) * D (n + 1) -
D (u - 1) * D (u + 1) * D n ^ 2`. -/
theorem lucasD_lucas_identity_printed_ne :
    let D := lucasD (1 : ℚ) (-1) (by norm_num)
    (-1 : ℚ) ^ (3 - 1 : ℤ) * D (4 - 2) * D (4 + 2) ≠
      D 3 ^ 2 * D (4 - 1) * D (4 + 1) - D (2 - 1) * D (2 + 1) * D 4 ^ 2 := by
  intro D
  have h1 : D 1 = 1 := lucasD_one 1 (-1) _
  have h2 : D 2 = 1 := by simp [D]
  have h3 : D 3 = 2 := by simp [D]; norm_num
  have h4 : D 4 = 3 := by simp [D]; norm_num
  have h5 : D 5 = 5 := by
    have hr := lucasD_add_two (1 : ℚ) (-1) (by norm_num) 3
    norm_num [D, h3, h4] at hr
    exact hr
  have h6 : D 6 = 8 := by
    have hr := lucasD_add_two (1 : ℚ) (-1) (by norm_num) 4
    norm_num [D, h4, h5] at hr
    exact hr
  change (-1 : ℚ) ^ (3 - 1 : ℤ) * D 2 * D 6 ≠ D 3 ^ 2 * D 3 * D 5 - D 1 * D 3 * D 4 ^ 2
  rw [h1, h2, h3, h4, h5, h6]
  norm_num

/-- Counterexample distinguishing the normalized denominator `Q ^ (3 / 2) = q ^ 3` from the
cube-root denominator `Q ^ (1 / 3)` in `W 4`: at `P = 1, Q = 4, q = 2`, `lucasW 1 2 _ 4 = -7 / 8`
(`4 ≠ 8 ^ 3`); and at `P = 1, Q = 64` with `q = 8` (`q ^ 2 = Q`) and `c = 4` (`c ^ 3 = Q`),
`lucasW 1 8 _ 4 = -127 / 512` whereas `P * (P ^ 2 - 2 * Q) / c = -127 / 4`. -/
theorem lucasW_four_cube_root_denom_ne :
    let W := lucasW (1 : ℚ) 2 (by norm_num)
    let W64 := lucasW (1 : ℚ) 8 (by norm_num)
    (W 4 = -7 / 8 ∧ (4 : ℚ) ≠ 8 ^ 3) ∧
      ((8 : ℚ) ^ 2 = 64 ∧ (4 : ℚ) ^ 3 = 64 ∧
        W64 4 = -127 / 512 ∧ (1 * (1 ^ 2 - 2 * 64) / 4 : ℚ) = -127 / 4 ∧
        W64 4 ≠ 1 * (1 ^ 2 - 2 * 64) / 4) := by
  intro W W64
  have hinv2 : (((by norm_num : IsUnit (2 : ℚ)).unit⁻¹ : ℚˣ) : ℚ) = 1 / 2 := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
    have hm : (2 : ℚ) * (((by norm_num : IsUnit (2 : ℚ)).unit⁻¹ : ℚˣ) : ℚ) = 1 :=
      (by norm_num : IsUnit (2 : ℚ)).mul_val_inv
    linarith
  have hinv8 : (((by norm_num : IsUnit (8 : ℚ)).unit⁻¹ : ℚˣ) : ℚ) = 1 / 8 := by
    apply mul_left_cancel₀ (by norm_num : (8 : ℚ) ≠ 0)
    have hm : (8 : ℚ) * (((by norm_num : IsUnit (8 : ℚ)).unit⁻¹ : ℚˣ) : ℚ) = 1 :=
      (by norm_num : IsUnit (8 : ℚ)).mul_val_inv
    linarith
  have hW2 : W 4 = -7 / 8 := by dsimp only [W]; rw [lucasW_four, hinv2]; norm_num
  have hW64 : W64 4 = -127 / 512 := by dsimp only [W64]; rw [lucasW_four, hinv8]; norm_num
  refine ⟨⟨hW2, by norm_num⟩, by norm_num, by norm_num, hW64, by norm_num, ?_⟩
  rw [hW64]; norm_num

end Witness

end Papers.arxiv_2307_05866
