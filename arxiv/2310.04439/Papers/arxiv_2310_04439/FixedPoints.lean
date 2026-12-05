module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter A. Kehowski, "Fibonacci Cycles and
   Fixed Points", arXiv:2310.04439 (v1), https://arxiv.org/abs/2310.04439. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04439.FibonacciCycles

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic

/-!
# Isolated Fixed Points and Companion Bases

This module formalizes Section 5 (`s:fixedpoints`) of Walter A. Kehowski, *Fibonacci Cycles and
Fixed Points* (`arXiv:2310.04439v1`):

* `thm_fixed_points_minus`, `thm_fixed_points_plus`, `thm_fixed_points_fib`: isolated fixed points
  `[2n, 4n - 1]` and `[2n, 1]` of `ψ_-` (`thm:fixed-points-minus`), `[2n, 4n + 1]` of `ψ_+`
  (`thm:fixed-points-plus`), and the corresponding Fibonacci fixed points in bases `F_{6n-2}` and
  `F_{6n+2}` (`thm:fixed-points-fib`).
* `companion_fib_sq_eq_a`, `companion_fib_sq_eq_b`, `companion_fib_a`, `companion_fib_b`,
  `companion_fib`: companion bases `F_{4n-1}` and `F_{4n}` (`thm:companion-fib`), noting that
  `(b)` holds for all `1 ≤ n` while `(a)` and `IsCompanionBase` require `2 ≤ n`.
* `companion_odd_base`: every odd base `2n - 1` (`2 ≤ n`) is its own companion base with fixed
  point `n.n|_{2n-1}` (`thm:companion-odd-base`).
* `companion_n`: companion bases `b = n^2 + n + 1 + (n^2 + 1)k` and
  `b' = n^3 + n^2 + 1 + n(n^2 + 1)k` for `1 ≤ n`, `0 ≤ k` (`thm:companion-n`).
* `companion_m_and_n`: general Chinese Remainder Theorem family of companion bases for coprime
  `1 < m < n` (`thm:companion-m-and-n`).
* `companion_consecutive`: specialization to `(n + 1)u.nu` and `nu.(n + 1)u` for `1 ≤ n`, `0 ≤ k`
  (`cor:companion-consecutive`).
* `companion_arith_fib`: arithmetic sequences of Fibonacci companion bases
  `F_{4n-1} + F_{2n} F_{4n+1} k` and `F_{4n} + F_{2n+1} F_{4n+1} k` (`thm:companion-arith-fib`).
* `companion_triangular`: companion bases `b = n^2 + 3n + 3` for `T_n.T_{n+1}|_b` and
  `b' = n^2 + n + 1` for `T_{n+1}.T_n|_{b'}` (`2 ≤ n`, repairing the swapped bases in
  `thm:companion-triangular`).

## Source correspondence

Corresponds to Section 1.2 (`intro-fixed`) and Section 5 (`thm:fixed-points-minus` through
`thm:companion-triangular`) of `arXiv:2310.04439v1`.

## Formalization notes

In `thm:companion-fib` `(a)` and `thm:companion-arith-fib`, the base-`b` digit condition requires
`2 ≤ n` (resp. `(n, k) ≠ (1, 0)`), since at `(n, k) = (1, 0)` the base is `F_3 = 2` and the
leading digit is `F_3 F_1 = 2 = b`. In `thm:companion-triangular`, the paper swaps `b` and `b'`:
`T_n.T_{n+1}` is fixed in base `n^2 + 3n + 3`, while `T_{n+1}.T_n` is fixed in base `n^2 + n + 1`.
See `README.md#formalization-notes` and `Papers/arxiv-2310.04439/Errata.lean`.
-/

namespace Papers.arxiv_2310_04439

public section

/-! ### Isolated fixed points of `ψ_-`, `ψ_+`, and `S_b` (`thm:fixed-points-minus`–`fib`) -/

/-- Theorem `thm:fixed-points-minus` (`main.tex:500`): for `1 ≤ n`, `(a)` `[2n, 4n - 1]` is an
isolated fixed point of `ψ_-` on `𝒫_-(6n - 1)`, and `(b)` `[2n, 1]` is an isolated fixed point of
`ψ_-` on `𝒫_-(2n + 1)`. -/
theorem thm_fixed_points_minus {n : ℕ} (hn : 1 ≤ n) :
    IsIsolatedFixedPt (psiMinus (odd_two_mul_sub_one (show 1 ≤ 3 * n by omega)))
        (⟨2 * n, 4 * n - 1, by omega, by omega, ⟨2 * n - 1, by omega⟩⟩ :
          PairsMinus (2 * (3 * n) - 1)) ∧
      IsIsolatedFixedPt (psiMinus (odd_two_mul_add_one n))
        (⟨2 * n, 1, by omega, by omega, ⟨0, rfl⟩⟩ : PairsMinus (2 * n + 1)) := by
  simp only [isIsolatedFixedPt_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext <;> simp <;> omega
  · intro x hx
    have h2 : (psiMinus (odd_two_mul_sub_one (show 1 ≤ 3 * n by omega)) x).snd = 4 * n - 1 :=
      congrArg PairsMinus.snd hx
    simp only [psiMinus_snd] at h2
    have hpos1 : 1 ≤ x.fst := x.pos_fst
    obtain ⟨k, hk⟩ := x.odd_snd
    have hmin : min x.fst x.snd = 2 * n := by omega
    have hne : x.snd ≠ 2 * n := by omega
    have hsum := x.sum_eq
    ext <;> dsimp <;> omega
  · ext <;> simp <;> omega
  · intro x hx
    have h2 : (psiMinus (odd_two_mul_add_one n) x).snd = 1 := congrArg PairsMinus.snd hx
    simp only [psiMinus_snd] at h2
    have hpos1 : 1 ≤ x.fst := x.pos_fst
    obtain ⟨k, hk⟩ := x.odd_snd
    have hsum := x.sum_eq
    have hmin : min x.fst x.snd = 1 := by omega
    have hne : x.fst ≠ 1 := by omega
    ext <;> dsimp <;> omega

/-- Theorem `thm:fixed-points-plus` (`main.tex:520`): for `1 ≤ n`, `[2n, 4n + 1]` is an isolated
fixed point of `ψ_+` on `𝒫_+(6n + 1)`. -/
theorem thm_fixed_points_plus {n : ℕ} (hn : 1 ≤ n) :
    IsIsolatedFixedPt (psiPlus (odd_two_mul_add_one (3 * n)))
      (⟨2 * n, 4 * n + 1, by omega, ⟨2 * n, by omega⟩⟩ : PairsPlus (2 * (3 * n) + 1)) := by
  simp only [isIsolatedFixedPt_iff]
  refine ⟨?_, ?_⟩
  · ext <;> simp <;> omega
  · intro x hx
    have h2 : (psiPlus (odd_two_mul_add_one (3 * n)) x).snd = 4 * n + 1 :=
      congrArg PairsPlus.snd hx
    simp only [psiPlus_snd] at h2
    obtain ⟨k, hk⟩ := x.odd_snd
    have hsum := x.sum_eq
    have hmin : min x.fst x.snd = 2 * n := by omega
    have hne : x.snd ≠ 2 * n := by omega
    ext <;> dsimp <;> omega

/-- Theorem `thm:fixed-points-fib` (`main.tex:526`): for `1 ≤ n`:
`(a)` `F_{2n}.F_{4n-1}|_{F_{6n-2}}` is a fixed point of `sumSqDigits (Nat.fib (6 * n - 2))` and has
no other preimage in `Set.range (PsiMinus (N := 6 * n - 1))` when `2 ≤ n`;
`(b)` `F_{2n}.F_{4n+1}|_{F_{6n+2}}` is a fixed point of `sumSqDigits (Nat.fib (6 * n + 2))` and has
no other preimage in `Set.range (PsiPlus (N := 6 * n + 1))`. -/
theorem thm_fixed_points_fib {n : ℕ} (hn : 1 ≤ n) :
    (Function.IsFixedPt (sumSqDigits (Nat.fib (6 * n - 2)))
        (Nat.fib (2 * n) * Nat.fib (6 * n - 2) + Nat.fib (4 * n - 1)) ∧
      (2 ≤ n → ∀ z : PairsMinus (6 * n - 1),
        sumSqDigits (Nat.fib (6 * n - 2)) (PsiMinus z) =
          Nat.fib (2 * n) * Nat.fib (6 * n - 2) + Nat.fib (4 * n - 1) →
        PsiMinus z = Nat.fib (2 * n) * Nat.fib (6 * n - 2) + Nat.fib (4 * n - 1))) ∧
    (Function.IsFixedPt (sumSqDigits (Nat.fib (6 * n + 2)))
        (Nat.fib (2 * n) * Nat.fib (6 * n + 2) + Nat.fib (4 * n + 1)) ∧
      ∀ z : PairsPlus (6 * n + 1),
        sumSqDigits (Nat.fib (6 * n + 2)) (PsiPlus z) =
          Nat.fib (2 * n) * Nat.fib (6 * n + 2) + Nat.fib (4 * n + 1) →
        PsiPlus z = Nat.fib (2 * n) * Nat.fib (6 * n + 2) + Nat.fib (4 * n + 1)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hb : 2 ≤ Nat.fib (6 * n - 2) :=
      le_trans (by decide : 2 ≤ Nat.fib 4) (Nat.fib_mono (by omega))
    have hd1 : Nat.fib (2 * n) < Nat.fib (6 * n - 2) :=
      fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
    have hd0 : Nat.fib (4 * n - 1) < Nat.fib (6 * n - 2) :=
      fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
    have hsq := thm_fibminus (n := 3 * n - 1) (i := 2 * n) (by omega) (by omega) (by omega)
    dsimp only at hsq
    have hmin : min (2 * n) (2 * (3 * n - 1) + 1 - 2 * n) = 2 * n := Nat.min_eq_left (by omega)
    rw [hmin, show 2 * (3 * n - 1) + 1 - 2 * n = 4 * n - 1 by omega,
      show 2 * (3 * n - 1) + 1 - (2 * (2 * n) - 1) = 2 * n by omega,
      show 2 * (3 * n - 1) + 1 - 1 = 6 * n - 2 by omega,
      show 2 * (2 * n) - 1 = 4 * n - 1 by omega] at hsq
    change sumSqDigits (Nat.fib (6 * n - 2)) _ = _
    rw [sumSqDigits_two_digits hb hd1 hd0]
    omega
  · intro hn2 z hz
    let z' : PairsMinus (2 * (3 * n - 1) + 1) :=
      ⟨z.fst, z.snd, z.pos_fst, by have := z.sum_eq; omega, z.odd_snd⟩
    have hz'_eq : PsiMinus z' = PsiMinus z := by
      rw [PsiMinus_def, PsiMinus_def, show 2 * (3 * n - 1) + 1 - 1 = 6 * n - 1 - 1 by omega]
    let z₀ : PairsMinus (2 * (3 * n - 1) + 1) :=
      ⟨2 * n, 4 * n - 1, by omega, by omega, ⟨2 * n - 1, by omega⟩⟩
    have hz₀_val : PsiMinus z₀ = Nat.fib (2 * n) * Nat.fib (6 * n - 2) + Nat.fib (4 * n - 1) := by
      rw [PsiMinus_def, show 2 * (3 * n - 1) + 1 - 1 = 6 * n - 2 by omega]
    by_cases hlt : z'.fst < 2 * (3 * n - 1)
    · have hsc := sumSqDigits_PsiMinus (n := 3 * n - 1) (by omega) hlt
      rw [show 2 * (3 * n - 1) + 1 - 1 = 6 * n - 2 by omega] at hsc
      have hψ_lt : (psiMinus (odd_two_mul_add_one (3 * n - 1)) z').fst < 2 * (3 * n - 1) := by
        have hr := z'.pos_fst
        have hsum := z'.sum_eq
        obtain ⟨k, hk⟩ := z'.odd_snd
        rw [psiMinus_fst]
        omega
      have hz₀_lt : z₀.fst < 2 * (3 * n - 1) := by dsimp [z₀]; omega
      have heq_ψ : psiMinus (odd_two_mul_add_one (3 * n - 1)) z' = z₀ := by
        apply PsiMinus_injOn (n := 3 * n - 1) (by omega) hψ_lt hz₀_lt
        rw [← hsc, hz'_eq, hz, ← hz₀_val]
      let w : PairsMinus (2 * (3 * n) - 1) :=
        ⟨z'.fst, z'.snd, z'.pos_fst, by have := z'.sum_eq; omega, z'.odd_snd⟩
      have hw_pre : psiMinus (odd_two_mul_sub_one (show 1 ≤ 3 * n by omega)) w =
          ⟨2 * n, 4 * n - 1, by omega, by omega, ⟨2 * n - 1, by omega⟩⟩ := by
        have h1 := congrArg PairsMinus.fst heq_ψ
        have h2 := congrArg PairsMinus.snd heq_ψ
        simp only [psiMinus_fst, psiMinus_snd] at h1 h2
        ext <;> simp only [psiMinus_fst, psiMinus_snd] <;> dsimp [w, z₀] at h1 h2 ⊢ <;> omega
      have hw_eq := (isIsolatedFixedPt_iff.mp (thm_fixed_points_minus hn).1).2 w hw_pre
      have hz'_z₀ : z' = z₀ := by
        have h1 := congrArg PairsMinus.fst hw_eq
        have h2 := congrArg PairsMinus.snd hw_eq
        ext <;> dsimp [w, z₀] at h1 h2 ⊢ <;> omega
      rw [← hz'_eq, hz'_z₀, hz₀_val]
    · have hsum := z'.sum_eq
      obtain ⟨k, hk⟩ := z'.odd_snd
      have hz'_bdry : z' = ⟨2 * (3 * n - 1), 1, by omega, by omega, ⟨0, rfl⟩⟩ := by
        ext <;> dsimp <;> omega
      have hz_fst : z.fst = 6 * n - 2 := by
        have := congrArg PairsMinus.fst hz'_bdry
        dsimp [z'] at this
        omega
      have hz_snd : z.snd = 1 := by
        have := congrArg PairsMinus.snd hz'_bdry
        dsimp [z'] at this
        omega
      have hsum_eq : sumSqDigits (Nat.fib (6 * n - 2)) (PsiMinus z) = 2 := by
        rw [PsiMinus_def, hz_fst, hz_snd, show 6 * n - 1 - 1 = 6 * n - 2 by omega]
        dsimp only [Nat.fib_one]
        set b := Nat.fib (6 * n - 2)
        have hb3 : 3 ≤ b := le_trans (by decide : 3 ≤ Nat.fib 4) (Nat.fib_mono (by omega))
        have hexp : b * b + 1 = 1 * b ^ 2 + 0 * b + 1 := by ring
        rw [hexp, sumSqDigits_three_digits (by omega) (by omega) (by omega) (by omega)]
        norm_num
      rw [hsum_eq] at hz
      have hpos1 : 1 ≤ Nat.fib (2 * n) * Nat.fib (6 * n - 2) :=
        Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))
      have hpos2 : 2 ≤ Nat.fib (4 * n - 1) :=
        le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono (by omega))
      omega
  · have hb : 2 ≤ Nat.fib (6 * n + 2) :=
      le_trans (by decide : 2 ≤ Nat.fib 8) (Nat.fib_mono (by omega))
    have hd1 : Nat.fib (2 * n) < Nat.fib (6 * n + 2) :=
      fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
    have hd0 : Nat.fib (4 * n + 1) < Nat.fib (6 * n + 2) :=
      fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
    have hsq := thm_fibplus (n := 3 * n + 1) (i := 2 * n) (by omega) (by omega)
    dsimp only at hsq
    have hmin : min (2 * n) (2 * (3 * n + 1) - 1 - 2 * n) = 2 * n := Nat.min_eq_left (by omega)
    rw [hmin, show 2 * (3 * n + 1) - 1 - 2 * n = 4 * n + 1 by omega,
      show 2 * (3 * n + 1) - 1 - (2 * (2 * n) + 1) = 2 * n by omega,
      show 2 * (3 * n + 1) - 1 + 1 = 6 * n + 2 by omega,
      show 2 * (2 * n) + 1 = 4 * n + 1 by omega] at hsq
    change sumSqDigits (Nat.fib (6 * n + 2)) _ = _
    rw [sumSqDigits_two_digits hb hd1 hd0]
    omega
  · intro z hz
    let z' : PairsPlus (2 * (3 * n + 1) - 1) :=
      ⟨z.fst, z.snd, by have := z.sum_eq; omega, z.odd_snd⟩
    have hz'_eq : PsiPlus z' = PsiPlus z := by
      rw [PsiPlus_def, PsiPlus_def, show 2 * (3 * n + 1) - 1 + 1 = 6 * n + 1 + 1 by omega]
    let z₀ : PairsPlus (2 * (3 * n + 1) - 1) :=
      ⟨2 * n, 4 * n + 1, by omega, ⟨2 * n, by omega⟩⟩
    have hz₀_val : PsiPlus z₀ = Nat.fib (2 * n) * Nat.fib (6 * n + 2) + Nat.fib (4 * n + 1) := by
      rw [PsiPlus_def, show 2 * (3 * n + 1) - 1 + 1 = 6 * n + 2 by omega]
    have hsc := sumSqDigits_PsiPlus (n := 3 * n + 1) (by omega) z'
    rw [show 2 * (3 * n + 1) - 1 + 1 = 6 * n + 2 by omega] at hsc
    have heq_ψ : psiPlus (odd_two_mul_sub_one (by omega)) z' = z₀ := by
      apply PsiPlus_injective (n := 3 * n + 1) (by omega)
      rw [← hsc, hz'_eq, hz, ← hz₀_val]
    let w : PairsPlus (2 * (3 * n) + 1) :=
      ⟨z'.fst, z'.snd, by have := z'.sum_eq; omega, z'.odd_snd⟩
    have hw_pre : psiPlus (odd_two_mul_add_one (3 * n)) w =
        ⟨2 * n, 4 * n + 1, by omega, ⟨2 * n, by omega⟩⟩ := by
      have h1 := congrArg PairsPlus.fst heq_ψ
      have h2 := congrArg PairsPlus.snd heq_ψ
      simp only [psiPlus_fst, psiPlus_snd] at h1 h2
      ext <;> simp only [psiPlus_fst, psiPlus_snd] <;> dsimp [w, z₀] at h1 h2 ⊢ <;> omega
    have hw_eq := (isIsolatedFixedPt_iff.mp (thm_fixed_points_plus hn)).2 w hw_pre
    have hz'_z₀ : z' = z₀ := by
      ext
      · exact congrArg PairsPlus.fst hw_eq
      · exact congrArg PairsPlus.snd hw_eq
    rw [← hz'_eq, hz'_z₀, hz₀_val]

/-! ### Fibonacci companion bases `F_{4n-1}` and `F_{4n}` (`thm:companion-fib`) -/

private theorem fib_mul_pred_sq_sum (n : ℕ) :
    (Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1)) ^ 2 +
        (Nat.fib (2 * n) * Nat.fib (2 * n - 1)) ^ 2 =
      Nat.fib (4 * n + 1) * Nat.fib (2 * n - 1) ^ 2 := by
  have hluc := fib_lucas (2 * n)
  rw [show 2 * (2 * n) + 1 = 4 * n + 1 by omega] at hluc
  calc
    (Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1)) ^ 2 +
        (Nat.fib (2 * n) * Nat.fib (2 * n - 1)) ^ 2
      = (Nat.fib (2 * n + 1) ^ 2 + Nat.fib (2 * n) ^ 2) * Nat.fib (2 * n - 1) ^ 2 := by ring
    _ = Nat.fib (4 * n + 1) * Nat.fib (2 * n - 1) ^ 2 := by rw [hluc]

private theorem fib_four_mul_add_one_mul_pred (n : ℕ) :
    Nat.fib (4 * n + 1) * Nat.fib (2 * n - 1) =
      Nat.fib (2 * n + 1) * Nat.fib (4 * n - 1) + Nat.fib (2 * n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hv := fib_vajda (2 * n - 1) 2 (2 * n)
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    rw [show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 2 * n = 4 * n - 1 by omega,
      show 2 * n + 1 + 2 * n = 4 * n + 1 by omega, hodd.neg_one_pow,
      show Nat.fib 2 = 1 from rfl] at hv
    zify
    linear_combination -hv

private theorem fib_four_mul_add_one_mul_pred' {n : ℕ} (hn : 1 ≤ n) :
    Nat.fib (4 * n + 1) * Nat.fib (2 * n - 1) =
      Nat.fib (2 * n) * Nat.fib (4 * n) + Nat.fib (2 * n + 1) := by
  have hv := fib_vajda (2 * n - 1) 1 (2 * n + 1)
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  have h4n : 2 * n - 1 + (2 * n + 1) = 4 * n := by omega
  rw [h4n, show 2 * n - 1 + 1 = 2 * n by omega,
    show 2 * n + (2 * n + 1) = 4 * n + 1 by omega, hodd.neg_one_pow,
    Nat.fib_one] at hv
  zify
  linear_combination -hv

/-- First algebraic two-digit identity in `thm:companion-fib`. -/
theorem companion_fib_sq_eq_a (n : ℕ) :
    (Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1)) ^ 2 +
        (Nat.fib (2 * n) * Nat.fib (2 * n - 1)) ^ 2 =
      (Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1)) * Nat.fib (4 * n - 1) +
        Nat.fib (2 * n) * Nat.fib (2 * n - 1) := by
  rw [fib_mul_pred_sq_sum n, sq, ← mul_assoc, fib_four_mul_add_one_mul_pred n]
  ring

/-- Second algebraic two-digit identity in `thm:companion-fib`. -/
theorem companion_fib_sq_eq_b {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (2 * n) * Nat.fib (2 * n - 1)) ^ 2 +
        (Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1)) ^ 2 =
      (Nat.fib (2 * n) * Nat.fib (2 * n - 1)) * Nat.fib (4 * n) +
        Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1) := by
  rw [add_comm, fib_mul_pred_sq_sum n, sq, ← mul_assoc, fib_four_mul_add_one_mul_pred' hn]
  ring

private theorem lt_of_sq_add_sq_eq_mul_add {x y b : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (heq : x ^ 2 + y ^ 2 = x * b + y) : y < b := by
  by_contra hle
  have hb : b ≤ y := Nat.not_lt.mp hle
  have h1 : (x + 1) * b ≤ y * y := Nat.mul_le_mul (by omega) hb
  have h2 : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx
  nlinarith

private theorem fib_succ_mul_pred_lt_fib_four_sub {n : ℕ} (hn : 2 ≤ n) :
    Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1) < Nat.fib (4 * n - 1) := by
  have hadd := Nat.fib_add (2 * n - 2) (2 * n)
  rw [show 2 * n - 2 + 2 * n + 1 = 4 * n - 1 by omega,
    show 2 * n - 2 + 1 = 2 * n - 1 by omega, mul_comm (Nat.fib (2 * n - 1))] at hadd
  have hpos : 0 < Nat.fib (2 * n - 2) * Nat.fib (2 * n) :=
    Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))
  omega

/-- Part `(a)` of `thm:companion-fib` (`main.tex:545`): for `2 ≤ n`,
`F_{2n+1}F_{2n-1}.F_{2n}F_{2n-1}|_{F_{4n-1}}` is a fixed point of
`sumSqDigits (Nat.fib (4 * n - 1))`. -/
theorem companion_fib_a {n : ℕ} (hn : 2 ≤ n) :
    Function.IsFixedPt (sumSqDigits (Nat.fib (4 * n - 1)))
      (Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1) * Nat.fib (4 * n - 1) +
        Nat.fib (2 * n) * Nat.fib (2 * n - 1)) := by
  have hb : 2 ≤ Nat.fib (4 * n - 1) :=
    le_trans (by decide : 2 ≤ Nat.fib 7) (Nat.fib_mono (by omega))
  have hy : Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1) < Nat.fib (4 * n - 1) :=
    fib_succ_mul_pred_lt_fib_four_sub hn
  have hlt : Nat.fib (2 * n) < Nat.fib (2 * n + 1) :=
    fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
  have hx : Nat.fib (2 * n) * Nat.fib (2 * n - 1) < Nat.fib (4 * n - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_lt hlt)) hy
  change sumSqDigits (Nat.fib (4 * n - 1)) _ = _
  rw [sumSqDigits_two_digits hb hy hx, companion_fib_sq_eq_a n]

/-- Part `(b)` of `thm:companion-fib` (`main.tex:547`): for `1 ≤ n`,
`F_{2n}F_{2n-1}.F_{2n+1}F_{2n-1}|_{F_{4n}}` is a fixed point of `sumSqDigits (Nat.fib (4 * n))`. -/
theorem companion_fib_b {n : ℕ} (hn : 1 ≤ n) :
    Function.IsFixedPt (sumSqDigits (Nat.fib (4 * n)))
      (Nat.fib (2 * n) * Nat.fib (2 * n - 1) * Nat.fib (4 * n) +
        Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1)) := by
  have hb : 2 ≤ Nat.fib (4 * n) :=
    le_trans (by decide : 2 ≤ Nat.fib 4) (Nat.fib_mono (by omega))
  have hlt : Nat.fib (2 * n) < Nat.fib (2 * n + 1) :=
    fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
  have hpred : 1 ≤ Nat.fib (2 * n - 1) := Nat.fib_pos.mpr (by omega)
  have hx_pos : 1 ≤ Nat.fib (2 * n) * Nat.fib (2 * n - 1) :=
    Nat.mul_pos (Nat.fib_pos.mpr (by omega)) hpred
  have hxy : Nat.fib (2 * n) * Nat.fib (2 * n - 1) < Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1) :=
    Nat.mul_lt_mul_of_pos_right hlt hpred
  have hy : Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1) < Nat.fib (4 * n) :=
    lt_of_sq_add_sq_eq_mul_add hx_pos hxy (companion_fib_sq_eq_b hn)
  have hx : Nat.fib (2 * n) * Nat.fib (2 * n - 1) < Nat.fib (4 * n) := lt_trans hxy hy
  change sumSqDigits (Nat.fib (4 * n)) _ = _
  rw [sumSqDigits_two_digits hb hx hy, companion_fib_sq_eq_b hn]

/-- Companion base conclusion of `thm:companion-fib` (`main.tex:543`): `F_{4n-1}` and `F_{4n}` are
companion bases for every `2 ≤ n`. -/
theorem companion_fib {n : ℕ} (hn : 2 ≤ n) :
    IsCompanionBase (Nat.fib (4 * n - 1)) (Nat.fib (4 * n)) := by
  have hb1 : 2 ≤ Nat.fib (4 * n - 1) :=
    le_trans (by decide : 2 ≤ Nat.fib 7) (Nat.fib_mono (by omega))
  have hb2 : 2 ≤ Nat.fib (4 * n) :=
    le_trans (by decide : 2 ≤ Nat.fib 8) (Nat.fib_mono (by omega))
  have hlt_b : Nat.fib (4 * n - 1) < Nat.fib (4 * n) :=
    fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
  have hy : Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1) < Nat.fib (4 * n - 1) :=
    fib_succ_mul_pred_lt_fib_four_sub hn
  have hlt : Nat.fib (2 * n) < Nat.fib (2 * n + 1) :=
    fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
  have hx : Nat.fib (2 * n) * Nat.fib (2 * n - 1) < Nat.fib (4 * n - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_lt hlt)) hy
  have hx_pos : 0 < Nat.fib (2 * n) * Nat.fib (2 * n - 1) :=
    Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))
  have hsq_a : (Nat.fib (2 * n) * Nat.fib (2 * n - 1)) ^ 2 +
      (Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1)) ^ 2 =
      (Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1)) * Nat.fib (4 * n - 1) +
        Nat.fib (2 * n) * Nat.fib (2 * n - 1) := by
    rw [add_comm]; exact companion_fib_sq_eq_a n
  rw [isCompanionBase_iff_eq_sum_sq hb1 hb2]
  exact ⟨Nat.fib (2 * n) * Nat.fib (2 * n - 1), Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1),
    hx, hy, lt_trans hx hlt_b, lt_trans hy hlt_b, by positivity, hsq_a,
    companion_fib_sq_eq_b (by omega)⟩

/-! ### Odd bases and polynomial companion-base families -/

/-- Theorem `thm:companion-odd-base` (`main.tex:575`): for `2 ≤ n`, `n.n|_{2n-1}` is a fixed
point of `sumSqDigits (2 * n - 1)`, so every odd base `2n - 1 ≥ 3` is its own companion base. -/
theorem companion_odd_base {n : ℕ} (hn : 2 ≤ n) :
    Function.IsFixedPt (sumSqDigits (2 * n - 1)) (n * (2 * n - 1) + n) ∧
      IsCompanionBase (2 * n - 1) (2 * n - 1) := by
  have hb : 2 ≤ 2 * n - 1 := by omega
  have hnb : n < 2 * n - 1 := by omega
  have heq : n ^ 2 + n ^ 2 = n * (2 * n - 1) + n := by
    zify [show 1 ≤ 2 * n by omega]
    ring
  refine ⟨?_, ?_⟩
  · change sumSqDigits (2 * n - 1) (n * (2 * n - 1) + n) = n * (2 * n - 1) + n
    rw [sumSqDigits_two_digits hb hnb hnb, heq]
  · rw [isCompanionBase_iff_eq_sum_sq hb hb]
    exact ⟨n, n, hnb, hnb, hnb, hnb, by positivity, heq, heq⟩

/-- Theorem `thm:companion-n` (`main.tex:579`): for `1 ≤ n` and `0 ≤ k`, with `u = n + 1 + n * k`,
`nu.u|_b` is fixed in `b = n^2 + n + 1 + (n^2 + 1)k` and `u.nu|_{b'}` is fixed in
`b' = n^3 + n^2 + 1 + n(n^2 + 1)k`, so `b` and `b'` are companion bases. -/
theorem companion_n {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    let u := n + 1 + n * k
    let b := n ^ 2 + n + 1 + (n ^ 2 + 1) * k
    let b' := n ^ 3 + n ^ 2 + 1 + n * (n ^ 2 + 1) * k
    Function.IsFixedPt (sumSqDigits b) (n * u * b + u) ∧
      Function.IsFixedPt (sumSqDigits b') (u * b' + n * u) ∧
      IsCompanionBase b b' := by
  intro u b b'
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  have hn3 : n ^ 2 ≤ n ^ 3 := by
    calc n ^ 2 = n ^ 2 * 1 := by ring
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = n ^ 3 := by ring
  have hk_le : (n ^ 2 + 1) * k ≤ n * (n ^ 2 + 1) * k := by
    calc (n ^ 2 + 1) * k = 1 * ((n ^ 2 + 1) * k) := by ring
    _ ≤ n * ((n ^ 2 + 1) * k) := Nat.mul_le_mul_right _ hn
    _ = n * (n ^ 2 + 1) * k := by ring
  have hnk : n ^ 2 * k ≤ (n ^ 2 + 1) * k := Nat.mul_le_mul_right k (by omega)
  have hnu_eq : n * u = n ^ 2 + n + n ^ 2 * k := by dsimp [u]; ring
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hb' : 2 ≤ b' := by dsimp [b']; omega
  have hnu_b : n * u < b := by dsimp [b]; omega
  have hu_b : u < b := lt_of_le_of_lt (Nat.le_mul_of_pos_left u hn) hnu_b
  have hn_le : n ≤ n ^ 2 := by nlinarith
  have hnu_b' : n * u < b' := by dsimp [b']; rw [hnu_eq]; omega
  have hu_b' : u < b' := lt_of_le_of_lt (Nat.le_mul_of_pos_left u hn) hnu_b'
  have heq1 : (n * u) ^ 2 + u ^ 2 = n * u * b + u := by dsimp [u, b]; ring
  have heq2 : u ^ 2 + (n * u) ^ 2 = u * b' + n * u := by dsimp [u, b']; ring
  refine ⟨?_, ?_, ?_⟩
  · change sumSqDigits b (n * u * b + u) = n * u * b + u
    rw [sumSqDigits_two_digits hb hnu_b hu_b, heq1]
  · change sumSqDigits b' (u * b' + n * u) = u * b' + n * u
    rw [sumSqDigits_two_digits hb' hu_b' hnu_b', heq2]
  · rw [isCompanionBase_iff_eq_sum_sq hb hb']
    exact ⟨u, n * u, hu_b, hnu_b, hu_b', hnu_b', by dsimp [u]; positivity, by linarith, heq2⟩

/-- Minimal positive CRT residue `u₀ ∈ {1, ..., m * n - 1}` satisfying `n * u₀ ≡ 1 [MOD m]` and
`m * u₀ ≡ 1 [MOD n]` for coprime `1 < m < n` (`thm:companion-m-and-n`). -/
noncomputable def crtCompanionSeed {m n : ℕ} (_hm : 1 < m) (_hmn : m < n) (hcop : Nat.Coprime m n) :
    ℕ :=
  let _instM : NeZero m := ⟨by omega⟩
  let _instN : NeZero n := ⟨by omega⟩
  (Nat.chineseRemainder hcop
    ((ZMod.unitOfCoprime n hcop.symm)⁻¹ : ZMod m).val
    ((ZMod.unitOfCoprime m hcop)⁻¹ : ZMod n).val).1

private theorem crtCompanionSeed_props {m n : ℕ} (hm : 1 < m) (hmn : m < n)
    (hcop : Nat.Coprime m n) :
    let u₀ := crtCompanionSeed hm hmn hcop
    2 ≤ u₀ ∧ u₀ < m * n ∧ n ∣ ((m ^ 2 + n ^ 2) * u₀ - m) ∧ m ∣ ((m ^ 2 + n ^ 2) * u₀ - n) := by
  let _instM : NeZero m := ⟨by omega⟩
  let _instN : NeZero n := ⟨by omega⟩
  let a₀ := ((ZMod.unitOfCoprime n hcop.symm)⁻¹ : ZMod m).val
  let b₀ := ((ZMod.unitOfCoprime m hcop)⁻¹ : ZMod n).val
  let u₀ := crtCompanionSeed hm hmn hcop
  have hlt : u₀ < m * n :=
    Nat.chineseRemainder_lt_mul hcop a₀ b₀ (by omega) (by omega)
  have hmod_m : u₀ ≡ a₀ [MOD m] := (Nat.chineseRemainder hcop a₀ b₀).2.1
  have hmod_n : u₀ ≡ b₀ [MOD n] := (Nat.chineseRemainder hcop a₀ b₀).2.2
  have hz_m : (u₀ : ZMod m) = ((ZMod.unitOfCoprime n hcop.symm)⁻¹ : ZMod m) := by
    rw [(ZMod.natCast_eq_natCast_iff' u₀ a₀ m).mpr hmod_m]
    exact ZMod.natCast_zmod_val _
  have hz_n : (u₀ : ZMod n) = ((ZMod.unitOfCoprime m hcop)⁻¹ : ZMod n) := by
    rw [(ZMod.natCast_eq_natCast_iff' u₀ b₀ n).mpr hmod_n]
    exact ZMod.natCast_zmod_val _
  have hmul_m : ((n * u₀ : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    push_cast
    rw [hz_m]
    exact ZMod.coe_unitOfCoprime n hcop.symm ▸ Units.mul_inv _
  have hmul_n : ((m * u₀ : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    push_cast
    rw [hz_n]
    exact ZMod.coe_unitOfCoprime m hcop ▸ Units.mul_inv _
  have hcong_m : n * u₀ ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff' (n * u₀) 1 m).mp hmul_m
  have hcong_n : m * u₀ ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff' (m * u₀) 1 n).mp hmul_n
  have hu₀_ne0 : u₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcong_m
    have hd : m ∣ 1 := Nat.modEq_zero_iff_dvd.mp hcong_m.symm
    have := Nat.le_of_dvd one_pos hd
    omega
  have hu₀_ne1 : u₀ ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hcong_n
    have hmod_eq : m % n = 1 % n := hcong_n
    rw [Nat.mod_eq_of_lt hmn, Nat.mod_eq_of_lt (by omega : 1 < n)] at hmod_eq
    omega
  have hdvd_n : n ∣ (m * u₀ - 1) := by
    have h1 : 1 ≤ m * u₀ := Nat.mul_pos (by omega) (by omega)
    exact (Nat.modEq_iff_dvd' h1).mp hcong_n.symm
  have hdvd_m : m ∣ (n * u₀ - 1) := by
    have h1 : 1 ≤ n * u₀ := Nat.mul_pos (by omega) (by omega)
    exact (Nat.modEq_iff_dvd' h1).mp hcong_m.symm
  have hdvd1 : n ∣ ((m ^ 2 + n ^ 2) * u₀ - m) := by
    have h1 : 1 ≤ m * u₀ := Nat.mul_pos (by omega) (by omega)
    have hrew : (m ^ 2 + n ^ 2) * u₀ - m = m * (m * u₀ - 1) + n * (n * u₀) := by
      zify [h1, show m ≤ (m ^ 2 + n ^ 2) * u₀ by nlinarith]
      ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right hdvd_n m) (dvd_mul_right n _)
  have hdvd2 : m ∣ ((m ^ 2 + n ^ 2) * u₀ - n) := by
    have h1 : 1 ≤ n * u₀ := Nat.mul_pos (by omega) (by omega)
    have hrew : (m ^ 2 + n ^ 2) * u₀ - n = n * (n * u₀ - 1) + m * (m * u₀) := by
      zify [h1, show n ≤ (m ^ 2 + n ^ 2) * u₀ by nlinarith]
      ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right hdvd_m n) (dvd_mul_right m _)
  exact ⟨by omega, hlt, hdvd1, hdvd2⟩

/-- Theorem `thm:companion-m-and-n` (`main.tex:610`): for coprime `1 < m < n` and `0 ≤ k`, with
`u₀ = crtCompanionSeed hm hmn hcop`, `u = u₀ + m * n * k`,
`b = ((m^2 + n^2) * u₀ - m) / n + m * (m^2 + n^2) * k`, and
`b' = ((m^2 + n^2) * u₀ - n) / m + n * (m^2 + n^2) * k`, `nu.mu|_b` is fixed in `b`, `mu.nu|_{b'}`
is fixed in `b'`, and `IsCompanionBase b b'`. -/
theorem companion_m_and_n {m n : ℕ} (hm : 1 < m) (hmn : m < n) (hcop : Nat.Coprime m n) (k : ℕ) :
    let u₀ := crtCompanionSeed hm hmn hcop
    let u := u₀ + m * n * k
    let b := ((m ^ 2 + n ^ 2) * u₀ - m) / n + m * (m ^ 2 + n ^ 2) * k
    let b' := ((m ^ 2 + n ^ 2) * u₀ - n) / m + n * (m ^ 2 + n ^ 2) * k
    Function.IsFixedPt (sumSqDigits b) (n * u * b + m * u) ∧
      Function.IsFixedPt (sumSqDigits b') (m * u * b' + n * u) ∧
      IsCompanionBase b b' := by
  intro u₀ u b b'
  obtain ⟨hu₀_ge2, _, hdvd1, hdvd2⟩ := crtCompanionSeed_props hm hmn hcop
  have hnb : n * b + m = (m ^ 2 + n ^ 2) * u := by
    dsimp [b, u]
    have hmul : n * (((m ^ 2 + n ^ 2) * u₀ - m) / n) = (m ^ 2 + n ^ 2) * u₀ - m :=
      Nat.mul_div_cancel' hdvd1
    have hge : m ≤ (m ^ 2 + n ^ 2) * u₀ := by nlinarith
    zify [hge] at hmul ⊢
    linear_combination hmul
  have hmb' : m * b' + n = (m ^ 2 + n ^ 2) * u := by
    dsimp [b', u]
    have hmul : m * (((m ^ 2 + n ^ 2) * u₀ - n) / m) = (m ^ 2 + n ^ 2) * u₀ - n :=
      Nat.mul_div_cancel' hdvd2
    have hge : n ≤ (m ^ 2 + n ^ 2) * u₀ := by nlinarith
    zify [hge] at hmul ⊢
    linear_combination hmul
  have hu_ge2 : 2 ≤ u := by dsimp [u]; omega
  have hnu_b : n * u < b := by
    have hlt_mul : n * (n * u) < n * b := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hmu_b : m * u < b := lt_trans (Nat.mul_lt_mul_of_pos_right hmn (by omega)) hnu_b
  have hnu_b' : n * u < b' := by
    have hlt_mul : m * (n * u) < m * b' := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hmu_b' : m * u < b' := lt_trans (Nat.mul_lt_mul_of_pos_right hmn (by omega)) hnu_b'
  have hb : 2 ≤ b := by nlinarith
  have hb' : 2 ≤ b' := by nlinarith
  have heq1 : (n * u) ^ 2 + (m * u) ^ 2 = n * u * b + m * u := by
    calc
      (n * u) ^ 2 + (m * u) ^ 2 = (m ^ 2 + n ^ 2) * u * u := by ring
      _ = (n * b + m) * u := by rw [← hnb]
      _ = n * u * b + m * u := by ring
  have heq2 : (m * u) ^ 2 + (n * u) ^ 2 = m * u * b' + n * u := by
    calc
      (m * u) ^ 2 + (n * u) ^ 2 = (m ^ 2 + n ^ 2) * u * u := by ring
      _ = (m * b' + n) * u := by rw [← hmb']
      _ = m * u * b' + n * u := by ring
  refine ⟨?_, ?_, ?_⟩
  · change sumSqDigits b (n * u * b + m * u) = n * u * b + m * u
    rw [sumSqDigits_two_digits hb hnu_b hmu_b, heq1]
  · change sumSqDigits b' (m * u * b' + n * u) = m * u * b' + n * u
    rw [sumSqDigits_two_digits hb' hmu_b' hnu_b', heq2]
  · rw [isCompanionBase_iff_eq_sum_sq hb hb']
    exact ⟨m * u, n * u, hmu_b, hnu_b, hmu_b', hnu_b', by positivity, by linarith, heq2⟩

/-- Corollary `cor:companion-consecutive` (`main.tex:646`): for `1 ≤ n` and `0 ≤ k`, with
`u = 2n + 1 + n(n + 1)k`, `b = 4n^2 + 2n + 1 + n(2n^2 + 2n + 1)k`, and
`b' = 4n^2 + 6n + 3 + (n + 1)(2n^2 + 2n + 1)k`, `(n + 1)u.nu|_b` is fixed in `b`,
`nu.(n + 1)u|_{b'}` is fixed in `b'`, and `IsCompanionBase b b'`. -/
theorem companion_consecutive {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    let u := 2 * n + 1 + n * (n + 1) * k
    let b := 4 * n ^ 2 + 2 * n + 1 + n * (2 * n ^ 2 + 2 * n + 1) * k
    let b' := 4 * n ^ 2 + 6 * n + 3 + (n + 1) * (2 * n ^ 2 + 2 * n + 1) * k
    Function.IsFixedPt (sumSqDigits b) ((n + 1) * u * b + n * u) ∧
      Function.IsFixedPt (sumSqDigits b') (n * u * b' + (n + 1) * u) ∧
      IsCompanionBase b b' := by
  intro u b b'
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  have hn3 : n ^ 2 ≤ n ^ 3 := by
    calc n ^ 2 = n ^ 2 * 1 := by ring
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = n ^ 3 := by ring
  have hk_le : (n ^ 3 + 2 * n ^ 2 + n) * k ≤ (2 * n ^ 3 + 2 * n ^ 2 + n) * k :=
    Nat.mul_le_mul_right k (by omega)
  have hk_le' : (2 * n ^ 3 + 2 * n ^ 2 + n) * k ≤ (2 * n ^ 3 + 4 * n ^ 2 + 3 * n + 1) * k :=
    Nat.mul_le_mul_right k (by omega)
  have h1u_eq : (n + 1) * u = 2 * n ^ 2 + 3 * n + 1 + (n ^ 3 + 2 * n ^ 2 + n) * k := by
    dsimp [u]; ring
  have hb_eq : b = 4 * n ^ 2 + 2 * n + 1 + (2 * n ^ 3 + 2 * n ^ 2 + n) * k := by
    dsimp [b]; ring
  have hb'_eq : b' = 4 * n ^ 2 + 6 * n + 3 + (2 * n ^ 3 + 4 * n ^ 2 + 3 * n + 1) * k := by
    dsimp [b']; ring
  have hb : 2 ≤ b := by omega
  have hb' : 2 ≤ b' := by omega
  have hn_le : n ≤ n ^ 2 := by nlinarith
  have h1u_b : (n + 1) * u < b := by
    calc (n + 1) * u = 2 * n ^ 2 + 3 * n + 1 + (n ^ 3 + 2 * n ^ 2 + n) * k := h1u_eq
    _ < 4 * n ^ 2 + 2 * n + 1 + (2 * n ^ 3 + 2 * n ^ 2 + n) * k :=
        add_lt_add_of_lt_of_le (by omega) hk_le
    _ = b := hb_eq.symm
  have hnu_b : n * u < b :=
    lt_trans (Nat.mul_lt_mul_of_pos_right (by omega) (by dsimp [u]; omega)) h1u_b
  have hbb' : b ≤ b' := by omega
  have h1u_b' : (n + 1) * u < b' := lt_of_lt_of_le h1u_b hbb'
  have hnu_b' : n * u < b' := lt_of_lt_of_le hnu_b hbb'
  have heq1 : ((n + 1) * u) ^ 2 + (n * u) ^ 2 = (n + 1) * u * b + n * u := by
    dsimp [u, b]; ring
  have heq2 : (n * u) ^ 2 + ((n + 1) * u) ^ 2 = n * u * b' + (n + 1) * u := by
    dsimp [u, b']; ring
  refine ⟨?_, ?_, ?_⟩
  · change sumSqDigits b ((n + 1) * u * b + n * u) = (n + 1) * u * b + n * u
    rw [sumSqDigits_two_digits hb h1u_b hnu_b, heq1]
  · change sumSqDigits b' (n * u * b' + (n + 1) * u) = n * u * b' + (n + 1) * u
    rw [sumSqDigits_two_digits hb' hnu_b' h1u_b', heq2]
  · rw [isCompanionBase_iff_eq_sum_sq hb hb']
    exact ⟨n * u, (n + 1) * u, hnu_b, h1u_b, hnu_b', h1u_b',
      by dsimp [u]; positivity, by linarith, heq2⟩

/-! ### Arithmetic sequences of Fibonacci companion bases (`thm:companion-arith-fib`) -/

private theorem companion_arith_fib_sq_eq_a (n k : ℕ) :
    let u := Nat.fib (2 * n - 1) + Nat.fib (2 * n) * Nat.fib (2 * n + 1) * k
    let b := Nat.fib (4 * n - 1) + Nat.fib (2 * n) * Nat.fib (4 * n + 1) * k
    (Nat.fib (2 * n + 1) * u) ^ 2 + (Nat.fib (2 * n) * u) ^ 2 =
      Nat.fib (2 * n + 1) * u * b + Nat.fib (2 * n) * u := by
  intro u b
  have hluc := fib_lucas (2 * n)
  rw [show 2 * (2 * n) + 1 = 4 * n + 1 by omega] at hluc
  have hv := fib_four_mul_add_one_mul_pred n
  calc
    (Nat.fib (2 * n + 1) * u) ^ 2 + (Nat.fib (2 * n) * u) ^ 2
      = (Nat.fib (2 * n + 1) ^ 2 + Nat.fib (2 * n) ^ 2) * u * u := by ring
    _ = (Nat.fib (4 * n + 1) * Nat.fib (2 * n - 1) +
          Nat.fib (2 * n) * Nat.fib (2 * n + 1) * Nat.fib (4 * n + 1) * k) * u := by
        rw [hluc]; dsimp [u]; ring
    _ = ((Nat.fib (2 * n + 1) * Nat.fib (4 * n - 1) + Nat.fib (2 * n)) +
          Nat.fib (2 * n) * Nat.fib (2 * n + 1) * Nat.fib (4 * n + 1) * k) * u := by
        rw [hv]
    _ = Nat.fib (2 * n + 1) * u * b + Nat.fib (2 * n) * u := by dsimp [b]; ring

private theorem companion_arith_fib_sq_eq_b {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    let u := Nat.fib (2 * n - 1) + Nat.fib (2 * n) * Nat.fib (2 * n + 1) * k
    let b' := Nat.fib (4 * n) + Nat.fib (2 * n + 1) * Nat.fib (4 * n + 1) * k
    (Nat.fib (2 * n) * u) ^ 2 + (Nat.fib (2 * n + 1) * u) ^ 2 =
      Nat.fib (2 * n) * u * b' + Nat.fib (2 * n + 1) * u := by
  intro u b'
  have hluc := fib_lucas (2 * n)
  rw [show 2 * (2 * n) + 1 = 4 * n + 1 by omega] at hluc
  have hv := fib_four_mul_add_one_mul_pred' hn
  calc
    (Nat.fib (2 * n) * u) ^ 2 + (Nat.fib (2 * n + 1) * u) ^ 2
      = (Nat.fib (2 * n + 1) ^ 2 + Nat.fib (2 * n) ^ 2) * u * u := by ring
    _ = (Nat.fib (4 * n + 1) * Nat.fib (2 * n - 1) +
          Nat.fib (2 * n) * Nat.fib (2 * n + 1) * Nat.fib (4 * n + 1) * k) * u := by
        rw [hluc]; dsimp [u]; ring
    _ = ((Nat.fib (2 * n) * Nat.fib (4 * n) + Nat.fib (2 * n + 1)) +
          Nat.fib (2 * n) * Nat.fib (2 * n + 1) * Nat.fib (4 * n + 1) * k) * u := by
        rw [hv]
    _ = Nat.fib (2 * n) * u * b' + Nat.fib (2 * n + 1) * u := by dsimp [b']; ring

/-- Second fixed-point part of `thm:companion-arith-fib` (`main.tex:660`): holds for all `1 ≤ n`
and `0 ≤ k`. -/
theorem companion_arith_fib_b {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    let u := Nat.fib (2 * n - 1) + Nat.fib (2 * n) * Nat.fib (2 * n + 1) * k
    let b' := Nat.fib (4 * n) + Nat.fib (2 * n + 1) * Nat.fib (4 * n + 1) * k
    Function.IsFixedPt (sumSqDigits b') (Nat.fib (2 * n) * u * b' + Nat.fib (2 * n + 1) * u) := by
  intro u b'
  have hb' : 2 ≤ b' := by
    have h4 : 2 ≤ Nat.fib (4 * n) :=
      le_trans (by decide : 2 ≤ Nat.fib 4) (Nat.fib_mono (by omega))
    dsimp [b']; omega
  have hlt : Nat.fib (2 * n) < Nat.fib (2 * n + 1) :=
    fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
  have hu_pos : 1 ≤ u := by
    have hp : 1 ≤ Nat.fib (2 * n - 1) := Nat.fib_pos.mpr (by omega)
    dsimp [u]; omega
  have hx_pos : 1 ≤ Nat.fib (2 * n) * u := Nat.mul_pos (Nat.fib_pos.mpr (by omega)) hu_pos
  have hxy : Nat.fib (2 * n) * u < Nat.fib (2 * n + 1) * u :=
    Nat.mul_lt_mul_of_pos_right hlt hu_pos
  have hy : Nat.fib (2 * n + 1) * u < b' :=
    lt_of_sq_add_sq_eq_mul_add hx_pos hxy (companion_arith_fib_sq_eq_b hn k)
  have hx : Nat.fib (2 * n) * u < b' := lt_trans hxy hy
  change sumSqDigits b' _ = _
  rw [sumSqDigits_two_digits hb' hx hy, companion_arith_fib_sq_eq_b hn k]

/-- Full companion-base theorem `thm:companion-arith-fib` (`main.tex:660`): for `1 ≤ n`, `0 ≤ k`,
and `(n, k) ≠ (1, 0)`, `F_{2n+1}u.F_{2n}u|_b` is fixed in `b`, `F_{2n}u.F_{2n+1}u|_{b'}` is fixed
in `b'`, and `IsCompanionBase b b'`. -/
theorem companion_arith_fib {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hnk : ¬(n = 1 ∧ k = 0)) :
    let u := Nat.fib (2 * n - 1) + Nat.fib (2 * n) * Nat.fib (2 * n + 1) * k
    let b := Nat.fib (4 * n - 1) + Nat.fib (2 * n) * Nat.fib (4 * n + 1) * k
    let b' := Nat.fib (4 * n) + Nat.fib (2 * n + 1) * Nat.fib (4 * n + 1) * k
    Function.IsFixedPt (sumSqDigits b) (Nat.fib (2 * n + 1) * u * b + Nat.fib (2 * n) * u) ∧
      Function.IsFixedPt (sumSqDigits b') (Nat.fib (2 * n) * u * b' + Nat.fib (2 * n + 1) * u) ∧
      IsCompanionBase b b' := by
  intro u b b'
  have hlt : Nat.fib (2 * n) < Nat.fib (2 * n + 1) :=
    fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
  have hy_b : Nat.fib (2 * n + 1) * u < b := by
    rcases eq_or_ne n 1 with rfl | hn2
    · have hk1 : 1 ≤ k := by omega
      dsimp [u, b]
      norm_num [Nat.fib_one, Nat.fib_two, show Nat.fib 3 = 2 from rfl,
        show Nat.fib 5 = 5 from rfl]
      omega
    · have h0 : Nat.fib (2 * n + 1) * Nat.fib (2 * n - 1) < Nat.fib (4 * n - 1) :=
        fib_succ_mul_pred_lt_fib_four_sub (by omega)
      have hluc := fib_lucas (2 * n)
      rw [show 2 * (2 * n) + 1 = 4 * n + 1 by omega] at hluc
      have hsq : Nat.fib (2 * n + 1) ^ 2 ≤ Nat.fib (4 * n + 1) := by omega
      have hk : Nat.fib (2 * n + 1) * (Nat.fib (2 * n) * Nat.fib (2 * n + 1) * k) ≤
          Nat.fib (2 * n) * Nat.fib (4 * n + 1) * k := by
        calc
          Nat.fib (2 * n + 1) * (Nat.fib (2 * n) * Nat.fib (2 * n + 1) * k)
            = Nat.fib (2 * n) * Nat.fib (2 * n + 1) ^ 2 * k := by ring
          _ ≤ Nat.fib (2 * n) * Nat.fib (4 * n + 1) * k := by gcongr
      dsimp [u, b]
      rw [mul_add]
      exact add_lt_add_of_lt_of_le h0 hk
  have hx_b : Nat.fib (2 * n) * u < b := by
    have hu_pos : 1 ≤ u := by
      have hp : 1 ≤ Nat.fib (2 * n - 1) := Nat.fib_pos.mpr (by omega)
      dsimp [u]; omega
    exact lt_trans (Nat.mul_lt_mul_of_pos_right hlt hu_pos) hy_b
  have hb : 2 ≤ b := by
    have hp : 1 ≤ Nat.fib (2 * n + 1) * u :=
      Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (by
        have hp' : 1 ≤ Nat.fib (2 * n - 1) := Nat.fib_pos.mpr (by omega)
        dsimp [u]; omega)
    omega
  have hb' : 2 ≤ b' := by
    have h4 : 2 ≤ Nat.fib (4 * n) :=
      le_trans (by decide : 2 ≤ Nat.fib 4) (Nat.fib_mono (by omega))
    dsimp [b']; omega
  have hy_b' : Nat.fib (2 * n + 1) * u < b' := by
    have hu_pos : 1 ≤ u := by
      have hp : 1 ≤ Nat.fib (2 * n - 1) := Nat.fib_pos.mpr (by omega)
      dsimp [u]; omega
    have hx_pos : 1 ≤ Nat.fib (2 * n) * u := Nat.mul_pos (Nat.fib_pos.mpr (by omega)) hu_pos
    have hxy : Nat.fib (2 * n) * u < Nat.fib (2 * n + 1) * u :=
      Nat.mul_lt_mul_of_pos_right hlt hu_pos
    exact lt_of_sq_add_sq_eq_mul_add hx_pos hxy (companion_arith_fib_sq_eq_b hn k)
  have hx_b' : Nat.fib (2 * n) * u < b' := by
    have hu_pos : 1 ≤ u := by
      have hp : 1 ≤ Nat.fib (2 * n - 1) := Nat.fib_pos.mpr (by omega)
      dsimp [u]; omega
    exact lt_trans (Nat.mul_lt_mul_of_pos_right hlt hu_pos) hy_b'
  have hsq_a := companion_arith_fib_sq_eq_a n k
  have hsq_b := companion_arith_fib_sq_eq_b hn k
  refine ⟨?_, companion_arith_fib_b hn k, ?_⟩
  · change sumSqDigits b _ = _
    rw [sumSqDigits_two_digits hb hy_b hx_b]
    exact hsq_a
  · rw [isCompanionBase_iff_eq_sum_sq hb hb']
    have hu_pos : 1 ≤ u := by
      have hp : 1 ≤ Nat.fib (2 * n - 1) := Nat.fib_pos.mpr (by omega)
      dsimp [u]; omega
    refine ⟨Nat.fib (2 * n) * u, Nat.fib (2 * n + 1) * u, hx_b, hy_b, hx_b', hy_b', ?_,
      by dsimp only at hsq_a; rw [add_comm]; exact hsq_a, hsq_b⟩
    have hx_pos : 1 ≤ Nat.fib (2 * n) * u := Nat.mul_pos (Nat.fib_pos.mpr (by omega)) hu_pos
    positivity

/-! ### Triangular-number companion bases (`thm:companion-triangular`, repaired) -/

/-- Theorem `thm:companion-triangular` (`main.tex:675`, repaired): for `2 ≤ n`,
`T_n.T_{n+1}|_b` is a fixed point of `sumSqDigits b` in base `b = n^2 + 3n + 3`,
`T_{n+1}.T_n|_{b'}` is a fixed point of `sumSqDigits b'` in base `b' = n^2 + n + 1`, and
`IsCompanionBase (n^2 + 3n + 3) (n^2 + n + 1)` (the source statement swaps `b` and `b'`). -/
theorem companion_triangular {n : ℕ} (hn : 2 ≤ n) :
    let b := n ^ 2 + 3 * n + 3
    let b' := n ^ 2 + n + 1
    Function.IsFixedPt (sumSqDigits b) (triangular n * b + triangular (n + 1)) ∧
      Function.IsFixedPt (sumSqDigits b') (triangular (n + 1) * b' + triangular n) ∧
      IsCompanionBase b b' := by
  intro b b'
  have ht0 : 2 * triangular n = n * (n + 1) := two_mul_triangular n
  have ht1 : 2 * triangular (n + 1) = (n + 1) * (n + 2) := two_mul_triangular (n + 1)
  have hb' : 2 ≤ b' := by dsimp [b']; nlinarith
  have hb : 2 ≤ b := by dsimp [b]; nlinarith
  have hlt_t : triangular n < triangular (n + 1) := by nlinarith
  have ht1_b' : triangular (n + 1) < b' := by dsimp [b']; nlinarith
  have ht0_b' : triangular n < b' := lt_trans hlt_t ht1_b'
  have hbb' : b' < b := by dsimp [b, b']; omega
  have heq1 :
      triangular n ^ 2 + triangular (n + 1) ^ 2 = triangular n * b + triangular (n + 1) := by
    have h4 : 4 * (triangular n ^ 2 + triangular (n + 1) ^ 2) =
        4 * (triangular n * b + triangular (n + 1)) := by
      calc
        4 * (triangular n ^ 2 + triangular (n + 1) ^ 2)
          = (2 * triangular n) ^ 2 + (2 * triangular (n + 1)) ^ 2 := by ring
        _ = (n * (n + 1)) ^ 2 + ((n + 1) * (n + 2)) ^ 2 := by rw [ht0, ht1]
        _ = 2 * (n * (n + 1)) * (n ^ 2 + 3 * n + 3) + 2 * ((n + 1) * (n + 2)) := by ring
        _ = 2 * (2 * triangular n) * b + 2 * (2 * triangular (n + 1)) := by rw [← ht0, ← ht1]
        _ = 4 * (triangular n * b + triangular (n + 1)) := by ring
    omega
  have heq2 : triangular (n + 1) ^ 2 + triangular n ^ 2 =
      triangular (n + 1) * b' + triangular n := by
    have h4 : 4 * (triangular (n + 1) ^ 2 + triangular n ^ 2) =
        4 * (triangular (n + 1) * b' + triangular n) := by
      calc
        4 * (triangular (n + 1) ^ 2 + triangular n ^ 2)
          = (2 * triangular (n + 1)) ^ 2 + (2 * triangular n) ^ 2 := by ring
        _ = ((n + 1) * (n + 2)) ^ 2 + (n * (n + 1)) ^ 2 := by rw [ht0, ht1]
        _ = 2 * ((n + 1) * (n + 2)) * (n ^ 2 + n + 1) + 2 * (n * (n + 1)) := by ring
        _ = 2 * (2 * triangular (n + 1)) * b' + 2 * (2 * triangular n) := by rw [← ht0, ← ht1]
        _ = 4 * (triangular (n + 1) * b' + triangular n) := by ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · change sumSqDigits b (triangular n * b + triangular (n + 1)) =
      triangular n * b + triangular (n + 1)
    rw [sumSqDigits_two_digits hb (lt_trans ht0_b' hbb') (lt_trans ht1_b' hbb'), heq1]
  · change sumSqDigits b' (triangular (n + 1) * b' + triangular n) =
      triangular (n + 1) * b' + triangular n
    rw [sumSqDigits_two_digits hb' ht1_b' ht0_b', heq2]
  · rw [isCompanionBase_iff_eq_sum_sq hb hb']
    have ht1_pos : 0 < triangular (n + 1) := by nlinarith
    exact ⟨triangular (n + 1), triangular n, lt_trans ht1_b' hbb', lt_trans ht0_b' hbb',
      ht1_b', ht0_b', by positivity, by linarith, heq2⟩

end

end Papers.arxiv_2310_04439
