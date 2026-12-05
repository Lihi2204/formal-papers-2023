module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "Rank and Select on Degenerate Strings", arXiv:2310.19702,
   https://arxiv.org/abs/2310.19702. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19702.BitPackedRead
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jacobson Succinct Bitvector Parameters and Two-Level `rank` Specification

This module defines the succinct block/superblock parameters (`bvL`, `bvB`, `bvD`, `bvS`,
`bvKBlk`, `bvKPop`, `bvS1`, `bvT1`, `bvS2`, `bvKRel`, `bvKPtr2`), worst-case packed-array
capacities, and Jacobson (1989) two-level + Four-Russians `rank` lookup specification
(`bvSupEntry`, `bvBlkEntry`, `chunkPopcount`, `bvRank1_formula`) used by `𝒱` (`main.tex:109`).
-/

public section

namespace Papers.arxiv_2310_19702

open Finset

/-! ## Succinct Bitvector Parameters -/

/-- Bit width `L = ⌊log₂ ℓ⌋ + 1` satisfying `ℓ < 2 ^ L`. -/
@[expose] def bvL (ℓ : ℕ) : ℕ := Nat.log 2 ℓ + 1

/-- Small block size `b = max 1 (⌊log₂ ℓ⌋ / 2)`. -/
@[expose] def bvB (ℓ : ℕ) : ℕ := max 1 (Nat.log 2 ℓ / 2)

/-- Doubly logarithmic bit width `d = ⌊log₂ L⌋ + 1` satisfying `L < 2 ^ d`. -/
@[expose] def bvD (ℓ : ℕ) : ℕ := Nat.log 2 (bvL ℓ) + 1

/-- Superblock size `s = b * (2 * L)`. -/
@[expose] def bvS (ℓ : ℕ) : ℕ := bvB ℓ * (2 * bvL ℓ)

/-- Bit width of in-superblock rank entries (`≤ L`). -/
@[expose] def bvKBlk (ℓ : ℕ) : ℕ := min (Nat.log 2 (bvS ℓ) + 1) (bvL ℓ)

/-- Bit width of Four-Russians popcount/select entries (`≤ d ≤ L`). -/
@[expose] def bvKPop (ℓ : ℕ) : ℕ := Nat.log 2 (bvB ℓ) + 1

/-- Level-1 select sampling rate `S₁ = L²`. -/
@[expose] def bvS1 (ℓ : ℕ) : ℕ := bvL ℓ * bvL ℓ

/-- Level-1 sparse span threshold `T₁ = L⁴`. -/
@[expose] def bvT1 (ℓ : ℕ) : ℕ := bvL ℓ ^ 4

/-- Level-2 select sampling rate `S₂ = d²`. -/
@[expose] def bvS2 (ℓ : ℕ) : ℕ := bvD ℓ * bvD ℓ

/-- Bit width of Level-2 relative offsets (`min (4d) L ≤ L`). -/
@[expose] def bvKRel (ℓ : ℕ) : ℕ := min (4 * bvD ℓ) (bvL ℓ)

/-- Bit width of Level-2 relative sparse pointers (`min (2d + 1) L ≤ L`). -/
@[expose] def bvKPtr2 (ℓ : ℕ) : ℕ := min (2 * bvD ℓ + 1) (bvL ℓ)

/-- Basic positivity and ordering properties of the succinct bitvector parameters. -/
theorem bvParams_bounds (ℓ : ℕ) :
    1 ≤ bvL ℓ ∧ ℓ < 2 ^ bvL ℓ ∧
    1 ≤ bvB ℓ ∧ bvB ℓ ≤ bvL ℓ ∧
    1 ≤ bvD ℓ ∧ bvL ℓ < 2 ^ bvD ℓ ∧ bvD ℓ ≤ bvL ℓ ∧
    2 ≤ bvS ℓ ∧
    1 ≤ bvKBlk ℓ ∧ bvKBlk ℓ ≤ bvL ℓ ∧
    1 ≤ bvKPop ℓ ∧ bvKPop ℓ ≤ bvD ℓ ∧ bvB ℓ < 2 ^ bvKPop ℓ ∧
    1 ≤ bvS1 ℓ ∧ 1 ≤ bvT1 ℓ ∧ 1 ≤ bvS2 ℓ ∧
    1 ≤ bvKRel ℓ ∧ bvKRel ℓ ≤ bvL ℓ ∧
    1 ≤ bvKPtr2 ℓ ∧ bvKPtr2 ℓ ≤ bvL ℓ := by
  have hL1 : 1 ≤ bvL ℓ := by unfold bvL; omega
  have hLlt : ℓ < 2 ^ bvL ℓ := Nat.lt_pow_succ_log_self one_lt_two ℓ
  have hB1 : 1 ≤ bvB ℓ := le_max_left _ _
  have hBL : bvB ℓ ≤ bvL ℓ := by unfold bvB bvL; omega
  have hD1 : 1 ≤ bvD ℓ := by unfold bvD; omega
  have hDlt : bvL ℓ < 2 ^ bvD ℓ := Nat.lt_pow_succ_log_self one_lt_two (bvL ℓ)
  have hDL : bvD ℓ ≤ bvL ℓ := by
    unfold bvD
    have hlog : ∀ m : ℕ, 1 ≤ m → Nat.log 2 m + 1 ≤ m := by
      intro m hm
      have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hlt : Nat.log 2 m < 2 ^ Nat.log 2 m := Nat.lt_two_pow_self
      omega
    exact hlog (bvL ℓ) hL1
  have hS2 : 2 ≤ bvS ℓ := by
    unfold bvS
    have : 1 * 2 ≤ bvB ℓ * (2 * bvL ℓ) := Nat.mul_le_mul hB1 (by omega)
    omega
  have hKB1 : 1 ≤ bvKBlk ℓ := by unfold bvKBlk; omega
  have hKBL : bvKBlk ℓ ≤ bvL ℓ := min_le_right _ _
  have hKP1 : 1 ≤ bvKPop ℓ := by unfold bvKPop; omega
  have hKPD : bvKPop ℓ ≤ bvD ℓ := by
    unfold bvKPop bvD
    exact Nat.add_le_add_right (Nat.log_mono_right hBL) 1
  have hBlt : bvB ℓ < 2 ^ bvKPop ℓ := Nat.lt_pow_succ_log_self one_lt_two (bvB ℓ)
  have hS1_1 : 1 ≤ bvS1 ℓ := by unfold bvS1; exact Nat.mul_le_mul hL1 hL1
  have hT1_1 : 1 ≤ bvT1 ℓ := by unfold bvT1; exact Nat.one_le_pow 4 _ hL1
  have hS2_1 : 1 ≤ bvS2 ℓ := by unfold bvS2; exact Nat.mul_le_mul hD1 hD1
  have hKR1 : 1 ≤ bvKRel ℓ := by unfold bvKRel; omega
  have hKRL : bvKRel ℓ ≤ bvL ℓ := min_le_right _ _
  have hKP2_1 : 1 ≤ bvKPtr2 ℓ := by unfold bvKPtr2; omega
  have hKP2L : bvKPtr2 ℓ ≤ bvL ℓ := min_le_right _ _
  exact ⟨hL1, hLlt, hB1, hBL, hD1, hDlt, hDL, hS2, hKB1, hKBL, hKP1, hKPD, hBlt,
    hS1_1, hT1_1, hS2_1, hKR1, hKRL, hKP2_1, hKP2L⟩

/-- Tight worst-case array capacities depending only on `ℓ`. -/
@[expose] def bvRawLen (ℓ : ℕ) : ℕ := ℓ + bvB ℓ
/-- Superblock rank array capacity. -/
@[expose] def bvSupLen (ℓ : ℕ) : ℕ := ℓ / bvS ℓ + 1
/-- Small-block rank array capacity. -/
@[expose] def bvBlkLen (ℓ : ℕ) : ℕ := ℓ / bvB ℓ + 1
/-- Four-Russians popcount table capacity (`2 ^ b`). -/
@[expose] def bvPopLen (ℓ : ℕ) : ℕ := 2 ^ bvB ℓ
/-- Four-Russians select table capacity (`2 ^ b * b`). -/
@[expose] def bvSelTabLen (ℓ : ℕ) : ℕ := 2 ^ bvB ℓ * bvB ℓ
/-- Maximum number of Level-1 super-spans (`≤ min ℓ (ℓ / L² + 1)`). -/
@[expose] def bvM1Max (ℓ : ℕ) : ℕ := min ℓ (ℓ / bvS1 ℓ + 1)
/-- Maximum entries in the Level-1 sparse array (`≤ min ℓ ((ℓ / L⁴) * L²)`). -/
@[expose] def bvSp1Max (ℓ : ℕ) : ℕ := min ℓ ((ℓ / bvT1 ℓ) * bvS1 ℓ)
/-- Maximum total number of Level-2 sub-spans (`≤ min ℓ (ℓ / d² + bvM1Max ℓ)`). -/
@[expose] def bvM2Max (ℓ : ℕ) : ℕ := min ℓ (ℓ / bvS2 ℓ + bvM1Max ℓ)
/-- Maximum entries in the Level-2 sparse array (`≤ min ℓ ((ℓ / b) * d²)`). -/
@[expose] def bvSp2Max (ℓ : ℕ) : ℕ := min ℓ ((ℓ / bvB ℓ) * bvS2 ℓ)

/-- `bvL` is monotone in `ℓ`. -/
theorem bvL_mono {m n : ℕ} (h : m ≤ n) : bvL m ≤ bvL n := by
  unfold bvL; exact Nat.add_le_add_right (Nat.log_mono_right h) 1

/-- Strict lower bound `Nat.log 2 ℓ < bvL ℓ`. -/
theorem natLog_lt_bvL (ℓ : ℕ) : Nat.log 2 ℓ < bvL ℓ := by unfold bvL; omega

/-- Exponential lower bound `2 ^ (bvL ℓ - 1) ≤ ℓ` whenever `2 ≤ bvL ℓ`. -/
theorem two_pow_bvL_pred_le {ℓ : ℕ} (h : 2 ≤ bvL ℓ) : 2 ^ (bvL ℓ - 1) ≤ ℓ := by
  have hlog : bvL ℓ - 1 = Nat.log 2 ℓ := by unfold bvL; omega
  rw [hlog]
  exact Nat.pow_log_le_self 2 (by intro h0; subst h0; unfold bvL at h; simp at h)

/-- Upper bound `bvL ℓ ≤ 4 * bvB ℓ` whenever `4 ≤ Nat.log 2 ℓ`. -/
theorem bvL_le_four_mul_bvB {ℓ : ℕ} (h : 4 ≤ Nat.log 2 ℓ) : bvL ℓ ≤ 4 * bvB ℓ := by
  have hb : Nat.log 2 ℓ / 2 ≤ bvB ℓ := le_max_right _ _
  unfold bvL; omega

/-- Upper bound `bvB ℓ ≤ bvL ℓ / 2` whenever `4 ≤ bvL ℓ`. -/
theorem bvB_le_half_bvL {ℓ : ℕ} (h : 4 ≤ bvL ℓ) : bvB ℓ ≤ bvL ℓ / 2 := by
  unfold bvB bvL at *; omega

/-- Exact formula `bvB ℓ = Nat.log 2 ℓ / 2` whenever `2 ≤ bvB ℓ`. -/
theorem bvB_eq_half_log {ℓ : ℕ} (h : 2 ≤ bvB ℓ) : bvB ℓ = Nat.log 2 ℓ / 2 := by
  unfold bvB at h ⊢; omega

/-- Strict lower bound `Nat.log 2 (bvL ℓ) < bvD ℓ`. -/
theorem natLog_bvL_lt_bvD (ℓ : ℕ) : Nat.log 2 (bvL ℓ) < bvD ℓ := by unfold bvD; omega

/-- Exponential lower bound `2 ^ (bvD ℓ - 1) ≤ bvL ℓ`. -/
theorem two_pow_bvD_pred_le_bvL (ℓ : ℕ) : 2 ^ (bvD ℓ - 1) ≤ bvL ℓ := by
  have : bvD ℓ - 1 = Nat.log 2 (bvL ℓ) := by unfold bvD; omega
  rw [this]
  exact Nat.pow_log_le_self 2 (by have := (bvParams_bounds ℓ).1; omega)

/-- Upper bound `bvD ℓ ≤ bvL ℓ / 2 + 2` whenever `4 ≤ bvL ℓ`. -/
theorem bvD_le_half_bvL_add_two {ℓ : ℕ} (h : 4 ≤ bvL ℓ) : bvD ℓ ≤ bvL ℓ / 2 + 2 := by
  unfold bvD
  have hlog : ∀ m : ℕ, 4 ≤ m → Nat.log 2 m + 1 ≤ m / 2 + 2 := by
    intro m hm
    have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hstep : ∀ k : ℕ, 2 * (k - 1) ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rcases k with _ | _ | k
        · decide
        · decide
        · have ih' : 2 * (k + 1) ≤ 2 ^ (k + 2) := ih
          change 2 * (k + 2) ≤ 2 ^ (k + 3)
          rw [Nat.pow_succ]; omega
    have := hstep (Nat.log 2 m)
    omega
  exact hlog (bvL ℓ) h

/-- Popcount bit width `bvKPop ℓ` is at most `bvB ℓ`. -/
theorem bvKPop_le_bvB (ℓ : ℕ) : bvKPop ℓ ≤ bvB ℓ := by
  unfold bvKPop
  have hB1 : 1 ≤ bvB ℓ := (bvParams_bounds ℓ).2.2.1
  have hpow : 2 ^ Nat.log 2 (bvB ℓ) ≤ bvB ℓ := Nat.pow_log_le_self 2 (by omega)
  have hlt : Nat.log 2 (bvB ℓ) < 2 ^ Nat.log 2 (bvB ℓ) := Nat.lt_two_pow_self
  omega

/-- Superblock size satisfies `bvS ℓ < 2 ^ (2 * bvD ℓ + 1)`. -/
theorem bvS_lt_two_pow_bvD (ℓ : ℕ) : bvS ℓ < 2 ^ (2 * bvD ℓ + 1) := by
  have hP := bvParams_bounds ℓ
  unfold bvS
  have hLlt : bvL ℓ < 2 ^ bvD ℓ := hP.2.2.2.2.2.1
  have hBL : bvB ℓ ≤ bvL ℓ := hP.2.2.2.1
  calc bvB ℓ * (2 * bvL ℓ) ≤ bvL ℓ * (2 * bvL ℓ) := Nat.mul_le_mul_right _ hBL
    _ = 2 * (bvL ℓ * bvL ℓ) := by ring
    _ < 2 * (2 ^ bvD ℓ * 2 ^ bvD ℓ) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hLlt hLlt) Nat.two_pos
    _ = 2 ^ (2 * bvD ℓ + 1) := by rw [← Nat.pow_add, Nat.pow_succ]; ring

/-- Superblock size satisfies `bvS ℓ ≤ 2 * (bvL ℓ * bvL ℓ)`. -/
theorem bvS_le_two_mul_sq (ℓ : ℕ) : bvS ℓ ≤ 2 * (bvL ℓ * bvL ℓ) := by
  have hBL := (bvParams_bounds ℓ).2.2.2.1
  unfold bvS; nlinarith

/-- Superblock size satisfies `bvS ℓ ≤ bvS1 ℓ` whenever `4 ≤ bvL ℓ`. -/
theorem bvS_le_bvS1 {ℓ : ℕ} (h : 4 ≤ bvL ℓ) : bvS ℓ ≤ bvS1 ℓ := by
  have hhalf := bvB_le_half_bvL h
  have : bvB ℓ * 2 ≤ bvL ℓ := by omega
  unfold bvS bvS1
  calc bvB ℓ * (2 * bvL ℓ) = (bvB ℓ * 2) * bvL ℓ := by ring
    _ ≤ bvL ℓ * bvL ℓ := Nat.mul_le_mul_right _ this

/-- Level-1 sampling rate `bvS1 ℓ = bvL ℓ * bvL ℓ`. -/
theorem bvS1_eq_mul (ℓ : ℕ) : bvS1 ℓ = bvL ℓ * bvL ℓ := rfl

/-- Level-2 sampling rate is at most Level-1 sampling rate (`bvS2 ℓ ≤ bvS1 ℓ`). -/
theorem bvS2_le_bvS1 (ℓ : ℕ) : bvS2 ℓ ≤ bvS1 ℓ := by
  have hDL := (bvParams_bounds ℓ).2.2.2.2.2.2.1
  unfold bvS2 bvS1
  exact Nat.mul_le_mul hDL hDL

/-- Arithmetic cancellation `(ℓ / bvS1 ℓ) * bvL ℓ ≤ ℓ / bvL ℓ`. -/
theorem div_bvS1_mul_bvL_le (ℓ : ℕ) : (ℓ / bvS1 ℓ) * bvL ℓ ≤ ℓ / bvL ℓ := by
  unfold bvS1
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.div_mul_le_self (ℓ / bvL ℓ) (bvL ℓ)

/-- Arithmetic cancellation `(ℓ / bvT1 ℓ) * bvS1 ℓ * bvL ℓ ≤ ℓ / bvL ℓ`. -/
theorem div_bvT1_mul_bvS1_mul_bvL_le (ℓ : ℕ) : (ℓ / bvT1 ℓ) * bvS1 ℓ * bvL ℓ ≤ ℓ / bvL ℓ := by
  have hT : bvT1 ℓ = bvL ℓ * (bvS1 ℓ * bvL ℓ) := by unfold bvT1 bvS1; ring
  rw [hT, ← Nat.div_div_eq_div_mul, Nat.mul_assoc]
  exact Nat.div_mul_le_self (ℓ / bvL ℓ) (bvS1 ℓ * bvL ℓ)

/-- Arithmetic cancellation `(ℓ / bvS2 ℓ) * bvD ℓ ≤ ℓ / bvD ℓ`. -/
theorem div_bvS2_mul_bvD_le (ℓ : ℕ) : (ℓ / bvS2 ℓ) * bvD ℓ ≤ ℓ / bvD ℓ := by
  unfold bvS2
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.div_mul_le_self (ℓ / bvD ℓ) (bvD ℓ)

/-- Cubic identity `bvS2 ℓ * bvD ℓ = bvD ℓ ^ 3`. -/
theorem bvS2_mul_bvD (ℓ : ℕ) : bvS2 ℓ * bvD ℓ = bvD ℓ ^ 3 := by unfold bvS2; ring

/-- Relative offset bound: `v < bvT1 ℓ` and `v < ℓ` imply `v < 2 ^ bvKRel ℓ`. -/
theorem lt_two_pow_bvKRel {ℓ v : ℕ} (hvT : v < bvT1 ℓ) (hvℓ : v < ℓ) : v < 2 ^ bvKRel ℓ := by
  have hP := bvParams_bounds ℓ
  have hTlt : bvT1 ℓ < 2 ^ (4 * bvD ℓ) := by
    unfold bvT1
    calc bvL ℓ ^ 4 < (2 ^ bvD ℓ) ^ 4 := Nat.pow_lt_pow_left hP.2.2.2.2.2.1 (by omega)
      _ = 2 ^ (4 * bvD ℓ) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hℓlt : ℓ < 2 ^ bvL ℓ := hP.2.1
  unfold bvKRel
  by_cases hmin : 4 * bvD ℓ ≤ bvL ℓ
  · rw [Nat.min_eq_left hmin]; omega
  · rw [Nat.min_eq_right (by omega)]; omega

/-- Level-2 pointer bound: `v ≤ bvS1 ℓ` and `v ≤ ℓ` imply `v < 2 ^ bvKPtr2 ℓ`. -/
theorem lt_two_pow_bvKPtr2 {ℓ v : ℕ} (hvS : v ≤ bvS1 ℓ) (hvℓ : v ≤ ℓ) : v < 2 ^ bvKPtr2 ℓ := by
  have hP := bvParams_bounds ℓ
  have hS1_lt : bvS1 ℓ < 2 ^ (2 * bvD ℓ) := by
    unfold bvS1
    have h1 : bvL ℓ < 2 ^ bvD ℓ := hP.2.2.2.2.2.1
    have h2 : bvL ℓ * bvL ℓ < 2 ^ bvD ℓ * 2 ^ bvD ℓ := Nat.mul_lt_mul'' h1 h1
    rw [← Nat.pow_add, show bvD ℓ + bvD ℓ = 2 * bvD ℓ by ring] at h2
    exact h2
  have hS1_lt2 : bvS1 ℓ < 2 ^ (2 * bvD ℓ + 1) :=
    hS1_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have hℓ_lt : ℓ < 2 ^ bvL ℓ := hP.2.1
  unfold bvKPtr2
  by_cases hmin : 2 * bvD ℓ + 1 ≤ bvL ℓ
  · rw [Nat.min_eq_left hmin]; omega
  · rw [Nat.min_eq_right (by omega)]; omega

/-- Raw bitvector capacity `bvRawLen ℓ = ℓ + bvB ℓ`. -/
theorem bvRawLen_eq_add (ℓ : ℕ) : bvRawLen ℓ = ℓ + bvB ℓ := rfl

/-- Superblock rank table bit bound `bvSupLen ℓ * bvL ℓ ≤ ℓ / bvB ℓ + bvL ℓ`. -/
theorem bvSupLen_mul_bvL_le (ℓ : ℕ) : bvSupLen ℓ * bvL ℓ ≤ ℓ / bvB ℓ + bvL ℓ := by
  unfold bvSupLen bvS
  rw [Nat.add_mul, one_mul]
  have h1 : (ℓ / (bvB ℓ * (2 * bvL ℓ))) * bvL ℓ ≤ ℓ / bvB ℓ := by
    rw [← Nat.div_div_eq_div_mul]
    have := Nat.div_mul_le_self (ℓ / bvB ℓ) (2 * bvL ℓ)
    have h2 : (ℓ / bvB ℓ / (2 * bvL ℓ)) * bvL ℓ ≤ (ℓ / bvB ℓ / (2 * bvL ℓ)) * (2 * bvL ℓ) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  omega

/-- Superblock index bound `i / bvS ℓ < bvSupLen ℓ` for `i ≤ ℓ`. -/
theorem div_bvS_lt_bvSupLen {ℓ i : ℕ} (hi : i ≤ ℓ) : i / bvS ℓ < bvSupLen ℓ := by
  unfold bvSupLen; exact Nat.lt_succ_of_le (Nat.div_le_div_right hi)

/-- Block rank table capacity `bvBlkLen ℓ = ℓ / bvB ℓ + 1`. -/
theorem bvBlkLen_eq_div_succ (ℓ : ℕ) : bvBlkLen ℓ = ℓ / bvB ℓ + 1 := rfl

/-- Small-block index bound `i / bvB ℓ < bvBlkLen ℓ` for `i ≤ ℓ`. -/
theorem div_bvB_lt_bvBlkLen {ℓ i : ℕ} (hi : i ≤ ℓ) : i / bvB ℓ < bvBlkLen ℓ := by
  unfold bvBlkLen; exact Nat.lt_succ_of_le (Nat.div_le_div_right hi)

/-- Popcount table capacity is at most select table capacity (`bvPopLen ℓ ≤ bvSelTabLen ℓ`). -/
theorem bvPopLen_le_bvSelTabLen (ℓ : ℕ) : bvPopLen ℓ ≤ bvSelTabLen ℓ := by
  unfold bvPopLen bvSelTabLen
  exact Nat.le_mul_of_pos_right _ (bvParams_bounds ℓ).2.2.1

/-- Select table capacity `bvSelTabLen ℓ = 2 ^ bvB ℓ * bvB ℓ`. -/
theorem bvSelTabLen_eq_pow_mul (ℓ : ℕ) : bvSelTabLen ℓ = 2 ^ bvB ℓ * bvB ℓ := rfl

/-- Introduction rule for `m ≤ bvM1Max ℓ`. -/
theorem le_bvM1Max {ℓ m : ℕ} (h1 : m ≤ ℓ) (h2 : m ≤ ℓ / bvS1 ℓ + 1) : m ≤ bvM1Max ℓ := by
  unfold bvM1Max; exact le_min h1 h2

/-- Introduction rule for `m ≤ bvSp1Max ℓ`. -/
theorem le_bvSp1Max {ℓ m : ℕ} (h1 : m ≤ ℓ) (h2 : m ≤ (ℓ / bvT1 ℓ) * bvS1 ℓ) : m ≤ bvSp1Max ℓ := by
  unfold bvSp1Max; exact le_min h1 h2

/-- Introduction rule for `m ≤ bvM2Max ℓ`. -/
theorem le_bvM2Max {ℓ m : ℕ} (h1 : m ≤ ℓ) (h2 : m ≤ ℓ / bvS2 ℓ + bvM1Max ℓ) : m ≤ bvM2Max ℓ := by
  unfold bvM2Max; exact le_min h1 h2

/-- Introduction rule for `m ≤ bvSp2Max ℓ`. -/
theorem le_bvSp2Max {ℓ m : ℕ} (h1 : m ≤ ℓ) (h2 : m ≤ (ℓ / bvB ℓ) * bvS2 ℓ) : m ≤ bvSp2Max ℓ := by
  unfold bvSp2Max; exact le_min h1 h2

/-! ## Jacobson Two-Level + Four-Russians `rank` Specification -/

/-- Superblock cumulative `1`-rank entry `R_sup[j]`. -/
@[expose] def bvSupEntry {ℓ : ℕ} (B : Cslib.BitString ℓ) (j : ℕ) : ℕ :=
  bitRank B (j * bvS ℓ) true

/-- In-superblock block `1`-rank entry `R_blk[j]`. -/
@[expose] def bvBlkEntry {ℓ : ℕ} (B : Cslib.BitString ℓ) (j : ℕ) : ℕ :=
  bitRank B (j * bvB ℓ) true - bitRank B ((j / (2 * bvL ℓ)) * bvS ℓ) true

/-- Four-Russians popcount of the low `b` bits of `x`. -/
@[expose] def chunkPopcount (b x : ℕ) : ℕ :=
  ∑ r ∈ Finset.range b, (x.testBit r).toNat

/-- Every `bvSupEntry` fits in `bvL ℓ` bits. -/
theorem bvSupEntry_lt {ℓ : ℕ} (B : Cslib.BitString ℓ) (j : ℕ) :
    bvSupEntry B j < 2 ^ bvL ℓ := by
  unfold bvSupEntry
  have h1 := bitRank_le_len B (j * bvS ℓ) true
  have h2 := (bvParams_bounds ℓ).2.1
  omega

/-- Every `bvBlkEntry` fits in `bvKBlk ℓ` bits. -/
theorem bvBlkEntry_lt {ℓ : ℕ} (B : Cslib.BitString ℓ) (j : ℕ) :
    bvBlkEntry B j < 2 ^ bvKBlk ℓ := by
  unfold bvBlkEntry bvKBlk
  have hle_len :
      bitRank B (j * bvB ℓ) true - bitRank B ((j / (2 * bvL ℓ)) * bvS ℓ) true < 2 ^ bvL ℓ := by
    have h1 := bitRank_le_len B (j * bvB ℓ) true
    have h2 := (bvParams_bounds ℓ).2.1
    omega
  have hdiff_lt_s :
      bitRank B (j * bvB ℓ) true - bitRank B ((j / (2 * bvL ℓ)) * bvS ℓ) true < bvS ℓ := by
    have h2L : 0 < 2 * bvL ℓ := by have := (bvParams_bounds ℓ).1; omega
    have hmod : j % (2 * bvL ℓ) < 2 * bvL ℓ := Nat.mod_lt j h2L
    have hdecomp : j * bvB ℓ = (j / (2 * bvL ℓ)) * bvS ℓ + (j % (2 * bvL ℓ)) * bvB ℓ := by
      have hd := Nat.div_add_mod' j (2 * bvL ℓ)
      unfold bvS
      calc j * bvB ℓ = (j / (2 * bvL ℓ) * (2 * bvL ℓ) + j % (2 * bvL ℓ)) * bvB ℓ := by rw [hd]
        _ = j / (2 * bvL ℓ) * (bvB ℓ * (2 * bvL ℓ)) + j % (2 * bvL ℓ) * bvB ℓ := by ring
    have hstep_le : ∀ a d : ℕ, bitRank B (a + d) true ≤ bitRank B a true + d := by
      intro a d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]
        by_cases hlt : a + d < ℓ
        · rw [bitRank_succ B hlt true]
          split_ifs <;> omega
        · rw [bitRank_of_len_le B (show ℓ ≤ a + d + 1 by omega)]
          rw [bitRank_of_len_le B (show ℓ ≤ a + d by omega)] at ih
          omega
    have h1 := hstep_le ((j / (2 * bvL ℓ)) * bvS ℓ) ((j % (2 * bvL ℓ)) * bvB ℓ)
    rw [← hdecomp] at h1
    have hlt_s : (j % (2 * bvL ℓ)) * bvB ℓ < bvS ℓ := by
      unfold bvS
      rw [Nat.mul_comm (bvB ℓ) (2 * bvL ℓ)]
      exact Nat.mul_lt_mul_of_pos_right hmod (bvParams_bounds ℓ).2.2.1
    omega
  have hlt_pow_s : bvS ℓ < 2 ^ (Nat.log 2 (bvS ℓ) + 1) :=
    Nat.lt_pow_succ_log_self one_lt_two (bvS ℓ)
  by_cases hmin : Nat.log 2 (bvS ℓ) + 1 ≤ bvL ℓ
  · rw [Nat.min_eq_left hmin]; omega
  · rw [Nat.min_eq_right (by omega)]; exact hle_len

/-- Every `chunkPopcount` entry fits in `bvKPop ℓ` bits. -/
theorem chunkPopcount_lt {ℓ : ℕ} (x : ℕ) : chunkPopcount (bvB ℓ) x < 2 ^ bvKPop ℓ := by
  have hle : chunkPopcount (bvB ℓ) x ≤ bvB ℓ := by
    unfold chunkPopcount
    calc ∑ r ∈ Finset.range (bvB ℓ), (x.testBit r).toNat
        ≤ ∑ _r ∈ Finset.range (bvB ℓ), 1 := by
          apply Finset.sum_le_sum; intro r _; cases x.testBit r <;> simp
      _ = bvB ℓ := by simp
  have hlt := (bvParams_bounds ℓ).2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

/-- Masked `chunkPopcount` on `bitsWindow B pos b` equals the exact `bitRank` difference
`bitRank B (pos + off) true - bitRank B pos true`. -/
theorem chunkPopcount_masked_bitsWindow {ℓ : ℕ} (B : Cslib.BitString ℓ)
    {pos b off : ℕ} (hoff : off < b) (hsum : pos + off ≤ ℓ) :
    chunkPopcount b (bitsWindow B pos b &&& (2 ^ off - 1)) =
      bitRank B (pos + off) true - bitRank B pos true := by
  unfold chunkPopcount
  have hterm : ∀ r ∈ Finset.range b,
      ((bitsWindow B pos b &&& (2 ^ off - 1)).testBit r).toNat =
      if r < off then (if h : pos + r < ℓ then (B ⟨pos + r, h⟩).toNat else 0) else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, testBit_bitsWindow]
    simp only [hr, ↓reduceIte]
    by_cases hro : r < off
    · simp only [hro, decide_true, Bool.and_true, ↓reduceIte]
      split_ifs <;> rfl
    · simp [hro]
  rw [Finset.sum_congr rfl hterm]
  have hsub : ∑ r ∈ Finset.range b,
      (if r < off then (if h : pos + r < ℓ then (B ⟨pos + r, h⟩).toNat else 0) else 0) =
      ∑ r ∈ Finset.range off, (if h : pos + r < ℓ then (B ⟨pos + r, h⟩).toNat else 0) := by
    rw [← Finset.sum_filter]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsub]
  clear hterm hsub hoff
  induction off with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hpk : pos + k < ℓ := by omega
    simp only [hpk, ↓reduceDIte]
    have hstep := bitRank_succ B hpk true
    have hmono : bitRank B pos true ≤ bitRank B (pos + k) true := bitRank_mono B true (by omega)
    rw [show pos + (k + 1) = pos + k + 1 by omega, hstep]
    cases B ⟨pos + k, hpk⟩
    · simp
    · simp; omega

/-- **Jacobson two-level + Four-Russians `rank1` exactness theorem**: for every `i ≤ ℓ`,
the three-table lookup equals `bitRank B i true`. -/
theorem bvRank1_formula {ℓ : ℕ} (B : Cslib.BitString ℓ) {i : ℕ} (hi : i ≤ ℓ) :
    bvSupEntry B (i / bvS ℓ) + bvBlkEntry B (i / bvB ℓ) +
      chunkPopcount (bvB ℓ)
        (bitsWindow B ((i / bvB ℓ) * bvB ℓ) (bvB ℓ) &&& (2 ^ (i % bvB ℓ) - 1)) =
    bitRank B i true := by
  have hb1 : 0 < bvB ℓ := (bvParams_bounds ℓ).2.2.1
  have hdiv : i / bvS ℓ = (i / bvB ℓ) / (2 * bvL ℓ) := by
    unfold bvS
    exact (Nat.div_div_eq_div_mul i (bvB ℓ) (2 * bvL ℓ)).symm
  have hoff : i % bvB ℓ < bvB ℓ := Nat.mod_lt i hb1
  have hdecomp : (i / bvB ℓ) * bvB ℓ + i % bvB ℓ = i := Nat.div_add_mod' i (bvB ℓ)
  have hpop := chunkPopcount_masked_bitsWindow B (pos := (i / bvB ℓ) * bvB ℓ) hoff (by omega)
  rw [hdecomp] at hpop
  rw [hpop, bvSupEntry, bvBlkEntry, hdiv]
  have hle1 : ((i / bvB ℓ) / (2 * bvL ℓ)) * bvS ℓ ≤ (i / bvB ℓ) * bvB ℓ := by
    unfold bvS
    have := Nat.div_mul_le_self (i / bvB ℓ) (2 * bvL ℓ)
    calc (i / bvB ℓ) / (2 * bvL ℓ) * (bvB ℓ * (2 * bvL ℓ))
        = (i / bvB ℓ) / (2 * bvL ℓ) * (2 * bvL ℓ) * bvB ℓ := by ring
      _ ≤ (i / bvB ℓ) * bvB ℓ := Nat.mul_le_mul_right _ this
  have hm1 : bitRank B (((i / bvB ℓ) / (2 * bvL ℓ)) * bvS ℓ) true ≤
      bitRank B ((i / bvB ℓ) * bvB ℓ) true := bitRank_mono B true hle1
  have hm2 : bitRank B ((i / bvB ℓ) * bvB ℓ) true ≤ bitRank B i true :=
    bitRank_mono B true (by omega)
  omega


end Papers.arxiv_2310_19702
