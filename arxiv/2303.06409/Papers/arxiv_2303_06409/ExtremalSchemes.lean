module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Valentini, Marco Chiani, "An
   Implementation of the Optimal Scheme for Energy Efficient Bus Encoding", arXiv:2303.06409
   (v2), https://arxiv.org/abs/2303.06409. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06409.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Extremal Optimal Bus Encoding Schemes: Data Bus Inversion and PPM_0

This module formalizes Sections III.A (`subsec:Singleinv`) and III.B (`subsec:maxred`) of
Valentini and Chiani (`arXiv:2303.06409v2`):

- **Minimum redundancy (`b = 1`), Data Bus Inversion (DBI)**: transmits either `(u, 0)` or
  `(ū, 1)`, whichever is closer in Hamming distance to the previous bus state `xPrev`. We prove
  explicit invertibility, the transition bound `d_H(x_j, x_{j-1}) ≤ ⌈k / 2⌉ = (k + 1) / 2`,
  `dMax k 1 = (k + 1) / 2`, and exact optimality `avgHammingDist (dbiEncoder k) xPrev = dOpt k 1`.
- **Maximum redundancy (`b = 2^k - 1 - k`), `PPM_0`**: uses differential codewords of weight `0`
  and `1` over `n = 2^k - 1` lines. We construct the explicit encoder and decoder, prove
  invertibility, `dMax k (2^k - 1 - k) = 1` for `k ≥ 1`, the minimum achievable distance formula
  `D_min(k) = dOpt k (2^k - 1 - k) = 1 - 1 / 2^k` (`eq:DPPM`), global minimality of `D_min(k)`
  across all redundancies `b : ℕ` and all invertible encoders, and the `k = 4` Hamming `(15, 11)`
  benchmark `D_min(4) = 15 / 16` (`D_min(4) / D_unc(4) = 15 / 32`).

## Source correspondence

- `subsec:Singleinv` (`arxiv2024.tex:235-240`): `dbiCand0`, `dbiCand1`, `dbiEncoder`, `dbiDecoder`,
  `dbiDecoder_dbiEncoder`, `isInvertibleBusEncoder_dbiEncoder`, `hammingDist_dbiCand0_add_dbiCand1`,
  `hammingDist_dbiEncoder_le`, `dMax_one_eq`, `avgHammingDist_dbiEncoder_eq_dOpt`,
  `uniformAvgHammingDist_dbiEncoder_eq_dOpt`.
- `subsec:maxred`, `eq:DPPM` (`arxiv2024.tex:264-275`, `arxiv2024.tex:314`): `le_two_pow_sub_one`,
  `add_ppm0_redundancy`, `ppm0Diff`, `ppm0Encoder`, `ppm0Decoder`, `ppm0Decoder_ppm0Encoder`,
  `isInvertibleBusEncoder_ppm0Encoder`, `hammingNorm_ppm0Diff_le_one`, `dMax_ppm0_eq`, `dMin`,
  `dOpt_ppm0_eq`, `avgHammingDist_ppm0Encoder`, `dOpt_ppm0_le_dOpt`, `dMin_four_eq`,
  `dMin_four_div_dUnc_four`.
-/

public section

namespace Papers.arxiv_2303_06409

open TauCeti

private lemma zmod2_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (x i)

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma zmod2_add_one_ne_iff (a b : ZMod 2) : (a + 1 ≠ b) ↔ ¬ (a ≠ b) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma zmod2_ne_zero_iff_eq_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma bitsToNat_zero (k : ℕ) : bitsToNat (0 : Fin k → ZMod 2) = 0 := by
  rw [bitsToNat_def]; simp

private lemma natToBits_zero (k : ℕ) : natToBits k 0 = 0 := by
  ext i; simp [natToBits_apply]

private lemma bitsToNat_eq_zero_iff {k : ℕ} {u : Fin k → ZMod 2} :
    bitsToNat u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h1 := natToBits_bitsToNat u
    rw [h, natToBits_zero] at h1
    exact h1.symm
  · rintro rfl; exact bitsToNat_zero k

section DataBusInversion

/-- First DBI candidate codeword: information word `u` concatenated with `0`. -/
def dbiCand0 (k : ℕ) (u : Fin k → ZMod 2) : Fin (k + 1) → ZMod 2 := Fin.snoc u 0

/-- Definitional expansion of `dbiCand0`. -/
theorem dbiCand0_def (k : ℕ) (u : Fin k → ZMod 2) : dbiCand0 k u = Fin.snoc u 0 := by rfl

/-- Evaluation of `dbiCand0` on the information bit positions `i.castSucc`. -/
@[simp]
theorem dbiCand0_castSucc (k : ℕ) (u : Fin k → ZMod 2) (i : Fin k) :
    dbiCand0 k u i.castSucc = u i := by rw [dbiCand0_def, Fin.snoc_castSucc]

/-- Evaluation of `dbiCand0` on the inversion indicator bit `Fin.last k`. -/
@[simp]
theorem dbiCand0_last (k : ℕ) (u : Fin k → ZMod 2) : dbiCand0 k u (Fin.last k) = 0 := by
  rw [dbiCand0_def, Fin.snoc_last]

/-- Second DBI candidate codeword: bitwise complement of `u` concatenated with `1`. -/
def dbiCand1 (k : ℕ) (u : Fin k → ZMod 2) : Fin (k + 1) → ZMod 2 :=
  Fin.snoc (fun i ↦ u i + 1) 1

/-- Definitional expansion of `dbiCand1`. -/
theorem dbiCand1_def (k : ℕ) (u : Fin k → ZMod 2) :
    dbiCand1 k u = Fin.snoc (fun i ↦ u i + 1) 1 := by rfl

/-- Evaluation of `dbiCand1` on the information bit positions `i.castSucc`. -/
@[simp]
theorem dbiCand1_castSucc (k : ℕ) (u : Fin k → ZMod 2) (i : Fin k) :
    dbiCand1 k u i.castSucc = u i + 1 := by rw [dbiCand1_def, Fin.snoc_castSucc]

/-- Evaluation of `dbiCand1` on the inversion indicator bit `Fin.last k`. -/
@[simp]
theorem dbiCand1_last (k : ℕ) (u : Fin k → ZMod 2) : dbiCand1 k u (Fin.last k) = 1 := by
  rw [dbiCand1_def, Fin.snoc_last]

/-- The two DBI candidates are bitwise complements of one another. -/
theorem dbiCand1_eq_dbiCand0_add_one (k : ℕ) (u : Fin k → ZMod 2) :
    dbiCand1 k u = dbiCand0 k u + fun _ ↦ 1 := by
  ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i

/-- Data Bus Inversion (DBI) encoder (`subsec:Singleinv`): selects whichever of `dbiCand0 k u`
and `dbiCand1 k u` has smaller Hamming distance to `xPrev` (preferring `dbiCand0` on ties). -/
def dbiEncoder (k : ℕ) (u : Fin k → ZMod 2) (xPrev : Fin (k + 1) → ZMod 2) :
    Fin (k + 1) → ZMod 2 :=
  if hammingDist (dbiCand0 k u) xPrev ≤ hammingDist (dbiCand1 k u) xPrev then
    dbiCand0 k u
  else
    dbiCand1 k u

/-- Definitional expansion of `dbiEncoder`. -/
theorem dbiEncoder_def (k : ℕ) (u : Fin k → ZMod 2) (xPrev : Fin (k + 1) → ZMod 2) :
    dbiEncoder k u xPrev =
      if hammingDist (dbiCand0 k u) xPrev ≤ hammingDist (dbiCand1 k u) xPrev then
        dbiCand0 k u
      else
        dbiCand1 k u := by rfl

/-- When `dbiCand0 k u` is at least as close to `xPrev` as `dbiCand1 k u`, DBI transmits
`dbiCand0 k u`. -/
theorem dbiEncoder_eq_dbiCand0_of_le {k : ℕ} {u : Fin k → ZMod 2} {xPrev : Fin (k + 1) → ZMod 2}
    (h : hammingDist (dbiCand0 k u) xPrev ≤ hammingDist (dbiCand1 k u) xPrev) :
    dbiEncoder k u xPrev = dbiCand0 k u := by rw [dbiEncoder_def]; split_ifs; rfl

/-- When `dbiCand1 k u` is strictly closer to `xPrev` than `dbiCand0 k u`, DBI transmits
`dbiCand1 k u`. -/
theorem dbiEncoder_eq_dbiCand1_of_lt {k : ℕ} {u : Fin k → ZMod 2} {xPrev : Fin (k + 1) → ZMod 2}
    (h : hammingDist (dbiCand1 k u) xPrev < hammingDist (dbiCand0 k u) xPrev) :
    dbiEncoder k u xPrev = dbiCand1 k u := by
  rw [dbiEncoder_def]; split_ifs <;> first | omega | rfl

/-- Explicit DBI decoder: XORs each data line with the inversion indicator line `Fin.last k`. -/
def dbiDecoder (k : ℕ) (x : Fin (k + 1) → ZMod 2) : Fin k → ZMod 2 :=
  fun i ↦ x i.castSucc + x (Fin.last k)

/-- Definitional expansion of `dbiDecoder`. -/
theorem dbiDecoder_def (k : ℕ) (x : Fin (k + 1) → ZMod 2) :
    dbiDecoder k x = fun i ↦ x i.castSucc + x (Fin.last k) := by rfl

/-- Coordinate evaluation of `dbiDecoder`. -/
@[simp]
theorem dbiDecoder_apply (k : ℕ) (x : Fin (k + 1) → ZMod 2) (i : Fin k) :
    dbiDecoder k x i = x i.castSucc + x (Fin.last k) := by rfl

/-- Decoding `dbiCand0 k u` recovers `u`. -/
@[simp]
theorem dbiDecoder_dbiCand0 (k : ℕ) (u : Fin k → ZMod 2) :
    dbiDecoder k (dbiCand0 k u) = u := by ext i; simp

/-- Decoding `dbiCand1 k u` recovers `u`. -/
@[simp]
theorem dbiDecoder_dbiCand1 (k : ℕ) (u : Fin k → ZMod 2) :
    dbiDecoder k (dbiCand1 k u) = u := by
  ext i
  simp only [dbiDecoder_apply, dbiCand1_castSucc, dbiCand1_last, add_assoc]
  rw [show (1 : ZMod 2) + 1 = 0 by decide, add_zero]

/-- Decoding any DBI codeword recovers the information word `u` regardless of `xPrev`. -/
@[simp]
theorem dbiDecoder_dbiEncoder (k : ℕ) (u : Fin k → ZMod 2) (xPrev : Fin (k + 1) → ZMod 2) :
    dbiDecoder k (dbiEncoder k u xPrev) = u := by rw [dbiEncoder_def]; split_ifs <;> simp

/-- Every `(k + 1)`-bit word `x` is either `dbiCand0 k (dbiDecoder k x)` or
`dbiCand1 k (dbiDecoder k x)`. -/
theorem eq_dbiCand0_or_dbiCand1_dbiDecoder (k : ℕ) (x : Fin (k + 1) → ZMod 2) :
    x = dbiCand0 k (dbiDecoder k x) ∨ x = dbiCand1 k (dbiDecoder k x) := by
  rcases zmod2_eq_zero_or_one (x (Fin.last k)) with h0 | h1
  · refine Or.inl (funext (Fin.lastCases (by simp [h0]) (fun j ↦ by simp [h0])))
  · refine Or.inr (funext (Fin.lastCases (by simp [h1]) (fun j ↦ ?_)))
    simp only [dbiCand1_castSucc, dbiDecoder_apply, h1, add_assoc]
    rw [show (1 : ZMod 2) + 1 = 0 by decide, add_zero]

/-- The DBI encoder is invertible (and does not even require `xPrev` at the decoder). -/
theorem isInvertibleBusEncoder_dbiEncoder (k : ℕ) :
    IsInvertibleBusEncoder (dbiEncoder k) := by
  rw [isInvertibleBusEncoder_iff_exists_decoder]
  exact ⟨fun x _ ↦ dbiDecoder k x, fun u xPrev ↦ dbiDecoder_dbiEncoder k u xPrev⟩

/-- The Hamming distances from the two complementary DBI candidates to `xPrev` sum to `k + 1`. -/
theorem hammingDist_dbiCand0_add_dbiCand1 (k : ℕ) (u : Fin k → ZMod 2)
    (xPrev : Fin (k + 1) → ZMod 2) :
    hammingDist (dbiCand0 k u) xPrev + hammingDist (dbiCand1 k u) xPrev = k + 1 := by
  have hcomp : ∀ i : Fin (k + 1),
      (dbiCand1 k u i ≠ xPrev i) ↔ ¬ (dbiCand0 k u i ≠ xPrev i) := fun i ↦ by
    rw [dbiCand1_eq_dbiCand0_add_one, Pi.add_apply]
    exact zmod2_add_one_ne_iff (dbiCand0 k u i) (xPrev i)
  rw [hammingDist, hammingDist]
  simp_rw [hcomp]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- The DBI encoder never makes more than `(k + 1) / 2` bit transitions (`⌈k / 2⌉`). -/
theorem hammingDist_dbiEncoder_le (k : ℕ) (u : Fin k → ZMod 2)
    (xPrev : Fin (k + 1) → ZMod 2) :
    hammingDist (dbiEncoder k u xPrev) xPrev ≤ (k + 1) / 2 := by
  have hsum := hammingDist_dbiCand0_add_dbiCand1 k u xPrev
  rw [dbiEncoder_def]
  split_ifs with hle <;> omega

/-- For `b = 1` (`n = k + 1`), the optimal maximum transition weight is
`dMax k 1 = (k + 1) / 2` (`= ⌈k / 2⌉`). -/
theorem dMax_one_eq (k : ℕ) : dMax k 1 = (k + 1) / 2 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hhalf : (m + m + 1) / 2 = m := by omega
      have hvol : hammingBallVolume 2 (m + m + 1) m = 2 ^ (m + m) := by
        rw [hammingBallVolume_def]
        simp only [Nat.reduceSub, one_pow, mul_one]
        rw [show m + m + 1 = 2 * m + 1 by omega, Nat.sum_range_choose_halfway m]
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * m = m + m by omega]
      rw [hhalf]
      refine dMax_eq_iff.mpr ⟨by rw [hvol], Or.inr ?_⟩
      have hsucc := hammingBallVolume_succ 2 (m + m + 1) (m - 1)
      rw [Nat.sub_add_cancel hm] at hsucc
      have hsphere : 0 < hammingSphereVolume 2 (m + m + 1) m := by
        rw [hammingSphereVolume_def]
        simp only [Nat.reduceSub, one_pow, mul_one]
        exact Nat.choose_pos (by omega)
      omega
  · have hhalf : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hhalf]
    set P := 2 ^ (2 * m + 1)
    have hsymm :
        2 * hammingBallVolume 2 (2 * m + 2) m + (2 * m + 2).choose (m + 1) = 2 * P := by
      have htop :
          ∑ i ∈ Finset.Ico (m + 2) (2 * m + 3), (2 * m + 2).choose i =
            ∑ j ∈ Finset.range (m + 1), (2 * m + 2).choose j := by
        refine (Finset.sum_bij (fun j _ ↦ 2 * m + 2 - j)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hj; omega,
            by have := Finset.mem_range.mp hj; omega⟩)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ by
            have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
          (fun i hi ↦ ⟨2 * m + 2 - i, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega),
            by rw [Finset.mem_Ico] at hi; omega⟩)
          (fun j hj ↦ (Nat.choose_symm (by have := Finset.mem_range.mp hj; omega)).symm)).symm
      have hcat1 := Finset.sum_range_add_sum_Ico (fun i ↦ (2 * m + 2).choose i)
        (by omega : m + 1 ≤ 2 * m + 3)
      have hcat2 := Finset.sum_Ico_consecutive (fun i ↦ (2 * m + 2).choose i)
        (by omega : m + 1 ≤ m + 2) (by omega : m + 2 ≤ 2 * m + 3)
      have hsum_all := hcat1.trans (Nat.sum_range_choose (2 * m + 2))
      rw [← hcat2, Finset.sum_Ico_succ_top (by omega : m + 1 ≤ m + 1), Finset.Ico_self,
        Finset.sum_empty, zero_add, htop] at hsum_all
      rw [hammingBallVolume_def]
      simp only [Nat.reduceSub, one_pow, mul_one]
      have hpow : 2 ^ (2 * m + 2) = 2 * P := by rw [pow_succ', mul_comm]
      omega
    have hchoose : 0 < (2 * m + 2).choose (m + 1) := Nat.choose_pos (by omega)
    refine dMax_eq_iff.mpr ⟨?_, Or.inr ?_⟩
    · have hsucc := hammingBallVolume_succ 2 (2 * m + 2) m
      rw [hammingSphereVolume_def] at hsucc
      simp only [Nat.reduceSub, one_pow, mul_one] at hsucc
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
      change P ≤ hammingBallVolume 2 (2 * m + 2) (m + 1)
      omega
    · rw [Nat.add_sub_cancel, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
      change hammingBallVolume 2 (2 * m + 2) m < P
      omega

/-- Every differential word of Hamming weight `< (k + 1) / 2` lies in the DBI differential
codebook `diffCodebook (dbiEncoder k) xPrev`. -/
theorem mem_diffCodebook_dbiEncoder_of_lt (k : ℕ) (xPrev d : Fin (k + 1) → ZMod 2)
    (hd : hammingNorm d < (k + 1) / 2) :
    d ∈ diffCodebook (dbiEncoder k) xPrev := by
  rw [mem_diffCodebook]
  refine ⟨dbiDecoder k (d + xPrev), ?_⟩
  set y := d + xPrev
  set u := dbiDecoder k y
  have hy_dist : hammingDist y xPrev = hammingNorm d := by
    rw [hammingDist_eq_hammingNorm_add, show y + xPrev = d + (xPrev + xPrev) by rw [add_assoc],
      zmod2_add_self, add_zero]
  have hsum := hammingDist_dbiCand0_add_dbiCand1 k u xPrev
  have henc : dbiEncoder k u xPrev = y := by
    rcases eq_dbiCand0_or_dbiCand1_dbiDecoder k y with hy0 | hy1
    · change y = dbiCand0 k u at hy0; rw [hy0] at hy_dist
      exact (dbiEncoder_eq_dbiCand0_of_le (by omega)).trans hy0.symm
    · change y = dbiCand1 k u at hy1; rw [hy1] at hy_dist
      exact (dbiEncoder_eq_dbiCand1_of_lt (by omega)).trans hy1.symm
  rw [henc, add_assoc, zmod2_add_self, add_zero]

/-- **DBI Optimality (`subsec:Singleinv`)**: for every `k` and every previous bus word `xPrev`,
DBI achieves the minimum possible average Hamming distance `dOpt k 1`. -/
theorem avgHammingDist_dbiEncoder_eq_dOpt (k : ℕ) (xPrev : Fin (k + 1) → ZMod 2) :
    avgHammingDist (dbiEncoder k) xPrev = dOpt k 1 := by
  refine (avgHammingDist_eq_dOpt_iff (isInvertibleBusEncoder_dbiEncoder k) xPrev).mpr ⟨?_, ?_⟩
  · intro d hd; rw [dMax_one_eq] at hd; exact mem_diffCodebook_dbiEncoder_of_lt k xPrev d hd
  · intro d hd
    rw [mem_diffCodebook] at hd
    rcases hd with ⟨u, rfl⟩
    rw [← hammingDist_eq_hammingNorm_add, dMax_one_eq]
    exact hammingDist_dbiEncoder_le k u xPrev

/-- Under any distribution `w` on `xPrev`, DBI achieves average Hamming distance `dOpt k 1`. -/
theorem jointAvgHammingDist_dbiEncoder_eq_dOpt (k : ℕ)
    {w : (Fin (k + 1) → ZMod 2) → ℝ} (hw_sum : ∑ x, w x = 1) :
    jointAvgHammingDist (dbiEncoder k) w = dOpt k 1 := by
  rw [jointAvgHammingDist_def]
  simp_rw [avgHammingDist_dbiEncoder_eq_dOpt]
  rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Under a uniform distribution on `(u, xPrev)`, DBI achieves `dOpt k 1`. -/
theorem uniformAvgHammingDist_dbiEncoder_eq_dOpt (k : ℕ) :
    uniformAvgHammingDist (dbiEncoder k) = dOpt k 1 := by
  rw [uniformAvgHammingDist_eq_joint]
  refine jointAvgHammingDist_dbiEncoder_eq_dOpt k ?_
  simp [Finset.sum_const, Fintype.card_fin, ZMod.card]

end DataBusInversion

section MaximumRedundancyPPM0

/-- For every `k : ℕ`, `k ≤ 2 ^ k - 1`, so `PPM_0` redundancy `2 ^ k - 1 - k` is well-behaved. -/
theorem le_two_pow_sub_one (k : ℕ) : k ≤ 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- Decomposition of the `PPM_0` bus width `n = 2 ^ k - 1` into `k` information bits plus
`b = 2 ^ k - 1 - k` redundant lines. -/
theorem add_ppm0_redundancy (k : ℕ) : k + (2 ^ k - 1 - k) = 2 ^ k - 1 :=
  Nat.add_sub_cancel' (le_two_pow_sub_one k)

/-- Differential codeword produced by `PPM_0` (`subsec:maxred`): maps `0` to the all-zero word
and every nonzero `u` to the one-hot vector at slot `bitsToNat u - 1`. -/
def ppm0Diff (k : ℕ) (u : Fin k → ZMod 2) : Fin (2 ^ k - 1) → ZMod 2 :=
  if h : 0 < bitsToNat u then
    Pi.single ⟨bitsToNat u - 1, by have := bitsToNat_lt u; omega⟩ (1 : ZMod 2)
  else
    0

/-- Definitional expansion of `ppm0Diff`. -/
theorem ppm0Diff_def (k : ℕ) (u : Fin k → ZMod 2) :
    ppm0Diff k u =
      if h : 0 < bitsToNat u then
        Pi.single ⟨bitsToNat u - 1, by have := bitsToNat_lt u; omega⟩ (1 : ZMod 2)
      else
        0 := by rfl

/-- Coordinate evaluation of `ppm0Diff`. -/
@[simp]
theorem ppm0Diff_apply (k : ℕ) (u : Fin k → ZMod 2) (j : Fin (2 ^ k - 1)) :
    ppm0Diff k u j = if bitsToNat u = j.1 + 1 then 1 else 0 := by
  rw [ppm0Diff_def]
  split_ifs with hpos heq
  · simp only [Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  · simp only [Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  · omega
  · rfl

/-- `ppm0Diff` maps the zero information word to the all-zero differential word. -/
@[simp]
theorem ppm0Diff_zero (k : ℕ) : ppm0Diff k 0 = 0 := by ext j; simp [bitsToNat_zero]

/-- `ppm0Diff k u` is zero if and only if `u = 0`. -/
@[simp]
theorem ppm0Diff_eq_zero_iff {k : ℕ} {u : Fin k → ZMod 2} : ppm0Diff k u = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < bitsToNat u := Nat.pos_of_ne_zero (mt bitsToNat_eq_zero_iff.mp hne)
    let j₀ : Fin (2 ^ k - 1) := ⟨bitsToNat u - 1, by have := bitsToNat_lt u; omega⟩
    have hj := congrFun h j₀
    simp only [ppm0Diff_apply, j₀, Pi.zero_apply] at hj
    split_ifs at hj with heq
    · exact one_ne_zero hj
    · omega
  · rintro rfl; exact ppm0Diff_zero k

/-- `ppm0Diff k` is injective. -/
theorem ppm0Diff_injective (k : ℕ) : Function.Injective (ppm0Diff k) := by
  intro u₁ u₂ h
  rcases eq_or_ne u₁ 0 with rfl | h1
  · rw [ppm0Diff_zero] at h; exact (ppm0Diff_eq_zero_iff.mp h.symm).symm
  · have hpos : 0 < bitsToNat u₁ := Nat.pos_of_ne_zero (mt bitsToNat_eq_zero_iff.mp h1)
    let j₀ : Fin (2 ^ k - 1) := ⟨bitsToNat u₁ - 1, by have := bitsToNat_lt u₁; omega⟩
    have hj := congrFun h j₀
    simp only [ppm0Diff_apply, j₀] at hj
    split_ifs at hj with heq1 heq2
    · exact natToBits_bitsToNat u₁ ▸ natToBits_bitsToNat u₂ ▸
        congrArg (natToBits k) (by omega)
    · exact absurd hj one_ne_zero
    · omega
    · omega

/-- Exact Hamming weight of `ppm0Diff k u`: `0` when `u = 0` and `1` otherwise. -/
theorem hammingNorm_ppm0Diff (k : ℕ) (u : Fin k → ZMod 2) :
    hammingNorm (ppm0Diff k u) = if u = 0 then 0 else 1 := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hpos : 0 < bitsToNat u := Nat.pos_of_ne_zero (mt bitsToNat_eq_zero_iff.mp hu)
    let j₀ : Fin (2 ^ k - 1) := ⟨bitsToNat u - 1, by have := bitsToNat_lt u; omega⟩
    have hfilt : (Finset.univ.filter fun j : Fin (2 ^ k - 1) ↦ ppm0Diff k u j ≠ 0) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        ppm0Diff_apply, Fin.ext_iff, j₀]
      split_ifs with heq
      · exact ⟨fun _ ↦ by omega, fun _ ↦ one_ne_zero⟩
      · exact ⟨fun hne ↦ absurd rfl hne, fun hj ↦ by omega⟩
    rw [hammingNorm, hfilt, Finset.card_singleton]
    simp [hu]

/-- Every differential word produced by `PPM_0` has Hamming weight at most `1`. -/
theorem hammingNorm_ppm0Diff_le_one (k : ℕ) (u : Fin k → ZMod 2) :
    hammingNorm (ppm0Diff k u) ≤ 1 := by rw [hammingNorm_ppm0Diff]; split_ifs <;> omega

/-- Differential `PPM_0` bus encoder (`subsec:maxred`): transmits `xPrev + ppm0Diff k u`. -/
def ppm0Encoder (k : ℕ) (u : Fin k → ZMod 2) (xPrev : Fin (2 ^ k - 1) → ZMod 2) :
    Fin (2 ^ k - 1) → ZMod 2 := xPrev + ppm0Diff k u

/-- Definitional expansion of `ppm0Encoder`. -/
theorem ppm0Encoder_def (k : ℕ) (u : Fin k → ZMod 2) (xPrev : Fin (2 ^ k - 1) → ZMod 2) :
    ppm0Encoder k u xPrev = xPrev + ppm0Diff k u := by rfl

/-- Coordinate evaluation of `ppm0Encoder`. -/
@[simp]
theorem ppm0Encoder_apply (k : ℕ) (u : Fin k → ZMod 2) (xPrev : Fin (2 ^ k - 1) → ZMod 2)
    (j : Fin (2 ^ k - 1)) :
    ppm0Encoder k u xPrev j = xPrev j + ppm0Diff k u j := by rfl

/-- Explicit line decoder for `PPM_0`: recovers `u` from `(x, xPrev)` via the slot index where
`x` differs from `xPrev`. -/
def ppm0Decoder (k : ℕ) (x xPrev : Fin (2 ^ k - 1) → ZMod 2) : Fin k → ZMod 2 :=
  natToBits k (∑ j : Fin (2 ^ k - 1), if x j ≠ xPrev j then j.1 + 1 else 0)

/-- Definitional expansion of `ppm0Decoder`. -/
theorem ppm0Decoder_def (k : ℕ) (x xPrev : Fin (2 ^ k - 1) → ZMod 2) :
    ppm0Decoder k x xPrev =
      natToBits k (∑ j : Fin (2 ^ k - 1), if x j ≠ xPrev j then j.1 + 1 else 0) := by rfl

/-- Coordinate evaluation of `ppm0Decoder`. -/
@[simp]
theorem ppm0Decoder_apply (k : ℕ) (x xPrev : Fin (2 ^ k - 1) → ZMod 2) (i : Fin k) :
    ppm0Decoder k x xPrev i =
      natToBits k (∑ j : Fin (2 ^ k - 1), if x j ≠ xPrev j then j.1 + 1 else 0) i := by rfl

/-- Decoding a `PPM_0`-encoded word recovers `u` identically. -/
@[simp]
theorem ppm0Decoder_ppm0Encoder (k : ℕ) (u : Fin k → ZMod 2)
    (xPrev : Fin (2 ^ k - 1) → ZMod 2) :
    ppm0Decoder k (ppm0Encoder k u xPrev) xPrev = u := by
  rw [ppm0Decoder_def]
  by_cases hu : u = 0
  · subst hu
    have hsum : (∑ j : Fin (2 ^ k - 1),
        if ppm0Encoder k 0 xPrev j ≠ xPrev j then j.1 + 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [bitsToNat_zero]
    rw [hsum, natToBits_zero]
  · have hpos : 0 < bitsToNat u := Nat.pos_of_ne_zero (mt bitsToNat_eq_zero_iff.mp hu)
    let j₀ : Fin (2 ^ k - 1) := ⟨bitsToNat u - 1, by have := bitsToNat_lt u; omega⟩
    have hsum : (∑ j : Fin (2 ^ k - 1),
        if ppm0Encoder k u xPrev j ≠ xPrev j then j.1 + 1 else 0) = bitsToNat u := by
      rw [Finset.sum_eq_single j₀]
      · have hsub : bitsToNat u = j₀.1 + 1 := by simp only [j₀]; omega
        simp [← hsub, add_eq_left]
      · intro j _ hne
        have hne' : bitsToNat u ≠ j.1 + 1 := fun heq ↦
          hne (Fin.ext (by simp only [j₀]; omega))
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    rw [hsum, natToBits_bitsToNat]

/-- The `PPM_0` encoder is invertible given `xPrev`. -/
theorem isInvertibleBusEncoder_ppm0Encoder (k : ℕ) :
    IsInvertibleBusEncoder (ppm0Encoder k) := by
  rw [isInvertibleBusEncoder_iff_exists_decoder]
  exact ⟨ppm0Decoder k, ppm0Decoder_ppm0Encoder k⟩

/-- The Hamming transition distance of `PPM_0` is `0` when `u = 0` and `1` otherwise. -/
theorem hammingDist_ppm0Encoder (k : ℕ) (u : Fin k → ZMod 2)
    (xPrev : Fin (2 ^ k - 1) → ZMod 2) :
    hammingDist (ppm0Encoder k u xPrev) xPrev = if u = 0 then 0 else 1 := by
  rw [hammingDist_eq_hammingNorm_add, ppm0Encoder_def, add_comm xPrev (ppm0Diff k u), add_assoc,
    zmod2_add_self, add_zero, hammingNorm_ppm0Diff]

/-- Every transition under `PPM_0` flips at most one bus line. -/
theorem hammingDist_ppm0Encoder_le_one (k : ℕ) (u : Fin k → ZMod 2)
    (xPrev : Fin (2 ^ k - 1) → ZMod 2) :
    hammingDist (ppm0Encoder k u xPrev) xPrev ≤ 1 := by
  rw [hammingDist_ppm0Encoder]; split_ifs <;> omega

/-- The differential codebook of `PPM_0` consists of precisely all `0`-weight and `1`-weight
words of length `2 ^ k - 1` (`subsec:maxred`). -/
theorem mem_diffCodebook_ppm0Encoder_iff (k : ℕ) (xPrev d : Fin (2 ^ k - 1) → ZMod 2) :
    d ∈ diffCodebook (ppm0Encoder k) xPrev ↔ hammingNorm d ≤ 1 := by
  rw [mem_diffCodebook]
  constructor
  · rintro ⟨u, rfl⟩
    rw [ppm0Encoder_def, add_comm xPrev (ppm0Diff k u), add_assoc, zmod2_add_self, add_zero]
    exact hammingNorm_ppm0Diff_le_one k u
  · intro hd
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h0 | h1
    · have hd0 : d = 0 := hammingNorm_eq_zero.mp h0
      refine ⟨0, ?_⟩
      rw [ppm0Encoder_def, ppm0Diff_zero, add_zero, zmod2_add_self, hd0]
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
      have huniq : ∀ j : Fin (2 ^ k - 1), d j ≠ 0 ↔ j = j₀ := fun j ↦ by
        simpa using Finset.ext_iff.mp hj₀ j
      have hdj₀ : d j₀ = 1 := (zmod2_ne_zero_iff_eq_one (d j₀)).mp ((huniq j₀).mpr rfl)
      refine ⟨natToBits k (j₀.1 + 1), ?_⟩
      rw [ppm0Encoder_def, add_comm xPrev _, add_assoc, zmod2_add_self, add_zero]
      ext j
      rw [ppm0Diff_apply, bitsToNat_natToBits (by omega)]
      by_cases hjj : j = j₀
      · subst hjj; simp [hdj₀]
      · have hdz : d j = 0 := by by_contra hne; exact hjj ((huniq j).mp hne)
        rw [hdz]
        split_ifs with heq
        · exact absurd (Fin.ext (by omega)) hjj
        · rfl

/-- Minimum average Hamming distance `D_min(k) = 1 - 1 / 2 ^ k` (`eq:DPPM`). -/
noncomputable def dMin (k : ℕ) : ℝ := 1 - 1 / (2 ^ k : ℝ)

/-- Definitional expansion of `dMin`. -/
theorem dMin_def (k : ℕ) : dMin k = 1 - 1 / (2 ^ k : ℝ) := by rfl

/-- At `k = 0`, `dMin 0 = 0`. -/
@[simp]
theorem dMin_zero : dMin 0 = 0 := by simp [dMin_def]

/-- For `k ≥ 1`, the `PPM_0` redundancy `b = 2 ^ k - 1 - k` satisfies `dMax k b = 1`. -/
theorem dMax_ppm0_eq {k : ℕ} (hk : 1 ≤ k) : dMax k (2 ^ k - 1 - k) = 1 := by
  have hn : k + (2 ^ k - 1 - k) = 2 ^ k - 1 := add_ppm0_redundancy k
  have h2pow : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  refine dMax_eq_iff.mpr ⟨?_, Or.inr ?_⟩
  · rw [hn, hammingBallVolume_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, pow_zero, Nat.choose_zero_right, mul_one, pow_one,
      Nat.choose_one_right]
    omega
  · rw [Nat.sub_self, hn, hammingBallVolume_zero_right]; omega

/-- Proof of `eq:DPPM`: for all `k : ℕ`, `dOpt k (2 ^ k - 1 - k) = 1 - 1 / (2 ^ k : ℝ)`. -/
theorem dOpt_ppm0_eq (k : ℕ) : dOpt k (2 ^ k - 1 - k) = 1 - 1 / (2 ^ k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [dUnc_def]
  · rw [dOpt_def, dMax_ppm0_eq hk, Finset.sum_range_one]; simp

/-- `dMin k` equals `dOpt k (2 ^ k - 1 - k)` (`eq:DPPM`). -/
theorem dMin_eq_dOpt (k : ℕ) : dMin k = dOpt k (2 ^ k - 1 - k) := by rw [dMin_def, dOpt_ppm0_eq]

/-- For every `k : ℕ` and previous bus word `xPrev`, `PPM_0` achieves average Hamming
transition distance `1 - 1 / 2 ^ k`. -/
theorem avgHammingDist_ppm0Encoder (k : ℕ) (xPrev : Fin (2 ^ k - 1) → ZMod 2) :
    avgHammingDist (ppm0Encoder k) xPrev = 1 - 1 / (2 ^ k : ℝ) := by
  rw [avgHammingDist_def]
  simp_rw [hammingDist_ppm0Encoder]
  have hsum :
      (∑ u : Fin k → ZMod 2, ((if u = 0 then 0 else 1 : ℕ) : ℝ)) = (2 ^ k : ℝ) - 1 := by
    have hsplit :
        (∑ u : Fin k → ZMod 2, ((if u = 0 then 0 else 1 : ℕ) : ℝ)) =
          ∑ _ : Fin k → ZMod 2, (1 : ℝ) - ∑ u : Fin k → ZMod 2, (if u = 0 then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> norm_num
    rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq']
    simp
  rw [hsum]
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-- `PPM_0` achieves the optimal average distance `dOpt k (2 ^ k - 1 - k)` for every `xPrev`. -/
theorem avgHammingDist_ppm0Encoder_eq_dOpt (k : ℕ) (xPrev : Fin (2 ^ k - 1) → ZMod 2) :
    avgHammingDist (ppm0Encoder k) xPrev = dOpt k (2 ^ k - 1 - k) := by
  rw [avgHammingDist_ppm0Encoder, dOpt_ppm0_eq]

/-- Under any distribution `w` on `xPrev`, `PPM_0` achieves `1 - 1 / 2 ^ k`. -/
theorem jointAvgHammingDist_ppm0Encoder (k : ℕ)
    {w : (Fin (2 ^ k - 1) → ZMod 2) → ℝ} (hw_sum : ∑ x, w x = 1) :
    jointAvgHammingDist (ppm0Encoder k) w = 1 - 1 / (2 ^ k : ℝ) := by
  rw [jointAvgHammingDist_def]; simp_rw [avgHammingDist_ppm0Encoder]
  rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Under a uniform distribution on `(u, xPrev)`, `PPM_0` achieves `1 - 1 / 2 ^ k`. -/
theorem uniformAvgHammingDist_ppm0Encoder (k : ℕ) :
    uniformAvgHammingDist (ppm0Encoder k) = 1 - 1 / (2 ^ k : ℝ) := by
  rw [uniformAvgHammingDist_eq_joint]
  refine jointAvgHammingDist_ppm0Encoder k ?_
  simp [Finset.sum_const, Fintype.card_fin, ZMod.card]

private lemma dMin_le_avgWeight_of_card_eq {k n : ℕ} {D : Finset (Fin n → ZMod 2)}
    (hcard : D.card = 2 ^ k) :
    dMin k ≤ (∑ d ∈ D, (hammingNorm d : ℝ)) / (2 ^ k : ℝ) := by
  have hnat : 2 ^ k - 1 ≤ ∑ d ∈ D, hammingNorm d := by
    have hcard_erase : 2 ^ k - 1 ≤ (D.erase 0).card := by
      have := Finset.pred_card_le_card_erase (s := D) (a := (0 : Fin n → ZMod 2))
      omega
    have hterm : (D.erase 0).card ≤ ∑ d ∈ D.erase 0, hammingNorm d := by
      calc (D.erase 0).card = ∑ _ ∈ D.erase 0, 1 := by simp
        _ ≤ ∑ d ∈ D.erase 0, hammingNorm d := Finset.sum_le_sum fun d hd ↦
            Nat.pos_of_ne_zero fun h0 ↦
              Finset.ne_of_mem_erase hd (hammingNorm_eq_zero.mp h0)
    exact hcard_erase.trans (hterm.trans (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)))
  have hreal : (2 ^ k : ℝ) - 1 ≤ ∑ d ∈ D, (hammingNorm d : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hnat
    rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sum] at h
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv := div_le_div_of_nonneg_right hreal hpow.le
  rwa [sub_div, div_self hpow.ne', ← dMin_def] at hdiv

/-- Universal lower bound (`subsec:maxred`): for any bus width `n : ℕ` and any invertible
encoder `f`, the average Hamming transition distance is at least `dMin k = 1 - 1 / 2 ^ k`. -/
theorem dMin_le_avgHammingDist {k n : ℕ}
    {f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hf : IsInvertibleBusEncoder f) (xPrev : Fin n → ZMod 2) :
    dMin k ≤ avgHammingDist f xPrev := by
  rw [avgHammingDist_eq_sum_diffCodebook hf xPrev]
  exact dMin_le_avgWeight_of_card_eq (card_diffCodebook hf xPrev)

/-- Global minimality of `dMin k` across all redundancies `b : ℕ`: `dMin k ≤ dOpt k b`. -/
theorem dMin_le_dOpt (k b : ℕ) : dMin k ≤ dOpt k b := by
  obtain ⟨D, hcard, havg⟩ := exists_optimalCodebook k b
  rw [← havg]
  exact dMin_le_avgWeight_of_card_eq hcard

/-- Global minimality of `PPM_0` (`eq:DPPM`): for all `k` and `b`,
`dOpt k (2 ^ k - 1 - k) ≤ dOpt k b` (and `1 - 1 / (2 ^ k : ℝ) ≤ dOpt k b`). -/
theorem dOpt_ppm0_le_dOpt (k b : ℕ) : dOpt k (2 ^ k - 1 - k) ≤ dOpt k b := by
  rw [← dMin_eq_dOpt]; exact dMin_le_dOpt k b

/-- Once the redundancy reaches `2 ^ k - 1 - k`, adding further lines cannot decrease `dOpt`. -/
theorem dOpt_eq_dMin_of_le {k b : ℕ} (hb : 2 ^ k - 1 - k ≤ b) :
    dOpt k b = dMin k := by
  refine le_antisymm ?_ (dMin_le_dOpt k b)
  rw [dMin_eq_dOpt]; exact dOpt_antitone_redundancy hb

/-- Hamming `(15, 11)` benchmark (`arxiv2024.tex:314`): at `k = 4`, `PPM_0` transmits `k = 4`
information bits over `n = 15` lines and achieves `D_min(4) = 15 / 16`. -/
theorem dMin_four_eq : dMin 4 = 15 / 16 := by rw [dMin_def]; norm_num

/-- Uncoded average distance at `k = 4` (`arxiv2024.tex:314`): `D_unc(4) = 2`. -/
theorem dUnc_four_eq : dUnc 4 = 2 := by rw [dUnc_def]; norm_num

/-- Hamming `(15, 11)` transition reduction ratio (`arxiv2024.tex:314`):
`D_min(4) / D_unc(4) = 15 / 32`. -/
theorem dMin_four_div_dUnc_four : dMin 4 / dUnc 4 = 15 / 32 := by
  rw [dMin_four_eq, dUnc_four_eq]; norm_num

end MaximumRedundancyPPM0

end Papers.arxiv_2303_06409
