/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "New Sampling Lower Bounds
   via the Separator", lipics-ccc-2023-26, DOI: https://doi.org/10.4230/LIPIcs.CCC.2023.26.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2023_26.Defs

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing Colored-Multi-Predecessor / Multiple `Pred` Instances to Single `Pred`

This module formalizes the reduction from two (and inductively `2 ^ ℓ`) instances of `Pred`
to a single instance of `Pred` from Section 6 ("Reducing CMPred to Pred") of Emanuele Viola's
CCC 2023 paper "New Sampling Lower Bounds via the Separator".
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF

/-! ### 1. Prepending a Sentinel Bit and Tensor Prefix Matrix `x ⊗_i y` -/

/-- Prepend a leading `true` sentinel bit to `x : Fin m → Bool`. -/
@[expose]
def prependOne {m : ℕ} (x : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.cons true x

theorem predMap_prependOne {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (predMap (prependOne x) ⟨i.1 + 1, by omega⟩).1 = (predMap x i).1 + 1 := by
  let Sx := Finset.univ.filter fun j : Fin m => j ≤ i ∧ x j = true
  let Sp := Finset.univ.filter fun j : Fin (m + 1) =>
    j ≤ (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) ∧ prependOne x j = true
  have h0_mem : (0 : Fin (m + 1)) ∈ Sp := by
    simp [Sp, prependOne, Fin.le_iff_val_le_val]
  have hSp_ne : Sp.Nonempty := ⟨0, h0_mem⟩
  simp only [predMap_apply]
  by_cases hSx : Sx.Nonempty
  · split_ifs with hSp
    · have hmax_lt : (Sx.max' hSx).1 + 1 < m + 1 := Nat.succ_lt_succ (Sx.max' hSx).2
      let m' : Fin (m + 1) := ⟨(Sx.max' hSx).1 + 1, hmax_lt⟩
      have hm'_mem : m' ∈ Sp := by
        have hm_spec := Finset.mem_filter.mp (Finset.max'_mem Sx hSx)
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
          prependOne]
        refine ⟨?_, ?_⟩
        · change (Sx.max' hSx).1 + 1 ≤ i.1 + 1
          exact Nat.succ_le_succ hm_spec.2.1
        · have hsucc : m' = (Sx.max' hSx).succ := Fin.ext rfl
          rw [hsucc, Fin.cons_succ]
          exact hm_spec.2.2
      have hmax_eq : Sp.max' hSp = m' := by
        refine le_antisymm ?_ (Finset.le_max' Sp m' hm'_mem)
        refine Finset.max'_le Sp hSp m' fun j hj => ?_
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · exact Fin.le_iff_val_le_val.mpr (by dsimp [m']; omega)
        · let j0 : Fin m := ⟨j.1 - 1, by omega⟩
          have hj0_mem : j0 ∈ Sx := by
            simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
            refine ⟨?_, ?_⟩
            · have hle : j.1 ≤ i.1 + 1 := Fin.le_iff_val_le_val.mp hj.1
              change j.1 - 1 ≤ i.1
              omega
            · have hj_eq : j = j0.succ := Fin.ext (by dsimp [j0]; omega)
              rw [hj_eq, prependOne, Fin.cons_succ] at hj
              exact hj.2
          have hle_max := Finset.le_max' Sx j0 hj0_mem
          change j.1 ≤ (Sx.max' hSx).1 + 1
          have hle_val : j0.1 ≤ (Sx.max' hSx).1 := Fin.le_iff_val_le_val.mp hle_max
          change j.1 - 1 ≤ (Sx.max' hSx).1 at hle_val
          omega
      change (Sp.max' hSp).1 + 1 = ((Sx.max' hSx).1 + 1) + 1
      rw [hmax_eq]
    · exfalso
      exact hSp hSp_ne
  · split_ifs with hSp
    · have hmax_eq : Sp.max' hSp = 0 := by
        refine le_antisymm ?_ (Finset.le_max' Sp 0 h0_mem)
        refine Finset.max'_le Sp hSp 0 fun j hj => ?_
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_contra hgt
        push Not at hgt
        have hjpos : 0 < j.1 := Fin.pos_iff_ne_zero.mpr (by
          intro heq; rw [heq] at hgt; exact lt_irrefl 0 hgt)
        let j0 : Fin m := ⟨j.1 - 1, by omega⟩
        have hj0_mem : j0 ∈ Sx := by
          simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
          refine ⟨?_, ?_⟩
          · have hle : j.1 ≤ i.1 + 1 := Fin.le_iff_val_le_val.mp hj.1
            change j.1 - 1 ≤ i.1
            omega
          · have hj_eq : j = j0.succ := Fin.ext (by dsimp [j0]; omega)
            rw [hj_eq, prependOne, Fin.cons_succ] at hj
            exact hj.2
        exact hSx ⟨j0, hj0_mem⟩
      change (Sp.max' hSp).1 + 1 = 0 + 1
      rw [hmax_eq]
      rfl
    · exfalso
      exact hSp hSp_ne

/-- Masked outer product `x ⊗_i y` as a length-`m * m` bitvector (Section 6). -/
@[expose]
def tensorPrefix {m : ℕ} (x y : Fin m → Bool) (i : Fin m) : Fin (m * m) → Bool :=
  fun idx =>
    let r := idx.1 / m
    let c := idx.1 % m
    if hr : r < m then
      if hc : c < m then
        if r ≤ i.1 ∧ c ≤ i.1 then x ⟨r, hr⟩ && y ⟨c, hc⟩ else false
      else false
    else false

/-- Concatenation `(x' ⊗_{1} y', ..., x' ⊗_{m} y')` of sentinel-padded masked outer products
for reducing two `Pred` instances of length `m` into one `Pred` instance of length
`m * (m + 1) ^ 2` (Section 6). -/
@[expose]
def concatTensorPrefix {m : ℕ} (x y : Fin m → Bool) : Fin (m * (m + 1) ^ 2) → Bool :=
  fun idx =>
    let B := (m + 1) ^ 2
    let blk := idx.1 / B
    let off := idx.1 % B
    if hblk : blk < m then
      tensorPrefix (prependOne x) (prependOne y) ⟨blk + 1, by omega⟩
        ⟨off, by
          have hlt : off < (m + 1) ^ 2 := Nat.mod_lt idx.1 (by dsimp [B]; positivity)
          simpa [sq] using hlt⟩
    else false

/-- Single-instance recovery from `concatTensorPrefix`: for every `i : Fin m`, the value of
`predMap (concatTensorPrefix x y)` at the end of block `i` uniquely determines both
`predMap x i` and `predMap y i`. -/
theorem concatTensorPrefix_predMap_eq {m : ℕ} (x y : Fin m → Bool) (i : Fin m) :
    let B := (m + 1) ^ 2
    let queryIdx : Fin (m * B) := ⟨(i.1 + 1) * B - 1, by
      have hi1 : i.1 + 1 ≤ m := i.2
      have hB_pos : 0 < B := by positivity
      have hpos : 0 < (i.1 + 1) * B := Nat.mul_pos (Nat.succ_pos _) hB_pos
      have hmul : (i.1 + 1) * B ≤ m * B := Nat.mul_le_mul_right B hi1
      omega⟩
    let v := (predMap (concatTensorPrefix x y) queryIdx).1 - 1 - i.1 * B
    v / (m + 1) = (predMap x i).1 ∧ v % (m + 1) = (predMap y i).1 := by
  intro B queryIdx v
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hB_eq : B = (m + 1) * (m + 1) := by dsimp [B]; ring
  let rx := (predMap x i).1
  let cy := (predMap y i).1
  have hrx_eq : (predMap (prependOne x) ⟨i.1 + 1, by omega⟩).1 = rx + 1 :=
    predMap_prependOne x i
  have hcy_eq : (predMap (prependOne y) ⟨i.1 + 1, by omega⟩).1 = cy + 1 :=
    predMap_prependOne y i
  have hrx_le : rx ≤ i.1 + 1 := by
    dsimp only [rx]
    simp only [predMap_apply]
    split_ifs with hS
    · have hm := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2.1
      have hval : (Finset.max' _ hS).1 ≤ i.1 := Fin.le_iff_val_le_val.mp hm
      change (Finset.max' _ hS).1 + 1 ≤ i.1 + 1
      omega
    · simp only [Fin.val_zero]; omega
  have hcy_le : cy ≤ i.1 + 1 := by
    dsimp only [cy]
    simp only [predMap_apply]
    split_ifs with hS
    · have hm := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2.1
      have hval : (Finset.max' _ hS).1 ≤ i.1 := Fin.le_iff_val_le_val.mp hm
      change (Finset.max' _ hS).1 + 1 ≤ i.1 + 1
      omega
    · simp only [Fin.val_zero]; omega
  have hrx_true : prependOne x ⟨rx, by omega⟩ = true := by
    dsimp only [rx]
    simp only [predMap_apply]
    split_ifs with hS
    · have hm := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2.2
      change prependOne x (Finset.max' _ hS).succ = true
      simpa [prependOne, Fin.cons_succ] using hm
    · simp [prependOne]
  have hcy_true : prependOne y ⟨cy, by omega⟩ = true := by
    dsimp only [cy]
    simp only [predMap_apply]
    split_ifs with hS
    · have hm := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2.2
      change prependOne y (Finset.max' _ hS).succ = true
      simpa [prependOne, Fin.cons_succ] using hm
    · simp [prependOne]
  have hrx_max : ∀ (r : ℕ) (hr : r < m + 1), r ≤ i.1 + 1 →
      prependOne x ⟨r, hr⟩ = true → r ≤ rx := by
    intro r hr hri hxr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · omega
    · let r0 : Fin m := ⟨r - 1, by omega⟩
      have hr0_mem : r0 ∈ Finset.univ.filter (fun j : Fin m => j ≤ i ∧ x j = true) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
        refine ⟨by dsimp [r0]; omega, ?_⟩
        have hsucc : (⟨r, hr⟩ : Fin (m + 1)) = r0.succ := Fin.ext (by dsimp [r0]; omega)
        rw [hsucc, prependOne, Fin.cons_succ] at hxr
        exact hxr
      dsimp only [rx]
      simp only [predMap_apply]
      split_ifs with hS
      · have hle := Finset.le_max' _ r0 hr0_mem
        have hval : r0.1 ≤ (Finset.max' _ hS).1 := Fin.le_iff_val_le_val.mp hle
        change r - 1 ≤ (Finset.max' _ hS).1 at hval
        change r ≤ (Finset.max' _ hS).1 + 1
        omega
      · exact absurd ⟨r0, hr0_mem⟩ hS
  have hcy_max : ∀ (c : ℕ) (hc : c < m + 1), c ≤ i.1 + 1 →
      prependOne y ⟨c, hc⟩ = true → c ≤ cy := by
    intro c hc hci hyc
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · omega
    · let c0 : Fin m := ⟨c - 1, by omega⟩
      have hc0_mem : c0 ∈ Finset.univ.filter (fun j : Fin m => j ≤ i ∧ y j = true) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
        refine ⟨by dsimp [c0]; omega, ?_⟩
        have hsucc : (⟨c, hc⟩ : Fin (m + 1)) = c0.succ := Fin.ext (by dsimp [c0]; omega)
        rw [hsucc, prependOne, Fin.cons_succ] at hyc
        exact hyc
      dsimp only [cy]
      simp only [predMap_apply]
      split_ifs with hS
      · have hle := Finset.le_max' _ c0 hc0_mem
        have hval : c0.1 ≤ (Finset.max' _ hS).1 := Fin.le_iff_val_le_val.mp hle
        change c - 1 ≤ (Finset.max' _ hS).1 at hval
        change c ≤ (Finset.max' _ hS).1 + 1
        omega
      · exact absurd ⟨c0, hc0_mem⟩ hS
  let offStar : ℕ := rx * (m + 1) + cy
  have hoffStar_lt : offStar < B := by
    dsimp [offStar]
    rw [hB_eq]
    calc rx * (m + 1) + cy < rx * (m + 1) + (m + 1) := by omega
      _ = (rx + 1) * (m + 1) := by ring
      _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
  let jStarVal : ℕ := i.1 * B + offStar
  have hjStar_lt : jStarVal < m * B := by
    have hstep : i.1 * B + offStar < (i.1 + 1) * B := by
      calc i.1 * B + offStar < i.1 * B + B := by omega
        _ = (i.1 + 1) * B := by ring
    exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right B i.2)
  let jStar : Fin (m * B) := ⟨jStarVal, hjStar_lt⟩
  let S := Finset.univ.filter fun j : Fin (m * B) =>
    j ≤ queryIdx ∧ concatTensorPrefix x y j = true
  have hjStar_mem : jStar ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    refine ⟨?_, ?_⟩
    · change i.1 * B + offStar ≤ (i.1 + 1) * B - 1
      have hmul : (i.1 + 1) * B = i.1 * B + B := by ring
      omega
    · simp only [concatTensorPrefix]
      have hdiv_blk : jStar.1 / B = i.1 := by
        change (i.1 * B + offStar) / B = i.1
        rw [Nat.mul_comm i.1 B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hoffStar_lt, add_zero]
      have hmod_off : jStar.1 % B = offStar := by
        change (i.1 * B + offStar) % B = offStar
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hoffStar_lt]
      have hdiv_lt : jStar.1 / B < m := by rw [hdiv_blk]; exact i.2
      dsimp only [B] at hdiv_blk hmod_off hdiv_lt
      rw [dite_eq_left hdiv_lt]
      dsimp only [tensorPrefix]
      have hdiv_r : offStar / (m + 1) = rx := by
        change (rx * (m + 1) + cy) / (m + 1) = rx
        rw [Nat.mul_comm rx (m + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
          add_zero]
      have hmod_c : offStar % (m + 1) = cy := by
        change (rx * (m + 1) + cy) % (m + 1) = cy
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod_off, hdiv_r, hmod_c]
      rw [dite_eq_left (by omega : rx < m + 1), dite_eq_left (by omega : cy < m + 1)]
      rw [ite_eq_left (by rw [hdiv_blk]; exact ⟨hrx_le, hcy_le⟩), Bool.and_eq_true]
      exact ⟨hrx_true, hcy_true⟩
  have hS_ne : S.Nonempty := ⟨jStar, hjStar_mem⟩
  have hmax_eq : S.max' hS_ne = jStar := by
    refine le_antisymm ?_ (Finset.le_max' S jStar hjStar_mem)
    refine Finset.max'_le S hS_ne jStar fun j hj => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hj ⊢
    change j.1 ≤ i.1 * B + offStar
    have hj_le_q : j.1 ≤ (i.1 + 1) * B - 1 := hj.1
    have hj_lt_next : j.1 < (i.1 + 1) * B := by
      have hpos : 0 < (i.1 + 1) * B := Nat.mul_pos (Nat.succ_pos _) hB_pos
      omega
    by_cases hj_prev : j.1 < i.1 * B
    · omega
    · push Not at hj_prev
      have hdiv_blk : j.1 / B = i.1 := Nat.div_eq_of_lt_le hj_prev hj_lt_next
      have hj_true := hj.2
      simp only [concatTensorPrefix] at hj_true
      have hdiv_lt : j.1 / B < m := by rw [hdiv_blk]; exact i.2
      dsimp only [B] at hdiv_blk hdiv_lt
      rw [dite_eq_left hdiv_lt] at hj_true
      dsimp only [tensorPrefix] at hj_true
      set off := j.1 % B
      have hoff_lt : off < (m + 1) * (m + 1) := by rw [← hB_eq]; exact Nat.mod_lt _ hB_pos
      have hr_lt : off / (m + 1) < m + 1 := Nat.div_lt_of_lt_mul hoff_lt
      have hc_lt : off % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
      rw [dite_eq_left hr_lt, dite_eq_left hc_lt] at hj_true
      split_ifs at hj_true with hrc
      rw [Bool.and_eq_true] at hj_true
      have hr_le : off / (m + 1) ≤ rx :=
        hrx_max _ hr_lt (by rw [hdiv_blk] at hrc; exact hrc.1) hj_true.1
      have hc_le : off % (m + 1) ≤ cy :=
        hcy_max _ hc_lt (by rw [hdiv_blk] at hrc; exact hrc.2) hj_true.2
      have hoff_eq : off = (off / (m + 1)) * (m + 1) + off % (m + 1) := by
        have := Nat.div_add_mod off (m + 1)
        linarith [mul_comm (m + 1) (off / (m + 1))]
      have hoff_le : off ≤ offStar := by
        rcases eq_or_lt_of_le hr_le with hreq | hrlt
        · rw [hoff_eq, hreq]; dsimp [offStar]; omega
        · have : off < rx * (m + 1) := by
            calc off = (off / (m + 1)) * (m + 1) + off % (m + 1) := hoff_eq
              _ < (off / (m + 1) + 1) * (m + 1) := by nlinarith
              _ ≤ rx * (m + 1) := Nat.mul_le_mul_right _ hrlt
          dsimp [offStar]; omega
      have hj_eq : j.1 = i.1 * B + off := by
        have := Nat.div_add_mod j.1 B
        dsimp only [B, off] at this ⊢
        rw [hdiv_blk] at this
        linarith [mul_comm ((m + 1) ^ 2) i.1]
      omega
  have hpred_val : (predMap (concatTensorPrefix x y) queryIdx).1 = jStarVal + 1 := by
    simp only [predMap_apply]
    rw [dite_eq_left hS_ne]
    change (S.max' hS_ne).1 + 1 = jStarVal + 1
    rw [hmax_eq]
  have hv_eq : v = offStar := by
    dsimp [v]
    rw [hpred_val]
    dsimp [jStarVal]
    omega
  rw [hv_eq]
  dsimp [offStar]
  constructor
  · rw [Nat.mul_comm rx (m + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-! ### 2. Iterated Reduction for `2 ^ ℓ` Instances -/

/-- Length of the single `Pred` instance encoding `2 ^ ℓ` instances of length `m`. -/
@[expose]
def iterPredLen (m : ℕ) : ℕ → ℕ
  | 0 => m
  | ℓ + 1 => iterPredLen m ℓ * (iterPredLen m ℓ + 1) ^ 2

theorem iterPredLen_pos {m : ℕ} (hm : 0 < m) (ℓ : ℕ) : 0 < iterPredLen m ℓ := by
  induction ℓ with
  | zero => exact hm
  | succ ℓ ih =>
    simp only [iterPredLen]
    exact Nat.mul_pos ih (by positivity)

/-- Reduce `2 ^ ℓ` instances of `Pred` of length `m` into one `Pred` instance of length
`iterPredLen m ℓ` ("Repeat `ℓ` times for `2 ^ ℓ` instances", Section 6). -/
def iterPredReduce (m : ℕ) : (ℓ : ℕ) → (Fin (2 ^ ℓ) → Fin m → Bool) →
    Fin (iterPredLen m ℓ) → Bool
  | 0, xs => xs 0
  | ℓ + 1, xs =>
    let half := 2 ^ ℓ
    let left := iterPredReduce m ℓ (fun k => xs ⟨k.1, by
      have h2pow : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := Nat.pow_succ _ _
      have := k.2; omega⟩)
    let right := iterPredReduce m ℓ (fun k => xs ⟨half + k.1, by
      have h2pow : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := Nat.pow_succ _ _
      have := k.2; omega⟩)
    concatTensorPrefix left right

/-- **1-query local decoding** of `iterPredReduce m ℓ`: there exist a single query-coordinate
map `qIdx : Fin m → Fin (iterPredLen m ℓ)` and a local decoder
`decode : Fin m → Fin (iterPredLen m ℓ + 1) → Fin (2 ^ ℓ) → Fin (m + 1)` such that for every
tuple of `2 ^ ℓ` instances `xs` and every index `i : Fin m`, the single value
`predMap (iterPredReduce m ℓ xs) (qIdx i)` determines `fun t => predMap (xs t) i`. -/
theorem iterPredReduce_recovers {m : ℕ} (hm : 0 < m) (ℓ : ℕ) :
    ∃ (qIdx : Fin m → Fin (iterPredLen m ℓ))
      (decode : Fin m → Fin (iterPredLen m ℓ + 1) → Fin (2 ^ ℓ) → Fin (m + 1)),
      ∀ (xs : Fin (2 ^ ℓ) → Fin m → Bool) (i : Fin m),
        decode i (predMap (iterPredReduce m ℓ xs) (qIdx i)) =
          fun t => predMap (xs t) i := by
  induction ℓ with
  | zero =>
    refine ⟨id, fun _ v _ => ⟨min m v.1, by omega⟩, fun xs i => ?_⟩
    funext t
    have ht : t = 0 := Fin.ext (by have := t.2; dsimp; omega)
    subst ht
    exact Fin.ext (Nat.min_eq_right (Nat.le_of_lt_succ (predMap (xs 0) i).2))
  | succ ℓ ih =>
    obtain ⟨qIdxPrev, decodePrev, hPrev⟩ := ih
    let n := iterPredLen m ℓ
    have hn : 0 < n := iterPredLen_pos hm ℓ
    let B := (n + 1) ^ 2
    have hB_pos : 0 < B := by positivity
    let qIdx : Fin m → Fin (n * B) := fun i =>
      ⟨((qIdxPrev i).1 + 1) * B - 1, by
        have hi1 : (qIdxPrev i).1 + 1 ≤ n := (qIdxPrev i).2
        have hmul : ((qIdxPrev i).1 + 1) * B ≤ n * B := Nat.mul_le_mul_right B hi1
        have hpos : 1 ≤ ((qIdxPrev i).1 + 1) * B := Nat.mul_pos (Nat.succ_pos _) hB_pos
        omega⟩
    let decode : Fin m → Fin (n * B + 1) → Fin (2 ^ (ℓ + 1)) → Fin (m + 1) :=
      fun i outVal t =>
        let v := outVal.1 - 1 - (qIdxPrev i).1 * B
        if ht : t.1 < 2 ^ ℓ then
          decodePrev i ⟨min n (v / (n + 1)), by omega⟩ ⟨t.1, ht⟩
        else
          decodePrev i ⟨min n (v % (n + 1)), by omega⟩ ⟨t.1 - 2 ^ ℓ, by have := t.2; omega⟩
    refine ⟨qIdx, decode, fun xs i => ?_⟩
    funext t
    let xsL : Fin (2 ^ ℓ) → Fin m → Bool :=
      fun k => xs ⟨k.1, by have := k.2; omega⟩
    let xsR : Fin (2 ^ ℓ) → Fin m → Bool :=
      fun k => xs ⟨2 ^ ℓ + k.1, by have := k.2; omega⟩
    let leftVec := iterPredReduce m ℓ xsL
    let rightVec := iterPredReduce m ℓ xsR
    obtain ⟨hdiv, hmod⟩ := concatTensorPrefix_predMap_eq leftVec rightVec (qIdxPrev i)
    have hL_val : (⟨min n (((predMap (concatTensorPrefix leftVec rightVec) (qIdx i)).1 - 1 -
          (qIdxPrev i).1 * B) / (n + 1)), by omega⟩ : Fin (n + 1)) =
        predMap leftVec (qIdxPrev i) := by
      apply Fin.ext
      change min n (((predMap (concatTensorPrefix leftVec rightVec) _).1 - 1 -
        (qIdxPrev i).1 * B) / (n + 1)) = (predMap leftVec (qIdxPrev i)).1
      rw [hdiv, Nat.min_eq_right (Nat.le_of_lt_succ (predMap leftVec (qIdxPrev i)).2)]
    have hR_val : (⟨min n (((predMap (concatTensorPrefix leftVec rightVec) (qIdx i)).1 - 1 -
          (qIdxPrev i).1 * B) % (n + 1)), by omega⟩ : Fin (n + 1)) =
        predMap rightVec (qIdxPrev i) := by
      apply Fin.ext
      change min n (((predMap (concatTensorPrefix leftVec rightVec) _).1 - 1 -
        (qIdxPrev i).1 * B) % (n + 1)) = (predMap rightVec (qIdxPrev i)).1
      rw [hmod, Nat.min_eq_right (Nat.le_of_lt_succ (predMap rightVec (qIdxPrev i)).2)]
    change decode i (predMap (concatTensorPrefix leftVec rightVec) (qIdx i)) t = predMap (xs t) i
    dsimp only [decode]
    by_cases ht : t.1 < 2 ^ ℓ
    · simp only [ht, ↓reduceDIte, hL_val]
      have hrec := congrFun (hPrev xsL i) ⟨t.1, ht⟩
      simpa [xsL, Fin.eta] using hrec
    · simp only [ht, ↓reduceDIte, hR_val]
      have ht_bound : t.1 < 2 ^ (ℓ + 1) := t.2
      have hrec := congrFun (hPrev xsR i) ⟨t.1 - 2 ^ ℓ, by omega⟩
      have hfin : (⟨2 ^ ℓ + (t.1 - 2 ^ ℓ), by omega⟩ : Fin (2 ^ (ℓ + 1))) = t :=
        Fin.ext (by dsimp; omega)
      simpa [xsR, hfin] using hrec

/-! ### 3. Reducing `CMPred` Columns to Multi-Instance `Pred` -/

/-- Encode row `r'` of a `CMIn` matrix `M : Fin r → Fin m → CMIn` as two Boolean bitvectors:
- parity `false` marks whether `M r' j = .hatStar` (`1` iff `.hatStar`),
- parity `true` marks whether `M r' j = .hatO` (`1` iff `.hatO`).
The non-dash indicator is `b₀ || b₁` and its predecessor position determines `cmPred M r' j`. -/
@[expose]
def cmInToPredPair {r m : ℕ} (M : Fin r → Fin m → CMIn) (r' : Fin r) (b : Bool) : Fin m → Bool :=
  fun j => if b then M r' j == .hatO else M r' j == .hatStar

/-- Embed `r` rows of `CMIn` into `2 ^ (Nat.clog 2 (2 * r))` binary `Pred` instances of length
`m` by pairing `.hatStar`/`.hatO` indicators for each row and padding unused rows with `false`. -/
@[expose]
def cmInToPredBatch {r m : ℕ} (M : Fin r → Fin m → CMIn) :
    Fin (2 ^ Nat.clog 2 (2 * r)) → Fin m → Bool :=
  fun t j =>
    if hr : t.1 / 2 < r then cmInToPredPair M ⟨t.1 / 2, hr⟩ (decide (t.1 % 2 = 1)) j else false

/-- Recover the full column `j` (`Fin r → CMOut`) of `cmPred M` from the tuple of `Pred`
responses `(predMap (xs ·) j)` of `xs := cmInToPredBatch M`. -/
@[expose]
def decodeCMColFromPreds (r m : ℕ) (j : Fin m)
    (vals : Fin (2 ^ Nat.clog 2 (2 * r)) → Fin (m + 1)) : Fin r → CMOut :=
  fun r' =>
    let idx0 : ℕ := 2 * r'.1
    let idx1 : ℕ := 2 * r'.1 + 1
    let h0 : idx0 < 2 ^ Nat.clog 2 (2 * r) :=
      lt_of_lt_of_le (by omega : 2 * r'.1 < 2 * r) (Nat.le_pow_clog (by norm_num) (2 * r))
    let h1 : idx1 < 2 ^ Nat.clog 2 (2 * r) :=
      lt_of_lt_of_le (by omega : 2 * r'.1 + 1 < 2 * r) (Nat.le_pow_clog (by norm_num) (2 * r))
    let pStar := (vals ⟨idx0, h0⟩).1
    let pO := (vals ⟨idx1, h1⟩).1
    if pStar = j.1 + 1 then .hatStar
    else if pO = j.1 + 1 then .hatO
    else if pO < pStar then .star
    else .O

/-- Pointwise correctness of `decodeCMColFromPreds` on `cmInToPredBatch M`. -/
theorem decodeCMColFromPreds_eq {r m : ℕ} (M : Fin r → Fin m → CMIn) (j : Fin m) :
    decodeCMColFromPreds r m j (fun t => predMap (cmInToPredBatch M t) j) =
      fun r' => cmPred M r' j := by
  funext r'
  let ℓ := Nat.clog 2 (2 * r)
  have h2r_le : 2 * r ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num) (2 * r)
  let idx0 : Fin (2 ^ ℓ) := ⟨2 * r'.1, lt_of_lt_of_le (by omega) h2r_le⟩
  let idx1 : Fin (2 ^ ℓ) := ⟨2 * r'.1 + 1, lt_of_lt_of_le (by omega) h2r_le⟩
  have h0_eq : cmInToPredBatch M idx0 = fun k => decide (M r' k = .hatStar) := by
    funext k
    have hdiv : idx0.1 / 2 = r'.1 := by dsimp [idx0]; omega
    have hmod : idx0.1 % 2 = 0 := by dsimp [idx0]; omega
    simp only [cmInToPredBatch, hdiv, r'.2, ↓reduceDIte, cmInToPredPair, hmod]
    simp [Fin.eta]
    cases M r' k <;> rfl
  have h1_eq : cmInToPredBatch M idx1 = fun k => decide (M r' k = .hatO) := by
    funext k
    have hdiv : idx1.1 / 2 = r'.1 := by dsimp [idx1]; omega
    have hmod : idx1.1 % 2 = 1 := by dsimp [idx1]; omega
    simp only [cmInToPredBatch, hdiv, r'.2, ↓reduceDIte, cmInToPredPair, hmod]
    simp [Fin.eta]
    cases M r' k <;> rfl
  let S_star := Finset.univ.filter fun k : Fin m => k ≤ j ∧ M r' k = .hatStar
  let S_O := Finset.univ.filter fun k : Fin m => k ≤ j ∧ M r' k = .hatO
  have hpStar_def : predMap (cmInToPredBatch M idx0) j =
      if hS : S_star.Nonempty then ⟨(S_star.max' hS).1 + 1, Nat.succ_lt_succ (S_star.max' hS).2⟩
      else 0 := by
    rw [predMap_apply, h0_eq]
    simp [S_star]
  have hpO_def : predMap (cmInToPredBatch M idx1) j =
      if hS : S_O.Nonempty then ⟨(S_O.max' hS).1 + 1, Nat.succ_lt_succ (S_O.max' hS).2⟩
      else 0 := by
    rw [predMap_apply, h1_eq]
    simp [S_O]
  dsimp only [decodeCMColFromPreds]
  change (if (predMap (cmInToPredBatch M idx0) j).1 = j.1 + 1 then CMOut.hatStar
    else if (predMap (cmInToPredBatch M idx1) j).1 = j.1 + 1 then .hatO
    else if (predMap (cmInToPredBatch M idx1) j).1 < (predMap (cmInToPredBatch M idx0) j).1 then
      .star
    else .O) = cmPred M r' j
  cases hM : M r' j
  · -- M r' j = .dash
    let S := Finset.univ.filter fun k : Fin m => k < j ∧ M r' k ≠ .dash
    rw [cmPred_of_dash _ _ _ hM]
    have hstar_ne : (predMap (cmInToPredBatch M idx0) j).1 ≠ j.1 + 1 := by
      rw [hpStar_def]
      split_ifs with hS
      · have hm := Finset.mem_filter.mp (Finset.max'_mem S_star hS)
        have hlt : S_star.max' hS < j :=
          lt_of_le_of_ne hm.2.1 (fun heq => by rw [heq, hM] at hm; cases hm.2.2)
        have : (S_star.max' hS).1 < j.1 := hlt
        change (S_star.max' hS).1 + 1 ≠ j.1 + 1
        omega
      · simp
    have hO_ne : (predMap (cmInToPredBatch M idx1) j).1 ≠ j.1 + 1 := by
      rw [hpO_def]
      split_ifs with hS
      · have hm := Finset.mem_filter.mp (Finset.max'_mem S_O hS)
        have hlt : S_O.max' hS < j :=
          lt_of_le_of_ne hm.2.1 (fun heq => by rw [heq, hM] at hm; cases hm.2.2)
        have : (S_O.max' hS).1 < j.1 := hlt
        change (S_O.max' hS).1 + 1 ≠ j.1 + 1
        omega
      · simp
    rw [ite_eq_right hstar_ne, ite_eq_right hO_ne]
    by_cases hS : S.Nonempty
    · rw [dite_eq_left hS]
      have hm := Finset.mem_filter.mp (Finset.max'_mem S hS)
      cases hmax : M r' (S.max' hS)
      · exact absurd hmax hm.2.2
      · -- M r' (S.max' hS) = .hatO
        have hmax_mem_O : S.max' hS ∈ S_O :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2.1.le, hmax⟩
        have hO_ne' : S_O.Nonempty := ⟨S.max' hS, hmax_mem_O⟩
        have hle_O : (S.max' hS).1 + 1 ≤ (predMap (cmInToPredBatch M idx1) j).1 := by
          rw [hpO_def, dite_eq_left hO_ne']
          exact Nat.succ_le_succ (Finset.le_max' S_O _ hmax_mem_O)
        have hstar_lt : (predMap (cmInToPredBatch M idx0) j).1 < (S.max' hS).1 + 1 := by
          rw [hpStar_def]
          split_ifs with hSs
          · have hms := Finset.mem_filter.mp (Finset.max'_mem S_star hSs)
            have hlt_j : S_star.max' hSs < j :=
              lt_of_le_of_ne hms.2.1 (fun heq => by rw [heq, hM] at hms; cases hms.2.2)
            have hmemS : S_star.max' hSs ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_j, by simp [hms.2.2]⟩
            have hle_s := Finset.le_max' S _ hmemS
            have hne_s : S_star.max' hSs ≠ S.max' hS := fun heq => by
              rw [heq, hmax] at hms; cases hms.2.2
            have : S_star.max' hSs < S.max' hS := lt_of_le_of_ne hle_s hne_s
            change (S_star.max' hSs).1 + 1 < (S.max' hS).1 + 1
            omega
          · simp
        rw [ite_eq_right (by omega)]
        simp
      · -- M r' (S.max' hS) = .hatStar
        have hmax_mem_star : S.max' hS ∈ S_star :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2.1.le, hmax⟩
        have hS_star_ne : S_star.Nonempty := ⟨S.max' hS, hmax_mem_star⟩
        have hle_star : (S.max' hS).1 + 1 ≤ (predMap (cmInToPredBatch M idx0) j).1 := by
          rw [hpStar_def, dite_eq_left hS_star_ne]
          exact Nat.succ_le_succ (Finset.le_max' S_star _ hmax_mem_star)
        have hO_lt : (predMap (cmInToPredBatch M idx1) j).1 < (S.max' hS).1 + 1 := by
          rw [hpO_def]
          split_ifs with hSo
          · have hmo := Finset.mem_filter.mp (Finset.max'_mem S_O hSo)
            have hlt_j : S_O.max' hSo < j :=
              lt_of_le_of_ne hmo.2.1 (fun heq => by rw [heq, hM] at hmo; cases hmo.2.2)
            have hmemS : S_O.max' hSo ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_j, by simp [hmo.2.2]⟩
            have hle_o := Finset.le_max' S _ hmemS
            have hne_o : S_O.max' hSo ≠ S.max' hS := fun heq => by
              rw [heq, hmax] at hmo; cases hmo.2.2
            have : S_O.max' hSo < S.max' hS := lt_of_le_of_ne hle_o hne_o
            change (S_O.max' hSo).1 + 1 < (S.max' hS).1 + 1
            omega
          · simp
        rw [ite_eq_left (by omega)]
        simp
    · rw [dite_eq_right hS]
      have hstar0 : (predMap (cmInToPredBatch M idx0) j).1 = 0 := by
        rw [hpStar_def]
        split_ifs with hSs
        · have hms := Finset.mem_filter.mp (Finset.max'_mem S_star hSs)
          have hlt_j : S_star.max' hSs < j :=
            lt_of_le_of_ne hms.2.1 (fun heq => by rw [heq, hM] at hms; cases hms.2.2)
          exact absurd ⟨S_star.max' hSs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_j,
            by simp [hms.2.2]⟩⟩ hS
        · simp
      rw [ite_eq_right (by omega)]
  · -- M r' j = .hatO
    rw [cmPred_of_hatO _ _ _ hM]
    have hstar_ne : (predMap (cmInToPredBatch M idx0) j).1 ≠ j.1 + 1 := by
      rw [hpStar_def]
      split_ifs with hS
      · have hm := Finset.mem_filter.mp (Finset.max'_mem S_star hS)
        have hlt : S_star.max' hS < j :=
          lt_of_le_of_ne hm.2.1 (fun heq => by rw [heq, hM] at hm; cases hm.2.2)
        have : (S_star.max' hS).1 < j.1 := hlt
        change (S_star.max' hS).1 + 1 ≠ j.1 + 1
        omega
      · simp
    have hO_eq : (predMap (cmInToPredBatch M idx1) j).1 = j.1 + 1 := by
      have hj_mem : j ∈ S_O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hM⟩
      have hS_ne : S_O.Nonempty := ⟨j, hj_mem⟩
      rw [hpO_def, dite_eq_left hS_ne]
      have hmax : S_O.max' hS_ne = j :=
        le_antisymm (Finset.max'_le S_O hS_ne j fun k hk => (Finset.mem_filter.mp hk).2.1)
          (Finset.le_max' S_O j hj_mem)
      change (S_O.max' hS_ne).1 + 1 = j.1 + 1
      rw [hmax]
    rw [ite_eq_right hstar_ne, ite_eq_left hO_eq]
  · -- M r' j = .hatStar
    rw [cmPred_of_hatStar _ _ _ hM]
    have hstar_eq : (predMap (cmInToPredBatch M idx0) j).1 = j.1 + 1 := by
      have hj_mem : j ∈ S_star := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hM⟩
      have hS_ne : S_star.Nonempty := ⟨j, hj_mem⟩
      rw [hpStar_def, dite_eq_left hS_ne]
      have hmax : S_star.max' hS_ne = j :=
        le_antisymm (Finset.max'_le S_star hS_ne j fun k hk => (Finset.mem_filter.mp hk).2.1)
          (Finset.le_max' S_star j hj_mem)
      change (S_star.max' hS_ne).1 + 1 = j.1 + 1
      rw [hmax]
    rw [ite_eq_left hstar_eq]

/-- **Reducing `CMPred` to `Pred`** (Section 6): for `0 < m` and `r`, setting
`ℓ = Nat.clog 2 (2 * r)` and `N = iterPredLen m ℓ`, there exist an encoding
`encode : (Fin r → Fin m → CMIn) → Fin N → Bool`, a 1-coordinate query map
`qIdx : Fin m → Fin N`, and a local decoder `decode : Fin m → Fin (N + 1) → Fin r → CMOut`
such that for every matrix `M : Fin r → Fin m → CMIn` and column `j : Fin m`, the single
`Pred` answer `predMap (encode M) (qIdx j)` determines column `j` of `cmPred M`. -/
theorem cmPred_to_predMap_reduces {r m : ℕ} (hm : 0 < m) :
    let N := iterPredLen m (Nat.clog 2 (2 * r))
    ∃ (encode : (Fin r → Fin m → CMIn) → Fin N → Bool)
      (qIdx : Fin m → Fin N)
      (decode : Fin m → Fin (N + 1) → Fin r → CMOut),
      ∀ (M : Fin r → Fin m → CMIn) (j : Fin m),
        decode j (predMap (encode M) (qIdx j)) = fun r' => cmPred M r' j := by
  let ℓ := Nat.clog 2 (2 * r)
  obtain ⟨qIdx, decodePred, hrec⟩ := iterPredReduce_recovers hm ℓ
  refine ⟨fun M => iterPredReduce m ℓ (cmInToPredBatch M), qIdx,
    fun j v => decodeCMColFromPreds r m j (decodePred j v),
    fun M j => ?_⟩
  dsimp only
  have h1 := hrec (cmInToPredBatch M) j
  rw [h1]
  exact decodeCMColFromPreds_eq M j

/-- **Forest-sampler transfer for `CMPred` → `Pred`**: any depth-`q` forest `f` over word size
`w` targeting `Pred(encode Π)` of length `N = iterPredLen m (Nat.clog 2 (2 * r))` transfers
to a depth-`q` forest `f'` for `cmPred` of the same depth `q` and at most the same statistical
distance from `cmPredPMF r m w hw`. -/
theorem cmPred_depthQForest_transfer {r m w q : ℕ} (hw : 1 ≤ w) (hm : 0 < m) :
    let N := iterPredLen m (Nat.clog 2 (2 * r))
    ∃ (encode : (Fin r → Fin m → CMIn) → Fin N → Bool),
      ∀ (f : DepthQForest N w (Fin (N + 1)) q),
        ∃ (f' : DepthQForest m w (Fin r → CMOut) q),
          dist (f'.outputPMF.map fun out i j => out j i) (cmPredPMF r m w hw) ≤
            dist f.outputPMF ((piPMF r m w hw).map fun M => predMap (encode M)) := by
  let ℓ := Nat.clog 2 (2 * r)
  let N := iterPredLen m ℓ
  obtain ⟨qIdx, decodePred, hrec⟩ := iterPredReduce_recovers hm ℓ
  let encode : (Fin r → Fin m → CMIn) → Fin N → Bool :=
    fun M => iterPredReduce m ℓ (cmInToPredBatch M)
  let decode : Fin m → Fin (N + 1) → Fin r → CMOut :=
    fun j v => decodeCMColFromPreds r m j (decodePred j v)
  have hcol : ∀ (M : Fin r → Fin m → CMIn) (j : Fin m),
      decode j (predMap (encode M) (qIdx j)) = fun r' => cmPred M r' j := by
    intro M j
    dsimp only [decode, encode]
    rw [hrec (cmInToPredBatch M) j]
    exact decodeCMColFromPreds_eq M j
  refine ⟨encode, fun f => ?_⟩
  let f' : DepthQForest m w (Fin r → CMOut) q :=
    { trees := fun j => dtreeMap (decode j) (f.trees (qIdx j))
      depth_le := fun j => (dtreeMap_depth_le _ _).trans (f.depth_le (qIdx j)) }
  refine ⟨f', ?_⟩
  let post : (Fin N → Fin (N + 1)) → (Fin r → Fin m → CMOut) :=
    fun out i j => decode j (out (qIdx j)) i
  have hL : (f'.outputPMF.map fun out i j => out j i) = f.outputPMF.map post := by
    let s := max f.supportBound f'.supportBound
    rw [f'.outputPMF_eq_map_uniform (le_max_right _ _),
      f.outputPMF_eq_map_uniform (le_max_left _ _), PMF.map_comp, PMF.map_comp]
    congr 1
    funext x i j
    simp [f', post, DepthQForest.eval_apply]
  have hR : ((piPMF r m w hw).map fun M => predMap (encode M)).map post =
      cmPredPMF r m w hw := by
    rw [PMF.map_comp]
    change (piPMF r m w hw).map (fun M i j => decode j (predMap (encode M) (qIdx j)) i) =
      cmPredPMF r m w hw
    have hfun : (fun M i j => decode j (predMap (encode M) (qIdx j)) i) = cmPred := by
      funext M i j
      exact congrFun (hcol M j) i
    rw [hfun]
    rfl
  rw [hL, ← hR]
  exact dist_map_le _ _ post

end Papers.lipics_ccc_2023_26
