module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Executable Polynomial-Time Gauss–Jordan Elimination over `ZMod p`

This module defines `zmodGaussSolve`, an executable Gauss–Jordan linear solver over prime finite
fields `ZMod p` using modular exponentiation `powMod p a (p - 2)`, together with:

* `zmodGaussSolve_spec`: soundness and completeness (`det ≠ 0 ↔ isSome`, plus exact solution).
* `computableInPolyTime_zmodGaussSolve`: certified polynomial-time computability.
-/

public section

namespace Papers.arxiv_2307_03529

open Cslib Turing Turing.MultiTapeTM
open scoped BigOperators Matrix

/-! ### Part 2: Executable Gauss–Jordan Elimination over `ZMod p` -/

section ZModGauss

private def zmodInv (p a : ℕ) : ℕ :=
  powMod p a (p - 2)

private theorem zmodInv_spec {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : (a : ZMod p) ≠ 0) :
    ((zmodInv p a : ZMod p)) * (a : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  unfold zmodInv
  have hpow : powMod p a (p - 2) = a ^ (p - 2) % p := powMod_of_ne_zero hp.ne_zero a (p - 2)
  rw [hpow, ZMod.natCast_mod, Nat.cast_pow, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one ha

private theorem zmodInv_lt {p : ℕ} (hp : 0 < p) (a : ℕ) : zmodInv p a < p := by
  unfold zmodInv
  rw [powMod_of_ne_zero (by omega)]
  exact Nat.mod_lt _ hp

private def zmodRowStep (p t col : ℕ) (M : List (List ℕ)) : Option (List (List ℕ)) :=
  match ((List.range t).drop col).find? fun r ↦ decide (((M.getD r []).getD col 0) % p ≠ 0) with
  | none => none
  | some piv =>
    let rowPiv := M.getD piv []
    let rowCol := M.getD col []
    let swapped := (List.range t).map fun r ↦
      if r = col then rowPiv else if r = piv then rowCol else M.getD r []
    let pivVal := (rowPiv.getD col 0) % p
    let inv := zmodInv p pivVal
    let normRow := (List.range (t + 1)).map fun c ↦ ((rowPiv.getD c 0) * inv) % p
    some ((List.range t).map fun r ↦
      if r = col then normRow
      else
        let cur := swapped.getD r []
        let factor := (cur.getD col 0) % p
        (List.range (t + 1)).map fun c ↦
          let curC := (cur.getD c 0) % p
          let subC := (factor * normRow.getD c 0) % p
          (curC + p - subC) % p)

/-- Executable Gauss–Jordan solver over `ZMod p` for a `t × t` system `A x = b` given as an
augmented `t × (t + 1)` table `M`. Returns `some sol` iff `A` is nonsingular over `ZMod p`, in
which case `sol` is the unique solution modulo `p`. -/
def zmodGaussSolve (p t : ℕ) (M : List (List ℕ)) : Option (List ℕ) :=
  let init : Option (List (List ℕ)) :=
    if p = 0 then none
    else some ((List.range t).map fun r ↦
      (List.range (t + 1)).map fun c ↦ ((M.getD r []).getD c 0) % p)
  let final := (List.range t).foldl
    (fun st col ↦ st.bind fun cur ↦ zmodRowStep p t col cur) init
  final.map fun R ↦ (List.range t).map fun r ↦ (R.getD r []).getD t 0

private def TableShape (p t : ℕ) (M : List (List ℕ)) : Prop :=
  M.length = t ∧ ∀ r ∈ M, r.length = t + 1 ∧ ∀ x ∈ r, x < p

/-- Entry `(r, c)` of a `t × (t + 1)` augmented elimination table `M`, interpreted in `ZMod p`. -/
@[expose] def TableEntry (p t : ℕ) (M : List (List ℕ)) (r : Fin t) (c : Fin (t + 1)) :
    ZMod p :=
  ((M.getD r.val []).getD c.val 0 : ZMod p)

/-- Coefficient `t × t` matrix extracted from the left block of an augmented table `M`. -/
@[expose] def TableMat (p t : ℕ) (M : List (List ℕ)) : Matrix (Fin t) (Fin t) (ZMod p) :=
  Matrix.of fun r c ↦ TableEntry p t M r c.castSucc

theorem tableMat_apply (p t : ℕ) (M : List (List ℕ)) (r c : Fin t) :
    TableMat p t M r c = ((M.getD r.val []).getD c.val 0 : ZMod p) := rfl

/-- Right-hand side length-`t` vector extracted from the last column of an augmented table `M`. -/
@[expose] def TableRhs (p t : ℕ) (M : List (List ℕ)) : Fin t → ZMod p :=
  fun r ↦ TableEntry p t M r (Fin.last t)

theorem tableRhs_apply (p t : ℕ) (M : List (List ℕ)) (r : Fin t) :
    TableRhs p t M r = ((M.getD r.val []).getD t 0 : ZMod p) := rfl

private def ReducedCols (p t k : ℕ) (M : List (List ℕ)) : Prop :=
  ∀ (r c : Fin t), c.val < k → TableEntry p t M r c.castSucc = if r = c then 1 else 0

private theorem zmod_sub_formula {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    (((a % p + p - b % p) % p : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  have hb : b % p < p := Nat.mod_lt b hp
  have hle : b % p ≤ a % p + p := by omega
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod, ZMod.natCast_mod]

private theorem zmodRowStep_some_spec {p t col : ℕ} (hp : p.Prime) (hcol : col < t)
    {M M' : List (List ℕ)} (_hsh : TableShape p t M) (hred : ReducedCols p t col M)
    (hstep : zmodRowStep p t col M = some M') :
    TableShape p t M' ∧
    ReducedCols p t (col + 1) M' ∧
    (∀ x : Fin t → ZMod p,
      TableMat p t M' *ᵥ x = TableRhs p t M' ↔ TableMat p t M *ᵥ x = TableRhs p t M) ∧
    (∀ x : Fin t → ZMod p, TableMat p t M' *ᵥ x = 0 ↔ TableMat p t M *ᵥ x = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  unfold zmodRowStep at hstep
  cases hfind : ((List.range t).drop col).find?
      (fun r ↦ decide (((M.getD r []).getD col 0) % p ≠ 0)) with
  | none => rw [hfind] at hstep; cases hstep
  | some piv =>
    rw [hfind] at hstep
    have hM'_eq := Option.some.inj hstep
    have hpiv_mem : piv ∈ (List.range t).drop col := List.mem_of_find?_eq_some hfind
    have hpiv_lt : piv < t := List.mem_range.mp (List.mem_of_mem_drop hpiv_mem)
    have hpiv_ge : col ≤ piv := by
      rw [List.mem_iff_getElem] at hpiv_mem
      rcases hpiv_mem with ⟨i, hi, heq⟩
      simp only [List.getElem_drop, List.getElem_range] at heq
      omega
    have hpiv_nz_nat : ((M.getD piv []).getD col 0) % p ≠ 0 := by
      have htest := List.find?_some hfind
      simpa using htest
    have hpiv_nz : (((M.getD piv []).getD col 0 % p : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hlt := Nat.mod_lt ((M.getD piv []).getD col 0) hp_pos
      exact hpiv_nz_nat (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
    let rowPiv := M.getD piv []
    let rowCol := M.getD col []
    let swapped := (List.range t).map fun r ↦
      if r = col then rowPiv else if r = piv then rowCol else M.getD r []
    let pivVal := (rowPiv.getD col 0) % p
    let inv := zmodInv p pivVal
    let normRow := (List.range (t + 1)).map fun c ↦ ((rowPiv.getD c 0) * inv) % p
    have hinv_mul : (inv : ZMod p) * (pivVal : ZMod p) = 1 := zmodInv_spec hp hpiv_nz
    have hinv_ne : (inv : ZMod p) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hinv_mul
      exact zero_ne_one hinv_mul
    have hget_M' : ∀ (r : Fin t) (c : Fin (t + 1)),
        TableEntry p t M' r c =
        if r.val = col then (inv : ZMod p) * TableEntry p t M ⟨piv, hpiv_lt⟩ c
        else
          let sRow : Fin t := if r.val = piv then ⟨col, hcol⟩ else r
          TableEntry p t M sRow c -
            TableEntry p t M sRow ⟨col, by omega⟩ * ((inv : ZMod p) *
              TableEntry p t M ⟨piv, hpiv_lt⟩ c) := by
      intro r c
      rw [← hM'_eq]
      unfold TableEntry
      have hr_get : ((List.range t).map fun r' ↦
          if r' = col then normRow
          else
            let cur := swapped.getD r' []
            let factor := (cur.getD col 0) % p
            (List.range (t + 1)).map fun c' ↦
              ((cur.getD c' 0) % p + p - (factor * normRow.getD c' 0) % p) % p).getD r.val [] =
          if r.val = col then normRow
          else
            let cur := swapped.getD r.val []
            let factor := (cur.getD col 0) % p
            (List.range (t + 1)).map fun c' ↦
              ((cur.getD c' 0) % p + p - (factor * normRow.getD c' 0) % p) % p := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.isLt]
        rfl
      rw [hr_get]
      have hnorm_c : (normRow.getD c.val 0 : ZMod p) =
          (inv : ZMod p) * ((rowPiv.getD c.val 0 : ℕ) : ZMod p) := by
        have hnc : normRow.getD c.val 0 = ((rowPiv.getD c.val 0) * inv) % p := by
          simp only [normRow, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range c.isLt, Option.map_some, Option.getD_some]
        rw [hnc, ZMod.natCast_mod, Nat.cast_mul, mul_comm]
      by_cases hrc : r.val = col
      · rw [ite_eq_left hrc, ite_eq_left hrc, hnorm_c]
      · rw [ite_eq_right hrc, ite_eq_right hrc]
        have hc_get : ((List.range (t + 1)).map fun c' ↦
            (((swapped.getD r.val []).getD c' 0) % p + p -
              (((swapped.getD r.val []).getD col 0) % p * normRow.getD c' 0) % p) % p).getD
              c.val 0 =
            (((swapped.getD r.val []).getD c.val 0) % p + p -
              (((swapped.getD r.val []).getD col 0) % p * normRow.getD c.val 0) % p) % p := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c.isLt]
          rfl
        rw [hc_get, zmod_sub_formula hp_pos, Nat.cast_mul, ZMod.natCast_mod, hnorm_c]
        have hsw_r : swapped.getD r.val [] =
            M.getD (if r.val = piv then col else r.val) [] := by
          simp only [swapped, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range r.isLt, Option.map_some, Option.getD_some, ite_eq_right hrc]
          split_ifs <;> rfl
        rw [hsw_r]
        by_cases hrp : r.val = piv <;> simp [hrp, rowPiv]
    have hsh' : TableShape p t M' := by
      rw [← hM'_eq]
      refine ⟨by simp, fun row hrow ↦ ?_⟩
      rcases List.mem_map.mp hrow with ⟨r, _, rfl⟩
      split_ifs
      · refine ⟨by simp, fun x hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        exact Nat.mod_lt _ hp_pos
      · refine ⟨by simp, fun x hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        exact Nat.mod_lt _ hp_pos
    have hred' : ReducedCols p t (col + 1) M' := by
      intro r c hc
      rw [hget_M' r c.castSucc]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
      · have hpiv_c : TableEntry p t M ⟨piv, hpiv_lt⟩ c.castSucc = 0 := by
          have := hred ⟨piv, hpiv_lt⟩ c hlt
          have hne : (⟨piv, hpiv_lt⟩ : Fin t) ≠ c := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simpa [hne] using this
        by_cases hrc : r.val = col
        · rw [ite_eq_left hrc, hpiv_c, mul_zero]
          have hne : r ≠ c := fun h ↦ by subst h; omega
          simp [hne]
        · rw [ite_eq_right hrc]
          dsimp only
          rw [hpiv_c, mul_zero, mul_zero, sub_zero]
          by_cases hrp : r.val = piv
          · rw [ite_eq_left hrp, hred ⟨col, hcol⟩ c hlt]
            have hne1 : (⟨col, hcol⟩ : Fin t) ≠ c := fun h ↦ by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            have hne2 : r ≠ c := fun h ↦ by subst h; omega
            simp [hne1, hne2]
          · rw [ite_eq_right hrp, hred r c hlt]
      · have hc_col : c = ⟨col, hcol⟩ := Fin.ext heq
        subst hc_col
        have hpiv_val : TableEntry p t M ⟨piv, hpiv_lt⟩ ⟨col, by omega⟩ = (pivVal : ZMod p) := by
          simp [TableEntry, pivVal, rowPiv, ZMod.natCast_mod]
        by_cases hrc : r.val = col
        · have hr_eq : r = ⟨col, hcol⟩ := Fin.ext hrc
          rw [ite_eq_left hrc, ite_eq_left hr_eq]
          change (inv : ZMod p) * TableEntry p t M ⟨piv, hpiv_lt⟩ ⟨col, by omega⟩ = 1
          rw [hpiv_val, hinv_mul]
        · have hr_ne : r ≠ ⟨col, hcol⟩ := fun h ↦ hrc (congrArg Fin.val h)
          rw [ite_eq_right hrc, ite_eq_right hr_ne]
          change TableEntry p t M _ ⟨col, by omega⟩ -
            TableEntry p t M _ ⟨col, by omega⟩ *
              ((inv : ZMod p) * TableEntry p t M ⟨piv, hpiv_lt⟩ ⟨col, by omega⟩) = 0
          rw [hpiv_val, hinv_mul, mul_one, sub_self]
    have hlin : ∀ (b_scale : ZMod p) (x : Fin t → ZMod p),
        (∀ r : Fin t, (TableMat p t M' *ᵥ x) r = b_scale * TableRhs p t M' r) ↔
        (∀ r : Fin t, (TableMat p t M *ᵥ x) r = b_scale * TableRhs p t M r) := by
      intro bs x
      have hrow_eq : ∀ r : Fin t,
          (TableMat p t M' *ᵥ x) r - bs * TableRhs p t M' r =
          if r.val = col then
            (inv : ZMod p) *
              ((TableMat p t M *ᵥ x) ⟨piv, hpiv_lt⟩ - bs * TableRhs p t M ⟨piv, hpiv_lt⟩)
          else
            let sRow : Fin t := if r.val = piv then ⟨col, hcol⟩ else r
            ((TableMat p t M *ᵥ x) sRow - bs * TableRhs p t M sRow) -
              TableEntry p t M sRow ⟨col, by omega⟩ *
                ((inv : ZMod p) *
                  ((TableMat p t M *ᵥ x) ⟨piv, hpiv_lt⟩ - bs * TableRhs p t M ⟨piv, hpiv_lt⟩)) := by
        intro r
        simp only [TableMat, TableRhs, Matrix.mulVec, dotProduct, Matrix.of_apply, hget_M']
        by_cases hrc : r.val = col
        · simp only [ite_eq_left hrc, mul_assoc]
          rw [← Finset.mul_sum]
          ring
        · simp only [ite_eq_right hrc, sub_mul, mul_assoc]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      constructor
      · intro h' r
        have hcol_zero :
            (TableMat p t M *ᵥ x) ⟨piv, hpiv_lt⟩ - bs * TableRhs p t M ⟨piv, hpiv_lt⟩ = 0 := by
          have h1 := hrow_eq ⟨col, hcol⟩
          simp only [↓reduceIte] at h1
          have h2 : (TableMat p t M' *ᵥ x) ⟨col, hcol⟩ - bs * TableRhs p t M' ⟨col, hcol⟩ = 0 :=
            sub_eq_zero.mpr (h' ⟨col, hcol⟩)
          rw [h2] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left hinv_ne
        by_cases hrp : r.val = piv
        · have : r = ⟨piv, hpiv_lt⟩ := Fin.ext hrp
          rw [this]
          exact sub_eq_zero.mp hcol_zero
        · by_cases hrc : r.val = col
          · have hr_eq : r = ⟨col, hcol⟩ := Fin.ext hrc
            have hpiv_ne_col : piv ≠ col := fun h ↦ hrp (hrc.trans h.symm)
            have h1 := hrow_eq ⟨piv, hpiv_lt⟩
            simp only [ite_eq_right hpiv_ne_col, ↓reduceIte, hcol_zero, mul_zero, sub_zero] at h1
            have h2 :
                (TableMat p t M' *ᵥ x) ⟨piv, hpiv_lt⟩ - bs * TableRhs p t M' ⟨piv, hpiv_lt⟩ = 0 :=
              sub_eq_zero.mpr (h' ⟨piv, hpiv_lt⟩)
            rw [h2] at h1
            rw [hr_eq]
            exact sub_eq_zero.mp h1.symm
          · have h1 := hrow_eq r
            simp only [ite_eq_right hrc, ite_eq_right hrp, hcol_zero, mul_zero, sub_zero] at h1
            have h2 : (TableMat p t M' *ᵥ x) r - bs * TableRhs p t M' r = 0 :=
              sub_eq_zero.mpr (h' r)
            rw [h2] at h1
            exact sub_eq_zero.mp h1.symm
      · intro h r
        have hsub0 : ∀ s : Fin t, (TableMat p t M *ᵥ x) s - bs * TableRhs p t M s = 0 :=
          fun s ↦ sub_eq_zero.mpr (h s)
        have h1 := hrow_eq r
        split_ifs at h1 <;>
          simp only [hsub0, mul_zero, sub_zero] at h1 <;>
          exact sub_eq_zero.mp h1
    refine ⟨hsh', hred', fun x ↦ ?_, fun x ↦ ?_⟩
    · have := hlin 1 x
      simpa only [one_mul, funext_iff] using this
    · have := hlin 0 x
      simpa only [zero_mul, funext_iff, Pi.zero_apply] using this

private theorem zmodRowStep_none_det_zero {p t col : ℕ} (hp : p.Prime) (hcol : col < t)
    {M : List (List ℕ)} (hred : ReducedCols p t col M)
    (hnone : zmodRowStep p t col M = none) :
    (TableMat p t M).det = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  unfold zmodRowStep at hnone
  cases hfind : ((List.range t).drop col).find?
      (fun r ↦ decide (((M.getD r []).getD col 0) % p ≠ 0)) with
  | some piv => rw [hfind] at hnone; cases hnone
  | none =>
    rw [List.find?_eq_none] at hfind
    have hzero : ∀ r : Fin t, col ≤ r.val → TableEntry p t M r ⟨col, by omega⟩ = 0 := by
      intro r hr
      have hr_mem : r.val ∈ (List.range t).drop col := by
        rw [List.mem_iff_getElem]
        refine ⟨r.val - col, by simp; omega, ?_⟩
        simp [List.getElem_drop, List.getElem_range]
        omega
      have htest := hfind r.val hr_mem
      simp only [decide_eq_true_eq, not_not] at htest
      unfold TableEntry
      rw [← ZMod.natCast_mod, htest, Nat.cast_zero]
    -- Construct a nonzero vector `v` in `Ker(TableMat p t M)`: `v(col) = 1`,
    -- `v(c) = -M[c, col]` for `c < col`.
    let v : Fin t → ZMod p := fun c ↦
      if c.val = col then 1
      else if c.val < col then -TableEntry p t M c ⟨col, by omega⟩
      else 0
    have hv_ne : v ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨col, hcol⟩
      simp [v] at this
    have hMv : TableMat p t M *ᵥ v = 0 := by
      funext r
      simp only [TableMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      by_cases hr : r.val < col
      · have hsplit : ∀ c : Fin t, TableEntry p t M r c.castSucc * v c =
            if c = r then -TableEntry p t M r ⟨col, by omega⟩
            else if c = ⟨col, hcol⟩ then TableEntry p t M r ⟨col, by omega⟩
            else 0 := by
          intro c
          by_cases hc : c.val < col
          · rw [hred r c hc]
            by_cases hcr : r = c
            · subst hcr
              have hne : r.val ≠ col := by omega
              simp [v, hr, hne]
            · have hne1 : c ≠ r := Ne.symm hcr
              have hne2 : c ≠ ⟨col, hcol⟩ := fun h ↦ by
                have hv := congrArg Fin.val h; dsimp at hv; omega
              simp [hcr, hne1, hne2]
          · by_cases hcc : c.val = col
            · have hceq : c = ⟨col, hcol⟩ := Fin.ext hcc
              subst hceq
              have hne : (⟨col, hcol⟩ : Fin t) ≠ r := fun h ↦ by
                have hv := congrArg Fin.val h; dsimp at hv; omega
              simp [v, hne]
            · have hne1 : c ≠ r := fun h ↦ by subst h; omega
              have hne2 : c ≠ ⟨col, hcol⟩ := fun h ↦ hcc (congrArg Fin.val h)
              simp [v, hc, hcc, hne1, hne2]
        simp_rw [hsplit]
        have hr_ne_col : r ≠ ⟨col, hcol⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        have hsum2 : ∑ x ∈ Finset.univ.erase r,
            (if x = ⟨col, hcol⟩ then TableEntry p t M r ⟨col, by omega⟩ else 0) =
            TableEntry p t M r ⟨col, by omega⟩ := by
          rw [Finset.sum_ite_eq']
          simp [hr_ne_col.symm]
        have hsum_all : (∑ c : Fin t,
            if c = r then -TableEntry p t M r ⟨col, by omega⟩
            else if c = ⟨col, hcol⟩ then TableEntry p t M r ⟨col, by omega⟩
            else 0) =
            -TableEntry p t M r ⟨col, by omega⟩ +
            ∑ x ∈ Finset.univ.erase r,
              (if x = ⟨col, hcol⟩ then TableEntry p t M r ⟨col, by omega⟩ else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ite_eq_left rfl]
          congr 1
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
        -- Simply prove the original sum directly:
        rw [hsum_all, hsum2, neg_add_cancel]
      · refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hc : c.val < col
        · rw [hred r c hc]
          have hne : r ≠ c := fun h ↦ hr (h ▸ hc)
          simp [hne]
        · by_cases hcc : c.val = col
          · have hceq : c = ⟨col, hcol⟩ := Fin.ext hcc
            subst hceq
            have hz := hzero r (Nat.le_of_not_lt hr)
            change TableEntry p t M r ⟨col, by omega⟩ * v ⟨col, hcol⟩ = 0
            rw [hz, zero_mul]
          · simp [v, hc, hcc]
    by_contra hdet
    have hu : IsUnit (TableMat p t M) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj := Matrix.mulVec_injective_of_isUnit hu
    have h0 : TableMat p t M *ᵥ (0 : Fin t → ZMod p) = 0 := Matrix.mulVec_zero _
    exact hv_ne (hinj (hMv.trans h0.symm))

/-- Correctness and completeness of `zmodGaussSolve` over `ZMod p` (`p` prime):
1. If `(TableMat p t M).det ≠ 0`, `zmodGaussSolve p t M` returns `some sol` with `sol.length = t`
   and `TableMat p t M *ᵥ (fun i ↦ sol.getD i.val 0) = TableRhs p t M`.
2. Conversely, if `zmodGaussSolve p t M = some sol`, then `(TableMat p t M).det ≠ 0` and
   `sol` solves `TableMat p t M *ᵥ x = TableRhs p t M`. -/
theorem zmodGaussSolve_spec {p t : ℕ} (hp : p.Prime) (M : List (List ℕ)) :
    ((TableMat p t M).det ≠ 0 ↔ (zmodGaussSolve p t M).isSome) ∧
    ∀ sol, zmodGaussSolve p t M = some sol →
      sol.length = t ∧ (∀ x ∈ sol, x < p) ∧
      TableMat p t M *ᵥ (fun i : Fin t ↦ (sol.getD i.val 0 : ZMod p)) = TableRhs p t M := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  let M₀ : List (List ℕ) :=
    (List.range t).map fun r ↦ (List.range (t + 1)).map fun c ↦ ((M.getD r []).getD c 0) % p
  have hM₀_entry :
      ∀ (r : Fin t) (c : Fin (t + 1)), TableEntry p t M₀ r c = TableEntry p t M r c := by
    intro r c
    unfold TableEntry
    simp only [M₀, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.isLt,
      List.getElem?_range c.isLt, Option.map_some, Option.getD_some, ZMod.natCast_mod]
  have hM₀_mat : TableMat p t M₀ = TableMat p t M := by
    ext r c; exact hM₀_entry r c.castSucc
  have hM₀_rhs : TableRhs p t M₀ = TableRhs p t M := by
    funext r; exact hM₀_entry r (Fin.last t)
  have hM₀_sh : TableShape p t M₀ := by
    refine ⟨by simp [M₀], fun row hrow ↦ ?_⟩
    rcases List.mem_map.mp hrow with ⟨r, _, rfl⟩
    refine ⟨by simp, fun x hx ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
    exact Nat.mod_lt _ hp_pos
  have hfold_inv : ∀ k ≤ t,
      let st := (List.range k).foldl
        (fun st col ↦ st.bind fun cur ↦ zmodRowStep p t col cur) (some M₀)
      match st with
      | none => (TableMat p t M).det = 0
      | some R =>
        TableShape p t R ∧ ReducedCols p t k R ∧
        (∀ x, TableMat p t R *ᵥ x = TableRhs p t R ↔ TableMat p t M *ᵥ x = TableRhs p t M) ∧
        (∀ x, TableMat p t R *ᵥ x = 0 ↔ TableMat p t M *ᵥ x = 0) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      refine ⟨hM₀_sh, fun _ c hc ↦ absurd hc (Nat.not_lt_zero _),
        fun x ↦ by rw [hM₀_mat, hM₀_rhs], fun x ↦ by rw [hM₀_mat]⟩
    | succ k ih =>
      have hk_lt : k < t := by omega
      have hih := ih (by omega)
      dsimp only at hih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases hst : (List.range k).foldl
          (fun st col ↦ st.bind fun cur ↦ zmodRowStep p t col cur) (some M₀) with
      | none =>
        rw [hst] at hih
        exact hih
      | some R =>
        rw [hst] at hih
        rcases hih with ⟨hshR, hredR, hiffR, hkerR⟩
        simp only [Option.bind_some]
        cases hstep : zmodRowStep p t k R with
        | none =>
          have hdetR : (TableMat p t R).det = 0 := zmodRowStep_none_det_zero hp hk_lt hredR hstep
          by_contra hdetM
          have huM : IsUnit (TableMat p t M) :=
            (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetM)
          have hinjM := Matrix.mulVec_injective_of_isUnit huM
          have hinjR : Function.Injective (TableMat p t R).mulVec := by
            intro u v huv
            have hsub : TableMat p t R *ᵥ (u - v) = 0 := by
              rw [Matrix.mulVec_sub, huv, sub_self]
            have hM0 : TableMat p t M *ᵥ (u - v) = 0 := (hkerR (u - v)).mp hsub
            have h0 : TableMat p t M *ᵥ (0 : Fin t → ZMod p) = 0 := Matrix.mulVec_zero _
            exact sub_eq_zero.mp (hinjM (hM0.trans h0.symm))
          have hdetR_ne : (TableMat p t R).det ≠ 0 := by
            have hr := (Matrix.rank_eq_card_iff_mulVec_injective (TableMat p t R)).mpr hinjR
            have hlt : ¬ (TableMat p t R).rank < t := by rw [hr, Fintype.card_fin]; omega
            intro hz
            have hrank_le : (TableMat p t R).rank ≤ t - 1 := by
              obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
              rw [Nat.succ_sub_one, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
              intro r c
              have hbij_r : Function.Bijective r :=
                Finite.injective_iff_bijective.mp r.injective
              have hbij_c : Function.Bijective c :=
                Finite.injective_iff_bijective.mp c.injective
              let er : Fin (t' + 1) ≃ Fin (t' + 1) := Equiv.ofBijective r hbij_r
              let ec : Fin (t' + 1) ≃ Fin (t' + 1) := Equiv.ofBijective c hbij_c
              have hsub : (TableMat p (t' + 1) R).submatrix r c =
                  ((TableMat p (t' + 1) R).submatrix ec ec).submatrix (er.trans ec.symm) id := by
                ext i j
                simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
                  id_eq]
                rfl
              rw [hsub, Matrix.det_permute, Matrix.det_submatrix_equiv_self, hz, mul_zero]
            omega
          exact hdetR_ne hdetR
        | some R' =>
          obtain ⟨hsh', hred', hiff', hker'⟩ := zmodRowStep_some_spec hp hk_lt hshR hredR hstep
          exact ⟨hsh', hred', fun x ↦ (hiff' x).trans (hiffR x),
            fun x ↦ (hker' x).trans (hkerR x)⟩
  have hfinal := hfold_inv t le_rfl
  dsimp only at hfinal
  cases hst : (List.range t).foldl
      (fun st col ↦ st.bind fun cur ↦ zmodRowStep p t col cur) (some M₀) with
  | none =>
    rw [hst] at hfinal
    have hnone_eq : zmodGaussSolve p t M = none := by
      unfold zmodGaussSolve
      simp only [ite_eq_right hp.ne_zero]
      change Option.map (fun R ↦ (List.range t).map fun r ↦ (R.getD r []).getD t 0)
        ((List.range t).foldl (fun st col ↦ st.bind fun cur ↦ zmodRowStep p t col cur)
          (some M₀)) = none
      rw [hst]
      rfl
    exact ⟨by simp [hfinal, hnone_eq], fun _ h ↦ by rw [hnone_eq] at h; cases h⟩
  | some R =>
    rw [hst] at hfinal
    rcases hfinal with ⟨hshR, hredR, hiffR, hkerR⟩
    have hR_one : TableMat p t R = 1 := by
      ext r c
      simpa [TableMat, Matrix.one_apply] using hredR r c c.isLt
    have hdetM_ne : (TableMat p t M).det ≠ 0 := by
      intro hdet0
      have hker_ne : ∃ x : Fin t → ZMod p, x ≠ 0 ∧ TableMat p t M *ᵥ x = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      rcases hker_ne with ⟨x, hxne, hMx⟩
      have hRx : TableMat p t R *ᵥ x = 0 := (hkerR x).mpr hMx
      rw [hR_one, Matrix.one_mulVec] at hRx
      exact hxne hRx
    have hsol_eq :
        zmodGaussSolve p t M = some ((List.range t).map fun r ↦ (R.getD r []).getD t 0) := by
      unfold zmodGaussSolve
      simp only [ite_eq_right hp.ne_zero]
      change Option.map (fun R ↦ (List.range t).map fun r ↦ (R.getD r []).getD t 0)
        ((List.range t).foldl (fun st col ↦ st.bind fun cur ↦ zmodRowStep p t col cur)
          (some M₀)) = _
      rw [hst]
      rfl
    refine ⟨by simp [hdetM_ne, hsol_eq], fun sol hsol ↦ ?_⟩
    rw [hsol_eq] at hsol
    have hse := Option.some.inj hsol
    subst hse
    refine ⟨by simp, fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      have hrt : r < t := List.mem_range.mp hr
      have hrm : R.getD r [] ∈ R := by
        have hltR : r < R.length := by rw [hshR.1]; exact hrt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltR, Option.getD_some]
        exact List.getElem_mem hltR
      have hrsh := hshR.2 _ hrm
      have hxm : (R.getD r []).getD t 0 ∈ R.getD r [] := by
        set row := R.getD r []
        have hltRow : t < row.length := by rw [hrsh.1]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltRow, Option.getD_some]
        exact List.getElem_mem hltRow
      exact hrsh.2 _ hxm
    · rw [← hiffR, hR_one, Matrix.one_mulVec]
      funext r
      simp only [TableRhs, TableEntry, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range r.isLt, Option.map_some, Option.getD_some, Fin.val_last]

private theorem computableInPolyTime_zmodRowStep :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ ↦ zmodRowStep q.1.1.1 q.1.1.2 q.2 q.1.2)
      (encPair (encPair (encPair encNat encUnary) (encList (encList encNat))) encUnary)
      (encOption (encList (encList encNat))) := by
  let encS := encPair (encPair (encPair encNat encUnary) (encList (encList encNat))) encUnary
  have hq := ComputableInPolyTime.id' (encIn := encS)
  have hp := hq.fst'.fst'.fst'
  have ht := hq.fst'.fst'.snd'
  have hM := hq.fst'.snd'
  have hcol := hq.snd'
  have hdrop := ComputableInPolyTime.listDropWithInput
    (ComputableInPolyTime.range.comp ht) hcol
  let pivTest : (((ℕ × ℕ) × List (List ℕ)) × ℕ) → ℕ → Bool := fun q r ↦
    decide (((q.1.2.getD r []).getD q.2 0) % q.1.1.1 ≠ 0)
  have hpivTest : ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ ↦ pivTest a.1 a.2)
      (encPair encS encUnary) encBool := by
    let encA := encPair encS encUnary
    have ha := ComputableInPolyTime.id' (encIn := encA)
    have hrow := ComputableInPolyTime.listGetDWithInput (hM.comp ha.fst') ha.snd' []
    have hentry := ComputableInPolyTime.listGetDWithInput hrow (hcol.comp ha.fst') 0
    have hmod := ComputableInPolyTime.binary_mod.comp (hentry.prod (hp.comp ha.fst'))
    have h0 := ComputableInPolyTime.decide_eq' hmod (ComputableInPolyTime.const 0)
    have hnot := ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) Bool.not
    exact (hnot.comp h0).of_enc_eq fun a ↦ by
      simp [pivTest]
  have hfind := ComputableInPolyTime.findWithInput (test := pivTest) hdrop hpivTest
  let elimBody : (((ℕ × ℕ) × List (List ℕ)) × ℕ) → ℕ → Option (List (List ℕ)) := fun q piv ↦
    let p := q.1.1.1
    let t := q.1.1.2
    let M := q.1.2
    let col := q.2
    let rowPiv := M.getD piv []
    let rowCol := M.getD col []
    let swapped := (List.range t).map fun r ↦
      if r = col then rowPiv else if r = piv then rowCol else M.getD r []
    let inv := zmodInv p ((rowPiv.getD col 0) % p)
    let normRow := (List.range (t + 1)).map fun c ↦ ((rowPiv.getD c 0) * inv) % p
    some ((List.range t).map fun r ↦
      if r = col then normRow
      else
        let cur := swapped.getD r []
        let factor := (cur.getD col 0) % p
        (List.range (t + 1)).map fun c ↦
          ((cur.getD c 0) % p + p - (factor * normRow.getD c 0) % p) % p)
  have hbody : ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ ↦ elimBody a.1 a.2)
      (encPair encS encUnary) (encOption (encList (encList encNat))) := by
    let encA := encPair encS encUnary
    have ha := ComputableInPolyTime.id' (encIn := encA)
    have hpA := hp.comp ha.fst'
    have htA := ht.comp ha.fst'
    have hMA := hM.comp ha.fst'
    have hcolA := hcol.comp ha.fst'
    have hpivA := ha.snd'
    have hrowPiv := ComputableInPolyTime.listGetDWithInput hMA hpivA []
    have hrowCol := ComputableInPolyTime.listGetDWithInput hMA hcolA []
    have hrangeT := ComputableInPolyTime.range.comp htA
    have hrangeT1 := ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add.comp (htA.prod (ComputableInPolyTime.const 1)))
    let swapRow : ((((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ) → ℕ → List ℕ := fun a r ↦
      if r = a.1.2 then a.1.1.2.getD a.2 []
      else if r = a.2 then a.1.1.2.getD a.1.2 []
      else a.1.1.2.getD r []
    have hswapRow : ComputableInPolyTime
        (fun b : (((((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ) × ℕ) ↦ swapRow b.1 b.2)
        (encPair encA encUnary) (encList encNat) := by
      have hb := ComputableInPolyTime.id' (encIn := encPair encA encUnary)
      have hc1 := ComputableInPolyTime.unary_eq' hb.snd' (hcolA.comp hb.fst')
      have hc2 := ComputableInPolyTime.unary_eq' hb.snd' (hpivA.comp hb.fst')
      have helse := hc2.ite_decide (hrowCol.comp hb.fst')
        (ComputableInPolyTime.listGetDWithInput (hMA.comp hb.fst') hb.snd' [])
      exact (hc1.ite_decide (hrowPiv.comp hb.fst') helse).of_enc_eq fun _ ↦ rfl
    have hswapped := ComputableInPolyTime.mapWithInput (f := swapRow) hrangeT hswapRow
    have hpivVal := ComputableInPolyTime.binary_mod.comp
      ((ComputableInPolyTime.listGetDWithInput hrowPiv hcolA 0).prod hpA)
    have hpSub2 := ComputableInPolyTime.binary_sub' hpA (ComputableInPolyTime.const 2)
    have hinv : ComputableInPolyTime
        (fun a : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ ↦
          zmodInv a.1.1.1.1 ((a.1.1.2.getD a.2 []).getD a.1.2 0 % a.1.1.1.1)) encA encNat :=
      computableInPolyTime_powMod hpA hpivVal hpSub2
    let normEntry : ((((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ) → ℕ → ℕ := fun a c ↦
      ((a.1.1.2.getD a.2 []).getD c 0 *
        zmodInv a.1.1.1.1 ((a.1.1.2.getD a.2 []).getD a.1.2 0 % a.1.1.1.1)) % a.1.1.1.1
    have hnormEntry : ComputableInPolyTime
        (fun b : (((((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ) × ℕ) ↦ normEntry b.1 b.2)
        (encPair encA encUnary) encNat := by
      have hb := ComputableInPolyTime.id' (encIn := encPair encA encUnary)
      have hent := ComputableInPolyTime.listGetDWithInput (hrowPiv.comp hb.fst') hb.snd' 0
      exact ComputableInPolyTime.binary_mod.comp
        ((ComputableInPolyTime.binary_mul' hent (hinv.comp hb.fst')).prod (hpA.comp hb.fst'))
    have hnormRow := ComputableInPolyTime.mapWithInput (f := normEntry) hrangeT1 hnormEntry
    let outRow : ((((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ) → ℕ → List ℕ := fun a r ↦
      if r = a.1.2 then (List.range (a.1.1.1.2 + 1)).map (normEntry a)
      else
        let cur := ((List.range a.1.1.1.2).map (swapRow a)).getD r []
        let factor := (cur.getD a.1.2 0) % a.1.1.1.1
        (List.range (a.1.1.1.2 + 1)).map fun c ↦
          ((cur.getD c 0) % a.1.1.1.1 + a.1.1.1.1 -
            (factor * ((List.range (a.1.1.1.2 + 1)).map (normEntry a)).getD c 0) % a.1.1.1.1) %
            a.1.1.1.1
    have houtRow : ComputableInPolyTime
        (fun b : (((((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ) × ℕ) ↦ outRow b.1 b.2)
        (encPair encA encUnary) (encList encNat) := by
      let encB := encPair encA encUnary
      have hb := ComputableInPolyTime.id' (encIn := encB)
      have hcEq := ComputableInPolyTime.unary_eq' hb.snd' (hcolA.comp hb.fst')
      have hcur := ComputableInPolyTime.listGetDWithInput (hswapped.comp hb.fst') hb.snd' []
      have hfac := ComputableInPolyTime.binary_mod.comp
        ((ComputableInPolyTime.listGetDWithInput hcur (hcolA.comp hb.fst') 0).prod
          (hpA.comp hb.fst'))
      let elimCell : ((((((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ) × ℕ)) → ℕ → ℕ := fun b c ↦
        let p := b.1.1.1.1.1
        let cur := ((List.range b.1.1.1.1.2).map (swapRow b.1)).getD b.2 []
        let factor := (cur.getD b.1.1.2 0) % p
        let nr := (List.range (b.1.1.1.1.2 + 1)).map (normEntry b.1)
        ((cur.getD c 0) % p + p - (factor * nr.getD c 0) % p) % p
      have helimCell : ComputableInPolyTime
          (fun d : (((((((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ) × ℕ)) × ℕ) ↦ elimCell d.1 d.2)
          (encPair encB encUnary) encNat := by
        have hd := ComputableInPolyTime.id' (encIn := encPair encB encUnary)
        have hpD := hpA.comp (hb.fst'.comp hd.fst')
        have hcurC := ComputableInPolyTime.binary_mod.comp
          ((ComputableInPolyTime.listGetDWithInput (hcur.comp hd.fst') hd.snd' 0).prod hpD)
        have hnrC := ComputableInPolyTime.listGetDWithInput
          ((hnormRow.comp hb.fst').comp hd.fst') hd.snd' 0
        have hsubC := ComputableInPolyTime.binary_mod.comp
          ((ComputableInPolyTime.binary_mul' (hfac.comp hd.fst') hnrC).prod hpD)
        have hadd := ComputableInPolyTime.binary_add' hcurC hpD
        have hdiff := ComputableInPolyTime.binary_sub' hadd hsubC
        exact ComputableInPolyTime.binary_mod.comp (hdiff.prod hpD)
      have hother := ComputableInPolyTime.mapWithInput (f := elimCell)
        (hrangeT1.comp hb.fst') helimCell
      exact (hcEq.ite_decide (hnormRow.comp hb.fst') hother).of_enc_eq fun _ ↦ rfl
    have hmat := ComputableInPolyTime.mapWithInput (f := outRow) hrangeT houtRow
    exact ((ComputableInPolyTime.optionSome (encList (encList encNat))).comp hmat).of_enc_eq
      fun _ ↦ rfl
  have helim := ComputableInPolyTime.optionElimWithInput (body := elimBody)
    hfind (ComputableInPolyTime.const (none : Option (List (List ℕ)))) hbody
  refine helim.of_enc_eq fun q ↦ ?_
  dsimp only [zmodRowStep, pivTest, elimBody, Function.comp_apply]
  cases ((List.range q.1.1.2).drop q.2).find?
      (fun r ↦ decide (((q.1.2.getD r []).getD q.2 0) % q.1.1.1 ≠ 0)) with
  | none => rfl
  | some piv => rfl

theorem computableInPolyTime_zmodGaussSolve :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) ↦ zmodGaussSolve p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encUnary) (encList (encList encNat)))
      (encOption (encList encNat)) := by
  let encP := encPair (encPair encNat encUnary) (encList (encList encNat))
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hpN := hp.fst'.fst'
  have ht := hp.fst'.snd'
  have hM := hp.snd'
  let initRow : ((ℕ × ℕ) × List (List ℕ)) → ℕ → List ℕ := fun p r ↦
    (List.range (p.1.2 + 1)).map fun c ↦ ((p.2.getD r []).getD c 0) % p.1.1
  have hinitRow : ComputableInPolyTime
      (fun a : ((ℕ × ℕ) × List (List ℕ)) × ℕ ↦ initRow a.1 a.2)
      (encPair encP encUnary) (encList encNat) := by
    let encA := encPair encP encUnary
    have ha := ComputableInPolyTime.id' (encIn := encA)
    have hr := ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add.comp ((ht.comp ha.fst').prod (ComputableInPolyTime.const 1)))
    have hcell : ComputableInPolyTime
        (fun b : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × ℕ ↦
          ((b.1.1.2.getD b.1.2 []).getD b.2 0) % b.1.1.1.1)
        (encPair encA encUnary) encNat := by
      have hb := ComputableInPolyTime.id' (encIn := encPair encA encUnary)
      have hrow := ComputableInPolyTime.listGetDWithInput
        (hM.comp (ha.fst'.comp hb.fst')) (ha.snd'.comp hb.fst') []
      have hval := ComputableInPolyTime.listGetDWithInput hrow hb.snd' 0
      exact ComputableInPolyTime.binary_mod.comp (hval.prod (hpN.comp (ha.fst'.comp hb.fst')))
    exact ComputableInPolyTime.mapWithInput
      (f := fun (a : ((ℕ × ℕ) × List (List ℕ)) × ℕ) (c : ℕ) ↦
        ((a.1.2.getD a.2 []).getD c 0) % a.1.1.1) hr hcell
  have hinitSome := (ComputableInPolyTime.optionSome (encList (encList encNat))).comp
    (ComputableInPolyTime.mapWithInput (f := initRow)
      (ComputableInPolyTime.range.comp ht) hinitRow)
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) ↦
        if p.1.1 = 0 then (none : Option (List (List ℕ)))
        else some ((List.range p.1.2).map (initRow p)))
      encP (encOption (encList (encList encNat))) :=
    (ComputableInPolyTime.decide_eq' hpN (ComputableInPolyTime.const 0)).ite_decide
      (ComputableInPolyTime.const (none : Option (List (List ℕ)))) hinitSome
  let stepFn : (ℕ × ℕ) → Option (List (List ℕ)) → ℕ → Option (List (List ℕ)) :=
    fun par st col ↦ st.bind fun cur ↦ zmodRowStep par.1 par.2 col cur
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Option (List (List ℕ))) × ℕ ↦ stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encNat encUnary) (encOption (encList (encList encNat)))) encUnary)
      (encOption (encList (encList encNat))) := by
    let encQ := encPair (encPair (encPair encNat encUnary) (encOption (encList (encList encNat))))
      encUnary
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hsome : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × Option (List (List ℕ))) × ℕ) × List (List ℕ) ↦
          zmodRowStep r.1.1.1.1 r.1.1.1.2 r.1.2 r.2)
        (encPair encQ (encList (encList encNat))) (encOption (encList (encList encNat))) := by
      have hr := ComputableInPolyTime.id' (encIn := encPair encQ (encList (encList encNat)))
      exact (computableInPolyTime_zmodRowStep.comp
        (((hr.fst'.fst'.fst'.prod hr.snd').prod hr.fst'.snd'))).of_enc_eq fun _ ↦ rfl
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (q : ((ℕ × ℕ) × Option (List (List ℕ))) × ℕ) (cur : List (List ℕ)) ↦
        zmodRowStep q.1.1.1 q.1.1.2 q.2 cur)
      hq.fst'.snd' (ComputableInPolyTime.const (none : Option (List (List ℕ)))) hsome
    refine helim.of_enc_eq fun q ↦ ?_
    dsimp only [stepFn]
    cases q.1.2 <;> rfl
  let B : (ℕ × ℕ) × List (List ℕ) → ℕ := fun p ↦
    p.1.2 * (2 * ((p.1.2 + 1) * (2 * (encNat p.1.1).length + 1)) + 1) + 4
  have hB_poly : PolyBounded (fun p : (ℕ × ℕ) × List (List ℕ) ↦ (encP p).length) B := by
    have ht_b : PolyBounded (fun p : (ℕ × ℕ) × List (List ℕ) ↦ (encP p).length)
        (fun p ↦ p.1.2) := by
      simpa only [encUnary_apply, List.length_replicate] using ht.polyBounded_length
    have hp_b : PolyBounded (fun p : (ℕ × ℕ) × List (List ℕ) ↦ (encP p).length)
        (fun p ↦ (encNat p.1.1).length) := hpN.polyBounded_length
    exact (ht_b.mul (((PolyBounded.const 2).mul ((ht_b.add (.const 1)).mul
      (((PolyBounded.const 2).mul hp_b).add (.const 1)))).add (.const 1))).add (.const 4)
  have hfold := ComputableInPolyTime.foldlWith (encA := encUnary)
    (encB := encOption (encList (encList encNat)))
    (encL := encList encUnary) (encP := encPair encNat encUnary)
    (step := stepFn) hp.fst' (ComputableInPolyTime.range.comp ht) hinit hstep hB_poly (by
      intro p i _
      have hstep_sh : p.1.1 ≠ 0 → ∀ (M : List (List ℕ)) (col : ℕ),
          (∀ R, zmodRowStep p.1.1 p.1.2 col M = some R →
            R.length = p.1.2 ∧ ∀ row ∈ R, row.length = p.1.2 + 1 ∧ ∀ x ∈ row, x ≤ p.1.1) := by
        intro hp0 M col R hR
        unfold zmodRowStep at hR
        cases hfind : ((List.range p.1.2).drop col).find? _ with
        | none => rw [hfind] at hR; cases hR
        | some piv =>
          rw [hfind] at hR
          have hReq := Option.some.inj hR
          rw [← hReq]
          refine ⟨by simp, fun row hrow ↦ ?_⟩
          rcases List.mem_map.mp hrow with ⟨r, _, rfl⟩
          split_ifs
          · refine ⟨by simp, fun x hx ↦ ?_⟩
            rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
            exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le
          · refine ⟨by simp, fun x hx ↦ ?_⟩
            rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
            exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le
      have hinit_sh : ∀ R,
          (if p.1.1 = 0 then none else some ((List.range p.1.2).map (initRow p))) = some R →
          p.1.1 ≠ 0 ∧ R.length = p.1.2 ∧
            ∀ row ∈ R, row.length = p.1.2 + 1 ∧ ∀ x ∈ row, x ≤ p.1.1 := by
        intro R hR
        by_cases hp0 : p.1.1 = 0
        · rw [ite_eq_left hp0] at hR; cases hR
        · rw [ite_eq_right hp0] at hR
          have := Option.some.inj hR
          rw [← this]
          refine ⟨hp0, by simp, fun row hrow ↦ ?_⟩
          rcases List.mem_map.mp hrow with ⟨r, _, rfl⟩
          refine ⟨by simp [initRow], fun x hx ↦ ?_⟩
          rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
          exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le
      have hinv : ∀ (cols : List ℕ) (st : Option (List (List ℕ))),
          (∀ R, st = some R →
            p.1.1 ≠ 0 ∧ R.length = p.1.2 ∧
              ∀ row ∈ R, row.length = p.1.2 + 1 ∧ ∀ x ∈ row, x ≤ p.1.1) →
          ∀ R, cols.foldl (stepFn p.1) st = some R →
            p.1.1 ≠ 0 ∧ R.length = p.1.2 ∧
              ∀ row ∈ R, row.length = p.1.2 + 1 ∧ ∀ x ∈ row, x ≤ p.1.1 := by
        intro cols
        induction cols with
        | nil => intro st hst; exact hst
        | cons col rest ih =>
          intro st hst
          simp only [List.foldl_cons]
          refine ih (stepFn p.1 st col) fun R hR ↦ ?_
          dsimp only [stepFn] at hR
          cases st with
          | none => cases hR
          | some M =>
            have hp0 := (hst M rfl).1
            exact ⟨hp0, hstep_sh hp0 M col R hR⟩
      dsimp only [Function.comp_apply]
      cases hst : ((List.range p.1.2).take i).foldl (stepFn p.1)
          (if p.1.1 = 0 then none else some ((List.range p.1.2).map (initRow p))) with
      | none =>
        simp only [encOption_none, List.length_nil]
        dsimp only [B]
        omega
      | some R =>
        obtain ⟨_, hRlen, hRrows⟩ := hinv _ _ hinit_sh R hst
        rw [encOption_some, List.length_cons, length_encList]
        have hrow_enc : ∀ row ∈ R,
            (encList encNat row).length ≤ (p.1.2 + 1) * (2 * (encNat p.1.1).length + 1) := by
          intro row hrow
          obtain ⟨hrlen, hrvals⟩ := hRrows row hrow
          rw [length_encList]
          have hgen : ∀ l : List ℕ, (∀ x ∈ l, x ≤ p.1.1) →
              (l.map fun a ↦ 2 * (encNat a).length + 1).sum ≤
                l.length * (2 * (encNat p.1.1).length + 1) := by
            intro l hl
            induction l with
            | nil => simp
            | cons a as ih =>
              have ha := hl a (by simp)
              have has := ih fun b hb ↦ hl b (by simp [hb])
              have hsz : (encNat a).length ≤ (encNat p.1.1).length := by
                simp only [encNat_apply]
                rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
                exact Nat.size_le_size ha
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              nlinarith
          exact (hgen row hrvals).trans_eq (by rw [hrlen])
        have houter : ∀ L : List (List ℕ),
            (∀ row ∈ L, (encList encNat row).length ≤
              (p.1.2 + 1) * (2 * (encNat p.1.1).length + 1)) →
            (L.map fun a ↦ 2 * (encList encNat a).length + 1).sum ≤
              L.length * (2 * ((p.1.2 + 1) * (2 * (encNat p.1.1).length + 1)) + 1) := by
          intro L hL
          induction L with
          | nil => simp
          | cons row rest ih =>
            have h1 := hL row (by simp)
            have h2 := ih fun r hr ↦ hL r (by simp [hr])
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            nlinarith
        have hbound := (houter R hrow_enc).trans_eq (by rw [hRlen])
        dsimp only [B]
        omega)
  let extractSol : ((ℕ × ℕ) × List (List ℕ)) → List (List ℕ) → List ℕ := fun p R ↦
    (List.range p.1.2).map fun r ↦ (R.getD r []).getD p.1.2 0
  have hextract : ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List (List ℕ)) × List (List ℕ)) ↦ extractSol a.1 a.2)
      (encPair encP (encList (encList encNat))) (encList encNat) := by
    have ha := ComputableInPolyTime.id' (encIn := encPair encP (encList (encList encNat)))
    have hr := ComputableInPolyTime.range.comp (ht.comp ha.fst')
    have hbody : ComputableInPolyTime
        (fun b : ((((ℕ × ℕ) × List (List ℕ)) × List (List ℕ)) × ℕ) ↦
          (b.1.2.getD b.2 []).getD b.1.1.1.2 0)
        (encPair (encPair encP (encList (encList encNat))) encUnary) encNat := by
      have hb := ComputableInPolyTime.id'
        (encIn := encPair (encPair encP (encList (encList encNat))) encUnary)
      have hrow := ComputableInPolyTime.listGetDWithInput hb.fst'.snd' hb.snd' []
      exact ComputableInPolyTime.listGetDWithInput hrow (ht.comp hb.fst'.fst') 0
    exact ComputableInPolyTime.mapWithInput
      (f := fun (a : (((ℕ × ℕ) × List (List ℕ)) × List (List ℕ))) (r : ℕ) ↦
        (a.2.getD r []).getD a.1.1.2 0) hr hbody
  have hres := ComputableInPolyTime.optionMapWithInput (f := extractSol) hfold hextract
  refine hres.of_enc_eq fun p ↦ ?_
  rfl

end ZModGauss

end Papers.arxiv_2307_03529
