module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03708.BaseBMask
public import Papers.arxiv_2301_03708.DiophantineCircuit
public import CslibFrontier.Computability.PostCorrespondence.Basic
public import CslibFrontier.Computability.PostCorrespondence.Undecidable

import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modified PCP `NatEq` Circuit Construction, Soundness, and Primitive Recursiveness

This module defines the fixed-stride `NatEq` circuit `mpcpCircuit I : List NatEq` encoding a
Modified Post Correspondence Problem instance `I : MInstance Bool`, proves its soundness
(`mpcpCircuit_sound`: any `ℕ`-solution implies `I.Solvable`), and proves its primitive
recursiveness (`primrec_mpcpCircuit`). Completeness and the end-to-end reduction live in
`DiophantinePCP.lean`.
-/

public section

namespace Papers.arxiv_2301_03708

open Cslib.PostCorrespondence

/-! ## 1. Wire Layout and Circuit Definition -/

/-- Maximum length `≥ 1` of any top or bottom string in an `MInstance Bool`. -/
def mpcpMaxLen (I : MInstance Bool) : ℕ :=
  (I.start :: I.dominoes).foldl (fun acc d => max acc (max d.top.length d.bottom.length)) 1

theorem mpcpMaxLen_pos (I : MInstance Bool) : 1 ≤ mpcpMaxLen I := by
  have h : ∀ (l : List (Domino Bool)) (init : ℕ),
      init ≤ l.foldl (fun acc d => max acc (max d.top.length d.bottom.length)) init := by
    intro l; induction l with
    | nil => intro init; exact le_rfl
    | cons _ _ ih => intro init; exact (le_max_left _ _).trans (ih _)
  exact h (I.start :: I.dominoes) 1

theorem mpcpMaxLen_ge {I : MInstance Bool} {d : Domino Bool}
    (hd : d ∈ I.start :: I.dominoes) :
    d.top.length ≤ mpcpMaxLen I ∧ d.bottom.length ≤ mpcpMaxLen I := by
  have h : ∀ (l : List (Domino Bool)) (init : ℕ), ∀ x ∈ l,
      max x.top.length x.bottom.length ≤
        l.foldl (fun acc d => max acc (max d.top.length d.bottom.length)) init := by
    intro l; induction l with
    | nil => intro _ _ h; simp at h
    | cons a l ih =>
      intro init x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hmono : ∀ (l' : List (Domino Bool)) (v : ℕ),
            v ≤ l'.foldl (fun acc d => max acc (max d.top.length d.bottom.length)) v := by
          intro l'; induction l' with
          | nil => intro v; exact le_rfl
          | cons _ _ ih' => intro v; exact (le_max_left _ _).trans (ih' _)
        exact (le_max_right _ _).trans (hmono l _)
      · exact ih _ x hx'
  have hm := h (I.start :: I.dominoes) 1 d hd
  exact ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩

/-- Base wire index for the 19-wire block of domino `j`. -/
def domBase (j : ℕ) : ℕ := 26 + 19 * j

theorem domBase_eq (j : ℕ) : domBase j = 26 + 19 * j := by rfl

/-- Running partial-sum wire for `E_0 + ⋯ + E_{j-1}`. -/
def prevSumE (j : ℕ) : ℕ := if j = 0 then 21 else domBase (j - 1) + 14

/-- Running partial-sum wire for `X_0 + ⋯ + X_{j-1}`. -/
def prevSumX (j : ℕ) : ℕ := if j = 0 then 22 else domBase (j - 1) + 15

/-- Running partial-sum wire for `Y_0 + ⋯ + Y_{j-1}`. -/
def prevSumY (j : ℕ) : ℕ := if j = 0 then 23 else domBase (j - 1) + 16

/-- Running partial-sum wire for the top-step terms. -/
def prevTopSum (j : ℕ) : ℕ := if j = 0 then 24 else domBase (j - 1) + 17

/-- Running partial-sum wire for the bottom-step terms. -/
def prevBotSum (j : ℕ) : ℕ := if j = 0 then 25 else domBase (j - 1) + 18

theorem prevSumE_eq (j : ℕ) : prevSumE j = if j = 0 then 21 else domBase (j - 1) + 14 := by rfl
theorem prevSumX_eq (j : ℕ) : prevSumX j = if j = 0 then 22 else domBase (j - 1) + 15 := by rfl
theorem prevSumY_eq (j : ℕ) : prevSumY j = if j = 0 then 23 else domBase (j - 1) + 16 := by rfl
theorem prevTopSum_eq (j : ℕ) : prevTopSum j = if j = 0 then 24 else domBase (j - 1) + 17 := by rfl
theorem prevBotSum_eq (j : ℕ) : prevBotSum j = if j = 0 then 25 else domBase (j - 1) + 18 := by rfl

/-- Starting wire offset for the three `powCircuit` gadgets. -/
def gadgetBase (L : ℕ) : ℕ := 26 + 19 * L

theorem gadgetBase_eq (L : ℕ) : gadgetBase L = 26 + 19 * L := by rfl

/-- Starting wire offset for all `maskCircuit` gadgets. -/
noncomputable def maskBase (L : ℕ) : ℕ := gadgetBase L + 3 * powAuxCount

theorem maskBase_eq (L : ℕ) : maskBase L = gadgetBase L + 3 * powAuxCount := by rfl

/-- Primitive recursive equations for domino index `j` of `I`. -/
noncomputable def dominoEqs (I : MInstance Bool) (j : ℕ) : List NatEq :=
  let L := I.dominoes.length
  let d := I.dominoes.getD j ⟨[], []⟩
  let b := domBase j
  let mb := maskBase L + (1 + 3 * j) * maskAuxCount
  [ .mul (b + 0) 3 (b + 3),
    .const (b + 4) (4 ^ d.top.length),
    .const (b + 5) (encBits d.top),
    .const (b + 6) (4 ^ d.bottom.length),
    .const (b + 7) (encBits d.bottom),
    .mul (b + 4) (b + 1) (b + 8),
    .mul (b + 5) (b + 0) (b + 9),
    .add (b + 8) (b + 9) (b + 10),
    .mul (b + 6) (b + 2) (b + 11),
    .mul (b + 7) (b + 0) (b + 12),
    .add (b + 11) (b + 12) (b + 13),
    .add (prevSumE j) (b + 0) (b + 14),
    .add (prevSumX j) (b + 1) (b + 15),
    .add (prevSumY j) (b + 2) (b + 16),
    .add (prevTopSum j) (b + 10) (b + 17),
    .add (prevBotSum j) (b + 13) (b + 18) ] ++
  maskCircuit.map (NatEq.remap (wireMap [b + 0, 8] mb)) ++
  maskCircuit.map (NatEq.remap (wireMap [b + 1, b + 3] (mb + maskAuxCount))) ++
  maskCircuit.map (NatEq.remap (wireMap [b + 2, b + 3] (mb + 2 * maskAuxCount)))

theorem dominoEqs_eq (I : MInstance Bool) (j : ℕ) :
    dominoEqs I j =
      let L := I.dominoes.length
      let d := I.dominoes.getD j ⟨[], []⟩
      let b := domBase j
      let mb := maskBase L + (1 + 3 * j) * maskAuxCount
      [ .mul (b + 0) 3 (b + 3),
        .const (b + 4) (4 ^ d.top.length),
        .const (b + 5) (encBits d.top),
        .const (b + 6) (4 ^ d.bottom.length),
        .const (b + 7) (encBits d.bottom),
        .mul (b + 4) (b + 1) (b + 8),
        .mul (b + 5) (b + 0) (b + 9),
        .add (b + 8) (b + 9) (b + 10),
        .mul (b + 6) (b + 2) (b + 11),
        .mul (b + 7) (b + 0) (b + 12),
        .add (b + 11) (b + 12) (b + 13),
        .add (prevSumE j) (b + 0) (b + 14),
        .add (prevSumX j) (b + 1) (b + 15),
        .add (prevSumY j) (b + 2) (b + 16),
        .add (prevTopSum j) (b + 10) (b + 17),
        .add (prevBotSum j) (b + 13) (b + 18) ] ++
      maskCircuit.map (NatEq.remap (wireMap [b + 0, 8] mb)) ++
      maskCircuit.map (NatEq.remap (wireMap [b + 1, b + 3] (mb + maskAuxCount))) ++
      maskCircuit.map (NatEq.remap (wireMap [b + 2, b + 3] (mb + 2 * maskAuxCount))) := by
  rfl

/-- Complete `NatEq` system encoding `I.Solvable` for `I : MInstance Bool`. -/
noncomputable def mpcpCircuit (I : MInstance Bool) : List NatEq :=
  let L := I.dominoes.length
  let K := mpcpMaxLen I
  let D := 2 * K + L + 3
  let gb := gadgetBase L
  let mb := maskBase L
  [ .const 12 1,
    .const 13 2,
    .const 14 D,
    .const 17 (encBits I.start.top),
    .const 18 (encBits I.start.bottom),
    .const 21 0,
    .const 22 0,
    .const 23 0,
    .const 24 0,
    .const 25 0,
    .add 3 12 2,
    .add 1 14 4,
    .add 6 12 5,
    .mul 8 6 15,
    .add 15 12 7,
    .mul 11 7 16,
    .copy (prevSumE L) 8,
    .add (prevSumX L) 16 9,
    .add (prevSumY L) 16 10,
    .mul 5 (prevTopSum L) 19,
    .add 17 19 9,
    .mul 5 (prevBotSum L) 20,
    .add 18 20 10 ] ++
  powCircuit.map (NatEq.remap (wireMap [13, 1, 2] gb)) ++
  powCircuit.map (NatEq.remap (wireMap [13, 4, 5] (gb + powAuxCount))) ++
  powCircuit.map (NatEq.remap (wireMap [5, 0, 7] (gb + 2 * powAuxCount))) ++
  maskCircuit.map (NatEq.remap (wireMap [11, 3] mb)) ++
  (List.range L).flatMap (dominoEqs I)

theorem mpcpCircuit_eq (I : MInstance Bool) :
    mpcpCircuit I =
      let L := I.dominoes.length
      let K := mpcpMaxLen I
      let D := 2 * K + L + 3
      let gb := gadgetBase L
      let mb := maskBase L
      [ .const 12 1,
        .const 13 2,
        .const 14 D,
        .const 17 (encBits I.start.top),
        .const 18 (encBits I.start.bottom),
        .const 21 0,
        .const 22 0,
        .const 23 0,
        .const 24 0,
        .const 25 0,
        .add 3 12 2,
        .add 1 14 4,
        .add 6 12 5,
        .mul 8 6 15,
        .add 15 12 7,
        .mul 11 7 16,
        .copy (prevSumE L) 8,
        .add (prevSumX L) 16 9,
        .add (prevSumY L) 16 10,
        .mul 5 (prevTopSum L) 19,
        .add 17 19 9,
        .mul 5 (prevBotSum L) 20,
        .add 18 20 10 ] ++
      powCircuit.map (NatEq.remap (wireMap [13, 1, 2] gb)) ++
      powCircuit.map (NatEq.remap (wireMap [13, 4, 5] (gb + powAuxCount))) ++
      powCircuit.map (NatEq.remap (wireMap [5, 0, 7] (gb + 2 * powAuxCount))) ++
      maskCircuit.map (NatEq.remap (wireMap [11, 3] mb)) ++
      (List.range L).flatMap (dominoEqs I) := by
  rfl

/-! ## 2. Gadget Interface Lemmas -/

private theorem pow_gadget_extract {y : ℕ → ℕ} {xWire yWire zWire off : ℕ}
    (h : ∀ eq ∈ powCircuit.map (NatEq.remap (wireMap [xWire, yWire, zWire] off)), eq.holds y) :
    y zWire = y xWire ^ y yWire := by
  rw [powCircuit_spec]
  refine ⟨y ∘ wireMap [xWire, yWire, zWire] off,
    by rw [Function.comp_apply, wireMap_lt _ _ (by simp)]; rfl,
    by rw [Function.comp_apply, wireMap_lt _ _ (by simp)]; rfl,
    by rw [Function.comp_apply, wireMap_lt _ _ (by simp)]; rfl,
    fun eq heq => ?_⟩
  exact (NatEq.holds_remap _ y eq).mp (h (eq.remap _) (List.mem_map_of_mem heq))

private theorem mask_gadget_extract {y : ℕ → ℕ} {aWire bWire off : ℕ}
    (h : ∀ eq ∈ maskCircuit.map (NatEq.remap (wireMap [aWire, bWire] off)), eq.holds y) :
    MaskRel (y aWire) (y bWire) := by
  rw [maskCircuit_spec]
  refine ⟨y ∘ wireMap [aWire, bWire] off,
    by rw [Function.comp_apply, wireMap_lt _ _ (by simp)]; rfl,
    by rw [Function.comp_apply, wireMap_lt _ _ (by simp)]; rfl,
    fun eq heq => ?_⟩
  exact (NatEq.holds_remap _ y eq).mp (h (eq.remap _) (List.mem_map_of_mem heq))

theorem pow_gadget_satisfy {y : ℕ → ℕ} {xWire yWire zWire off : ℕ}
    (a : ℕ → ℕ) (ha0 : a 0 = y xWire) (ha1 : a 1 = y yWire) (ha2 : a 2 = y zWire)
    (ha_eq : ∀ eq ∈ powCircuit, eq.holds a)
    (hagree : ∀ k < powAuxCount, y (off + k) = a (3 + k)) :
    ∀ eq ∈ powCircuit.map (NatEq.remap (wireMap [xWire, yWire, zWire] off)), eq.holds y := by
  intro eq heq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp heq
  rw [NatEq.holds_remap]
  refine (NatEq.holds_congr fun i hi => ?_).mpr (ha_eq e he)
  have hbd : i < 3 + powAuxCount := lt_of_lt_of_le hi (powCircuit_bound e he)
  by_cases hi3 : i < 3
  · interval_cases i <;>
      rw [Function.comp_apply, wireMap_lt _ _ (by simp)] <;>
      simp [ha0, ha1, ha2]
  · rw [Function.comp_apply, wireMap_ge _ _ (by simp; omega)]
    have hlen : ([xWire, yWire, zWire] : List ℕ).length = 3 := rfl
    rw [hlen, hagree (i - 3) (by omega)]
    congr 1; omega

theorem mask_gadget_satisfy {y : ℕ → ℕ} {aWire bWire off : ℕ}
    (a : ℕ → ℕ) (ha0 : a 0 = y aWire) (ha1 : a 1 = y bWire)
    (ha_eq : ∀ eq ∈ maskCircuit, eq.holds a)
    (hagree : ∀ k < maskAuxCount, y (off + k) = a (2 + k)) :
    ∀ eq ∈ maskCircuit.map (NatEq.remap (wireMap [aWire, bWire] off)), eq.holds y := by
  intro eq heq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp heq
  rw [NatEq.holds_remap]
  refine (NatEq.holds_congr fun i hi => ?_).mpr (ha_eq e he)
  have hbd : i < 2 + maskAuxCount := lt_of_lt_of_le hi (maskCircuit_bound e he)
  by_cases hi2 : i < 2
  · interval_cases i <;>
      rw [Function.comp_apply, wireMap_lt _ _ (by simp)] <;>
      simp [ha0, ha1]
  · rw [Function.comp_apply, wireMap_ge _ _ (by simp; omega)]
    have hlen : ([aWire, bWire] : List ℕ).length = 2 := rfl
    rw [hlen, hagree (i - 2) (by omega)]
    congr 1; omega

/-! ## 3. Soundness of `mpcpCircuit` -/

/-- Soundness: any `ℕ`-solution to `mpcpCircuit I` yields a valid MPCP solution `I.Solvable`. -/
theorem mpcpCircuit_sound (I : MInstance Bool) {y : ℕ → ℕ}
    (hy : ∀ eq ∈ mpcpCircuit I, eq.holds y) : I.Solvable := by
  set L := I.dominoes.length
  set K := mpcpMaxLen I
  set D := 2 * K + L + 3
  have hK1 : 1 ≤ K := mpcpMaxLen_pos I
  have hmem_head : ∀ eq ∈
      ([ .const 12 1, .const 13 2, .const 14 D, .const 17 (encBits I.start.top),
         .const 18 (encBits I.start.bottom), .const 21 0, .const 22 0, .const 23 0,
         .const 24 0, .const 25 0, .add 3 12 2, .add 1 14 4, .add 6 12 5, .mul 8 6 15,
         .add 15 12 7, .mul 11 7 16, .copy (prevSumE L) 8, .add (prevSumX L) 16 9,
         .add (prevSumY L) 16 10, .mul 5 (prevTopSum L) 19, .add 17 19 9,
         .mul 5 (prevBotSum L) 20, .add 18 20 10 ] : List NatEq), eq.holds y := fun eq h =>
    hy eq (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ h)))))
  have hw12 : y 12 = 1 := by simpa using hmem_head (.const 12 1) (by simp)
  have hw13 : y 13 = 2 := by simpa using hmem_head (.const 13 2) (by simp)
  have hw14 : y 14 = D := by simpa using hmem_head (.const 14 D) (by simp)
  have hw17 : y 17 = encBits I.start.top := by simpa using hmem_head (.const 17 _) (by simp)
  have hw18 : y 18 = encBits I.start.bottom := by simpa using hmem_head (.const 18 _) (by simp)
  have hw21 : y 21 = 0 := by simpa using hmem_head (.const 21 0) (by simp)
  have hw22 : y 22 = 0 := by simpa using hmem_head (.const 22 0) (by simp)
  have hw23 : y 23 = 0 := by simpa using hmem_head (.const 23 0) (by simp)
  have hw24 : y 24 = 0 := by simpa using hmem_head (.const 24 0) (by simp)
  have hw25 : y 25 = 0 := by simpa using hmem_head (.const 25 0) (by simp)
  have hcMask_eq : y 3 + 1 = y 2 := by
    have h : y 3 + y 12 = y 2 := by simpa using hmem_head (.add 3 12 2) (by simp)
    omega
  have hb_eq : y 4 = y 1 + D := by
    have h : y 1 + y 14 = y 4 := by simpa using hmem_head (.add 1 14 4) (by simp)
    omega
  have hB'_eq : y 6 + 1 = y 5 := by
    have h : y 6 + y 12 = y 5 := by simpa using hmem_head (.add 6 12 5) (by simp)
    omega
  have hQ_mul : y 8 * y 6 + 1 = y 7 := by
    have h1 : y 8 * y 6 = y 15 := by simpa using hmem_head (.mul 8 6 15) (by simp)
    have h2 : y 15 + y 12 = y 7 := by simpa using hmem_head (.add 15 12 7) (by simp)
    omega
  have hZBT : y 11 * y 7 = y 16 := by simpa using hmem_head (.mul 11 7 16) (by simp)
  have hsumE_eq : y (prevSumE L) = y 8 := by
    simpa using hmem_head (.copy (prevSumE L) 8) (by simp)
  have hX_sum : y (prevSumX L) + y 16 = y 9 := by
    simpa using hmem_head (.add (prevSumX L) 16 9) (by simp)
  have hY_sum : y (prevSumY L) + y 16 = y 10 := by
    simpa using hmem_head (.add (prevSumY L) 16 10) (by simp)
  have hX_rec : y 9 = encBits I.start.top + y 5 * y (prevTopSum L) := by
    have h1 : y 5 * y (prevTopSum L) = y 19 := by
      simpa using hmem_head (.mul 5 (prevTopSum L) 19) (by simp)
    have h2 : y 17 + y 19 = y 9 := by simpa using hmem_head (.add 17 19 9) (by simp)
    omega
  have hY_rec : y 10 = encBits I.start.bottom + y 5 * y (prevBotSum L) := by
    have h1 : y 5 * y (prevBotSum L) = y 20 := by
      simpa using hmem_head (.mul 5 (prevBotSum L) 20) (by simp)
    have h2 : y 18 + y 20 = y 10 := by simpa using hmem_head (.add 18 20 10) (by simp)
    omega
  have hC_pow : y 2 = 2 ^ y 1 := by
    have h := pow_gadget_extract fun eq heq =>
      hy eq (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ heq)))))
    rwa [hw13] at h
  have hB_pow : y 5 = 2 ^ y 4 := by
    have h := pow_gadget_extract fun eq heq =>
      hy eq (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ heq))))
    rwa [hw13] at h
  have hBT_pow : y 7 = y 5 ^ y 0 :=
    pow_gadget_extract fun eq heq =>
      hy eq (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ heq)))
  have hZ_mask : MaskRel (y 11) (y 3) :=
    mask_gadget_extract fun eq heq =>
      hy eq (List.mem_append_left _ (List.mem_append_right _ heq))
  set T := y 0
  set c := y 1
  set b := y 4
  set B := y 5
  have hcb : c < b := by omega
  have hb1 : 1 ≤ b := by omega
  have hB_ge : 2 ^ D ≤ B := by
    rw [hB_pow, hb_eq]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL_lt_B : L < B := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ L ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4KC_lt_B : 4 ^ K * 2 ^ c < B := by
    have h4 : 4 ^ K = 2 ^ (2 * K) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    rw [h4, ← pow_add, hB_pow, hb_eq]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hB2 : 2 ≤ B := by
    have h1 : 1 ≤ 4 ^ K * 2 ^ c :=
      Nat.mul_pos (pow_pos (by norm_num) K) (pow_pos (by norm_num) c)
    omega
  have hQ_eq : y 8 = geomSum B T := by
    apply eq_geomSum_of_mul hB2
    rw [← hBT_pow, show B - 1 = y 6 by omega]
    exact hQ_mul
  have hZ_lt_C : y 11 < 2 ^ c := by
    have hcM : y 3 = 2 ^ c - 1 := by omega
    rw [hcM] at hZ_mask
    exact (maskRel_two_pow_sub_one_iff (y 11) c).mp hZ_mask
  -- Extract per-domino equations and partial sums.
  have hdom : ∀ j < L, ∀ eq ∈ dominoEqs I j, eq.holds y := fun j hj eq heq =>
    hy eq (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, heq⟩))
  have hdom_head : ∀ j < L,
      let b0 := domBase j
      let d := I.dominoes.getD j ⟨[], []⟩
      y (b0 + 0) * y 3 = y (b0 + 3) ∧
      y (b0 + 10) = 4 ^ d.top.length * y (b0 + 1) + encBits d.top * y (b0 + 0) ∧
      y (b0 + 13) = 4 ^ d.bottom.length * y (b0 + 2) + encBits d.bottom * y (b0 + 0) ∧
      y (prevSumE j) + y (b0 + 0) = y (b0 + 14) ∧
      y (prevSumX j) + y (b0 + 1) = y (b0 + 15) ∧
      y (prevSumY j) + y (b0 + 2) = y (b0 + 16) ∧
      y (prevTopSum j) + y (b0 + 10) = y (b0 + 17) ∧
      y (prevBotSum j) + y (b0 + 13) = y (b0 + 18) := by
    intro j hj
    set b0 := domBase j
    set d := I.dominoes.getD j ⟨[], []⟩
    have hhd : ∀ eq ∈ ([ .mul (b0 + 0) 3 (b0 + 3),
        .const (b0 + 4) (4 ^ d.top.length), .const (b0 + 5) (encBits d.top),
        .const (b0 + 6) (4 ^ d.bottom.length), .const (b0 + 7) (encBits d.bottom),
        .mul (b0 + 4) (b0 + 1) (b0 + 8), .mul (b0 + 5) (b0 + 0) (b0 + 9),
        .add (b0 + 8) (b0 + 9) (b0 + 10), .mul (b0 + 6) (b0 + 2) (b0 + 11),
        .mul (b0 + 7) (b0 + 0) (b0 + 12), .add (b0 + 11) (b0 + 12) (b0 + 13),
        .add (prevSumE j) (b0 + 0) (b0 + 14), .add (prevSumX j) (b0 + 1) (b0 + 15),
        .add (prevSumY j) (b0 + 2) (b0 + 16), .add (prevTopSum j) (b0 + 10) (b0 + 17),
        .add (prevBotSum j) (b0 + 13) (b0 + 18) ] : List NatEq), eq.holds y := fun eq heq =>
      hdom j hj eq (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ heq)))
    have hm0 : y (b0 + 0) * y 3 = y (b0 + 3) := by
      simpa using hhd (.mul (b0 + 0) 3 (b0 + 3)) (by simp)
    have hc4 : y (b0 + 4) = 4 ^ d.top.length := by
      simpa using hhd (.const (b0 + 4) _) (by simp)
    have hc5 : y (b0 + 5) = encBits d.top := by
      simpa using hhd (.const (b0 + 5) _) (by simp)
    have hc6 : y (b0 + 6) = 4 ^ d.bottom.length := by
      simpa using hhd (.const (b0 + 6) _) (by simp)
    have hc7 : y (b0 + 7) = encBits d.bottom := by
      simpa using hhd (.const (b0 + 7) _) (by simp)
    have hm8 : y (b0 + 4) * y (b0 + 1) = y (b0 + 8) := by
      simpa using hhd (.mul (b0 + 4) (b0 + 1) (b0 + 8)) (by simp)
    have hm9 : y (b0 + 5) * y (b0 + 0) = y (b0 + 9) := by
      simpa using hhd (.mul (b0 + 5) (b0 + 0) (b0 + 9)) (by simp)
    have ha10 : y (b0 + 8) + y (b0 + 9) = y (b0 + 10) := by
      simpa using hhd (.add (b0 + 8) (b0 + 9) (b0 + 10)) (by simp)
    have hm11 : y (b0 + 6) * y (b0 + 2) = y (b0 + 11) := by
      simpa using hhd (.mul (b0 + 6) (b0 + 2) (b0 + 11)) (by simp)
    have hm12 : y (b0 + 7) * y (b0 + 0) = y (b0 + 12) := by
      simpa using hhd (.mul (b0 + 7) (b0 + 0) (b0 + 12)) (by simp)
    have ha13 : y (b0 + 11) + y (b0 + 12) = y (b0 + 13) := by
      simpa using hhd (.add (b0 + 11) (b0 + 12) (b0 + 13)) (by simp)
    exact ⟨hm0, by rw [← ha10, ← hm8, ← hm9, hc4, hc5], by rw [← ha13, ← hm11, ← hm12, hc6, hc7],
      by simpa using hhd (.add (prevSumE j) (b0 + 0) (b0 + 14)) (by simp),
      by simpa using hhd (.add (prevSumX j) (b0 + 1) (b0 + 15)) (by simp),
      by simpa using hhd (.add (prevSumY j) (b0 + 2) (b0 + 16)) (by simp),
      by simpa using hhd (.add (prevTopSum j) (b0 + 10) (b0 + 17)) (by simp),
      by simpa using hhd (.add (prevBotSum j) (b0 + 13) (b0 + 18)) (by simp)⟩
  have hdom_masks : ∀ j < L,
      let b0 := domBase j
      MaskRel (y (b0 + 0)) (geomSum (2 ^ b) T) ∧
      MaskRel (y (b0 + 1)) (y (b0 + 0) * (2 ^ c - 1)) ∧
      MaskRel (y (b0 + 2)) (y (b0 + 0) * (2 ^ c - 1)) := by
    intro j hj
    set b0 := domBase j
    have hmE : MaskRel (y (b0 + 0)) (y 8) :=
      mask_gadget_extract fun eq heq =>
        hdom j hj eq (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ heq)))
    have hmX : MaskRel (y (b0 + 1)) (y (b0 + 3)) :=
      mask_gadget_extract fun eq heq =>
        hdom j hj eq (List.mem_append_left _ (List.mem_append_right _ heq))
    have hmY : MaskRel (y (b0 + 2)) (y (b0 + 3)) :=
      mask_gadget_extract fun eq heq =>
        hdom j hj eq (List.mem_append_right _ heq)
    have h3 : y (b0 + 3) = y (b0 + 0) * (2 ^ c - 1) := by
      rw [← (hdom_head j hj).1, show y 3 = 2 ^ c - 1 by omega]
    rw [hQ_eq, hB_pow] at hmE
    rw [h3] at hmX hmY
    exact ⟨hmE, hmX, hmY⟩
  -- Running partial sums equal `Finset.range` sums.
  have hpsums : ∀ m ≤ L,
      y (prevSumE m) = ∑ j ∈ Finset.range m, y (domBase j + 0) ∧
      y (prevSumX m) = ∑ j ∈ Finset.range m, y (domBase j + 1) ∧
      y (prevSumY m) = ∑ j ∈ Finset.range m, y (domBase j + 2) ∧
      y (prevTopSum m) = ∑ j ∈ Finset.range m, y (domBase j + 10) ∧
      y (prevBotSum m) = ∑ j ∈ Finset.range m, y (domBase j + 13) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [prevSumE, prevSumX, prevSumY, prevTopSum, prevBotSum, hw21, hw22, hw23, hw24, hw25]
    | succ m ih =>
      intro hm
      obtain ⟨hE, hX, hY, hT, hBt⟩ := ih (by omega)
      obtain ⟨_, _, _, hsE, hsX, hsY, hsT, hsBt⟩ := hdom_head m (by omega)
      simp only [prevSumE, prevSumX, prevSumY, prevTopSum, prevBotSum, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, Finset.sum_range_succ]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨hE_sum, hX_sum', hY_sum', hTop_sum, hBot_sum⟩ := hpsums L le_rfl
  -- Digit extraction on `E_j, X_j, Y_j`.
  let eDig (j t : ℕ) : ℕ := (y (domBase j + 0) / B ^ t) % B
  let xDig (j t : ℕ) : ℕ := (y (domBase j + 1) / B ^ t) % B
  let yDig (j t : ℕ) : ℕ := (y (domBase j + 2) / B ^ t) % B
  have hEj_props : ∀ j < L,
      y (domBase j + 0) < B ^ T ∧ (∀ t < T, eDig j t ≤ 1) ∧
      y (domBase j + 1) < B ^ T ∧ (∀ t < T, xDig j t < 2 ^ c ∧ (eDig j t = 0 → xDig j t = 0)) ∧
      y (domBase j + 2) < B ^ T ∧
        (∀ t < T, yDig j t < 2 ^ c ∧ (eDig j t = 0 → yDig j t = 0)) := by
    intro j hj
    obtain ⟨hmE, hmX, hmY⟩ := hdom_masks j hj
    obtain ⟨hElt, hEd⟩ := (maskRel_geomSum_iff hb1 _).mp hmE
    obtain ⟨hXlt, hXd⟩ := (maskRel_mul_cMask_iff hcb hmE _).mp hmX
    obtain ⟨hYlt, hYd⟩ := (maskRel_mul_cMask_iff hcb hmE _).mp hmY
    simp only [← hB_pow] at hElt hEd hXlt hXd hYlt hYd
    exact ⟨hElt, hEd, hXlt, hXd, hYlt, hYd⟩
  -- For each step `t < T`, `∑_{j < L} eDig j t = 1`, giving a unique chosen domino `idx t < L`.
  have hsum_eDig : ∀ t < T, ∑ j ∈ Finset.range L, eDig j t = 1 := by
    have hE_tot : ∑ t ∈ Finset.range T, (∑ j ∈ Finset.range L, eDig j t) * B ^ t =
        ∑ t ∈ Finset.range T, 1 * B ^ t := by
      calc ∑ t ∈ Finset.range T, (∑ j ∈ Finset.range L, eDig j t) * B ^ t
          = ∑ j ∈ Finset.range L, ∑ t ∈ Finset.range T, eDig j t * B ^ t := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        _ = ∑ j ∈ Finset.range L, y (domBase j + 0) :=
            Finset.sum_congr rfl fun j hj =>
              sum_digits_eq hB2 (hEj_props j (Finset.mem_range.mp hj)).1
        _ = geomSum B T := by rw [← hE_sum, hsumE_eq, hQ_eq]
        _ = ∑ t ∈ Finset.range T, 1 * B ^ t := by rw [geomSum_eq]; simp
    intro t ht
    have hlt_lhs : ∀ k < T, ∑ j ∈ Finset.range L, eDig j k < B := fun k hk => by
      calc ∑ j ∈ Finset.range L, eDig j k
          ≤ ∑ _j ∈ Finset.range L, 1 := Finset.sum_le_sum fun j hj =>
            (hEj_props j (Finset.mem_range.mp hj)).2.1 k hk
        _ = L := by simp
        _ < B := hL_lt_B
    have hd1 := digit_sum_range hB2 T (fun k => ∑ j ∈ Finset.range L, eDig j k) hlt_lhs t
    have hd2 := digit_sum_range hB2 T (fun _ => 1) (fun _ _ => by omega) t
    rw [hE_tot] at hd1
    simp only [hd1, ht, ↓reduceIte] at hd2
    exact hd2
  have hex_unique : ∀ t < T, ∃ j < L, eDig j t = 1 ∧ ∀ j' < L, j' ≠ j → eDig j' t = 0 := by
    intro t ht
    have hsum1 := hsum_eDig t ht
    have hex : ∃ j ∈ Finset.range L, eDig j t ≠ 0 := by
      by_contra hno; push Not at hno
      have : ∑ j ∈ Finset.range L, eDig j t = 0 := Finset.sum_eq_zero hno
      omega
    obtain ⟨j, hj_mem, hj_ne⟩ := hex
    have hj : j < L := Finset.mem_range.mp hj_mem
    have hje1 : eDig j t = 1 := by
      have hle := (hEj_props j hj).2.1 t ht; omega
    refine ⟨j, hj, hje1, fun j' hj' hne => ?_⟩
    by_contra hne0
    have hj'1 : eDig j' t = 1 := by
      have hle := (hEj_props j' hj').2.1 t ht; omega
    have h2 : eDig j t + eDig j' t ≤ ∑ k ∈ Finset.range L, eDig k t := by
      have hsub : ({j, j'} : Finset ℕ) ⊆ Finset.range L := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
      have hsum_pair : ∑ k ∈ ({j, j'} : Finset ℕ), eDig k t = eDig j t + eDig j' t :=
        Finset.sum_pair hne.symm
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset hsub
    omega
  -- Choose the sequence of domino indices `idx : Fin T → Fin L`.
  classical
  let idx : Fin T → Fin L := fun t =>
    ⟨(hex_unique t.1 t.2).choose, (hex_unique t.1 t.2).choose_spec.1⟩
  have hidx_one : ∀ t : Fin T, eDig (idx t).1 t.1 = 1 := fun t =>
    (hex_unique t.1 t.2).choose_spec.2.1
  have hidx_zero : ∀ (t : Fin T) (j : ℕ), j < L → j ≠ (idx t).1 → eDig j t.1 = 0 :=
    fun t j hj hne => (hex_unique t.1 t.2).choose_spec.2.2 j hj hne
  -- Compute base-`B` digits of `X = y 9` and `Y = y 10` on `0 .. T`.
  let xSeq (t : ℕ) : ℕ := if ht : t < T then xDig (idx ⟨t, ht⟩).1 t else y 11
  let ySeq (t : ℕ) : ℕ := if ht : t < T then yDig (idx ⟨t, ht⟩).1 t else y 11
  have hxSeq_lt : ∀ t ≤ T, xSeq t < 2 ^ c := fun t _ => by
    dsimp only [xSeq]
    split_ifs with hlt
    · exact ((hEj_props _ (idx ⟨t, hlt⟩).2).2.2.2.1 t hlt).1
    · exact hZ_lt_C
  have hySeq_lt : ∀ t ≤ T, ySeq t < 2 ^ c := fun t _ => by
    dsimp only [ySeq]
    split_ifs with hlt
    · exact ((hEj_props _ (idx ⟨t, hlt⟩).2).2.2.2.2.2 t hlt).1
    · exact hZ_lt_C
  have hX_repr : y 9 = ∑ t ∈ Finset.range (T + 1), xSeq t * B ^ t := by
    rw [Finset.sum_range_succ, ← hX_sum, hX_sum', ← hZBT, hBT_pow]
    have hZ_term : xSeq T * B ^ T = y 11 * B ^ T := by simp [xSeq]
    rw [hZ_term]
    congr 1
    calc ∑ j ∈ Finset.range L, y (domBase j + 1)
        = ∑ j ∈ Finset.range L, ∑ t ∈ Finset.range T, xDig j t * B ^ t :=
          Finset.sum_congr rfl fun j hj =>
            (sum_digits_eq hB2 (hEj_props j (Finset.mem_range.mp hj)).2.2.1).symm
      _ = ∑ t ∈ Finset.range T, (∑ j ∈ Finset.range L, xDig j t) * B ^ t := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ t ∈ Finset.range T, xSeq t * B ^ t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht' : t < T := Finset.mem_range.mp ht
          congr 1
          rw [Finset.sum_eq_single (idx ⟨t, ht'⟩).1]
          · simp [xSeq, ht']
          · intro j hj hne
            have hj' : j < L := Finset.mem_range.mp hj
            exact ((hEj_props j hj').2.2.2.1 t ht').2 (hidx_zero ⟨t, ht'⟩ j hj' hne)
          · intro h; exact absurd (Finset.mem_range.mpr (idx ⟨t, ht'⟩).2) h
  have hY_repr : y 10 = ∑ t ∈ Finset.range (T + 1), ySeq t * B ^ t := by
    rw [Finset.sum_range_succ, ← hY_sum, hY_sum', ← hZBT, hBT_pow]
    have hZ_term : ySeq T * B ^ T = y 11 * B ^ T := by simp [ySeq]
    rw [hZ_term]
    congr 1
    calc ∑ j ∈ Finset.range L, y (domBase j + 2)
        = ∑ j ∈ Finset.range L, ∑ t ∈ Finset.range T, yDig j t * B ^ t :=
          Finset.sum_congr rfl fun j hj =>
            (sum_digits_eq hB2 (hEj_props j (Finset.mem_range.mp hj)).2.2.2.2.1).symm
      _ = ∑ t ∈ Finset.range T, (∑ j ∈ Finset.range L, yDig j t) * B ^ t := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ t ∈ Finset.range T, ySeq t * B ^ t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht' : t < T := Finset.mem_range.mp ht
          congr 1
          rw [Finset.sum_eq_single (idx ⟨t, ht'⟩).1]
          · simp [ySeq, ht']
          · intro j hj hne
            have hj' : j < L := Finset.mem_range.mp hj
            exact ((hEj_props j hj').2.2.2.2.2 t ht').2 (hidx_zero ⟨t, ht'⟩ j hj' hne)
          · intro h; exact absurd (Finset.mem_range.mpr (idx ⟨t, ht'⟩).2) h
  -- Compute base-`B` digits of the RHS of `hX_rec` and `hY_rec`.
  let stepTop (t : ℕ) : ℕ :=
    if t = 0 then encBits I.start.top
    else if ht : t - 1 < T then
      let d := I.dominoes[(idx ⟨t - 1, ht⟩).1]'(idx ⟨t - 1, ht⟩).2
      4 ^ d.top.length * xSeq (t - 1) + encBits d.top
    else 0
  let stepBot (t : ℕ) : ℕ :=
    if t = 0 then encBits I.start.bottom
    else if ht : t - 1 < T then
      let d := I.dominoes[(idx ⟨t - 1, ht⟩).1]'(idx ⟨t - 1, ht⟩).2
      4 ^ d.bottom.length * ySeq (t - 1) + encBits d.bottom
    else 0
  have hstepTop_lt : ∀ t < T + 1, stepTop t < B := fun t _ => by
    dsimp only [stepTop]
    split_ifs with h0 ht1
    · have h1 : encBits I.start.top < 4 ^ I.start.top.length := encBits_lt _
      have h2 : I.start.top.length ≤ K := (mpcpMaxLen_ge (by simp)).1
      have h3 : 4 ^ I.start.top.length ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) h2
      have h4 : 4 ^ K ≤ 4 ^ K * 2 ^ c := Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) c)
      omega
    · set d := I.dominoes[(idx ⟨t - 1, ht1⟩).1]'(idx ⟨t - 1, ht1⟩).2
      have hd_mem : d ∈ I.start :: I.dominoes := List.mem_cons_of_mem _ (List.getElem_mem _)
      have hlen : d.top.length ≤ K := (mpcpMaxLen_ge hd_mem).1
      have h4le : 4 ^ d.top.length ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) hlen
      have hxlt : xSeq (t - 1) < 2 ^ c := hxSeq_lt (t - 1) (by omega)
      have henc : encBits d.top < 4 ^ d.top.length := encBits_lt _
      have hmul : 4 ^ d.top.length * (xSeq (t - 1) + 1) ≤ 4 ^ K * 2 ^ c :=
        Nat.mul_le_mul h4le (by omega)
      have hadd : 4 ^ d.top.length * xSeq (t - 1) + 4 ^ d.top.length =
          4 ^ d.top.length * (xSeq (t - 1) + 1) := by ring
      omega
    · omega
  have hstepBot_lt : ∀ t < T + 1, stepBot t < B := fun t _ => by
    dsimp only [stepBot]
    split_ifs with h0 ht1
    · have h1 : encBits I.start.bottom < 4 ^ I.start.bottom.length := encBits_lt _
      have h2 : I.start.bottom.length ≤ K := (mpcpMaxLen_ge (by simp)).2
      have h3 : 4 ^ I.start.bottom.length ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) h2
      have h4 : 4 ^ K ≤ 4 ^ K * 2 ^ c := Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) c)
      omega
    · set d := I.dominoes[(idx ⟨t - 1, ht1⟩).1]'(idx ⟨t - 1, ht1⟩).2
      have hd_mem : d ∈ I.start :: I.dominoes := List.mem_cons_of_mem _ (List.getElem_mem _)
      have hlen : d.bottom.length ≤ K := (mpcpMaxLen_ge hd_mem).2
      have h4le : 4 ^ d.bottom.length ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) hlen
      have hylt : ySeq (t - 1) < 2 ^ c := hySeq_lt (t - 1) (by omega)
      have henc : encBits d.bottom < 4 ^ d.bottom.length := encBits_lt _
      have hmul : 4 ^ d.bottom.length * (ySeq (t - 1) + 1) ≤ 4 ^ K * 2 ^ c :=
        Nat.mul_le_mul h4le (by omega)
      have hadd : 4 ^ d.bottom.length * ySeq (t - 1) + 4 ^ d.bottom.length =
          4 ^ d.bottom.length * (ySeq (t - 1) + 1) := by ring
      omega
    · omega
  have hX_rhs : y 9 = ∑ t ∈ Finset.range (T + 1), stepTop t * B ^ t := by
    rw [hX_rec, hTop_sum, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    have h0 : stepTop 0 = encBits I.start.top := rfl
    rw [h0]; congr 1
    have hsum_top : ∑ j ∈ Finset.range L, y (domBase j + 10) =
        ∑ t ∈ Finset.range T, stepTop (t + 1) * B ^ t := by
      calc ∑ j ∈ Finset.range L, y (domBase j + 10)
          = ∑ j ∈ Finset.range L,
              (4 ^ (I.dominoes.getD j ⟨[], []⟩).top.length * y (domBase j + 1) +
                encBits (I.dominoes.getD j ⟨[], []⟩).top * y (domBase j + 0)) :=
            Finset.sum_congr rfl fun j hj => (hdom_head j (Finset.mem_range.mp hj)).2.1
        _ = ∑ j ∈ Finset.range L, ∑ t ∈ Finset.range T,
              (4 ^ (I.dominoes.getD j ⟨[], []⟩).top.length * xDig j t +
                encBits (I.dominoes.getD j ⟨[], []⟩).top * eDig j t) * B ^ t := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < L := Finset.mem_range.mp hj
            rw [← sum_digits_eq hB2 (hEj_props j hj').2.2.1,
              ← sum_digits_eq hB2 (hEj_props j hj').1, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t ∈ Finset.range T,
              (∑ j ∈ Finset.range L,
                (4 ^ (I.dominoes.getD j ⟨[], []⟩).top.length * xDig j t +
                  encBits (I.dominoes.getD j ⟨[], []⟩).top * eDig j t)) * B ^ t := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ t ∈ Finset.range T, stepTop (t + 1) * B ^ t := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht' : t < T := Finset.mem_range.mp ht
            congr 1
            rw [Finset.sum_eq_single (idx ⟨t, ht'⟩).1]
            · have hget : I.dominoes.getD (idx ⟨t, ht'⟩).1 ⟨[], []⟩ =
                  I.dominoes[(idx ⟨t, ht'⟩).1]'(idx ⟨t, ht'⟩).2 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (idx ⟨t, ht'⟩).2]
                rfl
              rw [hget]
              simp [stepTop, xSeq, ht', hidx_one ⟨t, ht'⟩]
            · intro j hj hne
              have hj' : j < L := Finset.mem_range.mp hj
              have he0 := hidx_zero ⟨t, ht'⟩ j hj' hne
              have hx0 := ((hEj_props j hj').2.2.2.1 t ht').2 he0
              simp [he0, hx0]
            · intro h; exact absurd (Finset.mem_range.mpr (idx ⟨t, ht'⟩).2) h
    rw [hsum_top, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
  have hY_rhs : y 10 = ∑ t ∈ Finset.range (T + 1), stepBot t * B ^ t := by
    rw [hY_rec, hBot_sum, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    have h0 : stepBot 0 = encBits I.start.bottom := rfl
    rw [h0]; congr 1
    have hsum_bot : ∑ j ∈ Finset.range L, y (domBase j + 13) =
        ∑ t ∈ Finset.range T, stepBot (t + 1) * B ^ t := by
      calc ∑ j ∈ Finset.range L, y (domBase j + 13)
          = ∑ j ∈ Finset.range L,
              (4 ^ (I.dominoes.getD j ⟨[], []⟩).bottom.length * y (domBase j + 2) +
                encBits (I.dominoes.getD j ⟨[], []⟩).bottom * y (domBase j + 0)) :=
            Finset.sum_congr rfl fun j hj => (hdom_head j (Finset.mem_range.mp hj)).2.2.1
        _ = ∑ j ∈ Finset.range L, ∑ t ∈ Finset.range T,
              (4 ^ (I.dominoes.getD j ⟨[], []⟩).bottom.length * yDig j t +
                encBits (I.dominoes.getD j ⟨[], []⟩).bottom * eDig j t) * B ^ t := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < L := Finset.mem_range.mp hj
            rw [← sum_digits_eq hB2 (hEj_props j hj').2.2.2.2.1,
              ← sum_digits_eq hB2 (hEj_props j hj').1, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t ∈ Finset.range T,
              (∑ j ∈ Finset.range L,
                (4 ^ (I.dominoes.getD j ⟨[], []⟩).bottom.length * yDig j t +
                  encBits (I.dominoes.getD j ⟨[], []⟩).bottom * eDig j t)) * B ^ t := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ t ∈ Finset.range T, stepBot (t + 1) * B ^ t := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht' : t < T := Finset.mem_range.mp ht
            congr 1
            rw [Finset.sum_eq_single (idx ⟨t, ht'⟩).1]
            · have hget : I.dominoes.getD (idx ⟨t, ht'⟩).1 ⟨[], []⟩ =
                  I.dominoes[(idx ⟨t, ht'⟩).1]'(idx ⟨t, ht'⟩).2 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (idx ⟨t, ht'⟩).2]
                rfl
              rw [hget]
              simp [stepBot, ySeq, ht', hidx_one ⟨t, ht'⟩]
            · intro j hj hne
              have hj' : j < L := Finset.mem_range.mp hj
              have he0 := hidx_zero ⟨t, ht'⟩ j hj' hne
              have hy0 := ((hEj_props j hj').2.2.2.2.2 t ht').2 he0
              simp [he0, hy0]
            · intro h; exact absurd (Finset.mem_range.mpr (idx ⟨t, ht'⟩).2) h
    rw [hsum_bot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
  -- Equate base-`B` digits to read off the recurrence for `xSeq` and `ySeq`.
  have hxSeq_lt_B : ∀ t < T + 1, xSeq t < B := fun t ht => by
    have h1 := hxSeq_lt t (by omega)
    have h2 : 2 ^ c ≤ 4 ^ K * 2 ^ c := Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) K)
    omega
  have hySeq_lt_B : ∀ t < T + 1, ySeq t < B := fun t ht => by
    have h1 := hySeq_lt t (by omega)
    have h2 : 2 ^ c ≤ 4 ^ K * 2 ^ c := Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) K)
    omega
  have hx_eq_step : ∀ t < T + 1, xSeq t = stepTop t := fun t ht => by
    have h1 := digit_sum_range hB2 (T + 1) xSeq hxSeq_lt_B t
    have h2 := digit_sum_range hB2 (T + 1) stepTop hstepTop_lt t
    rw [← hX_repr, hX_rhs] at h1
    simp only [h1, ht, ↓reduceIte] at h2
    exact h2
  have hy_eq_step : ∀ t < T + 1, ySeq t = stepBot t := fun t ht => by
    have h1 := digit_sum_range hB2 (T + 1) ySeq hySeq_lt_B t
    have h2 := digit_sum_range hB2 (T + 1) stepBot hstepBot_lt t
    rw [← hY_repr, hY_rhs] at h1
    simp only [h1, ht, ↓reduceIte] at h2
    exact h2
  -- Assemble the domino list `ds` and prove by induction on `t ≤ T` that `xSeq t` and `ySeq t`
  -- encode the accumulated top/bottom strings.
  let ds : List (Domino Bool) :=
    (List.finRange T).map fun t => I.dominoes[(idx t).1]'(idx t).2
  have hds_mem : ∀ d ∈ ds, d ∈ I.dominoes := by
    intro d hd
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hd
    exact List.getElem_mem (idx t).2
  have hind : ∀ t ≤ T,
      xSeq t = encBits (I.start.top ++ tops (ds.take t)) ∧
      ySeq t = encBits (I.start.bottom ++ bottoms (ds.take t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hx0 := hx_eq_step 0 (Nat.succ_pos T)
      have hy0 := hy_eq_step 0 (Nat.succ_pos T)
      simp only [List.take_zero, tops_nil, List.append_nil, bottoms_nil] at hx0 hy0 ⊢
      exact ⟨hx0, hy0⟩
    | succ t ih =>
      intro ht
      obtain ⟨ihx, ihy⟩ := ih (by omega)
      have ht' : t < T := by omega
      have htake : ds.take (t + 1) =
          ds.take t ++ [I.dominoes[(idx ⟨t, ht'⟩).1]'(idx ⟨t, ht'⟩).2] := by
        have hlen : t < ds.length := by simp [ds, ht']
        rw [List.take_succ_eq_append_getElem hlen]
        congr 2
        simp [ds]
      have hx1 := hx_eq_step (t + 1) (by omega)
      have hy1 := hy_eq_step (t + 1) (by omega)
      simp only [stepTop, stepBot, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, ht', ↓reduceDIte] at hx1 hy1
      constructor
      · rw [htake, tops_append, tops_cons, tops_nil, List.append_nil, ← List.append_assoc,
          encBits_append, ← ihx, hx1]
        ring
      · rw [htake, bottoms_append, bottoms_cons, bottoms_nil, List.append_nil, ← List.append_assoc,
          encBits_append, ← ihy, hy1]
        ring
  obtain ⟨hxT, hyT⟩ := hind T le_rfl
  have htakeT : ds.take T = ds := List.take_of_length_le (by simp [ds])
  rw [htakeT] at hxT hyT
  have heq_enc : encBits (I.start.top ++ tops ds) = encBits (I.start.bottom ++ bottoms ds) := by
    rw [← hxT, ← hyT]
    simp [xSeq, ySeq]
  exact ⟨ds, hds_mem, encBits_injective heq_enc⟩

/-! ## 4. Primitive Recursiveness of `mpcpCircuit` -/

private theorem primrec_pow4 : Primrec fun n : ℕ => 4 ^ n := by
  have hstep : Primrec₂ fun (_ : ℕ) (sb : ℕ × ℕ) => 4 * sb.1 :=
    Primrec.nat_mul.comp (Primrec.const 4) (Primrec.fst.comp Primrec.snd)
  refine (Primrec.list_foldl Primrec.list_range (Primrec.const 1) hstep).of_eq fun n => ?_
  have haux : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc _ => 4 * acc) init = init * 4 ^ l.length := by
    intro l; induction l with
    | nil => intro init; simp
    | cons _ l ih => intro init; simp [ih, pow_succ']; ring
  simpa using haux (List.range n) 1

private theorem primrec_mpcpMaxLen : Primrec mpcpMaxLen := by
  have hstep : Primrec₂ fun (_ : MInstance Bool) (sb : ℕ × Domino Bool) =>
      max sb.1 (max sb.2.top.length sb.2.bottom.length) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_max.comp
        (Primrec.list_length.comp (Domino.primrec_top.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_length.comp (Domino.primrec_bottom.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_foldl
    (Primrec.list_cons.comp MInstance.primrec_start MInstance.primrec_dominoes)
    (Primrec.const 1) hstep

private theorem primrec_remap_const_circuit {α : Type} [Primcodable α] (circ : List NatEq)
    {finp : α → List ℕ} {foff : α → ℕ} (hfinp : Primrec finp) (hfoff : Primrec foff) :
    Primrec fun a => circ.map (NatEq.remap (wireMap (finp a) (foff a))) :=
  Primrec.list_map (Primrec.const circ)
    (primrec_natEq_remap_wireMap.comp
      (Primrec.pair (Primrec.pair (hfinp.comp Primrec.fst) (hfoff.comp Primrec.fst)) Primrec.snd))

private theorem primrec_prevWire (c0 off : ℕ) :
    Primrec fun j : ℕ => if j = 0 then c0 else domBase (j - 1) + off :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const c0)
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 26)
        (Primrec.nat_mul.comp (Primrec.const 19)
          (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))))
      (Primrec.const off))

theorem primrec_mpcpCircuit : Primrec mpcpCircuit := by
  have hL : Primrec fun I : MInstance Bool => I.dominoes.length :=
    Primrec.list_length.comp MInstance.primrec_dominoes
  have hD : Primrec fun I : MInstance Bool => 2 * mpcpMaxLen I + I.dominoes.length + 3 :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_mpcpMaxLen) hL)
      (Primrec.const 3)
  have hgb : Primrec fun I : MInstance Bool => gadgetBase I.dominoes.length :=
    Primrec.nat_add.comp (Primrec.const 26) (Primrec.nat_mul.comp (Primrec.const 19) hL)
  have hmb : Primrec fun I : MInstance Bool => maskBase I.dominoes.length :=
    Primrec.nat_add.comp hgb (Primrec.const (3 * powAuxCount))
  have hc {α : Type} [Primcodable α] {fa fc : α → ℕ} (ha : Primrec fa) (hc' : Primrec fc) :
      Primrec fun x => NatEq.const (fa x) (fc x) := primrec₂_natEq_const.comp ha hc'
  have hcp {α : Type} [Primcodable α] {fa fb : α → ℕ} (ha : Primrec fa) (hb : Primrec fb) :
      Primrec fun x => NatEq.copy (fa x) (fb x) := primrec₂_natEq_copy.comp ha hb
  have hadd {α : Type} [Primcodable α] {fa fb fc : α → ℕ} (ha : Primrec fa) (hb : Primrec fb)
      (hc' : Primrec fc) : Primrec fun x => NatEq.add (fa x) (fb x) (fc x) :=
    primrec_natEq_add.comp (Primrec.pair ha (Primrec.pair hb hc'))
  have hmul {α : Type} [Primcodable α] {fa fb fc : α → ℕ} (ha : Primrec fa) (hb : Primrec fb)
      (hc' : Primrec fc) : Primrec fun x => NatEq.mul (fa x) (fb x) (fc x) :=
    primrec_natEq_mul.comp (Primrec.pair ha (Primrec.pair hb hc'))
  have hlist_cons {α β : Type} [Primcodable α] [Primcodable β] {f : α → β} {g : α → List β}
      (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x :: g x :=
    Primrec.list_cons.comp hf hg
  have hhead : Primrec fun I : MInstance Bool =>
      [ NatEq.const 12 1, .const 13 2, .const 14 (2 * mpcpMaxLen I + I.dominoes.length + 3),
        .const 17 (encBits I.start.top), .const 18 (encBits I.start.bottom),
        .const 21 0, .const 22 0, .const 23 0, .const 24 0, .const 25 0,
        .add 3 12 2, .add 1 14 4, .add 6 12 5, .mul 8 6 15, .add 15 12 7, .mul 11 7 16,
        .copy (prevSumE I.dominoes.length) 8,
        .add (prevSumX I.dominoes.length) 16 9,
        .add (prevSumY I.dominoes.length) 16 10,
        .mul 5 (prevTopSum I.dominoes.length) 19, .add 17 19 9,
        .mul 5 (prevBotSum I.dominoes.length) 20, .add 18 20 10 ] := by
    have ht0 : Primrec fun I : MInstance Bool => encBits I.start.top :=
      primrec_encBits.comp (Domino.primrec_top.comp MInstance.primrec_start)
    have hb0 : Primrec fun I : MInstance Bool => encBits I.start.bottom :=
      primrec_encBits.comp (Domino.primrec_bottom.comp MInstance.primrec_start)
    exact hlist_cons (Primrec.const _) (hlist_cons (Primrec.const _)
      (hlist_cons (hc (Primrec.const 14) hD)
        (hlist_cons (hc (Primrec.const 17) ht0) (hlist_cons (hc (Primrec.const 18) hb0)
          (hlist_cons (Primrec.const _) (hlist_cons (Primrec.const _)
            (hlist_cons (Primrec.const _) (hlist_cons (Primrec.const _)
              (hlist_cons (Primrec.const _) (hlist_cons (Primrec.const _)
                (hlist_cons (Primrec.const _) (hlist_cons (Primrec.const _)
                  (hlist_cons (Primrec.const _) (hlist_cons (Primrec.const _)
                    (hlist_cons (Primrec.const _)
                      (hlist_cons (hcp ((primrec_prevWire 21 14).comp hL) (Primrec.const 8))
                        (hlist_cons (hadd ((primrec_prevWire 22 15).comp hL)
                            (Primrec.const 16) (Primrec.const 9))
                          (hlist_cons (hadd ((primrec_prevWire 23 16).comp hL)
                              (Primrec.const 16) (Primrec.const 10))
                            (hlist_cons (hmul (Primrec.const 5)
                                ((primrec_prevWire 24 17).comp hL) (Primrec.const 19))
                              (hlist_cons (Primrec.const _)
                                (hlist_cons (hmul (Primrec.const 5)
                                    ((primrec_prevWire 25 18).comp hL) (Primrec.const 20))
                                  (Primrec.const _))))))))))))))))))))))
  have hp1 : Primrec fun I : MInstance Bool =>
      powCircuit.map (NatEq.remap (wireMap [13, 1, 2] (gadgetBase I.dominoes.length))) :=
    primrec_remap_const_circuit powCircuit (Primrec.const [13, 1, 2]) hgb
  have hp2 : Primrec fun I : MInstance Bool =>
      powCircuit.map
        (NatEq.remap (wireMap [13, 4, 5] (gadgetBase I.dominoes.length + powAuxCount))) :=
    primrec_remap_const_circuit powCircuit (Primrec.const [13, 4, 5])
      (Primrec.nat_add.comp hgb (Primrec.const powAuxCount))
  have hp3 : Primrec fun I : MInstance Bool =>
      powCircuit.map
        (NatEq.remap (wireMap [5, 0, 7] (gadgetBase I.dominoes.length + 2 * powAuxCount))) :=
    primrec_remap_const_circuit powCircuit (Primrec.const [5, 0, 7])
      (Primrec.nat_add.comp hgb (Primrec.const (2 * powAuxCount)))
  have hmZ : Primrec fun I : MInstance Bool =>
      maskCircuit.map (NatEq.remap (wireMap [11, 3] (maskBase I.dominoes.length))) :=
    primrec_remap_const_circuit maskCircuit (Primrec.const [11, 3]) hmb
  have hdomEqs : Primrec₂ dominoEqs := by
    have hd : Primrec fun p : MInstance Bool × ℕ => p.1.dominoes.getD p.2 ⟨[], []⟩ :=
      (Primrec.list_getD ⟨[], []⟩).comp (MInstance.primrec_dominoes.comp Primrec.fst) Primrec.snd
    have hb0 : Primrec fun p : MInstance Bool × ℕ => domBase p.2 :=
      Primrec.nat_add.comp (Primrec.const 26) (Primrec.nat_mul.comp (Primrec.const 19) Primrec.snd)
    have hbo (k : ℕ) : Primrec fun p : MInstance Bool × ℕ => domBase p.2 + k :=
      Primrec.nat_add.comp hb0 (Primrec.const k)
    have hmbj : Primrec fun p : MInstance Bool × ℕ =>
        maskBase p.1.dominoes.length + (1 + 3 * p.2) * maskAuxCount :=
      Primrec.nat_add.comp (hmb.comp Primrec.fst)
        (Primrec.nat_mul.comp
          (Primrec.nat_add.comp (Primrec.const 1)
            (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd))
          (Primrec.const maskAuxCount))
    have htop4 : Primrec fun p : MInstance Bool × ℕ =>
        4 ^ (p.1.dominoes.getD p.2 ⟨[], []⟩).top.length :=
      primrec_pow4.comp (Primrec.list_length.comp (Domino.primrec_top.comp hd))
    have htopE : Primrec fun p : MInstance Bool × ℕ =>
        encBits (p.1.dominoes.getD p.2 ⟨[], []⟩).top :=
      primrec_encBits.comp (Domino.primrec_top.comp hd)
    have hbot4 : Primrec fun p : MInstance Bool × ℕ =>
        4 ^ (p.1.dominoes.getD p.2 ⟨[], []⟩).bottom.length :=
      primrec_pow4.comp (Primrec.list_length.comp (Domino.primrec_bottom.comp hd))
    have hbotE : Primrec fun p : MInstance Bool × ℕ =>
        encBits (p.1.dominoes.getD p.2 ⟨[], []⟩).bottom :=
      primrec_encBits.comp (Domino.primrec_bottom.comp hd)
    have hd_lin : Primrec fun p : MInstance Bool × ℕ =>
        let b := domBase p.2
        let d := p.1.dominoes.getD p.2 ⟨[], []⟩
        [ NatEq.mul (b + 0) 3 (b + 3), .const (b + 4) (4 ^ d.top.length),
          .const (b + 5) (encBits d.top), .const (b + 6) (4 ^ d.bottom.length),
          .const (b + 7) (encBits d.bottom), .mul (b + 4) (b + 1) (b + 8),
          .mul (b + 5) (b + 0) (b + 9), .add (b + 8) (b + 9) (b + 10),
          .mul (b + 6) (b + 2) (b + 11), .mul (b + 7) (b + 0) (b + 12),
          .add (b + 11) (b + 12) (b + 13), .add (prevSumE p.2) (b + 0) (b + 14),
          .add (prevSumX p.2) (b + 1) (b + 15), .add (prevSumY p.2) (b + 2) (b + 16),
          .add (prevTopSum p.2) (b + 10) (b + 17), .add (prevBotSum p.2) (b + 13) (b + 18) ] :=
      hlist_cons (hmul (hbo 0) (Primrec.const 3) (hbo 3))
        (hlist_cons (hc (hbo 4) htop4) (hlist_cons (hc (hbo 5) htopE)
          (hlist_cons (hc (hbo 6) hbot4) (hlist_cons (hc (hbo 7) hbotE)
            (hlist_cons (hmul (hbo 4) (hbo 1) (hbo 8)) (hlist_cons (hmul (hbo 5) (hbo 0) (hbo 9))
              (hlist_cons (hadd (hbo 8) (hbo 9) (hbo 10))
                (hlist_cons (hmul (hbo 6) (hbo 2) (hbo 11))
                  (hlist_cons (hmul (hbo 7) (hbo 0) (hbo 12))
                    (hlist_cons (hadd (hbo 11) (hbo 12) (hbo 13))
                      (hlist_cons
                        (hadd ((primrec_prevWire 21 14).comp Primrec.snd) (hbo 0) (hbo 14))
                        (hlist_cons
                          (hadd ((primrec_prevWire 22 15).comp Primrec.snd) (hbo 1) (hbo 15))
                          (hlist_cons
                            (hadd ((primrec_prevWire 23 16).comp Primrec.snd) (hbo 2) (hbo 16))
                            (hlist_cons
                              (hadd ((primrec_prevWire 24 17).comp Primrec.snd) (hbo 10) (hbo 17))
                              (hlist_cons
                                (hadd ((primrec_prevWire 25 18).comp Primrec.snd) (hbo 13) (hbo 18))
                                (Primrec.const []))))))))))))))))
    have hpair2 (fa fb : MInstance Bool × ℕ → ℕ) (hfa : Primrec fa) (hfb : Primrec fb) :
        Primrec fun p => [fa p, fb p] :=
      hlist_cons hfa (hlist_cons hfb (Primrec.const []))
    have hm1 :=
      primrec_remap_const_circuit maskCircuit (hpair2 _ _ (hbo 0) (Primrec.const 8)) hmbj
    have hm2 := primrec_remap_const_circuit maskCircuit (hpair2 _ _ (hbo 1) (hbo 3))
      (Primrec.nat_add.comp hmbj (Primrec.const maskAuxCount))
    have hm3 := primrec_remap_const_circuit maskCircuit (hpair2 _ _ (hbo 2) (hbo 3))
      (Primrec.nat_add.comp hmbj (Primrec.const (2 * maskAuxCount)))
    exact Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp hd_lin hm1) hm2) hm3
  have hdoms : Primrec fun I : MInstance Bool =>
      (List.range I.dominoes.length).flatMap (dominoEqs I) :=
    Primrec.list_flatMap (Primrec.list_range.comp hL) hdomEqs
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp hhead hp1) hp2) hp3) hmZ) hdoms

end Papers.arxiv_2301_03708
