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

public import Papers.arxiv_2301_03708.Defs
public import Papers.arxiv_2301_03708.DiophantineCircuit
public import Papers.arxiv_2301_03708.DiophantinePCPCircuit
public import Papers.arxiv_2301_03708.SquarefreeCompiler
public import CslibFrontier.Computability.PostCorrespondence.Basic
public import CslibFrontier.Computability.PostCorrespondence.Undecidable

import Papers.arxiv_2301_03708.BaseBMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completeness of `mpcpCircuit` and End-to-End Reduction to `(CapSharpComp, PosIntPoly)`

This module completes the Diophantine MPCP encoding from `DiophantinePCPCircuit.lean`:
1. `mpcpCircuit_complete` and `mpcpCircuit_solvable_iff`:
   `I.Solvable ↔ ∃ y : ℕ → ℕ, ∀ eq ∈ mpcpCircuit I, eq.holds y`.
2. `codeToCapSharp`, `codeToPosIntPoly`, `primrec_codeToCapSharp`, `primrec_codeToPosIntPoly`,
   and `codeToCapSharp_le_iff_not_dom`: composes `Cslib.PostCorrespondence.mReduction`,
   `mpcpCircuit`, and `compileNatEqs` to reduce the complement of the halting problem to
   pointwise polynomial domination of `capSharpMaxSC`.
-/

public section

namespace Papers.arxiv_2301_03708

open Cslib.PostCorrespondence

/-! ## 1. Completeness of `mpcpCircuit` -/

/-- Completeness: any valid MPCP solution `I.Solvable` induces an `ℕ`-solution to
`mpcpCircuit I`. -/
private theorem mpcpCircuit_complete (I : MInstance Bool) (hsol : I.Solvable) :
    ∃ y : ℕ → ℕ, ∀ eq ∈ mpcpCircuit I, eq.holds y := by
  classical
  obtain ⟨ds, hds_mem, hds_eq⟩ := hsol
  set L := I.dominoes.length with hL_def
  set K := mpcpMaxLen I with hK_def
  set D := 2 * K + L + 3 with hD_def
  set T := ds.length
  have hK1 : 1 ≤ K := mpcpMaxLen_pos I
  -- Choose index `idx t < L` for each domino `ds[t]`.
  have hidx_ex : ∀ t : Fin T, ∃ j : Fin L, I.dominoes[j.1]'j.2 = ds[t.1]'t.2 := fun t => by
    have hmem : ds[t.1]'t.2 ∈ I.dominoes := hds_mem _ (List.getElem_mem t.2)
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨j, hj⟩, hget⟩
  let idx : Fin T → Fin L := fun t => (hidx_ex t).choose
  have hidx_eq : ∀ t : Fin T, I.dominoes[(idx t).1]'(idx t).2 = ds[t.1]'t.2 := fun t =>
    (hidx_ex t).choose_spec
  let c := 2 * (T + 1) * K + 1
  let C := 2 ^ c
  let cMask := C - 1
  let b := c + D
  let B := 2 ^ b
  let B' := B - 1
  let BT := B ^ T
  let Q' := geomSum B T
  have hcb : c < b := by omega
  have hb1 : 1 ≤ b := by omega
  have hB2 : 2 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb1
    simpa [B] using this
  -- Accumulated strings at step `t ≤ T`.
  let topVal (t : ℕ) : ℕ := encBits (I.start.top ++ tops (ds.take t))
  let botVal (t : ℕ) : ℕ := encBits (I.start.bottom ++ bottoms (ds.take t))
  have htop_len : ∀ t ≤ T, (I.start.top ++ tops (ds.take t)).length ≤ (t + 1) * K := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [List.take_zero, tops_nil, List.append_nil, zero_add, one_mul]
      exact (mpcpMaxLen_ge (by simp)).1
    | succ t ih =>
      intro ht
      have htake : ds.take (t + 1) = ds.take t ++ [ds[t]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, tops_append, tops_cons, tops_nil, List.append_nil, ← List.append_assoc,
        List.length_append]
      have h1 := ih (by omega)
      have h2 : (ds[t]'(by omega)).top.length ≤ K :=
        (mpcpMaxLen_ge (List.mem_cons_of_mem _ (hds_mem _ (List.getElem_mem (by omega))))).1
      have h3 : (t + 1) * K + K = (t + 1 + 1) * K := by ring
      omega
  have hbot_len : ∀ t ≤ T, (I.start.bottom ++ bottoms (ds.take t)).length ≤ (t + 1) * K := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [List.take_zero, bottoms_nil, List.append_nil, zero_add, one_mul]
      exact (mpcpMaxLen_ge (by simp)).2
    | succ t ih =>
      intro ht
      have htake : ds.take (t + 1) = ds.take t ++ [ds[t]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, bottoms_append, bottoms_cons, bottoms_nil, List.append_nil, ← List.append_assoc,
        List.length_append]
      have h1 := ih (by omega)
      have h2 : (ds[t]'(by omega)).bottom.length ≤ K :=
        (mpcpMaxLen_ge (List.mem_cons_of_mem _ (hds_mem _ (List.getElem_mem (by omega))))).2
      have h3 : (t + 1) * K + K = (t + 1 + 1) * K := by ring
      omega
  have htop_lt_C : ∀ t ≤ T, topVal t < C := fun t ht => by
    have h1 := encBits_lt (I.start.top ++ tops (ds.take t))
    have h2 : (I.start.top ++ tops (ds.take t)).length ≤ (T + 1) * K :=
      (htop_len t ht).trans (Nat.mul_le_mul_right K (by omega))
    have h3 : 4 ^ (I.start.top ++ tops (ds.take t)).length ≤ 4 ^ ((T + 1) * K) :=
      Nat.pow_le_pow_right (by norm_num) h2
    have h4 : 4 ^ ((T + 1) * K) = 2 ^ (2 * ((T + 1) * K)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    have h5 : 2 ^ (2 * ((T + 1) * K)) < 2 ^ c :=
      Nat.pow_lt_pow_right (by norm_num) (by dsimp only [c]; ring_nf; omega)
    dsimp only [topVal, C]; omega
  have hbot_lt_C : ∀ t ≤ T, botVal t < C := fun t ht => by
    have h1 := encBits_lt (I.start.bottom ++ bottoms (ds.take t))
    have h2 : (I.start.bottom ++ bottoms (ds.take t)).length ≤ (T + 1) * K :=
      (hbot_len t ht).trans (Nat.mul_le_mul_right K (by omega))
    have h3 : 4 ^ (I.start.bottom ++ bottoms (ds.take t)).length ≤ 4 ^ ((T + 1) * K) :=
      Nat.pow_le_pow_right (by norm_num) h2
    have h4 : 4 ^ ((T + 1) * K) = 2 ^ (2 * ((T + 1) * K)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    have h5 : 2 ^ (2 * ((T + 1) * K)) < 2 ^ c :=
      Nat.pow_lt_pow_right (by norm_num) (by dsimp only [c]; ring_nf; omega)
    dsimp only [botVal, C]; omega
  let Z := topVal T
  have hZ_eq_bot : Z = botVal T := by
    dsimp only [Z, topVal, botVal]
    rw [show ds.take T = ds from List.take_length]
    exact congrArg encBits hds_eq
  -- Per-domino packed values `Ej, Xj, Yj`.
  let eDig (j t : ℕ) : ℕ :=
    if ht : t < T then (if (idx ⟨t, ht⟩).1 = j then 1 else 0) else 0
  let xDig (j t : ℕ) : ℕ :=
    if ht : t < T then (if (idx ⟨t, ht⟩).1 = j then topVal t else 0) else 0
  let yDig (j t : ℕ) : ℕ :=
    if ht : t < T then (if (idx ⟨t, ht⟩).1 = j then botVal t else 0) else 0
  let Ej (j : ℕ) : ℕ := ∑ t ∈ Finset.range T, eDig j t * B ^ t
  let Xj (j : ℕ) : ℕ := ∑ t ∈ Finset.range T, xDig j t * B ^ t
  let Yj (j : ℕ) : ℕ := ∑ t ∈ Finset.range T, yDig j t * B ^ t
  let topTerm (j : ℕ) : ℕ :=
    let d := I.dominoes.getD j ⟨[], []⟩
    4 ^ d.top.length * Xj j + encBits d.top * Ej j
  let botTerm (j : ℕ) : ℕ :=
    let d := I.dominoes.getD j ⟨[], []⟩
    4 ^ d.bottom.length * Yj j + encBits d.bottom * Ej j
  let X := (∑ j ∈ Finset.range L, Xj j) + Z * BT
  let Y := (∑ j ∈ Finset.range L, Yj j) + Z * BT
  -- Verify `MaskRel` witnesses and `PowRel` witnesses.
  have hC_lt_B : C < B := Nat.pow_lt_pow_right (by norm_num) hcb
  have hEj_lt : ∀ j, Ej j < B ^ T := fun j => by
    have hle : Ej j ≤ geomSum B T := by
      rw [geomSum_eq]
      exact Finset.sum_le_sum fun t _ => by
        have h1 : eDig j t ≤ 1 := by dsimp only [eDig]; split_ifs <;> omega
        simpa using Nat.mul_le_mul_right (B ^ t) h1
    have hgt : geomSum B T < B ^ T := by
      have hm := geomSum_mul (by omega : 1 ≤ B) T
      have h1 : geomSum B T ≤ geomSum B T * (B - 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  have hXj_lt : ∀ j, Xj j < B ^ T := fun j => by
    have hdig : ∀ t < T, xDig j t < B := fun t ht => by
      dsimp only [xDig]; split_ifs
      · exact lt_trans (htop_lt_C t (by omega)) hC_lt_B
      · omega
    have hbound : ∀ t ∈ Finset.range T, xDig j t * B ^ t ≤ (B - 1) * B ^ t := fun t ht =>
      Nat.mul_le_mul_right _ (by have := hdig t (Finset.mem_range.mp ht); omega)
    calc Xj j ≤ ∑ t ∈ Finset.range T, (B - 1) * B ^ t := Finset.sum_le_sum hbound
      _ = geomSum B T * (B - 1) := by rw [← Finset.mul_sum, mul_comm, geomSum_eq]
      _ < B ^ T := by have := geomSum_mul (by omega : 1 ≤ B) T; omega
  have hYj_lt : ∀ j, Yj j < B ^ T := fun j => by
    have hdig : ∀ t < T, yDig j t < B := fun t ht => by
      dsimp only [yDig]; split_ifs
      · exact lt_trans (hbot_lt_C t (by omega)) hC_lt_B
      · omega
    have hbound : ∀ t ∈ Finset.range T, yDig j t * B ^ t ≤ (B - 1) * B ^ t := fun t ht =>
      Nat.mul_le_mul_right _ (by have := hdig t (Finset.mem_range.mp ht); omega)
    calc Yj j ≤ ∑ t ∈ Finset.range T, (B - 1) * B ^ t := Finset.sum_le_sum hbound
      _ = geomSum B T * (B - 1) := by rw [← Finset.mul_sum, mul_comm, geomSum_eq]
      _ < B ^ T := by have := geomSum_mul (by omega : 1 ≤ B) T; omega
  have hmask_E : ∀ j, MaskRel (Ej j) Q' := fun j => by
    rw [show Q' = geomSum (2 ^ b) T from rfl, maskRel_geomSum_iff hb1]
    refine ⟨hEj_lt j, fun t ht => ?_⟩
    have hdig := digit_sum_range hB2 T (eDig j)
      (fun k _ => by dsimp only [eDig]; split_ifs <;> omega) t
    simp only [ht, ↓reduceIte] at hdig
    change (Ej j / B ^ t) % B ≤ 1
    rw [hdig]
    dsimp only [eDig]; split_ifs <;> omega
  have hmask_X : ∀ j, MaskRel (Xj j) (Ej j * cMask) := fun j => by
    rw [show cMask = 2 ^ c - 1 from rfl, maskRel_mul_cMask_iff hcb (hmask_E j)]
    refine ⟨hXj_lt j, fun t ht => ?_⟩
    have hdX := digit_sum_range hB2 T (xDig j) (fun k hk => by
      dsimp only [xDig]; split_ifs
      · exact lt_trans (htop_lt_C k (by omega)) hC_lt_B
      · omega) t
    have hdE := digit_sum_range hB2 T (eDig j)
      (fun k _ => by dsimp only [eDig]; split_ifs <;> omega) t
    simp only [ht, ↓reduceIte] at hdX hdE
    change (Xj j / B ^ t) % B < C ∧ ((Ej j / B ^ t) % B = 0 → (Xj j / B ^ t) % B = 0)
    rw [hdX, hdE]
    simp only [xDig, eDig, ht, ↓reduceDIte]
    by_cases h : (idx ⟨t, ht⟩).1 = j
    · simp only [h, ↓reduceIte]
      exact ⟨htop_lt_C t (by omega), fun h0 => by omega⟩
    · simp only [h, ↓reduceIte]
      exact ⟨pow_pos (by norm_num) c, fun _ => trivial⟩
  have hmask_Y : ∀ j, MaskRel (Yj j) (Ej j * cMask) := fun j => by
    rw [show cMask = 2 ^ c - 1 from rfl, maskRel_mul_cMask_iff hcb (hmask_E j)]
    refine ⟨hYj_lt j, fun t ht => ?_⟩
    have hdY := digit_sum_range hB2 T (yDig j) (fun k hk => by
      dsimp only [yDig]; split_ifs
      · exact lt_trans (hbot_lt_C k (by omega)) hC_lt_B
      · omega) t
    have hdE := digit_sum_range hB2 T (eDig j)
      (fun k _ => by dsimp only [eDig]; split_ifs <;> omega) t
    simp only [ht, ↓reduceIte] at hdY hdE
    change (Yj j / B ^ t) % B < C ∧ ((Ej j / B ^ t) % B = 0 → (Yj j / B ^ t) % B = 0)
    rw [hdY, hdE]
    simp only [yDig, eDig, ht, ↓reduceDIte]
    by_cases h : (idx ⟨t, ht⟩).1 = j
    · simp only [h, ↓reduceIte]
      exact ⟨hbot_lt_C t (by omega), fun h0 => by omega⟩
    · simp only [h, ↓reduceIte]
      exact ⟨pow_pos (by norm_num) c, fun _ => trivial⟩
  have hmask_Z : MaskRel Z cMask := (maskRel_two_pow_sub_one_iff Z c).mpr (htop_lt_C T le_rfl)
  -- Extract witnesses for each `powCircuit` and `maskCircuit` instance.
  obtain ⟨aPow1, haPow1_0, haPow1_1, haPow1_2, haPow1_eq⟩ := (powCircuit_spec 2 c C).mp rfl
  obtain ⟨aPow2, haPow2_0, haPow2_1, haPow2_2, haPow2_eq⟩ := (powCircuit_spec 2 b B).mp rfl
  obtain ⟨aPow3, haPow3_0, haPow3_1, haPow3_2, haPow3_eq⟩ := (powCircuit_spec B T BT).mp rfl
  obtain ⟨aMaskZ, haMaskZ_0, haMaskZ_1, haMaskZ_eq⟩ := (maskCircuit_spec Z cMask).mp hmask_Z
  have hMaskDom : ∀ j, ∃ aE aX aY : ℕ → ℕ,
      (aE 0 = Ej j ∧ aE 1 = Q' ∧ ∀ eq ∈ maskCircuit, eq.holds aE) ∧
      (aX 0 = Xj j ∧ aX 1 = Ej j * cMask ∧ ∀ eq ∈ maskCircuit, eq.holds aX) ∧
      (aY 0 = Yj j ∧ aY 1 = Ej j * cMask ∧ ∀ eq ∈ maskCircuit, eq.holds aY) := fun j => by
    obtain ⟨aE, hE⟩ := (maskCircuit_spec _ _).mp (hmask_E j)
    obtain ⟨aX, hX⟩ := (maskCircuit_spec _ _).mp (hmask_X j)
    obtain ⟨aY, hY⟩ := (maskCircuit_spec _ _).mp (hmask_Y j)
    exact ⟨aE, aX, aY, hE, hX, hY⟩
  let aMaskE (j : ℕ) := (hMaskDom j).choose
  let aMaskX (j : ℕ) := (hMaskDom j).choose_spec.choose
  let aMaskY (j : ℕ) := (hMaskDom j).choose_spec.choose_spec.choose
  -- Define the base assignment on wires `< gadgetBase L` and splice all disjoint aux intervals.
  let yScalar : ℕ → ℕ := fun i =>
    match i with
    | 0 => T | 1 => c | 2 => C | 3 => cMask | 4 => b | 5 => B | 6 => B' | 7 => BT
    | 8 => Q' | 9 => X | 10 => Y | 11 => Z | 12 => 1 | 13 => 2 | 14 => D
    | 15 => Q' * B' | 16 => Z * BT | 17 => encBits I.start.top | 18 => encBits I.start.bottom
    | 19 => B * ∑ j ∈ Finset.range L, topTerm j | 20 => B * ∑ j ∈ Finset.range L, botTerm j
    | _ => 0
  let yDom (j r : ℕ) : ℕ :=
    let d := I.dominoes.getD j ⟨[], []⟩
    match r with
    | 0 => Ej j | 1 => Xj j | 2 => Yj j | 3 => Ej j * cMask
    | 4 => 4 ^ d.top.length | 5 => encBits d.top
    | 6 => 4 ^ d.bottom.length | 7 => encBits d.bottom
    | 8 => 4 ^ d.top.length * Xj j | 9 => encBits d.top * Ej j | 10 => topTerm j
    | 11 => 4 ^ d.bottom.length * Yj j | 12 => encBits d.bottom * Ej j | 13 => botTerm j
    | 14 => ∑ k ∈ Finset.range (j + 1), Ej k
    | 15 => ∑ k ∈ Finset.range (j + 1), Xj k
    | 16 => ∑ k ∈ Finset.range (j + 1), Yj k
    | 17 => ∑ k ∈ Finset.range (j + 1), topTerm k
    | 18 => ∑ k ∈ Finset.range (j + 1), botTerm k
    | _ => 0
  let gb := gadgetBase L
  let mb := maskBase L
  let y : ℕ → ℕ := fun i =>
    if i < 26 then yScalar i
    else if i < gb then yDom ((i - 26) / 19) ((i - 26) % 19)
    else if i < gb + powAuxCount then aPow1 (3 + (i - gb))
    else if i < gb + 2 * powAuxCount then aPow2 (3 + (i - (gb + powAuxCount)))
    else if i < mb then aPow3 (3 + (i - (gb + 2 * powAuxCount)))
    else if i < mb + maskAuxCount then aMaskZ (2 + (i - mb))
    else
      let off := i - (mb + maskAuxCount)
      let blk := if maskAuxCount = 0 then 0 else off / maskAuxCount
      let rem := if maskAuxCount = 0 then 0 else off % maskAuxCount
      match blk % 3 with
      | 0 => aMaskE (blk / 3) (2 + rem)
      | 1 => aMaskX (blk / 3) (2 + rem)
      | _ => aMaskY (blk / 3) (2 + rem)
  have hy_sc : ∀ i < 26, y i = yScalar i := fun i hi => by simp [y, hi]
  have hy_dom : ∀ j < L, ∀ r < 19, y (domBase j + r) = yDom j r := fun j hj r hr => by
    have h1 : ¬ (domBase j + r < 26) := by rw [domBase_eq]; omega
    have h2 : domBase j + r < gb := by dsimp only [gb]; rw [domBase_eq, gadgetBase_eq]; omega
    have hdiv : (domBase j + r - 26) / 19 = j := by
      rw [domBase_eq, show 26 + 19 * j + r - 26 = 19 * j + r by omega,
        Nat.mul_add_div (by norm_num : 0 < 19), Nat.div_eq_of_lt hr, add_zero]
    have hmod : (domBase j + r - 26) % 19 = r := by
      rw [domBase_eq, show 26 + 19 * j + r - 26 = 19 * j + r by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    dsimp only [y]
    simp only [h1, h2, ↓reduceIte, hdiv, hmod]
  have hy_prev : ∀ m ≤ L,
      y (prevSumE m) = ∑ k ∈ Finset.range m, Ej k ∧
      y (prevSumX m) = ∑ k ∈ Finset.range m, Xj k ∧
      y (prevSumY m) = ∑ k ∈ Finset.range m, Yj k ∧
      y (prevTopSum m) = ∑ k ∈ Finset.range m, topTerm k ∧
      y (prevBotSum m) = ∑ k ∈ Finset.range m, botTerm k := by
    intro m hm
    cases m with
    | zero =>
      simp [prevSumE_eq, prevSumX_eq, prevSumY_eq, prevTopSum_eq, prevBotSum_eq, hy_sc, yScalar]
    | succ m =>
      simp only [prevSumE_eq, prevSumX_eq, prevSumY_eq, prevTopSum_eq, prevBotSum_eq,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact ⟨by rw [hy_dom m (by omega) 14 (by omega)]; rfl,
        by rw [hy_dom m (by omega) 15 (by omega)]; rfl,
        by rw [hy_dom m (by omega) 16 (by omega)]; rfl,
        by rw [hy_dom m (by omega) 17 (by omega)]; rfl,
        by rw [hy_dom m (by omega) 18 (by omega)]; rfl⟩
  -- Check the two key recurrence identities `X = encBits start.top + B * ∑ topTerm` and `Y = ...`.
  have hsum_Ej : ∑ j ∈ Finset.range L, Ej j = Q' := by
    calc ∑ j ∈ Finset.range L, Ej j
        = ∑ t ∈ Finset.range T, (∑ j ∈ Finset.range L, eDig j t) * B ^ t := by
          simp only [Ej]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ t ∈ Finset.range T, B ^ t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht' : t < T := Finset.mem_range.mp ht
          have h1 : ∑ j ∈ Finset.range L, eDig j t = 1 := by
            rw [Finset.sum_eq_single (idx ⟨t, ht'⟩).1]
            · simp [eDig, ht']
            · intro j _ hne; simp [eDig, ht', hne.symm]
            · intro h; exact absurd (Finset.mem_range.mpr (idx ⟨t, ht'⟩).2) h
          rw [h1, one_mul]
      _ = Q' := (geomSum_eq B T).symm
  have hX_eq_rec : encBits I.start.top + B * ∑ j ∈ Finset.range L, topTerm j = X := by
    have hsum_X : ∑ j ∈ Finset.range L, Xj j = ∑ t ∈ Finset.range T, topVal t * B ^ t := by
      simp only [Xj]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < T := Finset.mem_range.mp ht
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_eq_single (idx ⟨t, ht'⟩).1]
      · simp [xDig, ht']
      · intro j _ hne; simp [xDig, ht', hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (idx ⟨t, ht'⟩).2) h
    have hsum_top : ∑ j ∈ Finset.range L, topTerm j =
        ∑ t ∈ Finset.range T, topVal (t + 1) * B ^ t := by
      calc ∑ j ∈ Finset.range L, topTerm j
          = ∑ j ∈ Finset.range L, ∑ t ∈ Finset.range T,
              (4 ^ (I.dominoes.getD j ⟨[], []⟩).top.length * xDig j t +
                encBits (I.dominoes.getD j ⟨[], []⟩).top * eDig j t) * B ^ t := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [topTerm, Xj, Ej, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t ∈ Finset.range T,
              (∑ j ∈ Finset.range L,
                (4 ^ (I.dominoes.getD j ⟨[], []⟩).top.length * xDig j t +
                  encBits (I.dominoes.getD j ⟨[], []⟩).top * eDig j t)) * B ^ t := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ t ∈ Finset.range T, topVal (t + 1) * B ^ t := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht' : t < T := Finset.mem_range.mp ht
            congr 1
            rw [Finset.sum_eq_single (idx ⟨t, ht'⟩).1]
            · have hget : I.dominoes.getD (idx ⟨t, ht'⟩).1 ⟨[], []⟩ = ds[t]'ht' := by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (idx ⟨t, ht'⟩).2, Option.getD_some]
                exact hidx_eq ⟨t, ht'⟩
              have htake : ds.take (t + 1) = ds.take t ++ [ds[t]'ht'] :=
                List.take_succ_eq_append_getElem ht'
              have hval : topVal (t + 1) =
                  topVal t * 4 ^ (ds[t]'ht').top.length + encBits (ds[t]'ht').top := by
                dsimp only [topVal]
                rw [htake, tops_append, tops_cons, tops_nil, List.append_nil, ← List.append_assoc,
                  encBits_append]
              simp only [xDig, eDig, ht', ↓reduceDIte, ↓reduceIte, mul_one, hget]
              rw [hval]; ring
            · intro j _ hne; simp [xDig, eDig, ht', hne.symm]
            · intro h; exact absurd (Finset.mem_range.mpr (idx ⟨t, ht'⟩).2) h
    have hX_full : X = ∑ t ∈ Finset.range (T + 1), topVal t * B ^ t := by
      rw [Finset.sum_range_succ]; simp only [X, Z, BT, hsum_X]
    rw [hX_full, Finset.sum_range_succ', pow_zero, mul_one, hsum_top, Finset.mul_sum, add_comm]
    have h0 : topVal 0 = encBits I.start.top := by simp [topVal, tops_nil]
    rw [h0]; congr 1
    refine Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
  have hY_eq_rec : encBits I.start.bottom + B * ∑ j ∈ Finset.range L, botTerm j = Y := by
    have hsum_Y : ∑ j ∈ Finset.range L, Yj j = ∑ t ∈ Finset.range T, botVal t * B ^ t := by
      simp only [Yj]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < T := Finset.mem_range.mp ht
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_eq_single (idx ⟨t, ht'⟩).1]
      · simp [yDig, ht']
      · intro j _ hne; simp [yDig, ht', hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (idx ⟨t, ht'⟩).2) h
    have hsum_bot : ∑ j ∈ Finset.range L, botTerm j =
        ∑ t ∈ Finset.range T, botVal (t + 1) * B ^ t := by
      calc ∑ j ∈ Finset.range L, botTerm j
          = ∑ j ∈ Finset.range L, ∑ t ∈ Finset.range T,
              (4 ^ (I.dominoes.getD j ⟨[], []⟩).bottom.length * yDig j t +
                encBits (I.dominoes.getD j ⟨[], []⟩).bottom * eDig j t) * B ^ t := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [botTerm, Yj, Ej, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t ∈ Finset.range T,
              (∑ j ∈ Finset.range L,
                (4 ^ (I.dominoes.getD j ⟨[], []⟩).bottom.length * yDig j t +
                  encBits (I.dominoes.getD j ⟨[], []⟩).bottom * eDig j t)) * B ^ t := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ t ∈ Finset.range T, botVal (t + 1) * B ^ t := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht' : t < T := Finset.mem_range.mp ht
            congr 1
            rw [Finset.sum_eq_single (idx ⟨t, ht'⟩).1]
            · have hget : I.dominoes.getD (idx ⟨t, ht'⟩).1 ⟨[], []⟩ = ds[t]'ht' := by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (idx ⟨t, ht'⟩).2, Option.getD_some]
                exact hidx_eq ⟨t, ht'⟩
              have htake : ds.take (t + 1) = ds.take t ++ [ds[t]'ht'] :=
                List.take_succ_eq_append_getElem ht'
              have hval : botVal (t + 1) =
                  botVal t * 4 ^ (ds[t]'ht').bottom.length + encBits (ds[t]'ht').bottom := by
                dsimp only [botVal]
                rw [htake, bottoms_append, bottoms_cons, bottoms_nil, List.append_nil,
                  ← List.append_assoc, encBits_append]
              simp only [yDig, eDig, ht', ↓reduceDIte, ↓reduceIte, mul_one, hget]
              rw [hval]; ring
            · intro j _ hne; simp [yDig, eDig, ht', hne.symm]
            · intro h; exact absurd (Finset.mem_range.mpr (idx ⟨t, ht'⟩).2) h
    have hY_full : Y = ∑ t ∈ Finset.range (T + 1), botVal t * B ^ t := by
      rw [Finset.sum_range_succ]; simp only [Y, hZ_eq_bot, BT, hsum_Y]
    rw [hY_full, Finset.sum_range_succ', pow_zero, mul_one, hsum_bot, Finset.mul_sum, add_comm]
    have h0 : botVal 0 = encBits I.start.bottom := by simp [botVal, bottoms_nil]
    rw [h0]; congr 1
    refine Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
  -- Verify every equation in `mpcpCircuit I`.
  refine ⟨y, fun eq heq => ?_⟩
  rw [mpcpCircuit_eq] at heq
  dsimp only at heq
  rw [← hL_def, ← hK_def, ← hD_def] at heq
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at heq
  rcases heq with (((((hhead | hp1) | hp2) | hp3) | hmZ) | ⟨j, hj, hdom⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
    rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [NatEq.holds_const, hy_sc 12 (by omega), yScalar]
    · simp only [NatEq.holds_const, hy_sc 13 (by omega), yScalar]
    · simp only [NatEq.holds_const, hy_sc 14 (by omega), yScalar]
    · simp only [NatEq.holds_const, hy_sc 17 (by omega), yScalar]
    · simp only [NatEq.holds_const, hy_sc 18 (by omega), yScalar]
    · simp only [NatEq.holds_const, hy_sc 21 (by omega), yScalar]
    · simp only [NatEq.holds_const, hy_sc 22 (by omega), yScalar]
    · simp only [NatEq.holds_const, hy_sc 23 (by omega), yScalar]
    · simp only [NatEq.holds_const, hy_sc 24 (by omega), yScalar]
    · simp only [NatEq.holds_const, hy_sc 25 (by omega), yScalar]
    · simp only [NatEq.holds_add, hy_sc 3 (by omega), hy_sc 12 (by omega), hy_sc 2 (by omega),
        yScalar, cMask, C]
      have : 1 ≤ 2 ^ c := Nat.one_le_two_pow; omega
    · simp only [NatEq.holds_add, hy_sc 1 (by omega), hy_sc 14 (by omega), hy_sc 4 (by omega),
        yScalar, b]
    · simp only [NatEq.holds_add, hy_sc 6 (by omega), hy_sc 12 (by omega), hy_sc 5 (by omega),
        yScalar, B']; omega
    · simp only [NatEq.holds_mul, hy_sc 8 (by omega), hy_sc 6 (by omega), hy_sc 15 (by omega),
        yScalar]
    · simp only [NatEq.holds_add, hy_sc 15 (by omega), hy_sc 12 (by omega), hy_sc 7 (by omega),
        yScalar, Q', B', BT]
      exact geomSum_mul (by omega : 1 ≤ B) T
    · simp only [NatEq.holds_mul, hy_sc 11 (by omega), hy_sc 7 (by omega), hy_sc 16 (by omega),
        yScalar]
    · simp only [NatEq.holds_copy, (hy_prev L le_rfl).1, hy_sc 8 (by omega), yScalar]
      exact hsum_Ej
    · simp only [NatEq.holds_add, (hy_prev L le_rfl).2.1, hy_sc 16 (by omega), hy_sc 9 (by omega),
        yScalar, X]
    · simp only [NatEq.holds_add, (hy_prev L le_rfl).2.2.1, hy_sc 16 (by omega),
        hy_sc 10 (by omega), yScalar, Y]
    · simp only [NatEq.holds_mul, hy_sc 5 (by omega), (hy_prev L le_rfl).2.2.2.1,
        hy_sc 19 (by omega), yScalar]
    · simp only [NatEq.holds_add, hy_sc 17 (by omega), hy_sc 19 (by omega), hy_sc 9 (by omega),
        yScalar]
      exact hX_eq_rec
    · simp only [NatEq.holds_mul, hy_sc 5 (by omega), (hy_prev L le_rfl).2.2.2.2,
        hy_sc 20 (by omega), yScalar]
    · simp only [NatEq.holds_add, hy_sc 18 (by omega), hy_sc 20 (by omega), hy_sc 10 (by omega),
        yScalar]
      exact hY_eq_rec
  · exact pow_gadget_satisfy
      aPow1 (by rw [hy_sc 13 (by omega)]; exact haPow1_0)
      (by rw [hy_sc 1 (by omega)]; exact haPow1_1) (by rw [hy_sc 2 (by omega)]; exact haPow1_2)
      haPow1_eq (fun k hk => by
        change y (gb + k) = aPow1 (3 + k)
        have h1 : ¬ (gb + k < 26) := by dsimp only [gb]; rw [gadgetBase_eq]; omega
        have h2 : ¬ (gb + k < gb) := by omega
        have h3 : gb + k < gb + powAuxCount := by omega
        dsimp only [y]; simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]) eq hp1
  · exact pow_gadget_satisfy
      aPow2 (by rw [hy_sc 13 (by omega)]; exact haPow2_0)
      (by rw [hy_sc 4 (by omega)]; exact haPow2_1) (by rw [hy_sc 5 (by omega)]; exact haPow2_2)
      haPow2_eq (fun k hk => by
        change y (gb + powAuxCount + k) = aPow2 (3 + k)
        have h1 : ¬ (gb + powAuxCount + k < 26) := by dsimp only [gb]; rw [gadgetBase_eq]; omega
        have h2 : ¬ (gb + powAuxCount + k < gb) := by omega
        have h3 : ¬ (gb + powAuxCount + k < gb + powAuxCount) := by omega
        have h4 : gb + powAuxCount + k < gb + 2 * powAuxCount := by omega
        dsimp only [y]; simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left]) eq hp2
  · exact pow_gadget_satisfy
      aPow3 (by rw [hy_sc 5 (by omega)]; exact haPow3_0)
      (by rw [hy_sc 0 (by omega)]; exact haPow3_1) (by rw [hy_sc 7 (by omega)]; exact haPow3_2)
      haPow3_eq (fun k hk => by
        change y (gb + 2 * powAuxCount + k) = aPow3 (3 + k)
        have h1 : ¬ (gb + 2 * powAuxCount + k < 26) := by
          dsimp only [gb]; rw [gadgetBase_eq]; omega
        have h2 : ¬ (gb + 2 * powAuxCount + k < gb) := by omega
        have h3 : ¬ (gb + 2 * powAuxCount + k < gb + powAuxCount) := by omega
        have h4 : ¬ (gb + 2 * powAuxCount + k < gb + 2 * powAuxCount) := by omega
        have h5 : gb + 2 * powAuxCount + k < mb := by
          dsimp only [mb, gb]; rw [maskBase_eq]; omega
        dsimp only [y]; simp only [h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left]) eq hp3
  · exact mask_gadget_satisfy
      aMaskZ (by rw [hy_sc 11 (by omega)]; exact haMaskZ_0)
      (by rw [hy_sc 3 (by omega)]; exact haMaskZ_1)
      haMaskZ_eq (fun k hk => by
        change y (mb + k) = aMaskZ (2 + k)
        have h1 : ¬ (mb + k < 26) := by
          dsimp only [mb]; rw [maskBase_eq, gadgetBase_eq]; omega
        have h2 : ¬ (mb + k < gb) := by dsimp only [mb, gb]; rw [maskBase_eq]; omega
        have h3 : ¬ (mb + k < gb + powAuxCount) := by
          dsimp only [mb, gb]; rw [maskBase_eq]; omega
        have h4 : ¬ (mb + k < gb + 2 * powAuxCount) := by
          dsimp only [mb, gb]; rw [maskBase_eq]; omega
        have h5 : ¬ (mb + k < mb) := by omega
        have h6 : mb + k < mb + maskAuxCount := by omega
        dsimp only [y]
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Nat.add_sub_cancel_left]) eq hmZ
  · rw [dominoEqs_eq] at hdom
    dsimp only at hdom
    rw [← hL_def] at hdom
    simp only [List.mem_append] at hdom
    have haux_y : ∀ (r : ℕ) (k : ℕ), r < 3 → k < maskAuxCount →
        y (mb + (1 + 3 * j) * maskAuxCount + r * maskAuxCount + k) =
        match r with
        | 0 => aMaskE j (2 + k)
        | 1 => aMaskX j (2 + k)
        | _ => aMaskY j (2 + k) := by
      intro r k hr hk
      have hmpos : 0 < maskAuxCount := by omega
      set pos := mb + (1 + 3 * j) * maskAuxCount + r * maskAuxCount + k
      have h1 : ¬ (pos < 26) := by
        dsimp only [pos, mb]; rw [maskBase_eq, gadgetBase_eq]; omega
      have h2 : ¬ (pos < gb) := by dsimp only [pos, mb, gb]; rw [maskBase_eq]; omega
      have h3 : ¬ (pos < gb + powAuxCount) := by
        dsimp only [pos, mb, gb]; rw [maskBase_eq]; omega
      have h4 : ¬ (pos < gb + 2 * powAuxCount) := by
        dsimp only [pos, mb, gb]; rw [maskBase_eq]; omega
      have h5 : ¬ (pos < mb) := by dsimp only [pos]; omega
      have h6 : ¬ (pos < mb + maskAuxCount) := by
        dsimp only [pos]
        have : maskAuxCount ≤ (1 + 3 * j) * maskAuxCount := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hoff : pos - (mb + maskAuxCount) = (3 * j + r) * maskAuxCount + k := by
        dsimp only [pos]
        have hring : mb + (1 + 3 * j) * maskAuxCount + r * maskAuxCount + k =
            (mb + maskAuxCount) + ((3 * j + r) * maskAuxCount + k) := by ring
        rw [hring, Nat.add_sub_cancel_left]
      have hblk : ((3 * j + r) * maskAuxCount + k) / maskAuxCount = 3 * j + r := by
        rw [mul_comm (3 * j + r), Nat.mul_add_div hmpos, Nat.div_eq_of_lt hk, add_zero]
      have hrem : ((3 * j + r) * maskAuxCount + k) % maskAuxCount = k := by
        rw [mul_comm (3 * j + r), Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      have hmod3 : (3 * j + r) % 3 = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have hdiv3 : (3 * j + r) / 3 = j := by
        rw [Nat.mul_add_div (by norm_num : 0 < 3), Nat.div_eq_of_lt hr, add_zero]
      dsimp only [y]
      simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, hoff, show maskAuxCount ≠ 0 by omega, hblk,
        hrem, hmod3, hdiv3]
    rcases hdom with ((hd_lin | hmE) | hmX) | hmY
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_lin
      rcases hd_lin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      · simp only [NatEq.holds_mul, hy_dom j hj 0 (by omega), hy_sc 3 (by omega),
          hy_dom j hj 3 (by omega), yDom, yScalar]
      · simp only [NatEq.holds_const, hy_dom j hj 4 (by omega), yDom]
      · simp only [NatEq.holds_const, hy_dom j hj 5 (by omega), yDom]
      · simp only [NatEq.holds_const, hy_dom j hj 6 (by omega), yDom]
      · simp only [NatEq.holds_const, hy_dom j hj 7 (by omega), yDom]
      · simp only [NatEq.holds_mul, hy_dom j hj 4 (by omega), hy_dom j hj 1 (by omega),
          hy_dom j hj 8 (by omega), yDom]
      · simp only [NatEq.holds_mul, hy_dom j hj 5 (by omega), hy_dom j hj 0 (by omega),
          hy_dom j hj 9 (by omega), yDom]
      · simp only [NatEq.holds_add, hy_dom j hj 8 (by omega), hy_dom j hj 9 (by omega),
          hy_dom j hj 10 (by omega), yDom, topTerm]
      · simp only [NatEq.holds_mul, hy_dom j hj 6 (by omega), hy_dom j hj 2 (by omega),
          hy_dom j hj 11 (by omega), yDom]
      · simp only [NatEq.holds_mul, hy_dom j hj 7 (by omega), hy_dom j hj 0 (by omega),
          hy_dom j hj 12 (by omega), yDom]
      · simp only [NatEq.holds_add, hy_dom j hj 11 (by omega), hy_dom j hj 12 (by omega),
          hy_dom j hj 13 (by omega), yDom, botTerm]
      · simp only [NatEq.holds_add, (hy_prev j (by omega)).1, hy_dom j hj 0 (by omega),
          hy_dom j hj 14 (by omega), yDom, Finset.sum_range_succ]
      · simp only [NatEq.holds_add, (hy_prev j (by omega)).2.1, hy_dom j hj 1 (by omega),
          hy_dom j hj 15 (by omega), yDom, Finset.sum_range_succ]
      · simp only [NatEq.holds_add, (hy_prev j (by omega)).2.2.1, hy_dom j hj 2 (by omega),
          hy_dom j hj 16 (by omega), yDom, Finset.sum_range_succ]
      · simp only [NatEq.holds_add, (hy_prev j (by omega)).2.2.2.1, hy_dom j hj 10 (by omega),
          hy_dom j hj 17 (by omega), yDom, Finset.sum_range_succ]
      · simp only [NatEq.holds_add, (hy_prev j (by omega)).2.2.2.2, hy_dom j hj 13 (by omega),
          hy_dom j hj 18 (by omega), yDom, Finset.sum_range_succ]
    · exact mask_gadget_satisfy (aMaskE j)
        (by
          rw [hy_dom j hj 0 (by omega)]
          exact (hMaskDom j).choose_spec.choose_spec.choose_spec.1.1)
        (by rw [hy_sc 8 (by omega)]; exact (hMaskDom j).choose_spec.choose_spec.choose_spec.1.2.1)
        (hMaskDom j).choose_spec.choose_spec.choose_spec.1.2.2
        (fun k hk => by simpa using haux_y 0 k (by omega) hk) eq hmE
    · exact mask_gadget_satisfy (aMaskX j)
        (by
          rw [hy_dom j hj 1 (by omega)]
          exact (hMaskDom j).choose_spec.choose_spec.choose_spec.2.1.1)
        (by
          rw [hy_dom j hj 3 (by omega)]
          exact (hMaskDom j).choose_spec.choose_spec.choose_spec.2.1.2.1)
        (hMaskDom j).choose_spec.choose_spec.choose_spec.2.1.2.2
        (fun k hk => by simpa [one_mul, add_assoc] using haux_y 1 k (by omega) hk) eq hmX
    · exact mask_gadget_satisfy (aMaskY j)
        (by
          rw [hy_dom j hj 2 (by omega)]
          exact (hMaskDom j).choose_spec.choose_spec.choose_spec.2.2.1)
        (by
          rw [hy_dom j hj 3 (by omega)]
          exact (hMaskDom j).choose_spec.choose_spec.choose_spec.2.2.2.1)
        (hMaskDom j).choose_spec.choose_spec.choose_spec.2.2.2.2
        (fun k hk => by simpa [add_assoc] using haux_y 2 k (by omega) hk) eq hmY

theorem mpcpCircuit_solvable_iff (I : MInstance Bool) :
    I.Solvable ↔ ∃ y : ℕ → ℕ, ∀ eq ∈ mpcpCircuit I, eq.holds y :=
  ⟨mpcpCircuit_complete I, fun ⟨_, hy⟩ => mpcpCircuit_sound I hy⟩

/-! ## 2. End-to-End Reduction from `Nat.Partrec.Code` to `(CapSharpComp, PosIntPoly)` -/

/-- Effective `(∩, ♯)`-composition associated with Turing/partrec program code `c`. -/
noncomputable def codeToCapSharp (c : Nat.Partrec.Code) : CapSharpComp :=
  (compileNatEqs (mpcpCircuit (mReduction c))).1

/-- Effective positive-integer polynomial associated with program code `c`. -/
noncomputable def codeToPosIntPoly (c : Nat.Partrec.Code) : PosIntPoly :=
  (compileNatEqs (mpcpCircuit (mReduction c))).2

theorem codeToPosIntPoly_numVars (c : Nat.Partrec.Code) :
    (codeToPosIntPoly c).numVars = (codeToCapSharp c).numVars :=
  compileNatEqs_numVars (mpcpCircuit (mReduction c))

theorem primrec_codeToCapSharp : Primrec codeToCapSharp :=
  Primrec.fst.comp (primrec_compileNatEqs.comp (primrec_mpcpCircuit.comp primrec_mReduction))

theorem primrec_codeToPosIntPoly : Primrec codeToPosIntPoly :=
  Primrec.snd.comp (primrec_compileNatEqs.comp (primrec_mpcpCircuit.comp primrec_mReduction))

/-- Master Diophantine reduction for Theorem 4:
`capSharpMaxSC (codeToCapSharp c) x ≤ (codeToPosIntPoly c)(x)` for all `x ∈ ℕ_+^M`
iff `c` does NOT halt on input `0`. -/
theorem codeToCapSharp_le_iff_not_dom (c : Nat.Partrec.Code) :
    (∀ x : Fin (codeToCapSharp c).numVars → ℕ, (∀ k, 1 ≤ x k) →
      capSharpMaxSC (codeToCapSharp c) x ≤
        (codeToPosIntPoly c).evalCast (codeToPosIntPoly_numVars c) x) ↔
    ¬ (c.eval 0).Dom := by
  exact (compileNatEqs_spec (mpcpCircuit (mReduction c))).trans
    ((mpcpCircuit_solvable_iff (mReduction c)).not.symm.trans
      (eval_dom_iff_mReduction_solvable c).not.symm)

end Papers.arxiv_2301_03708
