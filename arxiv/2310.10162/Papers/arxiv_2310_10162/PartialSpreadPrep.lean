module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.PartialSpreadHelper

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
# `prepHyper` Solution Extraction Helper

Proves that any solution $x < 4096$ to the 20 pairwise directional-derivative equations from
`pairsCW` passes the nullspace consistency check and appears in `enumSolsFast` for `prepHyper`.
-/

public section

namespace Papers.arxiv_2310_10162

private def rVecOf (rBase m0 m1 m2 ux delta : ℕ) : ℕ :=
  rBase ^^^ (if delta == 1 then 0xfffff else 0) ^^^
    (if (ux &&& 1) != 0 then m0 else 0) ^^^
    (if (ux &&& 2) != 0 then m1 else 0) ^^^
    (if (ux &&& 4) != 0 then m2 else 0)

private lemma testBit_or_shl_bit_ge {a b idx k : ℕ} (hb : b < 2) (ha : a.testBit k = false)
    (hidx : idx < k) : (a ||| (b <<< idx)).testBit k = false := by
  rw [Nat.testBit_lor, ha, Nat.testBit_shiftLeft]
  have hb0 : ∀ t, 1 ≤ t → b.testBit t = false := fun t ht ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (by
      change 2 ^ 1 ≤ 2 ^ t; exact Nat.pow_le_pow_right (by decide) ht))
  have h1 : 1 ≤ k - idx := by omega
  simp [hb0 (k - idx) h1]

private lemma testBit_or_shl_bit_lt {a b idx k : ℕ} (hk : k < idx) :
    (a ||| (b <<< idx)).testBit k = a.testBit k := by
  rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
  have hk' : ¬(idx ≤ k) := by omega
  simp [hk']

private lemma testBit_or_shl_bit_eq {a b idx : ℕ} (ha : a.testBit idx = false) (hb : b < 2) :
    (a ||| (b <<< idx)).testBit idx = (b != 0) := by
  rw [Nat.testBit_lor, ha, Nat.testBit_shiftLeft, Nat.sub_self]
  simp only [le_refl, decide_true, Bool.true_and, Bool.false_or]
  interval_cases b <;> rfl

private lemma testBit_rVecOf_eq_of_lt {rB1 m01 m11 m21 rB2 m02 m12 m22 ux delta k : ℕ}
    (hrB : rB1.testBit k = rB2.testBit k) (hm0 : m01.testBit k = m02.testBit k)
    (hm1 : m11.testBit k = m12.testBit k) (hm2 : m21.testBit k = m22.testBit k) :
    (rVecOf rB1 m01 m11 m21 ux delta).testBit k =
      (rVecOf rB2 m02 m12 m22 ux delta).testBit k := by
  dsimp only [rVecOf]
  simp only [Nat.testBit_xor]
  split_ifs <;> simp [hrB, hm0, hm1, hm2]

private lemma and_eq_of_testBit_lt {rm rv1 rv2 n : ℕ} (hrm : rm < 2 ^ n)
    (hbits : ∀ k < n, rv1.testBit k = rv2.testBit k) :
    rv1 &&& rm = rv2 &&& rm := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hk : k < n
  · rw [hbits k hk]
  · have hrm0 : rm.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hrm (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_not_lt hk)))
    simp [hrm0]

private def StepEqCond (b0 b1 b2 b3 uw ux delta x : ℕ) (p : ℕ × ℕ) : Prop :=
  let cv := p.1; let cw := p.2
  let v := (if (cv &&& 1) != 0 then b0 else 0) ^^^
           (if (cv &&& 2) != 0 then b1 else 0) ^^^
           (if (cv &&& 4) != 0 then b2 else 0) ^^^
           (if (cv &&& 8) != 0 then b3 else 0)
  let w := (if (cw &&& 1) != 0 then b0 else 0) ^^^
           (if (cw &&& 2) != 0 then b1 else 0) ^^^
           (if (cw &&& 4) != 0 then b2 else 0) ^^^
           (if (cw &&& 8) != 0 then b3 else 0)
  let pU := getPi uw; let pUV := getPi (uw ^^^ v)
  let pUW := getPi (uw ^^^ w); let pUVW := getPi (uw ^^^ v ^^^ w)
  let dV := pUVW ^^^ pUV; let dW := pUVW ^^^ pUW
  let lhs :=
    ((if (cv &&& 1) != 0 then dV else 0) ^^^ (if (cw &&& 1) != 0 then dW else 0)) |||
    (((if (cv &&& 2) != 0 then dV else 0) ^^^ (if (cw &&& 2) != 0 then dW else 0)) <<< 3) |||
    (((if (cv &&& 4) != 0 then dV else 0) ^^^ (if (cw &&& 4) != 0 then dW else 0)) <<< 6) |||
    (((if (cv &&& 8) != 0 then dV else 0) ^^^ (if (cw &&& 8) != 0 then dW else 0)) <<< 9)
  let hb := getH uw ^^^ getH (uw ^^^ v) ^^^ getH (uw ^^^ w) ^^^ getH (uw ^^^ v ^^^ w)
  let dUx := pU ^^^ pUV ^^^ pUW ^^^ pUVW
  parity12 (x &&& lhs) =
    hb ^^^ delta ^^^
      (if (ux &&& 1) != 0 then dUx &&& 1 else 0) ^^^
      (if (ux &&& 2) != 0 then (dUx >>> 1) &&& 1 else 0) ^^^
      (if (ux &&& 4) != 0 then (dUx >>> 2) &&& 1 else 0)

private lemma build_eq_inv (uw alpha j0 j1 j2 j3 b0 b1 b2 b3 ux delta x : ℕ)
    (hx : x < 4096) (hdelta : delta < 2)
    (ps : List (ℕ × ℕ)) (idx : ℕ) (hlen : idx + ps.length = 20)
    (pivs : List (ℕ × ℕ)) (nulls : List ℕ) (rBase m0 m1 m2 : ℕ)
    (hhi : ∀ k, idx ≤ k →
      rBase.testBit k = false ∧ m0.testBit k = false ∧
      m1.testBit k = false ∧ m2.testBit k = false)
    (hpiv : PivInv pivs)
    (hsat : ∀ pr ∈ pivs, SatRow x (rVecOf rBase m0 m1 m2 ux delta) pr.2 ∧ pr.2 >>> 12 < 2 ^ idx)
    (hnull : ∀ nm ∈ nulls,
      parity20 (rVecOf rBase m0 m1 m2 ux delta &&& nm) = 0 ∧ nm < 2 ^ idx)
    (heq_ps : ∀ p ∈ ps, StepEqCond b0 b1 b2 b3 uw ux delta x p) :
    let res := prepHyper.build uw alpha j0 j1 j2 j3 b0 b1 b2 b3 ps idx pivs nulls rBase m0 m1 m2
    let rrefMasks := res.2.2.2.2.2.2.2.2.2.1
    let nullsEnd := res.2.2.2.2.2.2.2.2.2.2.1
    let kerVecs := res.2.2.2.2.2.2.2.2.2.2.2.1
    let rBEnd := res.2.2.2.2.2.2.2.2.2.2.2.2.1
    let m0End := res.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let m1End := res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let m2End := res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let rVecEnd := rVecOf rBEnd m0End m1End m2End ux delta
    nullsEnd.any (fun nm ↦ parity20 (rVecEnd &&& nm) != 0) = false ∧
      x ∈ enumSolsFast rrefMasks kerVecs rVecEnd := by
  induction ps generalizing idx pivs nulls rBase m0 m1 m2 with
  | nil =>
    dsimp only [prepHyper.build]
    have hidx20 : idx = 20 := by
      simp only [List.length_nil, Nat.add_zero] at hlen
      exact hlen
    obtain ⟨hrref, hsat_rref⟩ := backReduce_inv pivs x (rVecOf rBase m0 m1 m2 ux delta) hpiv
      (fun pr hpr ↦ (hsat pr hpr).1)
    refine ⟨?_, enumSolsFast_complete (backReduce pivs) hrref x _ hx hsat_rref⟩
    rw [List.any_eq_false]
    intro nm hnm
    simp [(hnull nm hnm).1]
  | cons p rest ih =>
    rcases p with ⟨cv, cw⟩
    simp only [List.length_cons] at hlen
    have hidx_lt : idx < 20 := by omega
    dsimp only [prepHyper.build]
    set v := (if (cv &&& 1) != 0 then b0 else 0) ^^^
             (if (cv &&& 2) != 0 then b1 else 0) ^^^
             (if (cv &&& 4) != 0 then b2 else 0) ^^^
             (if (cv &&& 8) != 0 then b3 else 0)
    set w := (if (cw &&& 1) != 0 then b0 else 0) ^^^
             (if (cw &&& 2) != 0 then b1 else 0) ^^^
             (if (cw &&& 4) != 0 then b2 else 0) ^^^
             (if (cw &&& 8) != 0 then b3 else 0)
    set pU := getPi uw; set pUV := getPi (uw ^^^ v)
    set pUW := getPi (uw ^^^ w); set pUVW := getPi (uw ^^^ v ^^^ w)
    set dV := pUVW ^^^ pUV; set dW := pUVW ^^^ pUW
    set lhs :=
      ((if (cv &&& 1) != 0 then dV else 0) ^^^ (if (cw &&& 1) != 0 then dW else 0)) |||
      (((if (cv &&& 2) != 0 then dV else 0) ^^^ (if (cw &&& 2) != 0 then dW else 0)) <<< 3) |||
      (((if (cv &&& 4) != 0 then dV else 0) ^^^ (if (cw &&& 4) != 0 then dW else 0)) <<< 6) |||
      (((if (cv &&& 8) != 0 then dV else 0) ^^^ (if (cw &&& 8) != 0 then dW else 0)) <<< 9)
    set row := lhs ||| (1 <<< (12 + idx))
    set hb := getH uw ^^^ getH (uw ^^^ v) ^^^ getH (uw ^^^ w) ^^^ getH (uw ^^^ v ^^^ w)
    set dUx := pU ^^^ pUV ^^^ pUW ^^^ pUVW
    set rB' := rBase ||| (hb <<< idx)
    set m0' := m0 ||| ((dUx &&& 1) <<< idx)
    set m1' := m1 ||| (((dUx >>> 1) &&& 1) <<< idx)
    set m2' := m2 ||| (((dUx >>> 2) &&& 1) <<< idx)
    have hgetPi_lt : ∀ y, getPi y < 8 := fun y ↦ Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    have hgetH_lt : ∀ y, getH y < 2 := fun y ↦ by
      rw [getH_def, Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
    have hdV_lt : dV < 8 := Nat.xor_lt_two_pow (n := 3) (hgetPi_lt _) (hgetPi_lt _)
    have hdW_lt : dW < 8 := Nat.xor_lt_two_pow (n := 3) (hgetPi_lt _) (hgetPi_lt _)
    have hhb_lt : hb < 2 := by
      dsimp only [hb]
      exact Nat.xor_lt_two_pow (n := 1) (Nat.xor_lt_two_pow (n := 1)
        (Nat.xor_lt_two_pow (n := 1) (hgetH_lt _) (hgetH_lt _)) (hgetH_lt _)) (hgetH_lt _)
    have hdx0 : dUx &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
    have hdx1 : (dUx >>> 1) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
    have hdx2 : (dUx >>> 2) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
    have hlhs_lt : lhs < 4096 := by
      have hsub_lt : ∀ a b : Bool, (if a then dV else 0) ^^^ (if b then dW else 0) < 8 := by
        intro a b; split_ifs <;> simp [Nat.xor_lt_two_pow (n := 3), hdV_lt, hdW_lt]
      exact or_lt_two_pow_nine (or_lt_two_pow_six (or_lt_two_pow_three (hsub_lt _ _) (hsub_lt _ _))
        (hsub_lt _ _)) (hsub_lt _ _)
    have hhi' : ∀ k, idx + 1 ≤ k →
        rB'.testBit k = false ∧ m0'.testBit k = false ∧
        m1'.testBit k = false ∧ m2'.testBit k = false := fun k hk ↦ by
      have hk0 := hhi k (by omega)
      have hidx_k : idx < k := by omega
      exact ⟨testBit_or_shl_bit_ge hhb_lt hk0.1 hidx_k,
             testBit_or_shl_bit_ge hdx0 hk0.2.1 hidx_k,
             testBit_or_shl_bit_ge hdx1 hk0.2.2.1 hidx_k,
             testBit_or_shl_bit_ge hdx2 hk0.2.2.2 hidx_k⟩
    have hrv_lt : ∀ k < idx,
        (rVecOf rB' m0' m1' m2' ux delta).testBit k =
          (rVecOf rBase m0 m1 m2 ux delta).testBit k := fun k hk ↦
      testBit_rVecOf_eq_of_lt (testBit_or_shl_bit_lt hk) (testBit_or_shl_bit_lt hk)
        (testBit_or_shl_bit_lt hk) (testBit_or_shl_bit_lt hk)
    have hrow_sh : row >>> 12 = 1 <<< idx := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_shiftRight]
      dsimp only [row]
      rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
      have hlhs0 : lhs.testBit (12 + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show lhs < 2 ^ 12 from hlhs_lt)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hlhs0, Bool.false_or, Nat.testBit_shiftLeft]
      by_cases hi : idx ≤ i
      · have hle : 12 + idx ≤ 12 + i := by omega
        simp [hi, hle, show 12 + i - (12 + idx) = i - idx by omega]
      · have hlt : ¬(12 + idx ≤ 12 + i) := by omega
        simp [hi, hlt]
    have hrow_lt : row >>> 12 < 2 ^ 20 := by
      rw [hrow_sh, Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by omega) hidx_lt
    have hrow_sat : SatRow x (rVecOf rB' m0' m1' m2' ux delta) row := by
      rw [satRow_def]
      have hx_row : x &&& row = x &&& lhs := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and, row, Nat.testBit_lor]
        by_cases hi : i < 12
        · have hsh0 : (1 <<< (12 + idx)).testBit i = false := by
            rw [Nat.testBit_shiftLeft]; simp [show ¬(12 + idx ≤ i) by omega]
          simp [hsh0]
        · have hx0 : x.testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (show x < 2 ^ 12 from hx)
              (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
          simp [hx0]
      rw [hx_row, hrow_sh, parity20_and_one_shiftLeft hidx_lt]
      have heq0 := heq_ps (cv, cw) List.mem_cons_self
      dsimp only [StepEqCond] at heq0
      rw [heq0]
      have hhi0 := hhi idx (le_refl idx)
      have hrB_i : rB'.testBit idx = (hb != 0) := testBit_or_shl_bit_eq hhi0.1 hhb_lt
      have hm0_i : m0'.testBit idx = ((dUx &&& 1) != 0) := testBit_or_shl_bit_eq hhi0.2.1 hdx0
      have hm1_i : m1'.testBit idx = (((dUx >>> 1) &&& 1) != 0) :=
        testBit_or_shl_bit_eq hhi0.2.2.1 hdx1
      have hm2_i : m2'.testBit idx = (((dUx >>> 2) &&& 1) != 0) :=
        testBit_or_shl_bit_eq hhi0.2.2.2 hdx2
      have hdM_i : (0xfffff : ℕ).testBit idx = true := by
        have hfin : ∀ j : Fin 20, (0xfffff : ℕ).testBit j.1 = true := by decide
        exact hfin ⟨idx, hidx_lt⟩
      have hxor_lt2 : ∀ a b : ℕ, a < 2 → b < 2 →
          (((a ^^^ b : ℕ) != 0) = ((a != 0) != (b != 0)) ∧ (a ^^^ b < 2)) := fun a b ha hb ↦
        ⟨by interval_cases a <;> interval_cases b <;> rfl, Nat.xor_lt_two_pow (n := 1) ha hb⟩
      have hite0 : (if (ux &&& 1) != 0 then dUx &&& 1 else 0) < 2 := by
        split_ifs <;> [exact hdx0; omega]
      have hite1 : (if (ux &&& 2) != 0 then (dUx >>> 1) &&& 1 else 0) < 2 := by
        split_ifs <;> [exact hdx1; omega]
      have hite2 : (if (ux &&& 4) != 0 then (dUx >>> 2) &&& 1 else 0) < 2 := by
        split_ifs <;> [exact hdx2; omega]
      have hdm_b : (if delta == 1 then (0xfffff : ℕ) else 0).testBit idx = (delta != 0) := by
        interval_cases delta <;> simp [hdM_i]
      have hm0_if : (if (ux &&& 1) != 0 then m0' else 0).testBit idx =
          (((if (ux &&& 1) != 0 then dUx &&& 1 else 0) : ℕ) != 0) := by
        split_ifs <;> simp [hm0_i]
      have hm1_if : (if (ux &&& 2) != 0 then m1' else 0).testBit idx =
          (((if (ux &&& 2) != 0 then (dUx >>> 1) &&& 1 else 0) : ℕ) != 0) := by
        split_ifs <;> simp [hm1_i]
      have hm2_if : (if (ux &&& 4) != 0 then m2' else 0).testBit idx =
          (((if (ux &&& 4) != 0 then (dUx >>> 2) &&& 1 else 0) : ℕ) != 0) := by
        split_ifs <;> simp [hm2_i]
      have hx1 := hxor_lt2 _ _ hhb_lt hdelta
      have hx2 := hxor_lt2 _ _ hx1.2 hite0
      have hx3 := hxor_lt2 _ _ hx2.2 hite1
      have hx4 := hxor_lt2 _ _ hx3.2 hite2
      have hrV_i : (rVecOf rB' m0' m1' m2' ux delta).testBit idx =
          (((hb ^^^ delta ^^^
            (if (ux &&& 1) != 0 then dUx &&& 1 else 0) ^^^
            (if (ux &&& 2) != 0 then (dUx >>> 1) &&& 1 else 0) ^^^
            (if (ux &&& 4) != 0 then (dUx >>> 2) &&& 1 else 0)) : ℕ) != 0) := by
        dsimp only [rVecOf]
        simp only [Nat.testBit_xor, hrB_i, hdm_b, hm0_if, hm1_if, hm2_if]
        rw [hx4.1, hx3.1, hx2.1, hx1.1]
      rw [hrV_i]
      set rhs := hb ^^^ delta ^^^
        (if (ux &&& 1) != 0 then dUx &&& 1 else 0) ^^^
        (if (ux &&& 2) != 0 then (dUx >>> 1) &&& 1 else 0) ^^^
        (if (ux &&& 4) != 0 then (dUx >>> 2) &&& 1 else 0)
      have hrhs_lt : rhs < 2 := hx4.2
      interval_cases rhs <;> rfl
    have hsat_old : ∀ pr ∈ pivs, SatRow x (rVecOf rB' m0' m1' m2' ux delta) pr.2 := fun pr hpr ↦ by
      have h0 := hsat pr hpr
      rw [satRow_def] at h0 ⊢
      rw [and_eq_of_testBit_lt h0.2 (fun k hk ↦ hrv_lt k hk)]
      exact h0.1
    have hnull_old : ∀ nm ∈ nulls, parity20 (rVecOf rB' m0' m1' m2' ux delta &&& nm) = 0 :=
      fun nm hnm ↦ by
        have h0 := hnull nm hnm
        rw [and_eq_of_testBit_lt h0.2 (fun k hk ↦ hrv_lt k hk)]
        exact h0.1
    have hres := insertRow_inv (row := row) (pivs := pivs) (nulls := nulls)
      (x := x) (rhsVec := rVecOf rB' m0' m1' m2' ux delta) hx hpiv hrow_sat hsat_old hnull_old
      (fun pr hpr ↦ lt_of_lt_of_le (hsat pr hpr).2 (Nat.pow_le_pow_right (by omega) (by omega)))
      (fun nm hnm ↦ lt_of_lt_of_le (hnull nm hnm).2 (Nat.pow_le_pow_right (by omega) (by omega)))
      hrow_lt
    have hfold_lt : ∀ ps : List (ℕ × ℕ), (∀ pr ∈ ps, pr.2 >>> 12 < 2 ^ idx) →
        (ps.foldr (fun (col, prow) acc ↦ if ((acc >>> col) &&& 1) != 0 then acc ^^^ prow else acc)
          row) >>> 12 < 2 ^ (idx + 1) := by
      intro ps hps
      induction ps with
      | nil =>
        simp only [List.foldr_nil]
        rw [hrow_sh, Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
      | cons q rs ihrs =>
        dsimp only [List.foldr_cons]
        split_ifs
        · rw [Nat.shiftRight_xor_distrib]
          exact Nat.xor_lt_two_pow (ihrs fun z hz ↦ hps z (List.mem_cons_of_mem q hz))
            (lt_of_lt_of_le (hps q List.mem_cons_self)
              (Nat.pow_le_pow_right (by omega) (Nat.le_succ idx)))
        · exact ihrs fun z hz ↦ hps z (List.mem_cons_of_mem q hz)
    have hlt_piv' : ∀ pr ∈ (insertRow row pivs nulls).1, pr.2 >>> 12 < 2 ^ (idx + 1) := by
      intro pr hpr
      rw [insertRow_def] at hpr
      set r := pivs.foldr
        (fun (col, prow) acc ↦ if ((acc >>> col) &&& 1) != 0 then acc ^^^ prow else acc) row
      by_cases hc : (r &&& 0xfff) = 0
      · simp only [hc, beq_self_eq_true, ↓reduceIte] at hpr
        exact lt_of_lt_of_le (hsat pr hpr).2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ idx))
      · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at hpr
        rcases List.mem_cons.mp hpr with rfl | hpr'
        · exact hfold_lt pivs fun q hq ↦ (hsat q hq).2
        · exact lt_of_lt_of_le (hsat pr hpr').2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ idx))
    have hlt_null' : ∀ nm ∈ (insertRow row pivs nulls).2, nm < 2 ^ (idx + 1) := by
      intro nm hnm
      rw [insertRow_def] at hnm
      set r := pivs.foldr
        (fun (col, prow) acc ↦ if ((acc >>> col) &&& 1) != 0 then acc ^^^ prow else acc) row
      by_cases hc : (r &&& 0xfff) = 0
      · simp only [hc, beq_self_eq_true, ↓reduceIte] at hnm
        by_cases hrm : (r >>> 12) = 0
        · simp only [hrm, beq_self_eq_true, ↓reduceIte] at hnm
          exact lt_of_lt_of_le (hnull nm hnm).2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ idx))
        · simp only [beq_false_of_ne hrm, Bool.false_eq_true, ↓reduceIte] at hnm
          rcases List.mem_cons.mp hnm with rfl | hnm'
          · exact hfold_lt pivs fun q hq ↦ (hsat q hq).2
          · exact lt_of_lt_of_le (hnull nm hnm').2
              (Nat.pow_le_pow_right (by omega) (Nat.le_succ idx))
      · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at hnm
        exact lt_of_lt_of_le (hnull nm hnm).2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ idx))
    exact ih (idx + 1) (by omega) (insertRow row pivs nulls).1 (insertRow row pivs nulls).2
      rB' m0' m1' m2' hhi' hres.1
      (fun pr hpr ↦ ⟨(hres.2.1 pr hpr).1, hlt_piv' pr hpr⟩)
      (fun nm hnm ↦ ⟨(hres.2.2 nm hnm).1, hlt_null' nm hnm⟩)
      (fun q hq ↦ heq_ps q (List.mem_cons_of_mem (cv, cw) hq))

lemma prepHyper_sat (uw alpha ux delta x : ℕ)
    (hx : x < 4096) (hdelta : delta < 2)
    (heq_ps :
      let hd := hyperData alpha
      let b0 := hd.2.2.2.2.2.2.1
      let b1 := hd.2.2.2.2.2.2.2.1
      let b2 := hd.2.2.2.2.2.2.2.2 &&& 0xff
      let b3 := hd.2.2.2.2.2.2.2.2 >>> 8
      ∀ p ∈ pairsCW,
        let cv := p.1; let cw := p.2
        let v := (if (cv &&& 1) != 0 then b0 else 0) ^^^
                 (if (cv &&& 2) != 0 then b1 else 0) ^^^
                 (if (cv &&& 4) != 0 then b2 else 0) ^^^
                 (if (cv &&& 8) != 0 then b3 else 0)
        let w := (if (cw &&& 1) != 0 then b0 else 0) ^^^
                 (if (cw &&& 2) != 0 then b1 else 0) ^^^
                 (if (cw &&& 4) != 0 then b2 else 0) ^^^
                 (if (cw &&& 8) != 0 then b3 else 0)
        let pU := getPi uw; let pUV := getPi (uw ^^^ v)
        let pUW := getPi (uw ^^^ w); let pUVW := getPi (uw ^^^ v ^^^ w)
        let dV := pUVW ^^^ pUV; let dW := pUVW ^^^ pUW
        let lhs :=
          ((if (cv &&& 1) != 0 then dV else 0) ^^^ (if (cw &&& 1) != 0 then dW else 0)) |||
          (((if (cv &&& 2) != 0 then dV else 0) ^^^ (if (cw &&& 2) != 0 then dW else 0)) <<< 3) |||
          (((if (cv &&& 4) != 0 then dV else 0) ^^^ (if (cw &&& 4) != 0 then dW else 0)) <<< 6) |||
          (((if (cv &&& 8) != 0 then dV else 0) ^^^ (if (cw &&& 8) != 0 then dW else 0)) <<< 9)
        let hb := getH uw ^^^ getH (uw ^^^ v) ^^^ getH (uw ^^^ w) ^^^ getH (uw ^^^ v ^^^ w)
        let dUx := pU ^^^ pUV ^^^ pUW ^^^ pUVW
        parity12 (x &&& lhs) =
          hb ^^^ delta ^^^
            (if (ux &&& 1) != 0 then dUx &&& 1 else 0) ^^^
            (if (ux &&& 2) != 0 then (dUx >>> 1) &&& 1 else 0) ^^^
            (if (ux &&& 4) != 0 then (dUx >>> 2) &&& 1 else 0)) :
    let res := prepHyper uw alpha
    let rrefMasks := res.2.2.2.2.2.2.2.2.2.1
    let nulls := res.2.2.2.2.2.2.2.2.2.2.1
    let kerVecs := res.2.2.2.2.2.2.2.2.2.2.2.1
    let rBase := res.2.2.2.2.2.2.2.2.2.2.2.2.1
    let m0 := res.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let m1 := res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let m2 := res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let dMask := if delta == 1 then 0xfffff else 0
    let rVec := rBase ^^^ dMask ^^^
      (if (ux &&& 1) != 0 then m0 else 0) ^^^
      (if (ux &&& 2) != 0 then m1 else 0) ^^^
      (if (ux &&& 4) != 0 then m2 else 0)
    nulls.any (fun nm ↦ parity20 (rVec &&& nm) != 0) = false ∧
      x ∈ enumSolsFast rrefMasks kerVecs rVec := by
  rw [prepHyper_def]
  dsimp only [rVecOf]
  exact build_eq_inv uw alpha (hyperData alpha).2.2.1 (hyperData alpha).2.2.2.1
    (hyperData alpha).2.2.2.2.1 (hyperData alpha).2.2.2.2.2.1
    (hyperData alpha).2.2.2.2.2.2.1 (hyperData alpha).2.2.2.2.2.2.2.1
    ((hyperData alpha).2.2.2.2.2.2.2.2 &&& 0xff)
    ((hyperData alpha).2.2.2.2.2.2.2.2 >>> 8)
    ux (delta) x hx hdelta pairsCW 0 (by decide) [] [] 0 0 0 0
    (fun _ _ ↦ ⟨Nat.zero_testBit _, Nat.zero_testBit _, Nat.zero_testBit _, Nat.zero_testBit _⟩)
    trivial (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h) heq_ps

end Papers.arxiv_2310_10162
