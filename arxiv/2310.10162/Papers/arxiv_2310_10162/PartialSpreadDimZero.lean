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

public import Papers.arxiv_2310_10162.PartialSpreadSubspace

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Affine Four-Point Bridges and `dim = 0` Partial-Spread Candidate Membership

Provides the 4-point `fFast` identities, EA affine reductions (`PsAffProp`), bit-slicing
lemmas, and `dim0_cand_mem` showing that any `dim(W ⊓ subU0) = 0` subspace produces a
candidate in `checkGraphBothUw` whose `candCMask` hits bit `vecToNat c0`.
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction Finset

/-! ### 1. Bit-level and Four-Point `fFast` Identities -/

section AffineFourPoint

lemma dot3_lt_two (a b : ℕ) : dot3 a b < 2 := and_one_lt_two _

lemma parity5_lt_two (a : ℕ) : parity5 a < 2 := and_one_lt_two _

lemma getH_lt_two (w : ℕ) : getH w < 2 := and_one_lt_two _

lemma getPi_lt (w : ℕ) : getPi w < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

lemma fFast_lt_two (x w : ℕ) : fFast x w < 2 :=
  nat_xor_lt_two (dot3_lt_two _ _) (getH_lt_two _)

lemma zmod2_eq_of_nat_lt_two {a b : ℕ} (ha : a < 2) (hb : b < 2)
    (h : (a : ZMod 2) = (b : ZMod 2)) : a = b := by
  interval_cases a <;> interval_cases b
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

lemma dot3_zero_left (b : ℕ) : dot3 0 b = 0 := by
  rw [dot3_def]; simp

lemma dot3_zero_right (a : ℕ) : dot3 a 0 = 0 := by
  rw [dot3_def]; simp

lemma ite_dot3_left (b : Bool) (x d : ℕ) :
    (if b then dot3 x d else 0) = dot3 (if b then x else 0) d := by
  cases b <;> simp [dot3_zero_left]

lemma ite_dot3_right (b : Bool) (c x : ℕ) :
    (if b then dot3 c x else 0) = dot3 c (if b then x else 0) := by
  cases b <;> simp [dot3_zero_right]

lemma ite_parity5_and (b : Bool) (c x : ℕ) :
    (if b then parity5 (c &&& x) else 0) = parity5 (c &&& (if b then x else 0)) := by
  cases b
  · simp [parity5_def]
  · rfl

lemma ite_natToVec (k : ℕ) (b : Bool) (x : ℕ) :
    (if b then natToVec k x else 0) = natToVec k (if b then x else 0) := by
  cases b <;> simp [natToVec_zero]

lemma ite_split35_symm (b : Bool) (x : Fin 3 → ZMod 2) (w : Fin 5 → ZMod 2) :
    (if b then split35.symm (x, w) else 0) =
      split35.symm (if b then x else 0, if b then w else 0) := by
  cases b
  · exact (map_zero split35.symm).symm
  · rfl

lemma dot3_eq_sum_bits {ux d : ℕ} (hux : ux < 8) (hd : d < 8) :
    dot3 ux d =
      (if (ux &&& 1) != 0 then d &&& 1 else 0) ^^^
      (if (ux &&& 2) != 0 then (d >>> 1) &&& 1 else 0) ^^^
      (if (ux &&& 4) != 0 then (d >>> 2) &&& 1 else 0) := by
  have hfin : ∀ u v : Fin 8,
      dot3 u.1 v.1 =
        (if (u.1 &&& 1) != 0 then v.1 &&& 1 else 0) ^^^
        (if (u.1 &&& 2) != 0 then (v.1 >>> 1) &&& 1 else 0) ^^^
        (if (u.1 &&& 4) != 0 then (v.1 >>> 2) &&& 1 else 0) := by
    decide +kernel
  exact hfin ⟨ux, hux⟩ ⟨d, hd⟩

lemma fFast_four_point_expand (ux uw vx vw wx ww : ℕ) :
    fFast ux uw ^^^ fFast (ux ^^^ vx) (uw ^^^ vw) ^^^
      fFast (ux ^^^ wx) (uw ^^^ ww) ^^^
      fFast (ux ^^^ vx ^^^ wx) (uw ^^^ vw ^^^ ww) =
    (getH uw ^^^ getH (uw ^^^ vw) ^^^ getH (uw ^^^ ww) ^^^ getH (uw ^^^ vw ^^^ ww)) ^^^
      dot3 ux (getPi uw ^^^ getPi (uw ^^^ vw) ^^^ getPi (uw ^^^ ww) ^^^
        getPi (uw ^^^ vw ^^^ ww)) ^^^
      dot3 vx (getPi (uw ^^^ vw ^^^ ww) ^^^ getPi (uw ^^^ vw)) ^^^
      dot3 wx (getPi (uw ^^^ vw ^^^ ww) ^^^ getPi (uw ^^^ ww)) := by
  have hf_lt : ∀ a b, fFast a b < 2 := fFast_lt_two
  have hg_lt : ∀ a, getH a < 2 := getH_lt_two
  have hd_lt : ∀ a b, dot3 a b < 2 := dot3_lt_two
  refine zmod2_eq_of_nat_lt_two (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two
    (hf_lt _ _) (hf_lt _ _)) (hf_lt _ _)) (hf_lt _ _))
    (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two
      (nat_xor_lt_two (hg_lt _) (hg_lt _)) (hg_lt _)) (hg_lt _)) (hd_lt _ _))
      (hd_lt _ _)) (hd_lt _ _)) ?_
  have hf_z : ∀ a b, (fFast a b : ZMod 2) = (dot3 a (getPi b) : ZMod 2) + (getH b : ZMod 2) :=
    fun a b ↦ zmod2_nat_xor _ _ (hd_lt _ _) (hg_lt _)
  have hdl_z : ∀ a b c, (dot3 (a ^^^ b) c : ZMod 2) = (dot3 a c : ZMod 2) + (dot3 b c : ZMod 2) :=
    fun a b c ↦ by rw [dot3_xor_left, zmod2_nat_xor _ _ (hd_lt _ _) (hd_lt _ _)]
  have hdr_z : ∀ a b c, (dot3 a (b ^^^ c) : ZMod 2) = (dot3 a b : ZMod 2) + (dot3 a c : ZMod 2) :=
    fun a b c ↦ by rw [dot3_xor_right, zmod2_nat_xor _ _ (hd_lt _ _) (hd_lt _ _)]
  rw [zmod2_nat_xor _ _ (nat_xor_lt_two (nat_xor_lt_two (hf_lt _ _) (hf_lt _ _)) (hf_lt _ _))
      (hf_lt _ _),
    zmod2_nat_xor _ _ (nat_xor_lt_two (hf_lt _ _) (hf_lt _ _)) (hf_lt _ _),
    zmod2_nat_xor _ _ (hf_lt _ _) (hf_lt _ _),
    zmod2_nat_xor _ _ (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two
      (nat_xor_lt_two (hg_lt _) (hg_lt _)) (hg_lt _)) (hg_lt _)) (hd_lt _ _)) (hd_lt _ _))
      (hd_lt _ _),
    zmod2_nat_xor _ _ (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two
      (hg_lt _) (hg_lt _)) (hg_lt _)) (hg_lt _)) (hd_lt _ _)) (hd_lt _ _),
    zmod2_nat_xor _ _ (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two (hg_lt _) (hg_lt _))
      (hg_lt _)) (hg_lt _)) (hd_lt _ _),
    zmod2_nat_xor _ _ (nat_xor_lt_two (nat_xor_lt_two (hg_lt _) (hg_lt _)) (hg_lt _)) (hg_lt _),
    zmod2_nat_xor _ _ (nat_xor_lt_two (hg_lt _) (hg_lt _)) (hg_lt _),
    zmod2_nat_xor _ _ (hg_lt _) (hg_lt _)]
  simp only [hf_z, hdl_z, hdr_z]
  ring_nf

private lemma testBit_lt_of_ge {a k i : ℕ} (ha : a < 2 ^ k) (hi : k ≤ i) :
    a.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hi))

lemma pack4_slices {l0 l1 l2 l3 : ℕ}
    (h0 : l0 < 8) (h1 : l1 < 8) (h2 : l2 < 8) (h3 : l3 < 8) :
    let x := l0 ||| (l1 <<< 3) ||| (l2 <<< 6) ||| (l3 <<< 9)
    x < 4096 ∧ x &&& 7 = l0 ∧ (x >>> 3) &&& 7 = l1 ∧
      (x >>> 6) &&& 7 = l2 ∧ (x >>> 9) &&& 7 = l3 := by
  intro x
  have hlt1 : l0 ||| (l1 <<< 3) < 64 := or_lt_two_pow_three h0 h1
  have hlt2 : l0 ||| (l1 <<< 3) ||| (l2 <<< 6) < 512 := or_lt_two_pow_six hlt1 h2
  have hx : x < 4096 := or_lt_two_pow_nine hlt2 h3
  have h0' : l0 < 2 ^ 3 := by simpa using h0
  have h1' : l1 < 2 ^ 3 := by simpa using h1
  have h2' : l2 < 2 ^ 3 := by simpa using h2
  have h3' : l3 < 2 ^ 3 := by simpa using h3
  have h7_ge : ∀ i, 3 ≤ i → (7 : ℕ).testBit i = false := fun i hi ↦
    testBit_lt_of_ge (by decide : (7 : ℕ) < 2 ^ 3) hi
  refine ⟨hx, ?_, ?_, ?_, ?_⟩
  · refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and]
    by_cases hi : i < 3
    · have h7 : (7 : ℕ).testBit i = true := by interval_cases i <;> decide
      have hf1 : (l1 <<< 3).testBit i = false := by
        rw [Nat.testBit_shiftLeft]; simp [show ¬(3 ≤ i) by omega]
      have hf2 : (l2 <<< 6).testBit i = false := by
        rw [Nat.testBit_shiftLeft]; simp [show ¬(6 ≤ i) by omega]
      have hf3 : (l3 <<< 9).testBit i = false := by
        rw [Nat.testBit_shiftLeft]; simp [show ¬(9 ≤ i) by omega]
      simp only [x, Nat.testBit_lor, hf1, hf2, hf3, Bool.or_false, h7, Bool.and_true]
    · have h7 : (7 : ℕ).testBit i = false := h7_ge i (by omega)
      have hl : l0.testBit i = false := testBit_lt_of_ge h0' (by omega)
      simp [h7, hl]
  · refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : i < 3
    · have h7 : (7 : ℕ).testBit i = true := by interval_cases i <;> decide
      have hf0 : l0.testBit (3 + i) = false := testBit_lt_of_ge h0' (by omega)
      have hf1 : (l1 <<< 3).testBit (3 + i) = l1.testBit i := by
        rw [Nat.testBit_shiftLeft]; simp [show 3 ≤ 3 + i by omega, show 3 + i - 3 = i by omega]
      have hf2 : (l2 <<< 6).testBit (3 + i) = false := by
        rw [Nat.testBit_shiftLeft]; simp [show ¬(6 ≤ 3 + i) by omega]
      have hf3 : (l3 <<< 9).testBit (3 + i) = false := by
        rw [Nat.testBit_shiftLeft]; simp [show ¬(9 ≤ 3 + i) by omega]
      simp only [x, Nat.testBit_lor, hf0, hf1, hf2, hf3, Bool.false_or, Bool.or_false, h7,
        Bool.and_true]
    · have h7 : (7 : ℕ).testBit i = false := h7_ge i (by omega)
      have hl : l1.testBit i = false := testBit_lt_of_ge h1' (by omega)
      simp [h7, hl]
  · refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : i < 3
    · have h7 : (7 : ℕ).testBit i = true := by interval_cases i <;> decide
      have hf0 : l0.testBit (6 + i) = false := testBit_lt_of_ge h0' (by omega)
      have hf1 : (l1 <<< 3).testBit (6 + i) = false := by
        rw [Nat.testBit_shiftLeft]
        have hf : l1.testBit (6 + i - 3) = false := testBit_lt_of_ge h1' (by omega)
        simp [show 3 ≤ 6 + i by omega, hf]
      have hf2 : (l2 <<< 6).testBit (6 + i) = l2.testBit i := by
        rw [Nat.testBit_shiftLeft]; simp [show 6 ≤ 6 + i by omega, show 6 + i - 6 = i by omega]
      have hf3 : (l3 <<< 9).testBit (6 + i) = false := by
        rw [Nat.testBit_shiftLeft]; simp [show ¬(9 ≤ 6 + i) by omega]
      simp only [x, Nat.testBit_lor, hf0, hf1, hf2, hf3, Bool.false_or, Bool.or_false, h7,
        Bool.and_true]
    · have h7 : (7 : ℕ).testBit i = false := h7_ge i (by omega)
      have hl : l2.testBit i = false := testBit_lt_of_ge h2' (by omega)
      simp [h7, hl]
  · refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : i < 3
    · have h7 : (7 : ℕ).testBit i = true := by interval_cases i <;> decide
      have hf0 : l0.testBit (9 + i) = false := testBit_lt_of_ge h0' (by omega)
      have hf1 : (l1 <<< 3).testBit (9 + i) = false := by
        rw [Nat.testBit_shiftLeft]
        have hf : l1.testBit (9 + i - 3) = false := testBit_lt_of_ge h1' (by omega)
        simp [show 3 ≤ 9 + i by omega, hf]
      have hf2 : (l2 <<< 6).testBit (9 + i) = false := by
        rw [Nat.testBit_shiftLeft]
        have hf : l2.testBit (9 + i - 6) = false := testBit_lt_of_ge h2' (by omega)
        simp [show 6 ≤ 9 + i by omega, hf]
      have hf3 : (l3 <<< 9).testBit (9 + i) = l3.testBit i := by
        rw [Nat.testBit_shiftLeft]; simp [show 9 ≤ 9 + i by omega, show 9 + i - 9 = i by omega]
      simp only [x, Nat.testBit_lor, hf0, hf1, hf2, hf3, Bool.false_or, h7, Bool.and_true]
    · have h7 : (7 : ℕ).testBit i = false := h7_ge i (by omega)
      have hl : l3.testBit i = false := testBit_lt_of_ge h3' (by omega)
      simp [h7, hl]

lemma lor_shl3_and_seven {l w : ℕ} (hl : l < 8) : (l ||| (w <<< 3)) &&& 7 = l := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and, Nat.testBit_lor]
  by_cases hi : i < 3
  · have h7 : (7 : ℕ).testBit i = true := by interval_cases i <;> decide
    have hf : (w <<< 3).testBit i = false := by
      rw [Nat.testBit_shiftLeft]; simp [show ¬(3 ≤ i) by omega]
    simp [hf, h7]
  · have hl' : l < 2 ^ 3 := by simpa using hl
    have h7 : (7 : ℕ).testBit i = false := testBit_lt_of_ge (by decide : (7 : ℕ) < 2 ^ 3) (by omega)
    have hli : l.testBit i = false := testBit_lt_of_ge hl' (by omega)
    simp [h7, hli]

lemma exists_testBit_of_ne_zero {n : ℕ} (hn : n ≠ 0) : ∃ w, n.testBit w = true := by
  by_contra h
  push Not at h
  exact hn (Nat.eq_of_testBit_eq fun w ↦ by
    have := h w
    cases hw : n.testBit w <;> simp_all)

private lemma testBit_forNat_mask32_aux (P : ℕ → Bool) (w : ℕ) :
    ∀ n init : ℕ,
      (forNat n (fun k m ↦ if P k then m ||| (1 <<< k) else m) init).testBit w =
        (init.testBit w || (decide (w < n) && P w)) := by
  intro n
  induction n with
  | zero => intro init; rw [forNat_zero]; simp
  | succ n ih =>
    intro init
    rw [forNat_succ]
    rw [ih]
    by_cases hPn : P n = true
    · simp only [hPn, ↓reduceIte, testBit_lor_shiftLeft_one]
      by_cases hwn : w = n
      · subst hwn; simp [hPn]
      · have hlt : decide (w < n + 1) = decide (w < n) :=
          Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
        rw [hlt]; simp [hwn]
    · simp only [hPn, Bool.false_eq_true, ↓reduceIte]
      by_cases hwn : w = n
      · subst hwn; simp [hPn]
      · have hlt : decide (w < n + 1) = decide (w < n) :=
          Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
        rw [hlt]

lemma testBit_forNat_mask32 (P : ℕ → Bool) (w : ℕ) :
    (forNat 32 (fun k m ↦ if P k then m ||| (1 <<< k) else m) 0).testBit w =
      (decide (w < 32) && P w) := by
  rw [testBit_forNat_mask32_aux]
  simp

/-- Affine evaluation condition for `ex45ANF` on nonzero vectors of a candidate subspace `W`:
`ex45ANF (u + v) + ex45ANF u + delta = dotProduct c0 v` for all `0 ≠ v ∈ W`. -/
@[expose]
def PsAffProp (delta : ZMod 2) (u c0 : Fin 8 → ZMod 2)
    (W : Submodule (ZMod 2) (Fin 8 → ZMod 2)) : Prop :=
  ∀ v ∈ W, v ≠ 0 → ex45ANF (u + v) + ex45ANF u + delta = dotProduct c0 v

lemma four_point_zmod2 {u c0 v w : Fin 8 → ZMod 2} {delta : ZMod 2}
    (hv : ex45ANF (u + v) + ex45ANF u + delta = dotProduct c0 v)
    (hw : ex45ANF (u + w) + ex45ANF u + delta = dotProduct c0 w)
    (hvw : ex45ANF (u + (v + w)) + ex45ANF u + delta = dotProduct c0 (v + w)) :
    ex45ANF u + ex45ANF (u + v) + ex45ANF (u + w) + ex45ANF (u + (v + w)) = delta := by
  rw [dotProduct_add] at hvw
  have hid : ∀ a b c d e f g : ZMod 2,
      a + b + e = c → d + b + e = f → g + b + e = c + f → b + a + d + g = e := by decide
  exact hid _ _ _ _ _ _ _ hv hw hvw

lemma fFast_four_point_of_zmod2 {u v w : Fin 8 → ZMod 2} {deltaN : ℕ}
    (hdelta : deltaN < 2)
    (hsum : ex45ANF u + ex45ANF (u + v) + ex45ANF (u + w) + ex45ANF (u + (v + w)) =
      (deltaN : ZMod 2)) :
    fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2) ^^^
      fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 v).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 v).2) ^^^
      fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 w).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 w).2) ^^^
      fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 v).1 ^^^ vecToNat (split35 w).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 v).2 ^^^ vecToNat (split35 w).2) =
      deltaN := by
  have hu : ex45ANF u =
      (fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2) : ZMod 2) := by
    conv_lhs => rw [← split35.symm_apply_apply u, ex45ANF_eq_fFast]
  have huv : ex45ANF (u + v) =
      (fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 v).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 v).2) : ZMod 2) := by
    have hp : u + v =
        split35.symm ((split35 u).1 + (split35 v).1, (split35 u).2 + (split35 v).2) := by
      rw [← split35_symm_add, split35.symm_apply_apply, split35.symm_apply_apply]
    rw [hp, ex45ANF_eq_fFast, vecToNat_add, vecToNat_add]
  have huw : ex45ANF (u + w) =
      (fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 w).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 w).2) : ZMod 2) := by
    have hp : u + w =
        split35.symm ((split35 u).1 + (split35 w).1, (split35 u).2 + (split35 w).2) := by
      rw [← split35_symm_add, split35.symm_apply_apply, split35.symm_apply_apply]
    rw [hp, ex45ANF_eq_fFast, vecToNat_add, vecToNat_add]
  have huvw : ex45ANF (u + (v + w)) =
      (fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 v).1 ^^^ vecToNat (split35 w).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 v).2 ^^^ vecToNat (split35 w).2) :
        ZMod 2) := by
    have hp : u + (v + w) = split35.symm
        ((split35 u).1 + (split35 v).1 + (split35 w).1,
         (split35 u).2 + (split35 v).2 + (split35 w).2) := by
      rw [← split35_symm_add, ← split35_symm_add, split35.symm_apply_apply,
        split35.symm_apply_apply, split35.symm_apply_apply, add_assoc]
    rw [hp, ex45ANF_eq_fFast, vecToNat_add, vecToNat_add, vecToNat_add, vecToNat_add]
  have hf_lt : ∀ a b, fFast a b < 2 := fFast_lt_two
  refine zmod2_eq_of_nat_lt_two (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two
    (hf_lt _ _) (hf_lt _ _)) (hf_lt _ _)) (hf_lt _ _)) hdelta ?_
  rw [zmod2_nat_xor _ _ (nat_xor_lt_two (nat_xor_lt_two (hf_lt _ _) (hf_lt _ _)) (hf_lt _ _))
    (hf_lt _ _),
    zmod2_nat_xor _ _ (nat_xor_lt_two (hf_lt _ _) (hf_lt _ _)) (hf_lt _ _),
    zmod2_nat_xor _ _ (hf_lt _ _) (hf_lt _ _), ← hu, ← huv, ← huw, ← huvw, hsum]

lemma four_point_fFast_of_psAff {u c0 v w : Fin 8 → ZMod 2} {deltaN : ℕ}
    (hdelta : deltaN < 2) {W : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hAff : PsAffProp (deltaN : ZMod 2) u c0 W)
    (hv : v ∈ W) (hw : w ∈ W) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w) :
    fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2) ^^^
      fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 v).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 v).2) ^^^
      fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 w).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 w).2) ^^^
      fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 v).1 ^^^ vecToNat (split35 w).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 v).2 ^^^ vecToNat (split35 w).2) =
      deltaN := by
  have hvw0 : v + w ≠ 0 := fun h ↦ hvw (by
    have h1 := congrArg (· + w) h
    rw [add_assoc, zmod2_vec_add_self, add_zero, zero_add] at h1
    exact h1)
  exact fFast_four_point_of_zmod2 hdelta
    (four_point_zmod2 (hAff v hv hv0) (hAff w hw hw0) (hAff (v + w) (W.add_mem hv hw) hvw0))

lemma four_point_fFast_of_psPlus {u c0 v w : Fin 8 → ZMod 2}
    {W : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hAll : ∀ x ∈ W, ex45ANF (u + x) + ex45ANF u = dotProduct c0 x)
    (hv : v ∈ W) (hw : w ∈ W) :
    fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2) ^^^
      fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 v).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 v).2) ^^^
      fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 w).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 w).2) ^^^
      fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 v).1 ^^^ vecToNat (split35 w).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 v).2 ^^^ vecToNat (split35 w).2) =
      0 := by
  have h0 : ∀ x ∈ W, ex45ANF (u + x) + ex45ANF u + (0 : ZMod 2) = dotProduct c0 x := fun x hx ↦ by
    rw [add_zero]; exact hAll x hx
  exact fFast_four_point_of_zmod2 (by omega)
    (four_point_zmod2 (h0 v hv) (h0 w hw) (h0 (v + w) (W.add_mem hv hw)))

lemma phi_eq_dot3_xor_parity5 {u c0 v : Fin 8 → ZMod 2} {deltaN : ℕ}
    (hdelta : deltaN < 2) {W : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hAff : PsAffProp (deltaN : ZMod 2) u c0 W) (hv : v ∈ W) (hv0 : v ≠ 0) :
    fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 v).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 v).2) ^^^
      fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2) ^^^ deltaN =
      dot3 (vecToNat (split35 c0).1) (vecToNat (split35 v).1) ^^^
        parity5 (vecToNat (split35 c0).2 &&& vecToNat (split35 v).2) := by
  have hlin := hAff v hv hv0
  have hu : ex45ANF u = (fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2) : ZMod 2) := by
    conv_lhs => rw [← split35.symm_apply_apply u, ex45ANF_eq_fFast]
  have huv : ex45ANF (u + v) =
      (fFast (vecToNat (split35 u).1 ^^^ vecToNat (split35 v).1)
        (vecToNat (split35 u).2 ^^^ vecToNat (split35 v).2) : ZMod 2) := by
    have hp : u + v =
        split35.symm ((split35 u).1 + (split35 v).1, (split35 u).2 + (split35 v).2) := by
      rw [← split35_symm_add, split35.symm_apply_apply, split35.symm_apply_apply]
    rw [hp, ex45ANF_eq_fFast, vecToNat_add, vecToNat_add]
  have hdot : dotProduct c0 v =
      (dot3 (vecToNat (split35 c0).1) (vecToNat (split35 v).1) : ZMod 2) +
        (parity5 (vecToNat (split35 c0).2 &&& vecToNat (split35 v).2) : ZMod 2) := by
    conv_lhs =>
      rw [← split35.symm_apply_apply c0, ← split35.symm_apply_apply v,
        dotProduct_split35_symm, dotProduct_eq_dot3, dotProduct_eq_parity5]
  refine zmod2_eq_of_nat_lt_two
    (nat_xor_lt_two (nat_xor_lt_two (fFast_lt_two _ _) (fFast_lt_two _ _)) hdelta)
    (nat_xor_lt_two (dot3_lt_two _ _) (parity5_lt_two _)) ?_
  rw [zmod2_nat_xor _ _ (nat_xor_lt_two (fFast_lt_two _ _) (fFast_lt_two _ _)) hdelta,
    zmod2_nat_xor _ _ (fFast_lt_two _ _) (fFast_lt_two _ _),
    zmod2_nat_xor _ _ (dot3_lt_two _ _) (parity5_lt_two _), ← huv, ← hu, ← hdot, hlin]

end AffineFourPoint

/-! ### 2. `dim = 0` Graph Candidate Membership and Bitmask Hit -/

section DimZeroShared

lemma dim0_cand_mem {u c0 : Fin 8 → ZMod 2} {deltaN : ℕ} (hdelta : deltaN < 2)
    {W : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = 4)
    (hdim0 : Module.finrank (ZMod 2) ↥(W ⊓ subU0) = 0)
    (hAff : PsAffProp (deltaN : ZMod 2) u c0 W)
    (hwh : ((whNegMaskVal >>> vecToNat c0) &&& 1) =
      fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2) ^^^
        parity8 (vecToNat c0 &&& vecToNat u)) :
    let ux := vecToNat (split35 u).1
    let uw := vecToNat (split35 u).2
    let fu := fFast ux uw
    let hypers := forNat 31 (fun a0 acc ↦ prepHyper uw (a0 + 1) :: acc) []
    let dMask := if deltaN == 1 then 0xfffff else 0
    let cands := hypers.foldl (fun acc (alpha, j0, j1, j2, j3, b0, b1, b2, b3, rrefMasks,
        nulls, kerVecs, rBase, m0, m1, m2) ↦
      let rVec := rBase ^^^ dMask ^^^
        (if (ux &&& 1) != 0 then m0 else 0) ^^^
        (if (ux &&& 2) != 0 then m1 else 0) ^^^
        (if (ux &&& 4) != 0 then m2 else 0)
      if nulls.any (fun nm ↦ parity20 (rVec &&& nm) != 0) then acc
      else
        (enumSolsFast rrefMasks kerVecs rVec).foldl (fun acc2 xm ↦
          let l0 := xm &&& 7; let l1 := (xm >>> 3) &&& 7
          let l2 := (xm >>> 6) &&& 7; let l3 := (xm >>> 9) &&& 7
          let phi0 := fFast (ux ^^^ l0) (uw ^^^ b0) ^^^ fu ^^^ deltaN
          let phi1 := fFast (ux ^^^ l1) (uw ^^^ b1) ^^^ fu ^^^ deltaN
          let phi2 := fFast (ux ^^^ l2) (uw ^^^ b2) ^^^ fu ^^^ deltaN
          let phi3 := fFast (ux ^^^ l3) (uw ^^^ b3) ^^^ fu ^^^ deltaN
          if chk15 ux uw fu deltaN b0 b1 b2 b3 l0 l1 l2 l3 phi0 phi1 phi2 phi3 then
            (alpha, j0, j1, j2, j3, l0, l1, l2, l3, phi0, phi1, phi2, phi3) :: acc2
          else acc2) acc) []
    ∃ (alpha j0 j1 j2 j3 b0 l0 l1 l2 l3 phi0 phi1 phi2 phi3 : ℕ),
      0 < alpha ∧ alpha < 32 ∧ b0 ≠ 0 ∧
      b0 = (hyperData alpha).2.2.2.2.2.2.1 ∧
      split35.symm (natToVec 3 l0, natToVec 5 b0) ∈ W ∧
      (alpha, j0, j1, j2, j3, l0, l1, l2, l3, phi0, phi1, phi2, phi3) ∈ cands ∧
      (candCMask (vecToNat u) fu alpha j0 j1 j2 j3 l0 l1 l2 l3 phi0 phi1 phi2 phi3).testBit
        (vecToNat c0) = true := by
  set ux := vecToNat (split35 u).1
  set uw := vecToNat (split35 u).2
  set fu := fFast ux uw
  have hux_lt : ux < 8 := vecToNat_lt _
  have huw_lt : uw < 32 := vecToNat_lt _
  have hfrW : Module.finrank (ZMod 2) (W.map projW) = 4 := by
    have hadd := finrank_map_projW_add_finrank_inf_subU0 W hW
    omega
  obtain ⟨alpha, halpha0, halpha32, hS_mem⟩ := exists_alpha_of_finrank_four (W.map projW) hfrW
  have hhd_all := allNat_iff.mp subspace_and_dim12_plus_ok.2.2.2.2.2.1 (alpha - 1) (by omega)
  have hα_eq : (alpha - 1) + 1 = alpha := by omega
  dsimp only at hhd_all
  rw [hα_eq] at hhd_all
  set hd := hyperData alpha
  set j0 := hd.2.2.1; set j1 := hd.2.2.2.1
  set j2 := hd.2.2.2.2.1; set j3 := hd.2.2.2.2.2.1
  set b0 := hd.2.2.2.2.2.2.1; set b1 := hd.2.2.2.2.2.2.2.1
  set b2 := hd.2.2.2.2.2.2.2.2 &&& 0xff; set b3 := hd.2.2.2.2.2.2.2.2 >>> 8
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhd_all
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hb0_lt⟩, hb1_lt⟩, hb2_lt⟩, hb3_lt⟩,
    hp0⟩, hp1⟩, hp2⟩, hp3⟩, hcomb_nz⟩, hcw_ok⟩ := hhd_all
  have hw0 : natToVec 5 b0 ∈ W.map projW :=
    (hS_mem _).mpr (by rw [vecToNat_natToVec hb0_lt]; exact hp0)
  have hw1 : natToVec 5 b1 ∈ W.map projW :=
    (hS_mem _).mpr (by rw [vecToNat_natToVec hb1_lt]; exact hp1)
  have hw2 : natToVec 5 b2 ∈ W.map projW :=
    (hS_mem _).mpr (by rw [vecToNat_natToVec hb2_lt]; exact hp2)
  have hw3 : natToVec 5 b3 ∈ W.map projW :=
    (hS_mem _).mpr (by rw [vecToNat_natToVec hb3_lt]; exact hp3)
  have liftW : ∀ w : Fin 5 → ZMod 2, w ∈ W.map projW →
      ∃ lx : Fin 3 → ZMod 2, split35.symm (lx, w) ∈ W := fun w hw ↦ by
    rw [Submodule.mem_map] at hw
    obtain ⟨v, hvW, hvw⟩ := hw
    refine ⟨(split35 v).1, ?_⟩
    have hv_eq : split35.symm ((split35 v).1, w) = v := by
      rw [← hvw]; exact split35.symm_apply_apply v
    rwa [hv_eq]
  obtain ⟨lx0, hv0⟩ := liftW _ hw0
  obtain ⟨lx1, hv1⟩ := liftW _ hw1
  obtain ⟨lx2, hv2⟩ := liftW _ hw2
  obtain ⟨lx3, hv3⟩ := liftW _ hw3
  set v0 := split35.symm (lx0, natToVec 5 b0)
  set v1 := split35.symm (lx1, natToVec 5 b1)
  set v2 := split35.symm (lx2, natToVec 5 b2)
  set v3 := split35.symm (lx3, natToVec 5 b3)
  set l0 := vecToNat lx0; set l1 := vecToNat lx1
  set l2 := vecToNat lx2; set l3 := vecToNat lx3
  have hl0_lt : l0 < 8 := vecToNat_lt _
  have hl1_lt : l1 < 8 := vecToNat_lt _
  have hl2_lt : l2 < 8 := vecToNat_lt _
  have hl3_lt : l3 < 8 := vecToNat_lt _
  have hbw_ne : ∀ m, 1 ≤ m → m < 16 →
      ((if (m &&& 1) != 0 then b0 else 0) ^^^
       (if (m &&& 2) != 0 then b1 else 0) ^^^
       (if (m &&& 4) != 0 then b2 else 0) ^^^
       (if (m &&& 8) != 0 then b3 else 0)) ≠ 0 := fun m hm1 hm2 ↦ by
    have := allNat_iff.mp hcomb_nz (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at this
    simpa using this
  have hb0_ne : b0 ≠ 0 := by simpa using hbw_ne 1 (by omega) (by omega)
  let mkL (m : ℕ) : ℕ :=
    (if (m &&& 1) != 0 then l0 else 0) ^^^
    (if (m &&& 2) != 0 then l1 else 0) ^^^
    (if (m &&& 4) != 0 then l2 else 0) ^^^
    (if (m &&& 8) != 0 then l3 else 0)
  let mkB (m : ℕ) : ℕ :=
    (if (m &&& 1) != 0 then b0 else 0) ^^^
    (if (m &&& 2) != 0 then b1 else 0) ^^^
    (if (m &&& 4) != 0 then b2 else 0) ^^^
    (if (m &&& 8) != 0 then b3 else 0)
  let mkV (m : ℕ) : Fin 8 → ZMod 2 :=
    (if (m &&& 1) != 0 then v0 else 0) +
    (if (m &&& 2) != 0 then v1 else 0) +
    (if (m &&& 4) != 0 then v2 else 0) +
    (if (m &&& 8) != 0 then v3 else 0)
  have hmkL_lt : ∀ m, mkL m < 8 := fun m ↦
    Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3)
      (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega))
      (by split_ifs <;> omega)
  have hmkB_lt : ∀ m, mkB m < 32 := fun m ↦
    Nat.xor_lt_two_pow (n := 5) (Nat.xor_lt_two_pow (n := 5) (Nat.xor_lt_two_pow (n := 5)
      (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega))
      (by split_ifs <;> omega)
  have hmkV_eq : ∀ m,
      mkV m = split35.symm (natToVec 3 (mkL m), natToVec 5 (mkB m)) := fun m ↦ by
    dsimp only [mkV, mkL, mkB, v0, v1, v2, v3, l0, l1, l2, l3]
    rw [natToVec_xor (Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3)
          (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega))
        (by split_ifs <;> omega),
      natToVec_xor (Nat.xor_lt_two_pow (n := 3) (by split_ifs <;> omega)
          (by split_ifs <;> omega)) (by split_ifs <;> omega),
      natToVec_xor (by split_ifs <;> omega) (by split_ifs <;> omega),
      natToVec_xor (Nat.xor_lt_two_pow (n := 5) (Nat.xor_lt_two_pow (n := 5)
          (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega))
        (by split_ifs <;> omega),
      natToVec_xor (Nat.xor_lt_two_pow (n := 5) (by split_ifs <;> omega)
          (by split_ifs <;> omega)) (by split_ifs <;> omega),
      natToVec_xor (by split_ifs <;> omega) (by split_ifs <;> omega)]
    rw [← ite_natToVec, ← ite_natToVec, ← ite_natToVec, ← ite_natToVec,
      ← ite_natToVec, ← ite_natToVec, ← ite_natToVec, ← ite_natToVec,
      natToVec_vecToNat, natToVec_vecToNat, natToVec_vecToNat, natToVec_vecToNat,
      ite_split35_symm, ite_split35_symm, ite_split35_symm, ite_split35_symm,
      split35_symm_add, split35_symm_add, split35_symm_add]
  have hmkV_mem : ∀ m, mkV m ∈ W := fun m ↦ by
    refine W.add_mem (W.add_mem (W.add_mem ?_ ?_) ?_) ?_ <;>
      split_ifs <;> first | exact W.zero_mem | assumption
  have hmkV_ne : ∀ m, 1 ≤ m → m < 16 → mkV m ≠ 0 := fun m hm1 hm2 h0 ↦ by
    rw [hmkV_eq m, split35_symm_eq_zero_iff] at h0
    have hbw0 := (natToVec_eq_zero_iff (hmkB_lt m)).mp h0.2
    exact hbw_ne m hm1 hm2 hbw0
  have hmkV_split : ∀ m,
      vecToNat (split35 (mkV m)).1 = mkL m ∧ vecToNat (split35 (mkV m)).2 = mkB m := fun m ↦ by
    rw [hmkV_eq m, split35.apply_symm_apply]
    exact ⟨vecToNat_natToVec (hmkL_lt m), vecToNat_natToVec (hmkB_lt m)⟩
  set x := l0 ||| (l1 <<< 3) ||| (l2 <<< 6) ||| (l3 <<< 9)
  have ⟨hx_lt, hxl0, hxl1, hxl2, hxl3⟩ := pack4_slices hl0_lt hl1_lt hl2_lt hl3_lt
  have heq_ps :
      let hd := hyperData alpha
      let b0 := hd.2.2.2.2.2.2.1; let b1 := hd.2.2.2.2.2.2.2.1
      let b2 := hd.2.2.2.2.2.2.2.2 &&& 0xff; let b3 := hd.2.2.2.2.2.2.2.2 >>> 8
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
          hb ^^^ deltaN ^^^
            (if (ux &&& 1) != 0 then dUx &&& 1 else 0) ^^^
            (if (ux &&& 2) != 0 then (dUx >>> 1) &&& 1 else 0) ^^^
            (if (ux &&& 4) != 0 then (dUx >>> 2) &&& 1 else 0) := by
    intro _ _ _ _ _ p hp
    have hp_ok := List.all_eq_true.mp subspace_and_dim12_plus_ok.2.2.2.2.2.2.2.2.2.1 p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp_ok
    obtain ⟨⟨⟨⟨hcv0, hcv16⟩, hcw0⟩, hcw16⟩, hne⟩ := hp_ok
    set cv := p.1; set cw := p.2
    have h4 := four_point_fFast_of_psAff hdelta hAff (hmkV_mem cv) (hmkV_mem cw)
      (hmkV_ne cv hcv0 hcv16) (hmkV_ne cw hcw0 hcw16) (fun heq ↦ by
        apply hne
        have hsp := congrArg (fun z ↦ vecToNat (split35 z).2) heq
        rw [(hmkV_split cv).2, (hmkV_split cw).2] at hsp
        have hxor0 : mkB cv ^^^ mkB cw = 0 := by rw [hsp, Nat.xor_self]
        have hmkB_xor : mkB cv ^^^ mkB cw = mkB (cv ^^^ cw) := by
          dsimp only [mkB]
          have hx1 : ((cv ^^^ cw) &&& 1 != 0) = ((cv &&& 1 != 0) != (cw &&& 1 != 0)) := by
            have : ∀ a b : Fin 16,
                ((a.1 ^^^ b.1) &&& 1 != 0) = ((a.1 &&& 1 != 0) != (b.1 &&& 1 != 0)) := by decide
            exact this ⟨cv, hcv16⟩ ⟨cw, hcw16⟩
          have hx2 : ((cv ^^^ cw) &&& 2 != 0) = ((cv &&& 2 != 0) != (cw &&& 2 != 0)) := by
            have : ∀ a b : Fin 16,
                ((a.1 ^^^ b.1) &&& 2 != 0) = ((a.1 &&& 2 != 0) != (b.1 &&& 2 != 0)) := by decide
            exact this ⟨cv, hcv16⟩ ⟨cw, hcw16⟩
          have hx4 : ((cv ^^^ cw) &&& 4 != 0) = ((cv &&& 4 != 0) != (cw &&& 4 != 0)) := by
            have : ∀ a b : Fin 16,
                ((a.1 ^^^ b.1) &&& 4 != 0) = ((a.1 &&& 4 != 0) != (b.1 &&& 4 != 0)) := by decide
            exact this ⟨cv, hcv16⟩ ⟨cw, hcw16⟩
          have hx8 : ((cv ^^^ cw) &&& 8 != 0) = ((cv &&& 8 != 0) != (cw &&& 8 != 0)) := by
            have : ∀ a b : Fin 16,
                ((a.1 ^^^ b.1) &&& 8 != 0) = ((a.1 &&& 8 != 0) != (b.1 &&& 8 != 0)) := by decide
            exact this ⟨cv, hcv16⟩ ⟨cw, hcw16⟩
          have hbi : ∀ (a b : Bool) (y : ℕ),
              (if a != b then y else 0) = (if a then y else 0) ^^^ (if b then y else 0) :=
            fun a b y ↦ by cases a <;> cases b <;> simp
          rw [hx1, hx2, hx4, hx8, hbi, hbi, hbi, hbi]
          refine Nat.eq_of_testBit_eq fun i ↦ ?_
          simp only [Nat.testBit_xor]
          have hbool : ∀ a b c d e f g h : Bool,
              (a ^^ b ^^ c ^^ d ^^ (e ^^ f ^^ g ^^ h)) =
                ((a ^^ e) ^^ (b ^^ f) ^^ (c ^^ g) ^^ (d ^^ h)) := by decide
          exact hbool _ _ _ _ _ _ _ _
        rw [hmkB_xor] at hxor0
        by_contra hcneq
        have hlt : cv ^^^ cw < 16 := Nat.xor_lt_two_pow (n := 4) hcv16 hcw16
        have hpos : 1 ≤ cv ^^^ cw := Nat.pos_of_ne_zero fun h ↦ hcneq (by
          have := congrArg (· ^^^ cw) h; simpa [Nat.xor_assoc] using this)
        exact hbw_ne (cv ^^^ cw) hpos hlt hxor0)
    rw [(hmkV_split cv).1, (hmkV_split cv).2, (hmkV_split cw).1, (hmkV_split cw).2] at h4
    rw [fFast_four_point_expand] at h4
    set v := mkB cv; set w := mkB cw
    set pU := getPi uw; set pUV := getPi (uw ^^^ v)
    set pUW := getPi (uw ^^^ w); set pUVW := getPi (uw ^^^ v ^^^ w)
    set dV := pUVW ^^^ pUV; set dW := pUVW ^^^ pUW
    set hb := getH uw ^^^ getH (uw ^^^ v) ^^^ getH (uw ^^^ w) ^^^ getH (uw ^^^ v ^^^ w)
    set dUx := pU ^^^ pUV ^^^ pUW ^^^ pUVW
    have hdV_lt : dV < 8 := Nat.xor_lt_two_pow (n := 3) (getPi_lt _) (getPi_lt _)
    have hdW_lt : dW < 8 := Nat.xor_lt_two_pow (n := 3) (getPi_lt _) (getPi_lt _)
    have hdUx_lt : dUx < 8 := Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3)
      (Nat.xor_lt_two_pow (n := 3) (getPi_lt _) (getPi_lt _)) (getPi_lt _)) (getPi_lt _)
    have hdw_sub : ∀ c₁ c₂ : Bool,
        (if c₁ then dV else 0) ^^^ (if c₂ then dW else 0) < 8 := fun c₁ c₂ ↦
      Nat.xor_lt_two_pow (n := 3) (by split_ifs <;> omega) (by split_ifs <;> omega)
    have hpack := parity12_pack4_and hl0_lt hl1_lt hl2_lt hl3_lt
      (hdw_sub (cv &&& 1 != 0) (cw &&& 1 != 0))
      (hdw_sub (cv &&& 2 != 0) (cw &&& 2 != 0))
      (hdw_sub (cv &&& 4 != 0) (cw &&& 4 != 0))
      (hdw_sub (cv &&& 8 != 0) (cw &&& 8 != 0))
    dsimp only at hpack ⊢
    rw [hpack]
    have hdot_v : dot3 (mkL cv) dV =
        (if (cv &&& 1) != 0 then dot3 l0 dV else 0) ^^^
        (if (cv &&& 2) != 0 then dot3 l1 dV else 0) ^^^
        (if (cv &&& 4) != 0 then dot3 l2 dV else 0) ^^^
        (if (cv &&& 8) != 0 then dot3 l3 dV else 0) := by
      dsimp only [mkL]
      rw [dot3_xor_left, dot3_xor_left, dot3_xor_left]
      simp only [ite_dot3_left]
    have hdot_w : dot3 (mkL cw) dW =
        (if (cw &&& 1) != 0 then dot3 l0 dW else 0) ^^^
        (if (cw &&& 2) != 0 then dot3 l1 dW else 0) ^^^
        (if (cw &&& 4) != 0 then dot3 l2 dW else 0) ^^^
        (if (cw &&& 8) != 0 then dot3 l3 dW else 0) := by
      dsimp only [mkL]
      rw [dot3_xor_left, dot3_xor_left, dot3_xor_left]
      simp only [ite_dot3_left]
    have hdux_eq := dot3_eq_sum_bits hux_lt hdUx_lt
    have hlhs_eq :
        (dot3 l0 ((if (cv &&& 1) != 0 then dV else 0) ^^^ (if (cw &&& 1) != 0 then dW else 0)) ^^^
         dot3 l1 ((if (cv &&& 2) != 0 then dV else 0) ^^^ (if (cw &&& 2) != 0 then dW else 0)) ^^^
         dot3 l2 ((if (cv &&& 4) != 0 then dV else 0) ^^^ (if (cw &&& 4) != 0 then dW else 0)) ^^^
         dot3 l3 ((if (cv &&& 8) != 0 then dV else 0) ^^^ (if (cw &&& 8) != 0 then dW else 0))) =
        dot3 (mkL cv) dV ^^^ dot3 (mkL cw) dW := by
      rw [hdot_v, hdot_w, dot3_xor_right, dot3_xor_right, dot3_xor_right, dot3_xor_right]
      simp only [ite_dot3_right]
      ac_rfl
    change
      (dot3 l0 ((if (cv &&& 1) != 0 then dV else 0) ^^^ (if (cw &&& 1) != 0 then dW else 0)) ^^^
       dot3 l1 ((if (cv &&& 2) != 0 then dV else 0) ^^^ (if (cw &&& 2) != 0 then dW else 0)) ^^^
       dot3 l2 ((if (cv &&& 4) != 0 then dV else 0) ^^^ (if (cw &&& 4) != 0 then dW else 0)) ^^^
       dot3 l3 ((if (cv &&& 8) != 0 then dV else 0) ^^^ (if (cw &&& 8) != 0 then dW else 0))) =
      hb ^^^ deltaN ^^^
        (if (ux &&& 1) != 0 then dUx &&& 1 else 0) ^^^
        (if (ux &&& 2) != 0 then (dUx >>> 1) &&& 1 else 0) ^^^
        (if (ux &&& 4) != 0 then (dUx >>> 2) &&& 1 else 0)
    rw [hlhs_eq]
    have h4' : hb ^^^ dot3 ux dUx ^^^ dot3 (mkL cv) dV ^^^ dot3 (mkL cw) dW = deltaN := h4
    have hhb_lt : hb < 2 := nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two
      (getH_lt_two _) (getH_lt_two _)) (getH_lt_two _)) (getH_lt_two _)
    have hux1 : (if (ux &&& 1) != 0 then dUx &&& 1 else 0) < 2 := by
      split_ifs <;> [exact and_one_lt_two _; omega]
    have hux2 : (if (ux &&& 2) != 0 then (dUx >>> 1) &&& 1 else 0) < 2 := by
      split_ifs <;> [exact and_one_lt_two _; omega]
    have hux4 : (if (ux &&& 4) != 0 then (dUx >>> 2) &&& 1 else 0) < 2 := by
      split_ifs <;> [exact and_one_lt_two _; omega]
    refine zmod2_eq_of_nat_lt_two (nat_xor_lt_two (dot3_lt_two _ _) (dot3_lt_two _ _))
      (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two hhb_lt hdelta)
        hux1) hux2) hux4) ?_
    have hz4 : ((hb ^^^ dot3 ux dUx ^^^ dot3 (mkL cv) dV ^^^ dot3 (mkL cw) dW : ℕ) : ZMod 2) =
        (deltaN : ZMod 2) := congrArg (Nat.cast (R := ZMod 2)) h4'
    have zadd : ∀ a b : ℕ, a < 2 → b < 2 → ((a ^^^ b : ℕ) : ZMod 2) = a + b :=
      fun a b ha hb ↦ zmod2_nat_xor a b ha hb
    rw [zadd _ _ (dot3_lt_two _ _) (dot3_lt_two _ _),
      zadd _ _ (nat_xor_lt_two (nat_xor_lt_two (nat_xor_lt_two hhb_lt hdelta) hux1) hux2) hux4,
      zadd _ _ (nat_xor_lt_two (nat_xor_lt_two hhb_lt hdelta) hux1) hux2,
      zadd _ _ (nat_xor_lt_two hhb_lt hdelta) hux1,
      zadd _ _ hhb_lt hdelta]
    have hzdux : (dot3 ux dUx : ZMod 2) =
        ((if (ux &&& 1) != 0 then dUx &&& 1 else 0 : ℕ) : ZMod 2) +
        ((if (ux &&& 2) != 0 then (dUx >>> 1) &&& 1 else 0 : ℕ) : ZMod 2) +
        ((if (ux &&& 4) != 0 then (dUx >>> 2) &&& 1 else 0 : ℕ) : ZMod 2) := by
      rw [hdux_eq, zadd _ _ (nat_xor_lt_two hux1 hux2) hux4, zadd _ _ hux1 hux2]
    rw [zadd _ _ (nat_xor_lt_two (nat_xor_lt_two hhb_lt (dot3_lt_two _ _)) (dot3_lt_two _ _))
        (dot3_lt_two _ _),
      zadd _ _ (nat_xor_lt_two hhb_lt (dot3_lt_two _ _)) (dot3_lt_two _ _),
      zadd _ _ hhb_lt (dot3_lt_two _ _)] at hz4
    rw [add_assoc ((hb : ZMod 2) + (deltaN : ZMod 2)) _ _,
      add_assoc ((hb : ZMod 2) + (deltaN : ZMod 2)) _ _, ← hzdux]
    have hhbz : (hb : ZMod 2) + (hb : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
    have hdz1 : (dot3 ux dUx : ZMod 2) + (dot3 ux dUx : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
    linear_combination hz4 - hhbz - hdz1
  have hpsat := prepHyper_sat uw alpha ux deltaN x hx_lt hdelta heq_ps
  dsimp only at hpsat
  set res := prepHyper uw alpha
  have hnull_false : res.2.2.2.2.2.2.2.2.2.2.1.any
      (fun nm ↦ parity20 ((res.2.2.2.2.2.2.2.2.2.2.2.2.1 ^^^
        (if deltaN == 1 then 0xfffff else 0) ^^^
        (if (ux &&& 1) != 0 then res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else 0) ^^^
        (if (ux &&& 2) != 0 then res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else 0) ^^^
        (if (ux &&& 4) != 0 then res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else 0)) &&& nm) != 0) =
      false := hpsat.1
  have hx_mem : x ∈ enumSolsFast res.2.2.2.2.2.2.2.2.2.1 res.2.2.2.2.2.2.2.2.2.2.2.1
      (res.2.2.2.2.2.2.2.2.2.2.2.2.1 ^^^ (if deltaN == 1 then 0xfffff else 0) ^^^
        (if (ux &&& 1) != 0 then res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else 0) ^^^
        (if (ux &&& 2) != 0 then res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 else 0) ^^^
        (if (ux &&& 4) != 0 then res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 else 0)) := hpsat.2
  have hres_eq : res.1 = alpha ∧ res.2.1 = j0 ∧ res.2.2.1 = j1 ∧
      res.2.2.2.1 = j2 ∧ res.2.2.2.2.1 = j3 ∧ res.2.2.2.2.2.1 = b0 ∧
      res.2.2.2.2.2.2.1 = b1 ∧ res.2.2.2.2.2.2.2.1 = b2 ∧
      res.2.2.2.2.2.2.2.2.1 = b3 := by
    have hbase : ∀ (ps : List (ℕ × ℕ)) (idx : ℕ) (pivs : List (ℕ × ℕ)) (nulls : List ℕ)
        (rBase m0 m1 m2 : ℕ),
        let r := prepHyper.build uw alpha j0 j1 j2 j3 b0 b1 b2 b3 ps idx pivs nulls rBase m0 m1 m2
        r.1 = alpha ∧ r.2.1 = j0 ∧ r.2.2.1 = j1 ∧ r.2.2.2.1 = j2 ∧ r.2.2.2.2.1 = j3 ∧
          r.2.2.2.2.2.1 = b0 ∧ r.2.2.2.2.2.2.1 = b1 ∧ r.2.2.2.2.2.2.2.1 = b2 ∧
          r.2.2.2.2.2.2.2.2.1 = b3 := by
      intro ps
      induction ps with
      | nil =>
        intro idx pivs nulls rBase m0 m1 m2
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | cons hd rest ih =>
        intro idx pivs nulls rBase m0 m1 m2
        exact ih _ _ _ _ _ _ _
    exact hbase pairsCW 0 [] [] 0 0 0 0
  set cx := vecToNat (split35 c0).1
  set cw := vecToNat (split35 c0).2
  have hcx_lt : cx < 8 := vecToNat_lt _
  have hcw_lt : cw < 32 := vecToNat_lt _
  have hphi_mk : ∀ m, 1 ≤ m → m < 16 →
      fFast (ux ^^^ mkL m) (uw ^^^ mkB m) ^^^ fu ^^^ deltaN =
        dot3 cx (mkL m) ^^^ parity5 (cw &&& mkB m) := fun m hm1 hm16 ↦ by
    have h := phi_eq_dot3_xor_parity5 hdelta hAff (hmkV_mem m) (hmkV_ne m hm1 hm16)
    rwa [(hmkV_split m).1, (hmkV_split m).2] at h
  have hphi0 : fFast (ux ^^^ l0) (uw ^^^ b0) ^^^ fu ^^^ deltaN =
      dot3 cx l0 ^^^ parity5 (cw &&& b0) := by
    simpa [mkL, mkB] using hphi_mk 1 (by omega) (by omega)
  have hphi1 : fFast (ux ^^^ l1) (uw ^^^ b1) ^^^ fu ^^^ deltaN =
      dot3 cx l1 ^^^ parity5 (cw &&& b1) := by
    simpa [mkL, mkB] using hphi_mk 2 (by omega) (by omega)
  have hphi2 : fFast (ux ^^^ l2) (uw ^^^ b2) ^^^ fu ^^^ deltaN =
      dot3 cx l2 ^^^ parity5 (cw &&& b2) := by
    simpa [mkL, mkB] using hphi_mk 4 (by omega) (by omega)
  have hphi3 : fFast (ux ^^^ l3) (uw ^^^ b3) ^^^ fu ^^^ deltaN =
      dot3 cx l3 ^^^ parity5 (cw &&& b3) := by
    simpa [mkL, mkB] using hphi_mk 8 (by omega) (by omega)
  set phi0 := fFast (ux ^^^ l0) (uw ^^^ b0) ^^^ fu ^^^ deltaN
  set phi1 := fFast (ux ^^^ l1) (uw ^^^ b1) ^^^ fu ^^^ deltaN
  set phi2 := fFast (ux ^^^ l2) (uw ^^^ b2) ^^^ fu ^^^ deltaN
  set phi3 := fFast (ux ^^^ l3) (uw ^^^ b3) ^^^ fu ^^^ deltaN
  have hchk15 : chk15 ux uw fu deltaN b0 b1 b2 b3 l0 l1 l2 l3 phi0 phi1 phi2 phi3 = true := by
    rw [chk15_def, allNat_iff]
    intro m0 hm0
    set m := m0 + 1
    have hphi_m := hphi_mk m (by omega) (by omega)
    rw [beq_iff_eq, hphi_m]
    have hdm : dot3 cx (mkL m) =
        (if (m &&& 1) != 0 then dot3 cx l0 else 0) ^^^
        (if (m &&& 2) != 0 then dot3 cx l1 else 0) ^^^
        (if (m &&& 4) != 0 then dot3 cx l2 else 0) ^^^
        (if (m &&& 8) != 0 then dot3 cx l3 else 0) := by
      dsimp only [mkL]; rw [dot3_xor_right, dot3_xor_right, dot3_xor_right]
      simp only [ite_dot3_right]
    have hpm : parity5 (cw &&& mkB m) =
        (if (m &&& 1) != 0 then parity5 (cw &&& b0) else 0) ^^^
        (if (m &&& 2) != 0 then parity5 (cw &&& b1) else 0) ^^^
        (if (m &&& 4) != 0 then parity5 (cw &&& b2) else 0) ^^^
        (if (m &&& 8) != 0 then parity5 (cw &&& b3) else 0) := by
      dsimp only [mkB]
      rw [Nat.and_xor_distrib_left, Nat.and_xor_distrib_left, Nat.and_xor_distrib_left,
        parity5_xor, parity5_xor, parity5_xor]
      simp only [ite_parity5_and]
    have hdistrib : ∀ (c0' c1' c2' c3' : Bool) (d0 d1 d2 d3 p0 p1 p2 p3 : ℕ),
        ((if c0' then d0 ^^^ p0 else 0) ^^^ (if c1' then d1 ^^^ p1 else 0) ^^^
         (if c2' then d2 ^^^ p2 else 0) ^^^ (if c3' then d3 ^^^ p3 else 0)) =
        ((if c0' then d0 else 0) ^^^ (if c1' then d1 else 0) ^^^
         (if c2' then d2 else 0) ^^^ (if c3' then d3 else 0)) ^^^
        ((if c0' then p0 else 0) ^^^ (if c1' then p1 else 0) ^^^
         (if c2' then p2 else 0) ^^^ (if c3' then p3 else 0)) := by
      intro c0' c1' c2' c3' d0 d1 d2 d3 p0 p1 p2 p3
      cases c0' <;> cases c1' <;> cases c2' <;> cases c3' <;> simp <;> ac_rfl
    rw [hphi0, hphi1, hphi2, hphi3, hdistrib, ← hdm, ← hpm]
  let hypers := forNat 31 (fun a0 acc ↦ prepHyper uw (a0 + 1) :: acc) []
  have hhyp_mem : res ∈ hypers := by
    refine forNat_mem_of_step 31 (fun a0 acc ↦ prepHyper uw (a0 + 1) :: acc)
      (fun k acc _ x hx ↦ List.mem_cons_of_mem _ hx) (alpha - 1) (by omega) res (fun acc ↦ ?_) []
    rw [hα_eq]; exact List.mem_cons_self
  let dMask := if deltaN == 1 then 0xfffff else 0
  let stepInner (b0_ b1_ b2_ b3_ alpha_ j0_ j1_ j2_ j3_ : ℕ)
      (acc2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (xm : ℕ) :=
    let l0 := xm &&& 7; let l1 := (xm >>> 3) &&& 7
    let l2 := (xm >>> 6) &&& 7; let l3 := (xm >>> 9) &&& 7
    let phi0 := fFast (ux ^^^ l0) (uw ^^^ b0_) ^^^ fu ^^^ deltaN
    let phi1 := fFast (ux ^^^ l1) (uw ^^^ b1_) ^^^ fu ^^^ deltaN
    let phi2 := fFast (ux ^^^ l2) (uw ^^^ b2_) ^^^ fu ^^^ deltaN
    let phi3 := fFast (ux ^^^ l3) (uw ^^^ b3_) ^^^ fu ^^^ deltaN
    if chk15 ux uw fu deltaN b0_ b1_ b2_ b3_ l0 l1 l2 l3 phi0 phi1 phi2 phi3 then
      (alpha_, j0_, j1_, j2_, j3_, l0, l1, l2, l3, phi0, phi1, phi2, phi3) :: acc2
    else acc2
  have hinner_mono : ∀ b0_ b1_ b2_ b3_ alpha_ j0_ j1_ j2_ j3_ acc2 xm t,
      t ∈ acc2 → t ∈ stepInner b0_ b1_ b2_ b3_ alpha_ j0_ j1_ j2_ j3_ acc2 xm := by
    intro b0_ b1_ b2_ b3_ alpha_ j0_ j1_ j2_ j3_ acc2 xm t ht
    dsimp only [stepInner]; split_ifs
    · exact List.mem_cons_of_mem _ ht
    · exact ht
  have hcand_mem : (alpha, j0, j1, j2, j3, l0, l1, l2, l3, phi0, phi1, phi2, phi3) ∈
      hypers.foldl (fun acc (alpha, j0, j1, j2, j3, b0, b1, b2, b3, rrefMasks,
          nulls, kerVecs, rBase, m0, m1, m2) ↦
        let rVec := rBase ^^^ dMask ^^^
          (if (ux &&& 1) != 0 then m0 else 0) ^^^
          (if (ux &&& 2) != 0 then m1 else 0) ^^^
          (if (ux &&& 4) != 0 then m2 else 0)
        if nulls.any (fun nm ↦ parity20 (rVec &&& nm) != 0) then acc
        else (enumSolsFast rrefMasks kerVecs rVec).foldl
          (stepInner b0 b1 b2 b3 alpha j0 j1 j2 j3) acc) [] := by
    refine foldl_mem_of_step _ hypers (fun acc h t ht ↦ ?_) res hhyp_mem _ (fun acc ↦ ?_) []
    · rcases h with ⟨a, j0_, j1_, j2_, j3_, b0_, b1_, b2_, b3_, rm, ns, kv, rb, m0_, m1_, m2_⟩
      dsimp only
      by_cases hns : ns.any (fun nm ↦ parity20 ((rb ^^^ dMask ^^^
          (if (ux &&& 1) != 0 then m0_ else 0) ^^^
          (if (ux &&& 2) != 0 then m1_ else 0) ^^^
          (if (ux &&& 4) != 0 then m2_ else 0)) &&& nm) != 0) = true
      · simp only [hns, ↓reduceIte]; exact ht
      · simp only [hns, Bool.false_eq_true, ↓reduceIte]
        exact foldl_mono_mem _ _ (hinner_mono _ _ _ _ _ _ _ _ _) _ t ht
    · obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hres_eq
      dsimp only [dMask]
      rw [hnull_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine foldl_mem_of_step _ _ (hinner_mono _ _ _ _ _ _ _ _ _) x hx_mem _ (fun acc2 ↦ ?_) acc
      dsimp only [stepInner]
      rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, hxl0, hxl1, hxl2, hxl3]
      have hchk' := hchk15
      dsimp only [phi0, phi1, phi2, phi3] at hchk'
      simp only [hchk', ↓reduceIte]
      exact List.mem_cons_self
  have hcand_bit :
      (candCMask (vecToNat u) fu alpha j0 j1 j2 j3 l0 l1 l2 l3 phi0 phi1 phi2 phi3).testBit
        (vecToNat c0) = true := by
    set c0N := vecToNat c0
    have hc0N_eq : c0N = cx ||| (cw <<< 3) := by
      dsimp only [c0N, cx, cw]
      conv_lhs => rw [← split35.symm_apply_apply c0, vecToNat_split35_symm]
    have hcw_rel := allNat_iff.mp hcw_ok cw hcw_lt
    simp only [Bool.or_eq_true, beq_iff_eq] at hcw_rel
    refine forNat_testBit_of_step 8 _ c0N (fun k acc _ hacc ↦ ?_) cx hcx_lt (fun acc ↦ ?_) 0
    · dsimp only
      split_ifs <;> simp only [testBit_lor_shiftLeft_one, hacc, Bool.true_or]
    · dsimp only
      have hxor_cancel : ∀ a b : ℕ, (a ^^^ b) ^^^ b = a := fun a b ↦ by
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hq0 : phi0 ^^^ dot3 cx l0 = parity5 (cw &&& b0) := by
        rw [hphi0, Nat.xor_comm (dot3 cx l0)]; exact hxor_cancel _ _
      have hq1 : phi1 ^^^ dot3 cx l1 = parity5 (cw &&& b1) := by
        rw [hphi1, Nat.xor_comm (dot3 cx l1)]; exact hxor_cancel _ _
      have hq2 : phi2 ^^^ dot3 cx l2 = parity5 (cw &&& b2) := by
        rw [hphi2, Nat.xor_comm (dot3 cx l2)]; exact hxor_cancel _ _
      have hq3 : phi3 ^^^ dot3 cx l3 = parity5 (cw &&& b3) := by
        rw [hphi3, Nat.xor_comm (dot3 cx l3)]; exact hxor_cancel _ _
      rw [hq0, hq1, hq2, hq3]
      have hcond : ((whNegMaskVal >>> c0N) &&& 1 == fu ^^^ parity8 (c0N &&& vecToNat u)) =
          true := beq_iff_eq.mpr hwh
      rcases hcw_rel with hcw0 | hcw1
      · have hc_eq : cx |||
            ((((parity5 (cw &&& b0) <<< j0) ||| (parity5 (cw &&& b1) <<< j1) |||
              (parity5 (cw &&& b2) <<< j2) ||| (parity5 (cw &&& b3) <<< j3))) <<< 3) = c0N := by
          rw [← hcw0, ← hc0N_eq]
        rw [hc_eq]; simp only [hcond, ↓reduceIte]
        split_ifs <;> rw [testBit_lor_shiftLeft_one] <;> simp
      · have hc_eq : cx |||
            ((((parity5 (cw &&& b0) <<< j0) ||| (parity5 (cw &&& b1) <<< j1) |||
              (parity5 (cw &&& b2) <<< j2) ||| (parity5 (cw &&& b3) <<< j3)) ^^^ alpha) <<< 3) =
            c0N := by
          rw [← hcw1, ← hc0N_eq]
        rw [hc_eq]; simp only [hcond, ↓reduceIte]
        split_ifs <;> rw [testBit_lor_shiftLeft_one] <;> simp
  refine ⟨alpha, j0, j1, j2, j3, b0, l0, l1, l2, l3, phi0, phi1, phi2, phi3,
    halpha0, halpha32, hb0_ne, rfl, ?_, hcand_mem, hcand_bit⟩
  simpa only [l0, natToVec_vecToNat, hb0_lt] using hv0

end DimZeroShared

end Papers.arxiv_2310_10162
