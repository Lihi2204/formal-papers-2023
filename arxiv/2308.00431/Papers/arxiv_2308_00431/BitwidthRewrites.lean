module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Coward, Emiliano Morini, Bryan Tan,
   Theo Drane, George Constantinides, "Datapath Verification via Word-Level E-Graph Rewriting",
   arXiv:2308.00431, https://arxiv.org/abs/2308.00431. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00431.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Bitwidth-Dependent Datapath Rewrites (`arXiv:2308.00431`)

This module formalizes Section 3.2 (`main.tex:348-373`, Table 1) and the parameterized
necessary-and-sufficient rewrite condition framework (`l(p) ≅ r(p) ↔ φ(p)`, `main.tex:368`).

## Main definitions

- `Papers.arxiv_2308_00431.IsSoundAndCompleteRewrite`: exact biconditional soundness and
  completeness `∀ p, EquivOn P (l p) (r p) ↔ φ p` (`main.tex:368`).
- `Papers.arxiv_2308_00431.unmergeShiftCond`, `Papers.arxiv_2308_00431.maxProdWidth`,
  `Papers.arxiv_2308_00431.multLeftShiftUnsignedCond`,
  `Papers.arxiv_2308_00431.shiftToMultCond`, `Papers.arxiv_2308_00431.multToAddCond`:
  exact necessary and sufficient bitwidth/signage conditions for all four rewrites of Table 1
  (`main.tex:353-366`).

## Main results

- `Papers.arxiv_2308_00431.unmergeShift_iff`: exact necessary-and-sufficient bitwidth
  characterization for **Unmerge Shift** `a ≪ (b + c) → (a ≪ b) ≪ c` (both unsigned and signed,
  Table 1 row 1, `main.tex:359`).
- `Papers.arxiv_2308_00431.multLeftShift_unsigned_iff`,
  `Papers.arxiv_2308_00431.leftShiftMult_unsigned_iff`: exact necessary-and-sufficient bitwidth
  characterization for **Mult Left Shift** `a × (b ≪ c) → (a × b) ≪ c` and symmetric
  **Left-Shift Mult** (Table 1 row 2, `main.tex:360, 495-496`).
- `Papers.arxiv_2308_00431.shiftToMult_iff`: exact necessary-and-sufficient bitwidth/signage
  characterization for **Shift to Mult** `a ≪ const → a × 2^const` (Table 1 row 3,
  `main.tex:361`).
- `Papers.arxiv_2308_00431.multToAdd_iff`: exact necessary-and-sufficient bitwidth/signage
  characterization for **Mult to Add** `a × 2 → a + a` (Table 1 row 4, `main.tex:362`).
- `Papers.arxiv_2308_00431.unmergeShift_isSoundAndComplete`,
  `Papers.arxiv_2308_00431.multLeftShift_isSoundAndComplete`: `RTLExpr`-level
  `IsSoundAndCompleteRewrite` instances (`main.tex:368`).
-/

public section

namespace Papers.arxiv_2308_00431

section ParameterizedRewriteFramework

/-- A parameterized rewrite rule `l(p) → r(p)` with guard `φ(p)` is sound and complete under
input constraints `P` if `l(p) ≅ r(p) ↔ φ(p)` for every parameter vector `p` (`main.tex:368`).
Sufficiency (`φ p → l p ≅ r p`) guarantees validity; necessity (`l p ≅ r p → φ p`) guarantees
no rewriting opportunities are missed. -/
def IsSoundAndCompleteRewrite {Var : Type*} {widthOf : Var → ℕ}
    (P : RTLEnv widthOf → Prop) {Param : Type*}
    (lhs rhs : Param → RTLExpr widthOf) (φ : Param → Prop) : Prop :=
  ∀ p : Param, EquivOn P (lhs p) (rhs p) ↔ φ p

/-- Characterization of `IsSoundAndCompleteRewrite`. -/
theorem isSoundAndCompleteRewrite_iff {Var : Type*} {widthOf : Var → ℕ}
    {P : RTLEnv widthOf → Prop} {Param : Type*}
    {lhs rhs : Param → RTLExpr widthOf} {φ : Param → Prop} :
    IsSoundAndCompleteRewrite P lhs rhs φ ↔
      ∀ p : Param, EquivOn P (lhs p) (rhs p) ↔ φ p :=
  Iff.rfl

/-- Sufficiency direction of a sound-and-complete rewrite: `φ p → l p ≅ r p` (`main.tex:368`). -/
theorem IsSoundAndCompleteRewrite.sound {Var : Type*} {widthOf : Var → ℕ}
    {P : RTLEnv widthOf → Prop} {Param : Type*}
    {lhs rhs : Param → RTLExpr widthOf} {φ : Param → Prop}
    (h : IsSoundAndCompleteRewrite P lhs rhs φ) {p : Param} (hφ : φ p) :
    EquivOn P (lhs p) (rhs p) :=
  (h p).mpr hφ

/-- Necessity direction of a sound-and-complete rewrite: `l p ≅ r p → φ p` (`main.tex:368`). -/
theorem IsSoundAndCompleteRewrite.complete {Var : Type*} {widthOf : Var → ℕ}
    {P : RTLEnv widthOf → Prop} {Param : Type*}
    {lhs rhs : Param → RTLExpr widthOf} {φ : Param → Prop}
    (h : IsSoundAndCompleteRewrite P lhs rhs φ) {p : Param} (heq : EquivOn P (lhs p) (rhs p)) :
    φ p :=
  (h p).mp heq

end ParameterizedRewriteFramework

section BitVecHelpers

private theorem toNat_zeroExtend (wOut : ℕ) {wIn : ℕ} (x : BitVec wIn) :
    (BitVec.zeroExtend wOut x).toNat = x.toNat % 2 ^ wOut := by
  simp [BitVec.zeroExtend]

private theorem zeroExtend_zero (wOut wIn : ℕ) :
    BitVec.zeroExtend wOut (0 : BitVec wIn) = 0 := by
  simp [BitVec.zeroExtend]

private theorem signExtend_zero (wOut wIn : ℕ) :
    BitVec.signExtend wOut (0 : BitVec wIn) = 0 := by
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_signExtend]

private theorem extBitVec_zero (s : Signage) (wOut wIn : ℕ) :
    extBitVec s wOut (0 : BitVec wIn) = 0 := by
  cases s with
  | unsigned => exact zeroExtend_zero wOut wIn
  | signed => exact signExtend_zero wOut wIn

private theorem getLsbD_zeroExtend (wOut : ℕ) {wIn : ℕ} (x : BitVec wIn) (i : ℕ) :
    (BitVec.zeroExtend wOut x).getLsbD i = (decide (i < wOut) && x.getLsbD i) := by
  simp [BitVec.zeroExtend]

private theorem neg_one_eq_allOnes (w : ℕ) : (-1 : BitVec w) = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  simp only [BitVec.toNat_neg, BitVec.toNat_allOnes]
  by_cases hw : w = 0
  · subst hw; simp
  · have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow hw
    have hto1 : (1 : BitVec w).toNat = 1 := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
    rw [hto1, Nat.mod_eq_of_lt (by omega)]

private theorem getLsbD_neg_one (w i : ℕ) (hi : i < w) : (-1 : BitVec w).getLsbD i = true := by
  rw [neg_one_eq_allOnes]
  simp [hi]

private theorem signExtend_one_of_width_one (wOut : ℕ) :
    BitVec.signExtend wOut (BitVec.ofNat 1 1) = -1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, getLsbD_neg_one wOut i hi]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0; decide
  · have hlt : ¬(i < 1) := by omega
    simp only [hlt, ↓reduceIte]
    decide

private theorem extBitVec_one_eq_one_or_neg_one (s : Signage) {wIn : ℕ} (hw : 0 < wIn)
    (wOut : ℕ) :
    extBitVec s wOut (BitVec.ofNat wIn 1) = 1 ∨
      extBitVec s wOut (BitVec.ofNat wIn 1) = -1 := by
  cases s with
  | unsigned =>
      left
      apply BitVec.eq_of_toNat_eq
      rw [extBitVec_unsigned, toNat_zeroExtend]
      have h1 : 1 < 2 ^ wIn := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  | signed =>
      by_cases h1 : wIn = 1
      · subst h1
        exact Or.inr (signExtend_one_of_width_one wOut)
      · left
        have h2 : 2 ≤ wIn := by omega
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [extBitVec_signed, BitVec.getLsbD_signExtend]
        simp only [hi, decide_true, Bool.true_and]
        by_cases hi0 : i = 0
        · subst hi0
          simp [hw, hi]
        · have hrhs : (1 : BitVec wOut).getLsbD i = false := by
            have h1eq : (1 : BitVec wOut) = BitVec.ofNat wOut 1 := rfl
            rw [h1eq, BitVec.getLsbD_ofNat]
            have hdiv : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow hi0)
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          rw [hrhs]
          by_cases hiw : i < wIn
          · simp only [hiw, ↓reduceIte, BitVec.getLsbD_ofNat]
            have hdiv : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow hi0)
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          · simp only [hiw, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
            have hsub : wIn - 1 ≠ 0 := by omega
            have hdiv : 1 / 2 ^ (wIn - 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow hsub)
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private theorem unit_mul_cancel_bitVec {w : ℕ} {u x y : BitVec w}
    (hu : u = 1 ∨ u = -1) (h : u * x = u * y) : x = y := by
  rcases hu with rfl | rfl
  · simpa using h
  · exact neg_injective (by simpa using h)

private theorem bitVec_shl_eq_mul_pow {w : ℕ} (x : BitVec w) (k : ℕ) :
    x <<< k = x * BitVec.ofNat w (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_mod_mod]

private theorem two_pow_mod_two_pow_eq_zero {a b : ℕ} (h : b ≤ a) :
    2 ^ a % 2 ^ b = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, Nat.mul_mod_right]

private theorem getLsbD_extBitVec (s : Signage) (wOut : ℕ) {wIn : ℕ} (a : BitVec wIn)
    {i : ℕ} (hi : i < wOut) :
    (extBitVec s wOut a).getLsbD i =
      match s with
      | .unsigned => a.getLsbD i
      | .signed => if i < wIn then a.getLsbD i else a.msb := by
  cases s with
  | unsigned =>
      rw [extBitVec_unsigned, getLsbD_zeroExtend]
      simp [hi]
  | signed =>
      rw [extBitVec_signed, BitVec.getLsbD_signExtend]
      simp [hi]

end BitVecHelpers

section MultToAdd

/-- Exact necessary and sufficient bitwidth/signage condition for **Mult to Add**
(`a × 2 → a + a`, Table 1 row 4, `main.tex:362`) when the literal `2` has width `w2` and signage
`s2`. -/
@[expose] def multToAddCond (wA w2 wOut : ℕ) (s2 : Signage) : Prop :=
  match s2 with
  | .unsigned => wA = 0 ∨ wOut ≤ 1 ∨ 2 ≤ w2
  | .signed => wA = 0 ∨ wOut ≤ 1 ∨ 3 ≤ w2 ∨ (w2 = 2 ∧ wOut ≤ 2)

/-- Computable decidability of the **Mult to Add** bitwidth/signage guard. -/
instance instDecidableMultToAddCond (wA w2 wOut : ℕ) (s2 : Signage) :
    Decidable (multToAddCond wA w2 wOut s2) := by
  cases s2 <;> unfold multToAddCond <;> infer_instance

/-- Unconditional **Mult to Add** (`a × 2 = a + a`) when the constant `2` is represented at the
output width `wOut` (`main.tex:362`). -/
theorem multToAdd_sameWidth (sA : Signage) (wA wOut : ℕ) (a : BitVec wA) :
    extBitVec sA wOut a * BitVec.ofNat wOut 2 = extBitVec sA wOut a + extBitVec sA wOut a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mul_mod_mod]
  congr 1
  omega

/-- **Table 1 Row 4 — Mult to Add (`a × 2 → a + a`, `main.tex:362, 368`)**:
exact necessary and sufficient bitwidth/signage characterization across all
`(wA, sA, w2, s2, wOut)`. -/
theorem multToAdd_iff (sA s2 : Signage) (wA w2 wOut : ℕ) :
    (∀ a : BitVec wA,
      extBitVec sA wOut a * extBitVec s2 wOut (BitVec.ofNat w2 2) =
        extBitVec sA wOut a + extBitVec sA wOut a) ↔
      multToAddCond wA w2 wOut s2 := by
  have hrhs : ∀ a : BitVec wA,
      extBitVec sA wOut a + extBitVec sA wOut a =
        extBitVec sA wOut a * BitVec.ofNat wOut 2 :=
    fun a ↦ (multToAdd_sameWidth sA wA wOut a).symm
  constructor
  · intro hall
    by_cases hA : wA = 0
    · cases s2 <;> exact Or.inl hA
    by_cases hO : wOut ≤ 1
    · cases s2 <;> exact Or.inr (Or.inl hO)
    have hApos : 0 < wA := Nat.pos_of_ne_zero hA
    have hO2 : 2 ≤ wOut := by omega
    have hinst := hall (BitVec.ofNat wA 1)
    rw [hrhs] at hinst
    have hceq : extBitVec s2 wOut (BitVec.ofNat w2 2) = BitVec.ofNat wOut 2 :=
      unit_mul_cancel_bitVec (extBitVec_one_eq_one_or_neg_one sA hApos wOut) hinst
    have h2ltO : 2 < 2 ^ wOut := by
      calc
        2 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ wOut := Nat.pow_le_pow_right (by norm_num) hO2
    cases s2 with
    | unsigned =>
        right; right
        by_contra hlt
        have hw2 : w2 ≤ 1 := by omega
        have hzero : BitVec.ofNat w2 2 = 0 := by
          apply BitVec.eq_of_toNat_eq
          interval_cases w2 <;> decide
        rw [hzero, extBitVec_zero] at hceq
        have htoNat := congrArg BitVec.toNat hceq
        change 0 = (BitVec.ofNat wOut 2).toNat at htoNat
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2ltO] at htoNat
        omega
    | signed =>
        by_cases h3 : 3 ≤ w2
        · exact Or.inr (Or.inr (Or.inl h3))
        · by_cases h2 : w2 = 2
          · subst h2
            right; right; right
            refine ⟨rfl, ?_⟩
            by_contra hO3
            have h2lt : 2 < wOut := by omega
            have hb2 := congrArg (fun x ↦ x.getLsbD 2) hceq
            rw [extBitVec_signed, BitVec.getLsbD_signExtend] at hb2
            simp only [h2lt, decide_true, Bool.true_and, lt_irrefl, ↓reduceIte,
              BitVec.getLsbD_ofNat] at hb2
            have hmsb : (BitVec.ofNat 2 2).msb = true := by decide
            have htb : (2 : ℕ).testBit 2 = false := by decide
            rw [hmsb, htb] at hb2
            exact Bool.noConfusion hb2
          · exfalso
            have hw2 : w2 ≤ 1 := by omega
            have hzero : BitVec.ofNat w2 2 = 0 := by
              apply BitVec.eq_of_toNat_eq
              interval_cases w2 <;> decide
            rw [hzero, extBitVec_zero] at hceq
            have htoNat := congrArg BitVec.toNat hceq
            change 0 = (BitVec.ofNat wOut 2).toNat at htoNat
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2ltO] at htoNat
            omega
  · intro hcond a
    rw [hrhs]
    cases s2 with
    | unsigned =>
        rcases hcond with rfl | hO | hw2
        · have ha : a = 0 := Subsingleton.elim a 0
          rw [ha, extBitVec_zero]
          simp
        · congr 1
          apply BitVec.eq_of_toNat_eq
          rw [extBitVec_unsigned, toNat_zeroExtend]
          simp only [BitVec.toNat_ofNat]
          interval_cases wOut
          · simp
          · simp only [pow_one]
            rcases Nat.eq_zero_or_pos w2 with rfl | hw2pos
            · simp
            · rw [Nat.mod_mod_of_dvd 2 (dvd_pow_self 2 (Nat.ne_of_gt hw2pos))]
        · congr 1
          apply BitVec.eq_of_toNat_eq
          rw [extBitVec_unsigned, toNat_zeroExtend]
          have hlt : 2 < 2 ^ w2 := by
            calc
              2 < 2 ^ 2 := by norm_num
              _ ≤ 2 ^ w2 := Nat.pow_le_pow_right (by norm_num) hw2
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    | signed =>
        rcases hcond with rfl | hO | h3 | ⟨rfl, hO2⟩
        · have ha : a = 0 := Subsingleton.elim a 0
          rw [ha, extBitVec_zero]
          simp
        · congr 1
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          rw [extBitVec_signed, BitVec.getLsbD_signExtend]
          simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
          rcases Nat.eq_zero_or_pos w2 with rfl | hw2pos
          · decide
          · simp [hw2pos]
        · congr 1
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [extBitVec_signed, BitVec.getLsbD_signExtend]
          simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
          by_cases hiw : i < w2
          · simp [hiw]
          · have hlt1 : 2 < 2 ^ (w2 - 1) := by
              calc
                2 < 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (w2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hlt2 : 2 < 2 ^ i := by
              calc
                2 < 2 ^ 2 := by norm_num
                _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
            simp only [hiw, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
            have h1 : 2 / 2 ^ (w2 - 1) = 0 := Nat.div_eq_of_lt hlt1
            have h2 : 2 / 2 ^ i = 0 := Nat.div_eq_of_lt hlt2
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h1, h2]
        · congr 1
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          have hi2 : i < 2 := by omega
          rw [extBitVec_signed, BitVec.getLsbD_signExtend]
          simp only [hi, hi2, decide_true, Bool.true_and, ↓reduceIte, BitVec.getLsbD_ofNat]

end MultToAdd

section ShiftToMult

/-- Exact necessary and sufficient bitwidth/signage condition for **Shift to Mult**
(`a ≪ k → a × 2^k`, Table 1 row 3, `main.tex:361`) when the constant `2^k` has width `wC` and
signage `sC`. -/
@[expose] def shiftToMultCond (wA k wC wOut : ℕ) (sC : Signage) : Prop :=
  match sC with
  | .unsigned => wA = 0 ∨ wOut ≤ k ∨ k < wC
  | .signed => wA = 0 ∨ wOut ≤ k ∨ k + 1 < wC ∨ (wC = k + 1 ∧ wOut = k + 1)

/-- Computable decidability of the **Shift to Mult** bitwidth/signage guard. -/
instance instDecidableShiftToMultCond (wA k wC wOut : ℕ) (sC : Signage) :
    Decidable (shiftToMultCond wA k wC wOut sC) := by
  cases sC <;> unfold shiftToMultCond <;> infer_instance

/-- Unconditional **Shift to Mult** (`a ≪ k = a × 2^k`) when `2^k` is represented at the output
width `wOut` (`main.tex:361`). -/
theorem shiftToMult_sameWidth (sA : Signage) (wA k wOut : ℕ) (a : BitVec wA) :
    extBitVec sA wOut a <<< k = extBitVec sA wOut a * BitVec.ofNat wOut (2 ^ k) :=
  bitVec_shl_eq_mul_pow (extBitVec sA wOut a) k

/-- **Table 1 Row 3 — Shift to Mult (`a ≪ const → a × 2^const`, `main.tex:361, 368`)**:
exact necessary and sufficient bitwidth/signage characterization across all
`(wA, sA, k, wC, sC, wOut)`. -/
theorem shiftToMult_iff (sA sC : Signage) (wA k wC wOut : ℕ) :
    (∀ a : BitVec wA,
      extBitVec sA wOut a <<< k =
        extBitVec sA wOut a * extBitVec sC wOut (BitVec.ofNat wC (2 ^ k))) ↔
      shiftToMultCond wA k wC wOut sC := by
  have hlhs : ∀ a : BitVec wA,
      extBitVec sA wOut a <<< k = extBitVec sA wOut a * BitVec.ofNat wOut (2 ^ k) :=
    shiftToMult_sameWidth sA wA k wOut
  constructor
  · intro hall
    by_cases hA : wA = 0
    · cases sC <;> exact Or.inl hA
    by_cases hO : wOut ≤ k
    · cases sC <;> exact Or.inr (Or.inl hO)
    have hApos : 0 < wA := Nat.pos_of_ne_zero hA
    have hklt : k < wOut := by omega
    have hinst := hall (BitVec.ofNat wA 1)
    rw [hlhs] at hinst
    have hceq : BitVec.ofNat wOut (2 ^ k) = extBitVec sC wOut (BitVec.ofNat wC (2 ^ k)) :=
      unit_mul_cancel_bitVec (extBitVec_one_eq_one_or_neg_one sA hApos wOut) hinst
    have hltO : 2 ^ k < 2 ^ wOut := Nat.pow_lt_pow_right (by norm_num) hklt
    cases sC with
    | unsigned =>
        right; right
        by_contra hle
        have hwC : wC ≤ k := by omega
        have hzero : BitVec.ofNat wC (2 ^ k) = 0 := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofNat, two_pow_mod_two_pow_eq_zero hwC]
        rw [hzero, extBitVec_zero] at hceq
        have htoNat := congrArg BitVec.toNat hceq
        change (BitVec.ofNat wOut (2 ^ k)).toNat = 0 at htoNat
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltO] at htoNat
        exact pow_ne_zero k (by norm_num) htoNat
    | signed =>
        by_cases hgt : k + 1 < wC
        · exact Or.inr (Or.inr (Or.inl hgt))
        · by_cases heq : wC = k + 1
          · subst heq
            right; right; right
            refine ⟨rfl, ?_⟩
            by_contra hne
            have hgtO : k + 1 < wOut := by omega
            have hb := congrArg (fun x ↦ x.getLsbD (k + 1)) hceq
            rw [extBitVec_signed, BitVec.getLsbD_signExtend] at hb
            simp only [hgtO, decide_true, Bool.true_and, BitVec.getLsbD_ofNat, lt_irrefl,
              ↓reduceIte, BitVec.msb_eq_getLsbD_last] at hb
            have h1 : (2 ^ k).testBit (k + 1) = false := by
              rw [Nat.testBit_two_pow]; simp
            have h2 : (2 ^ k).testBit k = true := by
              rw [Nat.testBit_two_pow]; simp
            simp [h1, h2] at hb
          · exfalso
            have hwC : wC ≤ k := by omega
            have hzero : BitVec.ofNat wC (2 ^ k) = 0 := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_ofNat, two_pow_mod_two_pow_eq_zero hwC]
            rw [hzero, extBitVec_zero] at hceq
            have htoNat := congrArg BitVec.toNat hceq
            change (BitVec.ofNat wOut (2 ^ k)).toNat = 0 at htoNat
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltO] at htoNat
            exact pow_ne_zero k (by norm_num) htoNat
  · intro hcond a
    rw [hlhs]
    cases sC with
    | unsigned =>
        rcases hcond with rfl | hO | hkC
        · have ha : a = 0 := Subsingleton.elim a 0
          rw [ha, extBitVec_zero]
          simp
        · congr 1
          apply BitVec.eq_of_toNat_eq
          rw [extBitVec_unsigned, toNat_zeroExtend]
          simp only [BitVec.toNat_ofNat]
          rw [two_pow_mod_two_pow_eq_zero hO]
          by_cases hC : wC ≤ k
          · rw [two_pow_mod_two_pow_eq_zero hC]
            simp
          · have hlt : 2 ^ k < 2 ^ wC := Nat.pow_lt_pow_right (by norm_num) (by omega)
            rw [Nat.mod_eq_of_lt hlt, two_pow_mod_two_pow_eq_zero hO]
        · congr 1
          apply BitVec.eq_of_toNat_eq
          rw [extBitVec_unsigned, toNat_zeroExtend]
          have hlt : 2 ^ k < 2 ^ wC := Nat.pow_lt_pow_right (by norm_num) hkC
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    | signed =>
        rcases hcond with rfl | hO | hkC | ⟨rfl, rfl⟩
        · have ha : a = 0 := Subsingleton.elim a 0
          rw [ha, extBitVec_zero]
          simp
        · congr 1
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          have hik : i < k := by omega
          rw [extBitVec_signed, BitVec.getLsbD_signExtend]
          simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
          have hki : k ≠ i := Nat.ne_of_gt hik
          by_cases hiw : i < wC
          · simp [hiw, hki]
          · simp only [hiw, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat,
              Nat.testBit_two_pow]
            by_cases hwC0 : wC = 0
            · subst hwC0; simp [hki]
            · have hne : k ≠ wC - 1 := by omega
              simp [hki, hne]
        · congr 1
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [extBitVec_signed, BitVec.getLsbD_signExtend]
          simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
          by_cases hiw : i < wC
          · simp [hiw]
          · simp only [hiw, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat,
              Nat.testBit_two_pow]
            have hne1 : k ≠ i := by omega
            have hne2 : k ≠ wC - 1 := by omega
            simp [hne1, hne2]
        · simp

end ShiftToMult

section UnmergeShift

/-- Exact necessary and sufficient bitwidth condition for **Unmerge Shift**
(`a ≪ (b + c) → (a ≪ b) ≪ c`, Table 1 row 1, `main.tex:359, 494`) for both unsigned and signed
shift target `a`. -/
@[expose] def unmergeShiftCond (wA wB wC wSum wMid wOut : ℕ) : Prop :=
  wA = 0 ∨ wOut = 0 ∨
    ((2 ^ wB - 1) + (2 ^ wC - 1) < 2 ^ wSum ∧ min wOut (wA + (2 ^ wB - 1)) ≤ wMid)

/-- Computable decidability of the **Unmerge Shift** bitwidth guard. -/
instance instDecidableUnmergeShiftCond (wA wB wC wSum wMid wOut : ℕ) :
    Decidable (unmergeShiftCond wA wB wC wSum wMid wOut) := by
  unfold unmergeShiftCond
  infer_instance

private theorem unmergeShift_sum_no_overflow (s : Signage) {wA wB wC wSum wMid wOut : ℕ}
    (hA : 0 < wA) (hO : 0 < wOut)
    (hall : ∀ (a : BitVec wA) (b : BitVec wB) (c : BitVec wC),
      extBitVec s wOut a <<< (BitVec.zeroExtend wSum b + BitVec.zeroExtend wSum c).toNat =
        extBitVec s wOut (extBitVec s wMid a <<< b.toNat) <<< c.toNat) :
    (2 ^ wB - 1) + (2 ^ wC - 1) < 2 ^ wSum := by
  by_contra hge
  push Not at hge
  have hpowPos : 0 < 2 ^ wSum := Nat.two_pow_pos wSum
  let bVal := min (2 ^ wB - 1) (2 ^ wSum)
  let cVal := 2 ^ wSum - bVal
  have hbLt : bVal < 2 ^ wB := by
    have := Nat.two_pow_pos wB
    omega
  have hcLt : cVal < 2 ^ wC := by
    have := Nat.two_pow_pos wC
    omega
  have hsum : bVal + cVal = 2 ^ wSum := by omega
  let a : BitVec wA := BitVec.ofNat wA 1
  let b : BitVec wB := BitVec.ofNat wB bVal
  let c : BitVec wC := BitVec.ofNat wC cVal
  have hinst := hall a b c
  have hbToNat : b.toNat = bVal := by
    simp [b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbLt]
  have hcToNat : c.toNat = cVal := by
    simp [c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt]
  have hshiftZero : (BitVec.zeroExtend wSum b + BitVec.zeroExtend wSum c).toNat = 0 := by
    rw [BitVec.toNat_add, toNat_zeroExtend, toNat_zeroExtend, hbToNat, hcToNat]
    rw [Nat.add_mod_mod, Nat.mod_add_mod, hsum, Nat.mod_self]
  rw [hshiftZero, BitVec.shiftLeft_zero] at hinst
  have hbit0 := congrArg (fun x ↦ x.getLsbD 0) hinst
  have hlhs0 : (extBitVec s wOut a).getLsbD 0 = true := by
    rcases extBitVec_one_eq_one_or_neg_one s hA wOut with hu | hu
    · rw [hu]
      simp [hO]
    · rw [hu]
      exact getLsbD_neg_one wOut 0 hO
  have hrhs0 : (extBitVec s wOut (extBitVec s wMid a <<< b.toNat) <<< c.toNat).getLsbD 0 =
      false := by
    rw [hbToNat, hcToNat]
    by_cases hc0 : cVal = 0
    · have hbPos : 0 < bVal := by omega
      rw [hc0, BitVec.shiftLeft_zero, getLsbD_extBitVec s wOut _ hO]
      cases s with
      | unsigned =>
          rw [BitVec.getLsbD_shiftLeft]
          by_cases hm : 0 < wMid
          · simp [hm, Nat.not_le_of_gt hbPos]
          · simp [hm]
      | signed =>
          by_cases hm : 0 < wMid
          · simp only [hm, ↓reduceIte]
            rw [BitVec.getLsbD_shiftLeft]
            simp [hm, Nat.not_le_of_gt hbPos]
          · have hm0 : wMid = 0 := by omega
            subst hm0
            simp
    · have hcPos : 0 < cVal := Nat.pos_of_ne_zero hc0
      rw [BitVec.getLsbD_shiftLeft]
      simp [hO, Nat.not_le_of_gt hcPos]
  rw [hlhs0, hrhs0] at hbit0
  exact Bool.noConfusion hbit0

private theorem unmergeShift_mid_width_bound (s : Signage) {wA wB wC wSum wMid wOut : ℕ}
    (hA : 0 < wA) (hO : 0 < wOut)
    (hnoOv : (2 ^ wB - 1) + (2 ^ wC - 1) < 2 ^ wSum)
    (hall : ∀ (a : BitVec wA) (b : BitVec wB) (c : BitVec wC),
      extBitVec s wOut a <<< (BitVec.zeroExtend wSum b + BitVec.zeroExtend wSum c).toNat =
        extBitVec s wOut (extBitVec s wMid a <<< b.toNat) <<< c.toNat) :
    min wOut (wA + (2 ^ wB - 1)) ≤ wMid := by
  by_contra hlt
  push Not at hlt
  have hMidLtOut : wMid < wOut := (lt_min_iff.mp hlt).1
  have hMidLtSum : wMid < wA + (2 ^ wB - 1) := (lt_min_iff.mp hlt).2
  have hc0 : ∀ (a : BitVec wA) (b : BitVec wB),
      extBitVec s wOut a <<< b.toNat = extBitVec s wOut (extBitVec s wMid a <<< b.toNat) := by
    intro a b
    have hinst := hall a b 0
    have hblt : b.toNat < 2 ^ wSum := by
      have := b.isLt
      omega
    have hsum : (BitVec.zeroExtend wSum b + BitVec.zeroExtend wSum (0 : BitVec wC)).toNat =
        b.toNat := by
      rw [zeroExtend_zero, add_zero, toNat_zeroExtend, Nat.mod_eq_of_lt hblt]
    rw [hsum] at hinst
    have hc0z : (0 : BitVec wC).toNat = 0 := rfl
    rw [hc0z, BitVec.shiftLeft_zero] at hinst
    exact hinst
  cases s with
  | unsigned =>
      let bVal := min wMid (2 ^ wB - 1)
      let k := wMid - bVal
      have hbLt : bVal < 2 ^ wB := by
        have := Nat.two_pow_pos wB
        omega
      have hkLt : k < wA := by omega
      let a : BitVec wA := BitVec.ofNat wA (2 ^ k)
      let b : BitVec wB := BitVec.ofNat wB bVal
      have hbToNat : b.toNat = bVal := by
        simp [b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbLt]
      have hbit := congrArg (fun x ↦ x.getLsbD wMid) (hc0 a b)
      rw [hbToNat] at hbit
      have hlhs : (extBitVec .unsigned wOut a <<< bVal).getLsbD wMid = true := by
        have hble : bVal ≤ wMid := Nat.min_le_left _ _
        rw [BitVec.getLsbD_shiftLeft]
        simp only [hMidLtOut, decide_true, Bool.true_and, Nat.not_lt_of_ge hble, decide_false,
          Bool.not_false, getLsbD_extBitVec .unsigned wOut a (by omega : wMid - bVal < wOut)]
        change a.getLsbD k = true
        simp [a, BitVec.getLsbD_ofNat, hkLt]
      have hrhs : (extBitVec .unsigned wOut (extBitVec .unsigned wMid a <<< bVal)).getLsbD wMid =
          false := by
        rw [extBitVec_unsigned, getLsbD_zeroExtend]
        simp [hMidLtOut]
      rw [hlhs, hrhs] at hbit
      exact Bool.noConfusion hbit
  | signed =>
      by_cases hm0 : wMid = 0
      · subst hm0
        have hinst := hc0 (BitVec.ofNat wA 1) 0
        have h0 := congrArg (fun x ↦ x.getLsbD 0) hinst
        have hlhs : (extBitVec .signed wOut (BitVec.ofNat wA 1) <<<
            (0 : BitVec wB).toNat).getLsbD 0 = true := by
          change (extBitVec .signed wOut (BitVec.ofNat wA 1) <<< 0).getLsbD 0 = true
          rw [BitVec.shiftLeft_zero]
          rcases extBitVec_one_eq_one_or_neg_one .signed hA wOut with hu | hu
          · rw [hu]; simp [hO]
          · rw [hu]; exact getLsbD_neg_one wOut 0 hO
        have hrhs : (extBitVec .signed wOut
            (extBitVec .signed 0 (BitVec.ofNat wA 1) <<< (0 : BitVec wB).toNat)).getLsbD 0 =
            false := by
          have hz : extBitVec .signed 0 (BitVec.ofNat wA 1) <<< (0 : BitVec wB).toNat = 0 :=
            Subsingleton.elim _ _
          rw [hz, extBitVec_zero]
          simp
        rw [hlhs, hrhs] at h0
        exact Bool.noConfusion h0
      · have hmPos : 0 < wMid := Nat.pos_of_ne_zero hm0
        by_cases hA1 : wA = 1
        · subst hA1
          have hMidLtB : wMid < 2 ^ wB := by omega
          let a : BitVec 1 := BitVec.ofNat 1 1
          let b : BitVec wB := BitVec.ofNat wB wMid
          have hbToNat : b.toNat = wMid := by
            simp [b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMidLtB]
          have hbit := congrArg (fun x ↦ x.getLsbD wMid) (hc0 a b)
          have hnegO : BitVec.signExtend wOut a = -1 := signExtend_one_of_width_one wOut
          have hnegM : BitVec.signExtend wMid a = -1 := signExtend_one_of_width_one wMid
          simp only [hbToNat, extBitVec_signed, hnegO, hnegM] at hbit
          have hlhs : ((-1 : BitVec wOut) <<< wMid).getLsbD wMid = true := by
            rw [BitVec.getLsbD_shiftLeft]
            simp only [hMidLtOut, decide_true, Bool.true_and, lt_irrefl, decide_false,
              Bool.not_false, Nat.sub_self]
            exact getLsbD_neg_one wOut 0 hO
          have hrhs : (BitVec.signExtend wOut ((-1 : BitVec wMid) <<< wMid)).getLsbD wMid =
              false := by
            rw [BitVec.getLsbD_signExtend]
            simp only [hMidLtOut, decide_true, Bool.true_and, lt_irrefl, ↓reduceIte,
              BitVec.msb_eq_getLsbD_last]
            rw [BitVec.getLsbD_shiftLeft]
            have hltm : wMid - 1 < wMid := Nat.sub_lt hmPos Nat.one_pos
            simp [hltm]
          rw [hlhs, hrhs] at hbit
          exact Bool.noConfusion hbit
        · have hA2 : 2 ≤ wA := by omega
          let bVal := min (wMid - 1) (2 ^ wB - 1)
          let k := (wMid - 1) - bVal
          have hbLt : bVal < 2 ^ wB := by
            have := Nat.two_pow_pos wB
            omega
          have hkLtSub : k < wA - 1 := by omega
          have hkLt : k < wA := by omega
          let a : BitVec wA := BitVec.ofNat wA (2 ^ k)
          let b : BitVec wB := BitVec.ofNat wB bVal
          have hbToNat : b.toNat = bVal := by
            simp [b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbLt]
          have hmsb : a.msb = false := by
            rw [BitVec.msb_eq_getLsbD_last]
            simp only [a, BitVec.getLsbD_ofNat, Nat.sub_lt hA Nat.one_pos, decide_true,
              Bool.true_and, Nat.testBit_two_pow]
            have hne : k ≠ wA - 1 := by omega
            simp [hne]
          have hbit := congrArg (fun x ↦ x.getLsbD wMid) (hc0 a b)
          rw [hbToNat] at hbit
          have hlhs : (extBitVec .signed wOut a <<< bVal).getLsbD wMid = false := by
            have hble : bVal ≤ wMid := by omega
            rw [BitVec.getLsbD_shiftLeft]
            simp only [hMidLtOut, decide_true, Bool.true_and, Nat.not_lt_of_ge hble, decide_false,
              Bool.not_false, getLsbD_extBitVec .signed wOut a (by omega : wMid - bVal < wOut)]
            by_cases hltA : wMid - bVal < wA
            · simp only [hltA, ↓reduceIte, a, BitVec.getLsbD_ofNat, decide_true, Bool.true_and,
                Nat.testBit_two_pow]
              have hne : k ≠ wMid - bVal := by omega
              simp [hne]
            · simp [hltA, hmsb]
          have hrhs : (extBitVec .signed wOut (extBitVec .signed wMid a <<< bVal)).getLsbD wMid =
              true := by
            have hble : bVal ≤ wMid - 1 := Nat.min_le_left _ _
            have hsublt : wMid - 1 < wMid := Nat.sub_lt hmPos Nat.one_pos
            rw [extBitVec_signed, BitVec.getLsbD_signExtend]
            simp only [hMidLtOut, decide_true, Bool.true_and, lt_irrefl, ↓reduceIte,
              BitVec.msb_eq_getLsbD_last]
            rw [BitVec.getLsbD_shiftLeft]
            simp only [hsublt, decide_true, Bool.true_and, Nat.not_lt_of_ge hble, decide_false,
              Bool.not_false,
              getLsbD_extBitVec .signed wMid a (by omega : wMid - 1 - bVal < wMid)]
            change (if k < wA then a.getLsbD k else a.msb) = true
            simp [a, hkLt, BitVec.getLsbD_ofNat]
          rw [hlhs, hrhs] at hbit
          exact Bool.noConfusion hbit

/-- **Table 1 Row 1 — Unmerge Shift (`a ≪ (b + c) → (a ≪ b) ≪ c`, `main.tex:359, 368, 494`)**:
exact necessary and sufficient bitwidth characterization for both unsigned and signed `a`. -/
theorem unmergeShift_iff (s : Signage) (wA wB wC wSum wMid wOut : ℕ) :
    (∀ (a : BitVec wA) (b : BitVec wB) (c : BitVec wC),
      extBitVec s wOut a <<< (BitVec.zeroExtend wSum b + BitVec.zeroExtend wSum c).toNat =
        extBitVec s wOut (extBitVec s wMid a <<< b.toNat) <<< c.toNat) ↔
      unmergeShiftCond wA wB wC wSum wMid wOut := by
  constructor
  · intro hall
    by_cases hA : wA = 0
    · exact Or.inl hA
    by_cases hO : wOut = 0
    · exact Or.inr (Or.inl hO)
    have hApos : 0 < wA := Nat.pos_of_ne_zero hA
    have hOpos : 0 < wOut := Nat.pos_of_ne_zero hO
    have hnoOv := unmergeShift_sum_no_overflow s hApos hOpos hall
    have hMid := unmergeShift_mid_width_bound s hApos hOpos hnoOv hall
    exact Or.inr (Or.inr ⟨hnoOv, hMid⟩)
  · intro hcond a b c
    rcases hcond with rfl | rfl | ⟨hnoOv, hMid⟩
    · have ha : a = 0 := Subsingleton.elim a 0
      have hzshl : ∀ (w k : ℕ), (0 : BitVec w) <<< k = 0 := fun w k ↦ by
        apply BitVec.eq_of_toNat_eq
        simp
      rw [ha, extBitVec_zero, extBitVec_zero, hzshl, hzshl, extBitVec_zero, hzshl]
    · exact Subsingleton.elim _ _
    · have hsum : (BitVec.zeroExtend wSum b + BitVec.zeroExtend wSum c).toNat =
          b.toNat + c.toNat := by
        have hb := b.isLt
        have hc := c.isLt
        have hblt : b.toNat < 2 ^ wSum := by omega
        have hclt : c.toNat < 2 ^ wSum := by omega
        have hslt : b.toNat + c.toNat < 2 ^ wSum := by omega
        rw [BitVec.toNat_add, toNat_zeroExtend, toNat_zeroExtend,
          Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt hclt, Nat.mod_eq_of_lt hslt]
      rw [hsum]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      simp only [hi, decide_true, Bool.true_and]
      by_cases hci : i < c.toNat
      · have hbci : i < b.toNat + c.toNat := by omega
        simp [hci, hbci]
      · have hjlt : i - c.toNat < wOut := by omega
        rw [getLsbD_extBitVec s wOut _ hjlt]
        rcases min_le_iff.mp hMid with hOutMid | hSumMid
        · have hjMid : i - c.toNat < wMid := by omega
          cases s with
          | unsigned =>
              rw [BitVec.getLsbD_shiftLeft]
              simp only [hjMid, decide_true, Bool.true_and]
              by_cases hbj : i - c.toNat < b.toNat
              · have hbci : i < b.toNat + c.toNat := by omega
                simp [hci, hbj, hbci]
              · have hbci : ¬(i < b.toNat + c.toNat) := by omega
                have hsub : i - (b.toNat + c.toNat) = i - c.toNat - b.toNat := by omega
                simp only [hci, hbj, hbci, decide_false, Bool.not_false, Bool.true_and, hsub]
                rw [getLsbD_extBitVec .unsigned wOut a (by omega),
                  getLsbD_extBitVec .unsigned wMid a (by omega)]
          | signed =>
              simp only [hjMid, ↓reduceIte]
              rw [BitVec.getLsbD_shiftLeft]
              simp only [hjMid, decide_true, Bool.true_and]
              by_cases hbj : i - c.toNat < b.toNat
              · have hbci : i < b.toNat + c.toNat := by omega
                simp [hci, hbj, hbci]
              · have hbci : ¬(i < b.toNat + c.toNat) := by omega
                have hsub : i - (b.toNat + c.toNat) = i - c.toNat - b.toNat := by omega
                simp only [hci, hbj, hbci, decide_false, Bool.not_false, Bool.true_and, hsub]
                rw [getLsbD_extBitVec .signed wOut a (by omega),
                  getLsbD_extBitVec .signed wMid a (by omega)]
        · have hMidGe : wA + b.toNat ≤ wMid := by
            have := b.isLt
            omega
          cases s with
          | unsigned =>
              rw [BitVec.getLsbD_shiftLeft]
              by_cases hjMid : i - c.toNat < wMid
              · by_cases hbj : i - c.toNat < b.toNat
                · have hbci : i < b.toNat + c.toNat := by omega
                  simp [hci, hbj, hbci, hjMid]
                · have hbci : ¬(i < b.toNat + c.toNat) := by omega
                  have hsub : i - (b.toNat + c.toNat) = i - c.toNat - b.toNat := by omega
                  simp only [hci, hbj, hbci, hjMid, decide_true, decide_false, Bool.not_false,
                    Bool.true_and, hsub]
                  rw [getLsbD_extBitVec .unsigned wOut a (by omega),
                    getLsbD_extBitVec .unsigned wMid a (by omega)]
              · have hbci : ¬(i < b.toNat + c.toNat) := by omega
                have hgeA : wA ≤ i - (b.toNat + c.toNat) := by omega
                simp only [hci, hbci, hjMid, decide_false, Bool.not_false, Bool.true_and,
                  Bool.false_and]
                rw [getLsbD_extBitVec .unsigned wOut a (by omega)]
                exact BitVec.getLsbD_of_ge a _ hgeA
          | signed =>
              by_cases hjMid : i - c.toNat < wMid
              · simp only [hjMid, ↓reduceIte]
                rw [BitVec.getLsbD_shiftLeft]
                simp only [hjMid, decide_true, Bool.true_and]
                by_cases hbj : i - c.toNat < b.toNat
                · have hbci : i < b.toNat + c.toNat := by omega
                  simp [hci, hbj, hbci]
                · have hbci : ¬(i < b.toNat + c.toNat) := by omega
                  have hsub : i - (b.toNat + c.toNat) = i - c.toNat - b.toNat := by omega
                  simp only [hci, hbj, hbci, decide_false, Bool.not_false, Bool.true_and, hsub]
                  rw [getLsbD_extBitVec .signed wOut a (by omega),
                    getLsbD_extBitVec .signed wMid a (by omega)]
              · by_cases hA0 : wA = 0
                · subst hA0
                  have ha : a = 0 := Subsingleton.elim a 0
                  rw [ha, extBitVec_zero, extBitVec_zero]
                  simp [hjMid]
                · have hmPos : 0 < wMid := by omega
                  have hbci : ¬(i < b.toNat + c.toNat) := by omega
                  have hgeA : ¬(i - (b.toNat + c.toNat) < wA) := by omega
                  have hbm : ¬(wMid - 1 < b.toNat) := by omega
                  have hsublt : wMid - 1 < wMid := Nat.sub_lt hmPos Nat.one_pos
                  have hsublt1 : i - (b.toNat + c.toNat) < wOut :=
                    lt_of_le_of_lt (Nat.sub_le i _) hi
                  have hsublt2 : wMid - 1 - b.toNat < wMid :=
                    lt_of_le_of_lt (Nat.sub_le _ _) hsublt
                  simp only [hjMid, ↓reduceIte, hci, hbci, decide_false, Bool.not_false,
                    Bool.true_and, BitVec.msb_eq_getLsbD_last]
                  rw [BitVec.getLsbD_shiftLeft]
                  simp only [hsublt, decide_true, Bool.true_and, hbm, decide_false, Bool.not_false,
                    getLsbD_extBitVec .signed wOut a hsublt1,
                    getLsbD_extBitVec .signed wMid a hsublt2, hgeA, ↓reduceIte]
                  by_cases hltAm : wMid - 1 - b.toNat < wA
                  · have heqLast : wMid - 1 - b.toNat = wA - 1 := by omega
                    rw [heqLast, ← BitVec.msb_eq_getLsbD_last, ite_self]
                  · simp only [hltAm, ↓reduceIte]

end UnmergeShift

section MultLeftShift

/-- Minimal unsigned bitwidth guaranteed to represent every product `a * b` for
`a : BitVec wA` and `b : BitVec wB`. -/
@[expose] def maxProdWidth (wA wB : ℕ) : ℕ :=
  if wA = 0 ∨ wB = 0 then 0
  else if wA = 1 then wB
  else if wB = 1 then wA
  else wA + wB

/-- Every unsigned product `a.toNat * b.toNat` fits strictly below `2 ^ maxProdWidth wA wB`. -/
theorem prod_lt_two_pow_maxProdWidth {wA wB : ℕ} (a : BitVec wA) (b : BitVec wB) :
    a.toNat * b.toNat < 2 ^ maxProdWidth wA wB := by
  by_cases h0 : wA = 0 ∨ wB = 0
  · rcases h0 with rfl | rfl
    · have ha : a.toNat = 0 := by omega
      simp [maxProdWidth, ha]
    · have hb : b.toNat = 0 := by omega
      simp [maxProdWidth, hb]
  · push Not at h0
    rcases h0 with ⟨hA, hB⟩
    by_cases hA1 : wA = 1
    · subst hA1
      have ha : a.toNat ≤ 1 := by have := a.isLt; omega
      simp only [maxProdWidth, hB, or_false, Nat.one_ne_zero, ↓reduceIte]
      calc
        a.toNat * b.toNat ≤ 1 * b.toNat := Nat.mul_le_mul_right _ ha
        _ = b.toNat := one_mul _
        _ < 2 ^ wB := b.isLt
    · by_cases hB1 : wB = 1
      · subst hB1
        have hb : b.toNat ≤ 1 := by have := b.isLt; omega
        simp only [maxProdWidth, hA, false_or, Nat.one_ne_zero, hA1, ↓reduceIte]
        calc
          a.toNat * b.toNat ≤ a.toNat * 1 := Nat.mul_le_mul_left _ hb
          _ = a.toNat := mul_one _
          _ < 2 ^ wA := a.isLt
      · simp only [maxProdWidth, hA, hB, or_self, hA1, hB1, ↓reduceIte]
        rw [pow_add]
        exact Nat.mul_lt_mul'' a.isLt b.isLt

private theorem max_prod_ge_half_two_pow {wA wB : ℕ} (hA : 2 ≤ wA) (hB : 2 ≤ wB) :
    2 ^ (wA + wB - 1) ≤ (2 ^ wA - 1) * (2 ^ wB - 1) := by
  have h4A : 4 ≤ 2 ^ wA := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ wA := Nat.pow_le_pow_right (by norm_num) hA
  have h4B : 4 ≤ 2 ^ wB := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ wB := Nat.pow_le_pow_right (by norm_num) hB
  have hpow : 2 ^ (wA + wB - 1) * 2 = 2 ^ wA * 2 ^ wB := by
    have hge1 : 1 ≤ wA + wB := by omega
    calc
      2 ^ (wA + wB - 1) * 2 = 2 ^ (wA + wB - 1 + 1) := (pow_succ 2 _).symm
      _ = 2 ^ (wA + wB) := by rw [Nat.sub_add_cancel hge1]
      _ = 2 ^ wA * 2 ^ wB := pow_add 2 wA wB
  zify [show 1 ≤ 2 ^ wA by omega, show 1 ≤ 2 ^ wB by omega]
  have : (4 : ℤ) ≤ (2 ^ wA : ℤ) := by exact_mod_cast h4A
  have : (4 : ℤ) ≤ (2 ^ wB : ℤ) := by exact_mod_cast h4B
  have : ((2 ^ (wA + wB - 1) : ℕ) : ℤ) * 2 = (2 ^ wA : ℤ) * (2 ^ wB : ℤ) := by
    exact_mod_cast hpow
  nlinarith

/-- Exact necessary and sufficient bitwidth condition for unsigned **Mult Left Shift**
(`a × (b ≪ c) → (a × b) ≪ c`, Table 1 row 2, `main.tex:360, 368`). -/
@[expose] def multLeftShiftUnsignedCond (wA wB wC w1 w2 wOut : ℕ) : Prop :=
  wA = 0 ∨ wB = 0 ∨ wOut = 0 ∨ (w1 = 0 ∧ w2 = 0) ∨
    (wA = 1 ∧ wC = 0 ∧ min w1 (min wB wOut) = min w2 (min wB wOut)) ∨
    (min wOut (wB + (2 ^ wC - 1)) ≤ w1 ∧ min wOut (maxProdWidth wA wB) ≤ w2)

/-- Computable decidability of the unsigned **Mult Left Shift** bitwidth guard. -/
instance instDecidableMultLeftShiftUnsignedCond (wA wB wC w1 w2 wOut : ℕ) :
    Decidable (multLeftShiftUnsignedCond wA wB wC w1 w2 wOut) := by
  unfold multLeftShiftUnsignedCond
  infer_instance

private theorem multLeftShift_eval_lhs {wA wB wC w1 wOut : ℕ}
    (a : BitVec wA) (b : BitVec wB) (c : BitVec wC) :
    (BitVec.zeroExtend wOut a *
      BitVec.zeroExtend wOut (BitVec.zeroExtend w1 b <<< c.toNat)).toNat =
      (a.toNat * ((b.toNat * 2 ^ c.toNat) % 2 ^ w1)) % 2 ^ wOut := by
  simp only [BitVec.toNat_mul, toNat_zeroExtend, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]

private theorem multLeftShift_eval_rhs {wA wB wC w2 wOut : ℕ}
    (a : BitVec wA) (b : BitVec wB) (c : BitVec wC) :
    (BitVec.zeroExtend wOut (BitVec.zeroExtend w2 a * BitVec.zeroExtend w2 b) <<<
      c.toNat).toNat =
      (((a.toNat * b.toNat) % 2 ^ w2) * 2 ^ c.toNat) % 2 ^ wOut := by
  simp only [BitVec.toNat_shiftLeft, toNat_zeroExtend, BitVec.toNat_mul, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]

private theorem mod_two_pow_mod_two_pow_eq_min {wB wOut : ℕ} (b : BitVec wB) (w : ℕ) :
    (b.toNat % 2 ^ w) % 2 ^ wOut = b.toNat % 2 ^ min w (min wB wOut) := by
  by_cases h1 : w ≤ wOut
  · have hlt : b.toNat % 2 ^ w < 2 ^ wOut :=
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by norm_num) h1)
    rw [Nat.mod_eq_of_lt hlt]
    by_cases h2 : w ≤ wB
    · have hmin : min w (min wB wOut) = w := by omega
      rw [hmin]
    · have hmin : min w (min wB wOut) = wB := by omega
      rw [hmin, Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num)
        (by omega))), Nat.mod_eq_of_lt b.isLt]
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : wOut ≤ w))]
    by_cases h2 : wOut ≤ wB
    · have hmin : min w (min wB wOut) = wOut := by omega
      rw [hmin]
    · have hmin : min w (min wB wOut) = wB := by omega
      rw [hmin, Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num)
        (by omega))), Nat.mod_eq_of_lt b.isLt]

private theorem multLeftShift_unsigned_suff {wA wB wC w1 w2 wOut : ℕ}
    (hcond : multLeftShiftUnsignedCond wA wB wC w1 w2 wOut)
    (a : BitVec wA) (b : BitVec wB) (c : BitVec wC) :
    BitVec.zeroExtend wOut a * BitVec.zeroExtend wOut (BitVec.zeroExtend w1 b <<< c.toNat) =
      BitVec.zeroExtend wOut (BitVec.zeroExtend w2 a * BitVec.zeroExtend w2 b) <<< c.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [multLeftShift_eval_lhs, multLeftShift_eval_rhs]
  rcases hcond with rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hmin⟩ | ⟨hw1, hw2⟩
  · have ha : a.toNat = 0 := by omega
    simp [ha]
  · have hb : b.toNat = 0 := by omega
    simp [hb]
  · simp [Nat.mod_one]
  · simp [Nat.mod_one]
  · have ha : a.toNat = 0 ∨ a.toNat = 1 := by have := a.isLt; omega
    have hc : c.toNat = 0 := by omega
    rw [hc, pow_zero, mul_one, mul_one]
    rcases ha with ha0 | ha1
    · simp [ha0]
    · rw [ha1, one_mul, one_mul, mod_two_pow_mod_two_pow_eq_min b w1,
        mod_two_pow_mod_two_pow_eq_min b w2, hmin]
  · have hlhs : (a.toNat * ((b.toNat * 2 ^ c.toNat) % 2 ^ w1)) % 2 ^ wOut =
        (a.toNat * b.toNat * 2 ^ c.toNat) % 2 ^ wOut := by
      rcases min_le_iff.mp hw1 with hO1 | hS1
      · rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hO1), ← Nat.mul_mod, mul_assoc]
      · have hlt : b.toNat * 2 ^ c.toNat < 2 ^ w1 := by
          have hc := c.isLt
          calc
            b.toNat * 2 ^ c.toNat < 2 ^ wB * 2 ^ c.toNat :=
              Nat.mul_lt_mul_of_pos_right b.isLt (Nat.two_pow_pos _)
            _ = 2 ^ (wB + c.toNat) := (pow_add 2 wB c.toNat).symm
            _ ≤ 2 ^ w1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.mod_eq_of_lt hlt, mul_assoc]
    have hrhs : (((a.toNat * b.toNat) % 2 ^ w2) * 2 ^ c.toNat) % 2 ^ wOut =
        (a.toNat * b.toNat * 2 ^ c.toNat) % 2 ^ wOut := by
      rcases min_le_iff.mp hw2 with hO2 | hP2
      · rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hO2), ← Nat.mul_mod]
      · have hlt : a.toNat * b.toNat < 2 ^ w2 :=
          lt_of_lt_of_le (prod_lt_two_pow_maxProdWidth a b)
            (Nat.pow_le_pow_right (by norm_num) hP2)
        rw [Nat.mod_eq_of_lt hlt]
    rw [hlhs, hrhs]

private theorem multLeftShift_eq_toNat_all {wA wB wC w1 w2 wOut : ℕ}
    (hall : ∀ (a : BitVec wA) (b : BitVec wB) (c : BitVec wC),
      BitVec.zeroExtend wOut a * BitVec.zeroExtend wOut (BitVec.zeroExtend w1 b <<< c.toNat) =
        BitVec.zeroExtend wOut (BitVec.zeroExtend w2 a * BitVec.zeroExtend w2 b) <<< c.toNat)
    {a b c : ℕ} (ha : a < 2 ^ wA) (hb : b < 2 ^ wB) (hc : c < 2 ^ wC) :
    (a * ((b * 2 ^ c) % 2 ^ w1)) % 2 ^ wOut = (((a * b) % 2 ^ w2) * 2 ^ c) % 2 ^ wOut := by
  have h := congrArg BitVec.toNat (hall (BitVec.ofNat wA a) (BitVec.ofNat wB b) (BitVec.ofNat wC c))
  rw [multLeftShift_eval_lhs, multLeftShift_eval_rhs] at h
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] using h

private theorem multLeftShift_min_b_eq {wB w1 w2 wOut : ℕ}
    (hsym : ∀ {b : ℕ}, b < 2 ^ wB → (b % 2 ^ w1) % 2 ^ wOut = (b % 2 ^ w2) % 2 ^ wOut) :
    min w1 (min wB wOut) = min w2 (min wB wOut) := by
  by_contra hne
  wlog hlt : min w1 (min wB wOut) < min w2 (min wB wOut) generalizing w1 w2
  · exact this (fun hb ↦ (hsym hb).symm) (Ne.symm hne) (by omega)
  · let k := min w1 (min wB wOut)
    have hkB : k < wB := by omega
    have hkO : k < wOut := by omega
    have hk2 : k < w2 := by omega
    have hw1 : w1 = k := by omega
    have hb : 2 ^ k < 2 ^ wB := Nat.pow_lt_pow_right (by norm_num) hkB
    have h := hsym hb
    rw [hw1, Nat.mod_self, Nat.zero_mod,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hk2),
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hkO)] at h
    exact pow_ne_zero k (by norm_num) h.symm

/-- **Table 1 Row 2 — Mult Left Shift (`a × (b ≪ c) → (a × b) ≪ c`, `main.tex:360, 368`)**:
exact necessary and sufficient bitwidth characterization across all six bitwidth parameters
`(wA, wB, wC, w1, w2, wOut)`. -/
theorem multLeftShift_unsigned_iff (wA wB wC w1 w2 wOut : ℕ) :
    (∀ (a : BitVec wA) (b : BitVec wB) (c : BitVec wC),
      BitVec.zeroExtend wOut a * BitVec.zeroExtend wOut (BitVec.zeroExtend w1 b <<< c.toNat) =
        BitVec.zeroExtend wOut (BitVec.zeroExtend w2 a * BitVec.zeroExtend w2 b) <<< c.toNat) ↔
      multLeftShiftUnsignedCond wA wB wC w1 w2 wOut := by
  constructor
  · intro hall
    by_cases hA : wA = 0
    · exact Or.inl hA
    by_cases hB : wB = 0
    · exact Or.inr (Or.inl hB)
    by_cases hO : wOut = 0
    · exact Or.inr (Or.inr (Or.inl hO))
    have hApos : 0 < wA := Nat.pos_of_ne_zero hA
    have hBpos : 0 < wB := Nat.pos_of_ne_zero hB
    have hOpos : 0 < wOut := Nat.pos_of_ne_zero hO
    have h1ltA : 1 < 2 ^ wA := Nat.one_lt_two_pow hA
    have h1ltB : 1 < 2 ^ wB := Nat.one_lt_two_pow hB
    have h0ltC : 0 < 2 ^ wC := Nat.two_pow_pos wC
    have hminB : min w1 (min wB wOut) = min w2 (min wB wOut) := by
      refine multLeftShift_min_b_eq fun {b} hb ↦ ?_
      have h := multLeftShift_eq_toNat_all hall h1ltA hb h0ltC
      simpa using h
    by_cases hw10 : w1 = 0
    · have hw20 : w2 = 0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw10, hw20⟩)))
    have hw1Pos : 0 < w1 := Nat.pos_of_ne_zero hw10
    have hw2Pos : 0 < w2 := by omega
    by_cases hdeg : wA = 1 ∧ wC = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdeg.1, hdeg.2, hminB⟩))))
    right; right; right; right; right
    -- Step 1: prove min wB wOut ≤ w1 (hence min wB wOut ≤ w2)
    have hB_le_w1 : min wB wOut ≤ w1 := by
      by_contra hlt
      push Not at hlt
      have hw1B : w1 < wB := (lt_min_iff.mp hlt).1
      have hw1O : w1 < wOut := (lt_min_iff.mp hlt).2
      have hw2eq : w2 = w1 := by omega
      by_cases hA2 : 2 ≤ wA
      · have h2ltA : 2 < 2 ^ wA := by
          calc
            2 < 2 ^ 2 := by norm_num
            _ ≤ 2 ^ wA := Nat.pow_le_pow_right (by norm_num) hA2
        have hblt : 2 ^ (w1 - 1) < 2 ^ wB := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have h := multLeftShift_eq_toNat_all hall h2ltA hblt h0ltC
        rw [pow_zero, mul_one, mul_one, hw2eq] at h
        have hmul : 2 * 2 ^ (w1 - 1) = 2 ^ w1 := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hw1Pos]
        rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega : w1 - 1 < w1)),
          hmul, Nat.mod_self, Nat.zero_mod,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hw1O)] at h
        exact pow_ne_zero w1 (by norm_num) h
      · have hCpos : 0 < wC := by omega
        have h1ltC : 1 < 2 ^ wC := Nat.one_lt_two_pow (Nat.ne_of_gt hCpos)
        have hblt : 2 ^ (w1 - 1) < 2 ^ wB := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have h := multLeftShift_eq_toNat_all hall h1ltA hblt h1ltC
        rw [one_mul, one_mul, pow_one, hw2eq] at h
        have hmul : 2 ^ (w1 - 1) * 2 = 2 ^ w1 := by
          rw [← pow_succ, Nat.sub_add_cancel hw1Pos]
        rw [hmul, Nat.mod_self, Nat.zero_mod,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega : w1 - 1 < w1)),
          hmul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hw1O)] at h
        exact pow_ne_zero w1 (by norm_num) h.symm
    have hB_le_w2 : min wB wOut ≤ w2 := by omega
    -- Step 2: prove min wOut (wB + (2 ^ wC - 1)) ≤ w1
    have hw1_bound : min wOut (wB + (2 ^ wC - 1)) ≤ w1 := by
      by_contra hlt
      push Not at hlt
      have hw1O : w1 < wOut := (lt_min_iff.mp hlt).1
      have hw1S : w1 < wB + (2 ^ wC - 1) := (lt_min_iff.mp hlt).2
      have hBw1 : wB ≤ w1 := by omega
      have hBw2 : wB ≤ w2 := by omega
      let j := wB - 1
      let cVal := w1 - j
      have hjB : j < wB := Nat.sub_lt hBpos Nat.one_pos
      have hcLt : cVal < 2 ^ wC := by omega
      have hjc : j + cVal = w1 := by omega
      have hbLt : 2 ^ j < 2 ^ wB := Nat.pow_lt_pow_right (by norm_num) hjB
      have h := multLeftShift_eq_toNat_all hall h1ltA hbLt hcLt
      rw [one_mul, one_mul, ← pow_add, hjc, Nat.mod_self, Nat.zero_mod,
        Nat.mod_eq_of_lt (lt_of_lt_of_le hbLt (Nat.pow_le_pow_right (by norm_num) hBw2)),
        ← pow_add, hjc, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hw1O)] at h
      exact pow_ne_zero w1 (by norm_num) h.symm
    -- Step 3: prove min wOut (maxProdWidth wA wB) ≤ w2
    have hw2_bound : min wOut (maxProdWidth wA wB) ≤ w2 := by
      by_contra hlt
      push Not at hlt
      have hw2O : w2 < wOut := (lt_min_iff.mp hlt).1
      have hw2P : w2 < maxProdWidth wA wB := (lt_min_iff.mp hlt).2
      by_cases hA1 : wA = 1
      · have hmp : maxProdWidth wA wB = wB := by simp [maxProdWidth, hA1, hB]
        omega
      · by_cases hB1 : wB = 1
        · have hmp : maxProdWidth wA wB = wA := by simp [maxProdWidth, hA, hB1, hA1]
          have hw2A : w2 < wA := by omega
          have haLt : 2 ^ w2 < 2 ^ wA := Nat.pow_lt_pow_right (by norm_num) hw2A
          have h := multLeftShift_eq_toNat_all hall haLt h1ltB h0ltC
          rw [pow_zero, mul_one, mul_one, mul_one,
            Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw10), mul_one, Nat.mod_self, Nat.zero_mod,
            Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hw2O)] at h
          exact pow_ne_zero w2 (by norm_num) h
        · have hA2 : 2 ≤ wA := by omega
          have hB2 : 2 ≤ wB := by omega
          have hmp : maxProdWidth wA wB = wA + wB := by simp [maxProdWidth, hA, hB, hA1, hB1]
          have hBw1 : wB ≤ w1 := by omega
          by_cases htop : w2 = wA + wB - 1
          · have haLt : 2 ^ wA - 1 < 2 ^ wA := Nat.sub_lt (Nat.two_pow_pos wA) Nat.one_pos
            have hbLt : 2 ^ wB - 1 < 2 ^ wB := Nat.sub_lt (Nat.two_pow_pos wB) Nat.one_pos
            have h := multLeftShift_eq_toNat_all hall haLt hbLt h0ltC
            rw [pow_zero, mul_one, mul_one,
              Nat.mod_eq_of_lt (lt_of_lt_of_le hbLt (Nat.pow_le_pow_right (by norm_num) hBw1))] at h
            have hprodGe : 2 ^ w2 ≤ (2 ^ wA - 1) * (2 ^ wB - 1) := by
              rw [htop]
              exact max_prod_ge_half_two_pow hA2 hB2
            have hprodLt : (2 ^ wA - 1) * (2 ^ wB - 1) < 2 ^ wOut := by
              calc
                (2 ^ wA - 1) * (2 ^ wB - 1) < 2 ^ wA * 2 ^ wB := Nat.mul_lt_mul'' haLt hbLt
                _ = 2 ^ (wA + wB) := (pow_add 2 wA wB).symm
                _ ≤ 2 ^ wOut := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hmodLt : ((2 ^ wA - 1) * (2 ^ wB - 1)) % 2 ^ w2 < 2 ^ wOut :=
              lt_trans (Nat.mod_lt _ (Nat.two_pow_pos w2))
                (Nat.pow_lt_pow_right (by norm_num) hw2O)
            rw [Nat.mod_eq_of_lt hprodLt, Nat.mod_eq_of_lt hmodLt] at h
            have : ((2 ^ wA - 1) * (2 ^ wB - 1)) % 2 ^ w2 < 2 ^ w2 :=
              Nat.mod_lt _ (Nat.two_pow_pos w2)
            omega
          · let i := min w2 (wA - 1)
            let j := w2 - i
            have hiA : i < wA := by omega
            have hjB : j < wB := by omega
            have hij : i + j = w2 := by omega
            have haLt : 2 ^ i < 2 ^ wA := Nat.pow_lt_pow_right (by norm_num) hiA
            have hbLt : 2 ^ j < 2 ^ wB := Nat.pow_lt_pow_right (by norm_num) hjB
            have h := multLeftShift_eq_toNat_all hall haLt hbLt h0ltC
            rw [pow_zero, mul_one, mul_one,
              Nat.mod_eq_of_lt (lt_of_lt_of_le hbLt (Nat.pow_le_pow_right (by norm_num) hBw1)),
              ← pow_add, hij, Nat.mod_self, Nat.zero_mod,
              Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hw2O)] at h
            exact pow_ne_zero w2 (by norm_num) h
    exact ⟨hw1_bound, hw2_bound⟩
  · intro hcond a b c
    exact multLeftShift_unsigned_suff hcond a b c

/-- Symmetric **Left-Shift Mult** rewrite (`(a × b) ≪ c → (a ≪ c) × b`, `main.tex:495-496`),
obtained from `multLeftShift_unsigned_iff` by commutativity of multiplication. -/
theorem leftShiftMult_unsigned_iff (wA wB wC w1 w2 wOut : ℕ) :
    (∀ (a : BitVec wA) (b : BitVec wB) (c : BitVec wC),
      BitVec.zeroExtend wOut (BitVec.zeroExtend w2 a * BitVec.zeroExtend w2 b) <<< c.toNat =
        BitVec.zeroExtend wOut (BitVec.zeroExtend w1 a <<< c.toNat) *
          BitVec.zeroExtend wOut b) ↔
      multLeftShiftUnsignedCond wB wA wC w1 w2 wOut := by
  have hswap :
      (∀ (a : BitVec wA) (b : BitVec wB) (c : BitVec wC),
        BitVec.zeroExtend wOut (BitVec.zeroExtend w2 a * BitVec.zeroExtend w2 b) <<< c.toNat =
          BitVec.zeroExtend wOut (BitVec.zeroExtend w1 a <<< c.toNat) *
            BitVec.zeroExtend wOut b) ↔
      (∀ (b : BitVec wB) (a : BitVec wA) (c : BitVec wC),
        BitVec.zeroExtend wOut b * BitVec.zeroExtend wOut (BitVec.zeroExtend w1 a <<< c.toNat) =
          BitVec.zeroExtend wOut (BitVec.zeroExtend w2 b * BitVec.zeroExtend w2 a) <<<
            c.toNat) := by
    constructor
    · intro h b a c
      rw [mul_comm (BitVec.zeroExtend wOut b), mul_comm (BitVec.zeroExtend w2 b)]
      exact (h a b c).symm
    · intro h a b c
      rw [mul_comm (BitVec.zeroExtend w2 a), mul_comm _ (BitVec.zeroExtend wOut b)]
      exact (h b a c).symm
  rw [hswap]
  exact multLeftShift_unsigned_iff wB wA wC w1 w2 wOut

/-- Convenient sufficient no-overflow corollary for unsigned **Mult Left Shift**. -/
theorem multLeftShift_unsigned_of_bounds {wA wB wC w1 w2 wOut : ℕ}
    (hw1 : min wOut (wB + (2 ^ wC - 1)) ≤ w1)
    (hw2 : min wOut (maxProdWidth wA wB) ≤ w2)
    (a : BitVec wA) (b : BitVec wB) (c : BitVec wC) :
    BitVec.zeroExtend wOut a * BitVec.zeroExtend wOut (BitVec.zeroExtend w1 b <<< c.toNat) =
      BitVec.zeroExtend wOut (BitVec.zeroExtend w2 a * BitVec.zeroExtend w2 b) <<< c.toNat :=
  (multLeftShift_unsigned_iff wA wB wC w1 w2 wOut).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw1, hw2⟩))))) a b c

end MultLeftShift

section RTLExprSoundAndComplete

/-- Three-variable index type for ternary parameterized rewrite schemas on `RTLExpr`. -/
inductive RewriteVar3 : Type
  /-- First operand variable `a`. -/
  | a
  /-- Second operand variable `b`. -/
  | b
  /-- Third operand variable `c`. -/
  | c
  deriving DecidableEq, Repr

/-- Bitwidth assignment for `RewriteVar3` given widths `(wA, wB, wC)`. -/
@[expose] def widthOf3 (wA wB wC : ℕ) : RewriteVar3 → ℕ
  | .a => wA
  | .b => wB
  | .c => wC

/-- **RTLExpr Unmerge Shift Soundness & Completeness** (`main.tex:359, 368`):
`(a ≪ (b + c)) ≅ ((a ≪ b) ≪ c) ↔ unmergeShiftCond wA wB wC wSum wMid wOut`. -/
theorem unmergeShift_expr_iff (s : Signage) (wA wB wC wSum wMid wOut : ℕ) :
    UnconstrainedEquiv (widthOf := widthOf3 wA wB wC)
      (.binOp .shl wOut s s (.var .a s) .unsigned
        (.binOp .add wSum .unsigned .unsigned (.var .b .unsigned) .unsigned (.var .c .unsigned)))
      (.binOp .shl wOut s s
        (.binOp .shl wMid s s (.var .a s) .unsigned (.var .b .unsigned))
        .unsigned (.var .c .unsigned)) ↔
      unmergeShiftCond wA wB wC wSum wMid wOut := by
  rw [unconstrainedEquiv_iff_eval_eq (hw := by rfl), ← unmergeShift_iff s wA wB wC wSum wMid wOut]
  constructor
  · intro h a b c
    let ρ : RTLEnv (widthOf3 wA wB wC) := fun v ↦
      match v with
      | .a => a
      | .b => b
      | .c => c
    exact h ρ
  · intro h ρ
    exact h (ρ .a) (ρ .b) (ρ .c)

/-- **RTLExpr Mult Left Shift Soundness & Completeness** (`main.tex:360, 368`):
`a × (b ≪ c) ≅ (a × b) ≪ c ↔ multLeftShiftUnsignedCond wA wB wC w1 w2 wOut`. -/
theorem multLeftShift_expr_iff (wA wB wC w1 w2 wOut : ℕ) :
    UnconstrainedEquiv (widthOf := widthOf3 wA wB wC)
      (.binOp .mul wOut .unsigned .unsigned (.var .a .unsigned) .unsigned
        (.binOp .shl w1 .unsigned .unsigned (.var .b .unsigned) .unsigned (.var .c .unsigned)))
      (.binOp .shl wOut .unsigned .unsigned
        (.binOp .mul w2 .unsigned .unsigned (.var .a .unsigned) .unsigned (.var .b .unsigned))
        .unsigned (.var .c .unsigned)) ↔
      multLeftShiftUnsignedCond wA wB wC w1 w2 wOut := by
  rw [unconstrainedEquiv_iff_eval_eq (hw := by rfl),
    ← multLeftShift_unsigned_iff wA wB wC w1 w2 wOut]
  constructor
  · intro h a b c
    let ρ : RTLEnv (widthOf3 wA wB wC) := fun v ↦
      match v with
      | .a => a
      | .b => b
      | .c => c
    exact h ρ
  · intro h ρ
    exact h (ρ .a) (ρ .b) (ρ .c)

/-- **RTLExpr Shift to Mult Soundness & Completeness** (`main.tex:361, 368`):
`a ≪ k ≅ a × 2^k ↔ shiftToMultCond wA k wC wOut sC`. -/
theorem shiftToMult_expr_iff (sA sC : Signage) (wA wK k wC wOut : ℕ) (hk : k < 2 ^ wK) :
    UnconstrainedEquiv (widthOf := fun (_ : Unit) ↦ wA)
      (.binOp .shl wOut sA sA (.var () sA) .unsigned (.const wK .unsigned (BitVec.ofNat wK k)))
      (.binOp .mul wOut sA sA (.var () sA) sC (.const wC sC (BitVec.ofNat wC (2 ^ k)))) ↔
      shiftToMultCond wA k wC wOut sC := by
  rw [unconstrainedEquiv_iff_eval_eq (hw := by rfl), ← shiftToMult_iff sA sC wA k wC wOut]
  have hkn : (BitVec.ofNat wK k).toNat = k := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  constructor
  · intro h a
    have hρ := h (fun _ ↦ a)
    change extBitVec sA wOut a <<< (BitVec.ofNat wK k).toNat =
      extBitVec sA wOut a * extBitVec sC wOut (BitVec.ofNat wC (2 ^ k)) at hρ
    rw [hkn] at hρ
    exact hρ
  · intro h ρ
    change extBitVec sA wOut (ρ ()) <<< (BitVec.ofNat wK k).toNat =
      extBitVec sA wOut (ρ ()) * extBitVec sC wOut (BitVec.ofNat wC (2 ^ k))
    rw [hkn]
    exact h (ρ ())

/-- **RTLExpr Mult to Add Soundness & Completeness** (`main.tex:362, 368`):
`a × 2 ≅ a + a ↔ multToAddCond wA w2 wOut s2`. -/
theorem multToAdd_expr_iff (sA s2 : Signage) (wA w2 wOut : ℕ) :
    UnconstrainedEquiv (widthOf := fun (_ : Unit) ↦ wA)
      (.binOp .mul wOut sA sA (.var () sA) s2 (.const w2 s2 (BitVec.ofNat w2 2)))
      (.binOp .add wOut sA sA (.var () sA) sA (.var () sA)) ↔
      multToAddCond wA w2 wOut s2 := by
  rw [unconstrainedEquiv_iff_eval_eq (hw := by rfl), ← multToAdd_iff sA s2 wA w2 wOut]
  constructor
  · intro h a
    exact h (fun _ ↦ a)
  · intro h ρ
    exact h (ρ ())

/-- Parameterized `IsSoundAndCompleteRewrite` witness for **Unmerge Shift** at fixed input widths
`(wA, wB, wC)` and signage `s`, ranging over `(wSum, wMid, wOut)` (`main.tex:359, 368`). -/
theorem unmergeShift_isSoundAndComplete (s : Signage) (wA wB wC : ℕ) :
    IsSoundAndCompleteRewrite (widthOf := widthOf3 wA wB wC) (fun _ ↦ True)
      (fun p : ℕ × ℕ × ℕ ↦
        .binOp .shl p.2.2 s s (.var .a s) .unsigned
          (.binOp .add p.1 .unsigned .unsigned (.var .b .unsigned) .unsigned (.var .c .unsigned)))
      (fun p : ℕ × ℕ × ℕ ↦
        .binOp .shl p.2.2 s s
          (.binOp .shl p.2.1 s s (.var .a s) .unsigned (.var .b .unsigned))
          .unsigned (.var .c .unsigned))
      (fun p : ℕ × ℕ × ℕ ↦ unmergeShiftCond wA wB wC p.1 p.2.1 p.2.2) :=
  fun p ↦ unmergeShift_expr_iff s wA wB wC p.1 p.2.1 p.2.2

/-- Parameterized `IsSoundAndCompleteRewrite` witness for unsigned **Mult Left Shift** at fixed
input widths `(wA, wB, wC)`, ranging over `(w1, w2, wOut)` (`main.tex:360, 368`). -/
theorem multLeftShift_isSoundAndComplete (wA wB wC : ℕ) :
    IsSoundAndCompleteRewrite (widthOf := widthOf3 wA wB wC) (fun _ ↦ True)
      (fun p : ℕ × ℕ × ℕ ↦
        .binOp .mul p.2.2 .unsigned .unsigned (.var .a .unsigned) .unsigned
          (.binOp .shl p.1 .unsigned .unsigned (.var .b .unsigned) .unsigned (.var .c .unsigned)))
      (fun p : ℕ × ℕ × ℕ ↦
        .binOp .shl p.2.2 .unsigned .unsigned
          (.binOp .mul p.2.1 .unsigned .unsigned (.var .a .unsigned) .unsigned (.var .b .unsigned))
          .unsigned (.var .c .unsigned))
      (fun p : ℕ × ℕ × ℕ ↦ multLeftShiftUnsignedCond wA wB wC p.1 p.2.1 p.2.2) :=
  fun p ↦ multLeftShift_expr_iff wA wB wC p.1 p.2.1 p.2.2

end RTLExprSoundAndComplete

end Papers.arxiv_2308_00431
