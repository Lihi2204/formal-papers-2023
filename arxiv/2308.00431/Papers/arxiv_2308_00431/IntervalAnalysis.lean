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

public import Papers.arxiv_2308_00431.BitwidthRewrites
public import Papers.arxiv_2308_00431.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Interval Analysis, Bitwidth Reduction, and Standardized Lifting (`arXiv:2308.00431`)

This module formalizes interval value-range analysis and bitwidth reduction (`main.tex:370`),
the Section 3.1 8-bit unsigned adder example (`main.tex:324-333`), and standardized-bitwidth
intermediate step lifting (`main.tex:499`).

## Main definitions

- `Papers.arxiv_2308_00431.IntInterval`: closed integer intervals `[lo, hi]` for e-class
  analysis (`main.tex:370`).

## Main results

- `Papers.arxiv_2308_00431.IntInterval.add_sound`,
  `Papers.arxiv_2308_00431.IntInterval.mulNonneg_sound`: soundness of abstract interval
  arithmetic.
- `Papers.arxiv_2308_00431.bitwidthReduction_unsigned`,
  `Papers.arxiv_2308_00431.bitwidthReduction_signed`: soundness of reducing operator bitwidths
  to the minimal interval-certified width (`main.tex:370`).
- `Papers.arxiv_2308_00431.verilog_add_example_exact`: exact 9-bit unsigned addition semantics
  for `(+ 9 unsigned 8 unsigned a 8 unsigned b)` (`main.tex:324-333`).
- `Papers.arxiv_2308_00431.standardizeWidth_mul_unsigned`,
  `Papers.arxiv_2308_00431.standardizeWidth_shl_unsigned`: soundness of inserting standardized
  uniform-bitwidth intermediate steps (`main.tex:499`).
-/

public section

namespace Papers.arxiv_2308_00431

/-- Closed integer interval `[lo, hi]` for e-class value-range analysis (`main.tex:370`). -/
@[ext] structure IntInterval where
  /-- Lower bound of the interval. -/
  lo : ℤ
  /-- Upper bound of the interval. -/
  hi : ℤ
  /-- Non-emptiness invariant `lo ≤ hi`. -/
  le : lo ≤ hi

namespace IntInterval

/-- Membership of an integer `x` in the closed interval `[I.lo, I.hi]`. -/
def Mem (I : IntInterval) (x : ℤ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Characterization of interval membership. -/
theorem mem_iff (I : IntInterval) (x : ℤ) : I.Mem x ↔ I.lo ≤ x ∧ x ≤ I.hi :=
  Iff.rfl

/-- Exact range interval `[0, 2^w - 1]` for an unsigned `w`-bit vector. -/
def ofUnsignedWidth (w : ℕ) : IntInterval where
  lo := 0
  hi := (2 : ℤ) ^ w - 1
  le := by
    have h : (1 : ℤ) ≤ (2 : ℤ) ^ w := by
      exact_mod_cast Nat.one_le_two_pow (n := w)
    omega

/-- Every `BitVec w` value lies in `ofUnsignedWidth w`. -/
theorem mem_ofUnsignedWidth {w : ℕ} (x : BitVec w) :
    (ofUnsignedWidth w).Mem (x.toNat : ℤ) := by
  rw [mem_iff]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have hlt : (x.toNat : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast x.isLt
  simp only [ofUnsignedWidth]
  omega

/-- Abstract interval addition `[a, b] + [c, d] = [a + c, b + d]`. -/
def add (I J : IntInterval) : IntInterval where
  lo := I.lo + J.lo
  hi := I.hi + J.hi
  le := add_le_add I.le J.le

/-- Soundness of abstract interval addition. -/
theorem add_sound {I J : IntInterval} {x y : ℤ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.add J).Mem (x + y) := by
  rw [mem_iff] at hx hy ⊢
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- Abstract interval multiplication for nonnegative intervals
`[a, b] * [c, d] = [a * c, b * d]`. -/
def mulNonneg (I J : IntInterval) (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) : IntInterval where
  lo := I.lo * J.lo
  hi := I.hi * J.hi
  le := mul_le_mul I.le J.le hJ (le_trans hI I.le)

/-- Soundness of nonnegative abstract interval multiplication. -/
theorem mulNonneg_sound {I J : IntInterval} (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo)
    {x y : ℤ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.mulNonneg J hI hJ).Mem (x * y) := by
  rw [mem_iff] at hx hy ⊢
  exact ⟨mul_le_mul hx.1 hy.1 hJ (le_trans hI hx.1),
    mul_le_mul hx.2 hy.2 (le_trans hJ hy.1) (le_trans hI I.le)⟩

end IntInterval

private theorem toNat_zeroExtend_eq (wOut : ℕ) {wIn : ℕ} (x : BitVec wIn) :
    (BitVec.zeroExtend wOut x).toNat = x.toNat % 2 ^ wOut := by
  simp [BitVec.zeroExtend]

/-- **Unsigned Bitwidth Reduction Soundness** (`main.tex:370`): if a `wOld`-bit unsigned value
`x` lies in `[0, 2^wNew - 1]` (established by interval analysis), reducing its bitwidth to `wNew`
before resizing to `wOut` preserves its exact `BitVec wOut` value. -/
theorem bitwidthReduction_unsigned {wOld wNew wOut : ℕ} {x : BitVec wOld}
    (hrange : (IntInterval.ofUnsignedWidth wNew).Mem (x.toNat : ℤ)) :
    BitVec.zeroExtend wOut (BitVec.zeroExtend wNew x) = BitVec.zeroExtend wOut x := by
  rw [IntInterval.mem_iff] at hrange
  have hlt : x.toNat < 2 ^ wNew := by
    have hhi : (x.toNat : ℤ) ≤ (2 : ℤ) ^ wNew - 1 := hrange.2
    have hltz : (x.toNat : ℤ) < (2 : ℤ) ^ wNew := by omega
    exact_mod_cast hltz
  apply BitVec.eq_of_toNat_eq
  rw [toNat_zeroExtend_eq, toNat_zeroExtend_eq, toNat_zeroExtend_eq, Nat.mod_eq_of_lt hlt]

/-- **Signed Bitwidth Reduction Soundness** (`main.tex:370`): if a `wOld`-bit signed value `x`
lies in `[-2^(wNew - 1), 2^(wNew - 1) - 1]` with `0 < wNew`, reducing its bitwidth to `wNew`
before sign-extending to `wOut` preserves its exact `BitVec wOut` value. -/
theorem bitwidthReduction_signed {wOld wNew wOut : ℕ} (hwNew : 0 < wNew) {x : BitVec wOld}
    (hlo : -(2 : ℤ) ^ (wNew - 1) ≤ x.toInt) (hhi : x.toInt < (2 : ℤ) ^ (wNew - 1)) :
    BitVec.signExtend wOut (BitVec.signExtend wNew x) = BitVec.signExtend wOut x := by
  have hpowNew : ((2 ^ wNew : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (wNew - 1) := by
    push_cast
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hwNew]
  have hbmNew : x.toInt.bmod (2 ^ wNew) = x.toInt := by
    apply Int.bmod_eq_of_le
    · omega
    · omega
  have htoInt : (BitVec.signExtend wNew x).toInt = x.toInt := by
    rw [BitVec.toInt_signExtend]
    by_cases hle : wNew ≤ wOld
    · rw [min_eq_left hle, hbmNew]
    · rw [min_eq_right (Nat.le_of_not_le hle)]
      exact BitVec.toInt_bmod_cancel x
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, htoInt, BitVec.toInt_signExtend]
  by_cases h1 : wOut ≤ wNew
  · rw [min_eq_left h1]
    by_cases h2 : wOut ≤ wOld
    · rw [min_eq_left h2]
    · rw [min_eq_right (Nat.le_of_not_le h2), BitVec.toInt_bmod_cancel x]
      have hOutPos : 0 < wOut := by omega
      have hxlo : -(2 : ℤ) ^ (wOut - 1) ≤ x.toInt := by
        rcases Nat.eq_zero_or_pos wOld with rfl | hOldPos
        · have hx0 : x = 0 := Subsingleton.elim x 0
          subst hx0
          simp
        · have := BitVec.le_toInt (x := x)
          have hp : (2 : ℤ) ^ (wOld - 1) ≤ (2 : ℤ) ^ (wOut - 1) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : wOld - 1 ≤ wOut - 1)
          omega
      have hxhi : x.toInt < (2 : ℤ) ^ (wOut - 1) := by
        rcases Nat.eq_zero_or_pos wOld with rfl | hOldPos
        · have hx0 : x = 0 := Subsingleton.elim x 0
          subst hx0
          change (0 : ℤ) < (2 : ℤ) ^ (wOut - 1)
          positivity
        · have := BitVec.toInt_lt (x := x)
          have hp : (2 : ℤ) ^ (wOld - 1) ≤ (2 : ℤ) ^ (wOut - 1) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : wOld - 1 ≤ wOut - 1)
          omega
      have hpowOut : ((2 ^ wOut : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (wOut - 1) := by
        push_cast
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hOutPos]
      exact Int.bmod_eq_of_le (by omega) (by omega)
  · rw [min_eq_right (Nat.le_of_not_le h1), hbmNew]
    by_cases h2 : wOut ≤ wOld
    · rw [min_eq_left h2]
      have hOutPos : 0 < wOut := by omega
      have hp : (2 : ℤ) ^ (wNew - 1) ≤ (2 : ℤ) ^ (wOut - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : wNew - 1 ≤ wOut - 1)
      have hpowOut : ((2 ^ wOut : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (wOut - 1) := by
        push_cast
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hOutPos]
      exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
    · rw [min_eq_right (Nat.le_of_not_le h2)]
      exact (BitVec.toInt_bmod_cancel x).symm

/-- **Section 3.1 Adder Example (`main.tex:324-333`)**:
the SystemVerilog expression `(+ 9 unsigned 8 unsigned a 8 unsigned b)` computes the exact sum
of two 8-bit unsigned inputs without overflow in 9 bits. -/
theorem verilog_add_example_exact (a b : BitVec 8) :
    ((RTLExpr.binOp (widthOf := fun (_ : Bool) ↦ 8) .add 9 .unsigned
      .unsigned (.var true .unsigned) .unsigned (.var false .unsigned)).eval
      (fun v ↦ if v then a else b)).toNat = a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hsum : a.toNat + b.toNat < 2 ^ 9 := by omega
  change (BitVec.zeroExtend 9 a + BitVec.zeroExtend 9 b).toNat = a.toNat + b.toNat
  rw [BitVec.toNat_add, toNat_zeroExtend_eq, toNat_zeroExtend_eq,
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 9),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 9),
    Nat.mod_eq_of_lt hsum]

/-- **Standardized-Bitwidth Lifting for Unsigned Multiplication** (`main.tex:499`):
inserting a wider standardized bitwidth `W ≥ wOut` around an unsigned intermediate multiplication
preserves exact `BitVec wOut` semantics whenever `wMid` does not truncate relative to `wOut`. -/
theorem standardizeWidth_mul_unsigned {wA wB wMid W wOut : ℕ}
    (hMid : min wOut (maxProdWidth wA wB) ≤ wMid) (hW : wOut ≤ W)
    (a : BitVec wA) (b : BitVec wB) :
    BitVec.zeroExtend wOut (BitVec.zeroExtend wMid a * BitVec.zeroExtend wMid b) =
      BitVec.zeroExtend wOut (BitVec.zeroExtend W a * BitVec.zeroExtend W b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [toNat_zeroExtend_eq, BitVec.toNat_mul]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hW)]
  rcases min_le_iff.mp hMid with hO | hP
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hO)]
  · have hlt : a.toNat * b.toNat < 2 ^ wMid :=
      lt_of_lt_of_le (prod_lt_two_pow_maxProdWidth a b)
        (Nat.pow_le_pow_right (by norm_num) hP)
    rw [Nat.mod_eq_of_lt hlt]

/-- **Standardized-Bitwidth Lifting for Unsigned Left Shift** (`main.tex:499`):
inserting a wider standardized bitwidth `W ≥ wOut` around an unsigned intermediate left shift
preserves exact `BitVec wOut` semantics whenever `wMid` does not truncate relative to `wOut`. -/
theorem standardizeWidth_shl_unsigned {wA wB wMid W wOut : ℕ}
    (hMid : min wOut (wA + (2 ^ wB - 1)) ≤ wMid) (hW : wOut ≤ W)
    (a : BitVec wA) (b : BitVec wB) :
    BitVec.zeroExtend wOut (BitVec.zeroExtend wMid a <<< b.toNat) =
      BitVec.zeroExtend wOut (BitVec.zeroExtend W a <<< b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [toNat_zeroExtend_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hW)]
  rcases min_le_iff.mp hMid with hO | hS
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hO)]
  · have hlt : a.toNat * 2 ^ b.toNat < 2 ^ wMid := by
      have hb := b.isLt
      calc
        a.toNat * 2 ^ b.toNat < 2 ^ wA * 2 ^ b.toNat :=
          Nat.mul_lt_mul_of_pos_right a.isLt (Nat.two_pow_pos _)
        _ = 2 ^ (wA + b.toNat) := (pow_add 2 wA b.toNat).symm
        _ ≤ 2 ^ wMid := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.mod_eq_of_lt hlt]

end Papers.arxiv_2308_00431
