module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Wils, Bart Jacobs, "Certifying C
   program correctness with respect to CH2O with VeriFast", arXiv:2308.15567,
   https://arxiv.org/abs/2308.15567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.NormNum

/-!
# CH2O Core C Architecture, Values, Checked Operators, and Memory Trees

This module formalizes the foundational data types of CH2O Core C targeted by Stefan Wils and
Bart Jacobs, *"Certifying C program correctness with respect to CH2O with VeriFast"*
(`arXiv:2308.15567`), following Robbert Krebbers's CH2O C11 formalization.

## Main definitions

- `IntRank`, `Arch`, `lp64`: C11 integer rank architecture parameters (Section 2.4.1).
- `CType`, `FunSig`, `TypeEnv`, `TypeEnv.Valid`: Core C types and type environments `Γ`.
- `Val`, `Val.Defined`: Core C runtime values (`vInt`, `vPtr`, `vIndet`).
- `CUnOp`, `CBinOp`, `evalCUnOp`, `evalCBinOp`: checked C11 integer arithmetic and comparisons.
- `PBit`, `MTree`, `encodeVal`, `decodeVal`, `Mem`: CH2O bit/tree-level heap memory (`cmap` /
  `ptree` / `mval`) with finite support, separation algebra, and derived `Val`-level cell view
  `Mem.cells`.
-/

public section

namespace Papers.arxiv_2308_15567

/-! ### Architecture Rank and Integer Data Model -/

/-- Integer ranks in the C11 standard (`char`, `short`, `int`, `long`, `long long`). -/
inductive IntRank : Type where
  | char : IntRank
  | short : IntRank
  | int : IntRank
  | long : IntRank
  | longLong : IntRank
  deriving DecidableEq, Repr

/-- C11 architecture specification `K` providing bit-widths for integer ranks. -/
@[ext]
structure Arch : Type where
  /-- Bit-width of each integer rank. -/
  bitwidth : IntRank → ℕ
  /-- Minimum width of `char` is at least 8 bits (C11 §5.2.4.2.1). -/
  char_ge : 8 ≤ bitwidth .char
  /-- `short` is at least as wide as `char` and at least 16 bits. -/
  short_ge : max 16 (bitwidth .char) ≤ bitwidth .short
  /-- `int` is at least as wide as `short`. -/
  int_ge : bitwidth .short ≤ bitwidth .int
  /-- `long` is at least as wide as `int` and at least 32 bits. -/
  long_ge : max 32 (bitwidth .int) ≤ bitwidth .long
  /-- `long long` is at least as wide as `long` and at least 64 bits. -/
  longLong_ge : max 64 (bitwidth .long) ≤ bitwidth .longLong

/-- Minimum representable two's-complement signed `int` value under architecture `K`. -/
def Arch.intMin (K : Arch) : ℤ := -(2 ^ (K.bitwidth .int - 1) : ℤ)

/-- Maximum representable two's-complement signed `int` value under architecture `K`. -/
def Arch.intMax (K : Arch) : ℤ := (2 ^ (K.bitwidth .int - 1) : ℤ) - 1

/-- Predicate stating that an integer `z` fits within signed `int` bounds for `K`. -/
def Arch.inRange (K : Arch) (z : ℤ) : Prop :=
  K.intMin ≤ z ∧ z ≤ K.intMax

instance Arch.instDecidableInRange (K : Arch) (z : ℤ) : Decidable (K.inRange z) :=
  inferInstanceAs (Decidable (K.intMin ≤ z ∧ z ≤ K.intMax))

/-- Signed `int` bit-width is always at least 16 bits. -/
theorem Arch.int_bitwidth_ge_16 (K : Arch) : 16 ≤ K.bitwidth .int := by
  have h1 : 16 ≤ max 16 (K.bitwidth .char) := le_max_left _ _
  exact le_trans h1 (le_trans K.short_ge K.int_ge)

/-- Lower bound on `K.intMin` (at most `-32768`). -/
theorem Arch.intMin_le_neg_32768 (K : Arch) : K.intMin ≤ -32768 := by
  have hw : 16 ≤ K.bitwidth .int := K.int_bitwidth_ge_16
  have h15 : 15 ≤ K.bitwidth .int - 1 := by omega
  have hpow : (2 ^ 15 : ℤ) ≤ (2 ^ (K.bitwidth .int - 1) : ℤ) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) h15)
  have hpow15 : (2 ^ 15 : ℤ) = 32768 := by norm_num
  rw [Arch.intMin]
  omega

/-- Upper bound on `K.intMax` (at least `32767`). -/
theorem Arch.intMax_ge_32767 (K : Arch) : 32767 ≤ K.intMax := by
  have hw : 16 ≤ K.bitwidth .int := K.int_bitwidth_ge_16
  have h15 : 15 ≤ K.bitwidth .int - 1 := by omega
  have hpow : (2 ^ 15 : ℤ) ≤ (2 ^ (K.bitwidth .int - 1) : ℤ) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) h15)
  have hpow15 : (2 ^ 15 : ℤ) = 32768 := by norm_num
  rw [Arch.intMax]
  omega

/-- Zero is always in the signed `int` range of any valid architecture `K`. -/
theorem Arch.inRange_zero (K : Arch) : K.inRange 0 := by
  have hmin := K.intMin_le_neg_32768
  have hmax := K.intMax_ge_32767
  exact ⟨by omega, by omega⟩

/-- One is always in the signed `int` range of any valid architecture `K`. -/
theorem Arch.inRange_one (K : Arch) : K.inRange 1 := by
  have hmin := K.intMin_le_neg_32768
  have hmax := K.intMax_ge_32767
  exact ⟨by omega, by omega⟩

/-- The LP64 architecture model (`char` 8, `short` 16, `int` 32, `long` 64, `long long` 64),
used in Section 2.4.1 (`main.tex:314`). -/
def lp64 : Arch where
  bitwidth
    | .char => 8
    | .short => 16
    | .int => 32
    | .long => 64
    | .longLong => 64
  char_ge := by decide
  short_ge := by decide
  int_ge := by decide
  long_ge := by decide
  longLong_ge := by decide

/-- Minimum signed `int` in LP64 (`-2147483648`). -/
@[simp]
theorem lp64_intMin : lp64.intMin = -2147483648 := by
  decide

/-- Maximum signed `int` in LP64 (`2147483647`). -/
@[simp]
theorem lp64_intMax : lp64.intMax = 2147483647 := by
  decide

/-- Explicit characterization of `lp64.inRange z`. -/
theorem lp64_inRange_iff (z : ℤ) : lp64.inRange z ↔ -2147483648 ≤ z ∧ z ≤ 2147483647 := by
  simp [Arch.inRange]

/-! ### Core C Types, Values, and Checked Operators -/

/-- Core C types (`void`, `int`, pointers, arrays, and named struct/union tags). -/
inductive CType : Type where
  | void : CType
  | int : CType
  | ptr : CType → CType
  | array : CType → ℕ → CType
  | compound : String → CType
  deriving DecidableEq, Repr

/-- Function signature in a Core C type environment `Γ`. -/
@[ext]
structure FunSig : Type where
  /-- Parameter types of the function. -/
  params : List CType
  /-- Return type of the function. -/
  ret : CType
  deriving DecidableEq, Repr

/-- Type environment `Γ` mapping compound tags to fields and function names to signatures
(Krebbers Def 3.3.3; `main.tex:765`). -/
@[ext]
structure TypeEnv : Type where
  /-- Field layouts of named `struct`/`union` compound types. -/
  compounds : String → Option (List CType)
  /-- Declared function signatures. -/
  funs : String → Option FunSig

/-- Validity predicate `✓ Γ` on a type environment `Γ` (Krebbers Def 3.3.6; `main.tex:780`):
every declared compound type has a non-empty field list. -/
def TypeEnv.Valid (Γ : TypeEnv) : Prop :=
  ∀ tag fs, Γ.compounds tag = some fs → fs ≠ []

/-- Construct `TypeEnv.Valid` pointwise. -/
theorem TypeEnv.Valid.of_forall {Γ : TypeEnv}
    (h : ∀ tag fs, Γ.compounds tag = some fs → fs ≠ []) : Γ.Valid :=
  h

/-- Empty type environment (valid). -/
def TypeEnv.empty : TypeEnv where
  compounds := fun _ => none
  funs := fun _ => none

/-- The empty type environment is valid. -/
theorem TypeEnv.valid_empty : TypeEnv.empty.Valid := by
  intro _ _ h
  cases h

@[simp]
theorem TypeEnv.empty_funs (f : String) : TypeEnv.empty.funs f = none := by rfl

/-- Runtime values in CH2O Core C: signed integers, memory addresses, or indeterminate
(uninitialized) values. -/
inductive Val : Type where
  | vInt : ℤ → Val
  | vPtr : ℕ → Val
  | vIndet : Val
  deriving DecidableEq, Repr

/-- A runtime value is defined (not indeterminate `vIndet`) and, if an integer, within the
signed `int` bounds of architecture `K`. -/
def Val.Defined (K : Arch) : Val → Prop
  | .vInt z => K.inRange z
  | .vPtr _ => True
  | .vIndet => False

@[simp] theorem Val.defined_vInt {K : Arch} {z : ℤ} :
    Val.Defined K (.vInt z) ↔ K.inRange z := by rfl

@[simp] theorem Val.defined_vPtr {K : Arch} {a : ℕ} :
    Val.Defined K (.vPtr a) ↔ True := by rfl

@[simp] theorem Val.defined_vIndet {K : Arch} :
    Val.Defined K .vIndet ↔ False := by rfl

/-- Unary operators in Core C expressions. -/
inductive CUnOp : Type where
  | neg : CUnOp
  | not : CUnOp
  deriving DecidableEq, Repr

/-- Binary operators in Core C expressions (arithmetic and comparison). -/
inductive CBinOp : Type where
  | add : CBinOp
  | sub : CBinOp
  | mul : CBinOp
  | div : CBinOp
  | mod : CBinOp
  | eq : CBinOp
  | ne : CBinOp
  | lt : CBinOp
  | le : CBinOp
  | gt : CBinOp
  | ge : CBinOp
  deriving DecidableEq, Repr

/-- Checked C11 unary integer operation under architecture `K`.
Returns `none` on signed overflow (e.g. negating `intMin`). -/
def evalCUnOp (K : Arch) (op : CUnOp) (z : ℤ) : Option ℤ :=
  if K.inRange z then
    match op with
    | .neg => if K.inRange (-z) then some (-z) else none
    | .not => some (if z = 0 then 1 else 0)
  else
    none

/-- Checked C11 binary integer operation under architecture `K`.
Returns `none` on signed overflow, division/modulo by zero, or `intMin / (-1)`. -/
def evalCBinOp (K : Arch) (op : CBinOp) (z1 z2 : ℤ) : Option ℤ :=
  if K.inRange z1 ∧ K.inRange z2 then
    match op with
    | .add => if K.inRange (z1 + z2) then some (z1 + z2) else none
    | .sub => if K.inRange (z1 - z2) then some (z1 - z2) else none
    | .mul => if K.inRange (z1 * z2) then some (z1 * z2) else none
    | .div =>
      if z2 ≠ 0 ∧ K.inRange (Int.tdiv z1 z2) then some (Int.tdiv z1 z2) else none
    | .mod =>
      if z2 ≠ 0 ∧ K.inRange (Int.tdiv z1 z2) ∧ K.inRange (Int.tmod z1 z2) then
        some (Int.tmod z1 z2)
      else none
    | .eq => some (if z1 = z2 then 1 else 0)
    | .ne => some (if z1 ≠ z2 then 1 else 0)
    | .lt => some (if z1 < z2 then 1 else 0)
    | .le => some (if z1 ≤ z2 then 1 else 0)
    | .gt => some (if z1 > z2 then 1 else 0)
    | .ge => some (if z1 ≥ z2 then 1 else 0)
  else
    none

/-- Every successful unary evaluation produces an in-range `int`. -/
theorem evalCUnOp_inRange {K : Arch} {op : CUnOp} {z r : ℤ}
    (h : evalCUnOp K op z = some r) : K.inRange r := by
  unfold evalCUnOp at h
  by_cases hz : K.inRange z
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at h
    cases op <;> dsimp only at h
    · by_cases hneg : K.inRange (-z)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hneg)] at h; cases h; exact hneg
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hneg)] at h; cases h
    · cases h
      split_ifs
      · exact K.inRange_one
      · exact K.inRange_zero
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at h; cases h

/-- Every successful binary evaluation produces an in-range `int`. -/
theorem evalCBinOp_inRange {K : Arch} {op : CBinOp} {z1 z2 r : ℤ}
    (h : evalCBinOp K op z1 z2 = some r) : K.inRange r := by
  unfold evalCBinOp at h
  by_cases hz : K.inRange z1 ∧ K.inRange z2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at h
    cases op <;> dsimp only at h
    · by_cases hr : K.inRange (z1 + z2)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h; cases h; exact hr
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at h; cases h
    · by_cases hr : K.inRange (z1 - z2)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h; cases h; exact hr
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at h; cases h
    · by_cases hr : K.inRange (z1 * z2)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h; cases h; exact hr
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at h; cases h
    · by_cases hr : z2 ≠ 0 ∧ K.inRange (Int.tdiv z1 z2)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h; cases h; exact hr.2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at h; cases h
    · by_cases hr : z2 ≠ 0 ∧ K.inRange (Int.tdiv z1 z2) ∧ K.inRange (Int.tmod z1 z2)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h; cases h; exact hr.2.2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at h; cases h
    · cases h; split_ifs <;> first | exact K.inRange_one | exact K.inRange_zero
    · cases h; split_ifs <;> first | exact K.inRange_one | exact K.inRange_zero
    · cases h; split_ifs <;> first | exact K.inRange_one | exact K.inRange_zero
    · cases h; split_ifs <;> first | exact K.inRange_one | exact K.inRange_zero
    · cases h; split_ifs <;> first | exact K.inRange_one | exact K.inRange_zero
    · cases h; split_ifs <;> first | exact K.inRange_one | exact K.inRange_zero
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at h; cases h

/-- Evaluation of logical negation `not` on an in-range integer. -/
theorem evalCUnOp_not_of_inRange {K : Arch} {z : ℤ} (hz : K.inRange z) :
    evalCUnOp K .not z = some (if z = 0 then 1 else 0) := by simp [evalCUnOp, hz]

/-- Evaluation of equality comparison on in-range integers. -/
theorem evalCBinOp_eq_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .eq z1 z2 = some (if z1 = z2 then 1 else 0) := by simp [evalCBinOp, h1, h2]

/-- Evaluation of inequality comparison on in-range integers. -/
theorem evalCBinOp_ne_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .ne z1 z2 = some (if z1 ≠ z2 then 1 else 0) := by simp [evalCBinOp, h1, h2]

/-- Evaluation of `<` comparison on in-range integers. -/
theorem evalCBinOp_lt_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .lt z1 z2 = some (if z1 < z2 then 1 else 0) := by simp [evalCBinOp, h1, h2]

/-- Evaluation of `≤` comparison on in-range integers. -/
theorem evalCBinOp_le_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .le z1 z2 = some (if z1 ≤ z2 then 1 else 0) := by simp [evalCBinOp, h1, h2]

/-- Evaluation of `>` comparison on in-range integers. -/
theorem evalCBinOp_gt_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .gt z1 z2 = some (if z1 > z2 then 1 else 0) := by simp [evalCBinOp, h1, h2]

/-- Evaluation of `≥` comparison on in-range integers. -/
theorem evalCBinOp_ge_of_inRange {K : Arch} {z1 z2 : ℤ} (h1 : K.inRange z1) (h2 : K.inRange z2) :
    evalCBinOp K .ge z1 z2 = some (if z1 ≥ z2 then 1 else 0) := by simp [evalCBinOp, h1, h2]

/-- Evaluation of subtraction on in-range integers whose difference is in range. -/
theorem evalCBinOp_sub_of_inRange {K : Arch} {z1 z2 : ℤ}
    (h1 : K.inRange z1) (h2 : K.inRange z2) (hr : K.inRange (z1 - z2)) :
    evalCBinOp K .sub z1 z2 = some (z1 - z2) := by simp [evalCBinOp, h1, h2, hr]

/-- Evaluation of addition on in-range integers whose sum is in range. -/
theorem evalCBinOp_add_of_inRange {K : Arch} {z1 z2 : ℤ}
    (h1 : K.inRange z1) (h2 : K.inRange z2) (hr : K.inRange (z1 + z2)) :
    evalCBinOp K .add z1 z2 = some (z1 + z2) := by simp [evalCBinOp, h1, h2, hr]

/-- Division by zero fails (`evalCBinOp K .div z 0 = none`). -/
theorem evalCBinOp_div_zero (K : Arch) (z : ℤ) :
    evalCBinOp K .div z 0 = none := by cases K; simp [evalCBinOp]

/-- Signed addition overflow fails (`evalCBinOp K .add z1 z2 = none`). -/
theorem evalCBinOp_add_of_not_inRange {K : Arch} {z1 z2 : ℤ} (h : ¬ K.inRange (z1 + z2)) :
    evalCBinOp K .add z1 z2 = none := by
  by_cases h12 : K.inRange z1 ∧ K.inRange z2
  · simp [evalCBinOp, h12, h]
  · simp [evalCBinOp, h12]

/-! ### CH2O Bit-Level Memory Trees (`PBit`, `MTree`, `Mem`) -/

/-- Bit-level memory atom (`mbit`, Krebbers Ch. 4–5): indeterminate bit, boolean bit of an
integer value, or indexed fragment `idx` of pointer address `addr`. -/
inductive PBit : Type where
  | indet : PBit
  | bit : Bool → PBit
  | ptr : ℕ → ℕ → PBit
  deriving DecidableEq, Repr

/-- CH2O memory tree (`ptree` / `mval`, Krebbers Ch. 4–5): scalar bit-level leaf,
array of subtrees, struct field subtrees, or tagged union with active subtree and raw bits. -/
inductive MTree : Type where
  | mVal : List PBit → MTree
  | mArray : CType → List MTree → MTree
  | mStruct : String → List MTree → MTree
  | mUnion : String → ℕ → MTree → List PBit → MTree
  deriving Repr

/-- Little-endian canonical bit representation of a natural number (`natToBits 0 = []`). -/
def natToBits : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)
termination_by n => n
decreasing_by omega

/-- Decode a little-endian list of boolean bits back into a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Round-trip property for canonical natural-number bit encoding. -/
theorem bitsToNat_natToBits (n : ℕ) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [natToBits]; rfl
    | succ k =>
      rw [natToBits]
      simp only [bitsToNat]
      have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      rw [ih _ hdiv]
      by_cases hm : (k + 1) % 2 = 1
      · simp [hm]; omega
      · simp [hm]; omega

/-- Extract boolean bits from a list of `PBit`s, failing if any non-boolean bit occurs. -/
def pbitsToBools : List PBit → Option (List Bool)
  | [] => some []
  | .bit b :: rest => (pbitsToBools rest).map (b :: ·)
  | _ :: _ => none

@[simp] theorem pbitsToBools_map_bit (bs : List Bool) :
    pbitsToBools (bs.map PBit.bit) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [pbitsToBools, ih]

/-- Encode a runtime `Val` into a canonical non-empty bit-level representation `List PBit`. -/
def encodeVal : Val → List PBit
  | .vIndet => List.replicate 16 .indet
  | .vPtr a => (List.range 64).map (.ptr a)
  | .vInt z => .bit (decide (z < 0)) :: (natToBits z.natAbs).map .bit

/-- Decode a bit-level `List PBit` back into a `Val` when it matches a canonical scalar value
encoding (returning `none` for torn/partially-overwritten or non-scalar bit patterns). -/
def decodeVal (bs : List PBit) : Option Val :=
  match bs with
  | [] => none
  | .indet :: _ => if bs = encodeVal .vIndet then some .vIndet else none
  | .ptr a _ :: _ => if bs = encodeVal (.vPtr a) then some (.vPtr a) else none
  | .bit neg :: rest =>
    match pbitsToBools rest with
    | some bools =>
      let n := bitsToNat bools
      let z : ℤ := if neg then -(n : ℤ) else (n : ℤ)
      if bs = encodeVal (.vInt z) then some (.vInt z) else none
    | none => none

/-- Decoding the bit-level encoding of any runtime value recovers that value. -/
@[simp] theorem decodeVal_encodeVal (v : Val) : decodeVal (encodeVal v) = some v := by
  cases v with
  | vIndet => rfl
  | vPtr a =>
    have h64 : List.range 64 = 0 :: (List.range 63).map (· + 1) := by decide
    have hr : (List.range 64).map (PBit.ptr a) =
        PBit.ptr a 0 :: ((List.range 63).map (fun i => PBit.ptr a (i + 1))) := by
      simp [h64]
    change decodeVal ((List.range 64).map (PBit.ptr a)) = some (.vPtr a)
    rw [hr]
    simp [decodeVal, ← hr, encodeVal]
  | vInt z =>
    change decodeVal (.bit (decide (z < 0)) :: (natToBits z.natAbs).map .bit) = some (.vInt z)
    simp only [decodeVal, pbitsToBools_map_bit, bitsToNat_natToBits]
    have hz : (if decide (z < 0) = true then -(z.natAbs : ℤ) else (z.natAbs : ℤ)) = z := by
      by_cases hlt : z < 0
      · simp [hlt, Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)]
      · simp [hlt, Int.natAbs_of_nonneg (not_lt.mp hlt)]
    rw [hz]
    simp [encodeVal]

/-- `decodeVal bs = some v` holds if and only if `bs = encodeVal v`. -/
theorem decodeVal_eq_some_iff {bs : List PBit} {v : Val} :
    decodeVal bs = some v ↔ bs = encodeVal v := by
  constructor
  · intro h
    cases bs with
    | nil => simp [decodeVal] at h
    | cons b rest =>
      cases b with
      | indet =>
        simp only [decodeVal] at h
        split_ifs at h with heq
        cases h
        exact heq
      | ptr a idx =>
        simp only [decodeVal] at h
        split_ifs at h with heq
        cases h
        exact heq
      | bit neg =>
        simp only [decodeVal] at h
        cases hp : pbitsToBools rest with
        | none => simp [hp] at h
        | some bools =>
          simp only [hp] at h
          split_ifs at h with _ heq1 heq2
          · cases h; exact heq1
          · cases h; exact heq2
  · rintro rfl
    exact decodeVal_encodeVal v

/-- Read a scalar runtime value out of a memory tree `MTree`, if the tree is a valid
canonical `mVal` leaf. -/
def MTree.toVal? : MTree → Option Val
  | .mVal bs => decodeVal bs
  | _ => none

@[simp] theorem MTree.toVal?_mVal_encodeVal (v : Val) :
    (MTree.mVal (encodeVal v)).toVal? = some v := by
  simp [MTree.toVal?]

theorem MTree.toVal?_eq_some_iff {t : MTree} {v : Val} :
    t.toVal? = some v ↔ t = .mVal (encodeVal v) := by
  cases t with
  | mVal bs =>
    simp only [MTree.toVal?, decodeVal_eq_some_iff, MTree.mVal.injEq]
  | mArray _ _ | mStruct _ _ | mUnion _ _ _ _ =>
    simp [MTree.toVal?]

/-- Heap memory in Core C mapping allocated addresses `ℕ` to CH2O memory trees `MTree`
(`cmap`), with finite allocated domain so fresh allocation is always possible. -/
@[ext]
structure Mem : Type where
  /-- Lookup function from address to optional CH2O memory tree. -/
  trees : ℕ → Option MTree
  /-- Only finitely many addresses are allocated. -/
  finite : { a : ℕ | trees a ≠ none }.Finite

namespace Mem

/-- Derived `Val`-level lookup reading a scalar `MTree.mVal` at address `a`. -/
def cells (m : Mem) (a : ℕ) : Option Val :=
  (m.trees a).bind MTree.toVal?

theorem cells_eq_some_iff {m : Mem} {a : ℕ} {v : Val} :
    m.cells a = some v ↔ m.trees a = some (.mVal (encodeVal v)) := by
  unfold cells
  cases ht : m.trees a with
  | none => simp
  | some t =>
    simp only [Option.bind_some, MTree.toVal?_eq_some_iff, Option.some.injEq]

theorem trees_eq_of_cells_eq_some {m : Mem} {a : ℕ} {v : Val} (h : m.cells a = some v) :
    m.trees a = some (.mVal (encodeVal v)) :=
  cells_eq_some_iff.mp h

theorem cells_eq_none_of_trees_eq_none {m : Mem} {a : ℕ} (h : m.trees a = none) :
    m.cells a = none := by
  simp [cells, h]

theorem trees_ne_none_of_cells_ne_none {m : Mem} {a : ℕ} (h : m.cells a ≠ none) :
    m.trees a ≠ none := by
  intro ht
  exact h (cells_eq_none_of_trees_eq_none ht)

/-- Empty heap memory with no allocated trees. -/
def empty : Mem where
  trees := fun _ => none
  finite := by simp

@[simp]
theorem trees_empty (a : ℕ) : Mem.empty.trees a = none := by rfl

@[simp]
theorem cells_empty (a : ℕ) : Mem.empty.cells a = none := by rfl

/-- Singleton heap memory containing one allocated tree `a ↦ t`. -/
def singletonTree (a : ℕ) (t : MTree) : Mem where
  trees := fun b => if b = a then some t else none
  finite := by
    refine (Set.finite_singleton a).subset ?_
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    exact hb (by simp [hne])

/-- Singleton heap memory containing one allocated scalar cell `a ↦ mVal (encodeVal v)`. -/
def singleton (a : ℕ) (v : Val) : Mem :=
  singletonTree a (.mVal (encodeVal v))

@[simp]
theorem trees_singleton_self (a : ℕ) (v : Val) :
    (singleton a v).trees a = some (.mVal (encodeVal v)) := by
  simp [singleton, singletonTree]

@[simp]
theorem trees_singleton_of_ne {a b : ℕ} (h : b ≠ a) (v : Val) :
    (singleton a v).trees b = none := by
  simp [singleton, singletonTree, h]

@[simp]
theorem cells_singleton_self (a : ℕ) (v : Val) : (singleton a v).cells a = some v := by
  simp [cells]

@[simp]
theorem cells_singleton_of_ne {a b : ℕ} (h : b ≠ a) (v : Val) :
    (singleton a v).cells b = none := by
  simp [cells, h]

/-- Insert or overwrite memory tree `t` at address `a` in memory `m`. -/
def insertTree (m : Mem) (a : ℕ) (t : MTree) : Mem where
  trees := fun b => if b = a then some t else m.trees b
  finite := by
    refine (m.finite.insert a).subset ?_
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb
    by_cases hba : b = a
    · exact Set.mem_insert_iff.mpr (Or.inl hba)
    · simp only [hba, ↓reduceIte] at hb
      exact Set.mem_insert_of_mem a hb

/-- Insert or overwrite scalar cell `a` with value `v` in memory `m`. -/
def insert (m : Mem) (a : ℕ) (v : Val) : Mem :=
  m.insertTree a (.mVal (encodeVal v))

@[simp] theorem trees_insert_self (m : Mem) (a : ℕ) (v : Val) :
    (m.insert a v).trees a = some (.mVal (encodeVal v)) := by
  change (if a = a then some (.mVal (encodeVal v)) else m.trees a) = some (.mVal (encodeVal v))
  simp

@[simp] theorem trees_insert_of_ne (m : Mem) {a b : ℕ} (h : b ≠ a) (v : Val) :
    (m.insert a v).trees b = m.trees b := by
  change (if b = a then some (.mVal (encodeVal v)) else m.trees b) = m.trees b
  simp [h]

@[simp] theorem cells_insert_self (m : Mem) (a : ℕ) (v : Val) :
    (m.insert a v).cells a = some v := by
  rw [cells, trees_insert_self m a v, Option.bind_some, MTree.toVal?_mVal_encodeVal]

@[simp] theorem cells_insert_of_ne (m : Mem) {a b : ℕ} (h : b ≠ a) (v : Val) :
    (m.insert a v).cells b = m.cells b := by
  rw [cells, trees_insert_of_ne m h v]; rfl

/-- Deallocate address `a` from memory `m`. -/
def free (m : Mem) (a : ℕ) : Mem where
  trees := fun b => if b = a then none else m.trees b
  finite := by
    refine m.finite.subset ?_
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    by_cases hba : b = a
    · simp [hba] at hb
    · simpa [hba] using hb

/-- Deallocate a list of addresses from memory `m`. -/
def freeList (m : Mem) : List ℕ → Mem
  | [] => m
  | a :: as => (m.free a).freeList as

@[simp] theorem freeList_nil (m : Mem) : m.freeList [] = m := by rfl

@[simp] theorem freeList_cons (m : Mem) (a : ℕ) (as : List ℕ) :
    m.freeList (a :: as) = (m.free a).freeList as := by rfl

@[simp] theorem trees_free_self (m : Mem) (a : ℕ) : (m.free a).trees a = none := by
  change (if a = a then none else m.trees a) = none; simp

@[simp] theorem trees_free_of_ne (m : Mem) {a b : ℕ} (h : b ≠ a) :
    (m.free a).trees b = m.trees b := by
  change (if b = a then none else m.trees b) = m.trees b; simp [h]

@[simp] theorem cells_free_self (m : Mem) (a : ℕ) : (m.free a).cells a = none := by
  rw [cells, trees_free_self m a]; rfl

@[simp] theorem cells_free_of_ne (m : Mem) {a b : ℕ} (h : b ≠ a) :
    (m.free a).cells b = m.cells b := by
  rw [cells, trees_free_of_ne m h]; rfl

/-- Disjointness of two heap memories (no address is allocated in both). -/
def Disjoint (m1 m2 : Mem) : Prop :=
  ∀ a, m1.trees a = none ∨ m2.trees a = none

/-- Left-biased union of two heap memories (commutative on disjoint heaps). -/
def union (m1 m2 : Mem) : Mem where
  trees := fun a => match m1.trees a with | some t => some t | none => m2.trees a
  finite := by
    refine (m1.finite.union m2.finite).subset ?_
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha
    cases h1 : m1.trees a with
    | some t => exact Or.inl (by simp [h1])
    | none => simp only [h1] at ha; exact Or.inr ha

/-- Tree lookup in a memory union. -/
theorem trees_union (m1 m2 : Mem) (a : ℕ) :
    (union m1 m2).trees a =
      match m1.trees a with | some t => some t | none => m2.trees a := by rfl

/-- Scalar cell lookup in a memory union. -/
theorem cells_union (m1 m2 : Mem) (a : ℕ) :
    (union m1 m2).cells a =
      match m1.trees a with
      | some t => t.toVal?
      | none => m2.cells a := by
  unfold cells
  rw [trees_union]
  cases m1.trees a <;> simp

theorem disjoint_symm {m1 m2 : Mem} (h : Disjoint m1 m2) : Disjoint m2 m1 :=
  fun a => (h a).symm

/-- If two heaps are disjoint and `m1` holds a tree at `a`, then `a` is unallocated in `m2`. -/
theorem Disjoint.trees_eq_none_of_some {m1 m2 : Mem} (hd : Disjoint m1 m2) {a : ℕ} {t : MTree}
    (h : m1.trees a = some t) : m2.trees a = none := by
  rcases hd a with h1 | h2
  · rw [h] at h1; cases h1
  · exact h2

/-- If two heaps are disjoint and `m1` holds a value at `a`, then `a` is unallocated in `m2`. -/
theorem Disjoint.cells_eq_none_of_some {m1 m2 : Mem} (hd : Disjoint m1 m2) {a : ℕ} {v : Val}
    (h : m1.cells a = some v) : m2.cells a = none := by
  have ht := hd.trees_eq_none_of_some (trees_eq_of_cells_eq_some h)
  exact cells_eq_none_of_trees_eq_none ht

theorem disjoint_empty_left (m : Mem) : Disjoint empty m := by
  cases m; exact fun _ => Or.inl rfl

theorem disjoint_empty_right (m : Mem) : Disjoint m empty := by
  cases m; exact fun _ => Or.inr rfl

@[simp] theorem union_empty_left (m : Mem) : union empty m = m := by
  cases m; ext a; simp [union]

@[simp] theorem union_empty_right (m : Mem) : union m empty = m := by
  ext a; simp only [union]; cases m.trees a <;> rfl

theorem union_comm {m1 m2 : Mem} (h : Disjoint m1 m2) : union m1 m2 = union m2 m1 := by
  ext a
  simp only [union]
  rcases h a with h1 | h2
  · rw [h1]; cases m2.trees a <;> rfl
  · rw [h2]; cases m1.trees a <;> rfl

theorem union_assoc (m1 m2 m3 : Mem) : union (union m1 m2) m3 = union m1 (union m2 m3) := by
  ext a
  simp only [union]
  cases m1.trees a <;> rfl

theorem disjoint_union_left {m1 m2 m3 : Mem} :
    Disjoint (union m1 m2) m3 ↔ Disjoint m1 m3 ∧ Disjoint m2 m3 := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rcases h a with h12 | h3
      · simp only [union] at h12
        cases h1 : m1.trees a with
        | none => exact Or.inl rfl
        | some v => simp [h1] at h12
      · exact Or.inr h3
    · rcases h a with h12 | h3
      · simp only [union] at h12
        cases h1 : m1.trees a with
        | none => simp only [h1] at h12; exact Or.inl h12
        | some v => simp [h1] at h12
      · exact Or.inr h3
  · rintro ⟨h1, h2⟩ a
    rcases h1 a with hm1 | hm3
    · rcases h2 a with hm2 | hm3'
      · left; simp [union, hm1, hm2]
      · exact Or.inr hm3'
    · exact Or.inr hm3

theorem disjoint_union_right {m1 m2 m3 : Mem} :
    Disjoint m1 (union m2 m3) ↔ Disjoint m1 m2 ∧ Disjoint m1 m3 := by
  constructor
  · intro h
    have h' := disjoint_union_left.mp (disjoint_symm h)
    exact ⟨disjoint_symm h'.1, disjoint_symm h'.2⟩
  · rintro ⟨h1, h2⟩
    exact disjoint_symm (disjoint_union_left.mpr ⟨disjoint_symm h1, disjoint_symm h2⟩)

theorem disjoint_singleton_left {a : ℕ} {v : Val} {m : Mem} :
    Disjoint (singleton a v) m ↔ m.trees a = none := by
  constructor
  · intro h
    rcases h a with hs | hm
    · simp at hs
    · exact hm
  · intro hm b
    by_cases hba : b = a
    · subst hba; exact Or.inr hm
    · exact Or.inl (trees_singleton_of_ne hba v)

theorem union_singleton_eq_insert {a : ℕ} {v : Val} {m : Mem} :
    union (singleton a v) m = m.insert a v := by
  ext b
  by_cases hba : b = a
  · subst hba; simp [union]
  · simp [union, hba]

theorem trees_union_of_left {m1 m2 : Mem} {a : ℕ} {t : MTree} (h : m1.trees a = some t) :
    (union m1 m2).trees a = some t := by
  simp [union, h]

theorem trees_union_of_right {m1 m2 : Mem} (hd : Disjoint m1 m2) {a : ℕ} {t : MTree}
    (h : m2.trees a = some t) : (union m1 m2).trees a = some t := by
  rw [union_comm hd]; exact trees_union_of_left h

theorem cells_union_of_left {m1 m2 : Mem} {a : ℕ} {v : Val} (h : m1.cells a = some v) :
    (union m1 m2).cells a = some v := by
  exact cells_eq_some_iff.mpr (trees_union_of_left (trees_eq_of_cells_eq_some h))

theorem cells_union_of_right {m1 m2 : Mem} (hd : Disjoint m1 m2) {a : ℕ} {v : Val}
    (h : m2.cells a = some v) : (union m1 m2).cells a = some v := by
  rw [union_comm hd]; exact cells_union_of_left h

theorem insert_union_left {m1 m2 : Mem} {a : ℕ} {v : Val} (_h2 : m2.trees a = none) :
    (union m1 m2).insert a v = union (m1.insert a v) m2 := by
  ext b
  by_cases hba : b = a
  · subst hba; simp [union]
  · simp [union, hba]

theorem disjoint_insert_left {m1 m2 : Mem} {a : ℕ} {v : Val}
    (hd : Disjoint m1 m2) (h2 : m2.trees a = none) : Disjoint (m1.insert a v) m2 := by
  intro b
  by_cases hba : b = a
  · subst hba; exact Or.inr h2
  · simpa [hba] using hd b

theorem free_union_singleton {a : ℕ} {v : Val} {m : Mem} (hm : m.trees a = none) :
    (union (singleton a v) m).free a = m := by
  ext b
  by_cases hba : b = a
  · subst hba; simp [hm]
  · simp [union, hba]

theorem free_insert_of_none {m : Mem} {a : ℕ} {v : Val} (hm : m.trees a = none) :
    (m.insert a v).free a = m := by
  rw [← union_singleton_eq_insert, free_union_singleton hm]

/-- Because every heap has a finite allocated domain, a fresh unallocated address always exists. -/
theorem exists_fresh (m : Mem) : ∃ a : ℕ, m.trees a = none := by
  have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  have hdiff : ((Set.univ : Set ℕ) \ { a : ℕ | m.trees a ≠ none }).Infinite :=
    hinf.sdiff m.finite
  obtain ⟨a, _, ha⟩ := hdiff.nonempty
  simp only [Set.mem_ofPred_eq, not_not] at ha
  exact ⟨a, ha⟩

end Mem

end Papers.arxiv_2308_15567
