module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Logic.Intuitionistic.Modal.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Prefix-Free 4-Bit Block Encoding of Intuitionistic Modal Formulas

Canonical prefix-free binary encoding (`List Bool`) of `IntModalFormula ℕ` using fixed 4-bit block
codes (`botCode`, `andCode`, `orCode`, `impCode`, `diaCode`, `boxCode`, `varHeadCode`, `varEndCode`,
`bit0Code`, `bit1Code`), prefix-free parsing (`parseIntModalFormula`), injectivity, linear length
equivalence with `IntModalFormula.symbolLength`, specialization to the positive one-variable
fragment `PosOneVarFormula`, and reusable `ArrayMachine` (`ComputableInPolyTime`) primitives on
4-bit blocks.

Formalization infrastructure for Mikhail Rybakov and Dmitry Shkatov,
*On algorithmic expressivity of finite-variable fragments of intuitionistic modal logics*
(`main.tex`, `arXiv:2306.15202v1`, CC0 1.0).

## Main declarations

- **4-bit block alphabet and variable codes**:
  - `botCode`, `andCode`, `orCode`, `impCode`, `diaCode`, `boxCode`, `varHeadCode`, `varEndCode`,
    `bit0Code`, `bit1Code`, `blockCode`, `blockCode_injective`,
    `encodeVarBits`, `encodeVar`, `encodeVarBits_injective`, `encodeVar_pow_two`.
- **Formula encoding, length equivalence, and prefix-free parser**:
  - `encodeIntModalFormula`, `length_encodeIntModalFormula_mod_four`,
    `symbolLength_le_length_encodeIntModalFormula`, `length_encodeIntModalFormula_le`,
    `parseIntModalFormula`, `parseIntModalFormula_encodeIntModalFormula`,
    `parseIntModalFormula_eq_some_iff`, `encodeIntModalFormula_prefix_free`,
    `encodeIntModalFormula_injective`.
- **Positive one-variable fragment encoding**:
  - `PosOneVarFormula`, `encodePosOneVarFormula`, `encodePosOneVarFormula_injective`.
- **`ArrayMachine` (`ComputableInPolyTime`) primitives on `List Bool`**:
  - `numBlocks`, `blockAt`, `blockEqCode`, `block4Eq`, `blockSliceEq`, `blockSlice`, `varEndPos`,
    `pow2BinaryBlocks`, `computableInPolyTime_list_getD`, `computableInPolyTime_numBlocks`,
    `computableInPolyTime_blockAt`, `computableInPolyTime_blockEqCode`,
    `computableInPolyTime_block4Eq`, `computableInPolyTime_blockSliceEq`,
    `computableInPolyTime_blockSlice`, `computableInPolyTime_varEndPos`,
    `computableInPolyTime_pow2BinaryBlocks`.

## Source correspondence

- `main.tex` (`\label{sec:prelim}`, lines 140–153): binary-encoded
  formula length $|\varphi|$ (`IntModalFormula.symbolLength`) and linear equivalence with
  `encodeIntModalFormula`.
- `main.tex` (`\label{sec:embedding}`, lines 240–275, 665–752):
  canonical binary representation `encodeIntModalFormula` and `encodePosOneVarFormula` for
  polynomial-time embeddings into the positive one-variable fragment.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15202

open Computability PaperLib.IntuitionisticModal

/-! ### 4-bit block codes -/

/-- 4-bit block code for falsum `⊥` (`0000`). -/
@[expose] def botCode : List Bool := [false, false, false, false]

/-- 4-bit block code for conjunction `∧` (`0001`). -/
@[expose] def andCode : List Bool := [false, false, false, true]

/-- 4-bit block code for disjunction `∨` (`0010`). -/
@[expose] def orCode : List Bool := [false, false, true, false]

/-- 4-bit block code for implication `→` (`0011`). -/
@[expose] def impCode : List Bool := [false, false, true, true]

/-- 4-bit block code for possibility `◇` (`0100`). -/
@[expose] def diaCode : List Bool := [false, true, false, false]

/-- 4-bit block code for necessity `□` (`0101`). -/
@[expose] def boxCode : List Bool := [false, true, false, true]

/-- 4-bit block code opening a variable index (`0110`). -/
@[expose] def varHeadCode : List Bool := [false, true, true, false]

/-- 4-bit block code closing a variable index (`0111`). -/
@[expose] def varEndCode : List Bool := [false, true, true, true]

/-- 4-bit block code for variable binary digit `0` (`1000`). -/
@[expose] def bit0Code : List Bool := [true, false, false, false]

/-- 4-bit block code for variable binary digit `1` (`1001`). -/
@[expose] def bit1Code : List Bool := [true, false, false, true]

lemma botCode_def : botCode = [false, false, false, false] := rfl
lemma andCode_def : andCode = [false, false, false, true] := rfl
lemma orCode_def : orCode = [false, false, true, false] := rfl
lemma impCode_def : impCode = [false, false, true, true] := rfl
lemma diaCode_def : diaCode = [false, true, false, false] := rfl
lemma boxCode_def : boxCode = [false, true, false, true] := rfl
lemma varHeadCode_def : varHeadCode = [false, true, true, false] := rfl
lemma varEndCode_def : varEndCode = [false, true, true, true] := rfl
lemma bit0Code_def : bit0Code = [true, false, false, false] := rfl
lemma bit1Code_def : bit1Code = [true, false, false, true] := rfl

@[simp, grind =] lemma length_botCode : botCode.length = 4 := rfl
@[simp, grind =] lemma length_andCode : andCode.length = 4 := rfl
@[simp, grind =] lemma length_orCode : orCode.length = 4 := rfl
@[simp, grind =] lemma length_impCode : impCode.length = 4 := rfl
@[simp, grind =] lemma length_diaCode : diaCode.length = 4 := rfl
@[simp, grind =] lemma length_boxCode : boxCode.length = 4 := rfl
@[simp, grind =] lemma length_varHeadCode : varHeadCode.length = 4 := rfl
@[simp, grind =] lemma length_varEndCode : varEndCode.length = 4 := rfl
@[simp, grind =] lemma length_bit0Code : bit0Code.length = 4 := rfl
@[simp, grind =] lemma length_bit1Code : bit1Code.length = 4 := rfl

/-- Canonical indexing of the ten 4-bit block codes (`0..9`). -/
@[expose] def blockCode : Fin 10 → List Bool
  | 0 => botCode
  | 1 => andCode
  | 2 => orCode
  | 3 => impCode
  | 4 => diaCode
  | 5 => boxCode
  | 6 => varHeadCode
  | 7 => varEndCode
  | 8 => bit0Code
  | 9 => bit1Code

lemma blockCode_def (k : Fin 10) :
    blockCode k = match k with
      | 0 => botCode | 1 => andCode | 2 => orCode | 3 => impCode | 4 => diaCode
      | 5 => boxCode | 6 => varHeadCode | 7 => varEndCode | 8 => bit0Code | 9 => bit1Code := by
  fin_cases k <;> rfl

@[simp, grind =] lemma blockCode_zero : blockCode 0 = botCode := rfl
@[simp, grind =] lemma blockCode_one : blockCode 1 = andCode := rfl
@[simp, grind =] lemma blockCode_two : blockCode 2 = orCode := rfl
@[simp, grind =] lemma blockCode_three : blockCode 3 = impCode := rfl
@[simp, grind =] lemma blockCode_four : blockCode 4 = diaCode := rfl
@[simp, grind =] lemma blockCode_five : blockCode 5 = boxCode := rfl
@[simp, grind =] lemma blockCode_six : blockCode 6 = varHeadCode := rfl
@[simp, grind =] lemma blockCode_seven : blockCode 7 = varEndCode := rfl
@[simp, grind =] lemma blockCode_eight : blockCode 8 = bit0Code := rfl
@[simp, grind =] lemma blockCode_nine : blockCode 9 = bit1Code := rfl

/-- Every block code `blockCode k` has length `4`. -/
@[simp, grind =] theorem length_blockCode (k : Fin 10) : (blockCode k).length = 4 := by
  fin_cases k <;> rfl

private def decodeBlockCode : List Bool → Option (Fin 10)
  | [false, false, false, false] => some 0
  | [false, false, false, true] => some 1
  | [false, false, true, false] => some 2
  | [false, false, true, true] => some 3
  | [false, true, false, false] => some 4
  | [false, true, false, true] => some 5
  | [false, true, true, false] => some 6
  | [false, true, true, true] => some 7
  | [true, false, false, false] => some 8
  | [true, false, false, true] => some 9
  | _ => none

private lemma decodeBlockCode_blockCode (k : Fin 10) : decodeBlockCode (blockCode k) = some k := by
  fin_cases k <;> rfl

private lemma decodeBlockCode_eq_some_iff {xs : List Bool} {k : Fin 10} :
    decodeBlockCode xs = some k ↔ xs = blockCode k := by
  constructor
  · intro h
    rcases xs with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩⟩
    all_goals simp only [decodeBlockCode] at h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
        (simp only [Option.some.injEq] at h; first | contradiction | (rcases h with rfl; rfl))
    · cases h
  · rintro rfl; exact decodeBlockCode_blockCode k

/-- The ten 4-bit block codes are pairwise distinct. -/
theorem blockCode_injective : Function.Injective blockCode := by
  intro i j h
  have hi := decodeBlockCode_blockCode i
  rw [h, decodeBlockCode_blockCode] at hi
  exact (Option.some.inj hi).symm

@[simp, grind =] lemma blockCode_inj {i j : Fin 10} : blockCode i = blockCode j ↔ i = j :=
  blockCode_injective.eq_iff

/-! ### Variable binary encoding and natural-number bit conversions -/

/-- Converts an LSB-first Boolean list into a natural number. -/
@[expose] def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (ofBits bs)

lemma ofBits_def (bs : List Bool) :
    ofBits bs = match bs with | [] => 0 | b :: tl => Nat.bit b (ofBits tl) := by
  cases bs <;> rfl

@[simp, grind =] lemma ofBits_nil : ofBits [] = 0 := rfl
@[simp, grind =] lemma ofBits_cons (b : Bool) (bs : List Bool) :
    ofBits (b :: bs) = Nat.bit b (ofBits bs) := rfl

/-- Converting `p.bits` back via `ofBits` recovers `p`. -/
@[simp, grind =] theorem ofBits_bits (p : ℕ) : ofBits p.bits = p := by
  induction p using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit n b h, ofBits_cons, ih]

private lemma getLast?_bits_of_ne_zero {p : ℕ} (hp : p ≠ 0) : p.bits.getLast? = some true := by
  induction p using Nat.binaryRec' with
  | zero => exact (hp rfl).elim
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    by_cases hn : n = 0
    · subst hn; simp [h rfl]
    · have hlast := ih hn
      have hne : n.bits ≠ [] := fun he ↦ by simp [he] at hlast
      simp [List.getLast?_cons, hlast]

private lemma bits_ofBits_of_getLast?_true {bs : List Bool} (hbs : bs.getLast? = some true) :
    (ofBits bs).bits = bs := by
  induction bs with
  | nil => simp at hbs
  | cons b tl ih =>
    cases tl with
    | nil =>
      have hb : b = true := by simpa using hbs
      subst hb; simp
    | cons c cs =>
      have htl : (c :: cs).getLast? = some true := by
        simpa [List.getLast?_cons] using hbs
      have hrec := ih htl
      have hne : ofBits (c :: cs) ≠ 0 := by
        intro hz
        rw [hz, Nat.zero_bits] at hrec
        cases hrec
      rw [ofBits_cons, Nat.bits_append_bit _ b (fun hz ↦ (hne hz).elim), hrec]

/-- Canonical 4-bit block encoding of a variable index `p : ℕ` (without delimiters):
`0` encodes as `bit0Code`, and `p > 0` encodes `p.bits` using `bit0Code` (`false`) and
`bit1Code` (`true`). -/
@[expose] def encodeVarBits (p : ℕ) : List Bool :=
  if p = 0 then bit0Code else p.bits.flatMap (fun b ↦ if b then bit1Code else bit0Code)

lemma encodeVarBits_def (p : ℕ) :
    encodeVarBits p =
      if p = 0 then bit0Code else p.bits.flatMap (fun b ↦ if b then bit1Code else bit0Code) :=
  rfl

@[simp, grind =] lemma encodeVarBits_zero : encodeVarBits 0 = bit0Code := rfl

/-- Evaluation of `encodeVarBits p` for nonzero `p`. -/
theorem encodeVarBits_of_ne_zero {p : ℕ} (hp : p ≠ 0) :
    encodeVarBits p = p.bits.flatMap (fun b ↦ if b then bit1Code else bit0Code) := by
  simp [encodeVarBits_def, hp]

/-- Exact bit length of `encodeVarBits p` in terms of `Nat.size p`. -/
theorem length_encodeVarBits (p : ℕ) : (encodeVarBits p).length = 4 * (Nat.size p).max 1 := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [encodeVarBits_of_ne_zero hp, List.length_flatMap]
    have hmap : p.bits.map (fun b ↦ (if b then bit1Code else bit0Code).length) =
        List.replicate p.bits.length 4 := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [List.length_map] at hi
      simp only [List.getElem_map, List.getElem_replicate]
      cases p.bits[i] <;> rfl
    rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm, Nat.size_eq_bits_len]
    have hge : 1 ≤ p.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hp)
    simp [Nat.max_eq_left hge]

/-- `encodeVarBits p` always has length divisible by `4`. -/
theorem length_encodeVarBits_mod_four (p : ℕ) : (encodeVarBits p).length % 4 = 0 := by
  rw [length_encodeVarBits, Nat.mul_mod_right]

/-- `encodeVarBits p` is always nonempty (at least `4` bits). -/
theorem four_le_length_encodeVarBits (p : ℕ) : 4 ≤ (encodeVarBits p).length := by
  rw [length_encodeVarBits]
  exact Nat.le_mul_of_pos_right 4 (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _))

/-- Binary bit list of `2 ^ n` in LSB-first order. -/
theorem bits_two_pow (n : ℕ) : (2 ^ n).bits = List.replicate n false ++ [true] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm, Nat.bit0_bits _ (pow_ne_zero n (by decide)), ih,
      List.replicate_succ, List.cons_append]

private lemma flatMap_replicate_false (n : ℕ) :
    (List.replicate n false).flatMap (fun b ↦ if b then bit1Code else bit0Code) =
      (List.replicate n bit0Code).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private lemma flatten_replicate_eq_range_flatMap (n : ℕ) (c : List Bool) :
    (List.replicate n c).flatten = (List.range n).flatMap (fun _ ↦ c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, ih]

/-- Formula for `encodeVarBits (2 ^ n)`. -/
theorem encodeVarBits_pow_two (n : ℕ) :
    encodeVarBits (2 ^ n) = (List.replicate n bit0Code).flatten ++ bit1Code := by
  rw [encodeVarBits_of_ne_zero (pow_ne_zero n (by decide)), bits_two_pow, List.flatMap_append,
    flatMap_replicate_false]
  simp

/-- Canonical 4-bit block encoding of a variable atom `var p`, bracketed by `varHeadCode` and
`varEndCode`. -/
@[expose] def encodeVar (p : ℕ) : List Bool :=
  varHeadCode ++ encodeVarBits p ++ varEndCode

lemma encodeVar_def (p : ℕ) : encodeVar p = varHeadCode ++ encodeVarBits p ++ varEndCode := rfl

/-- Exact bit length of `encodeVar p`. -/
theorem length_encodeVar (p : ℕ) : (encodeVar p).length = 4 * ((Nat.size p).max 1 + 2) := by
  rw [encodeVar_def, List.length_append, List.length_append, length_varHeadCode,
    length_encodeVarBits, length_varEndCode]
  omega

/-- Closed-form block decomposition of `encodeVar (2 ^ n)`. -/
theorem encodeVar_pow_two (n : ℕ) :
    encodeVar (2 ^ n) =
      varHeadCode ++ (List.replicate n bit0Code).flatten ++ bit1Code ++ varEndCode := by
  simp only [encodeVar_def, encodeVarBits_pow_two, List.append_assoc]

/-! ### Prefix-free formula encoding, length bounds, and parser -/

/-- Canonical prefix-free 4-bit block encoding of `IntModalFormula ℕ` in Polish prefix notation. -/
@[expose] def encodeIntModalFormula : IntModalFormula ℕ → List Bool
  | .var p => encodeVar p
  | .bot => botCode
  | .and φ ψ => andCode ++ encodeIntModalFormula φ ++ encodeIntModalFormula ψ
  | .or φ ψ => orCode ++ encodeIntModalFormula φ ++ encodeIntModalFormula ψ
  | .imp φ ψ => impCode ++ encodeIntModalFormula φ ++ encodeIntModalFormula ψ
  | .dia φ => diaCode ++ encodeIntModalFormula φ
  | .box φ => boxCode ++ encodeIntModalFormula φ

lemma encodeIntModalFormula_def (φ : IntModalFormula ℕ) :
    encodeIntModalFormula φ = match φ with
      | .var p => encodeVar p
      | .bot => botCode
      | .and a b => andCode ++ encodeIntModalFormula a ++ encodeIntModalFormula b
      | .or a b => orCode ++ encodeIntModalFormula a ++ encodeIntModalFormula b
      | .imp a b => impCode ++ encodeIntModalFormula a ++ encodeIntModalFormula b
      | .dia a => diaCode ++ encodeIntModalFormula a
      | .box a => boxCode ++ encodeIntModalFormula a := by
  cases φ <;> rfl

@[simp, grind =] lemma encodeIntModalFormula_var (p : ℕ) :
    encodeIntModalFormula (.var p) = encodeVar p := rfl
@[simp, grind =] lemma encodeIntModalFormula_bot :
    encodeIntModalFormula .bot = botCode := rfl
@[simp, grind =] lemma encodeIntModalFormula_and (φ ψ : IntModalFormula ℕ) :
    encodeIntModalFormula (φ.and ψ) =
      andCode ++ encodeIntModalFormula φ ++ encodeIntModalFormula ψ := rfl
@[simp, grind =] lemma encodeIntModalFormula_or (φ ψ : IntModalFormula ℕ) :
    encodeIntModalFormula (φ.or ψ) =
      orCode ++ encodeIntModalFormula φ ++ encodeIntModalFormula ψ := rfl
@[simp, grind =] lemma encodeIntModalFormula_imp (φ ψ : IntModalFormula ℕ) :
    encodeIntModalFormula (φ.imp ψ) =
      impCode ++ encodeIntModalFormula φ ++ encodeIntModalFormula ψ := rfl
@[simp, grind =] lemma encodeIntModalFormula_dia (φ : IntModalFormula ℕ) :
    encodeIntModalFormula φ.dia = diaCode ++ encodeIntModalFormula φ := rfl
@[simp, grind =] lemma encodeIntModalFormula_box (φ : IntModalFormula ℕ) :
    encodeIntModalFormula φ.box = boxCode ++ encodeIntModalFormula φ := rfl

/-- Every encoded formula has bit length divisible by `4`. -/
theorem length_encodeIntModalFormula_mod_four (φ : IntModalFormula ℕ) :
    (encodeIntModalFormula φ).length % 4 = 0 := by
  induction φ with
  | var p => rw [encodeIntModalFormula_var, length_encodeVar, Nat.mul_mod_right]
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [encodeIntModalFormula_and, encodeIntModalFormula_or, encodeIntModalFormula_imp,
      List.length_append, length_andCode, length_orCode, length_impCode]
    omega
  | dia _ ih | box _ ih =>
    simp only [encodeIntModalFormula_dia, encodeIntModalFormula_box, List.length_append,
      length_diaCode, length_boxCode]
    omega

/-- Stronger linear lower bound: `4 * φ.symbolLength ≤ (encodeIntModalFormula φ).length`. -/
theorem four_mul_symbolLength_le_length_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    4 * φ.symbolLength ≤ (encodeIntModalFormula φ).length := by
  induction φ with
  | var p =>
    rw [encodeIntModalFormula_var, length_encodeVar, IntModalFormula.symbolLength_var]
    omega
  | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [encodeIntModalFormula_and, encodeIntModalFormula_or, encodeIntModalFormula_imp,
      List.length_append, length_andCode, length_orCode, length_impCode,
      IntModalFormula.symbolLength_and, IntModalFormula.symbolLength_or,
      IntModalFormula.symbolLength_imp]
    omega
  | dia _ ih | box _ ih =>
    simp only [encodeIntModalFormula_dia, encodeIntModalFormula_box, List.length_append,
      length_diaCode, length_boxCode, IntModalFormula.symbolLength_dia,
      IntModalFormula.symbolLength_box]
    omega

/-- Linear lower bound: `φ.symbolLength ≤ (encodeIntModalFormula φ).length`. -/
theorem symbolLength_le_length_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    φ.symbolLength ≤ (encodeIntModalFormula φ).length :=
  Nat.le_trans (by omega) (four_mul_symbolLength_le_length_encodeIntModalFormula φ)

/-- Every encoded formula has at least `4` bits. -/
theorem four_le_length_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    4 ≤ (encodeIntModalFormula φ).length :=
  Nat.le_trans (by have := φ.symbolLength_pos; omega)
    (four_mul_symbolLength_le_length_encodeIntModalFormula φ)

/-- Linear upper bound: `(encodeIntModalFormula φ).length ≤ 6 * φ.symbolLength`. -/
theorem length_encodeIntModalFormula_le (φ : IntModalFormula ℕ) :
    (encodeIntModalFormula φ).length ≤ 6 * φ.symbolLength := by
  induction φ with
  | var p =>
    rw [encodeIntModalFormula_var, length_encodeVar, IntModalFormula.symbolLength_var]
    have hge : 1 ≤ (Nat.size p).max 1 := Nat.le_max_right _ _
    omega
  | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [encodeIntModalFormula_and, encodeIntModalFormula_or, encodeIntModalFormula_imp,
      List.length_append, length_andCode, length_orCode, length_impCode,
      IntModalFormula.symbolLength_and, IntModalFormula.symbolLength_or,
      IntModalFormula.symbolLength_imp]
    omega
  | dia _ ih | box _ ih =>
    simp only [encodeIntModalFormula_dia, encodeIntModalFormula_box, List.length_append,
      length_diaCode, length_boxCode, IntModalFormula.symbolLength_dia,
      IntModalFormula.symbolLength_box]
    omega

private def parseVarBitsAux : List Bool → Option (List Bool × List Bool)
  | b₀ :: b₁ :: b₂ :: b₃ :: rest =>
    match decodeBlockCode [b₀, b₁, b₂, b₃] with
    | some 8 => (parseVarBitsAux rest).map fun p ↦ (false :: p.1, p.2)
    | some 9 => (parseVarBitsAux rest).map fun p ↦ (true :: p.1, p.2)
    | some 7 => some ([], rest)
    | _ => none
  | _ => none

private lemma parseVarBitsAux_flatMap (bs rest : List Bool) :
    parseVarBitsAux (bs.flatMap (fun b ↦ if b then bit1Code else bit0Code) ++ varEndCode ++ rest) =
      some (bs, rest) := by
  induction bs with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append]
    change parseVarBitsAux (false :: true :: true :: true :: rest) = some ([], rest)
    rfl
  | cons b tl ih =>
    cases b
    · change parseVarBitsAux (true :: false :: false :: false ::
          (tl.flatMap (fun b ↦ if b then bit1Code else bit0Code) ++ varEndCode ++ rest)) =
        some (false :: tl, rest)
      unfold parseVarBitsAux
      rw [show decodeBlockCode [true, false, false, false] = some 8 from rfl, ih]
      rfl
    · change parseVarBitsAux (true :: false :: false :: true ::
          (tl.flatMap (fun b ↦ if b then bit1Code else bit0Code) ++ varEndCode ++ rest)) =
        some (true :: tl, rest)
      unfold parseVarBitsAux
      rw [show decodeBlockCode [true, false, false, true] = some 9 from rfl, ih]
      rfl

private lemma parseVarBitsAux_step_imp {b₀ b₁ b₂ b₃ : Bool} {tail bs rest : List Bool} {bit : Bool}
    {c : List Bool}
    (hc : [b₀, b₁, b₂, b₃] = c)
    (hbit : (if bit then bit1Code else bit0Code) = c)
    (ih : ∀ {bs' rest'}, parseVarBitsAux tail = some (bs', rest') →
      tail = bs'.flatMap (fun b ↦ if b then bit1Code else bit0Code) ++ varEndCode ++ rest')
    (h : ((parseVarBitsAux tail).map fun p ↦ (bit :: p.1, p.2)) = some (bs, rest)) :
    b₀ :: b₁ :: b₂ :: b₃ :: tail =
      bs.flatMap (fun b ↦ if b then bit1Code else bit0Code) ++ varEndCode ++ rest := by
  rcases hsub : parseVarBitsAux tail with _ | ⟨bs', rest'⟩
  · rw [hsub] at h; simp at h
  · rw [hsub, Option.map_some] at h
    have hp := Prod.mk.inj (Option.some.inj h)
    obtain rfl : bs = bit :: bs' := hp.1.symm
    obtain rfl : rest = rest' := hp.2.symm
    change [b₀, b₁, b₂, b₃] ++ tail = _
    rw [hc, ← hbit, ih hsub, List.flatMap_cons]
    simp only [List.append_assoc]

private lemma parseVarBitsAux_eq_some_imp :
    ∀ {L bs rest : List Bool}, parseVarBitsAux L = some (bs, rest) →
      L = bs.flatMap (fun b ↦ if b then bit1Code else bit0Code) ++ varEndCode ++ rest
  | b₀ :: b₁ :: b₂ :: b₃ :: tail, bs, rest, h => by
    unfold parseVarBitsAux at h
    rcases hd : decodeBlockCode [b₀, b₁, b₂, b₃] with _ | k
    · rw [hd] at h; simp at h
    · have hblk : [b₀, b₁, b₂, b₃] = blockCode k := decodeBlockCode_eq_some_iff.mp hd
      rw [hd] at h
      fin_cases k
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · dsimp only at h
        have hp := Prod.mk.inj (Option.some.inj h)
        obtain rfl : bs = [] := hp.1.symm
        obtain rfl : tail = rest := hp.2
        change [b₀, b₁, b₂, b₃] ++ tail = _
        rw [hblk, show blockCode ⟨7, by decide⟩ = varEndCode from rfl, List.flatMap_nil,
          List.nil_append]
      · exact parseVarBitsAux_step_imp hblk rfl (fun h' ↦ parseVarBitsAux_eq_some_imp h') h
      · exact parseVarBitsAux_step_imp hblk rfl (fun h' ↦ parseVarBitsAux_eq_some_imp h') h
  | [], _, _, h | [_], _, _, h | [_, _], _, _, h | [_, _, _], _, _, h => by
    simp [parseVarBitsAux] at h

private def parseVarBits (L : List Bool) : Option (ℕ × List Bool) :=
  match parseVarBitsAux L with
  | some (bs, rest) =>
    if bs = [false] ∨ bs.getLast? = some true then some (ofBits bs, rest) else none
  | none => none

private lemma parseVarBits_encodeVarBits (p : ℕ) (rest : List Bool) :
    parseVarBits (encodeVarBits p ++ varEndCode ++ rest) = some (p, rest) := by
  by_cases hp : p = 0
  · subst hp
    have haux : parseVarBitsAux (encodeVarBits 0 ++ varEndCode ++ rest) = some ([false], rest) := by
      have h := parseVarBitsAux_flatMap [false] rest
      simpa [encodeVarBits_zero] using h
    rw [parseVarBits, haux]
    simp
  · rw [encodeVarBits_of_ne_zero hp, parseVarBits, parseVarBitsAux_flatMap]
    simp [getLast?_bits_of_ne_zero hp]

private lemma parseVarBits_eq_some_imp {L : List Bool} {p : ℕ} {rest : List Bool}
    (h : parseVarBits L = some (p, rest)) : L = encodeVarBits p ++ varEndCode ++ rest := by
  unfold parseVarBits at h
  rcases haux : parseVarBitsAux L with _ | ⟨bs, r⟩
  · rw [haux] at h; cases h
  · rw [haux] at h
    dsimp only at h
    split_ifs at h with hvalid
    have hp := Prod.mk.inj (Option.some.inj h)
    obtain rfl : p = ofBits bs := hp.1.symm
    obtain rfl : rest = r := hp.2.symm
    have hL := parseVarBitsAux_eq_some_imp haux
    rcases hvalid with rfl | hlast
    · simpa [encodeVarBits_zero] using hL
    · have hbits := bits_ofBits_of_getLast?_true hlast
      have hne : ofBits bs ≠ 0 := by
        intro hz
        rw [hz, Nat.zero_bits] at hbits
        simp [← hbits] at hlast
      rw [encodeVarBits_of_ne_zero hne, hbits]
      exact hL

/-- `encodeVarBits` is injective on `ℕ`. -/
theorem encodeVarBits_injective : Function.Injective encodeVarBits := by
  intro p q h
  have hp := parseVarBits_encodeVarBits p []
  rw [h, parseVarBits_encodeVarBits] at hp
  exact (Prod.mk.inj (Option.some.inj hp)).1.symm

private def parseIntModalFormulaAux : ℕ → List Bool → Option (IntModalFormula ℕ × List Bool)
  | 0, _ => none
  | fuel + 1, b₀ :: b₁ :: b₂ :: b₃ :: rest =>
    match decodeBlockCode [b₀, b₁, b₂, b₃] with
    | some 0 => some (.bot, rest)
    | some 1 =>
      match parseIntModalFormulaAux fuel rest with
      | some (φ, r₁) =>
        match parseIntModalFormulaAux fuel r₁ with
        | some (ψ, r₂) => some (.and φ ψ, r₂)
        | none => none
      | none => none
    | some 2 =>
      match parseIntModalFormulaAux fuel rest with
      | some (φ, r₁) =>
        match parseIntModalFormulaAux fuel r₁ with
        | some (ψ, r₂) => some (.or φ ψ, r₂)
        | none => none
      | none => none
    | some 3 =>
      match parseIntModalFormulaAux fuel rest with
      | some (φ, r₁) =>
        match parseIntModalFormulaAux fuel r₁ with
        | some (ψ, r₂) => some (.imp φ ψ, r₂)
        | none => none
      | none => none
    | some 4 =>
      match parseIntModalFormulaAux fuel rest with
      | some (φ, r₁) => some (.dia φ, r₁)
      | none => none
    | some 5 =>
      match parseIntModalFormulaAux fuel rest with
      | some (φ, r₁) => some (.box φ, r₁)
      | none => none
    | some 6 =>
      match parseVarBits rest with
      | some (p, r₁) => some (.var p, r₁)
      | none => none
    | _ => none
  | _ + 1, _ => none

/-- Prefix-free parser for `encodeIntModalFormula`, returning `some (φ, rest)` if and only if the
input list equals `encodeIntModalFormula φ ++ rest`. -/
def parseIntModalFormula (L : List Bool) : Option (IntModalFormula ℕ × List Bool) :=
  parseIntModalFormulaAux L.length L

private lemma parseIntModalFormulaAux_encode (φ : IntModalFormula ℕ) (rest : List Bool) :
    ∀ fuel, φ.astSize ≤ fuel →
      parseIntModalFormulaAux fuel (encodeIntModalFormula φ ++ rest) = some (φ, rest) := by
  induction φ generalizing rest with
  | var p =>
    intro fuel hfuel
    cases fuel with
    | zero => rw [IntModalFormula.astSize_var] at hfuel; omega
    | succ f =>
      change parseIntModalFormulaAux (f + 1) (false :: true :: true :: false ::
          (encodeVarBits p ++ varEndCode ++ rest)) = some (.var p, rest)
      simp only [parseIntModalFormulaAux, show decodeBlockCode [false, true, true, false] = some 6
        from rfl, parseVarBits_encodeVarBits]
  | bot =>
    intro fuel hfuel
    cases fuel with
    | zero => rw [IntModalFormula.astSize_bot] at hfuel; omega
    | succ f =>
      change parseIntModalFormulaAux (f + 1) (false :: false :: false :: false :: rest) =
        some (.bot, rest)
      rfl
  | and a b iha ihb =>
    intro fuel hfuel
    cases fuel with
    | zero => rw [IntModalFormula.astSize_and] at hfuel; omega
    | succ f =>
      rw [IntModalFormula.astSize_and] at hfuel
      rw [encodeIntModalFormula_and, List.append_assoc, List.append_assoc]
      change parseIntModalFormulaAux (f + 1) (false :: false :: false :: true ::
          (encodeIntModalFormula a ++ (encodeIntModalFormula b ++ rest))) = some (a.and b, rest)
      simp only [parseIntModalFormulaAux, show decodeBlockCode [false, false, false, true] = some 1
        from rfl]
      rw [iha (encodeIntModalFormula b ++ rest) f (by omega)]
      dsimp only
      rw [ihb rest f (by omega)]
  | or a b iha ihb =>
    intro fuel hfuel
    cases fuel with
    | zero => rw [IntModalFormula.astSize_or] at hfuel; omega
    | succ f =>
      rw [IntModalFormula.astSize_or] at hfuel
      rw [encodeIntModalFormula_or, List.append_assoc, List.append_assoc]
      change parseIntModalFormulaAux (f + 1) (false :: false :: true :: false ::
          (encodeIntModalFormula a ++ (encodeIntModalFormula b ++ rest))) = some (a.or b, rest)
      simp only [parseIntModalFormulaAux, show decodeBlockCode [false, false, true, false] = some 2
        from rfl]
      rw [iha (encodeIntModalFormula b ++ rest) f (by omega)]
      dsimp only
      rw [ihb rest f (by omega)]
  | imp a b iha ihb =>
    intro fuel hfuel
    cases fuel with
    | zero => rw [IntModalFormula.astSize_imp] at hfuel; omega
    | succ f =>
      rw [IntModalFormula.astSize_imp] at hfuel
      rw [encodeIntModalFormula_imp, List.append_assoc, List.append_assoc]
      change parseIntModalFormulaAux (f + 1) (false :: false :: true :: true ::
          (encodeIntModalFormula a ++ (encodeIntModalFormula b ++ rest))) = some (a.imp b, rest)
      simp only [parseIntModalFormulaAux, show decodeBlockCode [false, false, true, true] = some 3
        from rfl]
      rw [iha (encodeIntModalFormula b ++ rest) f (by omega)]
      dsimp only
      rw [ihb rest f (by omega)]
  | dia a ih =>
    intro fuel hfuel
    cases fuel with
    | zero => rw [IntModalFormula.astSize_dia] at hfuel; omega
    | succ f =>
      rw [IntModalFormula.astSize_dia] at hfuel
      rw [encodeIntModalFormula_dia]
      change parseIntModalFormulaAux (f + 1) (false :: true :: false :: false ::
          (encodeIntModalFormula a ++ rest)) = some (a.dia, rest)
      simp only [parseIntModalFormulaAux, show decodeBlockCode [false, true, false, false] = some 4
        from rfl]
      rw [ih rest f (by omega)]
  | box a ih =>
    intro fuel hfuel
    cases fuel with
    | zero => rw [IntModalFormula.astSize_box] at hfuel; omega
    | succ f =>
      rw [IntModalFormula.astSize_box] at hfuel
      rw [encodeIntModalFormula_box]
      change parseIntModalFormulaAux (f + 1) (false :: true :: false :: true ::
          (encodeIntModalFormula a ++ rest)) = some (a.box, rest)
      simp only [parseIntModalFormulaAux, show decodeBlockCode [false, true, false, true] = some 5
        from rfl]
      rw [ih rest f (by omega)]

private lemma parseBinary_eq_some_imp {fuel : ℕ} {b₀ b₁ b₂ b₃ : Bool} {tail : List Bool}
    {c : List Bool} {mk : IntModalFormula ℕ → IntModalFormula ℕ → IntModalFormula ℕ}
    (hmk : ∀ a b, encodeIntModalFormula (mk a b) =
      c ++ encodeIntModalFormula a ++ encodeIntModalFormula b)
    (hc : [b₀, b₁, b₂, b₃] = c)
    (ih : ∀ {L φ rest}, parseIntModalFormulaAux fuel L = some (φ, rest) →
      L = encodeIntModalFormula φ ++ rest)
    {φ : IntModalFormula ℕ} {rest : List Bool}
    (h : (match parseIntModalFormulaAux fuel tail with
      | some (a, r₁) => match parseIntModalFormulaAux fuel r₁ with
        | some (b, r₂) => some (mk a b, r₂) | none => none
      | none => none) = some (φ, rest)) :
    b₀ :: b₁ :: b₂ :: b₃ :: tail = encodeIntModalFormula φ ++ rest := by
  rcases h₁ : parseIntModalFormulaAux fuel tail with _ | ⟨a, r₁⟩
  · rw [h₁] at h; simp at h
  · rw [h₁] at h
    dsimp only at h
    rcases h₂ : parseIntModalFormulaAux fuel r₁ with _ | ⟨b, r₂⟩
    · rw [h₂] at h; simp at h
    · rw [h₂] at h
      have hp := Prod.mk.inj (Option.some.inj h)
      obtain rfl : φ = mk a b := hp.1.symm
      obtain rfl : rest = r₂ := hp.2.symm
      change [b₀, b₁, b₂, b₃] ++ tail = _
      rw [hc, ih h₁, ih h₂, hmk, List.append_assoc, List.append_assoc]

private lemma parseUnary_eq_some_imp {fuel : ℕ} {b₀ b₁ b₂ b₃ : Bool} {tail : List Bool}
    {c : List Bool} {mk : IntModalFormula ℕ → IntModalFormula ℕ}
    (hmk : ∀ a, encodeIntModalFormula (mk a) = c ++ encodeIntModalFormula a)
    (hc : [b₀, b₁, b₂, b₃] = c)
    (ih : ∀ {L φ rest}, parseIntModalFormulaAux fuel L = some (φ, rest) →
      L = encodeIntModalFormula φ ++ rest)
    {φ : IntModalFormula ℕ} {rest : List Bool}
    (h : (match parseIntModalFormulaAux fuel tail with
      | some (a, r₁) => some (mk a, r₁) | none => none) = some (φ, rest)) :
    b₀ :: b₁ :: b₂ :: b₃ :: tail = encodeIntModalFormula φ ++ rest := by
  rcases h₁ : parseIntModalFormulaAux fuel tail with _ | ⟨a, r₁⟩
  · rw [h₁] at h; simp at h
  · rw [h₁] at h
    have hp := Prod.mk.inj (Option.some.inj h)
    obtain rfl : φ = mk a := hp.1.symm
    obtain rfl : rest = r₁ := hp.2.symm
    change [b₀, b₁, b₂, b₃] ++ tail = _
    rw [hc, ih h₁, hmk, List.append_assoc]

private lemma parseIntModalFormulaAux_eq_some_imp :
    ∀ {fuel : ℕ} {L : List Bool} {φ : IntModalFormula ℕ} {rest : List Bool},
      parseIntModalFormulaAux fuel L = some (φ, rest) → L = encodeIntModalFormula φ ++ rest
  | 0, _, _, _, h => by simp [parseIntModalFormulaAux] at h
  | fuel + 1, b₀ :: b₁ :: b₂ :: b₃ :: tail, φ, rest, h => by
    unfold parseIntModalFormulaAux at h
    rcases hd : decodeBlockCode [b₀, b₁, b₂, b₃] with _ | k
    · rw [hd] at h; simp at h
    · have hblk : [b₀, b₁, b₂, b₃] = blockCode k := decodeBlockCode_eq_some_iff.mp hd
      rw [hd] at h
      fin_cases k
      · dsimp only at h
        have hp := Prod.mk.inj (Option.some.inj h)
        obtain rfl : φ = .bot := hp.1.symm
        obtain rfl : tail = rest := hp.2
        change [b₀, b₁, b₂, b₃] ++ tail = _
        rw [hblk, show blockCode ⟨0, by decide⟩ = botCode from rfl, encodeIntModalFormula_bot]
      · exact parseBinary_eq_some_imp encodeIntModalFormula_and hblk
          (fun h' ↦ parseIntModalFormulaAux_eq_some_imp h') h
      · exact parseBinary_eq_some_imp encodeIntModalFormula_or hblk
          (fun h' ↦ parseIntModalFormulaAux_eq_some_imp h') h
      · exact parseBinary_eq_some_imp encodeIntModalFormula_imp hblk
          (fun h' ↦ parseIntModalFormulaAux_eq_some_imp h') h
      · exact parseUnary_eq_some_imp encodeIntModalFormula_dia hblk
          (fun h' ↦ parseIntModalFormulaAux_eq_some_imp h') h
      · exact parseUnary_eq_some_imp encodeIntModalFormula_box hblk
          (fun h' ↦ parseIntModalFormulaAux_eq_some_imp h') h
      · dsimp only at h hblk
        rcases h₁ : parseVarBits tail with _ | ⟨p, r₁⟩
        · rw [h₁] at h; simp at h
        · rw [h₁] at h
          have hp := Prod.mk.inj (Option.some.inj h)
          obtain rfl : φ = .var p := hp.1.symm
          obtain rfl : rest = r₁ := hp.2.symm
          change [b₀, b₁, b₂, b₃] ++ tail = _
          rw [hblk, show blockCode ⟨6, by decide⟩ = varHeadCode from rfl,
            parseVarBits_eq_some_imp h₁, encodeIntModalFormula_var, encodeVar_def]
          simp only [List.append_assoc]
      · simp at h
      · simp at h
      · simp at h
  | _ + 1, [], _, _, h | _ + 1, [_], _, _, h
  | _ + 1, [_, _], _, _, h | _ + 1, [_, _, _], _, _, h => by
    simp [parseIntModalFormulaAux] at h

/-- Round-trip property of `parseIntModalFormula` on encoded formulas with an arbitrary suffix. -/
@[simp, grind =] theorem parseIntModalFormula_encodeIntModalFormula (φ : IntModalFormula ℕ)
    (rest : List Bool) :
    parseIntModalFormula (encodeIntModalFormula φ ++ rest) = some (φ, rest) := by
  unfold parseIntModalFormula
  refine parseIntModalFormulaAux_encode φ rest _ ?_
  have hle : φ.astSize ≤ (encodeIntModalFormula φ).length :=
    φ.astSize_le_symbolLength.trans (symbolLength_le_length_encodeIntModalFormula φ)
  rw [List.length_append]
  omega

/-- Round-trip property of `parseIntModalFormula` on an encoded formula with no trailing suffix. -/
@[simp, grind =] theorem parseIntModalFormula_encodeIntModalFormula_self (φ : IntModalFormula ℕ) :
    parseIntModalFormula (encodeIntModalFormula φ) = some (φ, []) := by
  simpa using parseIntModalFormula_encodeIntModalFormula φ []

/-- Exact characterization of `parseIntModalFormula L = some (φ, rest)`. -/
theorem parseIntModalFormula_eq_some_iff {L : List Bool} {φ : IntModalFormula ℕ}
    {rest : List Bool} :
    parseIntModalFormula L = some (φ, rest) ↔ L = encodeIntModalFormula φ ++ rest :=
  ⟨fun h ↦ parseIntModalFormulaAux_eq_some_imp h,
   fun h ↦ h ▸ parseIntModalFormula_encodeIntModalFormula φ rest⟩

/-- Prefix-freeness of `encodeIntModalFormula`: if two encoded formulas with trailing suffixes
agree, then both the formulas and the suffixes agree. -/
theorem encodeIntModalFormula_prefix_free {φ ψ : IntModalFormula ℕ} {r₁ r₂ : List Bool}
    (h : encodeIntModalFormula φ ++ r₁ = encodeIntModalFormula ψ ++ r₂) :
    φ = ψ ∧ r₁ = r₂ := by
  have hp := parseIntModalFormula_encodeIntModalFormula φ r₁
  rw [h, parseIntModalFormula_encodeIntModalFormula] at hp
  have heq := Prod.mk.inj (Option.some.inj hp)
  exact ⟨heq.1.symm, heq.2.symm⟩

/-- `encodeIntModalFormula` is injective. -/
theorem encodeIntModalFormula_injective : Function.Injective encodeIntModalFormula := by
  intro φ ψ h
  have hpf : encodeIntModalFormula φ ++ [] = encodeIntModalFormula ψ ++ [] := by simpa using h
  exact (encodeIntModalFormula_prefix_free hpf).1

/-! ### Positive one-variable fragment subtype -/

/-- Subtype of positive intuitionistic modal formulas over at most the variable `0 : ℕ`. -/
abbrev PosOneVarFormula : Type :=
  {ψ : IntModalFormula ℕ // ψ.IsPositive ∧ ψ.vars ⊆ {0}}

/-- Canonical binary encoding of `PosOneVarFormula` via `encodeIntModalFormula`. -/
@[expose] def encodePosOneVarFormula : PosOneVarFormula → List Bool :=
  encodeIntModalFormula ∘ Subtype.val

lemma encodePosOneVarFormula_def (ψ : PosOneVarFormula) :
    encodePosOneVarFormula ψ = encodeIntModalFormula ψ.1 := rfl

@[simp, grind =] lemma encodePosOneVarFormula_apply (ψ : PosOneVarFormula) :
    encodePosOneVarFormula ψ = encodeIntModalFormula ψ.1 := rfl

/-- `encodePosOneVarFormula` is injective. -/
theorem encodePosOneVarFormula_injective : Function.Injective encodePosOneVarFormula :=
  encodeIntModalFormula_injective.comp Subtype.val_injective

/-! ### Variable-index size bound for fresh variable generation -/

/-- Any variable occurring in `φ` has `Nat.size p ≤ φ.symbolLength`. -/
theorem size_le_symbolLength_of_mem_vars {φ : IntModalFormula ℕ} {p : ℕ} (hp : p ∈ φ.vars) :
    Nat.size p ≤ φ.symbolLength := by
  induction φ with
  | var q =>
    rw [IntModalFormula.vars_var, Finset.mem_singleton] at hp
    subst hp
    rw [IntModalFormula.symbolLength_var]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ 1)
  | bot => simp at hp
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    simp only [IntModalFormula.vars_and, IntModalFormula.vars_or, IntModalFormula.vars_imp,
      Finset.mem_union] at hp
    simp only [IntModalFormula.symbolLength_and, IntModalFormula.symbolLength_or,
      IntModalFormula.symbolLength_imp]
    rcases hp with h | h
    · exact Nat.le_trans (iha h) (by omega)
    · exact Nat.le_trans (ihb h) (by omega)
  | dia a ih | box a ih =>
    simp only [IntModalFormula.vars_dia, IntModalFormula.vars_box] at hp
    simp only [IntModalFormula.symbolLength_dia, IntModalFormula.symbolLength_box]
    exact Nat.le_trans (ih hp) (by omega)

/-- Any variable index `2 ^ n` with `φ.symbolLength ≤ n` is fresh for `φ`. -/
theorem pow_two_notMem_vars_of_symbolLength_le {φ : IntModalFormula ℕ} {n : ℕ}
    (hn : φ.symbolLength ≤ n) : 2 ^ n ∉ φ.vars := by
  intro hp
  have hs : Nat.size (2 ^ n) ≤ φ.symbolLength := size_le_symbolLength_of_mem_vars hp
  have hlt : 2 ^ n < 2 ^ Nat.size (2 ^ n) := Nat.lt_size_self (2 ^ n)
  have hpow : 2 ^ Nat.size (2 ^ n) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide) (hs.trans hn)
  omega

/-! ### Reusable `ArrayMachine` (`ComputableInPolyTime`) primitives on 4-bit blocks -/

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

/-- Computed-index bit read `(f x).getD (idx x) false` is polynomial-time computable. -/
theorem computableInPolyTime_list_getD {α αΓ : Type} {ea : α → List αΓ}
    {f : α → List Bool} {idx : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (idx x) false) :=
  (hf.prodMk hidx).comp Computability.computableInPolyTime_list_getD

/-- Number of complete 4-bit blocks in `L : List Bool`. -/
@[expose] def numBlocks (L : List Bool) : ℕ := L.length / 4

lemma numBlocks_def (L : List Bool) : numBlocks L = L.length / 4 := rfl

/-- On any encoded formula,
`4 * numBlocks (encodeIntModalFormula φ) = (encodeIntModalFormula φ).length`. -/
theorem four_mul_numBlocks_encodeIntModalFormula (φ : IntModalFormula ℕ) :
    4 * numBlocks (encodeIntModalFormula φ) = (encodeIntModalFormula φ).length := by
  rw [numBlocks_def]
  have hmod := length_encodeIntModalFormula_mod_four φ
  omega

/-- For `L = encodeIntModalFormula φ`, `2 ^ numBlocks L ∉ φ.vars`. -/
theorem pow_two_numBlocks_notMem_vars (φ : IntModalFormula ℕ) :
    2 ^ numBlocks (encodeIntModalFormula φ) ∉ φ.vars := by
  refine pow_two_notMem_vars_of_symbolLength_le ?_
  have h1 := four_mul_symbolLength_le_length_encodeIntModalFormula φ
  have h2 := four_mul_numBlocks_encodeIntModalFormula φ
  omega

/-- Computing `numBlocks L = L.length / 4` in unary is polynomial-time computable. -/
theorem computableInPolyTime_numBlocks :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit numBlocks :=
  ((computableInPolyTime_length (id : List Bool → List Bool)).prodMk (pconst 4)).comp
    computableInPolyTime_div_unary

/-- Extracts the 4-bit block at block index `i` of `L` (defaulting out-of-range bits to `false`). -/
@[expose] def blockAt (L : List Bool) (i : ℕ) : List Bool :=
  (List.range 4).map (fun t ↦ L.getD (4 * i + t) false)

lemma blockAt_def (L : List Bool) (i : ℕ) :
    blockAt L i = (List.range 4).map (fun t ↦ L.getD (4 * i + t) false) := rfl

@[simp, grind =] lemma length_blockAt (L : List Bool) (i : ℕ) : (blockAt L i).length = 4 := by
  simp [blockAt_def]

/-- When `L = A ++ B ++ C` with `A.length = 4 * i` and `B.length = 4`, `blockAt L i = B`. -/
theorem blockAt_append_eq {A B C : List Bool} {i : ℕ} (hA : A.length = 4 * i)
    (hB : B.length = 4) : blockAt (A ++ B ++ C) i = B := by
  refine List.ext_getElem (by simp [hB]) fun t ht _ ↦ ?_
  simp only [blockAt_def, List.getElem_map, List.getElem_range]
  have ht4 : t < 4 := by simpa using ht
  have hlt : 4 * i + t < (A ++ B ++ C).length := by simp [hA, hB]; omega
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_left (by simp [hA, hB]; omega),
    List.getElem_append_right (by omega)]
  simp [hA]

/-- Reading the 4-bit block `blockAt L i` is polynomial-time computable. -/
theorem computableInPolyTime_blockAt :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ blockAt p.1 p.2) := by
  have hidx : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ 4 * q.1.2 + q.2) :=
    ((((pconst 4).prodMk (pfst.comp psnd)).comp computableInPolyTime_mul_unary).prodMk psnd).comp
      computableInPolyTime_add_unary
  exact (pconst 4).build_bool_list
    (computableInPolyTime_list_getD (pfst.comp pfst) hidx)

/-- Tests whether `L` has a complete 4-bit block at index `i` equal to `c` (`c.length = 4`). -/
@[expose] def blockEqCode (L : List Bool) (i : ℕ) (c : List Bool) : Bool :=
  decide (4 * i + 4 ≤ L.length) && decide (c.length = 4) &&
    (List.range 4).all (fun t ↦ L.getD (4 * i + t) false == c.getD t false)

lemma blockEqCode_def (L : List Bool) (i : ℕ) (c : List Bool) :
    blockEqCode L i c =
      (decide (4 * i + 4 ≤ L.length) && decide (c.length = 4) &&
        (List.range 4).all (fun t ↦ L.getD (4 * i + t) false == c.getD t false)) := rfl

/-- Characterization of `blockEqCode L i c = true`. -/
theorem blockEqCode_eq_true_iff {L : List Bool} {i : ℕ} {c : List Bool} (hc : c.length = 4) :
    blockEqCode L i c = true ↔ 4 * i + 4 ≤ L.length ∧ blockAt L i = c := by
  simp only [blockEqCode_def, hc, decide_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hbits⟩
    refine ⟨hlen, List.ext_getElem (by simp [hc]) fun t ht _ ↦ ?_⟩
    have ht4 : t < 4 := by simpa using ht
    have hb := hbits t ht4
    rw [List.getD_eq_getElem c false (by omega)] at hb
    simp only [blockAt_def, List.getElem_map, List.getElem_range]
    exact hb
  · rintro ⟨hlen, rfl⟩
    refine ⟨hlen, fun t ht ↦ ?_⟩
    simp only [blockAt_def]
    rw [List.getD_eq_getElem ((List.range 4).map _) false
        (by simp only [List.length_map, List.length_range]; exact ht),
      List.getElem_map, List.getElem_range]

/-- Evaluating `blockEqCode` on a concatenated list `A ++ B ++ C` where `A.length = 4 * i` and
`B.length = 4`. -/
theorem blockEqCode_append_eq {A B C c : List Bool} {i : ℕ} (hA : A.length = 4 * i)
    (hB : B.length = 4) (hc : c.length = 4) :
    blockEqCode (A ++ B ++ C) i c = decide (B = c) := by
  cases hbc : decide (B = c)
  · simp only [decide_eq_false_iff_not] at hbc
    by_contra h
    have h1 : blockEqCode (A ++ B ++ C) i c = true := by
      cases h2 : blockEqCode (A ++ B ++ C) i c <;> simp_all
    rw [blockEqCode_eq_true_iff hc, blockAt_append_eq hA hB] at h1
    exact hbc h1.2
  · simp only [decide_eq_true_eq] at hbc
    rw [blockEqCode_eq_true_iff hc, blockAt_append_eq hA hB]
    exact ⟨by simp [hA, hB], hbc⟩

/-- For any fixed `c : List Bool`, `blockEqCode L i c` is polynomial-time computable. -/
theorem computableInPolyTime_blockEqCode (c : List Bool) :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p ↦ blockEqCode p.1 p.2 c) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hlen : ComputableInPolyTime enc encodeBool
      (fun p : List Bool × ℕ ↦ decide (4 * p.2 + 4 ≤ p.1.length)) :=
    (((((pconst 4).prodMk psnd).comp computableInPolyTime_mul_unary).prodMk (pconst 4)).comp
      computableInPolyTime_add_unary |>.prodMk
      (pfst.comp (computableInPolyTime_length (id : List Bool → List Bool)))).comp
      computableInPolyTime_le_unary
  have hidx : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ 4 * q.1.2 + q.2) :=
    ((((pconst 4).prodMk (pfst.comp psnd)).comp computableInPolyTime_mul_unary).prodMk psnd).comp
      computableInPolyTime_add_unary
  have hall : ComputableInPolyTime enc encodeBool
      (fun p : List Bool × ℕ ↦
        (List.range 4).all (fun t ↦ p.1.getD (4 * p.2 + t) false == c.getD t false)) :=
    (pconst 4).forall_lt
      ((computableInPolyTime_list_getD (pfst.comp pfst) hidx).beq_bool
        (computableInPolyTime_list_getD (pconst c) psnd))
  exact ((hlen.and (pconst (decide (c.length = 4)))).and hall).of_eq fun ⟨L, i⟩ ↦ by
    simp [blockEqCode_def]

/-- Tests whether the 4-bit blocks at indices `i` and `j` of `L` are both in bounds and equal. -/
@[expose] def block4Eq (L : List Bool) (i j : ℕ) : Bool :=
  decide (4 * i + 4 ≤ L.length) && decide (4 * j + 4 ≤ L.length) &&
    (List.range 4).all (fun t ↦ L.getD (4 * i + t) false == L.getD (4 * j + t) false)

lemma block4Eq_def (L : List Bool) (i j : ℕ) :
    block4Eq L i j =
      (decide (4 * i + 4 ≤ L.length) && decide (4 * j + 4 ≤ L.length) &&
        (List.range 4).all (fun t ↦ L.getD (4 * i + t) false == L.getD (4 * j + t) false)) := rfl

/-- Characterization of `block4Eq L i j = true`. -/
theorem block4Eq_eq_true_iff {L : List Bool} {i j : ℕ} :
    block4Eq L i j = true ↔
      4 * i + 4 ≤ L.length ∧ 4 * j + 4 ≤ L.length ∧ blockAt L i = blockAt L j := by
  simp only [block4Eq_def, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq, and_assoc]
  constructor
  · rintro ⟨hi, hj, hbits⟩
    refine ⟨hi, hj, List.ext_getElem (by simp) fun t ht _ ↦ ?_⟩
    simp only [blockAt_def, List.getElem_map, List.getElem_range]
    exact hbits t (by simpa using ht)
  · rintro ⟨hi, hj, heq⟩
    refine ⟨hi, hj, fun t ht ↦ ?_⟩
    have hget := congrArg (fun xs : List Bool ↦ xs[t]?) heq
    simpa [blockAt_def, ht] using hget

/-- Testing 4-bit block equality `block4Eq L i j` is polynomial-time computable. -/
theorem computableInPolyTime_block4Eq :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ block4Eq p.1 p.2.1 p.2.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit)
  have hL : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : List Bool × (ℕ × ℕ) ↦ p.1) := pfst
  have hi : ComputableInPolyTime enc unaryUnit (fun p : List Bool × (ℕ × ℕ) ↦ p.2.1) :=
    psnd.comp pfst
  have hj : ComputableInPolyTime enc unaryUnit (fun p : List Bool × (ℕ × ℕ) ↦ p.2.2) :=
    psnd.comp psnd
  have hlenBound (idx : List Bool × (ℕ × ℕ) → ℕ)
      (hidx : ComputableInPolyTime enc unaryUnit idx) :
      ComputableInPolyTime enc encodeBool (fun p ↦ decide (4 * idx p + 4 ≤ p.1.length)) :=
    (((((pconst 4).prodMk hidx).comp computableInPolyTime_mul_unary).prodMk (pconst 4)).comp
      computableInPolyTime_add_unary |>.prodMk
      (hL.comp (computableInPolyTime_length (id : List Bool → List Bool)))).comp
      computableInPolyTime_le_unary
  have hidxOf (idx : List Bool × (ℕ × ℕ) → ℕ)
      (hidx : ComputableInPolyTime enc unaryUnit idx) :
      ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
        (fun q : (List Bool × (ℕ × ℕ)) × ℕ ↦ 4 * idx q.1 + q.2) :=
    ((((pconst 4).prodMk (pfst.comp hidx)).comp computableInPolyTime_mul_unary).prodMk psnd).comp
      computableInPolyTime_add_unary
  have hall : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range 4).all (fun t ↦
        p.1.getD (4 * p.2.1 + t) false == p.1.getD (4 * p.2.2 + t) false)) :=
    (pconst 4).forall_lt
      ((computableInPolyTime_list_getD (pfst.comp hL) (hidxOf _ hi)).beq_bool
        (computableInPolyTime_list_getD (pfst.comp hL) (hidxOf _ hj)))
  exact (((hlenBound _ hi).and (hlenBound _ hj)).and hall).of_eq fun ⟨L, i, j⟩ ↦ rfl

/-- Tests equality of `len` consecutive 4-bit blocks starting at block indices `i` and `j` in
`L`. -/
@[expose] def blockSliceEq (L : List Bool) (i j len : ℕ) : Bool :=
  (List.range len).all (fun t ↦ block4Eq L (i + t) (j + t))

lemma blockSliceEq_def (L : List Bool) (i j len : ℕ) :
    blockSliceEq L i j len = (List.range len).all (fun t ↦ block4Eq L (i + t) (j + t)) := rfl

/-- Characterization of `blockSliceEq L i j len = true`. -/
theorem blockSliceEq_eq_true_iff {L : List Bool} {i j len : ℕ} :
    blockSliceEq L i j len = true ↔
      ∀ t < len, 4 * (i + t) + 4 ≤ L.length ∧ 4 * (j + t) + 4 ≤ L.length ∧
        blockAt L (i + t) = blockAt L (j + t) := by
  simp only [blockSliceEq_def, List.all_eq_true, List.mem_range, block4Eq_eq_true_iff]

/-- Testing equality of two 4-bit block slices `blockSliceEq L i j len` is polynomial-time
computable. -/
theorem computableInPolyTime_blockSliceEq :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool)
        (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)))
      encodeBool (fun p ↦ blockSliceEq p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let enc := encodeProdList (id : List Bool → List Bool)
    (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))
  have hlen : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × (ℕ × (ℕ × ℕ)) ↦ p.2.2.2) := psnd.comp (psnd.comp psnd)
  have hL : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (List Bool × (ℕ × (ℕ × ℕ))) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hi : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × (ℕ × (ℕ × ℕ))) × ℕ ↦ q.1.2.1 + q.2) :=
    (((pfst.comp (psnd.comp pfst)).prodMk psnd).comp computableInPolyTime_add_unary)
  have hj : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × (ℕ × (ℕ × ℕ))) × ℕ ↦ q.1.2.2.1 + q.2) :=
    (((pfst.comp (psnd.comp (psnd.comp pfst))).prodMk psnd).comp computableInPolyTime_add_unary)
  exact (hlen.forall_lt ((hL.prodMk (hi.prodMk hj)).comp computableInPolyTime_block4Eq)).of_eq
    fun ⟨L, i, j, len⟩ ↦ by simp [blockSliceEq_def]

/-- Extracts `len` consecutive 4-bit blocks starting at block index `i` from `L`. -/
@[expose] def blockSlice (L : List Bool) (i len : ℕ) : List Bool :=
  (List.range (4 * len)).map (fun t ↦ L.getD (4 * i + t) false)

lemma blockSlice_def (L : List Bool) (i len : ℕ) :
    blockSlice L i len = (List.range (4 * len)).map (fun t ↦ L.getD (4 * i + t) false) := rfl

@[simp, grind =] lemma length_blockSlice (L : List Bool) (i len : ℕ) :
    (blockSlice L i len).length = 4 * len := by
  simp [blockSlice_def]

/-- Extracting `blockSlice (A ++ B ++ C) i len` recovers `B` when `A.length = 4 * i` and
`B.length = 4 * len`. -/
theorem blockSlice_append_eq {A B C : List Bool} {i len : ℕ} (hA : A.length = 4 * i)
    (hB : B.length = 4 * len) : blockSlice (A ++ B ++ C) i len = B := by
  refine List.ext_getElem (by simp [hB]) fun t ht _ ↦ ?_
  simp only [blockSlice_def, List.getElem_map, List.getElem_range]
  have ht4 : t < 4 * len := by simpa using ht
  have hlt : 4 * i + t < (A ++ B ++ C).length := by simp [hA, hB]; omega
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_left (by simp [hA, hB]; omega),
    List.getElem_append_right (by omega)]
  simp [hA]

/-- Extracting a slice of `len` 4-bit blocks `blockSlice L i len` is polynomial-time computable. -/
theorem computableInPolyTime_blockSlice :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit))
      (id : List Bool → List Bool) (fun p ↦ blockSlice p.1 p.2.1 p.2.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit)
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × (ℕ × ℕ) ↦ 4 * p.2.2) :=
    ((pconst 4).prodMk (psnd.comp psnd)).comp computableInPolyTime_mul_unary
  have hidx : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × (ℕ × ℕ)) × ℕ ↦ 4 * q.1.2.1 + q.2) :=
    ((((pconst 4).prodMk (pfst.comp (psnd.comp pfst))).comp computableInPolyTime_mul_unary).prodMk
      psnd).comp computableInPolyTime_add_unary
  exact (hbound.build_bool_list (computableInPolyTime_list_getD (pfst.comp pfst) hidx)).of_eq
    fun ⟨L, i, len⟩ ↦ by simp [blockSlice_def]

/-- Equivalence between `blockSliceEq L i j len = true` and `blockSlice L i len =
blockSlice L j len` when both slices lie within `L`. -/
theorem blockSliceEq_iff_blockSlice {L : List Bool} {i j len : ℕ}
    (hi : 4 * (i + len) ≤ L.length) (hj : 4 * (j + len) ≤ L.length) :
    blockSliceEq L i j len = true ↔ blockSlice L i len = blockSlice L j len := by
  rw [blockSliceEq_eq_true_iff]
  constructor
  · intro h
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    simp only [length_blockSlice] at hk
    have ht : k / 4 < len := Nat.div_lt_of_lt_mul hk
    have hs : k % 4 < 4 := Nat.mod_lt k (by decide)
    have hblk := (h (k / 4) ht).2.2
    have hget := congrArg (fun xs : List Bool ↦ xs.getD (k % 4) false) hblk
    simp only [blockAt_def] at hget
    rw [List.getD_eq_getElem ((List.range 4).map _) false
        (by simp only [List.length_map, List.length_range]; exact hs),
      List.getD_eq_getElem ((List.range 4).map _) false
        (by simp only [List.length_map, List.length_range]; exact hs),
      List.getElem_map, List.getElem_map, List.getElem_range] at hget
    simp only [blockSlice_def, List.getElem_map, List.getElem_range]
    have hk_eq : 4 * (i + k / 4) + k % 4 = 4 * i + k := by omega
    have hk_eq' : 4 * (j + k / 4) + k % 4 = 4 * j + k := by omega
    rwa [hk_eq, hk_eq'] at hget
  · intro heq t ht
    refine ⟨by omega, by omega, List.ext_getElem (by simp) fun s hs _ ↦ ?_⟩
    simp only [length_blockAt] at hs
    have hk : 4 * t + s < 4 * len := by omega
    have hget := congrArg (fun xs : List Bool ↦ xs.getD (4 * t + s) false) heq
    simp only [blockSlice_def] at hget
    rw [List.getD_eq_getElem ((List.range (4 * len)).map _) false
        (by simp only [List.length_map, List.length_range]; exact hk),
      List.getD_eq_getElem ((List.range (4 * len)).map _) false
        (by simp only [List.length_map, List.length_range]; exact hk),
      List.getElem_map, List.getElem_map, List.getElem_range] at hget
    simp only [blockAt_def, List.getElem_map, List.getElem_range]
    have h1 : 4 * i + (4 * t + s) = 4 * (i + t) + s := by omega
    have h2 : 4 * j + (4 * t + s) = 4 * (j + t) + s := by omega
    rwa [← h1, ← h2]

/-- Finds the first 4-bit block index `k > i` (`k < numBlocks L`) carrying `varEndCode`,
returning `numBlocks L` if none exists. -/
@[expose] def varEndPos (L : List Bool) (i : ℕ) : ℕ :=
  ((List.range (numBlocks L)).filter fun k ↦
    (List.range (k + 1)).all fun m ↦ decide (m ≤ i) || !(blockEqCode L m varEndCode)).length

lemma varEndPos_def (L : List Bool) (i : ℕ) :
    varEndPos L i = ((List.range (numBlocks L)).filter fun k ↦
      (List.range (k + 1)).all fun m ↦ decide (m ≤ i) || !(blockEqCode L m varEndCode)).length :=
  rfl

/-- General specification for `varEndPos`: if `k` is the first block strictly after `i` (and below
`numBlocks L`) equal to `varEndCode`, then `varEndPos L i = k`. -/
theorem varEndPos_eq_of_first {L : List Bool} {i k : ℕ} (hik : i < k) (hk : k < numBlocks L)
    (hend : blockEqCode L k varEndCode = true)
    (hnone : ∀ m, i < m → m < k → blockEqCode L m varEndCode = false) :
    varEndPos L i = k := by
  let P : ℕ → Bool := fun j ↦
    (List.range (j + 1)).all fun m ↦ decide (m ≤ i) || !(blockEqCode L m varEndCode)
  have hP : ∀ j, P j = decide (j < k) := fun j ↦ by
    by_cases hj : j < k
    · rw [decide_eq_true hj]
      simp only [P, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true']
      intro m hm
      by_cases hmi : m ≤ i
      · exact Or.inl hmi
      · exact Or.inr (hnone m (by omega) (by omega))
    · rw [decide_eq_false hj]
      by_contra htrue
      have h1 : P j = true := by cases hp : P j <;> simp_all
      have hmem := List.all_eq_true.mp h1 k (by simp; omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmem
      rcases hmem with hle | hne
      · omega
      · rw [hend] at hne; cases hne
  have hflt : ∀ n, k ≤ n → (List.range n).filter P = List.range k := fun n ↦ by
    have hpred : P = fun j ↦ decide (j < k) := funext hP
    rw [hpred]
    clear hP hpred P
    induction n with
    | zero => intro hkn; simp [show k = 0 by omega]
    | succ n ih =>
      intro hkn
      by_cases hn : k ≤ n
      · simp only [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
          show decide (n < k) = false by simp; omega]
        simpa using ih hn
      · obtain rfl : k = n + 1 := by omega
        rw [List.filter_eq_self.mpr fun m hm ↦ by
          simp only [List.mem_range] at hm; simp [hm]]
  rw [varEndPos_def]
  rw [show (fun k ↦ (List.range (k + 1)).all fun m ↦
      decide (m ≤ i) || !(blockEqCode L m varEndCode)) = P from rfl, hflt _ hk.le,
    List.length_range]

private lemma encodeVarBits_block_ne_varEnd {p : ℕ} :
    ∀ (A B C : List Bool), A.length % 4 = 0 → C.length = 4 →
      encodeVarBits p = A ++ C ++ B → C ≠ varEndCode := by
  by_cases hp : p = 0
  · subst hp
    intro A B C hA hC heq
    rw [encodeVarBits_zero] at heq
    have hlen : (A ++ C ++ B).length = 4 := by rw [← heq, length_bit0Code]
    simp only [List.length_append, hC] at hlen
    obtain rfl : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : B = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [List.nil_append, List.append_nil] at heq
    rw [← heq]
    intro hbad
    exact absurd (blockCode_injective (by simpa using hbad : blockCode 8 = blockCode 7))
      (by decide)
  · rw [encodeVarBits_of_ne_zero hp]
    intro A B C hA hC heq
    generalize p.bits = bs at heq
    induction bs generalizing A with
    | nil =>
      simp only [List.flatMap_nil] at heq
      have hlen : (A ++ C ++ B).length = 0 := by rw [← heq, List.length_nil]
      simp [hC] at hlen
    | cons b tl ih =>
      rw [List.flatMap_cons] at heq
      cases A with
      | nil =>
        simp only [List.nil_append] at heq
        have hlen_if : (if b then bit1Code else bit0Code).length = 4 := by cases b <;> rfl
        have hhd : (if b then bit1Code else bit0Code) = C := by
          have h1 := congrArg (List.take 4) heq
          rwa [List.take_left' hlen_if, List.take_left' hC] at h1
        rw [← hhd]
        cases b <;> intro hbad
        · exact absurd (blockCode_injective (by simpa using hbad : blockCode 8 = blockCode 7))
            (by decide)
        · exact absurd (blockCode_injective (by simpa using hbad : blockCode 9 = blockCode 7))
            (by decide)
      | cons x xs =>
        have hlen4 : 4 ≤ (x :: xs).length := by
          have hpos : 0 < (x :: xs).length := Nat.succ_pos _
          omega
        have hlen_if : (if b then bit1Code else bit0Code).length = 4 := by cases b <;> rfl
        have hpre : (if b then bit1Code else bit0Code) ++ (tl.flatMap fun b ↦
            if b then bit1Code else bit0Code) =
            (x :: xs).take 4 ++ ((x :: xs).drop 4 ++ C ++ B) := by
          rw [heq, List.append_assoc, List.append_assoc, ← List.append_assoc ((x :: xs).take 4),
            List.take_append_drop]
        have htake : (if b then bit1Code else bit0Code) = (x :: xs).take 4 := by
          have h1 := congrArg (List.take 4) hpre
          rwa [List.take_left' hlen_if, List.take_left' (by rw [List.length_take]; omega)] at h1
        rw [htake] at hpre
        have hdrop := List.append_cancel_left hpre
        refine ih ((x :: xs).drop 4) ?_ hdrop
        simp only [List.length_drop]; omega

/-- Evaluating `varEndPos` at the start of an encoded variable `encodeVar p` returns the exact
block index of its closing `varEndCode` delimiter. -/
theorem varEndPos_encodeVar {A B : List Bool} {i p : ℕ} (hA : A.length = 4 * i) :
    varEndPos (A ++ encodeVar p ++ B) i = i + 1 + (Nat.size p).max 1 := by
  let L := A ++ encodeVar p ++ B
  let k := i + 1 + (Nat.size p).max 1
  have hbitsLen : (encodeVarBits p).length = 4 * (Nat.size p).max 1 := length_encodeVarBits p
  have hL_at_k : L = (A ++ varHeadCode ++ encodeVarBits p) ++ varEndCode ++ B := by
    simp only [L, encodeVar_def, List.append_assoc]
  have hk_lt : k < numBlocks L := by
    rw [numBlocks_def, hL_at_k]
    have hlen : ((A ++ varHeadCode ++ encodeVarBits p) ++ varEndCode ++ B).length =
        4 * (k + 1) + B.length := by
      simp only [List.length_append, hA, length_varHeadCode, hbitsLen, length_varEndCode, k]
      omega
    rw [hlen]
    omega
  have hend : blockEqCode L k varEndCode = true := by
    rw [hL_at_k, blockEqCode_append_eq]
    · simp
    · simp only [List.length_append, hA, length_varHeadCode, hbitsLen, k]; omega
    · exact length_varEndCode
    · exact length_varEndCode
  refine varEndPos_eq_of_first (by omega) hk_lt hend fun m hm1 hm2 ↦ ?_
  have hm_sub : 1 ≤ m - i := by omega
  have ht : m - i - 1 < (Nat.size p).max 1 := by omega
  let t := m - i - 1
  have hm_eq : m = i + 1 + t := by omega
  let pre := (encodeVarBits p).take (4 * t)
  let mid := ((encodeVarBits p).drop (4 * t)).take 4
  let suf := (encodeVarBits p).drop (4 * t + 4)
  have hpre_len : pre.length = 4 * t := by
    rw [List.length_take, hbitsLen]; exact Nat.min_eq_left (by omega)
  have hmid_len : mid.length = 4 := by
    rw [List.length_take, List.length_drop, hbitsLen]
    exact Nat.min_eq_left (by omega)
  have hsplit : encodeVarBits p = pre ++ mid ++ suf := by
    have h1 : pre ++ (mid ++ suf) = encodeVarBits p := by
      simp only [pre, mid, suf]
      have hdrop : (encodeVarBits p).drop (4 * t) =
          ((encodeVarBits p).drop (4 * t)).take 4 ++
            ((encodeVarBits p).drop (4 * t)).drop 4 := (List.take_append_drop 4 _).symm
      rw [List.drop_drop] at hdrop
      rw [← hdrop, List.take_append_drop]
    rw [List.append_assoc, h1]
  have hne : mid ≠ varEndCode :=
    encodeVarBits_block_ne_varEnd pre suf mid (by rw [hpre_len]; omega) hmid_len hsplit
  have hLm : L = (A ++ varHeadCode ++ pre) ++ mid ++ (suf ++ varEndCode ++ B) := by
    change A ++ encodeVar p ++ B = _
    rw [encodeVar_def, hsplit]
    simp only [List.append_assoc]
  change blockEqCode L m varEndCode = false
  rw [hLm, blockEqCode_append_eq]
  · exact decide_eq_false hne
  · simp only [List.length_append, hA, length_varHeadCode, hpre_len, hm_eq]; omega
  · exact hmid_len
  · exact length_varEndCode

/-- Finding `varEndPos L i` is polynomial-time computable. -/
theorem computableInPolyTime_varEndPos :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ varEndPos p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ numBlocks p.1) :=
    pfst.comp computableInPolyTime_numBlocks
  let encK := encodeProdList enc unaryUnit
  have hboundK : ComputableInPolyTime encK unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ q.2 + 1) :=
    psnd.comp computableInPolyTime_succ_unary
  let encM := encodeProdList encK unaryUnit
  have hm : ComputableInPolyTime encM unaryUnit (fun r : ((List Bool × ℕ) × ℕ) × ℕ ↦ r.2) :=
    psnd
  have hi : ComputableInPolyTime encM unaryUnit (fun r : ((List Bool × ℕ) × ℕ) × ℕ ↦ r.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hL : ComputableInPolyTime encM (id : List Bool → List Bool)
      (fun r : ((List Bool × ℕ) × ℕ) × ℕ ↦ r.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hle : ComputableInPolyTime encM encodeBool
      (fun r : ((List Bool × ℕ) × ℕ) × ℕ ↦ decide (r.2 ≤ r.1.1.2)) :=
    (hm.prodMk hi).comp computableInPolyTime_le_unary
  have hblk : ComputableInPolyTime encM encodeBool
      (fun r : ((List Bool × ℕ) × ℕ) × ℕ ↦ !(blockEqCode r.1.1.1 r.2 varEndCode)) :=
    ((hL.prodMk hm).comp (computableInPolyTime_blockEqCode varEndCode)).not
  have hall : ComputableInPolyTime encK encodeBool
      (fun q : (List Bool × ℕ) × ℕ ↦
        (List.range (q.2 + 1)).all fun m ↦
          decide (m ≤ q.1.2) || !(blockEqCode q.1.1 m varEndCode)) :=
    hboundK.forall_lt (hle.or hblk)
  exact (hbound.count_lt hall).of_eq fun ⟨L, i⟩ ↦ rfl

/-- Canonical 4-bit block encoding of `var (2 ^ n)`. -/
@[expose] def pow2BinaryBlocks (n : ℕ) : List Bool :=
  encodeVar (2 ^ n)

lemma pow2BinaryBlocks_def (n : ℕ) : pow2BinaryBlocks n = encodeVar (2 ^ n) := rfl

/-- Agreement of `pow2BinaryBlocks n` with `encodeIntModalFormula (.var (2 ^ n))`. -/
theorem pow2BinaryBlocks_eq_encodeIntModalFormula (n : ℕ) :
    pow2BinaryBlocks n = encodeIntModalFormula (.var (2 ^ n)) := rfl

/-- Generating the encoding `pow2BinaryBlocks n = encodeVar (2 ^ n)` from unary `n` is
polynomial-time computable. -/
theorem computableInPolyTime_pow2BinaryBlocks :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) pow2BinaryBlocks := by
  have hrep : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun n ↦ (List.range n).flatMap (fun _ ↦ bit0Code)) :=
    (computableInPolyTime_id unaryUnit).build_flatMap_bool (pconst bit0Code)
  have hmid : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun n ↦ varHeadCode ++
        ((List.range n).flatMap (fun _ ↦ bit0Code) ++ (bit1Code ++ varEndCode))) :=
    ((pconst varHeadCode).prodMk
      ((hrep.prodMk (pconst (bit1Code ++ varEndCode))).comp computableInPolyTime_list_append)).comp
      computableInPolyTime_list_append
  refine hmid.of_eq fun n ↦ ?_
  simp only [pow2BinaryBlocks_def, encodeVar_pow_two, flatten_replicate_eq_range_flatMap,
    List.append_assoc]

end Papers.arxiv_2306_15202
