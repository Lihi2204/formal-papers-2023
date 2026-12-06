module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranta Sarker, Mir Lutfur Rahman, "A
   Huffman based short message service compression technique using adjacent distance array",
   arXiv:2312.12495v1, https://arxiv.org/abs/2312.12495, DOI:
   https://doi.org/10.1504/IJICT.2022.10052558. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Adjacent Distance Array (ADA) SMS Compression: Core Definitions

Core definitions and abstraction-preserving semantic API for the Huffman-based short message
service (SMS) compression technique using an adjacent distance array (ADA) from Sarker and Rahman
(`arXiv:2312.12495v1`, Sections 3.1, 4.1–4.2, 5.1–5.2, and 6.1–6.2).

## Main definitions

* `smsPayloadBytes`, `smsCapacityBits`, `gsm7BitsPerChar`, `gsm8BitsPerChar`,
  `gsm16BitsPerChar`, `gsm7MaxChars`, `gsm8MaxChars`, `gsm16MaxChars`: SMS payload capacity
  and standard GSM encoding limits (Section 3.1, Table 1).
* `threshold`, `adjCodeLen`, `charDiff`, `charDist`, `shiftChar`: threshold `T = 2^x - 1`
  (Equation (2)), adjacent entry bit width `x + 2` (Section 4.2.1), signed and absolute
  character-code distances (Equation (1)), and checked character reconstruction.
* `encodeNatBits`, `decodeNatBits`, `encodeSignedDist`, `decodeSignedDist`, `adjTokenSet`:
  fixed-width `x`-bit unsigned magnitude coding, `(x + 2)`-bit `'1{0/1}'`-prefixed signed
  distance coding, and the prefix-free ADA token alphabet (Section 4.2.1).
* `AdaRun`, `AdaEncoded`, `adaCondition`, `partitionRuns`, `encodeAdjRun`, `encodeAdjRuns`,
  `adaEncodeWith`, `adaEncode`, `decodeAdjRun`, `adaDecode`, `adaDecodeTraversals`:
  run-partitioning ADA encoder, Huffman-tree-avoiding ADA decoder, and exact Huffman tree
  traversal counter (Sections 4.2.1–4.2.2, 5.1–5.2).
* `abatementCount`, `totalAdjCount`, `separatorCount`, `delta1`, `delta2Literal`,
  `delta2Exact`, `totalMemoryExact`: abatement counts and memory formulas (Equations (3)–(5)).
* `bitsPerChar`, `maxCharsAdjusted`, `charEnhancementPct`, `Table5Row`: SMS compression
  evaluation metrics (Sections 6.1–6.2, Tables 5–6).
-/

public section

namespace Papers.arxiv_2312_12495

open Cslib.Algorithms.Lean.Huffman

/-! ## SMS Payload Capacity and Conventional Limits (Section 3.1, Table 1) -/

/-- Standard SMS user-data payload capacity in bytes (140 octets; Section 3.1, Table 1). -/
@[expose] def smsPayloadBytes : ℕ := 140

/-- Standard SMS user-data payload capacity in bits (1,120 bits; Section 3.1, Table 1). -/
@[expose] def smsCapacityBits : ℕ := 1120

/-- Bits per character in the traditional GSM 7-bit encoding (Section 3.1, Table 1). -/
@[expose] def gsm7BitsPerChar : ℕ := 7

/-- Bits per character in the 8-bit SMS data encoding (Section 3.1, Table 1). -/
@[expose] def gsm8BitsPerChar : ℕ := 8

/-- Bits per character in the 16-bit (UTF-16) SMS data encoding (Section 3.1, Table 1). -/
@[expose] def gsm16BitsPerChar : ℕ := 16

/-- Maximum characters per SMS segment under traditional GSM 7-bit encoding (Table 1). -/
@[expose] def gsm7MaxChars : ℕ := 160

/-- Maximum characters per SMS segment under 8-bit data encoding (Table 1). -/
@[expose] def gsm8MaxChars : ℕ := 140

/-- Maximum characters per SMS segment under 16-bit data encoding (Table 1). -/
@[expose] def gsm16MaxChars : ℕ := 70

theorem smsCapacityBits_eq_val : smsCapacityBits = 1120 := rfl

theorem gsm7BitsPerChar_eq_val : gsm7BitsPerChar = 7 := rfl

theorem gsm7MaxChars_eq_val : gsm7MaxChars = 160 := rfl

/-- Whether a `Char` belongs to the 7-bit ASCII character set (`0 ≤ c.toNat < 128`). -/
@[expose] def IsAscii (c : Char) : Prop := c.toNat < 128

instance instDecidablePredIsAscii : DecidablePred IsAscii :=
  fun c ↦ inferInstanceAs (Decidable (c.toNat < 128))

/-! ## Threshold, Character Distances, and Binary Distance Coding (Section 4.2.1) -/

/-- Threshold value `T = 2^x - 1` representable in `x` unsigned magnitude bits
(Section 4.2.1, Equation (2)). -/
@[expose] def threshold (x : ℕ) : ℕ := 2 ^ x - 1

theorem threshold_eq_pow_sub_one (x : ℕ) : threshold x = 2 ^ x - 1 := rfl

/-- Bit length `x + 2` of one adjacent-distance entry in the `adjacent` stream:
1 commencing bit `'1'`, 1 sign bit (`'0'` positive / `'1'` negative), and `x` magnitude bits
(Section 4.2.1, `paper.md:146-152`). -/
@[expose] def adjCodeLen (x : ℕ) : ℕ := x + 2

theorem adjCodeLen_eq_add_two (x : ℕ) : adjCodeLen x = x + 2 := rfl

/-- Signed character-code difference `S_adj - S_base` matching Equation (1) (`S_{i+1} - S_i`). -/
@[expose] def charDiff (base adj : Char) : ℤ :=
  (adj.toNat : ℤ) - (base.toNat : ℤ)

/-- Absolute character-code distance `|S_adj - S_base|` (Section 4.2.1, Equation (1)). -/
@[expose] def charDist (base adj : Char) : ℕ :=
  (charDiff base adj).natAbs

/-- Checked reconstruction of an adjacent character from a base character and signed distance `d`.
Returns `none` if `(base.toNat : ℤ) + d` is negative or not a valid Unicode scalar value. -/
@[expose] def shiftChar (base : Char) (d : ℤ) : Option Char :=
  let v : ℤ := (base.toNat : ℤ) + d
  if 0 ≤ v ∧ v.toNat.isValidChar then
    some (Char.ofNat v.toNat)
  else
    none

/-- Exact `x`-bit little-endian binary encoding of `n` (lower `x` bits). -/
@[expose] def encodeNatBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | x + 1, n => decide (n % 2 = 1) :: encodeNatBits x (n / 2)

/-- Decode a little-endian bit list into a natural number. -/
@[expose] def decodeNatBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatBits bs

/-- Encode a signed distance `d` into `x + 2` bits per Section 4.2.1 (`paper.md:146-152`):
bit 0 is `true` (`'1'`, commencing bit), bit 1 is `false` (`'0'`) for `0 ≤ d` and `true` (`'1'`)
for `d < 0`, followed by the `x`-bit binary encoding of `|d|`. -/
@[expose] def encodeSignedDist (x : ℕ) (d : ℤ) : List Bool :=
  true :: decide (d < 0) :: encodeNatBits x d.natAbs

/-- Decode one `(x + 2)`-bit signed distance entry from the prefix of a bit stream, returning the
decoded signed integer distance together with the unread suffix. -/
@[expose] def decodeSignedDist (x : ℕ) : List Bool → Option (ℤ × List Bool)
  | true :: sign :: rest =>
    if x ≤ rest.length then
      let mag := decodeNatBits (rest.take x)
      let d : ℤ := if sign then -(mag : ℤ) else (mag : ℤ)
      some (d, rest.drop x)
    else
      none
  | _ => none

/-- The set of valid bit-string tokens in the `adjacent` stream for magnitude bit-width `x`:
the 1-bit separator `[false]` (`'0'`) together with every `(x + 2)`-bit signed distance codeword
for `|d| ≤ threshold x`. -/
def adjTokenSet (x : ℕ) : Set (List Bool) :=
  {[false]} ∪ {w | ∃ d : ℤ, d.natAbs ≤ threshold x ∧ w = encodeSignedDist x d}

/-- Membership characterization for `adjTokenSet`. -/
theorem mem_adjTokenSet_iff {x : ℕ} {w : List Bool} :
    w ∈ adjTokenSet x ↔
      w = [false] ∨ ∃ d : ℤ, d.natAbs ≤ threshold x ∧ w = encodeSignedDist x d := by
  rfl

@[simp] theorem length_encodeNatBits (x n : ℕ) :
    (encodeNatBits x n).length = x := by
  induction x generalizing n with
  | zero => rfl
  | succ x ih => simp [encodeNatBits, ih]

@[simp] theorem length_encodeSignedDist (x : ℕ) (d : ℤ) :
    (encodeSignedDist x d).length = adjCodeLen x := by
  simp only [encodeSignedDist, adjCodeLen, List.length_cons, length_encodeNatBits]

theorem encodeSignedDist_ne_nil (x : ℕ) (d : ℤ) :
    encodeSignedDist x d ≠ [] := by
  simp [encodeSignedDist]

theorem not_sep_prefix_encodeSignedDist (x : ℕ) (d : ℤ) :
    ¬ [false] <+: encodeSignedDist x d := by
  rintro ⟨t, ht⟩
  simp [encodeSignedDist] at ht

theorem not_encodeSignedDist_prefix_sep (x : ℕ) (d : ℤ) :
    ¬ encodeSignedDist x d <+: [false] := by
  rintro ⟨t, ht⟩
  simp [encodeSignedDist] at ht

theorem decodeNatBits_encodeNatBits (x n : ℕ) (hn : n < 2 ^ x) :
    decodeNatBits (encodeNatBits x n) = n := by
  induction x generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at hn
    have : n = 0 := by omega
    subst this
    rfl
  | succ x ih =>
    have hdiv : n / 2 < 2 ^ x := by
      rw [Nat.pow_succ] at hn
      omega
    simp only [encodeNatBits, decodeNatBits, ih (n / 2) hdiv]
    by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

theorem decodeSignedDist_encodeSignedDist_append (x : ℕ) (d : ℤ)
    (hd : d.natAbs ≤ threshold x) (rest : List Bool) :
    decodeSignedDist x (encodeSignedDist x d ++ rest) = some (d, rest) := by
  have hlt : d.natAbs < 2 ^ x := by
    have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by omega)
    simp only [threshold] at hd
    omega
  simp only [encodeSignedDist, List.cons_append, decodeSignedDist]
  have hlen : x ≤ (encodeNatBits x d.natAbs ++ rest).length := by
    simp only [List.length_append, length_encodeNatBits]
    omega
  simp only [hlen, ↓reduceIte]
  have htake : (encodeNatBits x d.natAbs ++ rest).take x = encodeNatBits x d.natAbs := by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hdrop : (encodeNatBits x d.natAbs ++ rest).drop x = rest := by
    rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
      List.nil_append]
  rw [htake, hdrop, decodeNatBits_encodeNatBits x d.natAbs hlt]
  by_cases hneg : d < 0
  · simp only [decide_eq_true hneg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
    omega
  · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, and_true]
    omega

theorem shiftChar_charDiff (base adj : Char) :
    shiftChar base (charDiff base adj) = some adj := by
  have hv : (base.toNat : ℤ) + ((adj.toNat : ℤ) - (base.toNat : ℤ)) = (adj.toNat : ℤ) := by
    omega
  have h0 : (0 : ℤ) ≤ (adj.toNat : ℤ) := Int.natCast_nonneg _
  have hvalid : adj.toNat.isValidChar := adj.valid
  simp only [shiftChar, charDiff, hv, Int.toNat_natCast, h0, hvalid, and_self, ↓reduceIte,
    Char.ofNat_toNat]

/-! ## ADA Run Decomposition, Encoder, and Decoder (Sections 4.2, 5.1–5.2) -/

/-- A single ADA run consisting of a base symbol `base` encoded in the `encoded` file and a
consecutive sequence `adjs` of adjacent symbols encoded via signed distances from `base` in the
`adjacent` file (Sections 4.2.1–4.2.2). -/
@[ext] structure AdaRun where
  /-- Base symbol stored via its Huffman codeword in `encoded`. -/
  base : Char
  /-- Immediately following symbols absorbed into `adjacent` as distances from `base`. -/
  adjs : List Char
  deriving DecidableEq, Repr

namespace AdaRun

/-- Original message segment represented by an `AdaRun`. -/
@[expose] def toList (r : AdaRun) : List Char := r.base :: r.adjs

theorem toList_eq_cons (r : AdaRun) : r.toList = r.base :: r.adjs := rfl

@[simp] theorem toList_mk (b : Char) (as : List Char) :
    (AdaRun.mk b as).toList = b :: as := rfl

@[simp] theorem length_toList (r : AdaRun) :
    r.toList.length = r.adjs.length + 1 := rfl

end AdaRun

/-- The pair of output bit streams produced by ADA compression (`encode.txt` and `adjacent.txt`;
Section 5.1, `paper.md:236-240`). -/
@[ext] structure AdaEncoded where
  /-- Concatenated Huffman codewords for the base symbols (`encoded`). -/
  encoded : List Bool
  /-- Separator-delimited signed distance stream for adjacent symbols (`adjacent`). -/
  adjacent : List Bool
  deriving DecidableEq, Repr

/-- Bit length of a character's Huffman codeword in code tree `T`. -/
@[expose] def codewordLen (T : CodeTree Char) (c : Char) : Option ℕ :=
  (T.encodeSym c).map List.length

/-- The two absorption conditions of Section 5.1 (`paper.md:224-227`):
1. `|adj - base| ≤ threshold x` (Equation (1)), and
2. the Huffman codeword length of `adj` is at least `adjCodeLen x = x + 2`. -/
@[expose] def adaCondition (T : CodeTree Char) (x : ℕ) (base adj : Char) : Bool :=
  decide (charDist base adj ≤ threshold x) &&
    match codewordLen T adj with
    | some len => decide (adjCodeLen x ≤ len)
    | none => false

theorem charDist_le_threshold_of_adaCondition {T : CodeTree Char} {x : ℕ} {base adj : Char}
    (h : adaCondition T x base adj = true) :
    charDist base adj ≤ threshold x := by
  simp only [adaCondition, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem adjCodeLen_le_of_adaCondition {T : CodeTree Char} {x : ℕ} {base adj : Char}
    {c : List Bool} (h : adaCondition T x base adj = true) (hc : T.encodeSym adj = some c) :
    adjCodeLen x ≤ c.length := by
  simp only [adaCondition, codewordLen, hc, Option.map_some, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h.2

theorem exists_encodeSym_ge_of_adaCondition {T : CodeTree Char} {x : ℕ} {base adj : Char}
    (h : adaCondition T x base adj = true) :
    ∃ cw : List Bool, T.encodeSym adj = some cw ∧ adjCodeLen x ≤ cw.length := by
  simp only [adaCondition, codewordLen, Bool.and_eq_true, decide_eq_true_eq] at h
  cases hsym : T.encodeSym adj with
  | none => simp [hsym] at h
  | some cw =>
    simp only [hsym, Option.map_some, decide_eq_true_eq] at h
    exact ⟨cw, rfl, h.2⟩

/-- Structurally recursive helper accumulating adjacent characters for the current base symbol
`base` in reverse order `accAdjs` before splitting on the first non-absorbable character. -/
@[expose] def partitionRunsAux (canAbsorb : Char → Char → Bool) (base : Char)
    (accAdjs : List Char) : List Char → List AdaRun
  | [] => [⟨base, accAdjs.reverse⟩]
  | a :: rest =>
    if canAbsorb base a then
      partitionRunsAux canAbsorb base (a :: accAdjs) rest
    else
      ⟨base, accAdjs.reverse⟩ :: partitionRunsAux canAbsorb a [] rest

/-- Greedy left-to-right partition of a message `msg` into `AdaRun`s using absorption predicate
`canAbsorb base adj` (Sections 4.2.1 and 5.1). Structurally recursive for kernel reduction. -/
@[expose] def partitionRuns (canAbsorb : Char → Char → Bool) : List Char → List AdaRun
  | [] => []
  | b :: rest => partitionRunsAux canAbsorb b [] rest

@[simp] theorem partitionRuns_nil (canAbsorb : Char → Char → Bool) :
    partitionRuns canAbsorb [] = [] := rfl

private theorem partitionRunsAux_eq_takeWhile_dropWhile (canAbsorb : Char → Char → Bool) :
    ∀ (rest acc : List Char) (b : Char),
      partitionRunsAux canAbsorb b acc rest =
        ⟨b, acc.reverse ++ rest.takeWhile (canAbsorb b)⟩ ::
          partitionRuns canAbsorb (rest.dropWhile (canAbsorb b))
  | [], acc, b => by simp [partitionRunsAux, partitionRuns]
  | a :: rest, acc, b => by
    simp only [partitionRunsAux, List.takeWhile_cons, List.dropWhile_cons]
    cases h : canAbsorb b a with
    | true =>
      simp only [↓reduceIte, partitionRunsAux_eq_takeWhile_dropWhile canAbsorb rest (a :: acc) b,
        List.reverse_cons, List.append_assoc, List.singleton_append]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, partitionRuns]

theorem partitionRuns_cons (canAbsorb : Char → Char → Bool) (b : Char) (rest : List Char) :
    partitionRuns canAbsorb (b :: rest) =
      ⟨b, rest.takeWhile (canAbsorb b)⟩ :: partitionRuns canAbsorb (rest.dropWhile (canAbsorb b)) :=
  by simpa only [partitionRuns, List.reverse_nil, List.nil_append] using
    partitionRunsAux_eq_takeWhile_dropWhile canAbsorb rest [] b

theorem partitionRuns_ne_nil_of_ne_nil (canAbsorb : Char → Char → Bool) {msg : List Char}
    (hne : msg ≠ []) : partitionRuns canAbsorb msg ≠ [] := by
  cases msg with
  | nil => exact absurd rfl hne
  | cons b rest => simp [partitionRuns_cons]

private theorem flatten_partitionRunsAux (canAbsorb : Char → Char → Bool) :
    ∀ (rest acc : List Char) (b : Char),
      ((partitionRunsAux canAbsorb b acc rest).map AdaRun.toList).flatten =
        b :: (acc.reverse ++ rest)
  | [], acc, b => by simp [partitionRunsAux, AdaRun.toList]
  | a :: rest, acc, b => by
    simp only [partitionRunsAux]
    cases h : canAbsorb b a with
    | true =>
      simp only [↓reduceIte, flatten_partitionRunsAux canAbsorb rest (a :: acc) b,
        List.reverse_cons, List.append_assoc, List.singleton_append]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.flatten_cons, AdaRun.toList,
        flatten_partitionRunsAux canAbsorb rest [] a, List.reverse_nil, List.nil_append,
        List.cons_append]

theorem flatten_partitionRuns (canAbsorb : Char → Char → Bool) (msg : List Char) :
    ((partitionRuns canAbsorb msg).map AdaRun.toList).flatten = msg := by
  cases msg with
  | nil => rfl
  | cons b rest =>
    simpa only [partitionRuns, List.reverse_nil, List.nil_append] using
      flatten_partitionRunsAux canAbsorb rest [] b

private theorem forall_adjs_partitionRunsAux (canAbsorb : Char → Char → Bool) :
    ∀ (rest acc : List Char) (b : Char),
      (∀ a ∈ acc, canAbsorb b a = true) →
      ∀ r ∈ partitionRunsAux canAbsorb b acc rest, ∀ a ∈ r.adjs, canAbsorb r.base a = true
  | [], acc, b, hacc => by
    simp only [partitionRunsAux, List.mem_singleton, forall_eq, List.mem_reverse]
    exact hacc
  | a :: rest, acc, b, hacc => by
    simp only [partitionRunsAux]
    cases h : canAbsorb b a with
    | true =>
      simp only [↓reduceIte]
      apply forall_adjs_partitionRunsAux canAbsorb rest (a :: acc) b
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h
      · exact hacc c hc'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      intro r hr c hc
      rcases hr with rfl | hr'
      · exact hacc c (List.mem_reverse.mp hc)
      · exact forall_adjs_partitionRunsAux canAbsorb rest [] a (by simp) r hr' c hc

theorem forall_adjs_partitionRuns (canAbsorb : Char → Char → Bool) (msg : List Char) :
    ∀ r ∈ partitionRuns canAbsorb msg, ∀ a ∈ r.adjs, canAbsorb r.base a = true := by
  cases msg with
  | nil => simp
  | cons b rest => exact forall_adjs_partitionRunsAux canAbsorb rest [] b (by simp)

/-- Encode the adjacent symbols of a single `AdaRun` into concatenated `(x + 2)`-bit entries. -/
@[expose] def encodeAdjRun (x : ℕ) (r : AdaRun) : List Bool :=
  (r.adjs.map fun a => encodeSignedDist x (charDiff r.base a)).flatten

@[simp] theorem encodeAdjRun_nil (x : ℕ) (b : Char) :
    encodeAdjRun x ⟨b, []⟩ = [] := rfl

@[simp] theorem encodeAdjRun_cons (x : ℕ) (b a : Char) (as : List Char) :
    encodeAdjRun x ⟨b, a :: as⟩ =
      encodeSignedDist x (charDiff b a) ++ encodeAdjRun x ⟨b, as⟩ := by
  simp [encodeAdjRun]

/-- Encode a list of `AdaRun`s into the `adjacent` bit stream, placing a single separator bit
`false` (`'0'`) between consecutive runs and no trailing separator at EOF (Sections 4.2.1–4.2.2,
5.1–5.2, and Table 5). -/
@[expose] def encodeAdjRuns (x : ℕ) : List AdaRun → List Bool
  | [] => []
  | [r] => encodeAdjRun x r
  | r :: r' :: rs => encodeAdjRun x r ++ false :: encodeAdjRuns x (r' :: rs)

@[simp] theorem encodeAdjRuns_nil (x : ℕ) : encodeAdjRuns x [] = [] := rfl

@[simp] theorem encodeAdjRuns_singleton (x : ℕ) (r : AdaRun) :
    encodeAdjRuns x [r] = encodeAdjRun x r := rfl

@[simp] theorem encodeAdjRuns_cons_cons (x : ℕ) (r r' : AdaRun) (rs : List AdaRun) :
    encodeAdjRuns x (r :: r' :: rs) =
      encodeAdjRun x r ++ false :: encodeAdjRuns x (r' :: rs) := rfl

@[simp] theorem length_encodeAdjRun (x : ℕ) (r : AdaRun) :
    (encodeAdjRun x r).length = r.adjs.length * adjCodeLen x := by
  simp only [encodeAdjRun, List.length_flatten, List.map_map, Function.comp_def,
    length_encodeSignedDist]
  induction r.adjs with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem length_encodeAdjRuns (x : ℕ) (runs : List AdaRun) :
    (encodeAdjRuns x runs).length =
      ((runs.map AdaRun.adjs).flatten).length * adjCodeLen x + (runs.length - 1) := by
  match runs with
  | [] => simp [encodeAdjRuns]
  | [r] => simp [encodeAdjRuns]
  | r :: r' :: rs =>
    have ih := length_encodeAdjRuns x (r' :: rs)
    simp only [encodeAdjRuns_cons_cons, List.length_append, List.length_cons, length_encodeAdjRun,
      List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih, Nat.add_mul]
    simp only [Nat.add_mul]
    omega

/-- General ADA encoder parameterized by an absorption predicate `canAbsorb`. -/
@[expose] def adaEncodeWith (canAbsorb : Char → Char → Bool) (T : CodeTree Char) (x : ℕ)
    (msg : List Char) : Option AdaEncoded :=
  let runs := partitionRuns canAbsorb msg
  (T.encode (runs.map AdaRun.base)).map fun enc =>
    ⟨enc, encodeAdjRuns x runs⟩

/-- Canonical ADA encoder using the two conditions of Section 5.1 (`adaCondition`). -/
@[expose] def adaEncode (T : CodeTree Char) (x : ℕ) (msg : List Char) : Option AdaEncoded :=
  adaEncodeWith (adaCondition T x) T x msg

theorem adaEncode_eq_adaEncodeWith (T : CodeTree Char) (x : ℕ) (msg : List Char) :
    adaEncode T x msg = adaEncodeWith (adaCondition T x) T x msg := rfl

theorem adaEncodeWith_eq_some_iff {canAbsorb : Char → Char → Bool} {T : CodeTree Char}
    {x : ℕ} {msg : List Char} {data : AdaEncoded} :
    adaEncodeWith canAbsorb T x msg = some data ↔
      ∃ enc : List Bool,
        T.encode ((partitionRuns canAbsorb msg).map AdaRun.base) = some enc ∧
        data = ⟨enc, encodeAdjRuns x (partitionRuns canAbsorb msg)⟩ := by
  rw [adaEncodeWith, Option.map_eq_some_iff]
  constructor <;> rintro ⟨enc, h1, h2⟩ <;> exact ⟨enc, h1, h2.symm⟩

/-- Decode the adjacent symbols for one base character `base` from the `adjacent` bit stream,
stopping upon reading a separator bit `false` (`'0'`, which is consumed) or reaching the end of
`adjacent` (Sections 4.2.2 and 5.2, Figure 7). -/
@[expose] def decodeAdjRun (x : ℕ) (base : Char) (adj : List Bool) :
    Option (List Char × List Bool) :=
  match adj with
  | [] => some ([], [])
  | false :: rest => some ([], rest)
  | true :: rest =>
    match h : decodeSignedDist x (true :: rest) with
    | none => none
    | some (d, rem) =>
      have : rem.length < (true :: rest).length := by
        cases rest with
        | nil => simp [decodeSignedDist] at h
        | cons sign tail =>
          simp only [decodeSignedDist] at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            simp only [List.length_drop, List.length_cons]
            omega
          · simp at h
      match shiftChar base d with
      | none => none
      | some a =>
        (decodeAdjRun x base rem).map fun p => (a :: p.1, p.2)
termination_by adj.length

@[simp] theorem decodeAdjRun_nil (x : ℕ) (base : Char) :
    decodeAdjRun x base [] = some ([], []) := by
  simp [decodeAdjRun]

@[simp] theorem decodeAdjRun_false (x : ℕ) (base : Char) (rest : List Bool) :
    decodeAdjRun x base (false :: rest) = some ([], rest) := by
  simp [decodeAdjRun]

theorem decodeAdjRun_encodeSignedDist_append (x : ℕ) (base adj : Char) (rest : List Bool)
    (hd : charDist base adj ≤ threshold x) :
    decodeAdjRun x base (encodeSignedDist x (charDiff base adj) ++ rest) =
      (decodeAdjRun x base rest).map (fun p ↦ (adj :: p.1, p.2)) := by
  have hhead : encodeSignedDist x (charDiff base adj) ++ rest =
      true :: (decide (charDiff base adj < 0) ::
        (encodeNatBits x (charDiff base adj).natAbs ++ rest)) := rfl
  rw [hhead, decodeAdjRun]
  have hdec := decodeSignedDist_encodeSignedDist_append x (charDiff base adj) hd rest
  simp only [encodeSignedDist, List.cons_append] at hdec
  split
  · simp_all
  · rename_i d rem hmatch
    rw [hdec] at hmatch
    have hpair : d = charDiff base adj ∧ rem = rest := by simpa using hmatch.symm
    rcases hpair with ⟨rfl, rfl⟩
    rw [shiftChar_charDiff]

/-- Internal decoder loop for a non-leaf code tree `CodeTree.branch l r` operating on the pair
`(enc, adj)` of remaining `encoded` and `adjacent` bit streams. -/
@[expose] def adaDecodeLoop (l r : CodeTree Char) (x : ℕ) (enc adj : List Bool) :
    Option (List Char) :=
  match enc with
  | [] => if adj.isEmpty then some [] else none
  | b :: bs =>
    match h : CodeTree.decodeOne (.branch l r) (b :: bs) with
    | none => none
    | some (base, encRem) =>
      have : encRem.length < (b :: bs).length :=
        CodeTree.decodeOne_branch_length_lt h
      match decodeAdjRun x base adj with
      | none => none
      | some (adjs, adjRem) =>
        (adaDecodeLoop l r x encRem adjRem).map fun rest => base :: (adjs ++ rest)
termination_by enc.length

@[simp] theorem adaDecodeLoop_nil_nil (l r : CodeTree Char) (x : ℕ) :
    adaDecodeLoop l r x [] [] = some [] := by
  simp [adaDecodeLoop]

theorem adaDecodeLoop_step (l r : CodeTree Char) (x : ℕ)
    {b : Bool} {bs encRem adj adjRem : List Bool} {base : Char} {adjs : List Char}
    (hdec : CodeTree.decodeOne (.branch l r) (b :: bs) = some (base, encRem))
    (hadj : decodeAdjRun x base adj = some (adjs, adjRem)) :
    adaDecodeLoop l r x (b :: bs) adj =
      (adaDecodeLoop l r x encRem adjRem).map (fun rest ↦ base :: (adjs ++ rest)) := by
  rw [adaDecodeLoop]
  split
  · simp_all
  · rename_i base' encRem' hmatch
    rw [hdec] at hmatch
    have hpair : base' = base ∧ encRem' = encRem := by simpa using hmatch.symm
    rcases hpair with ⟨rfl, rfl⟩
    rw [hadj]

/-- Decode an `AdaEncoded` pair `(encoded, adjacent)` back into the original SMS message using a
non-leaf Huffman tree `T` without traversing `T` for adjacent symbols (Sections 4.2.2 and 5.2,
Figure 7). -/
@[expose] def adaDecode (T : CodeTree Char) (x : ℕ) (data : AdaEncoded) : Option (List Char) :=
  match T with
  | .leaf _ => none
  | .branch l r => adaDecodeLoop l r x data.encoded data.adjacent

@[simp] theorem adaDecode_branch (l r : CodeTree Char) (x : ℕ) (data : AdaEncoded) :
    adaDecode (CodeTree.branch l r) x data = adaDecodeLoop l r x data.encoded data.adjacent := rfl

/-- Internal traversal-counting loop matching `adaDecodeLoop` step-for-step, counting each
`CodeTree.decodeOne` root-to-leaf Huffman tree traversal. -/
@[expose] def adaDecodeTraversalsLoop (l r : CodeTree Char) (x : ℕ) (enc adj : List Bool) :
    Option ℕ :=
  match enc with
  | [] => if adj.isEmpty then some 0 else none
  | b :: bs =>
    match h : CodeTree.decodeOne (.branch l r) (b :: bs) with
    | none => none
    | some (base, encRem) =>
      have : encRem.length < (b :: bs).length :=
        CodeTree.decodeOne_branch_length_lt h
      match decodeAdjRun x base adj with
      | none => none
      | some (_, adjRem) =>
        (adaDecodeTraversalsLoop l r x encRem adjRem).map (· + 1)
termination_by enc.length

@[simp] theorem adaDecodeTraversalsLoop_nil_nil (l r : CodeTree Char) (x : ℕ) :
    adaDecodeTraversalsLoop l r x [] [] = some 0 := by
  simp [adaDecodeTraversalsLoop]

theorem adaDecodeTraversalsLoop_step (l r : CodeTree Char) (x : ℕ)
    {b : Bool} {bs encRem adj adjRem : List Bool} {base : Char} {adjs : List Char}
    (hdec : CodeTree.decodeOne (.branch l r) (b :: bs) = some (base, encRem))
    (hadj : decodeAdjRun x base adj = some (adjs, adjRem)) :
    adaDecodeTraversalsLoop l r x (b :: bs) adj =
      (adaDecodeTraversalsLoop l r x encRem adjRem).map (· + 1) := by
  rw [adaDecodeTraversalsLoop]
  split
  · simp_all
  · rename_i base' encRem' hmatch
    rw [hdec] at hmatch
    have hpair : base' = base ∧ encRem' = encRem := by simpa using hmatch.symm
    rcases hpair with ⟨rfl, rfl⟩
    rw [hadj]

/-- Exact count of `CodeTree.decodeOne` Huffman tree traversals executed while decoding `data`. -/
@[expose] def adaDecodeTraversals (T : CodeTree Char) (x : ℕ) (data : AdaEncoded) : Option ℕ :=
  match T with
  | .leaf _ => none
  | .branch l r => adaDecodeTraversalsLoop l r x data.encoded data.adjacent

@[simp] theorem adaDecodeTraversals_branch (l r : CodeTree Char) (x : ℕ) (data : AdaEncoded) :
    adaDecodeTraversals (CodeTree.branch l r) x data =
      adaDecodeTraversalsLoop l r x data.encoded data.adjacent := rfl

/-! ## Abatement Counts and Memory Equations (Equations 3–5, Section 4.2.1) -/

/-- List of base symbols kept in `encoded` for `msg`. -/
@[expose] def baseSymbols (canAbsorb : Char → Char → Bool) (msg : List Char) : List Char :=
  (partitionRuns canAbsorb msg).map AdaRun.base

theorem baseSymbols_eq_map_base (canAbsorb : Char → Char → Bool) (msg : List Char) :
    baseSymbols canAbsorb msg = (partitionRuns canAbsorb msg).map AdaRun.base := rfl

@[simp] theorem length_baseSymbols (canAbsorb : Char → Char → Bool) (msg : List Char) :
    (baseSymbols canAbsorb msg).length = (partitionRuns canAbsorb msg).length := by
  simp [baseSymbols]

/-- Flattened list of adjacent symbols moved from `encoded` into `adjacent` for `msg`. -/
@[expose] def adjSymbols (canAbsorb : Char → Char → Bool) (msg : List Char) : List Char :=
  ((partitionRuns canAbsorb msg).map AdaRun.adjs).flatten

theorem adjSymbols_eq_flatten_adjs (canAbsorb : Char → Char → Bool) (msg : List Char) :
    adjSymbols canAbsorb msg = ((partitionRuns canAbsorb msg).map AdaRun.adjs).flatten := rfl

/-- Abatement count `A_i` of symbol `c`: the number of occurrences of `c` moved from `encoded`
into `adjacent` (Section 4.2.1, Equation (3)). -/
@[expose] def abatementCount (canAbsorb : Char → Char → Bool) (msg : List Char) (c : Char) : ℕ :=
  (adjSymbols canAbsorb msg).count c

/-- Total number of adjacent symbol occurrences encoded in `adjacent`. -/
@[expose] def totalAdjCount (canAbsorb : Char → Char → Bool) (msg : List Char) : ℕ :=
  (adjSymbols canAbsorb msg).length

theorem totalAdjCount_eq_length_adjSymbols (canAbsorb : Char → Char → Bool) (msg : List Char) :
    totalAdjCount canAbsorb msg = (adjSymbols canAbsorb msg).length := rfl

/-- Total number `S_N` of separator `'0'` bits written between consecutive base-symbol runs in
`adjacent` (Section 4.2.1, Equation (5)). -/
@[expose] def separatorCount (canAbsorb : Char → Char → Bool) (msg : List Char) : ℕ :=
  (partitionRuns canAbsorb msg).length - 1

theorem separatorCount_eq_pred_runs (canAbsorb : Char → Char → Bool) (msg : List Char) :
    separatorCount canAbsorb msg = (partitionRuns canAbsorb msg).length - 1 := rfl

/-- Bit requirement `δ₁ = ∑ (F_i - A_i) * C_i` of the `encoded` file (Section 4.2.1,
Equation (3)). -/
@[expose] def delta1 (T : CodeTree Char) (canAbsorb : Char → Char → Bool) (msg : List Char) : ℕ :=
  (T.codewords.map fun p => (msg.count p.1 - abatementCount canAbsorb msg p.1) * p.2.length).sum

theorem delta1_eq_sum_codewords (T : CodeTree Char) (canAbsorb : Char → Char → Bool)
    (msg : List Char) :
    delta1 T canAbsorb msg =
      (T.codewords.map fun p ↦
        (msg.count p.1 - abatementCount canAbsorb msg p.1) * p.2.length).sum := rfl

/-- Literal Equation (4) formula `δ₂ = ∑ A_i * x = k * x` from Section 4.2.1 (`paper.md:175`),
which counts only the `x` magnitude bits per adjacent distance entry and omits the 2-bit
`'1{0/1}'` header. -/
@[expose] def delta2Literal (x : ℕ) (canAbsorb : Char → Char → Bool) (msg : List Char) : ℕ :=
  totalAdjCount canAbsorb msg * x

theorem delta2Literal_eq_mul (x : ℕ) (canAbsorb : Char → Char → Bool) (msg : List Char) :
    delta2Literal x canAbsorb msg = totalAdjCount canAbsorb msg * x := rfl

/-- Exact non-separator bit allocation `δ₂^exact = k * (x + 2)` of the `adjacent` file,
accounting for both the 2-bit `'1{0/1}'` prefix and the `x`-bit magnitude of every adjacent
distance entry (repaired Equation (4), matching Section 4.2.1 `paper.md:146-152` and Table 5). -/
@[expose] def delta2Exact (x : ℕ) (canAbsorb : Char → Char → Bool) (msg : List Char) : ℕ :=
  totalAdjCount canAbsorb msg * adjCodeLen x

theorem delta2Exact_eq_mul (x : ℕ) (canAbsorb : Char → Char → Bool) (msg : List Char) :
    delta2Exact x canAbsorb msg = totalAdjCount canAbsorb msg * adjCodeLen x := rfl

/-- Total memory requirement `δ = δ₁ + δ₂^exact + H_T + S_N` of an ADA-compressed SMS message
including Huffman tree header size `headerBits` (Equation (5) with repaired `δ₂`). -/
@[expose] def totalMemoryExact (T : CodeTree Char) (canAbsorb : Char → Char → Bool)
    (x headerBits : ℕ) (msg : List Char) : ℕ :=
  delta1 T canAbsorb msg + delta2Exact x canAbsorb msg + headerBits +
    separatorCount canAbsorb msg

theorem totalMemoryExact_eq_sum (T : CodeTree Char) (canAbsorb : Char → Char → Bool)
    (x headerBits : ℕ) (msg : List Char) :
    totalMemoryExact T canAbsorb x headerBits msg =
      delta1 T canAbsorb msg + delta2Exact x canAbsorb msg + headerBits +
        separatorCount canAbsorb msg := rfl

/-! ## SMS Compression Evaluation Metrics (Sections 6.1–6.2, Tables 5–6) -/

/-- Average bits per character `TB / L` (Section 6.1, Table 5). -/
@[expose] noncomputable def bitsPerChar (totalBits msgLen : ℕ) : ℝ :=
  (totalBits : ℝ) / (msgLen : ℝ)

theorem bitsPerChar_eq_div (totalBits msgLen : ℕ) :
    bitsPerChar totalBits msgLen = (totalBits : ℝ) / (msgLen : ℝ) := rfl

/-- Maximum characters adjustable into a single 1,120-bit SMS at rate `TB / L`
(Section 6.2, Table 6). -/
@[expose] noncomputable def maxCharsAdjusted (totalBits msgLen : ℕ) : ℝ :=
  (smsCapacityBits : ℝ) / bitsPerChar totalBits msgLen

theorem maxCharsAdjusted_eq_div_bitsPerChar (totalBits msgLen : ℕ) :
    maxCharsAdjusted totalBits msgLen =
      (smsCapacityBits : ℝ) / bitsPerChar totalBits msgLen := rfl

/-- Percentage enhancement of maximum characters relative to the 160-character GSM 7-bit limit
(Section 6.2, Table 6). -/
@[expose] noncomputable def charEnhancementPct (totalBits msgLen : ℕ) : ℝ :=
  (maxCharsAdjusted totalBits msgLen - (gsm7MaxChars : ℝ)) / (gsm7MaxChars : ℝ) * 100

theorem charEnhancementPct_eq_pct (totalBits msgLen : ℕ) :
    charEnhancementPct totalBits msgLen =
      (maxCharsAdjusted totalBits msgLen - (gsm7MaxChars : ℝ)) / (gsm7MaxChars : ℝ) * 100 := rfl

/-- One row of Tables 5–6 (`paper.md:306-389`): message length `L`, threshold width `x`,
reported `encoded` bits, reported `adjacent` bits, and implied absorbed count `k`. -/
@[ext] structure Table5Row where
  /-- Total length `L_{T_n}` of the 5-message test case. -/
  msgLen : ℕ
  /-- Magnitude bit width `x` (`3` for `T = 7`, `4` for `T = 15`). -/
  bitWidth : ℕ
  /-- Reported `encode.txt` bit length. -/
  encBits : ℕ
  /-- Reported `adjacent.txt` bit length. -/
  adjBits : ℕ
  /-- Exact absorbed adjacent symbol count `k` satisfying `adjBits = (L - 1) + k * (x + 1)`. -/
  absorbedCount : ℕ
  deriving DecidableEq, Repr

end Papers.arxiv_2312_12495
