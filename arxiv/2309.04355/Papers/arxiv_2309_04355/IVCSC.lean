module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Skyler Ruiter, Seth Wolfgang, Marc Tunnell,
   Timothy Triche, Erin Carrier, Zachary DeBruine, "Value-Compressed Sparse Column (VCSC):
   Sparse Matrix Storage for Redundant Data", arXiv:2309.04355,
   https://arxiv.org/abs/2309.04355, DOI: https://doi.org/10.1109/BigData62323.2024.10825091.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04355.BytePacking
public import Papers.arxiv_2309_04355.Formats

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Index- and Value-Compressed Sparse Column (IVCSC) Format and Equation (3)

This module formalizes the Index- and Value-Compressed Sparse Column (IVCSC) format from
`arXiv:2309.04355` (Section 3.2, `main.tex:231-265`), including:

1. Fixed-width value codecs (`ValueCodec`, with standard 1-, 2-, 4-, and 8-byte integer codecs
   matching Table 1).
2. `IVCSCSection`, `IVCSCColumn`, and `IVCSCMatrix` encoding each column as a sequence of
   `(unique value, 1-byte index width, positive-delta byte-packed indices, zero delimiter)`
   sections.
3. Literal single-array flat byte serialization (`IVCSCColumn.encodeBytes`) and streaming
   prefix-free deserialization (`decodeIVCSCColumnBytes`) with lossless round-trip verification.
4. Exact byte-size proof matching Equation (3) (`eq:ivcscmem`, `main.tex:253-258`) and tight
   index byte-width bounds (`idxWidth ≤ w` when `m ≤ 256 ^ w`, and `idxWidth = 1` for dense
   constant columns).

All results are proved strictly under standard Lean axioms.

## Main definitions

* `ValueCodec`, `uint8Codec`, `uint16Codec`, `uint32Codec`, `uint64Codec`
* `IVCSCSection`, `IVCSCColumn`, `IVCSCMatrix`
* `IVCSCColumn.encodeBytes`, `decodeIVCSCSection`, `decodeIVCSCColumnBytes`
* `IVCSCMatrix.ofVCSC`, `IVCSCMatrix.ofMatrix`, `IVCSCMatrix.ofCOO`, `IVCSCMatrix.toMatrix`

## Main results

* `IVCSCColumn.decodeBytes_encodeBytes` — lossless flat-byte single-array round-trip.
* `IVCSCColumn.byteSize_eq_header_add_encodeBytes` — serialized byte count plus 8-byte `len`
  header matches Equation (3) (`eq:ivcscmem`).
* `IVCSCMatrix.byteSize_eq_formula` — exact Equation (3) formula in terms of `colNUniq`,
  `colValRows`, and per-section `idxWidth`.
* `IVCSCMatrix.toMatrix_ofVCSC`, `IVCSCMatrix.toMatrix_ofMatrix`, `IVCSCMatrix.toMatrix_ofCOO` —
  lossless matrix round-trip conversions.
-/

public section

namespace Papers.arxiv_2309_04355

/-! ### Fixed-width value serialization codecs -/

/-- A lossless fixed-width `valSize`-byte serializer/deserializer for matrix values of type `α`. -/
@[ext]
public structure ValueCodec (α : Type*) (valSize : ℕ) where
  /-- Encodes a value into exactly `valSize` bytes. -/
  encode : α → List UInt8
  /-- Decodes a `valSize`-byte slice back to a value. -/
  decode : List UInt8 → α
  /-- Every encoded value has length `valSize`. -/
  length_encode : ∀ a, (encode a).length = valSize
  /-- Lossless value round-trip. -/
  decode_encode : ∀ a, decode (encode a) = a

/-- 1-byte lossless codec for `UInt8`. -/
public def uint8Codec : ValueCodec UInt8 1 where
  encode a := packNat 1 a.toNat
  decode bs := UInt8.ofNat (unpackNat bs)
  length_encode _ := packNat_length 1 _
  decode_encode a := by
    have hlt : a.toNat < 256 ^ 1 := by simpa using a.toBitVec.isLt
    rw [unpackNat_packNat hlt]
    exact UInt8.ofNat_toNat

/-- 2-byte lossless codec for `UInt16`. -/
public def uint16Codec : ValueCodec UInt16 2 where
  encode a := packNat 2 a.toNat
  decode bs := UInt16.ofNat (unpackNat bs)
  length_encode _ := packNat_length 2 _
  decode_encode a := by
    have hlt : a.toNat < 256 ^ 2 := by
      have h := a.toBitVec.isLt
      exact lt_of_lt_of_eq h (by norm_num)
    rw [unpackNat_packNat hlt]
    exact UInt16.ofNat_toNat

/-- 4-byte lossless codec for `UInt32`. -/
public def uint32Codec : ValueCodec UInt32 4 where
  encode a := packNat 4 a.toNat
  decode bs := UInt32.ofNat (unpackNat bs)
  length_encode _ := packNat_length 4 _
  decode_encode a := by
    have hlt : a.toNat < 256 ^ 4 := by
      have h := a.toBitVec.isLt
      exact lt_of_lt_of_eq h (by norm_num)
    rw [unpackNat_packNat hlt]
    exact UInt32.ofNat_toNat

/-- 8-byte lossless codec for `UInt64`. -/
public def uint64Codec : ValueCodec UInt64 8 where
  encode a := packNat 8 a.toNat
  decode bs := UInt64.ofNat (unpackNat bs)
  length_encode _ := packNat_length 8 _
  decode_encode a := by
    have hlt : a.toNat < 256 ^ 8 := by
      have h := a.toBitVec.isLt
      exact lt_of_lt_of_eq h (by norm_num)
    rw [unpackNat_packNat hlt]
    exact UInt64.ofNat_toNat

/-! ### IVCSC sections, columns, and matrices -/

/-- A single unique-value section in an IVCSC column (`main.tex:235-236`): stores a nonzero value,
its minimal index byte width `idxWidth`, and its nonempty positive-delta encoded row indices. -/
@[ext]
public structure IVCSCSection (m : ℕ) (α : Type*) [Zero α] where
  /-- Unique nonzero value for this section. -/
  value : α
  /-- Minimum byte width (`idxWid_j ≥ 1`) for byte-packing `deltas`. -/
  idxWidth : ℕ
  /-- Nonempty positive-delta encoded row indices. -/
  deltas : List ℕ
  /-- Stored value is nonzero. -/
  value_ne_zero : value ≠ 0
  /-- Every unique value in a column occurs at least once (`nnz_j ≥ 1`). -/
  deltas_ne_nil : deltas ≠ []
  /-- Every delta after the initial entry is strictly positive (unambiguous zero delimiter). -/
  deltas_tail_pos : ∀ d ∈ deltas.tail, 0 < d
  /-- Byte width equals the exact minimum width `listByteWidth deltas`. -/
  idxWidth_eq : idxWidth = listByteWidth deltas
  /-- Every decoded row index is `< m`. -/
  decoded_lt : ∀ r ∈ positiveDeltaDecode deltas, r < m

/-- Decodes the row indices of an `IVCSCSection` as `List (Fin m)`. -/
public def IVCSCSection.decodedRows {m : ℕ} {α : Type*} [Zero α] (sec : IVCSCSection m α) :
    List (Fin m) :=
  (positiveDeltaDecode sec.deltas).pmap (fun r hr ↦ ⟨r, hr⟩) sec.decoded_lt

/-- Mapping `Fin.val` over `sec.decodedRows` recovers `positiveDeltaDecode sec.deltas`. -/
public theorem IVCSCSection.decodedRows_map_val {m : ℕ} {α : Type*} [Zero α]
    (sec : IVCSCSection m α) :
    sec.decodedRows.map Fin.val = positiveDeltaDecode sec.deltas := by
  unfold IVCSCSection.decodedRows
  rw [List.map_pmap]
  simp

/-- `sec.decodedRows` has length equal to `sec.deltas.length` (`nnz_j`). -/
@[simp]
public theorem IVCSCSection.decodedRows_length {m : ℕ} {α : Type*} [Zero α]
    (sec : IVCSCSection m α) :
    sec.decodedRows.length = sec.deltas.length := by
  rw [← List.length_map (f := Fin.val), sec.decodedRows_map_val, positiveDeltaDecode_length]

/-- `sec.decodedRows` is nonempty. -/
public theorem IVCSCSection.decodedRows_ne_nil {m : ℕ} {α : Type*} [Zero α]
    (sec : IVCSCSection m α) :
    sec.decodedRows ≠ [] := by
  intro h
  have hlen := sec.decodedRows_length
  rw [h, List.length_nil] at hlen
  exact sec.deltas_ne_nil (List.eq_nil_of_length_eq_zero hlen.symm)

/-- `sec.decodedRows` is strictly increasing. -/
public theorem IVCSCSection.decodedRows_pairwise {m : ℕ} {α : Type*} [Zero α]
    (sec : IVCSCSection m α) :
    sec.decodedRows.Pairwise (· < ·) := by
  have hnat : (sec.decodedRows.map Fin.val).Pairwise (· < ·) := by
    rw [sec.decodedRows_map_val]
    exact positiveDeltaDecode_pairwise sec.deltas_tail_pos
  exact (List.pairwise_map (f := Fin.val)).mp hnat

/-- `sec.idxWidth ≥ 1`. -/
public theorem IVCSCSection.one_le_idxWidth {m : ℕ} {α : Type*} [Zero α]
    (sec : IVCSCSection m α) :
    1 ≤ sec.idxWidth := by
  rw [sec.idxWidth_eq]
  exact one_le_listByteWidth sec.deltas

/-- Re-encoding `sec.decodedRows.map Fin.val` recovers `sec.deltas`. -/
public theorem IVCSCSection.positiveDeltaEncode_decodedRows {m : ℕ} {α : Type*} [Zero α]
    (sec : IVCSCSection m α) :
    positiveDeltaEncode (sec.decodedRows.map Fin.val) = sec.deltas := by
  rw [sec.decodedRows_map_val]
  exact positiveDeltaEncode_decode sec.deltas

private theorem decodedRows_map_val_pairwise {m : ℕ} {α : Type*} [Zero α]
    (sec : IVCSCSection m α) :
    (sec.decodedRows.map Fin.val).Pairwise (· < ·) := by
  rw [sec.decodedRows_map_val]
  exact positiveDeltaDecode_pairwise sec.deltas_tail_pos

private theorem decodedRows_map_val_lt {m : ℕ} {α : Type*} [Zero α] (sec : IVCSCSection m α) :
    ∀ r ∈ sec.decodedRows.map Fin.val, r < m := by
  rw [sec.decodedRows_map_val]
  exact sec.decoded_lt

/-- If `m ≤ 256 ^ w` with `1 ≤ w`, then every section's index byte width satisfies `idxWidth ≤ w`.
-/
public theorem IVCSCSection.idxWidth_le_of_rows {m w : ℕ} {α : Type*} [Zero α]
    (sec : IVCSCSection m α) (hw : 1 ≤ w) (hm : m ≤ 256 ^ w) :
    sec.idxWidth ≤ w := by
  rw [sec.idxWidth_eq, ← sec.positiveDeltaEncode_decodedRows]
  exact listByteWidth_positiveDeltaEncode_le_of_rows hw hm
    (decodedRows_map_val_pairwise sec) (decodedRows_map_val_lt sec)

/-- Tight gap bound on `sec.idxWidth`: `sec.idxWidth ≤ byteWidth (m - sec.deltas.length + 1)`. -/
public theorem IVCSCSection.idxWidth_le_gap {m : ℕ} {α : Type*} [Zero α]
    (sec : IVCSCSection m α) :
    sec.idxWidth ≤ byteWidth (m - sec.deltas.length + 1) := by
  have hlen : (sec.decodedRows.map Fin.val).length = sec.deltas.length := by simp
  rw [sec.idxWidth_eq]
  apply listByteWidth_le_of_le
  intro d hd
  rw [← sec.positiveDeltaEncode_decodedRows] at hd
  have hgap := positiveDeltaEncode_le_gap
    (decodedRows_map_val_pairwise sec) (decodedRows_map_val_lt sec) d hd
  rwa [hlen] at hgap

/-- A dense section covering all `m` rows has minimal byte width `1` (`idxWidth = 1`). -/
public theorem IVCSCSection.idxWidth_eq_one_of_dense {m : ℕ} {α : Type*} [Zero α]
    (sec : IVCSCSection m α) (hdense : sec.deltas.length = m) :
    sec.idxWidth = 1 := by
  rw [sec.idxWidth_eq, ← sec.positiveDeltaEncode_decodedRows]
  exact listByteWidth_positiveDeltaEncode_dense
    (decodedRows_map_val_pairwise sec) (decodedRows_map_val_lt sec) (by simp [hdense])

/-- Single-section byte serialization (`main.tex:235-236`): value bytes, 1-byte index width, and
zero-delimited byte-packed positive deltas. -/
public def IVCSCSection.encodeBytes {m valSize : ℕ} {α : Type*} [Zero α]
    (codec : ValueCodec α valSize) (sec : IVCSCSection m α) : List UInt8 :=
  codec.encode sec.value ++ [UInt8.ofNat sec.idxWidth] ++ encodeDeltaBytes sec.idxWidth sec.deltas

/-- Exact serialized byte length of a single `IVCSCSection`:
`valSize + 1 + (sec.deltas.length + 1) * sec.idxWidth`. -/
public theorem IVCSCSection.encodeBytes_length {m valSize : ℕ} {α : Type*} [Zero α]
    (codec : ValueCodec α valSize) (sec : IVCSCSection m α) :
    (sec.encodeBytes codec).length = valSize + 1 + (sec.deltas.length + 1) * sec.idxWidth := by
  unfold IVCSCSection.encodeBytes
  simp only [List.length_append, codec.length_encode, List.length_cons, List.length_nil,
    encodeDeltaBytes_length]

/-- Single column of an IVCSC matrix (`main.tex:234-243`): a list of `IVCSCSection`s with
distinct unique nonzero values and disjoint row-index sets. -/
@[ext]
public structure IVCSCColumn (m : ℕ) (α : Type*) [Zero α] where
  /-- Encoded unique-value sections in the column. -/
  sections : List (IVCSCSection m α)
  /-- Unique values across sections are pairwise distinct. -/
  values_nodup : (sections.map IVCSCSection.value).Nodup
  /-- Decoded row indices across all sections are pairwise distinct. -/
  rows_nodup : (sections.flatMap IVCSCSection.decodedRows).Nodup

/-- Index- and Value-Compressed Sparse Column (IVCSC) sparse matrix (`main.tex:231-265`). -/
@[ext]
public structure IVCSCMatrix (m n : ℕ) (α : Type*) [Zero α] where
  /-- Per-column IVCSC storage. -/
  cols : Fin n → IVCSCColumn m α

/-- Flat `(row, value)` pairs of an `IVCSCColumn`. -/
public def IVCSCColumn.pairs {m : ℕ} {α : Type*} [Zero α] (col : IVCSCColumn m α) :
    List (Fin m × α) :=
  col.sections.flatMap (fun s ↦ s.decodedRows.map (fun r ↦ (r, s.value)))

/-- Projecting row coordinates of `col.pairs` gives the concatenated decoded rows. -/
public theorem IVCSCColumn.pairs_map_fst {m : ℕ} {α : Type*} [Zero α] (col : IVCSCColumn m α) :
    col.pairs.map Prod.fst = col.sections.flatMap IVCSCSection.decodedRows := by
  unfold IVCSCColumn.pairs
  simp [List.map_flatMap, List.map_map, Function.comp_def]

/-- Row coordinates in `col.pairs` are duplicate-free. -/
public theorem IVCSCColumn.pairs_fst_nodup {m : ℕ} {α : Type*} [Zero α] (col : IVCSCColumn m α) :
    (col.pairs.map Prod.fst).Nodup := by
  rw [col.pairs_map_fst]
  exact col.rows_nodup

/-- Every value in `col.pairs` is nonzero. -/
public theorem IVCSCColumn.pairs_val_ne_zero {m : ℕ} {α : Type*} [Zero α]
    (col : IVCSCColumn m α) {p : Fin m × α} (hp : p ∈ col.pairs) : p.2 ≠ 0 := by
  unfold IVCSCColumn.pairs at hp
  simp only [List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨s, _, r, _, rfl⟩
  exact s.value_ne_zero

private theorem find?_pair_ivcsc {m : ℕ} {α : Type*} {l : List (Fin m × α)} {i : Fin m} {v : α}
    (hnodup : (l.map Prod.fst).Nodup) (hmem : (i, v) ∈ l) :
    l.find? (fun p ↦ decide (p.1 = i)) = some (i, v) := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simp
    · have hne : hd.1 ≠ i := by
        intro heq
        apply hnodup.1
        rw [heq]
        exact List.mem_map.mpr ⟨(i, v), hmem, rfl⟩
      simp only [List.find?_cons, decide_eq_false_iff_not.mpr hne]
      exact ih hnodup.2 hmem

/-- Membership characterization for `IVCSCColumn.pairs`. -/
public theorem IVCSCColumn.mem_pairs_iff {m : ℕ} {α : Type*} [Zero α] (col : IVCSCColumn m α)
    {i : Fin m} {v : α} :
    (i, v) ∈ col.pairs ↔ ∃ s ∈ col.sections, s.value = v ∧ i ∈ s.decodedRows := by
  unfold IVCSCColumn.pairs
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, r, hr, rfl, rfl⟩
    exact ⟨s, hs, rfl, hr⟩
  · rintro ⟨s, hs, rfl, hi⟩
    exact ⟨s, hs, i, hi, rfl, rfl⟩

/-- Decodes an `IVCSCColumn` into a column vector `Fin m → α`. -/
public def IVCSCColumn.toCol {m : ℕ} {α : Type*} [Zero α] (col : IVCSCColumn m α) (i : Fin m) : α :=
  match col.pairs.find? (fun p ↦ decide (p.1 = i)) with
  | some p => p.2
  | none => 0

/-- Decodes an `IVCSCMatrix` into its dense `Matrix (Fin m) (Fin n) α`. -/
public def IVCSCMatrix.toMatrix {m n : ℕ} {α : Type*} [Zero α] (M : IVCSCMatrix m n α) :
    Matrix (Fin m) (Fin n) α :=
  Matrix.of (fun i j ↦ (M.cols j).toCol i)

/-- Pointwise evaluation of `IVCSCMatrix.toMatrix`. -/
public theorem IVCSCMatrix.toMatrix_apply {m n : ℕ} {α : Type*} [Zero α] (M : IVCSCMatrix m n α)
    (i : Fin m) (j : Fin n) :
    M.toMatrix i j = (M.cols j).toCol i := by rfl

/-- Entry characterization for `IVCSCColumn.toCol`. -/
public theorem IVCSCColumn.toCol_eq_iff_mem {m : ℕ} {α : Type*} [Zero α]
    (col : IVCSCColumn m α) {i : Fin m} {v : α} (hv : v ≠ 0) :
    col.toCol i = v ↔ (i, v) ∈ col.pairs := by
  constructor
  · intro heq
    unfold IVCSCColumn.toCol at heq
    cases hfind : col.pairs.find? (fun p ↦ decide (p.1 = i)) with
    | none =>
      rw [hfind] at heq
      exact absurd heq.symm hv
    | some p =>
      rw [hfind] at heq
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      cases p with
      | mk r val =>
        simp only at hpred heq
        subst hpred; subst heq
        exact hmem
  · intro hmem
    unfold IVCSCColumn.toCol
    rw [find?_pair_ivcsc col.pairs_fst_nodup hmem]

/-- Entry characterization for `IVCSCMatrix.toMatrix`. -/
public theorem IVCSCMatrix.toMatrix_eq_iff_mem {m n : ℕ} {α : Type*} [Zero α]
    (M : IVCSCMatrix m n α) {i : Fin m} {j : Fin n} {v : α} (hv : v ≠ 0) :
    M.toMatrix i j = v ↔ (i, v) ∈ (M.cols j).pairs :=
  (M.cols j).toCol_eq_iff_mem hv

/-! ### Flat single-array byte serialization and streaming decoder (`main.tex:234-236`) -/

/-- Flat single-array byte representation of an `IVCSCColumn` (`main.tex:234-236`), concatenating
all encoded sections into one byte list. -/
public def IVCSCColumn.encodeBytes {m valSize : ℕ} {α : Type*} [Zero α]
    (codec : ValueCodec α valSize) (col : IVCSCColumn m α) : List UInt8 :=
  col.sections.flatMap (IVCSCSection.encodeBytes codec)

/-- Decodes one `(value, idxWidth, deltas)` section from the front of a flat IVCSC byte array. -/
public def decodeIVCSCSection {valSize : ℕ} {α : Type*} (codec : ValueCodec α valSize)
    (bytes : List UInt8) : Option ((α × ℕ × List ℕ) × List UInt8) :=
  if bytes.length < valSize + 1 then none
  else
    let v := codec.decode (bytes.take valSize)
    let afterVal := bytes.drop valSize
    match afterVal with
    | [] => none
    | wByte :: payload =>
      let w := wByte.toNat
      match decodeDeltaBytes w payload with
      | none => none
      | some (ds, rem) => some ((v, w, ds), rem)

private def decodeIVCSCColumnBytesAux {valSize : ℕ} {α : Type*} (codec : ValueCodec α valSize) :
    ℕ → List UInt8 → Option (List (α × ℕ × List ℕ))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: bs =>
    match decodeIVCSCSection codec (b :: bs) with
    | none => none
    | some (sec, rem) =>
      match decodeIVCSCColumnBytesAux codec fuel rem with
      | none => none
      | some secs => some (sec :: secs)

/-- Streaming decoder for an entire flat IVCSC column byte array (`main.tex:234-236`), decoding
consecutive sections until the byte array is exhausted. -/
public def decodeIVCSCColumnBytes {valSize : ℕ} {α : Type*} (codec : ValueCodec α valSize)
    (bytes : List UInt8) : Option (List (α × ℕ × List ℕ)) :=
  decodeIVCSCColumnBytesAux codec bytes.length bytes

/-- Prefix-free single-section streaming decode round-trip. -/
public theorem decodeIVCSCSection_encodeBytes_append {m valSize : ℕ} {α : Type*} [Zero α]
    (codec : ValueCodec α valSize) (sec : IVCSCSection m α) (rest : List UInt8)
    (hw_byte : sec.idxWidth < 256) :
    decodeIVCSCSection codec (sec.encodeBytes codec ++ rest) =
      some ((sec.value, sec.idxWidth, sec.deltas), rest) := by
  unfold IVCSCSection.encodeBytes decodeIVCSCSection
  set payload := encodeDeltaBytes sec.idxWidth sec.deltas ++ rest
  have hassoc : codec.encode sec.value ++ [UInt8.ofNat sec.idxWidth] ++
      encodeDeltaBytes sec.idxWidth sec.deltas ++ rest =
      codec.encode sec.value ++ (UInt8.ofNat sec.idxWidth :: payload) := by
    simp [payload, List.append_assoc]
  rw [hassoc]
  have hlen_val : (codec.encode sec.value).length = valSize := codec.length_encode sec.value
  have hlen : ¬ (codec.encode sec.value ++ (UInt8.ofNat sec.idxWidth :: payload)).length <
      valSize + 1 := by
    simp only [List.length_append, hlen_val, List.length_cons]
    omega
  have htake : (codec.encode sec.value ++ (UInt8.ofNat sec.idxWidth :: payload)).take valSize =
      codec.encode sec.value := by
    rw [List.take_append_of_le_length (le_of_eq hlen_val.symm),
      List.take_of_length_le (le_of_eq hlen_val)]
  have hdrop : (codec.encode sec.value ++ (UInt8.ofNat sec.idxWidth :: payload)).drop valSize =
      UInt8.ofNat sec.idxWidth :: payload := by
    rw [List.drop_append_of_le_length (le_of_eq hlen_val.symm),
      List.drop_eq_nil_of_le (le_of_eq hlen_val), List.nil_append]
  have hw_nat : (UInt8.ofNat sec.idxWidth).toNat = sec.idxWidth := by
    simp [Nat.mod_eq_of_lt hw_byte]
  have hval : codec.decode (codec.encode sec.value) = sec.value := codec.decode_encode sec.value
  have hdec : decodeDeltaBytes sec.idxWidth payload = some (sec.deltas, rest) := by
    cases hds : sec.deltas with
    | nil => exact absurd hds sec.deltas_ne_nil
    | cons d₀ ds =>
      have hw_pos : 0 < sec.idxWidth := sec.one_le_idxWidth
      have hd₀_lt : d₀ < 256 ^ sec.idxWidth := by
        rw [sec.idxWidth_eq]
        exact lt_pow_listByteWidth (by rw [hds]; exact List.mem_cons_self)
      have hpos : ∀ d ∈ ds, 0 < d := by
        have ht := sec.deltas_tail_pos
        rw [hds] at ht
        simpa using ht
      have hlt : ∀ d ∈ ds, d < 256 ^ sec.idxWidth := by
        intro d hd
        rw [sec.idxWidth_eq]
        exact lt_pow_listByteWidth (by rw [hds]; exact List.mem_cons_of_mem d₀ hd)
      have hpay : payload = encodeDeltaBytes sec.idxWidth (d₀ :: ds) ++ rest := by
        simp [payload, hds]
      rw [hpay]
      exact decodeDeltaBytes_encodeDeltaBytes_append hw_pos ds rest hd₀_lt hpos hlt
  simp only [hlen, ↓reduceIte, htake, hdrop, hval, hw_nat, hdec]

/-- Full flat-byte lossless round-trip for `IVCSCColumn` (`main.tex:234-236`): streaming
deserialization of `col.encodeBytes codec` recovers every `(value, idxWidth, deltas)` section
losslessly whenever each section's `idxWidth < 256` (automatic for all `m ≤ 256 ^ 255`). -/
public theorem IVCSCColumn.decodeBytes_encodeBytes {m valSize : ℕ} {α : Type*} [Zero α]
    (codec : ValueCodec α valSize) (col : IVCSCColumn m α)
    (hw_byte : ∀ s ∈ col.sections, s.idxWidth < 256) :
    decodeIVCSCColumnBytes codec (col.encodeBytes codec) =
      some (col.sections.map (fun s ↦ (s.value, s.idxWidth, s.deltas))) := by
  unfold IVCSCColumn.encodeBytes decodeIVCSCColumnBytes
  have haux : ∀ (secs : List (IVCSCSection m α)) (fuel : ℕ),
      secs.length ≤ fuel → (∀ s ∈ secs, s.idxWidth < 256) →
      decodeIVCSCColumnBytesAux codec fuel (secs.flatMap (IVCSCSection.encodeBytes codec)) =
        some (secs.map (fun s ↦ (s.value, s.idxWidth, s.deltas))) := by
    intro secs
    induction secs with
    | nil =>
      intro fuel _ _
      simp [decodeIVCSCColumnBytesAux]
    | cons s ss ih =>
      intro fuel hfuel hsecs
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
        have hs_w : s.idxWidth < 256 := hsecs s List.mem_cons_self
        have hss_w : ∀ x ∈ ss, x.idxWidth < 256 :=
          fun x hx ↦ hsecs x (List.mem_cons_of_mem s hx)
        have hne : (s.encodeBytes codec ++ ss.flatMap (IVCSCSection.encodeBytes codec)) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_append, s.encodeBytes_length, List.length_nil] at hlen
          omega
        cases hbytes : s.encodeBytes codec ++ ss.flatMap (IVCSCSection.encodeBytes codec) with
        | nil => exact absurd hbytes hne
        | cons b bs =>
          simp only [List.flatMap_cons, List.map_cons]
          rw [hbytes, decodeIVCSCColumnBytesAux]
          have hsec : decodeIVCSCSection codec (b :: bs) =
              some ((s.value, s.idxWidth, s.deltas),
                ss.flatMap (IVCSCSection.encodeBytes codec)) := by
            rw [← hbytes]
            exact decodeIVCSCSection_encodeBytes_append codec s _ hs_w
          rw [hsec]
          dsimp only
          rw [ih fuel (by simpa using hfuel) hss_w]
  have hlen_ge : col.sections.length ≤
      (col.sections.flatMap (IVCSCSection.encodeBytes codec)).length := by
    rw [List.length_flatMap]
    clear hw_byte
    induction col.sections with
    | nil => simp
    | cons s ss ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, s.encodeBytes_length]
      omega
  exact haux col.sections _ hlen_ge hw_byte

/-! ### Exact IVCSC byte size and Equation (3) (`eq:ivcscmem`) -/

/-- Byte size of an `IVCSCColumn` including the 8-byte `len` header (`eq:ivcscmem`,
`main.tex:253-258`). -/
public def IVCSCColumn.byteSize {m : ℕ} {α : Type*} [Zero α] (valSize : ℕ)
    (col : IVCSCColumn m α) : ℕ :=
  8 + col.sections.length * (valSize + 1) +
    (col.sections.map (fun s ↦ (s.deltas.length + 1) * s.idxWidth)).sum

/-- Total byte size of an `IVCSCMatrix` (`eq:ivcscmem`, `main.tex:253-258`). -/
public def IVCSCMatrix.byteSize {m n : ℕ} {α : Type*} [Zero α] (valSize : ℕ)
    (M : IVCSCMatrix m n α) : ℕ :=
  ∑ j : Fin n, (M.cols j).byteSize valSize

/-- The Equation (3) column byte-size formula equals `8` (the `len` header) plus the exact length
of the flat serialized byte array `col.encodeBytes codec`. -/
public theorem IVCSCColumn.byteSize_eq_header_add_encodeBytes {m valSize : ℕ} {α : Type*}
    [Zero α] (codec : ValueCodec α valSize) (col : IVCSCColumn m α) :
    col.byteSize valSize = 8 + (col.encodeBytes codec).length := by
  unfold IVCSCColumn.byteSize IVCSCColumn.encodeBytes
  rw [List.length_flatMap]
  have hsum : ∀ secs : List (IVCSCSection m α),
      (secs.map (fun s ↦ (s.encodeBytes codec).length)).sum =
        secs.length * (valSize + 1) +
          (secs.map (fun s ↦ (s.deltas.length + 1) * s.idxWidth)).sum := by
    intro secs
    induction secs with
    | nil => simp
    | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, s.encodeBytes_length, ih]
      ring
  rw [hsum col.sections, Nat.add_assoc]

/-- Each section's `deltas.length` equals the number of row occurrences `nnz_j` of its value in
column `j`. -/
public theorem IVCSCMatrix.section_deltas_length_eq_colValRows {m n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] (M : IVCSCMatrix m n α) (j : Fin n) {s : IVCSCSection m α}
    (hs : s ∈ (M.cols j).sections) :
    s.deltas.length = (colValRows M.toMatrix j s.value).card := by
  rw [← s.decodedRows_length]
  have hnodup : s.decodedRows.Nodup := s.decodedRows_pairwise.imp (fun h ↦ ne_of_lt h)
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, mem_colValRows, M.toMatrix_eq_iff_mem s.value_ne_zero]
  constructor
  · intro hi
    refine ⟨?_, s.value_ne_zero⟩
    unfold IVCSCColumn.pairs
    exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨i, hi, rfl⟩⟩
  · rintro ⟨hmem, -⟩
    unfold IVCSCColumn.pairs at hmem
    simp only [List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨s', hs', r, hr, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hval⟩
    rcases List.mem_iff_getElem.mp hs with ⟨k, hk, rfl⟩
    rcases List.mem_iff_getElem.mp hs' with ⟨k', hk', rfl⟩
    have hmap_eq : ((M.cols j).sections.map IVCSCSection.value)[k']'(by simpa using hk') =
        ((M.cols j).sections.map IVCSCSection.value)[k]'(by simpa using hk) := by
      simpa using hval
    have hkk : k' = k := (List.Nodup.getElem_inj_iff (M.cols j).values_nodup).mp hmap_eq
    subst hkk
    exact hr

/-- The number of sections in column `j` of an `IVCSCMatrix` equals `colNUniq M.toMatrix j`. -/
public theorem IVCSCMatrix.col_sections_length_eq_colNUniq {m n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] (M : IVCSCMatrix m n α) (j : Fin n) :
    (M.cols j).sections.length = colNUniq M.toMatrix j := by
  rw [← List.length_map (f := IVCSCSection.value),
    ← List.toFinset_card_of_nodup (M.cols j).values_nodup, colNUniq_eq_card]
  congr 1
  ext v
  simp only [List.mem_toFinset, List.mem_map, mem_colUniqueVals]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases List.exists_mem_of_ne_nil _ s.decodedRows_ne_nil with ⟨i, hi⟩
    have hpair : (i, s.value) ∈ (M.cols j).pairs := by
      unfold IVCSCColumn.pairs
      exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨i, hi, rfl⟩⟩
    exact ⟨i, (M.toMatrix_eq_iff_mem s.value_ne_zero).mpr hpair, s.value_ne_zero⟩
  · rintro ⟨i, hi, hnz⟩
    have hpair := (M.toMatrix_eq_iff_mem hnz).mp hi
    unfold IVCSCColumn.pairs at hpair
    simp only [List.mem_flatMap, List.mem_map] at hpair
    rcases hpair with ⟨s, hs, r, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    exact ⟨s, hs, heq.2⟩

/-- The sum of `deltas.length` across all sections in column `j` equals `colNnz M.toMatrix j`. -/
public theorem IVCSCMatrix.col_deltas_sum_eq_colNnz {m n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] (M : IVCSCMatrix m n α) (j : Fin n) :
    ((M.cols j).sections.map (fun s ↦ s.deltas.length)).sum = colNnz M.toMatrix j := by
  have h1 : ((M.cols j).sections.map (fun s ↦ s.deltas.length)).sum =
      ((M.cols j).sections.flatMap IVCSCSection.decodedRows).length := by
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left (fun s _ ↦ s.decodedRows_length.symm)
  rw [h1, ← List.toFinset_card_of_nodup (M.cols j).rows_nodup, colNnz_eq_card]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_flatMap, mem_colSupport]
  constructor
  · rintro ⟨s, hs, hi⟩
    have hpair : (i, s.value) ∈ (M.cols j).pairs := by
      unfold IVCSCColumn.pairs
      exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨i, hi, rfl⟩⟩
    rw [(M.toMatrix_eq_iff_mem s.value_ne_zero).mpr hpair]
    exact s.value_ne_zero
  · intro hne
    have hpair := (M.toMatrix_eq_iff_mem hne).mp rfl
    unfold IVCSCColumn.pairs at hpair
    simp only [List.mem_flatMap, List.mem_map] at hpair
    rcases hpair with ⟨s, hs, r, hr, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, -⟩
    exact ⟨s, hs, hr⟩

/-- **Equation (3) (`eq:ivcscmem`, `main.tex:253-258`)**: the byte size of any valid `IVCSCMatrix`
equals `∑_i (8 + nUniq_i * (valSize + 1) + ∑_j (nnz_{i,j} + 1) * idxWid_{i,j})`. -/
public theorem IVCSCMatrix.byteSize_eq_formula {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (valSize : ℕ) (M : IVCSCMatrix m n α) :
    M.byteSize valSize =
      ∑ j : Fin n,
        (8 + colNUniq M.toMatrix j * (valSize + 1) +
          ((M.cols j).sections.map (fun s ↦ (s.deltas.length + 1) * s.idxWidth)).sum) := by
  unfold IVCSCMatrix.byteSize IVCSCColumn.byteSize
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [M.col_sections_length_eq_colNUniq j]

/-- Total byte size of `IVCSCMatrix` equals the sum over columns of `8` plus the length of each
column's flat encoded byte array. -/
public theorem IVCSCMatrix.byteSize_eq_sum_encodeBytes {m n valSize : ℕ} {α : Type*} [Zero α]
    (codec : ValueCodec α valSize) (M : IVCSCMatrix m n α) :
    M.byteSize valSize = ∑ j : Fin n, (8 + ((M.cols j).encodeBytes codec).length) := by
  unfold IVCSCMatrix.byteSize
  refine Finset.sum_congr rfl (fun j _ ↦ (M.cols j).byteSize_eq_header_add_encodeBytes codec)

/-! ### Lossless conversions from VCSC, dense matrices, and COO -/

/-- Builds an `IVCSCSection` from a unique nonzero value and a nonempty strictly increasing list of
row indices in `Fin m`. -/
public def IVCSCSection.ofRows {m : ℕ} {α : Type*} [Zero α] (v : α) (hv : v ≠ 0)
    (rows : List (Fin m)) (hne : rows ≠ []) (hsort : rows.Pairwise (· < ·)) :
    IVCSCSection m α where
  value := v
  idxWidth := listByteWidth (positiveDeltaEncode (rows.map Fin.val))
  deltas := positiveDeltaEncode (rows.map Fin.val)
  value_ne_zero := hv
  deltas_ne_nil := by
    intro h
    have hlen := congrArg List.length h
    simp only [positiveDeltaEncode_length, List.length_map, List.length_nil] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen)
  deltas_tail_pos := positiveDeltaEncode_tail_pos (List.pairwise_map.mpr hsort)
  idxWidth_eq := rfl
  decoded_lt := by
    rw [positiveDeltaDecode_encode (List.pairwise_map.mpr hsort)]
    intro r hr
    rcases List.mem_map.mp hr with ⟨i, -, rfl⟩
    exact i.isLt

/-- `IVCSCSection.ofRows` decodes back to the exact input `rows`. -/
public theorem IVCSCSection.decodedRows_ofRows {m : ℕ} {α : Type*} [Zero α] (v : α) (hv : v ≠ 0)
    (rows : List (Fin m)) (hne : rows ≠ []) (hsort : rows.Pairwise (· < ·)) :
    (IVCSCSection.ofRows v hv rows hne hsort).decodedRows = rows := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [IVCSCSection.decodedRows_map_val]
  exact positiveDeltaDecode_encode (List.pairwise_map.mpr hsort)

/-- Converts a `VCSCColumn` into an `IVCSCColumn` by positive-delta encoding and byte-packing each
unique-value block (`main.tex:233-236`). -/
public def IVCSCColumn.ofVCSC {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α) :
    IVCSCColumn m α :=
  let mkSec : Fin col.values.length → IVCSCSection m α := fun k ↦
    IVCSCSection.ofRows (col.values[k.val]'k.isLt)
      (col.values_nonzero _ (List.getElem_mem k.isLt))
      (col.blockIndices k.val k.isLt)
      (col.blockIndices_ne_nil k.val k.isLt)
      (col.blockIndices_pairwise k.val k.isLt)
  { sections := (List.finRange col.values.length).map mkSec
    values_nodup := by
      have hmap : ((List.finRange col.values.length).map mkSec).map IVCSCSection.value =
          col.values := by
        rw [List.map_map]
        apply List.ext_getElem
        · simp
        · intro k hk₁ hk₂
          simp [mkSec, IVCSCSection.ofRows]
      rw [hmap]
      exact col.values_nodup
    rows_nodup := by
      have hflat : ((List.finRange col.values.length).map mkSec).flatMap
          IVCSCSection.decodedRows = col.indices := by
        rw [List.flatMap_map]
        have hcongr : (List.finRange col.values.length).flatMap
            (fun k ↦ (mkSec k).decodedRows) =
            (List.finRange col.values.length).flatMap
              (fun k ↦ col.blockIndices k.val k.isLt) := by
          congr 1
          funext k
          exact IVCSCSection.decodedRows_ofRows _ _ _ _ _
        rw [hcongr]
        exact col.flatMap_blockIndices
      rw [hflat]
      exact col.indices_nodup }

/-- `IVCSCColumn.ofVCSC` preserves every entry of `toCol`. -/
public theorem IVCSCColumn.toCol_ofVCSC {m : ℕ} {α : Type*} [Zero α] (col : VCSCColumn m α) :
    (IVCSCColumn.ofVCSC col).toCol = col.toCol := by
  have hpairs : ∀ (i : Fin m) (v : α),
      (i, v) ∈ (IVCSCColumn.ofVCSC col).pairs ↔ (i, v) ∈ col.pairs := by
    intro i v
    unfold IVCSCColumn.pairs
    simp only [IVCSCColumn.ofVCSC, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    rw [col.mem_pairs_iff]
    constructor
    · rintro ⟨s, ⟨k, rfl⟩, r, hr, heq⟩
      rw [IVCSCSection.decodedRows_ofRows] at hr
      simp only [IVCSCSection.ofRows, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨k.val, k.isLt, rfl, hr⟩
    · rintro ⟨k, hk, rfl, hr⟩
      refine ⟨_, ⟨⟨k, hk⟩, rfl⟩, i, ?_, rfl⟩
      rw [IVCSCSection.decodedRows_ofRows]
      exact hr
  funext i
  by_cases h0 : col.toCol i = 0
  · rw [h0]
    by_contra hne
    have hmem := ((IVCSCColumn.ofVCSC col).toCol_eq_iff_mem hne).mp rfl
    have hcol := (col.toCol_eq_iff_mem hne).mpr ((hpairs i _).mp hmem)
    exact hne (hcol.symm.trans h0)
  · exact ((IVCSCColumn.ofVCSC col).toCol_eq_iff_mem h0).mpr
      ((hpairs i _).mpr ((col.toCol_eq_iff_mem h0).mp rfl))

/-- Converts a `VCSCMatrix` into an `IVCSCMatrix`. -/
public def IVCSCMatrix.ofVCSC {m n : ℕ} {α : Type*} [Zero α] (M : VCSCMatrix m n α) :
    IVCSCMatrix m n α where
  cols j := IVCSCColumn.ofVCSC (M.cols j)

/-- Lossless round-trip: `(IVCSCMatrix.ofVCSC M).toMatrix = M.toMatrix`. -/
public theorem IVCSCMatrix.toMatrix_ofVCSC {m n : ℕ} {α : Type*} [Zero α] (M : VCSCMatrix m n α) :
    (IVCSCMatrix.ofVCSC M).toMatrix = M.toMatrix := by
  ext i j
  rw [VCSCMatrix.toMatrix_apply]
  exact congrFun (IVCSCColumn.toCol_ofVCSC (M.cols j)) i

/-- Constructs an `IVCSCMatrix` from a dense matrix `A`. -/
public def IVCSCMatrix.ofMatrix {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) : IVCSCMatrix m n α :=
  IVCSCMatrix.ofVCSC (VCSCMatrix.ofMatrix A)

/-- Lossless round-trip: `(IVCSCMatrix.ofMatrix A).toMatrix = A`. -/
public theorem IVCSCMatrix.toMatrix_ofMatrix {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) :
    (IVCSCMatrix.ofMatrix A).toMatrix = A := by
  unfold IVCSCMatrix.ofMatrix
  rw [IVCSCMatrix.toMatrix_ofVCSC, VCSCMatrix.toMatrix_ofMatrix]

/-- Constructs an `IVCSCMatrix` from a `COOMatrix` (`main.tex:499`). -/
public def IVCSCMatrix.ofCOO {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : COOMatrix m n α) : IVCSCMatrix m n α :=
  IVCSCMatrix.ofMatrix C.toMatrix

/-- Lossless conversion from COO to IVCSC. -/
public theorem IVCSCMatrix.toMatrix_ofCOO {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : COOMatrix m n α) :
    (IVCSCMatrix.ofCOO C).toMatrix = C.toMatrix :=
  IVCSCMatrix.toMatrix_ofMatrix C.toMatrix

end Papers.arxiv_2309_04355

end
