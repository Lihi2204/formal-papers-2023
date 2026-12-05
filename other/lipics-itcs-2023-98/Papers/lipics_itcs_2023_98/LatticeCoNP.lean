module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prayaag Venkat, "Efficient Algorithms for
   Certifying Lower Bounds on the Discrepancy of Random Matrices", lipics-itcs-2023-98, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.98. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_98.PolyTimeLLLSpec
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD

/-!
# Polynomial-time `NP` and `coNP` verifiers for `GapSVP_{2k}` (definitions & soundness)

This module builds concrete multi-tape polynomial-time binary-certificate verifiers for
`GapSVP_{2k}` on integer and rational lattice bases and proves their multi-tape Turing machine
polynomial-time computability and universal soundness. Completeness with polynomial certificate
length via Banaszczyk's transference theorem is proved in `LatticeCoNPComplete.lean`.

## Main definitions

* `Papers.«lipics-itcs-2023-98».dualBasisVerifierInt`, `dualBasisVerifierRat`: polynomial-time
  `coNP` verifiers for `GapSVP_{2k}`.
* `Papers.«lipics-itcs-2023-98».shortVectorVerifierInt`, `shortVectorVerifierRat`:
  polynomial-time `NP` verifiers for `GapSVP`.

## Main results

* `Papers.«lipics-itcs-2023-98».dualBasisVerifierInt_computableInPolyTime`,
  `Papers.«lipics-itcs-2023-98».dualBasisVerifierRat_computableInPolyTime`: polynomial-time bounds.
* `Papers.«lipics-itcs-2023-98».dualBasisVerifierInt_sound`,
  `Papers.«lipics-itcs-2023-98».dualBasisVerifierRat_sound`: universal soundness (`r < λ₁(L)`).
* `Papers.«lipics-itcs-2023-98».shortVectorVerifierInt_computableInPolyTime`,
  `Papers.«lipics-itcs-2023-98».shortVectorVerifierRat_computableInPolyTime`,
  `Papers.«lipics-itcs-2023-98».shortVectorVerifierInt_sound`: polynomial-time `NP` verifier.
-/

public section

namespace Papers.lipics_itcs_2023_98

open Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra Cslib.Algorithms.LatticeReduction
open InnerProductSpace Module
open scoped IntTable RatTable RealInnerProductSpace

/-! ### Raw certificate types, encodings, and decoders -/

/-- Sign-magnitude pair `(isNeg, natAbs)` representing a binary integer inside decoded witnesses. -/
abbrev RawSignedInt : Type := Bool × ℕ

/-- Decode a sign-magnitude pair to `ℤ`. -/
@[expose] def decodeSignedInt (p : RawSignedInt) : ℤ :=
  if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)

/-- Encode `z : ℤ` as a sign-magnitude pair. -/
@[expose] def encodeSignedInt (z : ℤ) : RawSignedInt :=
  (decide (z < 0), z.natAbs)

theorem decodeSignedInt_encodeSignedInt (z : ℤ) : decodeSignedInt (encodeSignedInt z) = z := by
  unfold decodeSignedInt encodeSignedInt
  by_cases hz : z < 0
  · simp [hz, abs_of_neg hz]
  · simp [hz, abs_of_nonneg (not_lt.1 hz)]

/-- Binary encoding of `RawSignedInt`. -/
abbrev encRawSignedInt : RawSignedInt ↪ List Bool :=
  encPair encBool encNat

/-- Total polynomial-time decoder for `encRawSignedInt`. -/
@[expose] def decRawSignedInt : Decoder encRawSignedInt :=
  Decoder.pair Decoder.bool Decoder.nat

/-- Raw dual-basis certificate `((W_int, W_den), (V_int, V_den))` representing dual rows
`w_i = (W_den[i] + 1)⁻¹ • W_int[i]` and inverse columns `v_l = (V_den[l] + 1)⁻¹ • V_int[l]`. -/
abbrev RawDualCert : Type :=
  (List (List RawSignedInt) × List ℕ) × (List (List RawSignedInt) × List ℕ)

/-- Binary encoding of `RawDualCert`. -/
abbrev encRawDualCert : RawDualCert ↪ List Bool :=
  encPair
    (encPair (encList (encList encRawSignedInt)) (encList encNat))
    (encPair (encList (encList encRawSignedInt)) (encList encNat))

/-- Total polynomial-time decoder for `encRawDualCert`. -/
@[expose] def decRawDualCert : Decoder encRawDualCert :=
  Decoder.pair
    (Decoder.pair (Decoder.list (Decoder.list decRawSignedInt)) (Decoder.list Decoder.nat))
    (Decoder.pair (Decoder.list (Decoder.list decRawSignedInt)) (Decoder.list Decoder.nat))

/-- Raw short-vector certificate: integer coefficient list `c ∈ ℤ^k`. -/
abbrev RawShortCert : Type := List RawSignedInt

/-- Binary encoding of `RawShortCert`. -/
abbrev encRawShortCert : RawShortCert ↪ List Bool :=
  encList encRawSignedInt

/-- Total polynomial-time decoder for `encRawShortCert`. -/
@[expose] def decRawShortCert : Decoder encRawShortCert :=
  Decoder.list decRawSignedInt

/-! ### Executable polynomial-time checkers and binary-certificate verifiers -/

/-- Decode a raw signed-integer matrix into `List (List ℤ)`. -/
@[expose] def decodeIntMatrix (M : List (List RawSignedInt)) : List (List ℤ) :=
  M.map (List.map decodeSignedInt)

/-- Signed exact quotient `num / dw` (valid when `dw ∣ num.natAbs` and `dw > 0`). -/
@[expose] def exactDivInt (num : ℤ) (dw : ℕ) : ℤ :=
  if num < 0 then -((num.natAbs / dw : ℕ) : ℤ) else ((num.natAbs / dw : ℕ) : ℤ)

/-- Test whether positive `dw` divides `num : ℤ`. -/
@[expose] def dividesInt (num : ℤ) (dw : ℕ) : Bool :=
  ((num.natAbs / dw) * dw) == num.natAbs

/-- Structured dual-basis NO-instance checker on `(T, r)` and decoded certificate `cert`. -/
@[expose] def dualBasisCheckInt (inp : IntTable × ℚ) (cert : RawDualCert) : Bool :=
  let T := inp.1
  let r := inp.2
  let k := T.numRows
  let d := T.numCols
  let Wint := decodeIntMatrix cert.1.1
  let Wden := cert.1.2
  let Vint := decodeIntMatrix cert.2.1
  let Vden := cert.2.2
  let shapeOk :=
    decide (0 < k) && decide (0 ≤ r) &&
    (T.rows.length == k) && T.rows.all (fun row => row.length == d) &&
    (Wint.length == k) && Wint.all (fun row => row.length == d) && (Wden.length == k) &&
    (Vint.length == k) && Vint.all (fun row => row.length == k) && (Vden.length == k)
  let intOk := (List.range k).all fun i =>
    let dw := Wden.getD i 0 + 1
    let wi := Wint.getD i []
    (List.range k).all fun j =>
      dividesInt (dotIntList wi (T.rows.getD j [])) dw
  let invOk := (List.range k).all fun i =>
    let dw := Wden.getD i 0 + 1
    let wi := Wint.getD i []
    (List.range k).all fun l =>
      let dv := Vden.getD l 0 + 1
      let vl := Vint.getD l []
      let dot := ((List.range k).map fun j =>
        exactDivInt (dotIntList wi (T.rows.getD j [])) dw * vl.getD j 0).sum
      dot == (if i == l then (dv : ℤ) else 0)
  let normOk := (List.range k).all fun i =>
    let dw := Wden.getD i 0 + 1
    let wi := Wint.getD i []
    decide (dotIntList wi wi * (r.num * r.num) <
      ((dw : ℤ) * (dw : ℤ)) * ((r.den : ℤ) * (r.den : ℤ)))
  shapeOk && intOk && invOk && normOk

/-- Binary-certificate `coNP` verifier for `GapSVP_{2k}` on integer bases `(T, r)`. -/
@[expose] def dualBasisVerifierInt : (IntTable × ℚ) × List Bool → Bool :=
  Cslib.Complexity.witnessVerifier decRawDualCert (fun p => dualBasisCheckInt p.1 p.2)

/-- Binary-certificate `coNP` verifier for `GapSVP_{2k}` on rational bases `(M, r)`. -/
@[expose] def dualBasisVerifierRat (p : (RatTable × ℚ) × List Bool) : Bool :=
  if decide (p.1.1.numRows = 0) || decide (p.1.2 < 0) then false
  else
    let D := globalDenomProd p.1.1
    dualBasisVerifierInt ((scaleRatTable p.1.1, (D : ℚ) * p.1.2), p.2)

/-- Structured short-vector YES-instance checker on `(T, r)` and decoded coefficient list `c`. -/
@[expose] def shortVectorCheckInt (inp : IntTable × ℚ) (cert : RawShortCert) : Bool :=
  let T := inp.1
  let r := inp.2
  let k := T.numRows
  let d := T.numCols
  let c := cert.map decodeSignedInt
  let shapeOk :=
    decide (0 < k) && decide (0 ≤ r) &&
    (T.rows.length == k) && T.rows.all (fun row => row.length == d) &&
    (c.length == k)
  let v := (List.range d).map fun col =>
    ((List.range k).map fun i => c.getD i 0 * Cslib.rowEntry T.rows i col).sum
  let sq := dotIntList v v
  shapeOk && decide (0 < sq) &&
    decide (sq * ((r.den : ℤ) * (r.den : ℤ)) ≤ r.num * r.num)

/-- Binary-certificate `NP` verifier for `GapSVP` on integer bases `(T, r)`. -/
@[expose] def shortVectorVerifierInt : (IntTable × ℚ) × List Bool → Bool :=
  Cslib.Complexity.witnessVerifier decRawShortCert (fun p => shortVectorCheckInt p.1 p.2)

/-- Binary-certificate `NP` verifier for `GapSVP` on rational bases `(M, r)`. -/
@[expose] def shortVectorVerifierRat (p : (RatTable × ℚ) × List Bool) : Bool :=
  if decide (p.1.1.numRows = 0) || decide (p.1.2 < 0) then false
  else
    let D := globalDenomProd p.1.1
    shortVectorVerifierInt ((scaleRatTable p.1.1, (D : ℚ) * p.1.2), p.2)

/-! ### Semantic API lemmas for certificates and verifiers -/

theorem length_encRawSignedInt_encodeSignedInt (z : ℤ) :
    (encRawSignedInt (encodeSignedInt z)).length = z.natAbs.size + 3 := by
  simp only [encRawSignedInt, encodeSignedInt, length_encPair, encBool_apply,
    List.length_singleton, encNat_apply, Nat.size_eq_bits_len]
  omega

theorem length_frame_encRawDualCert (cert : RawDualCert) :
    (frame (encRawDualCert cert)).length =
      2 * (2 * (2 * (encList (encList encRawSignedInt) cert.1.1).length + 1 +
        (encList encNat cert.1.2).length) + 1 +
        (2 * (encList (encList encRawSignedInt) cert.2.1).length + 1 +
        (encList encNat cert.2.2).length)) + 1 := by
  simp [encRawDualCert, length_frame]

theorem decodeIntMatrix_ofFn {k d : ℕ} (f : Fin k → Fin d → ℤ) :
    decodeIntMatrix
        (List.ofFn fun i : Fin k => List.ofFn fun c : Fin d => encodeSignedInt (f i c)) =
      List.ofFn fun i : Fin k => List.ofFn fun c : Fin d => f i c := by
  simp [decodeIntMatrix, List.map_ofFn, Function.comp_def, decodeSignedInt_encodeSignedInt]

theorem dividesInt_mul_left (dw : ℕ) (hdw : 0 < dw) (z : ℤ) :
    dividesInt ((dw : ℤ) * z) dw = true := by
  unfold dividesInt
  rw [beq_iff_eq, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ hdw, mul_comm]

theorem dualBasisCheckInt_eq_true {T : IntTable} {r : ℚ} {cert : RawDualCert}
    (hk : 0 < T.numRows) (hr : 0 ≤ r)
    (hTrlen : T.rows.length = T.numRows) (hTrcols : ∀ row ∈ T.rows, row.length = T.numCols)
    (hWlen : (decodeIntMatrix cert.1.1).length = T.numRows)
    (hWcols : ∀ row ∈ decodeIntMatrix cert.1.1, row.length = T.numCols)
    (hWden : cert.1.2.length = T.numRows)
    (hVlen : (decodeIntMatrix cert.2.1).length = T.numRows)
    (hVcols : ∀ row ∈ decodeIntMatrix cert.2.1, row.length = T.numRows)
    (hVden : cert.2.2.length = T.numRows)
    (hint : ∀ i < T.numRows, ∀ j < T.numRows,
      dividesInt (dotIntList ((decodeIntMatrix cert.1.1).getD i []) (T.rows.getD j []))
        (cert.1.2.getD i 0 + 1) = true)
    (hinv : ∀ i < T.numRows, ∀ l < T.numRows,
      ((List.range T.numRows).map fun j =>
        exactDivInt (dotIntList ((decodeIntMatrix cert.1.1).getD i []) (T.rows.getD j []))
          (cert.1.2.getD i 0 + 1) * ((decodeIntMatrix cert.2.1).getD l []).getD j 0).sum =
        if i = l then ((cert.2.2.getD l 0 + 1 : ℕ) : ℤ) else 0)
    (hnorm : ∀ i < T.numRows,
      dotIntList ((decodeIntMatrix cert.1.1).getD i []) ((decodeIntMatrix cert.1.1).getD i []) *
        (r.num * r.num) <
        (((cert.1.2.getD i 0 + 1 : ℕ) : ℤ) * ((cert.1.2.getD i 0 + 1 : ℕ) : ℤ)) *
          ((r.den : ℤ) * (r.den : ℤ))) :
    dualBasisCheckInt (T, r) cert = true := by
  unfold dualBasisCheckInt
  simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, List.all_eq_true, List.mem_range]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hr⟩, hTrlen⟩, hTrcols⟩, hWlen⟩, hWcols⟩, hWden⟩, hVlen⟩, hVcols⟩, hVden⟩,
    hint⟩, hinv⟩, hnorm⟩

theorem dualBasisVerifierInt_frame (inp : IntTable × ℚ) (cert : RawDualCert) :
    dualBasisVerifierInt (inp, frame (encRawDualCert cert)) = dualBasisCheckInt inp cert := by
  unfold dualBasisVerifierInt
  simpa using (Cslib.Complexity.witnessVerifier_frame_append decRawDualCert
    (fun p : (IntTable × ℚ) × RawDualCert => dualBasisCheckInt p.1 p.2) inp cert [])

/-! ### Polynomial-time certificates for the verifiers -/

section PolyTimeVerifiers

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc

@[local fun_prop]
private theorem decodeSignedInt_poly {α : Type} {encIn : α ↪ List Bool}
    {f : α → RawSignedInt} (hf : ComputableInPolyTime f encIn encRawSignedInt) :
    ComputableInPolyTime (fun x => decodeSignedInt (f x)) encIn encIntBin :=
  intBin_signMagnitude.comp hf

@[local fun_prop]
private theorem decodeIntMatrix_poly {α : Type} {encIn : α ↪ List Bool}
    {f : α → List (List RawSignedInt)}
    (hf : ComputableInPolyTime f encIn (encList (encList encRawSignedInt))) :
    ComputableInPolyTime (fun x => decodeIntMatrix (f x)) encIn Cslib.encIntTable := by
  have hrow : ComputableInPolyTime (List.map decodeSignedInt)
      (encList encRawSignedInt) (encList encIntBin) :=
    mapWithInput id' (decodeSignedInt_poly (snd _ _))
  have hmat : ComputableInPolyTime decodeIntMatrix
      (encList (encList encRawSignedInt)) Cslib.encIntTable := by
    unfold decodeIntMatrix
    exact mapWithInput id' (hrow.comp (snd _ _))
  exact hmat.comp hf

@[local fun_prop]
private theorem exactDivInt_poly {α : Type} {encIn : α ↪ List Bool}
    {num : α → ℤ} {dw : α → ℕ}
    (hnum : ComputableInPolyTime num encIn encIntBin)
    (hdw : ComputableInPolyTime dw encIn encNat) :
    ComputableInPolyTime (fun x => exactDivInt (num x) (dw x)) encIn encIntBin := by
  unfold exactDivInt
  have hneg := intBin_isNeg.comp hnum
  have hq := binary_div' (intBin_natAbs.comp hnum) hdw
  have hres := hneg.ite' (intBin_neg.comp (intBin_natCast.comp hq)) (intBin_natCast.comp hq)
  exact hres.of_enc_eq fun x => congrArg encIntBin (by simp)

@[local fun_prop]
private theorem dividesInt_poly {α : Type} {encIn : α ↪ List Bool}
    {num : α → ℤ} {dw : α → ℕ}
    (hnum : ComputableInPolyTime num encIn encIntBin)
    (hdw : ComputableInPolyTime dw encIn encNat) :
    ComputableInPolyTime (fun x => dividesInt (num x) (dw x)) encIn encBool := by
  unfold dividesInt
  have hna := intBin_natAbs.comp hnum
  exact (binary_mul' (binary_div' hna hdw) hdw).beq hna

private theorem dualBasisCheckInt_poly :
    ComputableInPolyTime (fun p : (IntTable × ℚ) × RawDualCert => dualBasisCheckInt p.1 p.2)
      (encPair (encPair IntTable.enc encRat) encRawDualCert) encBool := by
  let encIn := encPair (encPair IntTable.enc encRat) encRawDualCert
  unfold dualBasisCheckInt
  have hT : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawDualCert => p.1.1)
      encIn IntTable.enc := (fst _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawDualCert => p.1.2)
      encIn encRat := (snd _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawDualCert => p.1.1.numRows)
      encIn encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawDualCert => p.1.1.numCols)
      encIn encUnary := by fun_prop
  have hTr : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawDualCert => p.1.1.rows)
      encIn Cslib.encIntTable := by fun_prop
  have hWint : ComputableInPolyTime
      (fun p : (IntTable × ℚ) × RawDualCert => decodeIntMatrix p.2.1.1)
      encIn Cslib.encIntTable :=
    decodeIntMatrix_poly ((fst _ _).comp ((fst _ _).comp (snd _ _)))
  have hWden : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawDualCert => p.2.1.2)
      encIn (encList encNat) := (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hVint : ComputableInPolyTime
      (fun p : (IntTable × ℚ) × RawDualCert => decodeIntMatrix p.2.2.1)
      encIn Cslib.encIntTable :=
    decodeIntMatrix_poly ((fst _ _).comp ((snd _ _).comp (snd _ _)))
  have hVden : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawDualCert => p.2.2.2)
      encIn (encList encNat) := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hshape : ComputableInPolyTime
      (fun p : (IntTable × ℚ) × RawDualCert =>
        decide (0 < p.1.1.numRows) && decide (0 ≤ p.1.2) &&
        (p.1.1.rows.length == p.1.1.numRows) &&
        p.1.1.rows.all (fun row => row.length == p.1.1.numCols) &&
        ((decodeIntMatrix p.2.1.1).length == p.1.1.numRows) &&
        (decodeIntMatrix p.2.1.1).all (fun row => row.length == p.1.1.numCols) &&
        (p.2.1.2.length == p.1.1.numRows) &&
        ((decodeIntMatrix p.2.2.1).length == p.1.1.numRows) &&
        (decodeIntMatrix p.2.2.1).all (fun row => row.length == p.1.1.numRows) &&
        (p.2.2.2.length == p.1.1.numRows))
      encIn encBool := by
    have h1 := unary_lt' (const 0) hk
    have h2 := rat_le' (const 0) hr
    have h3 := unary_beq ((length_list (encList encIntBin)).comp hTr) hk
    have h4 : ComputableInPolyTime
        (fun p : (IntTable × ℚ) × RawDualCert =>
          p.1.1.rows.all fun row => row.length == p.1.1.numCols)
        encIn encBool :=
      allWithInput hTr (unary_beq ((length_list encIntBin).comp (snd _ _)) (hd.comp (fst _ _)))
    have h5 := unary_beq ((length_list (encList encIntBin)).comp hWint) hk
    have h6 : ComputableInPolyTime
        (fun p : (IntTable × ℚ) × RawDualCert =>
          (decodeIntMatrix p.2.1.1).all fun row => row.length == p.1.1.numCols)
        encIn encBool :=
      allWithInput hWint (unary_beq ((length_list encIntBin).comp (snd _ _)) (hd.comp (fst _ _)))
    have h7 := unary_beq ((length_list encNat).comp hWden) hk
    have h8 := unary_beq ((length_list (encList encIntBin)).comp hVint) hk
    have h9 : ComputableInPolyTime
        (fun p : (IntTable × ℚ) × RawDualCert =>
          (decodeIntMatrix p.2.2.1).all fun row => row.length == p.1.1.numRows)
        encIn encBool :=
      allWithInput hVint (unary_beq ((length_list encIntBin).comp (snd _ _)) (hk.comp (fst _ _)))
    have h10 := unary_beq ((length_list encNat).comp hVden) hk
    exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
      (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5) h6) h7) h8) h9) h10
  have hintOk : ComputableInPolyTime
      (fun p : (IntTable × ℚ) × RawDualCert =>
        (List.range p.1.1.numRows).all fun i =>
          let dw := p.2.1.2.getD i 0 + 1
          let wi := (decodeIntMatrix p.2.1.1).getD i []
          (List.range p.1.1.numRows).all fun j =>
            dividesInt (dotIntList wi (p.1.1.rows.getD j [])) dw)
      encIn encBool := by
    refine allWithInput (unary_range' hk) ?_
    have hk1 := hk.comp (fst encIn encUnary)
    have hTr1 := hTr.comp (fst encIn encUnary)
    have hdw1 := binary_add' (listGetDWithInput (hWden.comp (fst encIn encUnary)) (snd _ _) 0)
      (const 1)
    have hwi1 := listGetDWithInput (hWint.comp (fst encIn encUnary)) (snd _ _) []
    refine allWithInput (unary_range' hk1) ?_
    have hdw2 := hdw1.comp (fst _ encUnary)
    have hwi2 := hwi1.comp (fst _ encUnary)
    have hbj2 := listGetDWithInput (hTr1.comp (fst _ encUnary)) (snd _ _) []
    exact dividesInt_poly (dotIntList_poly hwi2 hbj2) hdw2
  have hinvOk : ComputableInPolyTime
      (fun p : (IntTable × ℚ) × RawDualCert =>
        (List.range p.1.1.numRows).all fun i =>
          let dw := p.2.1.2.getD i 0 + 1
          let wi := (decodeIntMatrix p.2.1.1).getD i []
          (List.range p.1.1.numRows).all fun l =>
            let dv := p.2.2.2.getD l 0 + 1
            let vl := (decodeIntMatrix p.2.2.1).getD l []
            let dot := ((List.range p.1.1.numRows).map fun j =>
              exactDivInt (dotIntList wi (p.1.1.rows.getD j [])) dw * vl.getD j 0).sum
            dot == (if i == l then (dv : ℤ) else 0))
      encIn encBool := by
    refine allWithInput (unary_range' hk) ?_
    have hk1 := hk.comp (fst encIn encUnary)
    have hTr1 := hTr.comp (fst encIn encUnary)
    have hVint1 := hVint.comp (fst encIn encUnary)
    have hVden1 := hVden.comp (fst encIn encUnary)
    have hdw1 := binary_add' (listGetDWithInput (hWden.comp (fst encIn encUnary)) (snd _ _) 0)
      (const 1)
    have hwi1 := listGetDWithInput (hWint.comp (fst encIn encUnary)) (snd _ _) []
    have hi1 : ComputableInPolyTime (fun q : ((IntTable × ℚ) × RawDualCert) × ℕ => q.2)
        (encPair encIn encUnary) encUnary := snd _ _
    refine allWithInput (unary_range' hk1) ?_
    have hk2 := hk1.comp (fst _ encUnary)
    have hTr2 := hTr1.comp (fst _ encUnary)
    have hdw2 := hdw1.comp (fst _ encUnary)
    have hwi2 := hwi1.comp (fst _ encUnary)
    have hi2 := hi1.comp (fst _ encUnary)
    have hl2 : ComputableInPolyTime
        (fun q : (((IntTable × ℚ) × RawDualCert) × ℕ) × ℕ => q.2)
        (encPair (encPair encIn encUnary) encUnary) encUnary := snd _ _
    have hdv2 := binary_add' (listGetDWithInput (hVden1.comp (fst _ encUnary)) hl2 0) (const 1)
    have hvl2 := listGetDWithInput (hVint1.comp (fst _ encUnary)) hl2 []
    have hterms : ComputableInPolyTime
        (fun q : (((IntTable × ℚ) × RawDualCert) × ℕ) × ℕ =>
          (List.range q.1.1.1.1.numRows).map fun j =>
            exactDivInt (dotIntList ((decodeIntMatrix q.1.1.2.1.1).getD q.1.2 [])
              (q.1.1.1.1.rows.getD j [])) (q.1.1.2.1.2.getD q.1.2 0 + 1) *
            ((decodeIntMatrix q.1.1.2.2.1).getD q.2 []).getD j 0)
        (encPair (encPair encIn encUnary) encUnary) (encList encIntBin) := by
      refine mapWithInput (unary_range' hk2) ?_
      have hbj3 := listGetDWithInput (hTr2.comp (fst _ encUnary)) (snd _ _) []
      have hwi3 := hwi2.comp (fst _ encUnary)
      have hdw3 := hdw2.comp (fst _ encUnary)
      have hvlj3 := listGetDWithInput (hvl2.comp (fst _ encUnary)) (snd _ _) 0
      exact intBin_mul' (exactDivInt_poly (dotIntList_poly hwi3 hbj3) hdw3) hvlj3
    have hdot := intBin_sum.comp hterms
    have hrhs := (unary_beq hi2 hl2).ite (intBin_natCast.comp hdv2) (const 0)
    exact hdot.beq hrhs
  have hnormOk : ComputableInPolyTime
      (fun p : (IntTable × ℚ) × RawDualCert =>
        (List.range p.1.1.numRows).all fun i =>
          let dw := p.2.1.2.getD i 0 + 1
          let wi := (decodeIntMatrix p.2.1.1).getD i []
          decide (dotIntList wi wi * (p.1.2.num * p.1.2.num) <
            ((dw : ℤ) * (dw : ℤ)) * ((p.1.2.den : ℤ) * (p.1.2.den : ℤ))))
      encIn encBool := by
    refine allWithInput (unary_range' hk) ?_
    have hr1 := hr.comp (fst encIn encUnary)
    have hdw1 := intBin_natCast.comp
      (binary_add' (listGetDWithInput (hWden.comp (fst encIn encUnary)) (snd _ _) 0) (const 1))
    have hwi1 := listGetDWithInput (hWint.comp (fst encIn encUnary)) (snd _ _) []
    have hrnum := rat_num.comp hr1
    have hrden := intBin_natCast.comp (rat_den.comp hr1)
    exact intBin_lt' (intBin_mul' (dotIntList_poly hwi1 hwi1) (intBin_mul' hrnum hrnum))
      (intBin_mul' (intBin_mul' hdw1 hdw1) (intBin_mul' hrden hrden))
  exact bool_and' (bool_and' (bool_and' hshape hintOk) hinvOk) hnormOk

/-- `dualBasisVerifierInt` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem dualBasisVerifierInt_computableInPolyTime :
    ComputableInPolyTime dualBasisVerifierInt
      (encPair (encPair IntTable.enc encRat) encBits) encBool :=
  Cslib.Complexity.computableInPolyTime_witnessVerifier decRawDualCert dualBasisCheckInt_poly

/-- `dualBasisVerifierRat` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem dualBasisVerifierRat_computableInPolyTime :
    ComputableInPolyTime dualBasisVerifierRat
      (encPair (encPair RatTable.enc encRat) encBits) encBool := by
  let encIn := encPair (encPair RatTable.enc encRat) encBits
  unfold dualBasisVerifierRat
  have hM : ComputableInPolyTime (fun p : (RatTable × ℚ) × List Bool => p.1.1)
      encIn RatTable.enc := (fst _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : (RatTable × ℚ) × List Bool => p.1.2)
      encIn encRat := (snd _ _).comp (fst _ _)
  have hw : ComputableInPolyTime (fun p : (RatTable × ℚ) × List Bool => p.2)
      encIn encBits := snd _ _
  have hD := rat_natCast.comp (globalDenomProd_computableInPolyTime.comp hM)
  have harg := ((scaleRatTable_computableInPolyTime.comp hM).prod (rat_mul' hD hr)).prod hw
  have hkM : ComputableInPolyTime (fun p : (RatTable × ℚ) × List Bool => p.1.1.numRows)
      encIn encUnary := by fun_prop
  have hcond : ComputableInPolyTime
      (fun p : (RatTable × ℚ) × List Bool => decide (p.1.1.numRows = 0) || decide (p.1.2 < 0))
      encIn encBool :=
    bool_or' ((unary_beq hkM (const 0)).of_enc_eq fun p =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))) (rat_lt' hr (const 0))
  exact hcond.ite (const false) (dualBasisVerifierInt_computableInPolyTime.comp harg)

private theorem shortVectorCheckInt_poly :
    ComputableInPolyTime (fun p : (IntTable × ℚ) × RawShortCert => shortVectorCheckInt p.1 p.2)
      (encPair (encPair IntTable.enc encRat) encRawShortCert) encBool := by
  let encIn := encPair (encPair IntTable.enc encRat) encRawShortCert
  unfold shortVectorCheckInt
  have hT : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawShortCert => p.1.1)
      encIn IntTable.enc := (fst _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawShortCert => p.1.2)
      encIn encRat := (snd _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawShortCert => p.1.1.numRows)
      encIn encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawShortCert => p.1.1.numCols)
      encIn encUnary := by fun_prop
  have hTr : ComputableInPolyTime (fun p : (IntTable × ℚ) × RawShortCert => p.1.1.rows)
      encIn Cslib.encIntTable := by fun_prop
  have hc : ComputableInPolyTime
      (fun p : (IntTable × ℚ) × RawShortCert => p.2.map decodeSignedInt)
      encIn (encList encIntBin) :=
    mapWithInput (snd _ _) (decodeSignedInt_poly (snd _ _))
  have hshape : ComputableInPolyTime
      (fun p : (IntTable × ℚ) × RawShortCert =>
        decide (0 < p.1.1.numRows) && decide (0 ≤ p.1.2) &&
        (p.1.1.rows.length == p.1.1.numRows) &&
        p.1.1.rows.all (fun row => row.length == p.1.1.numCols) &&
        ((p.2.map decodeSignedInt).length == p.1.1.numRows))
      encIn encBool := by
    have h1 := unary_lt' (const 0) hk
    have h2 := rat_le' (const 0) hr
    have h3 := unary_beq ((length_list (encList encIntBin)).comp hTr) hk
    have h4 : ComputableInPolyTime
        (fun p : (IntTable × ℚ) × RawShortCert =>
          p.1.1.rows.all fun row => row.length == p.1.1.numCols)
        encIn encBool :=
      allWithInput hTr (unary_beq ((length_list encIntBin).comp (snd _ _)) (hd.comp (fst _ _)))
    have h5 := unary_beq ((length_list encIntBin).comp hc) hk
    exact bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5
  have hv : ComputableInPolyTime
      (fun p : (IntTable × ℚ) × RawShortCert =>
        (List.range p.1.1.numCols).map fun col =>
          ((List.range p.1.1.numRows).map fun i =>
            (p.2.map decodeSignedInt).getD i 0 * Cslib.rowEntry p.1.1.rows i col).sum)
      encIn (encList encIntBin) := by
    refine mapWithInput (unary_range' hd) ?_
    have hk1 := hk.comp (fst encIn encUnary)
    have hTr1 := hTr.comp (fst encIn encUnary)
    have hc1 := hc.comp (fst encIn encUnary)
    have hcol1 : ComputableInPolyTime (fun q : ((IntTable × ℚ) × RawShortCert) × ℕ => q.2)
        (encPair encIn encUnary) encUnary := snd _ _
    have hterms : ComputableInPolyTime
        (fun q : ((IntTable × ℚ) × RawShortCert) × ℕ =>
          (List.range q.1.1.1.numRows).map fun i =>
            (q.1.2.map decodeSignedInt).getD i 0 * Cslib.rowEntry q.1.1.1.rows i q.2)
        (encPair encIn encUnary) (encList encIntBin) := by
      refine mapWithInput (unary_range' hk1) ?_
      exact intBin_mul'
        (listGetDWithInput (hc1.comp (fst _ encUnary)) (snd _ _) 0)
        (Cslib.computableInPolyTime_rowEntry (hTr1.comp (fst _ encUnary)) (snd _ _)
          (hcol1.comp (fst _ encUnary)))
    exact intBin_sum.comp hterms
  have hsq := dotIntList_poly hv hv
  have hrnum := rat_num.comp hr
  have hrden := intBin_natCast.comp (rat_den.comp hr)
  exact bool_and' (bool_and' hshape (intBin_lt' (const 0) hsq))
    (intBin_le' (intBin_mul' hsq (intBin_mul' hrden hrden)) (intBin_mul' hrnum hrnum))

/-- `shortVectorVerifierInt` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem shortVectorVerifierInt_computableInPolyTime :
    ComputableInPolyTime shortVectorVerifierInt
      (encPair (encPair IntTable.enc encRat) encBits) encBool :=
  Cslib.Complexity.computableInPolyTime_witnessVerifier decRawShortCert shortVectorCheckInt_poly

/-- `shortVectorVerifierRat` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem shortVectorVerifierRat_computableInPolyTime :
    ComputableInPolyTime shortVectorVerifierRat
      (encPair (encPair RatTable.enc encRat) encBits) encBool := by
  let encIn := encPair (encPair RatTable.enc encRat) encBits
  unfold shortVectorVerifierRat
  have hM : ComputableInPolyTime (fun p : (RatTable × ℚ) × List Bool => p.1.1)
      encIn RatTable.enc := (fst _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : (RatTable × ℚ) × List Bool => p.1.2)
      encIn encRat := (snd _ _).comp (fst _ _)
  have hw : ComputableInPolyTime (fun p : (RatTable × ℚ) × List Bool => p.2)
      encIn encBits := snd _ _
  have hD := rat_natCast.comp (globalDenomProd_computableInPolyTime.comp hM)
  have harg := ((scaleRatTable_computableInPolyTime.comp hM).prod (rat_mul' hD hr)).prod hw
  have hkM : ComputableInPolyTime (fun p : (RatTable × ℚ) × List Bool => p.1.1.numRows)
      encIn encUnary := by fun_prop
  have hcond : ComputableInPolyTime
      (fun p : (RatTable × ℚ) × List Bool => decide (p.1.1.numRows = 0) || decide (p.1.2 < 0))
      encIn encBool :=
    bool_or' ((unary_beq hkM (const 0)).of_enc_eq fun p =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))) (rat_lt' hr (const 0))
  exact hcond.ite (const false) (shortVectorVerifierInt_computableInPolyTime.comp harg)

end PolyTimeVerifiers

/-! ### Universal soundness of the dual-basis NO-verifier -/

section Soundness

/-- Helper equating the list sum of `List.ofFn f` with the `Finset` sum `∑ i, f i`. -/
theorem list_sum_ofFn' {α : Type*} [AddCommMonoid α] {k : ℕ} (f : Fin k → α) :
    (List.ofFn f).sum = ∑ c : Fin k, f c := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]

/-- The `ℤ`-span of integer lattice rows is discrete in `EuclideanSpace ℝ (Fin d)`. -/
theorem discreteTopology_span_realRows {k d : ℕ} (B : Vector (Vector ℤ d) k) :
    DiscreteTopology (Submodule.span ℤ (Set.range (realRows B))) := by
  let Zstd : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
  have hle : Submodule.span ℤ (Set.range (realRows B)) ≤ Zstd := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, realRows_eq_intToEuclidean]
    have hdecomp : intToEuclidean (rows B i) =
        ∑ c : Fin d, (rows B i c) • (EuclideanSpace.basisFun (Fin d) ℝ).toBasis c := by
      ext c
      rw [intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply, WithLp.ofLp_sum,
        Finset.sum_apply]
      simp [EuclideanSpace.basisFun_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun c _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  exact DiscreteTopology.of_continuous_injective
    (continuous_subtype_val.subtype_mk _) (Submodule.inclusion_injective hle)

/-- When `dividesInt num dw = true`, `exactDivInt num dw * dw = num`. -/
theorem exactDivInt_mul_eq {num : ℤ} {dw : ℕ}
    (hdvd : dividesInt num dw = true) :
    exactDivInt num dw * (dw : ℤ) = num := by
  unfold dividesInt at hdvd
  have heq : (num.natAbs / dw) * dw = num.natAbs := beq_iff_eq.1 hdvd
  unfold exactDivInt
  by_cases hneg : num < 0
  · simp only [hneg, ↓reduceIte]
    have h1 : ((num.natAbs / dw : ℕ) : ℤ) * (dw : ℤ) = (num.natAbs : ℤ) := by exact_mod_cast heq
    have h2 : (num.natAbs : ℤ) = -num := by rw [← Int.abs_eq_natAbs, abs_of_neg hneg]
    linarith
  · simp only [hneg, ↓reduceIte]
    have h1 : ((num.natAbs / dw : ℕ) : ℤ) * (dw : ℤ) = (num.natAbs : ℤ) := by exact_mod_cast heq
    have h2 : (num.natAbs : ℤ) = num := by rw [← Int.abs_eq_natAbs, abs_of_nonneg (not_lt.1 hneg)]
    linarith

/-- List integer dot product agrees with `dotProduct` on fixed-length lists. -/
theorem dotIntList_eq_dotProduct {d : ℕ} {u v : List ℤ} (hu : u.length = d)
    (hv : v.length = d) :
    dotIntList u v = dotProduct (fun c : Fin d => u.getD c 0) (fun c : Fin d => v.getD c 0) := by
  rw [dotIntList_eq]
  have h : (u.zip v).map (fun p => p.1 * p.2) =
      List.ofFn fun c : Fin d => u.getD c 0 * v.getD c 0 := by
    apply List.ext_getElem (by simp [hu, hv])
    intro i hi _
    simp only [List.length_map, List.length_zip, hu, hv, min_self] at hi
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn,
      List.getD_eq_getElem _ _ (hu.symm ▸ hi), List.getD_eq_getElem _ _ (hv.symm ▸ hi)]
  rw [h, list_sum_ofFn']
  rfl

/-- **Universal Soundness of `dualBasisCheckInt`**: if `dualBasisCheckInt` accepts any certificate
on `(vecToIntTable B, r)`, then `0 ≤ r`, the rows of `B` are linearly independent, and
`(r : ℝ) < ZLattice.minimum (Submodule.span ℤ (Set.range (realRows B)))`. -/
theorem dualBasisCheckInt_sound {k d : ℕ} (B : Vector (Vector ℤ d) k) (r : ℚ) (cert : RawDualCert)
    (hacc : dualBasisCheckInt (vecToIntTable B, r) cert = true) :
    0 < k ∧ 0 ≤ r ∧ LinearIndependent ℝ (realRows B) ∧
      (r : ℝ) < ZLattice.minimum (Submodule.span ℤ (Set.range (realRows B))) := by
  unfold dualBasisCheckInt at hacc
  simp only [numRows_vecToIntTable, numCols_vecToIntTable, rows_vecToIntTable,
    Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hacc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hkpos, hr0⟩, hTrlen⟩, hTrcols⟩, hWlen⟩, hWcols⟩, hWdenlen⟩, hVlen⟩, hVcols⟩,
    hVdenlen⟩, hintOk⟩, hinvOk⟩, hnormOk⟩ := hacc
  set Wint := decodeIntMatrix cert.1.1
  set Wden := cert.1.2
  set Vint := decodeIntMatrix cert.2.1
  set Vden := cert.2.2
  have hWi_len : ∀ i : Fin k, (Wint.getD i []).length = d := fun i => by
    rw [List.getD_eq_getElem _ _ (hWlen.symm ▸ i.isLt)]
    exact hWcols _ (List.getElem_mem _)
  have hVl_len : ∀ l : Fin k, (Vint.getD l []).length = k := fun l => by
    rw [List.getD_eq_getElem _ _ (hVlen.symm ▸ l.isLt)]
    exact hVcols _ (List.getElem_mem _)
  -- Build the real dual vectors `w i` and integer matrix `Z`.
  let dw : Fin k → ℕ := fun i => Wden.getD i 0 + 1
  let wVec : Fin k → Fin d → ℤ := fun i c => (Wint.getD i []).getD c 0
  let w : Fin k → EuclideanSpace ℝ (Fin d) := fun i => ((dw i : ℝ)⁻¹) • intToEuclidean (wVec i)
  let Z : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j =>
    exactDivInt (dotIntList (Wint.getD i []) ((vecToLists B).getD j [])) (dw i)
  let Vmat : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun j l =>
    (((Vint.getD l []).getD j 0 : ℤ) : ℝ) / ((Vden.getD l 0 + 1 : ℕ) : ℝ)
  have hBlen : ∀ j : Fin k, ((vecToLists B).getD j []).length = d := fun j => by
    rw [List.getD_eq_getElem _ _ (hTrlen.symm ▸ j.isLt)]
    exact hTrcols _ (List.getElem_mem _)
  have hBget : ∀ (j : Fin k) (c : Fin d), ((vecToLists B).getD j []).getD c 0 = rows B j c := by
    intro j c
    rw [vecToLists_getD B j, List.getD_eq_getElem _ _ (by simp), rows_apply]
    simp
  -- Check `⟪w i, realRows B j⟫ = Z i j`.
  have hinner_Z : ∀ i j : Fin k, ⟪w i, realRows B j⟫ = (Z i j : ℝ) := by
    intro i j
    have hdvd : dividesInt (dotIntList (Wint.getD i []) ((vecToLists B).getD j [])) (dw i) = true :=
      hintOk i i.isLt j j.isLt
    have hmul : Z i j * (dw i : ℤ) = dotIntList (Wint.getD i []) ((vecToLists B).getD j []) :=
      exactDivInt_mul_eq hdvd
    have hdot : dotIntList (Wint.getD i []) ((vecToLists B).getD j []) =
        dotProduct (wVec i) (rows B j) := by
      rw [dotIntList_eq_dotProduct (hWi_len i) (hBlen j)]
      congr 1; funext c; exact hBget j c
    have hdw0 : (dw i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [show w i = ((dw i : ℝ)⁻¹) • intToEuclidean (wVec i) from rfl, real_inner_smul_left,
      realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean,
      intToEuclidean_eq_ratToEuclidean, inner_ratToEuclidean]
    have hdotR : ((dotProduct (fun c => (wVec i c : ℚ)) (fun c => (rows B j c : ℚ)) : ℚ) : ℝ) =
        ((Z i j : ℝ) * (dw i : ℝ)) := by
      have h1 : (dotProduct (wVec i) (rows B j) : ℤ) = Z i j * (dw i : ℤ) :=
        hdot.symm.trans hmul.symm
      have h2 : ((dotProduct (wVec i) (rows B j) : ℤ) : ℝ) = (Z i j : ℝ) * (dw i : ℝ) := by
        exact_mod_cast h1
      simpa [dotProduct] using h2
    rw [hdotR]
    field_simp [hdw0]
  -- Check `(Z.map Int.cast) * Vmat = 1`.
  have hZV : (Z.map (Int.cast : ℤ → ℝ)) * Vmat = 1 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinv := hinvOk i i.isLt l l.isLt
    have hdv_pos : (0 : ℝ) < ((Vden.getD l 0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hsum_int :
        (∑ j : Fin k, Z i j * (Vint.getD l []).getD j 0) =
          if i = l then ((Vden.getD l 0 + 1 : ℕ) : ℤ) else 0 := by
      have hlist :
          ((List.range k).map fun j =>
            exactDivInt (dotIntList (Wint.getD i []) ((vecToLists B).getD j [])) (dw i) *
              (Vint.getD l []).getD j 0) =
          List.ofFn fun j : Fin k => Z i j * (Vint.getD l []).getD j 0 := by
        apply List.ext_getElem (by simp)
        intro j hj _
        simp only [List.length_map, List.length_range] at hj
        simp [Z]
      rw [hlist, list_sum_ofFn'] at hinv
      by_cases hil : i = l
      · subst hil; simpa using hinv
      · have hne : (i : ℕ) ≠ (l : ℕ) := fun h => hil (Fin.ext h)
        simpa [hil, hne] using hinv
    have hsum_real :
        (∑ j : Fin k, (Z i j : ℝ) * (((Vint.getD l []).getD j 0 : ℤ) : ℝ)) =
          if i = l then ((Vden.getD l 0 + 1 : ℕ) : ℝ) else 0 := by
      have hcast := congrArg (Int.cast : ℤ → ℝ) hsum_int
      split_ifs at hcast ⊢ <;> simpa using hcast
    calc ∑ j : Fin k, (Z.map (Int.cast : ℤ → ℝ)) i j * Vmat j l
        = (∑ j : Fin k, (Z i j : ℝ) * (((Vint.getD l []).getD j 0 : ℤ) : ℝ)) /
            ((Vden.getD l 0 + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Vmat, mul_div_assoc]
      _ = (if i = l then ((Vden.getD l 0 + 1 : ℕ) : ℝ) else 0) /
            ((Vden.getD l 0 + 1 : ℕ) : ℝ) := by rw [hsum_real]
      _ = if i = l then 1 else 0 := by
          split_ifs
          · exact div_self hdv_pos.ne'
          · exact zero_div _
  -- Check `‖w i‖ * r < 1`.
  have hnorm_lt : ∀ i : Fin k, ‖w i‖ * (r : ℝ) < 1 := by
    intro i
    have hni := hnormOk i i.isLt
    have hdot_w : dotIntList (Wint.getD i []) (Wint.getD i []) = dotProduct (wVec i) (wVec i) :=
      dotIntList_eq_dotProduct (hWi_len i) (hWi_len i)
    rw [hdot_w] at hni
    have hdw_pos : (0 : ℝ) < (dw i : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hrden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
    have hnorm_w_sq : ‖w i‖ ^ 2 = ((dotProduct (wVec i) (wVec i) : ℤ) : ℝ) / (dw i : ℝ) ^ 2 := by
      rw [show w i = ((dw i : ℝ)⁻¹) • intToEuclidean (wVec i) from rfl, norm_smul, mul_pow,
        Real.norm_of_nonneg (inv_nonneg.2 hdw_pos.le), inv_pow, norm_sq_intToEuclidean]
      ring
    have hr_sq : (r : ℝ) ^ 2 = (r.num : ℝ) ^ 2 / (r.den : ℝ) ^ 2 := by
      have hq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
      rw [hq, div_pow]
    have hniR : ((dotProduct (wVec i) (wVec i) : ℤ) : ℝ) * ((r.num : ℝ) * (r.num : ℝ)) <
        ((dw i : ℝ) * (dw i : ℝ)) * ((r.den : ℝ) * (r.den : ℝ)) := by exact_mod_cast hni
    have hprod_sq : (‖w i‖ * (r : ℝ)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, hnorm_w_sq, hr_sq, one_pow, div_mul_div_comm,
        div_lt_one (by positivity)]
      linarith [show (r.num : ℝ) ^ 2 = (r.num : ℝ) * (r.num : ℝ) from sq _,
        show (dw i : ℝ) ^ 2 = (dw i : ℝ) * (dw i : ℝ) from sq _,
        show (r.den : ℝ) ^ 2 = (r.den : ℝ) * (r.den : ℝ) from sq _]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hprod_sq
  -- Linear independence of `realRows B` follows from `Z * Vmat = 1`.
  have hZ_inj : ∀ c : Fin k → ℝ, (Z.map (Int.cast : ℤ → ℝ)).mulVec c = 0 → c = 0 := by
    intro c hc
    have hdet : ((Z.map (Int.cast : ℤ → ℝ)).det) * Vmat.det = 1 := by
      rw [← Matrix.det_mul, hZV, Matrix.det_one]
    have hZdet : IsUnit (Z.map (Int.cast : ℤ → ℝ)).det :=
      isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at hdet
    have hVZ : Vmat * (Z.map (Int.cast : ℤ → ℝ)) = 1 := by
      have hinvL : (Z.map (Int.cast : ℤ → ℝ))⁻¹ * (Z.map (Int.cast : ℤ → ℝ)) = 1 :=
        Matrix.nonsing_inv_mul _ hZdet
      have hVeq : Vmat = (Z.map (Int.cast : ℤ → ℝ))⁻¹ := by
        calc Vmat = 1 * Vmat := (Matrix.one_mul _).symm
          _ = ((Z.map (Int.cast : ℤ → ℝ))⁻¹ * (Z.map (Int.cast : ℤ → ℝ))) * Vmat := by rw [hinvL]
          _ = (Z.map (Int.cast : ℤ → ℝ))⁻¹ * ((Z.map (Int.cast : ℤ → ℝ)) * Vmat) := by
              rw [Matrix.mul_assoc]
          _ = (Z.map (Int.cast : ℤ → ℝ))⁻¹ := by rw [hZV, Matrix.mul_one]
      rw [hVeq, hinvL]
    calc c = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec c := (Matrix.one_mulVec c).symm
      _ = (Vmat * (Z.map (Int.cast : ℤ → ℝ))).mulVec c := by rw [hVZ]
      _ = Vmat.mulVec ((Z.map (Int.cast : ℤ → ℝ)).mulVec c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Vmat.mulVec 0 := by rw [hc]
      _ = 0 := Matrix.mulVec_zero _
  have hli : LinearIndependent ℝ (realRows B) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hZc : (Z.map (Int.cast : ℤ → ℝ)).mulVec c = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      have h0 : ⟪w i, ∑ j : Fin k, c j • realRows B j⟫ = 0 := by rw [hc, inner_zero_right]
      rw [inner_sum] at h0
      simpa [inner_smul_right, hinner_Z, mul_comm] using h0
    exact fun j => congrFun (hZ_inj c hZc) j
  -- Every nonzero `x ∈ L` satisfies `(r : ℝ) < ‖x‖`.
  set L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range (realRows B))
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hb0 : realRows B ⟨0, hkpos⟩ ∈ L := Submodule.subset_span ⟨⟨0, hkpos⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hb0
    exact hli.ne_zero ⟨0, hkpos⟩ hb0
  have _ : DiscreteTopology L := discreteTopology_span_realRows B
  have hmin_gt : (r : ℝ) < ZLattice.minimum L := by
    obtain ⟨x, hxL, hx0, hxn⟩ := ZLattice.exists_norm_eq_minimum hL_ne
    rw [← hxn]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hxL
    have hc_ne : (fun j => (c j : ℝ)) ≠ 0 := by
      intro h0
      apply hx0
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : c j = 0 := by
        have h0j : (c j : ℝ) = 0 := congrFun h0 j
        exact_mod_cast h0j
      simp [hj]
    have hZc_ne : (Z.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (c j : ℝ)) ≠ 0 := fun h =>
      hc_ne (hZ_inj _ h)
    obtain ⟨i, hi⟩ : ∃ i : Fin k, (Z.mulVec c) i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hZc_ne
      ext i
      have h1 : (Z.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (c j : ℝ)) i =
          ((Z.mulVec c i : ℤ) : ℝ) := by
        simp [Matrix.mulVec, dotProduct]
      rw [h1, hall i]; simp
    have h1_le : (1 : ℝ) ≤ |((Z.mulVec c i : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |Z.mulVec c i| := Int.one_le_abs hi
      exact_mod_cast this
    have hinner_x : ⟪w i, ∑ j : Fin k, c j • realRows B j⟫ = ((Z.mulVec c i : ℤ) : ℝ) := by
      rw [inner_sum]
      simp only [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, hinner_Z, Matrix.mulVec, dotProduct,
        Int.cast_sum, Int.cast_mul, mul_comm]
    have hcs : (1 : ℝ) ≤ ‖w i‖ * ‖∑ j : Fin k, c j • realRows B j‖ := by
      calc (1 : ℝ) ≤ |⟪w i, ∑ j : Fin k, c j • realRows B j⟫| := hinner_x ▸ h1_le
        _ ≤ ‖w i‖ * ‖∑ j : Fin k, c j • realRows B j‖ := by
            simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (w i) _
    have hrR0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
    rcases hrR0.eq_or_lt with hr_eq | hr_pos
    · rw [← hr_eq]
      exact norm_pos_iff.2 hx0
    · have hmul := mul_le_mul_of_nonneg_left hcs hr_pos.le
      have hlt1 := hnorm_lt i
      have hnorm_pos : 0 < ‖∑ j : Fin k, c j • realRows B j‖ := norm_pos_iff.2 hx0
      nlinarith
  exact ⟨hkpos, hr0, hli, hmin_gt⟩

/-- **Universal Soundness of `dualBasisVerifierInt`**: if `dualBasisVerifierInt` accepts any
binary certificate on `(vecToIntTable B, r)`, then `(r : ℝ) < ZLattice.minimum L`. -/
theorem dualBasisVerifierInt_sound {k d : ℕ} (B : Vector (Vector ℤ d) k) (r : ℚ)
    (w : List Bool) (hacc : dualBasisVerifierInt ((vecToIntTable B, r), w) = true) :
    0 < k ∧ 0 ≤ r ∧ LinearIndependent ℝ (realRows B) ∧
      (r : ℝ) < ZLattice.minimum (Submodule.span ℤ (Set.range (realRows B))) := by
  obtain ⟨cert, -, -, hcheck⟩ := Cslib.Complexity.witnessVerifier_eq_true_iff.1 hacc
  exact dualBasisCheckInt_sound B r cert hcheck

/-- **Universal Soundness of `dualBasisVerifierRat`**: if `dualBasisVerifierRat` accepts any
binary certificate on `(M, r)`, then `(r : ℝ) < ZLattice.minimum L`. -/
theorem dualBasisVerifierRat_sound (M : RatTable) (r : ℚ) (w : List Bool)
    (hacc : dualBasisVerifierRat ((M, r), w) = true) :
    let b : Fin M.numRows → EuclideanSpace ℝ (Fin M.numCols) :=
      fun i => ratToEuclidean fun j => M.toMatrix i j
    0 < M.numRows ∧ 0 ≤ r ∧ LinearIndependent ℝ b ∧
      (r : ℝ) < ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
  intro b
  unfold dualBasisVerifierRat at hacc
  by_cases hbad : (decide (M.numRows = 0) || decide (r < 0)) = true
  · simp [hbad] at hacc
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hacc
  have hkpos : 0 < M.numRows := by
    have : M.numRows ≠ 0 := fun h0 => hbad (by simp [h0])
    omega
  have hr0 : 0 ≤ r := by
    by_contra hlt; push Not at hlt; exact hbad (by simp [hlt])
  let D : ℕ := globalDenomProd M
  have hDpos : 0 < D := globalDenomProd_pos M
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  let B : Vector (Vector ℤ M.numCols) M.numRows :=
    Vector.ofFn fun i => Vector.ofFn fun j =>
      let q := M.entry i j
      q.num * Int.ofNat (D / q.den)
  have hscale_eq : scaleRatTable M = vecToIntTable B := by
    refine Cslib.RowTable.eq_of_wellFormed_of_entry_eq (scaleRatTable_wellFormed M)
      (wellFormed_vecToIntTable B) (by rw [scaleRatTable_numRows, numRows_vecToIntTable])
      (by rw [scaleRatTable_numCols, numCols_vecToIntTable]) ?_
    intro i hi j hj
    rw [scaleRatTable_numRows] at hi
    rw [scaleRatTable_numCols] at hj
    rw [scaleRatTable_entry M hi hj, entry_vecToIntTable B hi hj]
    simp [B, D]
  rw [hscale_eq] at hacc
  obtain ⟨-, -, hliB, hminB⟩ := dualBasisVerifierInt_sound B ((D : ℚ) * r) w hacc
  -- `realRows B i = D • b i`
  have hdvd_entry : ∀ i j, (M.entry i j).den ∣ D := entry_den_dvd_globalDenomProd M
  have hrows_scale : ∀ i : Fin M.numRows, realRows B i = (D : ℝ) • b i := by
    intro i; ext c
    rw [realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply,
      PiLp.smul_apply, smul_eq_mul, show b i c = (M.toMatrix i c : ℝ) by
        simp [b, ratToEuclidean_apply]]
    have hq : M.toMatrix i c = M.entry i c := rfl
    rw [hq]; set q := M.entry i c
    have hdiv_mul : (D / q.den : ℕ) * q.den = D := Nat.div_mul_cancel (hdvd_entry i c)
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    have hden0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have hdiv_real : ((D / q.den : ℕ) : ℝ) = (D : ℝ) / (q.den : ℝ) := by
      rw [eq_div_iff hden0]; exact_mod_cast hdiv_mul
    have hBic : B[i][c] = q.num * Int.ofNat (D / q.den) := by simp [B, q]
    rw [rows_apply, hBic, Rat.cast_intCast, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast,
      hdiv_real, hq_eq]
    ring
  have hlib : LinearIndependent ℝ b := by
    have hfun : b = ((D : ℝ)⁻¹) • realRows B := by
      funext i; rw [Pi.smul_apply, hrows_scale i, smul_smul, inv_mul_cancel₀ hDposR.ne', one_smul]
    rw [hfun]
    exact hliB.units_smul (fun _ => Units.mk0 ((D : ℝ)⁻¹) (inv_ne_zero hDposR.ne'))
  set Lb : Submodule ℤ (EuclideanSpace ℝ (Fin M.numCols)) := Submodule.span ℤ (Set.range b)
  have hL_scale : Submodule.span ℤ (Set.range (realRows B)) =
      Lb.map ((LinearMap.lsmul ℝ _ (D : ℝ)).restrictScalars ℤ) := by
    dsimp only [Lb]
    rw [Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_range, Set.mem_image, LinearMap.coe_restrictScalars, LinearMap.lsmul_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨b i, ⟨i, rfl⟩, (hrows_scale i).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, hrows_scale i⟩
  have hLb_ne : Lb ≠ ⊥ := by
    intro hbot
    have hb0 : b ⟨0, hkpos⟩ ∈ Lb := Submodule.subset_span ⟨⟨0, hkpos⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hb0
    exact hlib.ne_zero ⟨0, hkpos⟩ hb0
  have hLB_ne : Submodule.span ℤ (Set.range (realRows B)) ≠ ⊥ := by
    intro hbot
    have hb0 : realRows B ⟨0, hkpos⟩ ∈ Submodule.span ℤ (Set.range (realRows B)) :=
      Submodule.subset_span ⟨⟨0, hkpos⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hb0
    exact hliB.ne_zero ⟨0, hkpos⟩ hb0
  have hmin_scale : ZLattice.minimum (Submodule.span ℤ (Set.range (realRows B))) =
      (D : ℝ) * ZLattice.minimum Lb := by
    apply le_antisymm
    · have h1 : ZLattice.minimum (Submodule.span ℤ (Set.range (realRows B))) / (D : ℝ) ≤
          ZLattice.minimum Lb := by
        rw [ZLattice.le_minimum_iff hLb_ne]
        intro x hxL hx0
        rw [div_le_iff₀ hDposR]
        have hmem : (D : ℝ) • x ∈ Submodule.span ℤ (Set.range (realRows B)) := by
          rw [hL_scale]; exact Submodule.mem_map_of_mem hxL
        have hle := ZLattice.minimum_le_norm hmem (smul_ne_zero hDposR.ne' hx0)
        rw [norm_smul, Real.norm_of_nonneg hDposR.le] at hle
        linarith
      exact (div_le_iff₀ hDposR).1 h1 |>.trans_eq (mul_comm _ _)
    · rw [ZLattice.le_minimum_iff hLB_ne]
      intro y hy hy0
      rw [hL_scale] at hy
      obtain ⟨x, hxL, rfl⟩ := Submodule.mem_map.1 hy
      have hx0 : x ≠ 0 := fun h0 => hy0 (by simp [h0])
      have hnorm : ‖((LinearMap.lsmul ℝ _ (D : ℝ)).restrictScalars ℤ) x‖ = (D : ℝ) * ‖x‖ := by
        simp [norm_smul]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (ZLattice.minimum_le_norm hxL hx0) hDposR.le
  rw [hmin_scale] at hminB
  push_cast at hminB
  exact ⟨hkpos, hr0, hlib, lt_of_mul_lt_mul_left hminB hDposR.le⟩

/-! ### Universal soundness of the short-vector `NP` verifier -/

/-- **Universal Soundness of `shortVectorVerifierInt`**: if `shortVectorVerifierInt` accepts any
binary certificate on `(vecToIntTable B, r)`, then `ZLattice.minimum L ≤ r`. -/
theorem shortVectorVerifierInt_sound {k d : ℕ} (B : Vector (Vector ℤ d) k) (r : ℚ)
    (w : List Bool) (hacc : shortVectorVerifierInt ((vecToIntTable B, r), w) = true) :
    0 < k ∧ 0 ≤ r ∧
      ZLattice.minimum (Submodule.span ℤ (Set.range (realRows B))) ≤ (r : ℝ) := by
  obtain ⟨cert, -, -, hcheck⟩ := Cslib.Complexity.witnessVerifier_eq_true_iff.1 hacc
  unfold shortVectorCheckInt at hcheck
  simp only [numRows_vecToIntTable, numCols_vecToIntTable, rows_vecToIntTable,
    Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨hkpos, hr0⟩, _⟩, _⟩, hclen⟩, hsqpos⟩, hsqle⟩ := hcheck
  set c : List ℤ := cert.map decodeSignedInt
  let cFn : Fin k → ℤ := fun i => c.getD i 0
  let vFn : Fin d → ℤ := fun col => ∑ i : Fin k, cFn i * rows B i col
  let vList : List ℤ := (List.range d).map fun col =>
    ((List.range k).map fun i => c.getD i 0 * Cslib.rowEntry (vecToLists B) i col).sum
  have hv_eq : ∀ col : Fin d, vList.getD col 0 = vFn col := by
    intro col
    rw [List.getD_eq_getElem _ _ (by simp [vList]), List.getElem_map, List.getElem_range]
    have hmap :
        ((List.range k).map fun i => c.getD i 0 * Cslib.rowEntry (vecToLists B) i col) =
        List.ofFn fun i : Fin k => cFn i * rows B i col := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, cFn]
      have hre : Cslib.rowEntry (vecToLists B) i col = rows B ⟨i, hi⟩ col := by
        rw [rows_apply]
        exact rowEntry_vecToLists B ⟨i, hi⟩ col
      rw [hre]
    rw [hmap, list_sum_ofFn']
  have hdot : dotIntList vList vList = dotProduct vFn vFn := by
    rw [dotIntList_eq_dotProduct (d := d) (by simp [vList]) (by simp [vList])]
    congr 1 <;> (funext col; exact hv_eq col)
  change 0 < dotIntList vList vList at hsqpos
  change dotIntList vList vList * ((r.den : ℤ) * (r.den : ℤ)) ≤ r.num * r.num at hsqle
  rw [hdot] at hsqpos hsqle
  have hv_mem : intToEuclidean vFn ∈ Submodule.span ℤ (Set.range (realRows B)) := by
    have hsum : vFn = ∑ i : Fin k, cFn i • rows B i := by
      ext col; simp [vFn]
    exact mem_span_realRows_of_eq_sum hsum
  have hv_ne : intToEuclidean vFn ≠ 0 := by
    intro h0
    have hsq0 : ‖intToEuclidean vFn‖ ^ 2 = 0 := by simp [h0]
    rw [norm_sq_intToEuclidean] at hsq0
    have : dotProduct vFn vFn = 0 := by exact_mod_cast hsq0
    omega
  have hv_norm : ‖intToEuclidean vFn‖ ≤ (r : ℝ) := by
    have hleR : ((dotProduct vFn vFn : ℤ) : ℝ) * ((r.den : ℝ) * (r.den : ℝ)) ≤
        (r.num : ℝ) * (r.num : ℝ) := by exact_mod_cast hsqle
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
    have hsq : ‖intToEuclidean vFn‖ ^ 2 ≤ (r : ℝ) ^ 2 := by
      have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
      rw [norm_sq_intToEuclidean, hr_eq, div_pow, le_div_iff₀ (pow_pos hden_pos 2)]
      nlinarith [show (r.num : ℝ) ^ 2 = (r.num : ℝ) * (r.num : ℝ) from sq _,
        show (r.den : ℝ) ^ 2 = (r.den : ℝ) * (r.den : ℝ) from sq _]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by exact_mod_cast hr0) two_ne_zero).1 hsq
  exact ⟨hkpos, hr0, (ZLattice.minimum_le_norm hv_mem hv_ne).trans hv_norm⟩

end Soundness

end Papers.lipics_itcs_2023_98
