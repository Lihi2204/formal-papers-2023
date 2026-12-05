module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikas Srivastava, Paresh Baidya, Sihem
   Mesnager, Debasish Roy, Sumit Kumar Debnath, "Blockchain-Envisioned Post-Quantum Secure
   Sanitizable Signature for Audit Logs Management", arXiv:2312.16322,
   https://arxiv.org/abs/2312.16322. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Generic Sanitizable Signature Schemes and Security Definitions

This module formalizes Section 2.3 (`main.tex:124-267`) and the modification-admissibility
abstraction of Section 3 (`main.tex:271-285`) of `arXiv:2312.16322` (following Brzuska et al.,
PKC 2009):

* `Origin`: the output domain `{Sig, San}` of the `Judge` algorithm (`main.tex:139, 346`).
* `AdmSystem`: polynomial-time admissibility, modification, and fixed-part extraction algorithms
  `(AD, MODIFY, FIXED_AD)` satisfying Brzuska et al.'s fixed-part characterization, together with
  the concrete non-degenerate polynomial-time bitmask witness `bitMaskAdmSystem`.
* `SanitizableSignatureScheme`: generic six-algorithm sanitizable signature scheme
  `(KGen-Sign, KGen-Sanit, Signature, Sanitization, Verification, Judge)` with strict uniform
  polynomial-time certificates matching `Cslib.Crypto.WordSignatureScheme`.
* **Definitions 2–5 & Figures 1–5**:
  * **Definition 2 (`Unforgeable`, `unforgeabilityGame`)**: Figure 4 (`main.tex:210-231`).
  * **Definition 3 (`Immutable`, `immutabilityGame`)**: Figure 3 (`main.tex:191-201, 236-238`).
  * **Definition 4 (`Private`, `privacyGame`, `privacyBitGame`)**: Figure 5 (`main.tex:244-261`).
  * **Definition 5 (`SignerAccountable`, `signerAccGame`; `SanitizerAccountable`,
    `sanitizerAccGame`)**: Figures 1–2 (`main.tex:155-183, 265-267`).

## Main definitions

* `Papers.arxiv_2312_16322.Origin`, `Papers.arxiv_2312_16322.PrivacyOp`
* `Papers.arxiv_2312_16322.AdmSystem`, `Papers.arxiv_2312_16322.bitMaskAdmSystem`
* `Papers.arxiv_2312_16322.SanitizableSignatureScheme`
* `Papers.arxiv_2312_16322.SanitizableSignatureScheme.Unforgeable`,
  `Papers.arxiv_2312_16322.SanitizableSignatureScheme.Immutable`,
  `Papers.arxiv_2312_16322.SanitizableSignatureScheme.Private`,
  `Papers.arxiv_2312_16322.SanitizableSignatureScheme.SignerAccountable`,
  `Papers.arxiv_2312_16322.SanitizableSignatureScheme.SanitizerAccountable`

## Main results

* `Papers.arxiv_2312_16322.AdmSystem.isModifiable_iff_fixed_eq`
* `Papers.arxiv_2312_16322.bitMaskAdmSystem_nondegenerate`
* `Papers.arxiv_2312_16322.SanitizableSignatureScheme.exists_sign_length_bound`,
  `Papers.arxiv_2312_16322.SanitizableSignatureScheme.exists_sanitize_length_bound`
-/

public section

namespace Papers.arxiv_2312_16322

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared Encodings and Total Decoders -/

/-- Canonical encoding of a pair of bit strings. -/
abbrev encPairBits : List Bool × List Bool ↪ List Bool :=
  encPair encBits encBits

/-- Canonical encoding of a triple of bit strings. -/
abbrev encTripleBits : List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encBits encPairBits

/-- Canonical encoding of a 4-tuple of bit strings. -/
abbrev encQuadBits : List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encBits encTripleBits

/-- Canonical encoding of a 5-tuple of bit strings. -/
abbrev encQuintBits :
    List Bool × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encBits encQuadBits

/-- Canonical encoding of an optional pair of bit strings (used for `Sanitization` output). -/
abbrev encOptPairBits : Option (List Bool × List Bool) ↪ List Bool :=
  encOption encPairBits

/-- Bit-length of `encPairBits (a, b)`. -/
theorem length_encPairBits (a b : List Bool) :
    (encPairBits (a, b)).length = 2 * a.length + 1 + b.length := by
  simp [encPairBits]

/-- Bit-length of `encTripleBits (a, b, c)`. -/
theorem length_encTripleBits (a b c : List Bool) :
    (encTripleBits (a, b, c)).length = 2 * a.length + 1 + (2 * b.length + 1 + c.length) := by
  simp [encTripleBits, encPairBits]

/-- Bit-length of `encQuadBits (a, b, c, d)`. -/
theorem length_encQuadBits (a b c d : List Bool) :
    (encQuadBits (a, b, c, d)).length =
      2 * a.length + 1 + (2 * b.length + 1 + (2 * c.length + 1 + d.length)) := by
  simp [encQuadBits, encTripleBits, encPairBits]

/-- Bit-length of `encQuintBits (a, b, c, d, e)`. -/
theorem length_encQuintBits (a b c d e : List Bool) :
    (encQuintBits (a, b, c, d, e)).length =
      2 * a.length + 1 +
        (2 * b.length + 1 + (2 * c.length + 1 + (2 * d.length + 1 + e.length))) := by
  simp [encQuintBits, encQuadBits, encTripleBits, encPairBits]

/-- Bit-length of `encOptPairBits none`. -/
theorem length_encOptPairBits_none : (encOptPairBits none).length = 0 := by
  simp [encOptPairBits, encOption_none]

/-- Bit-length of `encOptPairBits (some (a, b))`. -/
theorem length_encOptPairBits_some (a b : List Bool) :
    (encOptPairBits (some (a, b))).length = 2 * a.length + 1 + b.length + 1 := by
  simp [encOptPairBits, encOption_some, encPairBits]

/-- Canonical encoding of a `LoRSanit` oracle query `((msg₀, mod₀), (msg₁, mod₁), ad)`. -/
abbrev encLoRQuery :
    (List Bool × List Bool) × (List Bool × List Bool) × List Bool ↪ List Bool :=
  encPair encPairBits (encPair encPairBits encBits)

/-- Total polynomial-time decoder for `encPairBits`. -/
@[expose] def decPairBits : Decoder encPairBits :=
  Decoder.bits.pair Decoder.bits

/-- Total polynomial-time decoder for `encTripleBits`. -/
@[expose] def decTripleBits : Decoder encTripleBits :=
  Decoder.bits.pair decPairBits

/-- Total polynomial-time decoder for `encQuadBits`. -/
@[expose] def decQuadBits : Decoder encQuadBits :=
  Decoder.bits.pair decTripleBits

/-- Total polynomial-time decoder for `encLoRQuery`. -/
@[expose] def decLoRQuery : Decoder encLoRQuery :=
  decPairBits.pair (decPairBits.pair Decoder.bits)

/-! ### Signature Origin and Privacy Oracle Channels -/

/-- The origin decision output by `Judge` (`main.tex:139, 346`): either the signer (`sig`) or the
sanitizer (`san`). -/
inductive Origin
  | sig
  | san
  deriving DecidableEq

namespace Origin

/-- Encode `Origin` as a Boolean (`sig ↦ false`, `san ↦ true`). -/
@[expose] def toBool : Origin → Bool
  | sig => false
  | san => true

/-- Decode `Origin` from a Boolean (`false ↦ sig`, `true ↦ san`). -/
@[expose] def ofBool : Bool → Origin
  | false => sig
  | true => san

@[simp] theorem toBool_sig : Origin.sig.toBool = false := rfl

@[simp] theorem toBool_san : Origin.san.toBool = true := rfl

@[simp] theorem ofBool_toBool (o : Origin) : ofBool o.toBool = o := by
  cases o <;> rfl

@[simp] theorem toBool_ofBool (b : Bool) : (ofBool b).toBool = b := by
  cases b <;> rfl

theorem toBool_injective : Function.Injective toBool :=
  Function.LeftInverse.injective ofBool_toBool

end Origin

/-- Canonical encoding of `Origin` into bit strings via `encBool`. -/
@[expose] def encOrigin : Origin ↪ List Bool :=
  ⟨fun o ↦ encBool o.toBool, encBool.injective.comp Origin.toBool_injective⟩

/-- Evaluation equation for `encOrigin`. -/
theorem encOrigin_apply (o : Origin) : encOrigin o = encBool o.toBool := rfl

/-- The three oracle channels in the privacy experiment `EXP-Privacy` (`main.tex:255`):
`Signature`, `Sanitization`, and `LoRSanit`. -/
inductive PrivacyOp
  | sign
  | sanit
  | lor
  deriving DecidableEq

/-- Equivalence between `PrivacyOp` and `Fin 3`. -/
@[expose] def privacyOpEquivFin3 : PrivacyOp ≃ Fin 3 where
  toFun
    | .sign => 0
    | .sanit => 1
    | .lor => 2
  invFun
    | ⟨0, _⟩ => .sign
    | ⟨1, _⟩ => .sanit
    | ⟨2, _⟩ => .lor
  left_inv o := by cases o <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFinitePrivacyOp : Finite PrivacyOp :=
  Finite.of_equiv (Fin 3) privacyOpEquivFin3.symm

instance instFinEnumPrivacyOp : FinEnum PrivacyOp :=
  FinEnum.ofEquiv (Fin 3) privacyOpEquivFin3

/-! ### Admissibility and Fixed-Part Systems (Section 3, `main.tex:271-285`) -/

/-- **Admissibility and fixed-part extraction system (`main.tex:271-285`)**: polynomial-time
algorithms `adm` (`AD(MODIFY) ∈ {0, 1}`), `applyMod` (`MODIFY(msg)`), and `fixed`
(`FIXED_AD(msg)`) satisfying Brzuska et al.'s fixed-part characterization: admissible
modifications preserve the fixed part, and any two messages with identical fixed parts are linked
by an admissible modification. -/
@[ext]
structure AdmSystem where
  /-- Admissibility predicate `AD(MODIFY) ∈ {0, 1}`. -/
  adm : List Bool → List Bool → Bool
  /-- Message modification algorithm `MODIFY(msg)`. -/
  applyMod : List Bool → List Bool → List Bool
  /-- Fixed-part extractor `FIXED_AD(msg)`. -/
  fixed : List Bool → List Bool → List Bool
  /-- `adm` is computable in polynomial time. -/
  adm_polyTime : ComputableInPolyTime (fun p : List Bool × List Bool ↦ adm p.1 p.2)
    encPairBits encBool
  /-- `applyMod` is computable in polynomial time. -/
  applyMod_polyTime : ComputableInPolyTime (fun p : List Bool × List Bool ↦ applyMod p.1 p.2)
    encPairBits encBits
  /-- `fixed` is computable in polynomial time. -/
  fixed_polyTime : ComputableInPolyTime (fun p : List Bool × List Bool ↦ fixed p.1 p.2)
    encPairBits encBits
  /-- Admissible modifications preserve the fixed part of a message. -/
  fixed_applyMod : ∀ ad mod msg, adm ad mod = true → fixed ad (applyMod mod msg) = fixed ad msg
  /-- Equal fixed parts imply existence of an admissible modification transforming `msg` into
  `msg'`. -/
  exists_adm_of_fixed_eq : ∀ ad msg msg',
    fixed ad msg' = fixed ad msg → ∃ mod, adm ad mod = true ∧ applyMod mod msg = msg'

namespace AdmSystem

/-- `msg'` is an admissible modification of `msg` with respect to `ad`:
`msg' ∈ {MODIFY(msg) | AD(MODIFY) = 1}` (`main.tex:197, 284, 379`). -/
def IsModifiable (A : AdmSystem) (ad msg msg' : List Bool) : Prop :=
  ∃ mod, A.adm ad mod = true ∧ A.applyMod mod msg = msg'

/-- Exact equivalence between admissible modifiability and equality of fixed parts. -/
theorem isModifiable_iff_fixed_eq (A : AdmSystem) (ad msg msg' : List Bool) :
    A.IsModifiable ad msg msg' ↔ A.fixed ad msg' = A.fixed ad msg := by
  constructor
  · rintro ⟨mod, hadm, rfl⟩
    exact A.fixed_applyMod ad mod msg hadm
  · exact A.exists_adm_of_fixed_eq ad msg msg'

end AdmSystem

/-! #### Concrete Non-Degenerate Bitmask `AdmSystem` Witness -/

/-- Pad or truncate a bit string `w` on the right with `false` to exact length `k`. -/
@[expose] def padRight (k : ℕ) (w : List Bool) : List Bool :=
  w.take k ++ List.replicate (k - w.length) false

private theorem length_padRight (k : ℕ) (w : List Bool) : (padRight k w).length = k := by
  simp only [padRight, List.length_append, List.length_take, List.length_replicate]
  omega

private theorem getElem_padRight (k : ℕ) (w : List Bool) (i : ℕ) (hi : i < (padRight k w).length) :
    (padRight k w)[i] = w.getD i false := by
  have hik : i < k := by rwa [length_padRight] at hi
  simp only [padRight]
  by_cases hlt : i < (w.take k).length
  · rw [List.getElem_append_left hlt, List.getElem_take]
    have hiw : i < w.length := by
      simp only [List.length_take] at hlt
      omega
    simp [List.getD, List.getElem?_eq_getElem hiw]
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_replicate]
    have hge : w.length ≤ i := by
      simp only [List.length_take] at hlt
      omega
    simp [List.getD, List.getElem?_eq_none hge]

private theorem computableInPolyTime_padRight {α : Type} {enc : α ↪ List Bool}
    {k : α → ℕ} {w : α → List Bool}
    (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a ↦ padRight (k a) (w a)) enc encBits := by
  unfold padRight
  have htake : ComputableInPolyTime (fun a ↦ (w a).take (k a)) enc encBits :=
    ComputableInPolyTime.bitsTakeWithInput hw hk
  have hdiff : ComputableInPolyTime (fun a ↦ k a - (w a).length) enc encUnary := by
    fun_prop
  have hrep : ComputableInPolyTime (fun a ↦ List.replicate (k a - (w a).length) false)
      enc encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hdiff
  exact ComputableInPolyTime.bitsAppend htake hrep

/-- Concrete bitmask admissibility check: a modification XOR-mask `mod` is admissible under
bitmask `ad` iff every `true` bit of `mod` lies at a position marked `true` in `ad`. -/
@[expose] def bitMaskAdm (ad mod : List Bool) : Bool :=
  (List.zipWith (fun a m ↦ !m || a) (padRight mod.length ad) mod).all id

/-- Concrete XOR-mask modification: flips bits of `msg` where `mod` is `true`, preserving length. -/
@[expose] def bitMaskApplyMod (mod msg : List Bool) : List Bool :=
  List.zipWith Bool.xor (padRight msg.length mod) msg

/-- Concrete fixed-part extractor: zeroes out all modifiable positions marked `true` in `ad`,
preserving message length and every fixed bit. -/
@[expose] def bitMaskFixed (ad msg : List Bool) : List Bool :=
  List.zipWith (fun a m ↦ !a && m) (padRight msg.length ad) msg

/-- Concrete non-degenerate polynomial-time bitmask admissibility system implementing the
Brzuska et al. (2009) fixed-part model on arbitrary bit strings. -/
def bitMaskAdmSystem : AdmSystem where
  adm := bitMaskAdm
  applyMod := bitMaskApplyMod
  fixed := bitMaskFixed
  adm_polyTime := by
    unfold bitMaskAdm
    have hfst := ComputableInPolyTime.fst encBits encBits
    have hsnd := ComputableInPolyTime.snd encBits encBits
    have hpad : ComputableInPolyTime
        (fun p : List Bool × List Bool ↦ padRight p.2.length p.1) encPairBits encBits :=
      computableInPolyTime_padRight (ComputableInPolyTime.length_bits.comp hsnd) hfst
    have hzip : ComputableInPolyTime
        (fun p : List Bool × List Bool ↦
          List.zipWith (fun a m ↦ !m || a) (padRight p.2.length p.1) p.2)
        encPairBits encBits :=
      ComputableInPolyTime.bitsZipWithInput (fun a m ↦ !m || a) hpad hsnd
    exact ComputableInPolyTime.bitsAllWithInput hzip (ComputableInPolyTime.snd encPairBits encBool)
  applyMod_polyTime := by
    unfold bitMaskApplyMod
    have hfst := ComputableInPolyTime.fst encBits encBits
    have hsnd := ComputableInPolyTime.snd encBits encBits
    have hpad : ComputableInPolyTime
        (fun p : List Bool × List Bool ↦ padRight p.2.length p.1) encPairBits encBits :=
      computableInPolyTime_padRight (ComputableInPolyTime.length_bits.comp hsnd) hfst
    exact ComputableInPolyTime.bitsZipWithInput Bool.xor hpad hsnd
  fixed_polyTime := by
    unfold bitMaskFixed
    have hfst := ComputableInPolyTime.fst encBits encBits
    have hsnd := ComputableInPolyTime.snd encBits encBits
    have hpad : ComputableInPolyTime
        (fun p : List Bool × List Bool ↦ padRight p.2.length p.1) encPairBits encBits :=
      computableInPolyTime_padRight (ComputableInPolyTime.length_bits.comp hsnd) hfst
    exact ComputableInPolyTime.bitsZipWithInput (fun a m ↦ !a && m) hpad hsnd
  fixed_applyMod ad mod msg hadm := by
    have hlenApply : (bitMaskApplyMod mod msg).length = msg.length := by
      simp [bitMaskApplyMod, length_padRight]
    have hlenAdm : (List.zipWith (fun a m ↦ !m || a) (padRight mod.length ad) mod).length =
        mod.length := by
      simp [length_padRight]
    have hadmBit : ∀ (i : ℕ) (hi : i < mod.length), mod[i] = true → ad.getD i false = true := by
      intro i hi hmod
      have hall := List.all_eq_true.mp hadm
      have hmem : (List.zipWith (fun a m ↦ !m || a) (padRight mod.length ad) mod)[i]'(by
          omega) ∈ List.zipWith (fun a m ↦ !m || a) (padRight mod.length ad) mod :=
        List.getElem_mem _
      have htrue := hall _ hmem
      simp only [id_eq, List.getElem_zipWith, getElem_padRight, hmod, Bool.not_true,
        Bool.false_or] at htrue
      exact htrue
    apply List.ext_getElem
    · simp [bitMaskFixed, length_padRight, hlenApply]
    · intro i hi1 hi2
      have him : i < msg.length := by
        simpa [bitMaskFixed, length_padRight] using hi2
      simp only [bitMaskFixed, bitMaskApplyMod, List.getElem_zipWith, getElem_padRight]
      cases had : ad.getD i false
      · have hmodFalse : mod[i]?.getD false = false := by
          by_cases hlt : i < mod.length
          · simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
            cases hm : mod[i]
            · rfl
            · exfalso
              have := hadmBit i hlt hm
              rw [had] at this
              cases this
          · simp [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
        simp [List.getD, hmodFalse]
      · simp
  exists_adm_of_fixed_eq ad msg msg' hfix := by
    have hlen : msg'.length = msg.length := by
      have h := congrArg List.length hfix
      simpa [bitMaskFixed, length_padRight] using h
    refine ⟨List.zipWith Bool.xor msg msg', ?_, ?_⟩
    · simp only [bitMaskAdm, List.all_eq_true, id_eq]
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have him : i < msg.length := by
        simp only [List.length_zipWith, length_padRight, hlen, min_self] at hi
        exact hi
      have him' : i < msg'.length := hlen.symm ▸ him
      simp only [List.getElem_zipWith, getElem_padRight]
      cases had : ad.getD i false
      · have hiFix : i < (bitMaskFixed ad msg).length := by
          simp [bitMaskFixed, length_padRight, him]
        have hiFix' : i < (bitMaskFixed ad msg').length := by
          simp [bitMaskFixed, length_padRight, him']
        have hgi : (bitMaskFixed ad msg')[i]'hiFix' = (bitMaskFixed ad msg)[i]'hiFix := by
          simp only [hfix]
        simp only [bitMaskFixed, List.getElem_zipWith, getElem_padRight, had, Bool.not_false,
          Bool.true_and] at hgi
        rw [hgi]
        simp
      · simp
    · apply List.ext_getElem
      · simp [bitMaskApplyMod, length_padRight, hlen]
      · intro i hi1 hi2
        have him : i < msg.length := hlen ▸ hi2
        have hlenXor : (List.zipWith Bool.xor msg msg').length = msg.length := by
          simp [hlen]
        simp only [bitMaskApplyMod, List.getElem_zipWith, getElem_padRight]
        have hget : (List.zipWith Bool.xor msg msg').getD i false =
            Bool.xor msg[i] msg'[i] := by
          simp [List.getD, List.getElem?_eq_getElem (hlenXor.symm ▸ him)]
        rw [hget]
        cases msg[i] <;> cases msg'[i] <;> rfl

/-- Non-degeneracy witness for `bitMaskAdmSystem`: distinct 4-bit audit-log messages with one
fixed block and one modifiable block transform into each other under an admissible modification
while preserving the fixed part. -/
theorem bitMaskAdmSystem_nondegenerate :
    let ad : List Bool := [false, false, true, true]
    let mod : List Bool := [false, false, true, false]
    let msg₀ : List Bool := [true, false, false, true]
    let msg₁ : List Bool := [true, false, true, true]
    msg₀ ≠ msg₁ ∧
      bitMaskAdmSystem.adm ad mod = true ∧
      bitMaskAdmSystem.applyMod mod msg₀ = msg₁ ∧
      bitMaskAdmSystem.fixed ad msg₀ = bitMaskAdmSystem.fixed ad msg₁ := by
  decide

/-! ### Section 2.3: Generic Sanitizable Signature Scheme (`main.tex:124-140`) -/

/-- **Section 2.3 (`main.tex:124-140`)**: a uniform six-algorithm sanitizable signature scheme
`(KGen-Sign, KGen-Sanit, Signature, Sanitization, Verification, Judge)` on arbitrary bit strings,
equipped with strict uniform polynomial-time certificates. -/
structure SanitizableSignatureScheme where
  /-- Signer key generation `KGen-Sign(1^κ) → (pk_sign, sk_sign)`. -/
  kgenSign : ℕ → ProbComp (List Bool × List Bool)
  /-- Sanitizer key generation `KGen-Sanit(1^κ) → (pk_sanit, sk_sanit)`. -/
  kgenSanit : ℕ → ProbComp (List Bool × List Bool)
  /-- Signing algorithm `Signature(msg, sk_sign, pk_sanit, AD) → σ`. -/
  sign : List Bool → List Bool → List Bool → List Bool → ProbComp (List Bool)
  /-- Sanitization algorithm `Sanitization(msg, MODIFY, σ, pk_sign, sk_sanit) → Option (msg', σ')`,
  where `none` represents abort `⊥`. -/
  sanitize : List Bool → List Bool → List Bool → List Bool → List Bool →
    ProbComp (Option (List Bool × List Bool))
  /-- Verification algorithm `Verification(msg, σ, pk_sign, pk_sanit) → Bool`. -/
  verify : List Bool → List Bool → List Bool → List Bool → Bool
  /-- Judge algorithm `Judge(msg, σ, pk_sign, pk_sanit) → Origin`. -/
  judge : List Bool → List Bool → List Bool → List Bool → Origin
  /-- `kgenSign` is uniformly strict PPT in the unary security parameter. -/
  kgenSign_ppt : IsPPTOn encUnary encPairBits kgenSign
  /-- `kgenSanit` is uniformly strict PPT in the unary security parameter. -/
  kgenSanit_ppt : IsPPTOn encUnary encPairBits kgenSanit
  /-- `sign` is uniformly strict PPT in `(msg, sk_sign, pk_sanit, ad)`. -/
  sign_ppt : IsPPTOn encQuadBits encBits
    (fun p ↦ sign p.1 p.2.1 p.2.2.1 p.2.2.2)
  /-- `sanitize` is uniformly strict PPT in `(msg, modify, σ, pk_sign, sk_sanit)`. -/
  sanitize_ppt : IsPPTOn encQuintBits encOptPairBits
    (fun p ↦ sanitize p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  /-- `verify` is computable in polynomial time. -/
  verify_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool × List Bool ↦
      verify p.1 p.2.1 p.2.2.1 p.2.2.2)
    encQuadBits encBool
  /-- `judge` is computable in polynomial time. -/
  judge_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool × List Bool ↦
      judge p.1 p.2.1 p.2.2.1 p.2.2.2)
    encQuadBits encOrigin

namespace SanitizableSignatureScheme

/-! #### Polynomial Length Bounds for Honest Oracles -/

/-- Signatures produced by `S.sign` under a supported signer key pair have bit-length bounded by
a plain polynomial-time function of the security parameter and the encoded query length. -/
theorem exists_sign_length_bound (S : SanitizableSignatureScheme) :
    ∃ bound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2) (encPair encUnary encUnary) encUnary ∧
      ∀ n, ∀ keys ∈ (ProbComp.eval (S.kgenSign n)).support,
        ∀ (w : List Bool) (sig : List Bool),
          let (msg, ad, pkSanit) := decTripleBits.decode w
          sig ∈ (ProbComp.eval (S.sign msg keys.2 pkSanit ad)).support →
            sig.length ≤ bound n w.length := by
  obtain ⟨ck, dk, hlenk⟩ := S.kgenSign_ppt.length_le
  obtain ⟨cs, ds, hlens⟩ := S.sign_ppt.length_le
  have hdecPoly : ComputableInPolyTime decTripleBits.decode encBits encTripleBits :=
    decTripleBits.computableInPolyTime
  obtain ⟨cd, dd, hdecLen⟩ := hdecPoly.polyBounded_length.exists_le
  refine ⟨fun n L ↦ cs * (4 * (ck * (n + 1) ^ dk) + 4 * (cd * (L + 1) ^ dd) + 8) ^ ds,
    by fun_prop, fun n keys hkeys w sig hsig ↦ ?_⟩
  have hkeyLen := hlenk n keys hkeys
  simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at hkeyLen
  have hdLen := hdecLen w
  simp only [encBits_apply, length_encPair] at hdLen
  set q := decTripleBits.decode w
  have hsigLen := hlens (q.1, keys.2, q.2.2, q.2.1) sig hsig
  simp only [encBits_apply, length_encPair] at hsigLen
  exact hsigLen.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))

/-- Encoded outputs of `S.sanitize` under a supported sanitizer key pair have bit-length bounded
by a plain polynomial-time function of the security parameter and the encoded query length. -/
theorem exists_sanitize_length_bound (S : SanitizableSignatureScheme) :
    ∃ bound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2) (encPair encUnary encUnary) encUnary ∧
      ∀ n, ∀ keys ∈ (ProbComp.eval (S.kgenSanit n)).support,
        ∀ (w : List Bool) (res : Option (List Bool × List Bool)),
          let (msg, modify, sig, pkSign) := decQuadBits.decode w
          res ∈ (ProbComp.eval (S.sanitize msg modify sig pkSign keys.2)).support →
            (encOptPairBits res).length ≤ bound n w.length := by
  obtain ⟨ck, dk, hlenk⟩ := S.kgenSanit_ppt.length_le
  obtain ⟨cs, ds, hlens⟩ := S.sanitize_ppt.length_le
  have hdecPoly : ComputableInPolyTime decQuadBits.decode encBits encQuadBits :=
    decQuadBits.computableInPolyTime
  obtain ⟨cd, dd, hdecLen⟩ := hdecPoly.polyBounded_length.exists_le
  refine ⟨fun n L ↦ cs * (4 * (ck * (n + 1) ^ dk) + 4 * (cd * (L + 1) ^ dd) + 12) ^ ds,
    by fun_prop, fun n keys hkeys w res hres ↦ ?_⟩
  have hkeyLen := hlenk n keys hkeys
  simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at hkeyLen
  have hdLen := hdecLen w
  simp only [encBits_apply, length_encPair] at hdLen
  set q := decQuadBits.decode w
  have hresLen := hlens (q.1, q.2.1, q.2.2.1, q.2.2.2, keys.2) res hres
  simp only [encBits_apply, length_encPair] at hresLen
  exact hresLen.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))

/-! #### Oracles for the Five Security Experiments (Figures 1–5) -/

/-- Stateful signing oracle `Signature(·, sk_sign, ·, ·)`: decodes `(msg, ad, pk_sanit)`,
runs `S.sign msg sk_sign pk_sanit ad`, and logs `(msg, ad, pk_sanit)`. -/
def signOracle (S : SanitizableSignatureScheme) (skSign : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool × List Bool)) ProbComp (List Bool) :=
  fun log ↦ do
    let (msg, ad, pkSanit) := decTripleBits.decode request.2
    let σ ← S.sign msg skSign pkSanit ad
    return (σ, (msg, ad, pkSanit) :: log)

/-- Stateful sanitization oracle `Sanitization(·, ·, ·, ·, sk_sanit)`: decodes
`(msg, modify, σ, pk_sign)`, runs `S.sanitize msg modify σ pk_sign sk_sanit`, logs
`(pk_sign, msg')` whenever sanitization succeeds (`some (msg', σ')`), and returns the encoded
optional result. -/
def sanitOracle (S : SanitizableSignatureScheme) (skSanit : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun log ↦ do
    let (msg, modify, σ, pkSign) := decQuadBits.decode request.2
    let res ← S.sanitize msg modify σ pkSign skSanit
    match res with
    | some (msg', σ') =>
      return (encOptPairBits (some (msg', σ')), (pkSign, msg') :: log)
    | none =>
      return (encOptPairBits none, log)

/-- Combined two-channel oracle for `EXP-Unforgeability` (`main.tex:215`): channel `false` invokes
`signOracle` and channel `true` invokes `sanitOracle`, maintaining both query logs. -/
def unforgeOracle (S : SanitizableSignatureScheme) (skSign skSanit : List Bool)
    (request : Bool × List Bool) :
    StateT (List (List Bool × List Bool × List Bool) × List (List Bool × List Bool))
      ProbComp (List Bool) :=
  fun (signLog, sanitLog) ↦
    if !request.1 then do
      let (σ, signLog') ← S.signOracle skSign ((), request.2) signLog
      return (σ, (signLog', sanitLog))
    else do
      let (out, sanitLog') ← S.sanitOracle skSanit ((), request.2) sanitLog
      return (out, (signLog, sanitLog'))

/-- Equivalence predicate `(msg₀, mod₀, ad) ≡ (msg₁, mod₁, ad)` for the `LoRSanit` oracle
(`main.tex:256, 394`): both modifications are admissible w.r.t. `ad` and yield the same modified
message. -/
@[expose] def lorEquivalent (adm : List Bool → List Bool → Bool)
    (applyMod : List Bool → List Bool → List Bool)
    (msg₀ mod₀ msg₁ mod₁ ad : List Bool) : Bool :=
  adm ad mod₀ && adm ad mod₁ && (applyMod mod₀ msg₀ == applyMod mod₁ msg₁)

/-- Stateless `LoRSanit` oracle (`main.tex:256`): on input `((msg₀, mod₀), (msg₁, mod₁), ad)`
satisfying `lorEquivalent`, signs `msg_b` under `skSign` and sanitizes it with `mod_b` under
`skSanit`; otherwise returns `none` (`⊥`). -/
def lorSanitOracle (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (pkSign skSign pkSanit skSanit : List Bool) (b : Bool) (w : List Bool) :
    ProbComp (List Bool) :=
  let ((msg₀, mod₀), (msg₁, mod₁), ad) := decLoRQuery.decode w
  if lorEquivalent adm applyMod msg₀ mod₀ msg₁ mod₁ ad then do
    let (msgB, modB) := if b then (msg₁, mod₁) else (msg₀, mod₀)
    let σB ← S.sign msgB skSign pkSanit ad
    let res ← S.sanitize msgB modB σB pkSign skSanit
    return encOptPairBits res
  else
    return encOptPairBits none

/-- Combined three-channel stateless oracle for `EXP-Privacy` (`main.tex:255`):
`PrivacyOp.sign` queries `Signature`, `PrivacyOp.sanit` queries `Sanitization`, and
`PrivacyOp.lor` queries `LoRSanit`. -/
def privacyOracle (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (pkSign skSign pkSanit skSanit : List Bool) (b : Bool)
    (request : PrivacyOp × List Bool) : ProbComp (List Bool) :=
  match request.1 with
  | .sign =>
    let (msg, ad, pkSanitQ) := decTripleBits.decode request.2
    S.sign msg skSign pkSanitQ ad
  | .sanit => do
    let (msg, modify, σ, pkSignQ) := decQuadBits.decode request.2
    let res ← S.sanitize msg modify σ pkSignQ skSanit
    return encOptPairBits res
  | .lor =>
    S.lorSanitOracle adm applyMod pkSign skSign pkSanit skSanit b request.2

/-! #### Adversary Types and Security Games (Definitions 2–5, Figures 1–5) -/

/-- Adversary type for `EXP-Immutability` (Figure 3, `main.tex:195`): receives `(κ, pk_sign)`,
queries `Signature`, and outputs `(pk*_sanit, msg*, σ*)`. -/
abbrev ImmutAdversary :=
  ℕ → List Bool → WordOracleComp Unit (List Bool × List Bool × List Bool)

/-- Adversary type for `EXP-San-Acc` (Figure 2, `main.tex:177`): receives `(κ, pk_sign)`,
queries `Signature`, and outputs `(pk*_sanit, msg*, σ*)`. -/
abbrev SanitAccAdversary :=
  ℕ → List Bool → WordOracleComp Unit (List Bool × List Bool × List Bool)

/-- Adversary type for `EXP-Signer-Acc` (Figure 1, `main.tex:159`): receives `(κ, pk_sanit)`,
queries `Sanitization`, and outputs `(pk*_sign, msg*, σ*)`. -/
abbrev SignerAccAdversary :=
  ℕ → List Bool → WordOracleComp Unit (List Bool × List Bool × List Bool)

/-- Adversary type for `EXP-Unforgeability` (Figure 4, `main.tex:215`): receives
`(κ, encPairBits (pk_sign, pk_sanit))`, queries `Signature` (`false`) and `Sanitization` (`true`),
and outputs `(msg*, σ*)`. -/
abbrev UnforgeAdversary :=
  ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)

/-- Adversary type for `EXP-Privacy` (Figure 5, `main.tex:255`): receives
`(κ, encPairBits (pk_sign, pk_sanit))`, queries `Signature`, `Sanitization`, and `LoRSanit`,
and outputs a guess bit `a : Bool`. -/
abbrev PrivacyAdversary :=
  ℕ → List Bool → WordOracleComp PrivacyOp Bool

/-- **Figure 3 (`main.tex:191-201`)**: the immutability experiment `EXP-Immutability`.
Accepts iff `Verification(msg*, σ*, pk_sign, pk*_sanit) = true` and for every queried
`(msg_i, AD_i, pk_{sanit,i})`, either `pk*_sanit ≠ pk_{sanit,i}` or `msg*` is not an admissible
modification of `msg_i` under `AD_i`. -/
noncomputable def immutabilityGame (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (adversary : ImmutAdversary) (n : ℕ) : Experiment := by
  classical
  exact do
    let (pkSign, skSign) ← S.kgenSign n
    let ((pkSanitStar, msgStar, σStar), log) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k)) (S.signOracle skSign))
      (adversary n pkSign)).run []
    return S.verify msgStar σStar pkSign pkSanitStar &&
      decide (∀ q ∈ log, pkSanitStar ≠ q.2.2 ∨
        ¬ ∃ mod, adm q.2.1 mod = true ∧ applyMod mod q.1 = msgStar)

/-- **Definition 3 (`main.tex:236-238`)**: `S` is immutable iff every oracle-PPT adversary has
negligible success probability in `immutabilityGame`. -/
def Immutable (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n ↦ ProbComp.eval (S.immutabilityGame adm applyMod adversary n))
    (fun _ _ ↦ PMF.pure false)
    (IsOraclePPT encTripleBits)

/-- **Figure 5 (fixed-bit view, `main.tex:250-258`)**: run the privacy adversary with challenge
bit `b` fixed and return its output bit `a`. -/
def privacyBitGame (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (adversary : PrivacyAdversary) (b : Bool) (n : ℕ) : Experiment := do
  let (pkSign, skSign) ← S.kgenSign n
  let (pkSanit, skSanit) ← S.kgenSanit n
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifFin
      (S.privacyOracle adm applyMod pkSign skSign pkSanit skSanit b))
    (adversary n (encPairBits (pkSign, pkSanit)))

/-- **Figure 5 (`main.tex:250-261`)**: the privacy experiment `EXP-Privacy`: sample a uniform
bit `b ← {0, 1}`, run `privacyBitGame` with `b`, and return `true` iff `a = b`. -/
noncomputable def privacyGame (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (adversary : PrivacyAdversary) (n : ℕ) : Experiment :=
  Experiment.guessBit (fun b ↦ S.privacyBitGame adm applyMod adversary b n)

/-- **Definition 4 (`main.tex:244-246, 394`)**: `S` satisfies privacy (indistinguishability notion
of Brzuska et al. 2009) iff every oracle-PPT adversary has negligible guessing advantage
`|Pr[EXP-Privacy = 1] - 1/2|`. -/
def Private (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool) : Prop :=
  ∀ adversary : PrivacyAdversary, IsOraclePPT encBool adversary →
    Negligible (fun n ↦
      Game.guessingAdvantage (ProbComp.eval (S.privacyGame adm applyMod adversary n)))

/-- **Figure 2 (`main.tex:173-183, 416-419`)**: the sanitizer accountability experiment
`EXP-San-Acc`. Accepts iff `(pk*_sanit, msg*)` was never queried to `Signature`, `Verification`
accepts, and `Judge` blames the signer (`Origin.sig`). -/
def sanitizerAccGame (S : SanitizableSignatureScheme) (adversary : SanitAccAdversary) (n : ℕ) :
    Experiment := do
  let (pkSign, skSign) ← S.kgenSign n
  let ((pkSanitStar, msgStar, σStar), log) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k)) (S.signOracle skSign))
    (adversary n pkSign)).run []
  return S.verify msgStar σStar pkSign pkSanitStar &&
    (S.judge msgStar σStar pkSign pkSanitStar == Origin.sig) &&
    decide (∀ q ∈ log, (pkSanitStar, msgStar) ≠ (q.2.2, q.1))

/-- **Definition 5(ii) (`main.tex:265-267`)**: `S` is sanitizer-accountable iff every oracle-PPT
adversary has negligible success probability in `sanitizerAccGame`. -/
def SanitizerAccountable (S : SanitizableSignatureScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n ↦ ProbComp.eval (S.sanitizerAccGame adversary n))
    (fun _ _ ↦ PMF.pure false)
    (IsOraclePPT encTripleBits)

/-- **Figure 1 (`main.tex:155-167`)**: the signer accountability experiment `EXP-Signer-Acc`.
Accepts iff `(pk*_sign, msg*)` was never output by `Sanitization`, `Verification` accepts, and
`Judge` blames the sanitizer (`Origin.san`). -/
def signerAccGame (S : SanitizableSignatureScheme) (adversary : SignerAccAdversary) (n : ℕ) :
    Experiment := do
  let (pkSanit, skSanit) ← S.kgenSanit n
  let ((pkSignStar, msgStar, σStar), log) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k)) (S.sanitOracle skSanit))
    (adversary n pkSanit)).run []
  return S.verify msgStar σStar pkSignStar pkSanit &&
    (S.judge msgStar σStar pkSignStar pkSanit == Origin.san) &&
    decide (∀ q ∈ log, (pkSignStar, msgStar) ≠ q)

/-- **Definition 5(i) (`main.tex:265-267`)**: `S` is signer-accountable iff every oracle-PPT
adversary has negligible success probability in `signerAccGame`. -/
def SignerAccountable (S : SanitizableSignatureScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n ↦ ProbComp.eval (S.signerAccGame adversary n))
    (fun _ _ ↦ PMF.pure false)
    (IsOraclePPT encTripleBits)

/-- **Figure 4 (`main.tex:210-221`)**: the unforgeability experiment `EXP-Unforgeability`.
Accepts iff `Verification(msg*, σ*, pk_sign, pk_sanit) = true`, `(pk_sanit, msg*)` was never
queried to `Signature`, and `(pk_sign, msg*)` was never output by `Sanitization`. -/
def unforgeabilityGame (S : SanitizableSignatureScheme) (adversary : UnforgeAdversary) (n : ℕ) :
    Experiment := do
  let (pkSign, skSign) ← S.kgenSign n
  let (pkSanit, skSanit) ← S.kgenSanit n
  let ((msgStar, σStar), (signLog, sanitLog)) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
      (S.unforgeOracle skSign skSanit))
    (adversary n (encPairBits (pkSign, pkSanit)))).run ([], [])
  return S.verify msgStar σStar pkSign pkSanit &&
    decide (∀ q ∈ signLog, (pkSanit, msgStar) ≠ (q.2.2, q.1)) &&
    decide (∀ q ∈ sanitLog, (pkSign, msgStar) ≠ q)

/-- **Definition 2 (`main.tex:229-231`)**: `S` is unforgeable iff every oracle-PPT adversary has
negligible success probability in `unforgeabilityGame`. -/
def Unforgeable (S : SanitizableSignatureScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n ↦ ProbComp.eval (S.unforgeabilityGame adversary n))
    (fun _ _ ↦ PMF.pure false)
    (IsOraclePPT encPairBits)

/-! #### Semantic Evaluation & Characterization Lemmas -/

/-- Unfolding equation for `signOracle`. -/
theorem signOracle_apply (S : SanitizableSignatureScheme) (skSign : List Bool)
    (request : Unit × List Bool) (log : List (List Bool × List Bool × List Bool)) :
    S.signOracle skSign request log = do
      let (msg, ad, pkSanit) := decTripleBits.decode request.2
      let σ ← S.sign msg skSign pkSanit ad
      return (σ, (msg, ad, pkSanit) :: log) := by
  rfl

/-- Unfolding equation for `sanitOracle`. -/
theorem sanitOracle_apply (S : SanitizableSignatureScheme) (skSanit : List Bool)
    (request : Unit × List Bool) (log : List (List Bool × List Bool)) :
    S.sanitOracle skSanit request log = do
      let (msg, modify, σ, pkSign) := decQuadBits.decode request.2
      let res ← S.sanitize msg modify σ pkSign skSanit
      match res with
      | some (msg', σ') =>
        return (encOptPairBits (some (msg', σ')), (pkSign, msg') :: log)
      | none =>
        return (encOptPairBits none, log) := by
  rfl

/-- Channel `false` of `unforgeOracle` invokes `signOracle` and leaves `sanitLog` unchanged. -/
theorem unforgeOracle_false (S : SanitizableSignatureScheme) (skSign skSanit w : List Bool)
    (signLog : List (List Bool × List Bool × List Bool))
    (sanitLog : List (List Bool × List Bool)) :
    S.unforgeOracle skSign skSanit (false, w) (signLog, sanitLog) = do
      let (σ, signLog') ← S.signOracle skSign ((), w) signLog
      return (σ, (signLog', sanitLog)) := by
  rfl

/-- Channel `true` of `unforgeOracle` invokes `sanitOracle` and leaves `signLog` unchanged. -/
theorem unforgeOracle_true (S : SanitizableSignatureScheme) (skSign skSanit w : List Bool)
    (signLog : List (List Bool × List Bool × List Bool))
    (sanitLog : List (List Bool × List Bool)) :
    S.unforgeOracle skSign skSanit (true, w) (signLog, sanitLog) = do
      let (out, sanitLog') ← S.sanitOracle skSanit ((), w) sanitLog
      return (out, (signLog, sanitLog')) := by
  rfl

/-- Characterization of `lorSanitOracle` on an encoded query word. -/
theorem lorSanitOracle_apply (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (pkSign skSign pkSanit skSanit : List Bool) (b : Bool) (w : List Bool) :
    S.lorSanitOracle adm applyMod pkSign skSign pkSanit skSanit b w =
      let ((msg₀, mod₀), (msg₁, mod₁), ad) := decLoRQuery.decode w
      if lorEquivalent adm applyMod msg₀ mod₀ msg₁ mod₁ ad then do
        let (msgB, modB) := if b then (msg₁, mod₁) else (msg₀, mod₀)
        let σB ← S.sign msgB skSign pkSanit ad
        let res ← S.sanitize msgB modB σB pkSign skSanit
        return encOptPairBits res
      else
        return encOptPairBits none := by
  rfl

/-- Channel `PrivacyOp.sign` of `privacyOracle` answers a signing query. -/
theorem privacyOracle_sign (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (pkSign skSign pkSanit skSanit : List Bool) (b : Bool) (w : List Bool) :
    S.privacyOracle adm applyMod pkSign skSign pkSanit skSanit b (.sign, w) =
      let (msg, ad, pkSanitQ) := decTripleBits.decode w
      S.sign msg skSign pkSanitQ ad := by
  rfl

/-- Channel `PrivacyOp.sanit` of `privacyOracle` answers a sanitization query. -/
theorem privacyOracle_sanit (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (pkSign skSign pkSanit skSanit : List Bool) (b : Bool) (w : List Bool) :
    S.privacyOracle adm applyMod pkSign skSign pkSanit skSanit b (.sanit, w) = do
      let (msg, modify, σ, pkSignQ) := decQuadBits.decode w
      let res ← S.sanitize msg modify σ pkSignQ skSanit
      return encOptPairBits res := by
  rfl

/-- Channel `PrivacyOp.lor` of `privacyOracle` answers a `LoRSanit` query. -/
theorem privacyOracle_lor (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (pkSign skSign pkSanit skSanit : List Bool) (b : Bool) (w : List Bool) :
    S.privacyOracle adm applyMod pkSign skSign pkSanit skSanit b (.lor, w) =
      S.lorSanitOracle adm applyMod pkSign skSign pkSanit skSanit b w := by
  rfl

/-- Evaluation law of `immutabilityGame`. -/
theorem eval_immutabilityGame (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (adversary : ImmutAdversary) (n : ℕ) :
    ProbComp.eval (S.immutabilityGame adm applyMod adversary n) =
      (ProbComp.eval (S.kgenSign n)).bind fun (pkSign, skSign) ↦
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k)) (S.signOracle skSign))
          (adversary n pkSign)).run [])).map fun ((pkSanitStar, msgStar, σStar), log) ↦
            by
              classical
              exact S.verify msgStar σStar pkSign pkSanitStar &&
                decide (∀ q ∈ log, pkSanitStar ≠ q.2.2 ∨
                  ¬ ∃ mod, adm q.2.1 mod = true ∧ applyMod mod q.1 = msgStar) := by
  classical
  simp only [immutabilityGame, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- Characterization of `privacyBitGame`. -/
theorem privacyBitGame_eq (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (adversary : PrivacyAdversary) (b : Bool) (n : ℕ) :
    S.privacyBitGame adm applyMod adversary b n =
      (do
        let (pkSign, skSign) ← S.kgenSign n
        let (pkSanit, skSanit) ← S.kgenSanit n
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifFin
            (S.privacyOracle adm applyMod pkSign skSign pkSanit skSanit b))
          (adversary n (encPairBits (pkSign, pkSanit)))) := by
  rfl

/-- Characterization of `privacyGame` as `Experiment.guessBit` over `privacyBitGame`. -/
theorem privacyGame_eq (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool)
    (adversary : PrivacyAdversary) (n : ℕ) :
    S.privacyGame adm applyMod adversary n =
      Experiment.guessBit (fun b ↦ S.privacyBitGame adm applyMod adversary b n) := by
  rfl

/-- Characterization of `sanitizerAccGame`. -/
theorem sanitizerAccGame_eq (S : SanitizableSignatureScheme) (adversary : SanitAccAdversary)
    (n : ℕ) :
    S.sanitizerAccGame adversary n =
      (do
        let (pkSign, skSign) ← S.kgenSign n
        let ((pkSanitStar, msgStar, σStar), log) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k)) (S.signOracle skSign))
          (adversary n pkSign)).run []
        return S.verify msgStar σStar pkSign pkSanitStar &&
          (S.judge msgStar σStar pkSign pkSanitStar == Origin.sig) &&
          decide (∀ q ∈ log, (pkSanitStar, msgStar) ≠ (q.2.2, q.1))) := by
  rfl

/-- Characterization of `signerAccGame`. -/
theorem signerAccGame_eq (S : SanitizableSignatureScheme) (adversary : SignerAccAdversary)
    (n : ℕ) :
    S.signerAccGame adversary n =
      (do
        let (pkSanit, skSanit) ← S.kgenSanit n
        let ((pkSignStar, msgStar, σStar), log) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k)) (S.sanitOracle skSanit))
          (adversary n pkSanit)).run []
        return S.verify msgStar σStar pkSignStar pkSanit &&
          (S.judge msgStar σStar pkSignStar pkSanit == Origin.san) &&
          decide (∀ q ∈ log, (pkSignStar, msgStar) ≠ q)) := by
  rfl

/-- Characterization of `unforgeabilityGame`. -/
theorem unforgeabilityGame_eq (S : SanitizableSignatureScheme) (adversary : UnforgeAdversary)
    (n : ℕ) :
    S.unforgeabilityGame adversary n =
      (do
        let (pkSign, skSign) ← S.kgenSign n
        let (pkSanit, skSanit) ← S.kgenSanit n
        let ((msgStar, σStar), (signLog, sanitLog)) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
            (S.unforgeOracle skSign skSanit))
          (adversary n (encPairBits (pkSign, pkSanit)))).run ([], [])
        return S.verify msgStar σStar pkSign pkSanit &&
          decide (∀ q ∈ signLog, (pkSanit, msgStar) ≠ (q.2.2, q.1)) &&
          decide (∀ q ∈ sanitLog, (pkSign, msgStar) ≠ q)) := by
  rfl

/-- Characterization of `Immutable`. -/
theorem immutable_iff (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool) :
    S.Immutable adm applyMod ↔
      Game.Indistinguishable
        (fun adversary n ↦ ProbComp.eval (S.immutabilityGame adm applyMod adversary n))
        (fun _ _ ↦ PMF.pure false) (IsOraclePPT encTripleBits) := by
  rfl

/-- Characterization of `Private`. -/
theorem private_iff (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool) :
    S.Private adm applyMod ↔
      ∀ adversary : PrivacyAdversary, IsOraclePPT encBool adversary →
        Negligible (fun n ↦
          Game.guessingAdvantage (ProbComp.eval (S.privacyGame adm applyMod adversary n))) := by
  rfl

/-- Characterization of `SanitizerAccountable`. -/
theorem sanitizerAccountable_iff (S : SanitizableSignatureScheme) :
    S.SanitizerAccountable ↔
      Game.Indistinguishable
        (fun adversary n ↦ ProbComp.eval (S.sanitizerAccGame adversary n))
        (fun _ _ ↦ PMF.pure false) (IsOraclePPT encTripleBits) := by
  rfl

/-- Characterization of `SignerAccountable`. -/
theorem signerAccountable_iff (S : SanitizableSignatureScheme) :
    S.SignerAccountable ↔
      Game.Indistinguishable
        (fun adversary n ↦ ProbComp.eval (S.signerAccGame adversary n))
        (fun _ _ ↦ PMF.pure false) (IsOraclePPT encTripleBits) := by
  rfl

/-- Characterization of `Unforgeable`. -/
theorem unforgeable_iff (S : SanitizableSignatureScheme) :
    S.Unforgeable ↔
      Game.Indistinguishable
        (fun adversary n ↦ ProbComp.eval (S.unforgeabilityGame adversary n))
        (fun _ _ ↦ PMF.pure false) (IsOraclePPT encPairBits) := by
  rfl

end SanitizableSignatureScheme

end Papers.arxiv_2312_16322

end
