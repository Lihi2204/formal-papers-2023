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

public import CslibFrontier.Crypto.Computational.WordSignature
public import Papers.arxiv_2312_16322.Multivariate
public import Papers.arxiv_2312_16322.SanitizableDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# The `Mul-SAN` Sanitizable Signature Scheme (Protocol 1 and Remark 1)

This module formalizes Section 3 (`main.tex:270-354`) of `arXiv:2312.16322`:

* **Domain-separated encodings (`encFixedMsg`, `encFullMsg`)**: prepend the domain-separation bit
  `0` (`false`) for the fixed-part tuple `(msg_fix, AD, pk_sanit)` (`main.tex:289, 304`) and `1`
  (`true`) for the full-message tuple `(msg, pk_sanit, pk_sign)` (`main.tex:289, 310, 325`).
* **Protocol 1 (`mulSANPair`, `mulSAN`, `main.tex:292-350`)**: constructs the six-algorithm
  sanitizable signature scheme `Mul-SAN` from underlying arbitrary-word signature schemes
  `S_sign`, `S_sanit : Cslib.Crypto.WordSignatureScheme` (specializing to `S_sign = S_sanit = S`
  in `mulSAN S A`) and an admissibility system `A : AdmSystem`, together with strict uniform
  polynomial-time certificates.
* **Remark 1 (`mulSANPair_verify_sign`, `mulSANPair_verify_sanitize`, `mulSAN_verify_sign`,
  `mulSAN_verify_sanitize`, `main.tex:353-354`)**: correctness of signing, sanitization, and judge
  attribution directly from the correctness of the underlying signature scheme(s).
* **Multivariate hash-and-sign realization (`mvHashSignVerify`, `mvMulSAN_correctness`)**:
  connects the `P(σ₁) = H(0 || msg_fix || AD || pk_sanit)`, `P(σ₂) = H(1 || msg || pk_sanit ||
  pk_sign)`, and `R(σ'₂) = H(1 || msg' || pk_sanit || pk_sign)` checks in Protocol 1 directly to
  `MultivariateKeyPair` from `Multivariate.lean`.
* **Non-vacuity witness (`mulSAN_inhabited_witness`)**: concrete non-degenerate instantiation of
  `mulSAN` on `bitMaskAdmSystem`.

## Main definitions

* `Papers.arxiv_2312_16322.encFixedMsg`, `Papers.arxiv_2312_16322.encFullMsg`
* `Papers.arxiv_2312_16322.mulSANPair`, `Papers.arxiv_2312_16322.mulSAN`

## Main results

* `Papers.arxiv_2312_16322.encFixedMsg_ne_encFullMsg`,
  `Papers.arxiv_2312_16322.encFixedMsg_injective`,
  `Papers.arxiv_2312_16322.encFullMsg_injective`
* `Papers.arxiv_2312_16322.mulSANPair_verify_sign`,
  `Papers.arxiv_2312_16322.mulSANPair_verify_sanitize`,
  `Papers.arxiv_2312_16322.mulSANPair_judge_sanitize`
* `Papers.arxiv_2312_16322.mulSAN_verify_sign`,
  `Papers.arxiv_2312_16322.mulSAN_verify_sanitize`
* `Papers.arxiv_2312_16322.mvMulSAN_correctness`
-/

public section

namespace Papers.arxiv_2312_16322

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Domain-Separated Message Encodings (`main.tex:289, 304, 310, 325`) -/

/-- Domain-separated encoding `0 || msg_fix || AD || pk_sanit` for signing the fixed part of a
message (`main.tex:304`). -/
@[expose] def encFixedMsg (msgFix ad pkSanit : List Bool) : List Bool :=
  false :: encTripleBits (msgFix, ad, pkSanit)

/-- Domain-separated encoding `1 || msg || pk_sanit || pk_sign` for signing the full message
(`main.tex:310, 325`). -/
@[expose] def encFullMsg (msg pkSanit pkSign : List Bool) : List Bool :=
  true :: encTripleBits (msg, pkSanit, pkSign)

/-- Domain separation (`main.tex:289`): fixed-part payloads (`0 || …`) are disjoint from
full-message payloads (`1 || …`). -/
theorem encFixedMsg_ne_encFullMsg (a b c d e f : List Bool) :
    encFixedMsg a b c ≠ encFullMsg d e f := by
  simp [encFixedMsg, encFullMsg]

/-- Unambiguous injectivity of `encFixedMsg`. -/
theorem encFixedMsg_injective {a₁ b₁ c₁ a₂ b₂ c₂ : List Bool}
    (h : encFixedMsg a₁ b₁ c₁ = encFixedMsg a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have htail : encTripleBits (a₁, b₁, c₁) = encTripleBits (a₂, b₂, c₂) :=
    List.cons.inj h |>.2
  have hprod := encTripleBits.injective htail
  exact ⟨congrArg Prod.fst hprod, congrArg (fun p ↦ p.2.1) hprod,
    congrArg (fun p ↦ p.2.2) hprod⟩

/-- Unambiguous injectivity of `encFullMsg`. -/
theorem encFullMsg_injective {a₁ b₁ c₁ a₂ b₂ c₂ : List Bool}
    (h : encFullMsg a₁ b₁ c₁ = encFullMsg a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have htail : encTripleBits (a₁, b₁, c₁) = encTripleBits (a₂, b₂, c₂) :=
    List.cons.inj h |>.2
  have hprod := encTripleBits.injective htail
  exact ⟨congrArg Prod.fst hprod, congrArg (fun p ↦ p.2.1) hprod,
    congrArg (fun p ↦ p.2.2) hprod⟩

/-- `encFixedMsg` is computable in polynomial time. -/
theorem computableInPolyTime_encFixedMsg :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool ↦ encFixedMsg p.1 p.2.1 p.2.2)
      encTripleBits encBits := by
  have henc : ComputableInPolyTime encTripleBits encTripleBits encBits := .of_eq fun _ ↦ rfl
  have h := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) henc
  simpa only [List.singleton_append, encFixedMsg] using h

/-- `encFullMsg` is computable in polynomial time. -/
theorem computableInPolyTime_encFullMsg :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool ↦ encFullMsg p.1 p.2.1 p.2.2)
      encTripleBits encBits := by
  have henc : ComputableInPolyTime encTripleBits encTripleBits encBits := .of_eq fun _ ↦ rfl
  have h := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) henc
  simpa only [List.singleton_append, encFullMsg] using h

/-! ### Protocol 1: `Mul-SAN` Algorithms (`main.tex:292-350`) -/

/-- `Mul-SAN.KGen-Sign` / `Mul-SAN.KGen-Sanit` (`main.tex:294, 296`): runs the underlying
key generator `(pk, sk) ← S.keyGen κ` and packs `(pk, sk)` into the secret key so `Signature`
and `Sanitization` have access to the party's own public key (just as `(S, F, T)` determines
`P = S ∘ F ∘ T` in the multivariate instantiation). -/
def mulSANKGen (S : WordSignatureScheme) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let (pk, sk) ← S.keyGen n
  return (pk, encPairBits (pk, sk))

/-- `Mul-SAN.Signature` (`main.tex:298-315`): extracts `msg_fix = FIXED_AD(msg)`, signs
`0 || msg_fix || AD || pk_sanit` to obtain `σ₁`, signs `1 || msg || pk_sanit || pk_sign` to
obtain `σ₂`, and outputs `σ = (σ₁, σ₂, AD)`. -/
def mulSANSign (S : WordSignatureScheme) (A : AdmSystem)
    (msg skSignPack pkSanit ad : List Bool) : ProbComp (List Bool) := do
  let (pkSign, skSign) := decPairBits.decode skSignPack
  let msgFix := A.fixed ad msg
  let σ₁ ← S.sign skSign (encFixedMsg msgFix ad pkSanit)
  let σ₂ ← S.sign skSign (encFullMsg msg pkSanit pkSign)
  return encTripleBits (σ₁, σ₂, ad)

/-- `Mul-SAN.Sanitization` (`main.tex:318-329`): unpacks `σ = (σ₁, σ₂, AD)`, checks
`AD(MODIFY) = 1` and validity of `σ₁` on `0 || FIXED_AD(msg) || AD || pk_sanit` under `pk_sign`
(aborting with `none` if either fails), computes `msg' = MODIFY(msg)`, signs
`1 || msg' || pk_sanit || pk_sign` under `sk_sanit` to obtain `σ'₂`, and returns
`some (msg', (σ₁, σ'₂, AD))`. -/
def mulSANSanitize (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (msg modify sigPack pkSign skSanitPack : List Bool) :
    ProbComp (Option (List Bool × List Bool)) :=
  let (pkSanit, skSanit) := decPairBits.decode skSanitPack
  let (σ₁, _, ad) := decTripleBits.decode sigPack
  let msgFix := A.fixed ad msg
  if A.adm ad modify && S_sign.verify pkSign (encFixedMsg msgFix ad pkSanit) σ₁ then do
    let msg' := A.applyMod modify msg
    let σ'₂ ← S_sanit.sign skSanit (encFullMsg msg' pkSanit pkSign)
    return some (msg', encTripleBits (σ₁, σ'₂, ad))
  else
    return none

/-- `Mul-SAN.Verification` (`main.tex:332-341`): unpacks `σ = (σ₁, σ₂, AD)`, computes
`msg_fix = FIXED_AD(msg)`, checks that `σ₁` verifies on `0 || msg_fix || AD || pk_sanit` under
`pk_sign`, and checks that `σ₂` verifies on `1 || msg || pk_sanit || pk_sign` under either
`pk_sign` or `pk_sanit`. -/
def mulSANVerify (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (msg sigPack pkSign pkSanit : List Bool) : Bool :=
  let (σ₁, σ₂, ad) := decTripleBits.decode sigPack
  let msgFix := A.fixed ad msg
  S_sign.verify pkSign (encFixedMsg msgFix ad pkSanit) σ₁ &&
    (S_sign.verify pkSign (encFullMsg msg pkSanit pkSign) σ₂ ||
      S_sanit.verify pkSanit (encFullMsg msg pkSanit pkSign) σ₂)

/-- `Mul-SAN.Judge` (`main.tex:343-348`): unpacks `σ = (σ₁, σ₂, AD)` and returns `Origin.sig`
if `σ₂` verifies on `1 || msg || pk_sanit || pk_sign` under `pk_sign`, else `Origin.san`. -/
def mulSANJudge (S_sign : WordSignatureScheme)
    (msg sigPack pkSign pkSanit : List Bool) : Origin :=
  let (_, σ₂, _) := decTripleBits.decode sigPack
  if S_sign.verify pkSign (encFullMsg msg pkSanit pkSign) σ₂ then Origin.sig else Origin.san

/-! #### Strict Polynomial-Time Certificates for `Mul-SAN` -/

private theorem isPPTOn_mulSANKGen (S : WordSignatureScheme) :
    IsPPTOn encUnary encPairBits (mulSANKGen S) := by
  have hkg := S.keyGen_ppt
  have hpost : ComputableInPolyTime
      (fun p : List Bool × List Bool ↦ (p.1, encPairBits p)) encPairBits encPairBits := by
    have henc : ComputableInPolyTime encPairBits encPairBits encBits := .of_eq fun _ ↦ rfl
    exact (ComputableInPolyTime.fst encBits encBits).prod henc
  unfold mulSANKGen
  exact hkg.bind hpost.isPPTOn

private theorem isPPTOn_mulSANSign (S : WordSignatureScheme) (A : AdmSystem) :
    IsPPTOn encQuadBits encBits
      (fun p ↦ mulSANSign S A p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hmsg : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.1) encQuadBits encBits :=
    ComputableInPolyTime.fst encBits encTripleBits
  have hskPack : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.2.1) encQuadBits encBits :=
    (ComputableInPolyTime.snd encBits encTripleBits).fst'
  have hpkSanit : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.2.2.1) encQuadBits encBits :=
    (ComputableInPolyTime.snd encBits encTripleBits).snd'.fst'
  have had : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.2.2.2) encQuadBits encBits :=
    (ComputableInPolyTime.snd encBits encTripleBits).snd'.snd'
  have hdec : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ decPairBits.decode p.2.1)
      encQuadBits encPairBits :=
    decPairBits.computableInPolyTime.comp hskPack
  have hpkSign := hdec.fst'
  have hskSign := hdec.snd'
  have hfix : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ A.fixed p.2.2.2 p.1)
      encQuadBits encBits :=
    A.fixed_polyTime.comp (had.prod hmsg)
  have hm0 : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦
        encFixedMsg (A.fixed p.2.2.2 p.1) p.2.2.2 p.2.2.1) encQuadBits encBits :=
    computableInPolyTime_encFixedMsg.comp (hfix.prod (had.prod hpkSanit))
  have hm1 : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦
        encFullMsg p.1 p.2.2.1 (decPairBits.decode p.2.1).1) encQuadBits encBits :=
    computableInPolyTime_encFullMsg.comp (hmsg.prod (hpkSanit.prod hpkSign))
  have hstep1 : IsPPTOn encQuadBits encBits
      (fun p : List Bool × List Bool × List Bool × List Bool ↦
        S.sign (decPairBits.decode p.2.1).2 (encFixedMsg (A.fixed p.2.2.2 p.1) p.2.2.2 p.2.2.1)) :=
    S.isPPTOn_sign_comp hskSign hm0
  have hstep2 : IsPPTOn (encPair encQuadBits encBits) encBits
      (fun q : (List Bool × List Bool × List Bool × List Bool) × List Bool ↦
        S.sign (decPairBits.decode q.1.2.1).2
          (encFullMsg q.1.1 q.1.2.2.1 (decPairBits.decode q.1.2.1).1)) :=
    S.isPPTOn_sign_comp
      (hskSign.comp (ComputableInPolyTime.fst encQuadBits encBits))
      (hm1.comp (ComputableInPolyTime.fst encQuadBits encBits))
  let E2 := encPair (encPair encQuadBits encBits) encBits
  have hq := ComputableInPolyTime.fst (encPair encQuadBits encBits) encBits
  have hσ₂ := ComputableInPolyTime.snd (encPair encQuadBits encBits) encBits
  have henc3 : ComputableInPolyTime encTripleBits encTripleBits encBits := .of_eq fun _ ↦ rfl
  have hret : ComputableInPolyTime
      (fun r : ((List Bool × List Bool × List Bool × List Bool) × List Bool) × List Bool ↦
        encTripleBits (r.1.2, r.2, r.1.1.2.2.2)) E2 encBits :=
    henc3.comp (hq.snd'.prod (hσ₂.prod (had.comp hq.fst')))
  unfold mulSANSign
  exact hstep1.bind_with (hstep2.bind_with hret.isPPTOn)

private theorem isPPTOn_mulSANSanitize (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) :
    IsPPTOn encQuintBits encOptPairBits
      (fun p ↦ mulSANSanitize S_sign S_sanit A p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hmsg : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool × List Bool ↦ p.1)
      encQuintBits encBits :=
    ComputableInPolyTime.fst encBits encQuadBits
  have hmod : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool × List Bool ↦ p.2.1)
      encQuintBits encBits :=
    (ComputableInPolyTime.snd encBits encQuadBits).fst'
  have hsigPack : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool × List Bool ↦ p.2.2.1)
      encQuintBits encBits :=
    (ComputableInPolyTime.snd encBits encQuadBits).snd'.fst'
  have hpkSign : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool × List Bool ↦ p.2.2.2.1)
      encQuintBits encBits :=
    (ComputableInPolyTime.snd encBits encQuadBits).snd'.snd'.fst'
  have hskSanitPack : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool × List Bool ↦ p.2.2.2.2)
      encQuintBits encBits :=
    (ComputableInPolyTime.snd encBits encQuadBits).snd'.snd'.snd'
  have hdecKey := decPairBits.computableInPolyTime.comp hskSanitPack
  have hpkSanit := hdecKey.fst'
  have hskSanit := hdecKey.snd'
  have hdecSig := decTripleBits.computableInPolyTime.comp hsigPack
  have hσ₁ := hdecSig.fst'
  have had := hdecSig.snd'.snd'
  have hfix := A.fixed_polyTime.comp (had.prod hmsg)
  have hm0 := computableInPolyTime_encFixedMsg.comp (hfix.prod (had.prod hpkSanit))
  have hcond : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool × List Bool ↦
        A.adm (decTripleBits.decode p.2.2.1).2.2 p.2.1 &&
          S_sign.verify p.2.2.2.1
            (encFixedMsg (A.fixed (decTripleBits.decode p.2.2.1).2.2 p.1)
              (decTripleBits.decode p.2.2.1).2.2 (decPairBits.decode p.2.2.2.2).1)
            (decTripleBits.decode p.2.2.1).1)
      encQuintBits encBool :=
    (A.adm_polyTime.comp (had.prod hmod)).bool_and'
      (S_sign.computableInPolyTime_verify_comp hpkSign hm0 hσ₁)
  have hmsg' := A.applyMod_polyTime.comp (hmod.prod hmsg)
  have hm2 := computableInPolyTime_encFullMsg.comp (hmsg'.prod (hpkSanit.prod hpkSign))
  have hsignStep : IsPPTOn encQuintBits encBits
      (fun p : List Bool × List Bool × List Bool × List Bool × List Bool ↦
        S_sanit.sign (decPairBits.decode p.2.2.2.2).2
          (encFullMsg (A.applyMod p.2.1 p.1) (decPairBits.decode p.2.2.2.2).1 p.2.2.2.1)) :=
    S_sanit.isPPTOn_sign_comp hskSanit hm2
  have hp := ComputableInPolyTime.fst encQuintBits encBits
  have hσ'₂ := ComputableInPolyTime.snd encQuintBits encBits
  have henc3 : ComputableInPolyTime encTripleBits encTripleBits encBits := .of_eq fun _ ↦ rfl
  have hpairOut : ComputableInPolyTime
      (fun q : (List Bool × List Bool × List Bool × List Bool × List Bool) × List Bool ↦
        (A.applyMod q.1.2.1 q.1.1,
          encTripleBits ((decTripleBits.decode q.1.2.2.1).1, q.2,
            (decTripleBits.decode q.1.2.2.1).2.2)))
      (encPair encQuintBits encBits) encPairBits :=
    (hmsg'.comp hp).prod (henc3.comp ((hσ₁.comp hp).prod (hσ'₂.prod (had.comp hp))))
  have hsomeOut : ComputableInPolyTime
      (fun q : (List Bool × List Bool × List Bool × List Bool × List Bool) × List Bool ↦
        some (A.applyMod q.1.2.1 q.1.1,
          encTripleBits ((decTripleBits.decode q.1.2.2.1).1, q.2,
            (decTripleBits.decode q.1.2.2.1).2.2)))
      (encPair encQuintBits encBits) encOptPairBits :=
    (ComputableInPolyTime.optionSome encPairBits).comp hpairOut
  have hbranchYes : IsPPTOn encQuintBits encOptPairBits
      (fun p : List Bool × List Bool × List Bool × List Bool × List Bool ↦ do
        let msg' := A.applyMod p.2.1 p.1
        let σ'₂ ← S_sanit.sign (decPairBits.decode p.2.2.2.2).2
          (encFullMsg msg' (decPairBits.decode p.2.2.2.2).1 p.2.2.2.1)
        return some (msg', encTripleBits ((decTripleBits.decode p.2.2.1).1, σ'₂,
          (decTripleBits.decode p.2.2.1).2.2))) :=
    hsignStep.bind_with hsomeOut.isPPTOn
  have hbranchNo : IsPPTOn encQuintBits encOptPairBits
      (fun _ : List Bool × List Bool × List Bool × List Bool × List Bool ↦ pure none) :=
    (ComputableInPolyTime.const (none : Option (List Bool × List Bool))).isPPTOn
  unfold mulSANSanitize
  exact IsPPTOn.cond hcond hbranchYes hbranchNo

private theorem computableInPolyTime_mulSANVerify
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦
        mulSANVerify S_sign S_sanit A p.1 p.2.1 p.2.2.1 p.2.2.2)
      encQuadBits encBool := by
  have hmsg : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.1) encQuadBits encBits :=
    ComputableInPolyTime.fst encBits encTripleBits
  have hsigPack : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.2.1) encQuadBits encBits :=
    (ComputableInPolyTime.snd encBits encTripleBits).fst'
  have hpkSign : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.2.2.1) encQuadBits encBits :=
    (ComputableInPolyTime.snd encBits encTripleBits).snd'.fst'
  have hpkSanit : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.2.2.2) encQuadBits encBits :=
    (ComputableInPolyTime.snd encBits encTripleBits).snd'.snd'
  have hdec := decTripleBits.computableInPolyTime.comp hsigPack
  have hσ₁ := hdec.fst'
  have hσ₂ := hdec.snd'.fst'
  have had := hdec.snd'.snd'
  have hfix := A.fixed_polyTime.comp (had.prod hmsg)
  have hm0 := computableInPolyTime_encFixedMsg.comp (hfix.prod (had.prod hpkSanit))
  have hm1 := computableInPolyTime_encFullMsg.comp (hmsg.prod (hpkSanit.prod hpkSign))
  have hv0 := S_sign.computableInPolyTime_verify_comp hpkSign hm0 hσ₁
  have hv1 := S_sign.computableInPolyTime_verify_comp hpkSign hm1 hσ₂
  have hv2 := S_sanit.computableInPolyTime_verify_comp hpkSanit hm1 hσ₂
  unfold mulSANVerify
  exact hv0.bool_and' (hv1.bool_or' hv2)

private theorem computableInPolyTime_mulSANJudge (S_sign : WordSignatureScheme) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦
        mulSANJudge S_sign p.1 p.2.1 p.2.2.1 p.2.2.2)
      encQuadBits encOrigin := by
  have hmsg : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.1) encQuadBits encBits :=
    ComputableInPolyTime.fst encBits encTripleBits
  have hsigPack : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.2.1) encQuadBits encBits :=
    (ComputableInPolyTime.snd encBits encTripleBits).fst'
  have hpkSign : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.2.2.1) encQuadBits encBits :=
    (ComputableInPolyTime.snd encBits encTripleBits).snd'.fst'
  have hpkSanit : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool ↦ p.2.2.2) encQuadBits encBits :=
    (ComputableInPolyTime.snd encBits encTripleBits).snd'.snd'
  have hσ₂ := (decTripleBits.computableInPolyTime.comp hsigPack).snd'.fst'
  have hm1 := computableInPolyTime_encFullMsg.comp (hmsg.prod (hpkSanit.prod hpkSign))
  have hv := S_sign.computableInPolyTime_verify_comp hpkSign hm1 hσ₂
  have hnot := ComputableInPolyTime.bool_not.comp hv
  refine hnot.of_enc_eq fun p ↦ ?_
  dsimp only [mulSANJudge, Function.comp_apply]
  rw [encOrigin_apply]
  cases S_sign.verify p.2.2.1 (encFullMsg p.1 p.2.2.2 p.2.2.1)
      (decTripleBits.decode p.2.1).2.1 <;> simp

/-- **Protocol 1 (`main.tex:292-350`)** (general two-scheme form): constructs the `Mul-SAN`
sanitizable signature scheme with signer signature scheme `S_sign`, sanitizer signature scheme
`S_sanit`, and admissibility system `A`. -/
def mulSANPair (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) :
    SanitizableSignatureScheme where
  kgenSign := mulSANKGen S_sign
  kgenSanit := mulSANKGen S_sanit
  sign := mulSANSign S_sign A
  sanitize := mulSANSanitize S_sign S_sanit A
  verify := mulSANVerify S_sign S_sanit A
  judge := mulSANJudge S_sign
  kgenSign_ppt := isPPTOn_mulSANKGen S_sign
  kgenSanit_ppt := isPPTOn_mulSANKGen S_sanit
  sign_ppt := isPPTOn_mulSANSign S_sign A
  sanitize_ppt := isPPTOn_mulSANSanitize S_sign S_sanit A
  verify_polyTime := computableInPolyTime_mulSANVerify S_sign S_sanit A
  judge_polyTime := computableInPolyTime_mulSANJudge S_sign

/-- **Protocol 1 (`main.tex:292-350`)**: the proposed `Mul-SAN` sanitizable signature scheme
instantiated with a common underlying signature scheme `S` for both signer and sanitizer. -/
def mulSAN (S : WordSignatureScheme) (A : AdmSystem) : SanitizableSignatureScheme :=
  mulSANPair S S A

/-! #### Projection Equations for `mulSANPair` and `mulSAN` -/

/-- `mulSAN` is `mulSANPair` with equal signer and sanitizer schemes. -/
theorem mulSAN_eq_mulSANPair (S : WordSignatureScheme) (A : AdmSystem) :
    mulSAN S A = mulSANPair S S A := by
  rfl

/-- Signer key generation of `mulSANPair`. -/
theorem mulSANPair_kgenSign (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) :
    (mulSANPair S_sign S_sanit A).kgenSign = mulSANKGen S_sign := by
  rfl

/-- Sanitizer key generation of `mulSANPair`. -/
theorem mulSANPair_kgenSanit (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) :
    (mulSANPair S_sign S_sanit A).kgenSanit = mulSANKGen S_sanit := by
  rfl

/-- Signing algorithm of `mulSANPair`. -/
theorem mulSANPair_sign (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) :
    (mulSANPair S_sign S_sanit A).sign = mulSANSign S_sign A := by
  rfl

/-- Sanitization algorithm of `mulSANPair`. -/
theorem mulSANPair_sanitize (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) :
    (mulSANPair S_sign S_sanit A).sanitize = mulSANSanitize S_sign S_sanit A := by
  rfl

/-- Verification algorithm of `mulSANPair`. -/
theorem mulSANPair_verify (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) :
    (mulSANPair S_sign S_sanit A).verify = mulSANVerify S_sign S_sanit A := by
  rfl

/-- Judge algorithm of `mulSANPair`. -/
theorem mulSANPair_judge (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) :
    (mulSANPair S_sign S_sanit A).judge = mulSANJudge S_sign := by
  rfl

/-- Characterization of `mulSANKGen`. -/
theorem mulSANKGen_eq (S : WordSignatureScheme) (n : ℕ) :
    mulSANKGen S n = (do let (pk, sk) ← S.keyGen n; return (pk, encPairBits (pk, sk))) := by
  rfl

/-- Characterization of `mulSANSanitize` on an encoded sanitizer key pair
`encPairBits (pkSanit, skSanit)`. -/
theorem mulSANSanitize_encKey (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (msg modify sigPack pkSign pkSanit skSanit : List Bool) :
    mulSANSanitize S_sign S_sanit A msg modify sigPack pkSign (encPairBits (pkSanit, skSanit)) =
      let (σ₁, _, ad) := decTripleBits.decode sigPack
      let msgFix := A.fixed ad msg
      if A.adm ad modify && S_sign.verify pkSign (encFixedMsg msgFix ad pkSanit) σ₁ then do
        let msg' := A.applyMod modify msg
        let σ'₂ ← S_sanit.sign skSanit (encFullMsg msg' pkSanit pkSign)
        return some (msg', encTripleBits (σ₁, σ'₂, ad))
      else
        return none := by
  simp only [mulSANSanitize, decPairBits.decode_enc]

/-- Support characterization for `mulSANKGen`. -/
theorem mem_support_mulSANKGen {S : WordSignatureScheme} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (mulSANKGen S n)).support) :
    ∃ sk, (keys.1, sk) ∈ (ProbComp.eval (S.keyGen n)).support ∧
      keys.2 = encPairBits (keys.1, sk) := by
  simp only [mulSANKGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  rcases hkeys with ⟨⟨pk, sk⟩, hbase, hEq⟩
  rcases Prod.mk.inj hEq with ⟨h1, h2⟩
  refine ⟨sk, ?_, ?_⟩
  · simpa [h1] using hbase
  · simpa [h1] using h2

/-- Evaluation equation for `mulSANSign` on a packed key `encPairBits (pkSign, skSign)`. -/
theorem mulSANSign_encPair (S : WordSignatureScheme) (A : AdmSystem)
    (msg pkSign skSign pkSanit ad : List Bool) :
    mulSANSign S A msg (encPairBits (pkSign, skSign)) pkSanit ad = do
      let σ₁ ← S.sign skSign (encFixedMsg (A.fixed ad msg) ad pkSanit)
      let σ₂ ← S.sign skSign (encFullMsg msg pkSanit pkSign)
      return encTripleBits (σ₁, σ₂, ad) := by
  simp only [mulSANSign, decPairBits.decode_enc]

/-- Evaluation equation for `mulSANSanitize` on packed keys and signature. -/
theorem mulSANSanitize_enc (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (msg modify σ₁ σ₂ ad pkSign pkSanit skSanit : List Bool) :
    mulSANSanitize S_sign S_sanit A msg modify (encTripleBits (σ₁, σ₂, ad)) pkSign
        (encPairBits (pkSanit, skSanit)) =
      if A.adm ad modify && S_sign.verify pkSign (encFixedMsg (A.fixed ad msg) ad pkSanit) σ₁ then
        do
          let msg' := A.applyMod modify msg
          let σ'₂ ← S_sanit.sign skSanit (encFullMsg msg' pkSanit pkSign)
          return some (msg', encTripleBits (σ₁, σ'₂, ad))
      else
        return none := by
  simp only [mulSANSanitize, decPairBits.decode_enc, decTripleBits.decode_enc]

/-- Unpacking `mulSANVerify` on an encoded signature triple `(σ₁, σ₂, ad)`. -/
theorem mulSANVerify_enc (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (msg σ₁ σ₂ ad pkSign pkSanit : List Bool) :
    mulSANVerify S_sign S_sanit A msg (encTripleBits (σ₁, σ₂, ad)) pkSign pkSanit =
      (S_sign.verify pkSign (encFixedMsg (A.fixed ad msg) ad pkSanit) σ₁ &&
        (S_sign.verify pkSign (encFullMsg msg pkSanit pkSign) σ₂ ||
          S_sanit.verify pkSanit (encFullMsg msg pkSanit pkSign) σ₂)) := by
  simp only [mulSANVerify, decTripleBits.decode_enc]

/-- Unpacking `mulSANJudge` on an encoded signature triple `(σ₁, σ₂, ad)`. -/
theorem mulSANJudge_enc (S_sign : WordSignatureScheme)
    (msg σ₁ σ₂ ad pkSign pkSanit : List Bool) :
    mulSANJudge S_sign msg (encTripleBits (σ₁, σ₂, ad)) pkSign pkSanit =
      if S_sign.verify pkSign (encFullMsg msg pkSanit pkSign) σ₂ then Origin.sig
      else Origin.san := by
  simp only [mulSANJudge, decTripleBits.decode_enc]

/-- Unfolding `mulSANVerify` on an arbitrary signature word. -/
theorem mulSANVerify_eq (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (msg sigPack pkSign pkSanit : List Bool) :
    mulSANVerify S_sign S_sanit A msg sigPack pkSign pkSanit =
      let (σ₁, σ₂, ad) := decTripleBits.decode sigPack
      S_sign.verify pkSign (encFixedMsg (A.fixed ad msg) ad pkSanit) σ₁ &&
        (S_sign.verify pkSign (encFullMsg msg pkSanit pkSign) σ₂ ||
          S_sanit.verify pkSanit (encFullMsg msg pkSanit pkSign) σ₂) := by
  rfl

/-- Unfolding `mulSANJudge` on an arbitrary signature word. -/
theorem mulSANJudge_eq (S_sign : WordSignatureScheme)
    (msg sigPack pkSign pkSanit : List Bool) :
    mulSANJudge S_sign msg sigPack pkSign pkSanit =
      let (_, σ₂, _) := decTripleBits.decode sigPack
      if S_sign.verify pkSign (encFullMsg msg pkSanit pkSign) σ₂ then Origin.sig
      else Origin.san := by
  rfl

/-! ### Remark 1: Correctness of `Mul-SAN` (`main.tex:353-354`) -/

/-- **Remark 1, Part 1 (`main.tex:353-354`)**: every signature produced by `Mul-SAN.Signature`
under a supported signer key pair passes `Mul-SAN.Verification` and is attributed to the signer
(`Origin.sig`) by `Mul-SAN.Judge`. -/
theorem mulSANPair_verify_sign (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (n : ℕ) (pkSign skSignPack : List Bool)
    (hkeys : (pkSign, skSignPack) ∈
      (ProbComp.eval ((mulSANPair S_sign S_sanit A).kgenSign n)).support)
    (msg pkSanit ad σ : List Bool)
    (hσ : σ ∈
      (ProbComp.eval ((mulSANPair S_sign S_sanit A).sign msg skSignPack pkSanit ad)).support) :
    (mulSANPair S_sign S_sanit A).verify msg σ pkSign pkSanit = true ∧
      (mulSANPair S_sign S_sanit A).judge msg σ pkSign pkSanit = Origin.sig := by
  rw [mulSANPair_kgenSign] at hkeys
  obtain ⟨skSign, hbase, hpack⟩ := mem_support_mulSANKGen hkeys
  dsimp only at hbase hpack
  subst hpack
  rw [mulSANPair_sign, mulSANSign_encPair] at hσ
  simp only [ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hσ
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩ := hσ
  have hv₁ : S_sign.verify pkSign (encFixedMsg (A.fixed ad msg) ad pkSanit) σ₁ = true :=
    S_sign.verify_sign n pkSign skSign hbase _ σ₁ hσ₁
  have hv₂ : S_sign.verify pkSign (encFullMsg msg pkSanit pkSign) σ₂ = true :=
    S_sign.verify_sign n pkSign skSign hbase _ σ₂ hσ₂
  rw [mulSANPair_verify, mulSANVerify_enc, mulSANPair_judge, mulSANJudge_enc, hv₁, hv₂]
  exact ⟨rfl, rfl⟩

/-- **Remark 1, Part 2 (`main.tex:353-354`)**: sanitizing an honest signer signature with any
admissible modification `A.adm ad modify = true` succeeds, produces `msg' = A.applyMod modify msg`,
and passes `Mul-SAN.Verification`. -/
theorem mulSANPair_verify_sanitize (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (n : ℕ) (pkSign skSignPack pkSanit skSanitPack : List Bool)
    (hSignKeys :
      (pkSign, skSignPack) ∈ (ProbComp.eval ((mulSANPair S_sign S_sanit A).kgenSign n)).support)
    (hSanitKeys :
      (pkSanit, skSanitPack) ∈ (ProbComp.eval ((mulSANPair S_sign S_sanit A).kgenSanit n)).support)
    (msg ad modify σ : List Bool) (hadm : A.adm ad modify = true)
    (hσ : σ ∈
      (ProbComp.eval ((mulSANPair S_sign S_sanit A).sign msg skSignPack pkSanit ad)).support)
    (res : Option (List Bool × List Bool))
    (hres : res ∈ (ProbComp.eval
      ((mulSANPair S_sign S_sanit A).sanitize msg modify σ pkSign skSanitPack)).support) :
    ∃ σ', res = some (A.applyMod modify msg, σ') ∧
      (mulSANPair S_sign S_sanit A).verify (A.applyMod modify msg) σ' pkSign pkSanit = true := by
  rw [mulSANPair_kgenSign] at hSignKeys
  obtain ⟨skSign, hbaseSign, hpackSign⟩ := mem_support_mulSANKGen hSignKeys
  dsimp only at hbaseSign hpackSign
  subst hpackSign
  rw [mulSANPair_kgenSanit] at hSanitKeys
  obtain ⟨skSanit, hbaseSanit, hpackSanit⟩ := mem_support_mulSANKGen hSanitKeys
  dsimp only at hbaseSanit hpackSanit
  subst hpackSanit
  rw [mulSANPair_sign, mulSANSign_encPair] at hσ
  simp only [ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hσ
  obtain ⟨σ₁, hσ₁, σ₂, _, rfl⟩ := hσ
  have hv₁ : S_sign.verify pkSign (encFixedMsg (A.fixed ad msg) ad pkSanit) σ₁ = true :=
    S_sign.verify_sign n pkSign skSign hbaseSign _ σ₁ hσ₁
  rw [mulSANPair_sanitize, mulSANSanitize_enc, hadm, hv₁] at hres
  simp only [Bool.and_self, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
  obtain ⟨σ'₂, hσ'₂, rfl⟩ := hres
  have hv₂' : S_sanit.verify pkSanit
      (encFullMsg (A.applyMod modify msg) pkSanit pkSign) σ'₂ = true :=
    S_sanit.verify_sign n pkSanit skSanit hbaseSanit _ σ'₂ hσ'₂
  refine ⟨encTripleBits (σ₁, σ'₂, ad), rfl, ?_⟩
  rw [mulSANPair_verify, mulSANVerify_enc, A.fixed_applyMod ad modify msg hadm, hv₁, hv₂']
  simp

/-- **Judge attribution on a sanitized signature**: `Mul-SAN.Judge` outputs `Origin.san` on a
sanitized signature `(σ₁, σ'₂, ad)` whenever `σ'₂` does not verify under `pkSign`. -/
theorem mulSANPair_judge_sanitize (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (msg' σ₁ σ'₂ ad pkSign pkSanit : List Bool)
    (hnotSign : S_sign.verify pkSign (encFullMsg msg' pkSanit pkSign) σ'₂ = false) :
    (mulSANPair S_sign S_sanit A).judge msg' (encTripleBits (σ₁, σ'₂, ad)) pkSign pkSanit =
      Origin.san := by
  rw [mulSANPair_judge, mulSANJudge_enc, hnotSign]
  rfl

/-- **Remark 1 (signing correctness for `mulSAN S A`)**. -/
theorem mulSAN_verify_sign (S : WordSignatureScheme) (A : AdmSystem)
    (n : ℕ) (pkSign skSignPack : List Bool)
    (hkeys : (pkSign, skSignPack) ∈ (ProbComp.eval ((mulSAN S A).kgenSign n)).support)
    (msg pkSanit ad σ : List Bool)
    (hσ : σ ∈ (ProbComp.eval ((mulSAN S A).sign msg skSignPack pkSanit ad)).support) :
    (mulSAN S A).verify msg σ pkSign pkSanit = true ∧
      (mulSAN S A).judge msg σ pkSign pkSanit = Origin.sig :=
  mulSANPair_verify_sign S S A n pkSign skSignPack hkeys msg pkSanit ad σ hσ

/-- **Remark 1 (sanitization correctness for `mulSAN S A`)**. -/
theorem mulSAN_verify_sanitize (S : WordSignatureScheme) (A : AdmSystem)
    (n : ℕ) (pkSign skSignPack pkSanit skSanitPack : List Bool)
    (hSignKeys : (pkSign, skSignPack) ∈ (ProbComp.eval ((mulSAN S A).kgenSign n)).support)
    (hSanitKeys : (pkSanit, skSanitPack) ∈ (ProbComp.eval ((mulSAN S A).kgenSanit n)).support)
    (msg ad modify σ : List Bool) (hadm : A.adm ad modify = true)
    (hσ : σ ∈ (ProbComp.eval ((mulSAN S A).sign msg skSignPack pkSanit ad)).support)
    (res : Option (List Bool × List Bool))
    (hres : res ∈ (ProbComp.eval
      ((mulSAN S A).sanitize msg modify σ pkSign skSanitPack)).support) :
    ∃ σ', res = some (A.applyMod modify msg, σ') ∧
      (mulSAN S A).verify (A.applyMod modify msg) σ' pkSign pkSanit = true :=
  mulSANPair_verify_sanitize S S A n pkSign skSignPack pkSanit skSanitPack
    hSignKeys hSanitKeys msg ad modify σ hadm hσ res hres

/-! ### Multivariate Hash-and-Sign Bridge (`main.tex:304-347`) -/

/-- Direct Protocol 1 verification check over `F^n → F^m` using signer key pair `kpSign`
(public map `P = S ∘ F ∘ T`), sanitizer key pair `kpSanit` (public map `R = Q ∘ X ∘ Y`), and hash
function `H : List Bool → (Fin m → F)` (`main.tex:336-338`). -/
noncomputable def mvMulSANVerify {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (kpSign kpSanit : MultivariateKeyPair F n m) (H : List Bool → (Fin m → F))
    (A : AdmSystem) (pkSignBits pkSanitBits msg ad : List Bool) (σ₁ σ₂ : Fin n → F) : Bool :=
  kpSign.verify (H (encFixedMsg (A.fixed ad msg) ad pkSanitBits)) σ₁ &&
    (kpSign.verify (H (encFullMsg msg pkSanitBits pkSignBits)) σ₂ ||
      kpSanit.verify (H (encFullMsg msg pkSanitBits pkSignBits)) σ₂)

/-- **Protocol 1 multivariate algebraic correctness (`main.tex:304-338, 353`)**: if `σ₁`, `σ₂`
are signed by `kpSign` and `σ'₂` is signed by `kpSanit` on an admissible modification
`msg' = A.applyMod modify msg`, then both `(msg, (σ₁, σ₂, ad))` and `(msg', (σ₁, σ'₂, ad))`
satisfy `mvMulSANVerify` (equivalently, the exact `P(σ₁) = msg₀` and `P(σ₂) = msg₁ ∨ R(σ'₂) = msg₂`
checks of Protocol 1). -/
theorem mvMulSAN_correctness {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (kpSign kpSanit : MultivariateKeyPair F n m) (H : List Bool → (Fin m → F))
    (A : AdmSystem) (pkSignBits pkSanitBits msg ad modify : List Bool)
    (hadm : A.adm ad modify = true)
    {σ₁ σ₂ σ'₂ : Fin n → F}
    (hσ₁ : kpSign.sign (H (encFixedMsg (A.fixed ad msg) ad pkSanitBits)) = some σ₁)
    (hσ₂ : kpSign.sign (H (encFullMsg msg pkSanitBits pkSignBits)) = some σ₂)
    (hσ'₂ : kpSanit.sign (H (encFullMsg (A.applyMod modify msg) pkSanitBits pkSignBits)) =
      some σ'₂) :
    mvMulSANVerify kpSign kpSanit H A pkSignBits pkSanitBits msg ad σ₁ σ₂ = true ∧
      mvMulSANVerify kpSign kpSanit H A pkSignBits pkSanitBits
        (A.applyMod modify msg) ad σ₁ σ'₂ = true := by
  have hv₁ := kpSign.verify_sign hσ₁
  have hv₂ := kpSign.verify_sign hσ₂
  have hv'₂ := kpSanit.verify_sign hσ'₂
  refine ⟨?_, ?_⟩
  · simp [mvMulSANVerify, hv₁, hv₂]
  · simp [mvMulSANVerify, A.fixed_applyMod ad modify msg hadm, hv₁, hv'₂]

/-! ### Unconditional Non-Vacuity Witness for `mulSAN` -/

/-- A concrete complete `WordSignatureScheme` (used solely as a structural non-vacuity inhabitant
for `mulSAN`, Remark 1 correctness, and Theorem 2 privacy; it is not claimed to satisfy
`EUFCMA`). -/
def structuralWordSignatureWitness : WordSignatureScheme where
  keyGen _ := pure ([true], [false])
  sign _ msg := pure msg
  verify _ msg sig := msg == sig
  keyGen_ppt := (ComputableInPolyTime.const ([true], [false])).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by
    have hsnd := ComputableInPolyTime.snd encBits encPairBits
    exact hsnd.fst'.beq hsnd.snd'
  verify_sign _ _ _ _ msg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    subst hsig
    simp

/-- Unconditional non-degenerate witness showing `mulSAN` is inhabited and executes end-to-end
signing, admissible sanitization on distinct messages `msg₀ ≠ msg₁`, and verification. -/
theorem mulSAN_inhabited_witness :
    let S := mulSAN structuralWordSignatureWitness bitMaskAdmSystem
    let ad : List Bool := [false, false, true, true]
    let modify : List Bool := [false, false, true, false]
    let msg₀ : List Bool := [true, false, false, true]
    let msg₁ : List Bool := [true, false, true, true]
    ∃ pkSign skSign pkSanit skSanit σ σ',
      (pkSign, skSign) ∈ (ProbComp.eval (S.kgenSign 1)).support ∧
      (pkSanit, skSanit) ∈ (ProbComp.eval (S.kgenSanit 1)).support ∧
      σ ∈ (ProbComp.eval (S.sign msg₀ skSign pkSanit ad)).support ∧
      some (msg₁, σ') ∈ (ProbComp.eval (S.sanitize msg₀ modify σ pkSign skSanit)).support ∧
      S.verify msg₀ σ pkSign pkSanit = true ∧
      S.judge msg₀ σ pkSign pkSanit = Origin.sig ∧
      S.verify msg₁ σ' pkSign pkSanit = true ∧
      msg₀ ≠ msg₁ := by
  intro S ad modify msg₀ msg₁
  have hSignK :
      ([true], encPairBits ([true], [false])) ∈ (ProbComp.eval (S.kgenSign 1)).support := by
    simp [S, mulSAN, mulSANPair, mulSANKGen, structuralWordSignatureWitness]
  have hSanitK :
      ([true], encPairBits ([true], [false])) ∈ (ProbComp.eval (S.kgenSanit 1)).support := by
    simp [S, mulSAN, mulSANPair, mulSANKGen, structuralWordSignatureWitness]
  have hadm : bitMaskAdmSystem.adm ad modify = true := bitMaskAdmSystem_nondegenerate.2.1
  have hmod : bitMaskAdmSystem.applyMod modify msg₀ = msg₁ := bitMaskAdmSystem_nondegenerate.2.2.1
  have hne : msg₀ ≠ msg₁ := bitMaskAdmSystem_nondegenerate.1
  let σ₁ := encFixedMsg (bitMaskAdmSystem.fixed ad msg₀) ad [true]
  let σ₂ := encFullMsg msg₀ [true] [true]
  let σ'₂ := encFullMsg msg₁ [true] [true]
  let σ := encTripleBits (σ₁, σ₂, ad)
  let σ' := encTripleBits (σ₁, σ'₂, ad)
  have hσ :
      σ ∈ (ProbComp.eval (S.sign msg₀ (encPairBits ([true], [false])) [true] ad)).support := by
    change σ ∈ (ProbComp.eval
      (mulSANSign structuralWordSignatureWitness bitMaskAdmSystem msg₀
        (encPairBits ([true], [false])) [true] ad)).support
    rw [mulSANSign_encPair]
    simp [structuralWordSignatureWitness, σ, σ₁, σ₂]
  have hSignCorrect := mulSAN_verify_sign structuralWordSignatureWitness bitMaskAdmSystem
    1 [true] (encPairBits ([true], [false])) hSignK msg₀ [true] ad σ hσ
  have hv₁ : structuralWordSignatureWitness.verify [true] σ₁ σ₁ = true := by
    simp [structuralWordSignatureWitness]
  have hsan : some (msg₁, σ') ∈ (ProbComp.eval
      (S.sanitize msg₀ modify σ [true] (encPairBits ([true], [false])))).support := by
    change some (msg₁, σ') ∈ (ProbComp.eval
      (mulSANSanitize structuralWordSignatureWitness structuralWordSignatureWitness bitMaskAdmSystem
        msg₀ modify (encTripleBits (σ₁, σ₂, ad)) [true] (encPairBits ([true], [false])))).support
    rw [mulSANSanitize_enc]
    simp only [hadm, show structuralWordSignatureWitness.verify [true]
      (encFixedMsg (bitMaskAdmSystem.fixed ad msg₀) ad [true]) σ₁ = true from hv₁,
      Bool.and_self, ↓reduceIte, hmod]
    simp [structuralWordSignatureWitness, σ', σ'₂]
  have hSanCorrect := mulSAN_verify_sanitize structuralWordSignatureWitness bitMaskAdmSystem
    1 [true] (encPairBits ([true], [false])) [true] (encPairBits ([true], [false]))
    hSignK hSanitK msg₀ ad modify σ hadm hσ (some (msg₁, σ')) hsan
  obtain ⟨σ'', hEq, hvSan⟩ := hSanCorrect
  have hσ'' : σ'' = σ' := by
    have h1 := Option.some.inj hEq
    exact (Prod.mk.inj h1).2.symm
  subst hσ''
  rw [hmod] at hvSan
  exact ⟨[true], encPairBits ([true], [false]), [true], encPairBits ([true], [false]),
    σ, σ', hSignK, hSanitK, hσ, hsan, hSignCorrect.1, hSignCorrect.2, hvSan, hne⟩

end Papers.arxiv_2312_16322

end
