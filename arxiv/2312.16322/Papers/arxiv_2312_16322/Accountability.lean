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

public import Papers.arxiv_2312_16322.Immutability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Sanitizer Accountability (Theorem 3) and Signer Accountability (Theorem 4) of `Mul-SAN`

This module proves **Theorem 3 (`thm:sanacc`, `main.tex:397-427`)** and
**Theorem 4 (`thm:signacc`, `main.tex:430-436`)** of `arXiv:2312.16322`:

* **Theorem 3 (`theorem_3_mulSANPair_sanitizerAccountable`,
  `theorem_3_mulSAN_sanitizerAccountable`)**: if `S_sign` is `EUFCMA`-secure, then `Mul-SAN` is
  sanitizer-accountable. The reduction `sanitizerAccForger` reuses `mulSANSignSimHandler` from
  `Immutability.lean` and extracts `(1 || msg* || pk*_sanit || pk_sign, σ₂*)`.
* **Theorem 4 (`theorem_4_mulSANPair_signerAccountable`,
  `theorem_4_mulSAN_signerAccountable`)**: if `S_sanit` is `EUFCMA`-secure, then `Mul-SAN` is
  signer-accountable. The reduction `signerAccForger` simulates `Mul-SAN.Sanitization` via
  `mulSANSanitSimHandler` (calling the base signing oracle only on admissible queries whose `σ₁`
  verifies under `pk_sign`) and extracts `(1 || msg* || pk_sanit || pk*_sign, σ₂*)`.

## Main definitions

* `Papers.arxiv_2312_16322.sanitizerAccForger`: Theorem 3 reduction adversary.
* `Papers.arxiv_2312_16322.mulSANSanitSimHandler`: stateless open oracle handler simulating
  `Mul-SAN.Sanitization` against an underlying signing oracle.
* `Papers.arxiv_2312_16322.sanitLogToBaseQueries`: maps the `Mul-SAN.Sanitization` query log to
  the underlying base signing-oracle queries.
* `Papers.arxiv_2312_16322.signerAccForger`: Theorem 4 reduction adversary.

## Main results

* `Papers.arxiv_2312_16322.succProbability_sanitizerAccGame_le`,
  `Papers.arxiv_2312_16322.theorem_3_mulSANPair_sanitizerAccountable`,
  `Papers.arxiv_2312_16322.theorem_3_mulSAN_sanitizerAccountable`
* `Papers.arxiv_2312_16322.succProbability_signerAccGame_le`,
  `Papers.arxiv_2312_16322.theorem_4_mulSANPair_signerAccountable`,
  `Papers.arxiv_2312_16322.theorem_4_mulSAN_signerAccountable`
-/

public section

namespace Papers.arxiv_2312_16322

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM SanitizableSignatureScheme
open scoped NNReal

/-! ### Theorem 3: Sanitizer Accountability (`thm:sanacc`, `main.tex:397-427`) -/

/-- **Reduction adversary `B` for Theorem 3 (`main.tex:405-425`)**: runs the sanitizer
accountability adversary against `mulSANSignSimHandler`, parses `(pk*_sanit, msg*, σ*)`, unpacks
`σ* = (σ₁*, σ₂*, AD*)`, and outputs the base forgery `(1 || msg* || pk*_sanit || pk_sign, σ₂*)`. -/
def sanitizerAccForger (A : AdmSystem) (bound : ℕ → ℕ → ℕ)
    (adversary : SanitAccAdversary) : Forger :=
  fun n pkSign ↦ do
    let ((pkSanitStar, msgStar, σStar), _) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mulSANSignSimHandler A bound n pkSign))
      (adversary n pkSign)).run ()
    let (_, σ₂Star, _) := decTripleBits.decode σStar
    return (encFullMsg msgStar pkSanitStar pkSign, σ₂Star)

/-- `sanitizerAccForger` preserves uniform strict oracle PPT. -/
theorem isOraclePPT_sanitizerAccForger (A : AdmSystem) {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adversary : SanitAccAdversary} (hadversary : IsOraclePPT encTripleBits adversary) :
    IsOraclePPT encPairBits (sanitizerAccForger A bound adversary) := by
  have hrun := isOraclePPTOn_run_mulSANSignSimHandler A hbound hadversary
  let ECaller := encPair encUnary encBits
  let EOut := encPair encTripleBits (encFinEnum Unit)
  let EIn := encPair ECaller EOut
  have hc := ComputableInPolyTime.fst ECaller EOut
  have hr := ComputableInPolyTime.snd ECaller EOut
  have hpkSign := hc.snd'
  have hout := hr.fst'
  have hpkSanit := hout.fst'
  have hmsg := hout.snd'.fst'
  have hσ₂ := (decTripleBits.computableInPolyTime.comp hout.snd'.snd').snd'.fst'
  have hm₁ := computableInPolyTime_encFullMsg.comp (hmsg.prod (hpkSanit.prod hpkSign))
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ((List Bool × List Bool × List Bool) × Unit) ↦
        (encFullMsg p.2.1.2.1 p.2.1.1 p.1.2, (decTripleBits.decode p.2.1.2.2).2.1))
      EIn encPairBits :=
    hm₁.prod hσ₂
  unfold sanitizerAccForger
  exact (hrun.bind_with (hpost.isOraclePPTOn (Operation := Unit))).isOraclePPT

/-- **Pointwise reduction bound for Theorem 3 (`main.tex:424-425`)**: any adversary's success
probability in `sanitizerAccGame` against `mulSANPair S_sign S_sanit A` is at most the `EUFCMA`
forging probability of `sanitizerAccForger A bound adversary` against `S_sign`. -/
theorem succProbability_sanitizerAccGame_le
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    {bound : ℕ → ℕ → ℕ} (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S_sign.keyGen n)).support,
      ∀ msg : List Bool, ∀ sig ∈ (ProbComp.eval (S_sign.sign keys.2 msg)).support,
        sig.length ≤ bound n msg.length)
    (adversary : SanitAccAdversary) :
    Game.succProbability
        (ProbComp.eval ((mulSANPair S_sign S_sanit A).sanitizerAccGame adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (S_sign.eufCmaGame (sanitizerAccForger A bound adversary) n)) := by
  apply Game.succProbability_mono
  rw [SanitizableSignatureScheme.sanitizerAccGame_eq]
  simp only [WordSignatureScheme.eufCmaGame, mulSANPair_kgenSign, mulSANKGen_eq,
    sanitizerAccForger, OracleComp.interpret_bind, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨pkSign, skSign⟩ hkeys ↦ ?_
  have hsim := eval_run_mulSANSignSimHandler S_sign S_sanit A (pkSign := pkSign)
    (hbound (pkSign, skSign) hkeys) (adversary n pkSign)
  have hrhs :
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
          (S_sign.signingOracle skSign))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mulSANSignSimHandler A bound n pkSign))
          (adversary n pkSign)).run ())).run [])) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
          ((mulSANPair S_sign S_sanit A).signOracle (encPairBits (pkSign, skSign))))
        (adversary n pkSign)).run [])).map
        (fun r ↦ ((r.1, ()), signLogToBaseQueries A pkSign r.2)) := by
    rw [ProbOracleComp.eval_run_interpret]
    exact hsim
  rw [hrhs, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨⟨pkSanitStar, msgStar, σStar⟩, log⟩ _ ↦ ?_
  simp only [Function.comp_apply]
  rcases hdec : decTripleBits.decode σStar with ⟨σ₁Star, σ₂Star, adStar⟩
  have hdec1 : decTripleBits.1 σStar = (σ₁Star, σ₂Star, adStar) := hdec
  set mStar := encFullMsg msgStar pkSanitStar pkSign
  by_cases hwin :
      ((mulSANPair S_sign S_sanit A).verify msgStar σStar pkSign pkSanitStar &&
        ((mulSANPair S_sign S_sanit A).judge msgStar σStar pkSign pkSanitStar == Origin.sig) &&
        decide (∀ q ∈ log, (pkSanitStar, msgStar) ≠ (q.2.2, q.1))) = true
  · rw [hwin]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwin
    rcases hwin with ⟨⟨_, hjudge⟩, hfresh⟩
    rw [mulSANPair_judge, mulSANJudge_eq, hdec] at hjudge
    dsimp only at hjudge
    have hv₂ : S_sign.verify pkSign mStar σ₂Star = true := by
      simpa [mStar] using hjudge
    have hnotmem : mStar ∉ signLogToBaseQueries A pkSign log := by
      intro hmem
      rw [mem_signLogToBaseQueries] at hmem
      obtain ⟨q, hqLog, hEq | hEq⟩ := hmem
      · obtain ⟨hmsgEq, hpkEq, _⟩ := encFullMsg_injective hEq
        exact hfresh q hqLog (Prod.ext hpkEq hmsgEq)
      · exact encFixedMsg_ne_encFullMsg _ _ _ _ _ _ hEq.symm
    have hcontains : (signLogToBaseQueries A pkSign log).contains mStar = false := by
      rw [Bool.eq_false_iff]
      intro hc
      exact hnotmem (List.contains_iff_mem.mp hc)
    simp only [hdec1, mStar, hcontains, Bool.not_false, hv₂, Bool.and_self, le_rfl]
  · have hfalse :
        ((mulSANPair S_sign S_sanit A).verify msgStar σStar pkSign pkSanitStar &&
          ((mulSANPair S_sign S_sanit A).judge msgStar σStar pkSign pkSanitStar == Origin.sig) &&
          decide (∀ q ∈ log, (pkSanitStar, msgStar) ≠ (q.2.2, q.1))) = false :=
      Bool.eq_false_iff.mpr hwin
    rw [hfalse]
    simp

/-- **Theorem 3 (`thm:sanacc`, `main.tex:397-427`)** (two-scheme form): if `S_sign` is
`EUFCMA`-secure, then `mulSANPair S_sign S_sanit A` is sanitizer-accountable. -/
theorem theorem_3_mulSANPair_sanitizerAccountable
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) (hSign : S_sign.EUFCMA) :
    (mulSANPair S_sign S_sanit A).SanitizerAccountable := by
  rw [SanitizableSignatureScheme.sanitizerAccountable_iff]
  obtain ⟨bound, hboundPoly, hbound⟩ := S_sign.toSignatureScheme.exists_sign_length_bound
  exact Game.Indistinguishable.of_succProbability_reduction hSign
    (sanitizerAccForger A bound)
    (fun adversary ha ↦ isOraclePPT_sanitizerAccForger A hboundPoly ha)
    (fun adversary _ n ↦ succProbability_sanitizerAccGame_le S_sign S_sanit A n
      (fun keys hkeys msg sig hsig ↦ hbound n keys hkeys msg sig hsig) adversary)

/-- **Theorem 3 (`thm:sanacc`, `main.tex:397-427`)**: the proposed sanitizable signature scheme
`Mul-SAN` is sanitizer-accountable whenever the underlying MQ-based signature scheme is
unforgeable (`S.EUFCMA`). -/
theorem theorem_3_mulSAN_sanitizerAccountable (S : WordSignatureScheme) (A : AdmSystem)
    (hS : S.EUFCMA) :
    (mulSAN S A).SanitizerAccountable := by
  rw [mulSAN_eq_mulSANPair]
  exact theorem_3_mulSANPair_sanitizerAccountable S S A hS

/-! ### Theorem 4: Signer Accountability (`thm:signacc`, `main.tex:430-436`) -/

/-- Open oracle handler simulating `Mul-SAN.Sanitization(·, ·, ·, ·, sk_sanit)` given oracle access
to the sanitizer's underlying signing oracle `S_sanit.signingOracle sk_sanit`. On an admissible
query whose `σ₁` verifies under `pk_sign`, it queries `1 || MODIFY(msg) || pk_sanit || pk_sign`
for `σ'₂`; otherwise it returns `encOptPairBits none` without calling the external oracle. -/
def mulSANSanitSimHandler (S_sign : WordSignatureScheme) (A : AdmSystem)
    (bound : ℕ → ℕ → ℕ) (n : ℕ) (pkSanit : List Bool)
    (request : Unit × List Bool) : StateT Unit (WordOracleComp Unit) (List Bool) :=
  fun _ ↦
    let (msg, modify, sigPack, pkSign) := decQuadBits.decode request.2
    let (σ₁, _, ad) := decTripleBits.decode sigPack
    let msgFix := A.fixed ad msg
    if A.adm ad modify && S_sign.verify pkSign (encFixedMsg msgFix ad pkSanit) σ₁ then do
      let msg' := A.applyMod modify msg
      let m₂ := encFullMsg msg' pkSanit pkSign
      let σ'₂ ← List.take (bound n m₂.length) <$> ProbOracleComp.query ((), m₂)
      return (encOptPairBits (some (msg', encTripleBits (σ₁, σ'₂, ad))), ())
    else
      return (encOptPairBits none, ())

/-- Map a `Mul-SAN.Sanitization` query log (newest-first pairs `(pk_sign, msg')`) to the exact
newest-first list of base messages queried by `mulSANSanitSimHandler`. -/
def sanitLogToBaseQueries (pkSanit : List Bool) (log : List (List Bool × List Bool)) :
    List (List Bool) :=
  log.map fun q ↦ encFullMsg q.2 pkSanit q.1

private theorem isOraclePPTOn_mulSANSanitSimHandler (S_sign : WordSignatureScheme) (A : AdmSystem)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encHandlerCall (encPair encUnary encBits) (encFinEnum Unit) (encFinEnum Unit))
      (encPair encBits (encFinEnum Unit))
      (fun p : (ℕ × List Bool) × ((Unit × List Bool) × Unit) ↦
        mulSANSanitSimHandler S_sign A bound p.1.1 p.1.2 p.2.1 p.2.2) := by
  let ECaller := encPair encUnary encBits
  let EReq := encPair (encPair (encFinEnum Unit) encBits) (encFinEnum Unit)
  let EIn := encPair ECaller EReq
  have hc := ComputableInPolyTime.fst ECaller EReq
  have hr := ComputableInPolyTime.snd ECaller EReq
  have hn := hc.fst'
  have hpkSanit := hc.snd'
  have hdecQ := decQuadBits.computableInPolyTime.comp hr.fst'.snd'
  have hmsg := hdecQ.fst'
  have hmod := hdecQ.snd'.fst'
  have hsigPack := hdecQ.snd'.snd'.fst'
  have hpkSign := hdecQ.snd'.snd'.snd'
  have hdecS := decTripleBits.computableInPolyTime.comp hsigPack
  have hσ₁ := hdecS.fst'
  have had := hdecS.snd'.snd'
  have hfix := A.fixed_polyTime.comp (had.prod hmsg)
  have hm₀ := computableInPolyTime_encFixedMsg.comp (hfix.prod (had.prod hpkSanit))
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ((Unit × List Bool) × Unit) ↦
        let q := decQuadBits.decode p.2.1.2
        let s := decTripleBits.decode q.2.2.1
        A.adm s.2.2 q.2.1 &&
          S_sign.verify q.2.2.2 (encFixedMsg (A.fixed s.2.2 q.1) s.2.2 p.1.2) s.1)
      EIn encBool :=
    (A.adm_polyTime.comp (had.prod hmod)).bool_and'
      (S_sign.computableInPolyTime_verify_comp hpkSign hm₀ hσ₁)
  have hmsg' := A.applyMod_polyTime.comp (hmod.prod hmsg)
  have hm₂ := computableInPolyTime_encFullMsg.comp (hmsg'.prod (hpkSanit.prod hpkSign))
  have hlim := hbound.comp (hn.prod (ComputableInPolyTime.length_bits.comp hm₂))
  have hq : IsOraclePPTOn (Operation := Unit) EIn encBits
      (fun p ↦
        let q := decQuadBits.decode p.2.1.2
        let m₂ := encFullMsg (A.applyMod q.2.1 q.1) p.1.2 q.2.2.2
        List.take (bound p.1.1 m₂.length) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), m₂)) :=
    IsOraclePPTOn.query_take () hm₂ hlim
  have hp := ComputableInPolyTime.fst EIn encBits
  have hσ'₂ := ComputableInPolyTime.snd EIn encBits
  have henc3 : ComputableInPolyTime encTripleBits encTripleBits encBits := .of_eq fun _ ↦ rfl
  have hencOpt : ComputableInPolyTime encOptPairBits encOptPairBits encBits := .of_eq fun _ ↦ rfl
  have hsome : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × ((Unit × List Bool) × Unit)) × List Bool ↦
        let q := decQuadBits.decode r.1.2.1.2
        let s := decTripleBits.decode q.2.2.1
        (encOptPairBits (some (A.applyMod q.2.1 q.1, encTripleBits (s.1, r.2, s.2.2))), ()))
      (encPair EIn encBits) (encPair encBits (encFinEnum Unit)) :=
    (hencOpt.comp ((ComputableInPolyTime.optionSome encPairBits).comp
      ((hmsg'.comp hp).prod (henc3.comp ((hσ₁.comp hp).prod (hσ'₂.prod (had.comp hp))))))).prod
      (ComputableInPolyTime.const ())
  have hbranchYes : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits (encFinEnum Unit))
      (fun p ↦ do
        let q := decQuadBits.decode p.2.1.2
        let s := decTripleBits.decode q.2.2.1
        let msg' := A.applyMod q.2.1 q.1
        let m₂ := encFullMsg msg' p.1.2 q.2.2.2
        let σ'₂ ← List.take (bound p.1.1 m₂.length) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), m₂)
        return (encOptPairBits (some (msg', encTripleBits (s.1, σ'₂, s.2.2))), ())) :=
    hq.bind_with (hsome.isOraclePPTOn (Operation := Unit))
  have hbranchNo : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits (encFinEnum Unit))
      (fun _ ↦ pure (encOptPairBits none, ())) :=
    (ComputableInPolyTime.const (encOptPairBits none, ())).isOraclePPTOn
  unfold mulSANSanitSimHandler
  exact IsOraclePPTOn.cond hcond hbranchYes hbranchNo

/-- Running any oracle-PPT `Sanitization`-oracle adversary against `mulSANSanitSimHandler` is
uniformly strict oracle PPT. -/
theorem isOraclePPTOn_run_mulSANSanitSimHandler
    (S_sign : WordSignatureScheme) (A : AdmSystem) {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {β : Type} {encOut : β ↪ List Bool}
    {adversary : ℕ → List Bool → WordOracleComp Unit β}
    (hadversary : IsOraclePPT encOut adversary) :
    IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) (encPair encOut (encFinEnum Unit))
      (fun caller : ℕ × List Bool ↦
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mulSANSanitSimHandler S_sign A bound caller.1 caller.2))
          (adversary caller.1 caller.2)).run ()) := by
  let ECaller := encPair encUnary encBits
  let EResIn := encPair ECaller encBits
  have hc := ComputableInPolyTime.fst ECaller encBits
  have hw := ComputableInPolyTime.snd ECaller encBits
  have hdecQ := decQuadBits.computableInPolyTime.comp hw
  have hmsg := hdecQ.fst'
  have hmod := hdecQ.snd'.fst'
  have hsigPack := hdecQ.snd'.snd'.fst'
  have hpkSign := hdecQ.snd'.snd'.snd'
  have hdecS := decTripleBits.computableInPolyTime.comp hsigPack
  have hσ₁ := hdecS.fst'
  have had := hdecS.snd'.snd'
  have hmsg' := A.applyMod_polyTime.comp (hmod.prod hmsg)
  have hm₂ := computableInPolyTime_encFullMsg.comp (hmsg'.prod (hc.snd'.prod hpkSign))
  have hlim := hbound.comp (hc.fst'.prod (ComputableInPolyTime.length_bits.comp hm₂))
  let resources : (ℕ × List Bool) → List Bool → ℕ := fun caller w ↦
    let q := decQuadBits.decode w
    let s := decTripleBits.decode q.2.2.1
    let msg' := A.applyMod q.2.1 q.1
    let m₂ := encFullMsg msg' caller.2 q.2.2.2
    2 * msg'.length + 2 * s.1.length + 2 * bound caller.1 m₂.length + s.2.2.length + 12
  have hres : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ resources p.1 p.2)
      EResIn encUnary := by
    have h1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool ↦
          (A.applyMod (decQuadBits.decode p.2).2.1 (decQuadBits.decode p.2).1).length)
        EResIn encUnary := ComputableInPolyTime.length_bits.comp hmsg'
    have h2 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool ↦
          (decTripleBits.decode (decQuadBits.decode p.2).2.2.1).1.length)
        EResIn encUnary := ComputableInPolyTime.length_bits.comp hσ₁
    have h3 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool ↦
          bound p.1.1 (encFullMsg (A.applyMod (decQuadBits.decode p.2).2.1
            (decQuadBits.decode p.2).1) p.1.2 (decQuadBits.decode p.2).2.2.2).length)
        EResIn encUnary := hlim
    have h4 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool ↦
          (decTripleBits.decode (decQuadBits.decode p.2).2.2.1).2.2.length)
        EResIn encUnary := ComputableInPolyTime.length_bits.comp had
    dsimp only [resources]
    fun_prop
  exact hadversary.run_interpret_preprocess_open
    (prepare := id) (initial := fun _ ↦ ()) (resources := resources)
    ComputableInPolyTime.id'
    (isOraclePPTOn_mulSANSanitSimHandler S_sign A hbound)
    (ComputableInPolyTime.const ())
    (fun _ _ ↦ True) (fun _ ↦ trivial) hres
    (fun caller request state _ result hresult ↦ by
      cases state
      dsimp only [mulSANSanitSimHandler] at hresult
      split_ifs at hresult
      · simp only [OracleComp.mem_supportWith_bind_iff,
          OracleComp.mem_supportWith_map_iff] at hresult
        obtain ⟨σ'₂, ⟨w₂, -, rfl⟩, hpure⟩ := hresult
        have hresEq : result =
            (encOptPairBits (some (A.applyMod (decQuadBits.decode request.2).2.1
                (decQuadBits.decode request.2).1,
              encTripleBits ((decTripleBits.decode (decQuadBits.decode request.2).2.2.1).1,
                List.take (bound caller.1 (encFullMsg
                  (A.applyMod (decQuadBits.decode request.2).2.1 (decQuadBits.decode request.2).1)
                  caller.2 (decQuadBits.decode request.2).2.2.2).length) w₂,
                (decTripleBits.decode (decQuadBits.decode request.2).2.2.1).2.2))), ()) := by
          simpa [OracleComp.support] using hpure
        subst hresEq
        refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
        dsimp only [resources]
        rw [length_encOptPairBits_some, length_encTripleBits]
        let a := (A.applyMod (decQuadBits.decode request.2).2.1
          (decQuadBits.decode request.2).1).length
        let b := (decTripleBits.decode (decQuadBits.decode request.2).2.2.1).1.length
        let c := bound caller.1 (encFullMsg (A.applyMod (decQuadBits.decode request.2).2.1
          (decQuadBits.decode request.2).1) caller.2 (decQuadBits.decode request.2).2.2.2).length
        let d := (decTripleBits.decode (decQuadBits.decode request.2).2.2.1).2.2.length
        have hc : (List.take c w₂).length ≤ c := List.length_take_le c w₂
        change (2 * a + 1 + (2 * b + 1 + (2 * (List.take c w₂).length + 1 + d))) + 1 ≤
          2 * a + 2 * b + 2 * c + d + 12
        omega
      · have hresEq : result = (encOptPairBits none, ()) := by
          simpa [OracleComp.support] using hresult
        subst hresEq
        refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
        rw [length_encOptPairBits_none]
        omega)

/-- **Exact simulation law for `mulSANSanitSimHandler`**: when `bound n |m|` bounds every
`S_sanit`-signature length under `skSanit`, interpreting `mulSANSanitSimHandler` against
`S_sanit.signingOracle skSanit` has the exact same joint output and mapped query-log distribution
as running against `(mulSANPair S_sign S_sanit A).sanitOracle (encPairBits (pkSanit, skSanit))`. -/
theorem eval_run_mulSANSanitSimHandler
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    {bound : ℕ → ℕ → ℕ} {n : ℕ} {pkSanit skSanit : List Bool}
    (hbound : ∀ msg : List Bool, ∀ sig ∈ (ProbComp.eval (S_sanit.sign skSanit msg)).support,
      sig.length ≤ bound n msg.length)
    {α : Type} (program : WordOracleComp Unit α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifOracle k))
        (fun q state ↦ ProbComp.eval (S_sanit.signingOracle skSanit q state)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mulSANSanitSimHandler S_sign A bound n pkSanit))
        program).run ())).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
          ((mulSANPair S_sign S_sanit A).sanitOracle (encPairBits (pkSanit, skSanit))))
        program).run [])).map (fun r ↦ ((r.1, ()), sanitLogToBaseQueries pkSanit r.2)) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : Unit × List Bool) (log : List (List Bool × List Bool)) ↦
      ProbComp.eval
        ((mulSANPair S_sign S_sanit A).sanitOracle (encPairBits (pkSanit, skSanit)) q log))
    (oracle' := fun (q : Unit × List Bool) (state : Unit × List (List Bool)) ↦
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifOracle k))
          (fun q st ↦ ProbComp.eval (S_sanit.signingOracle skSanit q st)))
        ((mulSANSanitSimHandler S_sign A bound n pkSanit q).run state.1)).run state.2).map
        (fun res ↦ (res.1.1, res.1.2, res.2)))
    (represent := fun log ↦ ((), sanitLogToBaseQueries pkSanit log))
    (step := by
      rintro ⟨⟨⟩, w⟩ log
      rcases hdecQ : decQuadBits.decode w with ⟨msg, modify, sigPack, pkSign⟩
      rcases hdecS : decTripleBits.decode sigPack with ⟨σ₁, σ₂, ad⟩
      dsimp only [StateT.run, mulSANSanitSimHandler]
      rw [SanitizableSignatureScheme.sanitOracle_apply]
      simp only [hdecQ, mulSANPair_sanitize, mulSANSanitize_encKey, hdecS]
      cases hcond : A.adm ad modify &&
          S_sign.verify pkSign (encFixedMsg (A.fixed ad msg) ad pkSanit) σ₁
      · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, OracleComp.interpret_pure,
          pmf_norm]
        change PMF.pure _ = PMF.map _ (PMF.pure _)
        simp
      · simp only [↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_map,
          ProbOracleComp.interpret_query, OracleComp.interpret_pure,
          WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
          SignatureScheme.signingOracleOn, ProbComp.eval_bind, ProbComp.eval_pure]
        simp only [bind, StateT.bind, Functor.map, StateT.map, pure, StateT.pure, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun σ'₂ hσ'₂ ↦ ?_
        rw [List.take_of_length_le (hbound _ σ'₂ hσ'₂)]
        change PMF.map _ (ProbComp.eval (pure _)) = _
        simp [sanitLogToBaseQueries])
    program []
  rw [show ((), sanitLogToBaseQueries pkSanit []) = ((), []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

/-- **Reduction adversary for Theorem 4 (`main.tex:434-436`)**: runs the signer accountability
adversary against `mulSANSanitSimHandler`, parses `(pk*_sign, msg*, σ*)`, unpacks
`σ* = (σ₁*, σ₂*, AD*)`, and outputs the base forgery `(1 || msg* || pk_sanit || pk*_sign, σ₂*)`. -/
def signerAccForger (S_sign : WordSignatureScheme) (A : AdmSystem) (bound : ℕ → ℕ → ℕ)
    (adversary : SignerAccAdversary) : Forger :=
  fun n pkSanit ↦ do
    let ((pkSignStar, msgStar, σStar), _) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mulSANSanitSimHandler S_sign A bound n pkSanit))
      (adversary n pkSanit)).run ()
    let (_, σ₂Star, _) := decTripleBits.decode σStar
    return (encFullMsg msgStar pkSanit pkSignStar, σ₂Star)

/-- `signerAccForger` preserves uniform strict oracle PPT. -/
theorem isOraclePPT_signerAccForger (S_sign : WordSignatureScheme) (A : AdmSystem)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adversary : SignerAccAdversary} (hadversary : IsOraclePPT encTripleBits adversary) :
    IsOraclePPT encPairBits (signerAccForger S_sign A bound adversary) := by
  have hrun := isOraclePPTOn_run_mulSANSanitSimHandler S_sign A hbound hadversary
  let ECaller := encPair encUnary encBits
  let EOut := encPair encTripleBits (encFinEnum Unit)
  let EIn := encPair ECaller EOut
  have hc := ComputableInPolyTime.fst ECaller EOut
  have hr := ComputableInPolyTime.snd ECaller EOut
  have hpkSanit := hc.snd'
  have hout := hr.fst'
  have hpkSign := hout.fst'
  have hmsg := hout.snd'.fst'
  have hσ₂ := (decTripleBits.computableInPolyTime.comp hout.snd'.snd').snd'.fst'
  have hm₂ := computableInPolyTime_encFullMsg.comp (hmsg.prod (hpkSanit.prod hpkSign))
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ((List Bool × List Bool × List Bool) × Unit) ↦
        (encFullMsg p.2.1.2.1 p.1.2 p.2.1.1, (decTripleBits.decode p.2.1.2.2).2.1))
      EIn encPairBits :=
    hm₂.prod hσ₂
  unfold signerAccForger
  exact (hrun.bind_with (hpost.isOraclePPTOn (Operation := Unit))).isOraclePPT

/-- **Pointwise reduction bound for Theorem 4 (`main.tex:434-436`)**: any adversary's success
probability in `signerAccGame` against `mulSANPair S_sign S_sanit A` is at most the `EUFCMA`
forging probability of `signerAccForger S_sign A bound adversary` against `S_sanit`. -/
theorem succProbability_signerAccGame_le
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    {bound : ℕ → ℕ → ℕ} (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S_sanit.keyGen n)).support,
      ∀ msg : List Bool, ∀ sig ∈ (ProbComp.eval (S_sanit.sign keys.2 msg)).support,
        sig.length ≤ bound n msg.length)
    (adversary : SignerAccAdversary) :
    Game.succProbability
        (ProbComp.eval ((mulSANPair S_sign S_sanit A).signerAccGame adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (S_sanit.eufCmaGame (signerAccForger S_sign A bound adversary) n)) := by
  apply Game.succProbability_mono
  rw [SanitizableSignatureScheme.signerAccGame_eq]
  simp only [WordSignatureScheme.eufCmaGame, mulSANPair_kgenSanit, mulSANKGen_eq,
    signerAccForger, OracleComp.interpret_bind, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨pkSanit, skSanit⟩ hkeys ↦ ?_
  have hsim := eval_run_mulSANSanitSimHandler S_sign S_sanit A (pkSanit := pkSanit)
    (hbound (pkSanit, skSanit) hkeys) (adversary n pkSanit)
  have hrhs :
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
          (S_sanit.signingOracle skSanit))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mulSANSanitSimHandler S_sign A bound n pkSanit))
          (adversary n pkSanit)).run ())).run [])) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
          ((mulSANPair S_sign S_sanit A).sanitOracle (encPairBits (pkSanit, skSanit))))
        (adversary n pkSanit)).run [])).map
        (fun r ↦ ((r.1, ()), sanitLogToBaseQueries pkSanit r.2)) := by
    rw [ProbOracleComp.eval_run_interpret]
    exact hsim
  rw [hrhs, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨⟨pkSignStar, msgStar, σStar⟩, log⟩ _ ↦ ?_
  simp only [Function.comp_apply]
  rcases hdec : decTripleBits.decode σStar with ⟨σ₁Star, σ₂Star, adStar⟩
  have hdec1 : decTripleBits.1 σStar = (σ₁Star, σ₂Star, adStar) := hdec
  set mStar := encFullMsg msgStar pkSanit pkSignStar
  by_cases hwin :
      ((mulSANPair S_sign S_sanit A).verify msgStar σStar pkSignStar pkSanit &&
        ((mulSANPair S_sign S_sanit A).judge msgStar σStar pkSignStar pkSanit == Origin.san) &&
        decide (∀ q ∈ log, (pkSignStar, msgStar) ≠ q)) = true
  · rw [hwin]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwin
    rcases hwin with ⟨⟨hver, hjudge⟩, hfresh⟩
    rw [mulSANPair_verify, mulSANVerify_eq, hdec] at hver
    rw [mulSANPair_judge, mulSANJudge_eq, hdec] at hjudge
    dsimp only at hver hjudge
    have hnotSign : S_sign.verify pkSignStar mStar σ₂Star = false := by
      simpa [mStar] using hjudge
    have hvSanit : S_sanit.verify pkSanit mStar σ₂Star = true := by
      have hor := (Bool.and_eq_true _ _).mp hver |>.2
      simpa [mStar, hnotSign] using hor
    have hnotmem : mStar ∉ sanitLogToBaseQueries pkSanit log := by
      intro hmem
      simp only [sanitLogToBaseQueries, List.mem_map] at hmem
      obtain ⟨⟨pkSignQ, msgQ⟩, hqLog, hEq⟩ := hmem
      obtain ⟨hmsgEq, _, hpkEq⟩ := encFullMsg_injective hEq.symm
      exact hfresh (pkSignQ, msgQ) hqLog (Prod.ext hpkEq hmsgEq)
    have hcontains : (sanitLogToBaseQueries pkSanit log).contains mStar = false := by
      rw [Bool.eq_false_iff]
      intro hc
      exact hnotmem (List.contains_iff_mem.mp hc)
    simp only [hdec1, mStar, hcontains, Bool.not_false, hvSanit, Bool.and_self, le_rfl]
  · have hfalse :
        ((mulSANPair S_sign S_sanit A).verify msgStar σStar pkSignStar pkSanit &&
          ((mulSANPair S_sign S_sanit A).judge msgStar σStar pkSignStar pkSanit == Origin.san) &&
          decide (∀ q ∈ log, (pkSignStar, msgStar) ≠ q)) = false :=
      Bool.eq_false_iff.mpr hwin
    rw [hfalse]
    simp

/-- **Theorem 4 (`thm:signacc`, `main.tex:430-436`)** (two-scheme form): if the underlying
signature scheme `S_sanit` employed in sanitization is `EUFCMA`-secure, then
`mulSANPair S_sign S_sanit A` is signer-accountable. -/
theorem theorem_4_mulSANPair_signerAccountable
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) (hSanit : S_sanit.EUFCMA) :
    (mulSANPair S_sign S_sanit A).SignerAccountable := by
  rw [SanitizableSignatureScheme.signerAccountable_iff]
  obtain ⟨bound, hboundPoly, hbound⟩ := S_sanit.toSignatureScheme.exists_sign_length_bound
  exact Game.Indistinguishable.of_succProbability_reduction hSanit
    (signerAccForger S_sign A bound)
    (fun adversary ha ↦ isOraclePPT_signerAccForger S_sign A hboundPoly ha)
    (fun adversary _ n ↦ succProbability_signerAccGame_le S_sign S_sanit A n
      (fun keys hkeys msg sig hsig ↦ hbound n keys hkeys msg sig hsig) adversary)

/-- **Theorem 4 (`thm:signacc`, `main.tex:430-436`)**: the proposed sanitizable signature scheme
`Mul-SAN` is signer-accountable if the underlying MQ-based signature scheme employed in
sanitization is unforgeable (`S.EUFCMA`). -/
theorem theorem_4_mulSAN_signerAccountable (S : WordSignatureScheme) (A : AdmSystem)
    (hS : S.EUFCMA) :
    (mulSAN S A).SignerAccountable := by
  rw [mulSAN_eq_mulSANPair]
  exact theorem_4_mulSANPair_signerAccountable S S A hS

end Papers.arxiv_2312_16322

end
