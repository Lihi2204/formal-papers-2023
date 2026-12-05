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

public import Papers.arxiv_2312_16322.Accountability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Accountability Implies Unforgeability (Brzuska et al. 2009) and Theorem 5

This module proves:

1. **General Brzuska et al. (2009) implication (`unforgeable_of_accountable`, `main.tex:442`)**:
   for **any** `S : SanitizableSignatureScheme`, if `S` is both signer-accountable and
   sanitizer-accountable, then `S` is unforgeable. The proof constructs two strict oracle-PPT
   reductions (`unforgeToSanitAcc` and `unforgeToSignerAcc`), establishes exact marginal simulation
   laws, and splits any unforgeability win according to the two outcomes of `S.judge`
   (`Origin.sig` vs `Origin.san`).
2. **Theorem 5 (`theorem_5_mulSANPair_unforgeable`, `theorem_5_mulSAN_unforgeable`,
   `main.tex:437-443`)**: `Mul-SAN` is unforgeable under the assumption that the underlying
   MQ-based signature scheme is unforgeable (`EUFCMA`), deduced directly from Theorems 3 and 4 via
   `unforgeable_of_accountable`.

## Main definitions

* `Papers.arxiv_2312_16322.unforgeToSanitAcc`: reduces an unforgeability adversary to a
  sanitizer-accountability adversary by sampling `(pk_sanit, sk_sanit)` locally.
* `Papers.arxiv_2312_16322.unforgeToSignerAcc`: reduces an unforgeability adversary to a
  signer-accountability adversary by sampling `(pk_sign, sk_sign)` locally.

## Main results

* `Papers.arxiv_2312_16322.succProbability_unforgeabilityGame_le`
* `Papers.arxiv_2312_16322.SanitizableSignatureScheme.unforgeable_of_accountable`
* `Papers.arxiv_2312_16322.theorem_5_mulSANPair_unforgeable`
* `Papers.arxiv_2312_16322.theorem_5_mulSAN_unforgeable`
-/

public section

namespace Papers.arxiv_2312_16322

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM SanitizableSignatureScheme
open scoped NNReal ENNReal

/-! ### Reduction 1: Unforgeability to Sanitizer Accountability -/

/-- Open oracle handler simulating `unforgeOracle` inside `EXP-San-Acc`: channel `false`
(`Signature`) forwards to the external `Signature` oracle (truncating replies to
`signBound n |w|`), and channel `true` (`Sanitization`) runs `S.sanitize` locally using the
self-generated sanitizer secret key `skSanit`. -/
def unforgeSanitAccHandler (S : SanitizableSignatureScheme) (signBound : ℕ → ℕ → ℕ)
    (n : ℕ) (skSanit : List Bool) (request : Bool × List Bool) :
    StateT Unit (WordOracleComp Unit) (List Bool) :=
  fun _ ↦
    if !request.1 then do
      let σ ← List.take (signBound n request.2.length) <$> ProbOracleComp.query ((), request.2)
      return (σ, ())
    else do
      let (msg, modify, σ, pkSign) := decQuadBits.decode request.2
      let res ← ProbOracleComp.sample (S.sanitize msg modify σ pkSign skSanit)
      return (encOptPairBits res, ())

/-- Reduction adversary from `EXP-Unforgeability` to `EXP-San-Acc`: receives `(n, pk_sign)`,
samples `(pk_sanit, sk_sanit) ← S.kgenSanit n`, runs `adversary` against `unforgeSanitAccHandler`,
and outputs `(pk_sanit, msg*, σ*)`. -/
def unforgeToSanitAcc (S : SanitizableSignatureScheme) (signBound : ℕ → ℕ → ℕ)
    (adversary : UnforgeAdversary) : SanitAccAdversary :=
  fun n pkSign ↦ do
    let (pkSanit, skSanit) ← ProbOracleComp.sample (S.kgenSanit n)
    let ((msgStar, σStar), _) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (unforgeSanitAccHandler S signBound n skSanit))
      (adversary n (encPairBits (pkSign, pkSanit)))).run ()
    return (pkSanit, msgStar, σStar)

private theorem isOraclePPTOn_unforgeSanitAccHandler (S : SanitizableSignatureScheme)
    {signBound : ℕ → ℕ → ℕ}
    (hsignBound : ComputableInPolyTime (fun p : ℕ × ℕ ↦ signBound p.1 p.2)
      (encPair encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encHandlerCall (encPair (encPair encUnary encBits) encPairBits)
        (encFinEnum Bool) (encFinEnum Unit))
      (encPair encBits (encFinEnum Unit))
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × ((Bool × List Bool) × Unit) ↦
        unforgeSanitAccHandler S signBound p.1.1.1 p.1.2.2 p.2.1 p.2.2) := by
  let ECaller := encPair (encPair encUnary encBits) encPairBits
  let EReq := encPair (encPair (encFinEnum Bool) encBits) (encFinEnum Unit)
  let EIn := encPair ECaller EReq
  have hc := ComputableInPolyTime.fst ECaller EReq
  have hr := ComputableInPolyTime.snd ECaller EReq
  have hn := hc.fst'.fst'
  have hskSanit := hc.snd'.snd'
  have hch := hr.fst'.fst'
  have hw := hr.fst'.snd'
  have hchBool : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × ((Bool × List Bool) × Unit) ↦
        !p.2.1.1) EIn encBool :=
    (ComputableInPolyTime.of_finite (fun b : Bool ↦ !b)).comp hch
  have hlim := hsignBound.comp (hn.prod (ComputableInPolyTime.length_bits.comp hw))
  have hq : IsOraclePPTOn (Operation := Unit) EIn encBits
      (fun p ↦ List.take (signBound p.1.1.1 p.2.1.2.length) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), p.2.1.2)) :=
    IsOraclePPTOn.query_take () hw hlim
  have hpairUnit : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × (List Bool × List Bool)) ×
        ((Bool × List Bool) × Unit)) × List Bool ↦ (r.2, ()))
      (encPair EIn encBits) (encPair encBits (encFinEnum Unit)) :=
    (ComputableInPolyTime.snd EIn encBits).prod (ComputableInPolyTime.const ())
  have hbranchSign : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits (encFinEnum Unit))
      (fun p ↦ do
        let σ ← List.take (signBound p.1.1.1 p.2.1.2.length) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), p.2.1.2)
        return (σ, ())) :=
    hq.bind_with (hpairUnit.isOraclePPTOn (Operation := Unit))
  have hdecQ := decQuadBits.computableInPolyTime.comp hw
  have hsanArg : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × ((Bool × List Bool) × Unit) ↦
        let q := decQuadBits.decode p.2.1.2
        (q.1, q.2.1, q.2.2.1, q.2.2.2, p.1.2.2)) EIn encQuintBits :=
    hdecQ.fst'.prod (hdecQ.snd'.fst'.prod (hdecQ.snd'.snd'.fst'.prod
      (hdecQ.snd'.snd'.snd'.prod hskSanit)))
  have hsanSample : IsOraclePPTOn (Operation := Unit) EIn encOptPairBits
      (fun p ↦
        let q := decQuadBits.decode p.2.1.2
        ProbOracleComp.sample (S.sanitize q.1 q.2.1 q.2.2.1 q.2.2.2 p.1.2.2)) :=
    (S.sanitize_ppt.preprocess hsanArg).isOraclePPTOn
  have hencOpt : ComputableInPolyTime encOptPairBits encOptPairBits encBits := .of_eq fun _ ↦ rfl
  have hretSan : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × (List Bool × List Bool)) ×
        ((Bool × List Bool) × Unit)) × Option (List Bool × List Bool) ↦
        (encOptPairBits r.2, ()))
      (encPair EIn encOptPairBits) (encPair encBits (encFinEnum Unit)) :=
    (hencOpt.comp (ComputableInPolyTime.snd EIn encOptPairBits)).prod
      (ComputableInPolyTime.const ())
  have hbranchSanit : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits (encFinEnum Unit))
      (fun p ↦ do
        let q := decQuadBits.decode p.2.1.2
        let res ← ProbOracleComp.sample (S.sanitize q.1 q.2.1 q.2.2.1 q.2.2.2 p.1.2.2)
        return (encOptPairBits res, ())) :=
    hsanSample.bind_with (hretSan.isOraclePPTOn (Operation := Unit))
  unfold unforgeSanitAccHandler
  exact IsOraclePPTOn.cond hchBool hbranchSign hbranchSanit

/-- `unforgeToSanitAcc` preserves uniform strict oracle PPT. -/
theorem isOraclePPT_unforgeToSanitAcc (S : SanitizableSignatureScheme)
    {signBound : ℕ → ℕ → ℕ}
    (hsignBound : ComputableInPolyTime (fun p : ℕ × ℕ ↦ signBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adversary : UnforgeAdversary} (hadversary : IsOraclePPT encPairBits adversary) :
    IsOraclePPT encTripleBits (unforgeToSanitAcc S signBound adversary) := by
  obtain ⟨cs, ds, hsanLen⟩ := S.sanitize_ppt.length_le
  obtain ⟨cd, dd, hdecLen⟩ := decQuadBits.computableInPolyTime.polyBounded_length.exists_le
  have hkg : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encPairBits
      (fun p : ℕ × List Bool ↦ ProbOracleComp.sample (S.kgenSanit p.1)) :=
    (S.kgenSanit_ppt.preprocess (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
  let ECaller := encPair (encPair encUnary encBits) encPairBits
  have hcfst := ComputableInPolyTime.fst (encPair encUnary encBits) encPairBits
  have hcsnd := ComputableInPolyTime.snd (encPair encUnary encBits) encPairBits
  have hencPair : ComputableInPolyTime encPairBits encPairBits encBits := .of_eq fun _ ↦ rfl
  have hprep : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × (List Bool × List Bool) ↦
        (c.1.1, encPairBits (c.1.2, c.2.1))) ECaller (encPair encUnary encBits) :=
    hcfst.fst'.prod (hencPair.comp (hcfst.snd'.prod hcsnd.fst'))
  let EResIn := encPair ECaller encBits
  have hrc := ComputableInPolyTime.fst ECaller encBits
  have hrw := ComputableInPolyTime.snd ECaller encBits
  let resources : ((ℕ × List Bool) × (List Bool × List Bool)) → List Bool → ℕ :=
    fun c w ↦ signBound c.1.1 w.length +
      cs * (4 * c.2.2.length + 4 * (cd * (w.length + 1) ^ dd) + 12) ^ ds + 4
  have hres : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool ↦ resources p.1 p.2)
      EResIn encUnary := by
    have h1 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool ↦
          signBound p.1.1.1 p.2.length) EResIn encUnary :=
      hsignBound.comp (hrc.fst'.fst'.prod (ComputableInPolyTime.length_bits.comp hrw))
    have h2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool ↦ p.1.2.2.length)
        EResIn encUnary :=
      ComputableInPolyTime.length_bits.comp hrc.snd'.snd'
    have h3 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool ↦ p.2.length)
        EResIn encUnary :=
      ComputableInPolyTime.length_bits.comp hrw
    dsimp only [resources]
    fun_prop
  have hrun := hadversary.run_interpret_preprocess_open
    (prepare := fun c : (ℕ × List Bool) × (List Bool × List Bool) ↦
      (c.1.1, encPairBits (c.1.2, c.2.1)))
    (handler := fun c req st ↦ unforgeSanitAccHandler S signBound c.1.1 c.2.2 req st)
    (initial := fun _ ↦ ()) (resources := resources)
    hprep (isOraclePPTOn_unforgeSanitAccHandler S hsignBound) (ComputableInPolyTime.const ())
    (fun _ _ ↦ True) (fun _ ↦ trivial) hres
    (fun c request state _ result hresult ↦ by
      cases state
      dsimp only [unforgeSanitAccHandler] at hresult
      split_ifs at hresult
      · simp only [OracleComp.mem_supportWith_bind_iff,
          OracleComp.mem_supportWith_map_iff] at hresult
        obtain ⟨σ, ⟨w₁, -, rfl⟩, hpure⟩ := hresult
        have hresEq : result = (List.take (signBound c.1.1 request.2.length) w₁, ()) := by
          simpa [OracleComp.support] using hpure
        subst hresEq
        refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
        have htake := List.length_take_le (signBound c.1.1 request.2.length) w₁
        dsimp only [resources]
        omega
      · simp only [OracleComp.mem_supportWith_bind_iff] at hresult
        obtain ⟨res, hresSupp, hpure⟩ := hresult
        have hresEq : result = (encOptPairBits res, ()) := by
          simpa [OracleComp.support] using hpure
        subst hresEq
        have hresEval : res ∈ (ProbComp.eval
            (S.sanitize (decQuadBits.decode request.2).1 (decQuadBits.decode request.2).2.1
              (decQuadBits.decode request.2).2.2.1 (decQuadBits.decode request.2).2.2.2
              c.2.2)).support := by
          simpa [OracleComp.support, ProbOracleComp.support_sample] using hresSupp
        refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
        have hd := hdecLen request.2
        rw [length_encQuadBits, encBits_apply] at hd
        set q := decQuadBits.1 request.2
        change 2 * q.1.length + 1 + (2 * q.2.1.length + 1 +
          (2 * q.2.2.1.length + 1 + q.2.2.2.length)) ≤ cd * (request.2.length + 1) ^ dd at hd
        have hlen := hsanLen (q.1, q.2.1, q.2.2.1, q.2.2.2, c.2.2) res hresEval
        rw [length_encQuintBits] at hlen
        have hpow : (2 * q.1.length + 1 + (2 * q.2.1.length + 1 +
            (2 * q.2.2.1.length + 1 + (2 * q.2.2.2.length + 1 + c.2.2.length))) + 1) ^ ds ≤
            (4 * c.2.2.length + 4 * (cd * (request.2.length + 1) ^ dd) + 12) ^ ds :=
          Nat.pow_le_pow_left (by omega) ds
        have hmul := Nat.mul_le_mul_left cs hpow
        dsimp only [resources]
        omega)
  let EOut := encPair encPairBits (encFinEnum Unit)
  have hrfst := ComputableInPolyTime.fst ECaller EOut
  have hrsnd := ComputableInPolyTime.snd ECaller EOut
  have hpost : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × (List Bool × List Bool)) × ((List Bool × List Bool) × Unit) ↦
        (r.1.2.1, r.2.1.1, r.2.1.2)) (encPair ECaller EOut) encTripleBits :=
    hrfst.snd'.fst'.prod (hrsnd.fst'.fst'.prod hrsnd.fst'.snd')
  unfold unforgeToSanitAcc
  exact (hkg.bind_with (hrun.bind_with (hpost.isOraclePPTOn (Operation := Unit)))).isOraclePPT

/-- **Marginal simulation law for `unforgeSanitAccHandler`**: running `unforgeSanitAccHandler`
against `S.signOracle skSign` reproduces the exact marginal distribution of the adversary output
and `signLog` from running against `S.unforgeOracle skSign skSanit`. -/
theorem eval_run_unforgeSanitAccHandler (S : SanitizableSignatureScheme)
    {signBound : ℕ → ℕ → ℕ} {n : ℕ} {skSign skSanit : List Bool}
    (hbound : ∀ (w sig : List Bool),
      let (msg, ad, pkSanit) := decTripleBits.decode w
      sig ∈ (ProbComp.eval (S.sign msg skSign pkSanit ad)).support →
        sig.length ≤ signBound n w.length)
    {α : Type} (program : WordOracleComp Bool α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifOracle k))
        (fun q st ↦ ProbComp.eval (S.signOracle skSign q st)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (unforgeSanitAccHandler S signBound n skSanit))
        program).run ())).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
          (S.unforgeOracle skSign skSanit))
        program).run ([], []))).map (fun r ↦ ((r.1, ()), r.2.1)) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : Bool × List Bool)
        (st : List (List Bool × List Bool × List Bool) × List (List Bool × List Bool)) ↦
      ProbComp.eval (S.unforgeOracle skSign skSanit q st))
    (oracle' := fun (q : Bool × List Bool)
        (st : Unit × List (List Bool × List Bool × List Bool)) ↦
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifOracle k))
          (fun q s ↦ ProbComp.eval (S.signOracle skSign q s)))
        ((unforgeSanitAccHandler S signBound n skSanit q).run st.1)).run st.2).map
        (fun res ↦ (res.1.1, res.1.2, res.2)))
    (represent := fun st ↦ ((), st.1))
    (step := by
      rintro ⟨b, w⟩ ⟨signLog, sanitLog⟩
      cases b
      · rw [SanitizableSignatureScheme.unforgeOracle_false]
        have hunf : (unforgeSanitAccHandler S signBound n skSanit (false, w)).run () = (do
            let σ ← List.take (signBound n w.length) <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), w)
            return (σ, ())) := rfl
        rw [hunf]
        simp only [interp_norm, SanitizableSignatureScheme.signOracle_apply,
          ProbComp.eval_bind, ProbComp.eval_pure]
        rcases hdec : decTripleBits.1 w with ⟨msg, ad, pkSanit⟩
        simp only [StateT.run, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun σ hσ ↦ ?_
        have hlen := hbound w σ
        change σ ∈ (ProbComp.eval
          (S.sign (decTripleBits.decode w).1 skSign (decTripleBits.decode w).2.2
            (decTripleBits.decode w).2.1)).support at hσ
        rw [hdec] at hlen hσ
        rw [List.take_of_length_le (hlen hσ)]
      · rw [SanitizableSignatureScheme.unforgeOracle_true,
          SanitizableSignatureScheme.sanitOracle_apply]
        have hunf : (unforgeSanitAccHandler S signBound n skSanit (true, w)).run () = (do
            let (msg, modify, σ, pkSign) := decQuadBits.decode w
            let res ← ProbOracleComp.sample (S.sanitize msg modify σ pkSign skSanit)
            return (encOptPairBits res, ())) := rfl
        rw [hunf]
        simp only [interp_norm, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun res _ ↦ ?_
        cases res with
        | none =>
          change PMF.map _ (ProbComp.eval (pure _)) = PMF.pure _
          simp
        | some p =>
          change PMF.map _ (ProbComp.eval (pure _)) = PMF.pure _
          simp)
    program ([], [])
  rw [← hsim, PMF.map_comp]
  rfl

/-! ### Reduction 2: Unforgeability to Signer Accountability -/

/-- Open oracle handler simulating `unforgeOracle` inside `EXP-Signer-Acc`: channel `false`
(`Signature`) runs `S.sign` locally using the self-generated signer secret key `skSign`, and
channel `true` (`Sanitization`) forwards to the external `Sanitization` oracle (truncating replies
to `sanitBound n |w|`). -/
def unforgeSignerAccHandler (S : SanitizableSignatureScheme) (sanitBound : ℕ → ℕ → ℕ)
    (n : ℕ) (skSign : List Bool) (request : Bool × List Bool) :
    StateT Unit (WordOracleComp Unit) (List Bool) :=
  fun _ ↦
    if !request.1 then do
      let (msg, ad, pkSanit) := decTripleBits.decode request.2
      let σ ← ProbOracleComp.sample (S.sign msg skSign pkSanit ad)
      return (σ, ())
    else do
      let out ← List.take (sanitBound n request.2.length) <$> ProbOracleComp.query ((), request.2)
      return (out, ())

/-- Reduction adversary from `EXP-Unforgeability` to `EXP-Signer-Acc`: receives `(n, pk_sanit)`,
samples `(pk_sign, sk_sign) ← S.kgenSign n`, runs `adversary` against `unforgeSignerAccHandler`,
and outputs `(pk_sign, msg*, σ*)`. -/
def unforgeToSignerAcc (S : SanitizableSignatureScheme) (sanitBound : ℕ → ℕ → ℕ)
    (adversary : UnforgeAdversary) : SignerAccAdversary :=
  fun n pkSanit ↦ do
    let (pkSign, skSign) ← ProbOracleComp.sample (S.kgenSign n)
    let ((msgStar, σStar), _) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (unforgeSignerAccHandler S sanitBound n skSign))
      (adversary n (encPairBits (pkSign, pkSanit)))).run ()
    return (pkSign, msgStar, σStar)

private theorem isOraclePPTOn_unforgeSignerAccHandler (S : SanitizableSignatureScheme)
    {sanitBound : ℕ → ℕ → ℕ}
    (hsanitBound : ComputableInPolyTime (fun p : ℕ × ℕ ↦ sanitBound p.1 p.2)
      (encPair encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encHandlerCall (encPair (encPair encUnary encBits) encPairBits)
        (encFinEnum Bool) (encFinEnum Unit))
      (encPair encBits (encFinEnum Unit))
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × ((Bool × List Bool) × Unit) ↦
        unforgeSignerAccHandler S sanitBound p.1.1.1 p.1.2.2 p.2.1 p.2.2) := by
  let ECaller := encPair (encPair encUnary encBits) encPairBits
  let EReq := encPair (encPair (encFinEnum Bool) encBits) (encFinEnum Unit)
  let EIn := encPair ECaller EReq
  have hc := ComputableInPolyTime.fst ECaller EReq
  have hr := ComputableInPolyTime.snd ECaller EReq
  have hn := hc.fst'.fst'
  have hskSign := hc.snd'.snd'
  have hch := hr.fst'.fst'
  have hw := hr.fst'.snd'
  have hchBool : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × ((Bool × List Bool) × Unit) ↦
        !p.2.1.1) EIn encBool :=
    (ComputableInPolyTime.of_finite (fun b : Bool ↦ !b)).comp hch
  have hdecT := decTripleBits.computableInPolyTime.comp hw
  have hsignArg : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × ((Bool × List Bool) × Unit) ↦
        let q := decTripleBits.decode p.2.1.2
        (q.1, p.1.2.2, q.2.2, q.2.1)) EIn encQuadBits :=
    hdecT.fst'.prod (hskSign.prod (hdecT.snd'.snd'.prod hdecT.snd'.fst'))
  have hsignSample : IsOraclePPTOn (Operation := Unit) EIn encBits
      (fun p ↦
        let q := decTripleBits.decode p.2.1.2
        ProbOracleComp.sample (S.sign q.1 p.1.2.2 q.2.2 q.2.1)) :=
    (S.sign_ppt.preprocess hsignArg).isOraclePPTOn
  have hpairUnit : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × (List Bool × List Bool)) ×
        ((Bool × List Bool) × Unit)) × List Bool ↦ (r.2, ()))
      (encPair EIn encBits) (encPair encBits (encFinEnum Unit)) :=
    (ComputableInPolyTime.snd EIn encBits).prod (ComputableInPolyTime.const ())
  have hbranchSign : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits (encFinEnum Unit))
      (fun p ↦ do
        let q := decTripleBits.decode p.2.1.2
        let σ ← ProbOracleComp.sample (S.sign q.1 p.1.2.2 q.2.2 q.2.1)
        return (σ, ())) :=
    hsignSample.bind_with (hpairUnit.isOraclePPTOn (Operation := Unit))
  have hlim := hsanitBound.comp (hn.prod (ComputableInPolyTime.length_bits.comp hw))
  have hq : IsOraclePPTOn (Operation := Unit) EIn encBits
      (fun p ↦ List.take (sanitBound p.1.1.1 p.2.1.2.length) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), p.2.1.2)) :=
    IsOraclePPTOn.query_take () hw hlim
  have hbranchSanit : IsOraclePPTOn (Operation := Unit) EIn (encPair encBits (encFinEnum Unit))
      (fun p ↦ do
        let out ← List.take (sanitBound p.1.1.1 p.2.1.2.length) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), p.2.1.2)
        return (out, ())) :=
    hq.bind_with (hpairUnit.isOraclePPTOn (Operation := Unit))
  unfold unforgeSignerAccHandler
  exact IsOraclePPTOn.cond hchBool hbranchSign hbranchSanit

/-- `unforgeToSignerAcc` preserves uniform strict oracle PPT. -/
theorem isOraclePPT_unforgeToSignerAcc (S : SanitizableSignatureScheme)
    {sanitBound : ℕ → ℕ → ℕ}
    (hsanitBound : ComputableInPolyTime (fun p : ℕ × ℕ ↦ sanitBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adversary : UnforgeAdversary} (hadversary : IsOraclePPT encPairBits adversary) :
    IsOraclePPT encTripleBits (unforgeToSignerAcc S sanitBound adversary) := by
  obtain ⟨cs, ds, hsignLen⟩ := S.sign_ppt.length_le
  obtain ⟨cd, dd, hdecLen⟩ := decTripleBits.computableInPolyTime.polyBounded_length.exists_le
  have hkg : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encPairBits
      (fun p : ℕ × List Bool ↦ ProbOracleComp.sample (S.kgenSign p.1)) :=
    (S.kgenSign_ppt.preprocess (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
  let ECaller := encPair (encPair encUnary encBits) encPairBits
  have hcfst := ComputableInPolyTime.fst (encPair encUnary encBits) encPairBits
  have hcsnd := ComputableInPolyTime.snd (encPair encUnary encBits) encPairBits
  have hencPair : ComputableInPolyTime encPairBits encPairBits encBits := .of_eq fun _ ↦ rfl
  have hprep : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × (List Bool × List Bool) ↦
        (c.1.1, encPairBits (c.2.1, c.1.2))) ECaller (encPair encUnary encBits) :=
    hcfst.fst'.prod (hencPair.comp (hcsnd.fst'.prod hcfst.snd'))
  let EResIn := encPair ECaller encBits
  have hrc := ComputableInPolyTime.fst ECaller encBits
  have hrw := ComputableInPolyTime.snd ECaller encBits
  let resources : ((ℕ × List Bool) × (List Bool × List Bool)) → List Bool → ℕ :=
    fun c w ↦ sanitBound c.1.1 w.length +
      cs * (4 * c.2.2.length + 4 * (cd * (w.length + 1) ^ dd) + 12) ^ ds + 4
  have hres : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool ↦ resources p.1 p.2)
      EResIn encUnary := by
    have h1 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool ↦
          sanitBound p.1.1.1 p.2.length) EResIn encUnary :=
      hsanitBound.comp (hrc.fst'.fst'.prod (ComputableInPolyTime.length_bits.comp hrw))
    have h2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool ↦ p.1.2.2.length)
        EResIn encUnary :=
      ComputableInPolyTime.length_bits.comp hrc.snd'.snd'
    have h3 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool ↦ p.2.length)
        EResIn encUnary :=
      ComputableInPolyTime.length_bits.comp hrw
    dsimp only [resources]
    fun_prop
  have hrun := hadversary.run_interpret_preprocess_open
    (prepare := fun c : (ℕ × List Bool) × (List Bool × List Bool) ↦
      (c.1.1, encPairBits (c.2.1, c.1.2)))
    (handler := fun c req st ↦ unforgeSignerAccHandler S sanitBound c.1.1 c.2.2 req st)
    (initial := fun _ ↦ ()) (resources := resources)
    hprep (isOraclePPTOn_unforgeSignerAccHandler S hsanitBound) (ComputableInPolyTime.const ())
    (fun _ _ ↦ True) (fun _ ↦ trivial) hres
    (fun c request state _ result hresult ↦ by
      cases state
      dsimp only [unforgeSignerAccHandler] at hresult
      split_ifs at hresult
      · simp only [OracleComp.mem_supportWith_bind_iff] at hresult
        obtain ⟨σ, hσSupp, hpure⟩ := hresult
        have hresEq : result = (σ, ()) := by
          simpa [OracleComp.support] using hpure
        subst hresEq
        have hσEval : σ ∈ (ProbComp.eval
            (S.sign (decTripleBits.decode request.2).1 c.2.2
              (decTripleBits.decode request.2).2.2
              (decTripleBits.decode request.2).2.1)).support := by
          simpa [OracleComp.support, ProbOracleComp.support_sample] using hσSupp
        refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
        have hd := hdecLen request.2
        rw [length_encTripleBits, encBits_apply] at hd
        set q := decTripleBits.1 request.2
        change 2 * q.1.length + 1 + (2 * q.2.1.length + 1 + q.2.2.length) ≤
          cd * (request.2.length + 1) ^ dd at hd
        have hlen := hsignLen (q.1, c.2.2, q.2.2, q.2.1) σ hσEval
        rw [length_encQuadBits, encBits_apply] at hlen
        have hpow : (2 * q.1.length + 1 + (2 * c.2.2.length + 1 +
            (2 * q.2.2.length + 1 + q.2.1.length)) + 1) ^ ds ≤
            (4 * c.2.2.length + 4 * (cd * (request.2.length + 1) ^ dd) + 12) ^ ds :=
          Nat.pow_le_pow_left (by omega) ds
        have hmul := Nat.mul_le_mul_left cs hpow
        dsimp only [resources]
        omega
      · simp only [OracleComp.mem_supportWith_bind_iff,
          OracleComp.mem_supportWith_map_iff] at hresult
        obtain ⟨out, ⟨w₁, -, rfl⟩, hpure⟩ := hresult
        have hresEq : result = (List.take (sanitBound c.1.1 request.2.length) w₁, ()) := by
          simpa [OracleComp.support] using hpure
        subst hresEq
        refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
        have htake := List.length_take_le (sanitBound c.1.1 request.2.length) w₁
        dsimp only [resources]
        omega)
  let EOut := encPair encPairBits (encFinEnum Unit)
  have hrfst := ComputableInPolyTime.fst ECaller EOut
  have hrsnd := ComputableInPolyTime.snd ECaller EOut
  have hpost : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × (List Bool × List Bool)) × ((List Bool × List Bool) × Unit) ↦
        (r.1.2.1, r.2.1.1, r.2.1.2)) (encPair ECaller EOut) encTripleBits :=
    hrfst.snd'.fst'.prod (hrsnd.fst'.fst'.prod hrsnd.fst'.snd')
  unfold unforgeToSignerAcc
  exact (hkg.bind_with (hrun.bind_with (hpost.isOraclePPTOn (Operation := Unit)))).isOraclePPT

/-- **Marginal simulation law for `unforgeSignerAccHandler`**: running `unforgeSignerAccHandler`
against `S.sanitOracle skSanit` reproduces the exact marginal distribution of the adversary output
and `sanitLog` from running against `S.unforgeOracle skSign skSanit`. -/
theorem eval_run_unforgeSignerAccHandler (S : SanitizableSignatureScheme)
    {sanitBound : ℕ → ℕ → ℕ} {n : ℕ} {skSign skSanit : List Bool}
    (hbound : ∀ (w : List Bool) (res : Option (List Bool × List Bool)),
      let (msg, modify, σ, pkSign) := decQuadBits.decode w
      res ∈ (ProbComp.eval (S.sanitize msg modify σ pkSign skSanit)).support →
        (encOptPairBits res).length ≤ sanitBound n w.length)
    {α : Type} (program : WordOracleComp Bool α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifOracle k))
        (fun q st ↦ ProbComp.eval (S.sanitOracle skSanit q st)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (unforgeSignerAccHandler S sanitBound n skSign))
        program).run ())).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
          (S.unforgeOracle skSign skSanit))
        program).run ([], []))).map (fun r ↦ ((r.1, ()), r.2.2)) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : Bool × List Bool)
        (st : List (List Bool × List Bool × List Bool) × List (List Bool × List Bool)) ↦
      ProbComp.eval (S.unforgeOracle skSign skSanit q st))
    (oracle' := fun (q : Bool × List Bool)
        (st : Unit × List (List Bool × List Bool)) ↦
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifOracle k))
          (fun q s ↦ ProbComp.eval (S.sanitOracle skSanit q s)))
        ((unforgeSignerAccHandler S sanitBound n skSign q).run st.1)).run st.2).map
        (fun res ↦ (res.1.1, res.1.2, res.2)))
    (represent := fun st ↦ ((), st.2))
    (step := by
      rintro ⟨b, w⟩ ⟨signLog, sanitLog⟩
      cases b
      · rw [SanitizableSignatureScheme.unforgeOracle_false,
          SanitizableSignatureScheme.signOracle_apply]
        have hunf : (unforgeSignerAccHandler S sanitBound n skSign (false, w)).run () = (do
            let (msg, ad, pkSanit) := decTripleBits.decode w
            let σ ← ProbOracleComp.sample (S.sign msg skSign pkSanit ad)
            return (σ, ())) := rfl
        rw [hunf]
        simp only [interp_norm, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
      · rw [SanitizableSignatureScheme.unforgeOracle_true]
        have hunf : (unforgeSignerAccHandler S sanitBound n skSign (true, w)).run () = (do
            let out ← List.take (sanitBound n w.length) <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), w)
            return (out, ())) := rfl
        rw [hunf]
        simp only [interp_norm, SanitizableSignatureScheme.sanitOracle_apply,
          ProbComp.eval_bind, ProbComp.eval_pure]
        rcases hdec : decQuadBits.1 w with ⟨msg, modify, σ, pkSign⟩
        simp only [StateT.run, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun res hres ↦ ?_
        have hlen := hbound w res
        change res ∈ (ProbComp.eval
          (S.sanitize (decQuadBits.decode w).1 (decQuadBits.decode w).2.1
            (decQuadBits.decode w).2.2.1 (decQuadBits.decode w).2.2.2 skSanit)).support at hres
        rw [hdec] at hlen hres
        cases res with
        | none =>
          change PMF.map _ (ProbComp.eval (pure _)) = _
          simp only [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
          rw [List.take_of_length_le (hlen hres)]
        | some p =>
          change PMF.map _ (ProbComp.eval (pure _)) = _
          simp only [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
          rw [List.take_of_length_le (hlen hres)])
    program ([], [])
  rw [← hsim, PMF.map_comp]
  rfl

/-! ### Combining the Two Reductions (Brzuska et al. 2009) & Theorem 5 -/

private theorem pmf_bind_apply_le_add {α β : Type} (p : PMF α) (f g h : α → PMF β) (b : β)
    (hle : ∀ a ∈ p.support, f a b ≤ g a b + h a b) :
    (p.bind f) b ≤ (p.bind g) b + (p.bind h) b := by
  simp only [PMF.bind_apply, ← tsum_add, ← mul_add]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : p a = 0
  · simp [ha]
  · gcongr
    exact hle a ((PMF.mem_support_iff p a).mpr ha)

/-- **Pointwise reduction inequality for Brzuska et al. (2009)**: for any sanitizable signature
scheme `S` and any unforgeability adversary, the unforgeability success probability at security
parameter `n` is bounded by the sum of the sanitizer-accountability success probability of
`unforgeToSanitAcc` and the signer-accountability success probability of `unforgeToSignerAcc`. -/
theorem succProbability_unforgeabilityGame_le (S : SanitizableSignatureScheme)
    {signBound sanitBound : ℕ → ℕ → ℕ} (n : ℕ)
    (hsignBound : ∀ keys ∈ (ProbComp.eval (S.kgenSign n)).support,
      ∀ (w sig : List Bool),
        let (msg, ad, pkSanit) := decTripleBits.decode w
        sig ∈ (ProbComp.eval (S.sign msg keys.2 pkSanit ad)).support →
          sig.length ≤ signBound n w.length)
    (hsanitBound : ∀ keys ∈ (ProbComp.eval (S.kgenSanit n)).support,
      ∀ (w : List Bool) (res : Option (List Bool × List Bool)),
        let (msg, modify, σ, pkSign) := decQuadBits.decode w
        res ∈ (ProbComp.eval (S.sanitize msg modify σ pkSign keys.2)).support →
          (encOptPairBits res).length ≤ sanitBound n w.length)
    (adversary : UnforgeAdversary) :
    Game.succProbability (ProbComp.eval (S.unforgeabilityGame adversary n)) ≤
      Game.succProbability
          (ProbComp.eval (S.sanitizerAccGame (unforgeToSanitAcc S signBound adversary) n)) +
        Game.succProbability
          (ProbComp.eval (S.signerAccGame (unforgeToSignerAcc S sanitBound adversary) n)) := by
  have hENN :
      (ProbComp.eval (S.unforgeabilityGame adversary n)) true ≤
        (ProbComp.eval (S.sanitizerAccGame (unforgeToSanitAcc S signBound adversary) n)) true +
          (ProbComp.eval (S.signerAccGame (unforgeToSignerAcc S sanitBound adversary) n)) true := by
    let pSign := ProbComp.eval (S.kgenSign n)
    let pSanit := ProbComp.eval (S.kgenSanit n)
    let runBody := fun (pkSign skSign pkSanit skSanit : List Bool) ↦
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
          (S.unforgeOracle skSign skSanit))
        (adversary n (encPairBits (pkSign, pkSanit)))).run ([], []))
    have hL :
        (ProbComp.eval (S.unforgeabilityGame adversary n)) true =
          (pSign.bind fun ⟨pkSign, skSign⟩ ↦ pSanit.bind fun ⟨pkSanit, skSanit⟩ ↦
            (runBody pkSign skSign pkSanit skSanit).bind fun ⟨⟨msgStar, σStar⟩, signLog, sanitLog⟩ ↦
              PMF.pure (S.verify msgStar σStar pkSign pkSanit &&
                decide (∀ q ∈ signLog, (pkSanit, msgStar) ≠ (q.2.2, q.1)) &&
                decide (∀ q ∈ sanitLog, (pkSign, msgStar) ≠ q))) true := by
      rw [SanitizableSignatureScheme.unforgeabilityGame_eq]
      simp only [pSign, pSanit, runBody, ProbComp.eval_bind, ProbComp.eval_pure]
    have hR1 :
        (ProbComp.eval (S.sanitizerAccGame (unforgeToSanitAcc S signBound adversary) n)) true =
          (pSign.bind fun ⟨pkSign, skSign⟩ ↦ pSanit.bind fun ⟨pkSanit, skSanit⟩ ↦
            (runBody pkSign skSign pkSanit skSanit).bind fun ⟨⟨msgStar, σStar⟩, signLog, _⟩ ↦
              PMF.pure (S.verify msgStar σStar pkSign pkSanit &&
                (S.judge msgStar σStar pkSign pkSanit == Origin.sig) &&
                decide (∀ q ∈ signLog, (pkSanit, msgStar) ≠ (q.2.2, q.1)))) true := by
      rw [SanitizableSignatureScheme.sanitizerAccGame_eq]
      simp only [pSign, pSanit, runBody, unforgeToSanitAcc, OracleComp.interpret_bind,
        ProbOracleComp.interpret_sample, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_pure, OracleComp.run_interpret_lift,
        ProbComp.interpret_unifFin, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.bind_bind, PMF.bind_map]
      congr 1
      refine PMF.bind_congr_on_support _ _ _ fun ⟨pkSign, skSign⟩ hSign ↦ ?_
      refine PMF.bind_congr_on_support _ _ _ fun ⟨pkSanit, skSanit⟩ _ ↦ ?_
      dsimp only [Function.comp_def]
      have hsim := eval_run_unforgeSanitAccHandler S (hsignBound (pkSign, skSign) hSign)
        (skSanit := skSanit) (adversary n (encPairBits (pkSign, pkSanit)))
      have heval :
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
              (S.signOracle skSign))
            ((OracleComp.interpret
              (OracleComp.sumHandler
                (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                (unforgeSanitAccHandler S signBound n skSanit))
              (adversary n (encPairBits (pkSign, pkSanit)))).run ())).run [])) =
          (runBody pkSign skSign pkSanit skSanit).map (fun r ↦ ((r.1, ()), r.2.1)) := by
        rw [ProbOracleComp.eval_run_interpret]
        exact hsim
      rw [PMF.bind_bind, heval, PMF.bind_map]
      simp only [Function.comp_def, PMF.pure_bind]
      rfl
    have hR2 :
        (ProbComp.eval (S.signerAccGame (unforgeToSignerAcc S sanitBound adversary) n)) true =
          (pSign.bind fun ⟨pkSign, skSign⟩ ↦ pSanit.bind fun ⟨pkSanit, skSanit⟩ ↦
            (runBody pkSign skSign pkSanit skSanit).bind fun ⟨⟨msgStar, σStar⟩, _, sanitLog⟩ ↦
              PMF.pure (S.verify msgStar σStar pkSign pkSanit &&
                (S.judge msgStar σStar pkSign pkSanit == Origin.san) &&
                decide (∀ q ∈ sanitLog, (pkSign, msgStar) ≠ q))) true := by
      rw [SanitizableSignatureScheme.signerAccGame_eq]
      simp only [pSign, pSanit, runBody, unforgeToSignerAcc, OracleComp.interpret_bind,
        ProbOracleComp.interpret_sample, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_pure, OracleComp.run_interpret_lift,
        ProbComp.interpret_unifFin, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.bind_bind, PMF.bind_map]
      congr 1
      rw [PMF.bind_comm pSign pSanit]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨pkSanit, skSanit⟩ hSanit ↦ ?_
      refine PMF.bind_congr_on_support _ _ _ fun ⟨pkSign, skSign⟩ _ ↦ ?_
      dsimp only [Function.comp_def]
      have hsim := eval_run_unforgeSignerAccHandler S (hsanitBound (pkSanit, skSanit) hSanit)
        (skSign := skSign) (adversary n (encPairBits (pkSign, pkSanit)))
      have heval :
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
              (S.sanitOracle skSanit))
            ((OracleComp.interpret
              (OracleComp.sumHandler
                (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                (unforgeSignerAccHandler S sanitBound n skSign))
              (adversary n (encPairBits (pkSign, pkSanit)))).run ())).run [])) =
          (runBody pkSign skSign pkSanit skSanit).map (fun r ↦ ((r.1, ()), r.2.2)) := by
        rw [ProbOracleComp.eval_run_interpret]
        exact hsim
      rw [PMF.bind_bind, heval, PMF.bind_map]
      simp only [Function.comp_def, PMF.pure_bind]
      rfl
    rw [hL, hR1, hR2]
    refine pmf_bind_apply_le_add pSign _ _ _ true fun ⟨pkSign, skSign⟩ _ ↦ ?_
    refine pmf_bind_apply_le_add pSanit _ _ _ true fun ⟨pkSanit, skSanit⟩ _ ↦ ?_
    refine pmf_bind_apply_le_add (runBody pkSign skSign pkSanit skSanit) _ _ _ true
      fun ⟨⟨msgStar, σStar⟩, signLog, sanitLog⟩ _ ↦ ?_
    dsimp only
    generalize S.verify msgStar σStar pkSign pkSanit = v
    generalize decide (∀ q ∈ signLog, (pkSanit, msgStar) ≠ (q.2.2, q.1)) = b1
    generalize decide (∀ q ∈ sanitLog, (pkSign, msgStar) ≠ q) = b2
    generalize S.judge msgStar σStar pkSign pkSanit = j
    cases v <;> cases b1 <;> cases b2 <;> cases j <;> simp [PMF.pure_apply]
  have h1ne : (ProbComp.eval
      (S.sanitizerAccGame (unforgeToSanitAcc S signBound adversary) n)) true ≠ ⊤ :=
    PMF.apply_ne_top _ _
  have h2ne : (ProbComp.eval
      (S.signerAccGame (unforgeToSignerAcc S sanitBound adversary) n)) true ≠ ⊤ :=
    PMF.apply_ne_top _ _
  simpa only [Game.succProbability, ENNReal.toNNReal_add h1ne h2ne] using
    ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨h1ne, h2ne⟩) hENN

/-- **Brzuska et al. (2009) accountability implies unforgeability (`main.tex:442`)**: every
sanitizable signature scheme that satisfies both signer accountability and sanitizer accountability
is unforgeable. -/
theorem SanitizableSignatureScheme.unforgeable_of_accountable (S : SanitizableSignatureScheme)
    (hSigner : S.SignerAccountable) (hSanit : S.SanitizerAccountable) :
    S.Unforgeable := by
  rw [SanitizableSignatureScheme.unforgeable_iff]
  rw [SanitizableSignatureScheme.signerAccountable_iff] at hSigner
  rw [SanitizableSignatureScheme.sanitizerAccountable_iff] at hSanit
  obtain ⟨signBound, hsignBoundPoly, hsignBound⟩ := S.exists_sign_length_bound
  obtain ⟨sanitBound, hsanitBoundPoly, hsanitBound⟩ := S.exists_sanitize_length_bound
  refine Game.Indistinguishable.of_negligible_succProbability fun adversary ha ↦ ?_
  have h1 := hSanit.negligible_succProbability (unforgeToSanitAcc S signBound adversary)
    (isOraclePPT_unforgeToSanitAcc S hsignBoundPoly ha)
  have h2 := hSigner.negligible_succProbability (unforgeToSignerAcc S sanitBound adversary)
    (isOraclePPT_unforgeToSignerAcc S hsanitBoundPoly ha)
  exact negligible_of_le (h1.add_fun h2) fun n ↦
    succProbability_unforgeabilityGame_le S n
      (fun keys hkeys w sig hsig ↦ hsignBound n keys hkeys w sig hsig)
      (fun keys hkeys w res hres ↦ hsanitBound n keys hkeys w res hres)
      adversary

/-- **Theorem 5 (`main.tex:437-443`)** (two-scheme form): `mulSANPair S_sign S_sanit A` is
unforgeable whenever both `S_sign` and `S_sanit` are `EUFCMA`-secure. -/
theorem theorem_5_mulSANPair_unforgeable (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (hSign : S_sign.EUFCMA) (hSanit : S_sanit.EUFCMA) :
    (mulSANPair S_sign S_sanit A).Unforgeable :=
  SanitizableSignatureScheme.unforgeable_of_accountable (mulSANPair S_sign S_sanit A)
    (theorem_4_mulSANPair_signerAccountable S_sign S_sanit A hSanit)
    (theorem_3_mulSANPair_sanitizerAccountable S_sign S_sanit A hSign)

/-- **Theorem 5 (`main.tex:437-443`)**: the proposed sanitizable signature scheme `Mul-SAN`
provides unforgeability under the assumption that the underlying MQ-based signature scheme is
unforgeable (`S.EUFCMA`). -/
theorem theorem_5_mulSAN_unforgeable (S : WordSignatureScheme) (A : AdmSystem)
    (hS : S.EUFCMA) :
    (mulSAN S A).Unforgeable :=
  SanitizableSignatureScheme.unforgeable_of_accountable (mulSAN S A)
    (theorem_4_mulSAN_signerAccountable S A hS)
    (theorem_3_mulSAN_sanitizerAccountable S A hS)

end Papers.arxiv_2312_16322

end
