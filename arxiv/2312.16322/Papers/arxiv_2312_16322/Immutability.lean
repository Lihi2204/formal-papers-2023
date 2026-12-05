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

public import Papers.arxiv_2312_16322.MulSAN
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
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
# Immutability of `Mul-SAN` (Theorem 1)

This module proves **Theorem 1 (`main.tex:359-388`)** of `arXiv:2312.16322`: if the underlying
signature scheme `S_sign` is `EUFCMA`-secure, then `Mul-SAN` is immutable.

It also exports the shared `Mul-SAN.Signature` oracle simulator (`mulSANSignSimHandler`), its
strict oracle-PPT certificate (`isOraclePPTOn_run_mulSANSignSimHandler`), and its exact stateful
simulation law (`eval_run_mulSANSignSimHandler`), which are reused directly in `Accountability.lean`
for Theorem 3 (Sanitizer Accountability).

## Main definitions

* `Papers.arxiv_2312_16322.mulSANSignSimHandler`: stateless open oracle handler simulating
  `Mul-SAN.Signature` using two queries (`0 || msg_fix || AD || pk_sanit` and
  `1 || msg || pk_sanit || pk_sign`) to an underlying `WordSignatureScheme` signing oracle.
* `Papers.arxiv_2312_16322.signLogToBaseQueries`: maps the `Mul-SAN.Signature` query log to the
  exact list of underlying base signing-oracle queries.
* `Papers.arxiv_2312_16322.immutabilityForger`: the reduction adversary `B` of Theorem 1
  (`main.tex:366-370`).

## Main results

* `Papers.arxiv_2312_16322.isOraclePPTOn_run_mulSANSignSimHandler`
* `Papers.arxiv_2312_16322.eval_run_mulSANSignSimHandler`
* `Papers.arxiv_2312_16322.succProbability_immutabilityGame_le`
* `Papers.arxiv_2312_16322.theorem_1_mulSANPair_immutable`
* `Papers.arxiv_2312_16322.theorem_1_mulSAN_immutable`
-/

public section

namespace Papers.arxiv_2312_16322

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM SanitizableSignatureScheme
open scoped NNReal

/-! ### Shared `Mul-SAN.Signature` Oracle Simulator (`main.tex:367, 406`) -/

/-- Open oracle handler simulating `Mul-SAN.Signature(·, sk_sign, ·, ·)` given oracle access to
the underlying signature scheme's signing oracle. On encoded query `(msg, ad, pk_sanit)`, it
queries `0 || FIXED_AD(msg) || AD || pk_sanit` for `σ₁` and `1 || msg || pk_sanit || pk_sign` for
`σ₂` (truncating each reply to the polynomial length bound `bound n |m|`), returning
`encTripleBits (σ₁, σ₂, ad)`. -/
def mulSANSignSimHandler (A : AdmSystem) (bound : ℕ → ℕ → ℕ) (n : ℕ) (pkSign : List Bool)
    (request : Unit × List Bool) : StateT Unit (WordOracleComp Unit) (List Bool) :=
  fun _ ↦ do
    let (msg, ad, pkSanit) := decTripleBits.decode request.2
    let m₀ := encFixedMsg (A.fixed ad msg) ad pkSanit
    let m₁ := encFullMsg msg pkSanit pkSign
    let σ₁ ← List.take (bound n m₀.length) <$> ProbOracleComp.query ((), m₀)
    let σ₂ ← List.take (bound n m₁.length) <$> ProbOracleComp.query ((), m₁)
    return (encTripleBits (σ₁, σ₂, ad), ())

/-- Map a `Mul-SAN.Signature` query log (newest-first triples `(msg, ad, pk_sanit)`) to the exact
newest-first list of base messages queried by `mulSANSignSimHandler`. -/
def signLogToBaseQueries (A : AdmSystem) (pkSign : List Bool)
    (log : List (List Bool × List Bool × List Bool)) : List (List Bool) :=
  log.flatMap fun q ↦
    [encFullMsg q.1 q.2.2 pkSign, encFixedMsg (A.fixed q.2.1 q.1) q.2.1 q.2.2]

/-- Membership characterization for `signLogToBaseQueries`. -/
theorem mem_signLogToBaseQueries (A : AdmSystem) (pkSign : List Bool)
    (log : List (List Bool × List Bool × List Bool)) (m : List Bool) :
    m ∈ signLogToBaseQueries A pkSign log ↔
      ∃ q ∈ log, m = encFullMsg q.1 q.2.2 pkSign ∨
        m = encFixedMsg (A.fixed q.2.1 q.1) q.2.1 q.2.2 := by
  simp only [signLogToBaseQueries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

private theorem isOraclePPTOn_mulSANSignSimHandler (A : AdmSystem) {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encHandlerCall (encPair encUnary encBits) (encFinEnum Unit) (encFinEnum Unit))
      (encPair encBits (encFinEnum Unit))
      (fun p : (ℕ × List Bool) × ((Unit × List Bool) × Unit) ↦
        mulSANSignSimHandler A bound p.1.1 p.1.2 p.2.1 p.2.2) := by
  let ECaller := encPair encUnary encBits
  let EReq := encPair (encPair (encFinEnum Unit) encBits) (encFinEnum Unit)
  let EIn := encPair ECaller EReq
  have hc := ComputableInPolyTime.fst ECaller EReq
  have hr := ComputableInPolyTime.snd ECaller EReq
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × ((Unit × List Bool) × Unit) ↦ p.1.1)
      EIn encUnary := hc.fst'
  have hpkSign : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ((Unit × List Bool) × Unit) ↦ p.1.2) EIn encBits := hc.snd'
  have hdec := decTripleBits.computableInPolyTime.comp hr.fst'.snd'
  have hmsg := hdec.fst'
  have had := hdec.snd'.fst'
  have hpkSanit := hdec.snd'.snd'
  have hfix := A.fixed_polyTime.comp (had.prod hmsg)
  have hm₀ := computableInPolyTime_encFixedMsg.comp (hfix.prod (had.prod hpkSanit))
  have hm₁ := computableInPolyTime_encFullMsg.comp (hmsg.prod (hpkSanit.prod hpkSign))
  have hlim₀ := hbound.comp (hn.prod (ComputableInPolyTime.length_bits.comp hm₀))
  have hlim₁ := hbound.comp (hn.prod (ComputableInPolyTime.length_bits.comp hm₁))
  have hq₀ : IsOraclePPTOn (Operation := Unit) EIn encBits
      (fun p ↦ List.take (bound p.1.1
        (encFixedMsg (A.fixed (decTripleBits.decode p.2.1.2).2.1
          (decTripleBits.decode p.2.1.2).1)
          (decTripleBits.decode p.2.1.2).2.1
          (decTripleBits.decode p.2.1.2).2.2).length) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool)
          ((), encFixedMsg (A.fixed (decTripleBits.decode p.2.1.2).2.1
            (decTripleBits.decode p.2.1.2).1)
            (decTripleBits.decode p.2.1.2).2.1
            (decTripleBits.decode p.2.1.2).2.2)) :=
    IsOraclePPTOn.query_take () hm₀ hlim₀
  have hq₁ : IsOraclePPTOn (Operation := Unit) (encPair EIn encBits) encBits
      (fun r ↦ List.take (bound r.1.1.1
        (encFullMsg (decTripleBits.decode r.1.2.1.2).1
          (decTripleBits.decode r.1.2.1.2).2.2 r.1.1.2).length) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool)
          ((), encFullMsg (decTripleBits.decode r.1.2.1.2).1
            (decTripleBits.decode r.1.2.1.2).2.2 r.1.1.2)) :=
    IsOraclePPTOn.query_take ()
      (hm₁.comp (ComputableInPolyTime.fst EIn encBits))
      (hlim₁.comp (ComputableInPolyTime.fst EIn encBits))
  let E2 := encPair (encPair EIn encBits) encBits
  have h1 := ComputableInPolyTime.fst (encPair EIn encBits) encBits
  have hσ₂ := ComputableInPolyTime.snd (encPair EIn encBits) encBits
  have henc3 : ComputableInPolyTime encTripleBits encTripleBits encBits := .of_eq fun _ ↦ rfl
  have hret : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × ((Unit × List Bool) × Unit)) × List Bool) × List Bool ↦
        (encTripleBits (r.1.2, r.2, (decTripleBits.decode r.1.1.2.1.2).2.1), ()))
      E2 (encPair encBits (encFinEnum Unit)) :=
    (henc3.comp (h1.snd'.prod (hσ₂.prod (had.comp h1.fst')))).prod (ComputableInPolyTime.const ())
  unfold mulSANSignSimHandler
  exact hq₀.bind_with (hq₁.bind_with (hret.isOraclePPTOn (Operation := Unit)))

/-- Running any oracle-PPT `Signature`-oracle adversary against `mulSANSignSimHandler` is
uniformly strict oracle PPT. -/
theorem isOraclePPTOn_run_mulSANSignSimHandler (A : AdmSystem) {bound : ℕ → ℕ → ℕ}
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
            (mulSANSignSimHandler A bound caller.1 caller.2))
          (adversary caller.1 caller.2)).run ()) := by
  let ECaller := encPair encUnary encBits
  let EResIn := encPair ECaller encBits
  have hc := ComputableInPolyTime.fst ECaller encBits
  have hw := ComputableInPolyTime.snd ECaller encBits
  have hdec := decTripleBits.computableInPolyTime.comp hw
  have hmsg := hdec.fst'
  have had := hdec.snd'.fst'
  have hpkSanit := hdec.snd'.snd'
  have hfix := A.fixed_polyTime.comp (had.prod hmsg)
  have hm₀ := computableInPolyTime_encFixedMsg.comp (hfix.prod (had.prod hpkSanit))
  have hm₁ := computableInPolyTime_encFullMsg.comp (hmsg.prod (hpkSanit.prod hc.snd'))
  have hlim₀ := hbound.comp (hc.fst'.prod (ComputableInPolyTime.length_bits.comp hm₀))
  have hlim₁ := hbound.comp (hc.fst'.prod (ComputableInPolyTime.length_bits.comp hm₁))
  let resources : (ℕ × List Bool) → List Bool → ℕ := fun caller w ↦
    let (msg, ad, pkSanit) := decTripleBits.decode w
    let m₀ := encFixedMsg (A.fixed ad msg) ad pkSanit
    let m₁ := encFullMsg msg pkSanit caller.2
    2 * bound caller.1 m₀.length + 2 * bound caller.1 m₁.length + ad.length + 8
  have hres : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ resources p.1 p.2)
      EResIn encUnary := by
    have h1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool ↦
          bound p.1.1 (encFixedMsg (A.fixed (decTripleBits.decode p.2).2.1
            (decTripleBits.decode p.2).1)
            (decTripleBits.decode p.2).2.1
            (decTripleBits.decode p.2).2.2).length) EResIn encUnary := hlim₀
    have h2 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool ↦
          bound p.1.1 (encFullMsg (decTripleBits.decode p.2).1
            (decTripleBits.decode p.2).2.2 p.1.2).length) EResIn encUnary := hlim₁
    have h3 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool ↦ (decTripleBits.decode p.2).2.1.length)
        EResIn encUnary :=
      ComputableInPolyTime.length_bits.comp had
    dsimp only [resources]
    fun_prop
  exact hadversary.run_interpret_preprocess_open
    (prepare := id) (initial := fun _ ↦ ()) (resources := resources)
    ComputableInPolyTime.id'
    (isOraclePPTOn_mulSANSignSimHandler A hbound)
    (ComputableInPolyTime.const ())
    (fun _ _ ↦ True) (fun _ ↦ trivial) hres
    (fun caller request state _ result hresult ↦ by
      cases state
      dsimp only [mulSANSignSimHandler] at hresult
      simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.mem_supportWith_map_iff] at hresult
      obtain ⟨σ₁, ⟨w₁, -, rfl⟩, σ₂, ⟨w₂, -, rfl⟩, hpure⟩ := hresult
      have hresEq : result = (encTripleBits
          (List.take (bound caller.1 (encFixedMsg
              (A.fixed (decTripleBits.1 request.2).2.1 (decTripleBits.1 request.2).1)
              (decTripleBits.1 request.2).2.1 (decTripleBits.1 request.2).2.2).length) w₁,
            List.take (bound caller.1 (encFullMsg
              (decTripleBits.1 request.2).1 (decTripleBits.1 request.2).2.2 caller.2).length) w₂,
            (decTripleBits.1 request.2).2.1), ()) := by
        simpa [OracleComp.support] using hpure
      subst hresEq
      refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
      dsimp only [resources]
      rw [length_encTripleBits]
      let a := bound caller.1 (encFixedMsg
        (A.fixed (decTripleBits.decode request.2).2.1 (decTripleBits.decode request.2).1)
        (decTripleBits.decode request.2).2.1 (decTripleBits.decode request.2).2.2).length
      let c := bound caller.1 (encFullMsg
        (decTripleBits.decode request.2).1 (decTripleBits.decode request.2).2.2 caller.2).length
      let e := (decTripleBits.decode request.2).2.1.length
      have h1 : (List.take a w₁).length ≤ a := List.length_take_le a w₁
      have h2 : (List.take c w₂).length ≤ c := List.length_take_le c w₂
      change 2 * (List.take a w₁).length + 1 + (2 * (List.take c w₂).length + 1 + e) ≤
        2 * a + 2 * c + e + 8
      omega)

/-- **Exact simulation law for `mulSANSignSimHandler`**: when `bound n |m|` bounds every
`S_sign`-signature length under `skSign`, interpreting `mulSANSignSimHandler` against
`S_sign.signingOracle skSign` has the exact same joint output and mapped query-log distribution as
running against `(mulSANPair S_sign S_sanit A).signOracle (encPairBits (pkSign, skSign))`. -/
theorem eval_run_mulSANSignSimHandler
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    {bound : ℕ → ℕ → ℕ} {n : ℕ} {pkSign skSign : List Bool}
    (hbound : ∀ msg : List Bool, ∀ sig ∈ (ProbComp.eval (S_sign.sign skSign msg)).support,
      sig.length ≤ bound n msg.length)
    {α : Type} (program : WordOracleComp Unit α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifOracle k))
        (fun q state ↦ ProbComp.eval (S_sign.signingOracle skSign q state)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mulSANSignSimHandler A bound n pkSign))
        program).run ())).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifFin k))
          ((mulSANPair S_sign S_sanit A).signOracle (encPairBits (pkSign, skSign))))
        program).run [])).map (fun r ↦ ((r.1, ()), signLogToBaseQueries A pkSign r.2)) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : Unit × List Bool) (log : List (List Bool × List Bool × List Bool)) ↦
      ProbComp.eval
        ((mulSANPair S_sign S_sanit A).signOracle (encPairBits (pkSign, skSign)) q log))
    (oracle' := fun (q : Unit × List Bool) (state : Unit × List (List Bool)) ↦
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k ↦ StateT.lift (ProbComp.unifOracle k))
          (fun q st ↦ ProbComp.eval (S_sign.signingOracle skSign q st)))
        ((mulSANSignSimHandler A bound n pkSign q).run state.1)).run state.2).map
        (fun res ↦ (res.1.1, res.1.2, res.2)))
    (represent := fun log ↦ ((), signLogToBaseQueries A pkSign log))
    (step := by
      rintro ⟨⟨⟩, w⟩ log
      rcases hdec : decTripleBits.decode w with ⟨msg, ad, pkSanit⟩
      set m₀ := encFixedMsg (A.fixed ad msg) ad pkSanit
      set m₁ := encFullMsg msg pkSanit pkSign
      dsimp only [StateT.run, mulSANSignSimHandler]
      rw [SanitizableSignatureScheme.signOracle_apply]
      simp only [hdec, mulSANPair_sign, mulSANSign_encPair,
        OracleComp.interpret_bind, OracleComp.interpret_map,
        ProbOracleComp.interpret_query, OracleComp.interpret_pure,
        WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
      simp only [bind, StateT.bind, Functor.map, StateT.map, pure, StateT.pure, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun σ₁ hσ₁ ↦ ?_
      rw [List.take_of_length_le (hbound m₀ σ₁ hσ₁)]
      refine PMF.bind_congr_on_support _ _ _ fun σ₂ hσ₂ ↦ ?_
      rw [List.take_of_length_le (hbound m₁ σ₂ hσ₂)]
      rfl)
    program []
  rw [show ((), signLogToBaseQueries A pkSign []) = ((), []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

/-! ### Theorem 1: Immutability Reduction (`main.tex:359-388`) -/

/-- **Reduction adversary `B` for Theorem 1 (`main.tex:366-370`)**: runs the immutability adversary
`adversary` against `mulSANSignSimHandler`, parses the returned `(pk*_sanit, msg*, σ*)`, unpacks
`σ* = (σ₁*, σ₂*, AD*)`, and outputs the base forgery
`(0 || FIXED_{AD*}(msg*) || AD* || pk*_sanit, σ₁*)`. -/
def immutabilityForger (A : AdmSystem) (bound : ℕ → ℕ → ℕ)
    (adversary : ImmutAdversary) : Forger :=
  fun n pkSign ↦ do
    let ((pkSanitStar, msgStar, σStar), _) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k ↦ StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mulSANSignSimHandler A bound n pkSign))
      (adversary n pkSign)).run ()
    let (σ₁Star, _, adStar) := decTripleBits.decode σStar
    return (encFixedMsg (A.fixed adStar msgStar) adStar pkSanitStar, σ₁Star)

/-- `immutabilityForger` preserves uniform strict oracle PPT. -/
theorem isOraclePPT_immutabilityForger (A : AdmSystem) {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adversary : ImmutAdversary} (hadversary : IsOraclePPT encTripleBits adversary) :
    IsOraclePPT encPairBits (immutabilityForger A bound adversary) := by
  have hrun := isOraclePPTOn_run_mulSANSignSimHandler A hbound hadversary
  let EOut := encPair encTripleBits (encFinEnum Unit)
  have hout := ComputableInPolyTime.fst encTripleBits (encFinEnum Unit)
  have hpkSanit := hout.fst'
  have hmsg := hout.snd'.fst'
  have hsig := hout.snd'.snd'
  have hdec := decTripleBits.computableInPolyTime.comp hsig
  have hσ₁ := hdec.fst'
  have had := hdec.snd'.snd'
  have hfix := A.fixed_polyTime.comp (had.prod hmsg)
  have hm₀ := computableInPolyTime_encFixedMsg.comp (hfix.prod (had.prod hpkSanit))
  have hpost : ComputableInPolyTime
      (fun r : (List Bool × List Bool × List Bool) × Unit ↦
        (encFixedMsg (A.fixed (decTripleBits.decode r.1.2.2).2.2 r.1.2.1)
          (decTripleBits.decode r.1.2.2).2.2 r.1.1,
          (decTripleBits.decode r.1.2.2).1))
      EOut encPairBits :=
    hm₀.prod hσ₁
  unfold immutabilityForger
  exact (hrun.bind (hpost.isOraclePPTOn (Operation := Unit))).isOraclePPT

/-- **Pointwise reduction bound for Theorem 1 (`main.tex:385-386`)**: whenever `bound n |m|`
upper-bounds every `S_sign`-signature length at parameter `n`, any adversary's success probability
in `immutabilityGame` against `mulSANPair S_sign S_sanit A` is at most the `EUFCMA` forging
probability of `immutabilityForger A bound adversary` against `S_sign`. -/
theorem succProbability_immutabilityGame_le
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    {bound : ℕ → ℕ → ℕ} (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S_sign.keyGen n)).support,
      ∀ msg : List Bool, ∀ sig ∈ (ProbComp.eval (S_sign.sign keys.2 msg)).support,
        sig.length ≤ bound n msg.length)
    (adversary : ImmutAdversary) :
    Game.succProbability
        (ProbComp.eval
          ((mulSANPair S_sign S_sanit A).immutabilityGame A.adm A.applyMod adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (S_sign.eufCmaGame (immutabilityForger A bound adversary) n)) := by
  classical
  apply Game.succProbability_mono
  rw [SanitizableSignatureScheme.eval_immutabilityGame]
  simp only [WordSignatureScheme.eufCmaGame, mulSANPair_kgenSign, mulSANKGen_eq,
    immutabilityForger, OracleComp.interpret_bind, OracleComp.interpret_pure,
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
  rw [hrhs, PMF.bind_map, PMF.map]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨⟨pkSanitStar, msgStar, σStar⟩, log⟩ _ ↦ ?_
  simp only [Function.comp_apply]
  rcases hdec : decTripleBits.decode σStar with ⟨σ₁Star, σ₂Star, adStar⟩
  have hdec1 : decTripleBits.1 σStar = (σ₁Star, σ₂Star, adStar) := hdec
  set mStar := encFixedMsg (A.fixed adStar msgStar) adStar pkSanitStar
  by_cases hwin :
      ((mulSANPair S_sign S_sanit A).verify msgStar σStar pkSign pkSanitStar &&
        decide (∀ q ∈ log, pkSanitStar ≠ q.2.2 ∨
          ¬ ∃ mod, A.adm q.2.1 mod = true ∧ A.applyMod mod q.1 = msgStar)) = true
  · rw [hwin]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
    rcases hwin with ⟨hver, hfresh⟩
    rw [mulSANPair_verify, mulSANVerify_eq, hdec] at hver
    dsimp only at hver
    have hv₁ : S_sign.verify pkSign mStar σ₁Star = true :=
      (Bool.and_eq_true _ _).mp hver |>.1
    have hnotmem : mStar ∉ signLogToBaseQueries A pkSign log := by
      intro hmem
      simp only [signLogToBaseQueries, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      obtain ⟨q, hqLog, hEq | hEq⟩ := hmem
      · exact encFixedMsg_ne_encFullMsg _ _ _ _ _ _ hEq
      · obtain ⟨hfixEq, hadEq, hpkEq⟩ := encFixedMsg_injective hEq
        have hmod : ∃ mod, A.adm q.2.1 mod = true ∧ A.applyMod mod q.1 = msgStar :=
          A.exists_adm_of_fixed_eq q.2.1 q.1 msgStar (hadEq ▸ hfixEq)
        rcases hfresh q hqLog with hpkNe | hnotMod
        · exact hpkNe hpkEq
        · exact hnotMod hmod
    have hcontains : (signLogToBaseQueries A pkSign log).contains mStar = false := by
      rw [Bool.eq_false_iff]
      intro hc
      exact hnotmem (List.contains_iff_mem.mp hc)
    simp only [hdec1, mStar, hcontains, Bool.not_false, hv₁, Bool.and_self, le_rfl]
  · have hfalse :
        ((mulSANPair S_sign S_sanit A).verify msgStar σStar pkSign pkSanitStar &&
          decide (∀ q ∈ log, pkSanitStar ≠ q.2.2 ∨
            ¬ ∃ mod, A.adm q.2.1 mod = true ∧ A.applyMod mod q.1 = msgStar)) = false :=
      Bool.eq_false_iff.mpr hwin
    rw [hfalse]
    simp

/-- **Theorem 1 (`main.tex:359-388`)** (two-scheme form): if `S_sign` is `EUFCMA`-secure, then
`mulSANPair S_sign S_sanit A` is immutable. -/
theorem theorem_1_mulSANPair_immutable (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (hSign : S_sign.EUFCMA) :
    (mulSANPair S_sign S_sanit A).Immutable A.adm A.applyMod := by
  rw [SanitizableSignatureScheme.immutable_iff]
  obtain ⟨bound, hboundPoly, hbound⟩ := S_sign.toSignatureScheme.exists_sign_length_bound
  exact Game.Indistinguishable.of_succProbability_reduction hSign
    (immutabilityForger A bound)
    (fun adversary ha ↦ isOraclePPT_immutabilityForger A hboundPoly ha)
    (fun adversary _ n ↦ succProbability_immutabilityGame_le S_sign S_sanit A n
      (fun keys hkeys msg sig hsig ↦ hbound n keys hkeys msg sig hsig) adversary)

/-- **Theorem 1 (`main.tex:359-388`)**: if the underlying MQ-based signature scheme `S` is
unforgeable (`S.EUFCMA`), then the proposed sanitizable signature scheme `Mul-SAN` is
immutable. -/
theorem theorem_1_mulSAN_immutable (S : WordSignatureScheme) (A : AdmSystem)
    (hS : S.EUFCMA) :
    (mulSAN S A).Immutable A.adm A.applyMod := by
  rw [mulSAN_eq_mulSANPair]
  exact theorem_1_mulSANPair_immutable S S A hS

end Papers.arxiv_2312_16322

end
