module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Ruess, Natarajan Shankar,
   "Evidential Transactions with Cyberlogic", arXiv:2304.00060,
   https://arxiv.org/abs/2304.00060. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2304_00060.ProofPrivacy
import Mathlib.Tactic.FinCases

/-!
# Non-Degenerate Intended-Domain Witnesses for Cyberlogic

This module supplies unconditional, non-degenerate joint-hypothesis witnesses for the main
structures, semantics, cryptographic bridges, distributed proof search, protocol secrecy
invariants, and Chapter 6 functional-encryption constructions formalized from Harald Ruess and
Natarajan Shankar, *Evidential Transactions with Cyberlogic* (`arXiv:2304.00060`).

## Main definitions

- `timedNonceSig`, `witnessTimedCfg`, `witnessNonceCfg`: concrete multi-sorted signature and
  configurations for timed attestation and nonce uniqueness over `ℕ`.
- `HMOCert`: recursive certificate type for Chapter 6 HMO nested attestation checking.
- `formulaEqBool`: classical `Bool`-valued formula equality predicate for proof-checker witnesses.

## Main results

- `witness_frameModel_nonboolean`: an infinite non-Boolean `Order.Frame` (`ENat`) with distinct
  nontrivial `Nucleus` attestation modalities and a nontrivial coalition knowledge interior,
  discharging `FrameModel.soundness`.
- `witness_timedNonce_model`: a `TimedKripkeModel` over `ℕ` (`[LinearOrder ℕ] [Infinite ℕ]`)
  simultaneously realizing `past(3)`, `curr(5)`, `future(7)`, `nonceUniqueness`, and strict
  `TimeInterval ℕ` Allen relations (`Before`, `After`, `During`, `Overlaps`).
- `witness_crypto_and_bhk`: non-trivial `KeyPairCrypto`, `BHKInterpretation` (`bhk_soundness`),
  `Cslib.Crypto.Signature.Scheme` (`crypto_attest_verify_of_sign`), and `Cslib.Crypto.PKE`
  (`crypto_pke_recover_of_encrypt`) accepting honest keys and rejecting forged keys.
- `witness_distributedTrace_sound`: a 3-step multi-principal (`Fin 2`) `DistributedTrace`
  exercising `decomposeBackchain`, `delegateQuery`, and `replyProof` into `distributedTrace_sound`.
- `witness_nsp_secrecy_invariant`: a 3-principal (`A, B, Eve`), 2-world epistemic `KripkeModel`
  unconditionally discharging all hypotheses of `nsp_secrecy_of_invariant`.
- `witness_chapter6_privacy_stack`: positive and negative witnesses for `checkProof`, `checkHMO`,
  `PolicyLog.policyLog_update_preserves_old_certs`, `Cslib.Crypto.FE.cleartext`, and
  `MIFE2.cleartext`.
-/

public section

namespace Papers.arxiv_2304_00060

/-! ### 1. Non-Boolean `Order.Frame` + `Nucleus` Algebraic Model Witness -/

/-- Open-sublocale nucleus `x ↦ a ⊔ x` on any Mathlib `Order.Frame H`. -/
private def supNucleus {H : Type*} [Order.Frame H] (a : H) : Nucleus H where
  toFun x := a ⊔ x
  map_inf' x y := sup_inf_left a x y
  le_apply' _ := le_sup_right
  idempotent' x := by
    change a ⊔ (a ⊔ x) ≤ a ⊔ x
    rw [← sup_assoc, sup_idem]

/-- `ENat` (`ℕ∞`) is a non-Boolean `Order.Frame` (`(1 : ENat) ⊔ (1 : ENat)ᶜ ≠ ⊤`), with a
non-trivial `FrameModel (testSig (Fin 2)) ENat` whose attestation nuclei and coalition knowledge
interiors are strictly non-trivial and satisfy `FrameModel.soundness`. -/
theorem witness_frameModel_nonboolean :
    (1 : ENat) ⊔ (1 : ENat)ᶜ ≠ ⊤ ∧
      ∃ M : FrameModel.{0, 0} (testSig (Fin 2)) ENat,
        M.attestNucleus (M.evalTerm M.envNil (testPrincipal (1 : Fin 2))) 0 = 1 ∧
        M.attestNucleus (M.evalTerm M.envNil (testPrincipal (1 : Fin 2))) 0 ≠ ⊤ ∧
        M.attestNucleus (M.evalTerm M.envNil (testPrincipal (0 : Fin 2))) 0 = 0 ∧
        M.knowInterior ∅ 1 = 0 ∧
        M.knowInterior {M.evalTerm M.envNil (testPrincipal (0 : Fin 2))} 1 = 1 ∧
        M.evalCtx M.envNil [] ≤
          M.evalFormula M.envNil (.imp testP (.attest (testPrincipal (0 : Fin 2)) testP)) := by
  classical
  have h1c : (1 : ENat)ᶜ = 0 := by
    apply le_antisymm
    · by_contra h
      have hne : (1 : ENat)ᶜ ≠ 0 := fun h0 ↦ h (by simp [h0])
      have hpos : (1 : ENat) ≤ (1 : ENat)ᶜ := Order.one_le_iff_ne_zero.mpr hne
      have hbot : (1 : ENat) ⊓ (1 : ENat)ᶜ ≤ ⊥ := inf_compl_eq_bot.le
      exact (by decide : ¬ (1 : ENat) ≤ 0) ((le_inf le_rfl hpos).trans hbot)
    · exact bot_le
  have hnonbool : (1 : ENat) ⊔ (1 : ENat)ᶜ ≠ ⊤ := by
    rw [h1c]
    simp
  let knowI : Set (Fin 2) → ENat → ENat :=
    fun Q x ↦ if (0 : Fin 2) ∈ Q then x else if x = ⊤ then ⊤ else ⊥
  let M : FrameModel.{0, 0} (testSig (Fin 2)) ENat := {
    Dom := fun _ ↦ Fin 2
    constInterp := fun {s} c ↦ match s, c with | .principal, k => k | .elem, _ => 0
    funcInterp := fun f ↦ nomatch f
    relInterp := fun {_ _} r _ ↦ match r with
      | .propP => 1
      | .propQ => 2
      | .pred => 1
    attestNucleus := fun k ↦ if k = 0 then supNucleus (0 : ENat) else supNucleus (1 : ENat)
    knowInterior := knowI
    know_le := fun Q x ↦ by
      dsimp only [knowI]
      by_cases h0 : (0 : Fin 2) ∈ Q
      · simp [h0]
      · by_cases hx : x = ⊤ <;> simp [h0, hx]
    know_mono_val := fun Q x y hxy ↦ by
      dsimp only [knowI]
      by_cases h0 : (0 : Fin 2) ∈ Q
      · simp [h0, hxy]
      · by_cases hx : x = ⊤
        · have hy : y = ⊤ := top_unique (hx ▸ hxy)
          simp [h0, hx, hy]
        · simp [h0, hx]
    know_mono_set := fun {Q₁ Q₂} x hsub ↦ by
      dsimp only [knowI]
      by_cases h1 : (0 : Fin 2) ∈ Q₁
      · simp [h1, hsub h1]
      · by_cases h2 : (0 : Fin 2) ∈ Q₂
        · by_cases hx : x = ⊤ <;> simp [h1, h2, hx]
        · simp [h1, h2]
    know_idem := fun Q x ↦ by
      dsimp only [knowI]
      by_cases h0 : (0 : Fin 2) ∈ Q
      · simp [h0]
      · by_cases hx : x = ⊤ <;> simp [h0, hx]
    know_inf := fun Q x y ↦ by
      dsimp only [knowI]
      by_cases h0 : (0 : Fin 2) ∈ Q
      · simp [h0]
      · by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [h0, hx, hy]
    know_top := fun Q ↦ by
      dsimp only [knowI]
      by_cases h0 : (0 : Fin 2) ∈ Q <;> simp [h0]
  }
  refine ⟨hnonbool, M, ?_, ?_, ?_, ?_, ?_,
    M.soundness (attest_unit (testPrincipal (0 : Fin 2)) testP) M.envNil⟩
  · change (if (1 : Fin 2) = 0 then supNucleus (0 : ENat) else supNucleus (1 : ENat)) 0 = 1
    simp [supNucleus]
  · change (if (1 : Fin 2) = 0 then supNucleus (0 : ENat) else supNucleus (1 : ENat)) 0 ≠ ⊤
    simp [supNucleus]
  · change (if (0 : Fin 2) = 0 then supNucleus (0 : ENat) else supNucleus (1 : ENat)) 0 = 0
    simp [supNucleus]
  · change knowI ∅ 1 = 0
    simp [knowI]
  · change knowI {0} 1 = 1
    simp [knowI]

/-! ### 2. Timed Kripke Model (`T = ℕ`), Nonce Uniqueness, and Allen Intervals Witness -/

/-- Sorts for the combined timed-and-nonce witness signature. -/
inductive TimedNonceSort : Type where
  /-- Principal sort. -/
  | principal : TimedNonceSort
  /-- Time sort (`ℕ`). -/
  | time : TimedNonceSort
  /-- Nonce sort (`ℕ`). -/
  | nonce : TimedNonceSort
  deriving DecidableEq

/-- Relations for the combined timed-and-nonce witness signature. -/
inductive TimedNonceRel : (n : ℕ) → (Fin n → TimedNonceSort) → Type where
  /-- `time(t)`. -/
  | time : TimedNonceRel 1 (fun _ ↦ .time)
  /-- `s < t`. -/
  | lt : TimedNonceRel 2 (fun _ ↦ .time)
  /-- `s ≤ t`. -/
  | le : TimedNonceRel 2 (fun _ ↦ .time)
  /-- `s = t` on `Time`. -/
  | eqTime : TimedNonceRel 2 (fun _ ↦ .time)
  /-- `nonce(n)`. -/
  | nonce : TimedNonceRel 1 (fun _ ↦ .nonce)
  /-- Timestamped `nonce(n)` at time `t`. -/
  | nonceAt : TimedNonceRel 2 (Fin.cons .nonce (fun _ ↦ .time))
  /-- `n = m` on `Nonce`. -/
  | eqNonce : TimedNonceRel 2 (fun _ ↦ .nonce)

/-- Multi-sorted signature for timed attestation and nonce freshness over `ℕ`. -/
@[expose]
def timedNonceSig : Signature.{0} where
  SortId := TimedNonceSort
  principalSort := .principal
  Const
    | .principal => Fin 2
    | .time => ℕ
    | .nonce => ℕ
  Func _ _ _ := PEmpty
  Rel := TimedNonceRel

/-- `TimedConfig` on `timedNonceSig` with trusted time source `0 : Fin 2`. -/
@[expose]
def witnessTimedCfg : TimedConfig timedNonceSig where
  timeSort := .time
  timeSource := (0 : Fin 2)
  timeRel := .time
  ltRel := .lt
  leRel := .le
  eqTimeRel := .eqTime

/-- `NonceConfig` on `timedNonceSig` with nonce authority `1 : Fin 2`. -/
@[expose]
def witnessNonceCfg : NonceConfig timedNonceSig where
  timed := witnessTimedCfg
  nonceSort := .nonce
  nonceAuthority := (1 : Fin 2)
  nonceRel := .nonce
  nonceAtRel := .nonceAt
  eqNonceRel := .eqNonce

/-- Constant time term in `timedNonceSig`. -/
@[expose]
def witnessTimeTerm (t : ℕ) : Term timedNonceSig [] .time :=
  @Term.const timedNonceSig [] .time t

/-- Constant nonce term in `timedNonceSig`. -/
@[expose]
def witnessNonceTerm (n : ℕ) : Term timedNonceSig [] .nonce :=
  @Term.const timedNonceSig [] .nonce n

/-- Unconditional non-degenerate witness for `TimedKripkeModel` over `ℕ`, `past`/`curr`/`future`,
`nonceUniqueness`, `nonce_time_eq_of_eq_sem`, and strict `TimeInterval ℕ` Allen relations. -/
theorem witness_timedNonce_model :
    ∃ (M : TimedKripkeModel witnessTimedCfg ℕ) (w : M.World),
      M.Sat w M.envNil (witnessTimedCfg.past (witnessTimeTerm 3)) ∧
      M.Sat w M.envNil (witnessTimedCfg.curr (witnessTimeTerm 5)) ∧
      M.Sat w M.envNil (witnessTimedCfg.future (witnessTimeTerm 7)) ∧
      M.Sat w M.envNil witnessNonceCfg.nonceUniqueness ∧
      M.Sat w M.envNil (witnessNonceCfg.nonceAttestAt
        (witnessNonceTerm 2) (witnessTimeTerm 2)) ∧
      M.Sat w M.envNil (witnessNonceCfg.nonceAttestAt
        (witnessNonceTerm 5) (witnessTimeTerm 5)) ∧
      (∃ I₁ I₂ I₃ I₄ : TimeInterval ℕ,
        allenBefore I₁ I₂ ∧ allenAfter I₂ I₁ ∧ allenDuring I₃ I₂ ∧ allenOverlaps I₁ I₄) := by
  let M : TimedKripkeModel witnessTimedCfg ℕ := {
    World := Unit
    le := fun _ _ ↦ True
    le_refl := fun _ ↦ trivial
    le_trans := fun _ _ ↦ trivial
    Dom := fun s ↦ match s with | .principal => Fin 2 | .time => ℕ | .nonce => ℕ
    ExistsAt := fun _ _ _ ↦ True
    existsAt_mono := fun _ _ ↦ trivial
    constInterp := fun {s} c ↦ match s, c with
      | .principal, p => p
      | .time, t => t
      | .nonce, n => n
    const_existsAt := fun _ {_} _ ↦ trivial
    funcInterp := fun f ↦ nomatch f
    func_existsAt := fun _ {_ _ _} f _ _ ↦ nomatch f
    relInterp := fun _ {_ _} r ds ↦ match r with
      | .time => ds 0 ≤ 5
      | .lt => ds 0 < ds 1
      | .le => ds 0 ≤ ds 1
      | .eqTime => ds 0 = ds 1
      | .nonce => True
      | .nonceAt => ds 0 = ds 1
      | .eqNonce => ds 0 = ds 1
    rel_mono := fun _ _ _ h ↦ h
    attestWorlds := fun _ ↦ Set.univ
    knowRel := fun _ _ _ ↦ True
    knowRel_of_le := fun _ ↦ trivial
    knowRel_trans := fun _ _ ↦ trivial
    knowRel_anti := fun _ h ↦ h
    existsAt_of_knowRel := fun _ _ ↦ trivial
    dom_time := rfl
    time_existsAt := fun _ _ ↦ trivial
    lt_interp := fun _ _ ↦ Iff.rfl
    le_interp := fun _ _ ↦ Iff.rfl
    eqTime_interp := fun _ _ ↦ Iff.rfl
  }
  refine ⟨M, (), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(5 : ℕ), trivial, show (3 : ℕ) < 5 by decide, fun _ _ _ ↦ Nat.le_refl 5⟩
  · refine ⟨fun _ _ _ ↦ Nat.le_refl 5, ?_⟩
    intro _ _ s _ _ _ hs
    exact hs () trivial trivial
  · intro _ _ s _ _ _ hle _ _ hs
    let sn : ℕ := s
    have h1 : (7 : ℕ) ≤ sn := hle
    have h2 : sn ≤ (5 : ℕ) := hs () trivial trivial
    omega
  · intro _ _ n _ _ _ m _ _ _ s _ _ _ t _ _ _ ⟨hne, hn, hm⟩ _ _ heq
    have hns : n = s := hn () trivial trivial
    have hmt : m = t := hm () trivial trivial
    have hnm : n = m := heq
    have hst : s = t := hns.symm.trans (hnm.trans hmt)
    exact hne () trivial hst
  · intro _ _ _; rfl
  · intro _ _ _; rfl
  · refine ⟨⟨1, 3, by decide⟩, ⟨4, 10, by decide⟩, ⟨5, 8, by decide⟩, ⟨2, 6, by decide⟩, ?_⟩
    exact ⟨show (3 : ℕ) < 4 by decide, show (3 : ℕ) < 4 by decide,
      ⟨show (4 : ℕ) < 5 by decide, show (8 : ℕ) < 10 by decide⟩,
      ⟨show (1 : ℕ) < 2 by decide, show (2 : ℕ) < 3 by decide, show (3 : ℕ) < 6 by decide⟩⟩

/-! ### 3. Cryptographic `KeyPairCrypto`, BHK Realizability, Signature & PKE Witnesses -/

/-- Non-degenerate joint witness for `KeyPairCrypto`, `BHKInterpretation` (`bhk_soundness`),
`Cslib.Crypto.Signature.Scheme` (`crypto_attest_verify_of_sign`), and `Cslib.Crypto.PKE`
(`crypto_pke_recover_of_encrypt`), confirming both honest acceptance and forged-key rejection. -/
theorem witness_crypto_and_bhk :
    (∃ (C : KeyPairCrypto (Fin 2) (Sentence (testSig (Fin 2)))
          (Fin 2 × Sentence (testSig (Fin 2))) (Fin 2) (Fin 2)),
        C.CertRealizes (C.encr (C.prv 0) testP) 0 testP ∧
        ¬ C.CertRealizes (C.encr (C.prv 0) testP) 1 testP) ∧
    (∃ (B : BHKInterpretation (testSig (Fin 2))),
        B.IsRealizable B.envNil (.imp testP (.attest (testPrincipal (0 : Fin 2)) testP)) ∧
        ¬ B.IsRealizable B.envNil testQ) ∧
    (∃ (S : Cslib.Crypto.Signature.Scheme (Fin 2) (Fin 2) ℕ (Fin 2 × ℕ)),
        S.Correct ∧ S.verify 0 42 (0, 42) = true ∧ S.verify 1 42 (0, 42) = false) ∧
    (∃ (E : Cslib.Crypto.PKE (Fin 2) (Fin 2) ℕ (Fin 2 × ℕ)),
        E.Correct ∧ E.decrypt 0 (0, 42) = some 42 ∧ E.decrypt 1 (0, 42) = none) := by
  let C : KeyPairCrypto (Fin 2) (Sentence (testSig (Fin 2)))
      (Fin 2 × Sentence (testSig (Fin 2))) (Fin 2) (Fin 2) := {
    prv := id
    pub := id
    encr := fun sk m ↦ (sk, m)
    decr := fun pk c ↦ if c.1 = pk then some c.2 else none
    decr_encr := fun K m ↦ by simp
  }
  let B : BHKInterpretation (testSig (Fin 2)) := {
    Dom := fun _ ↦ Fin 2
    constInterp := fun {s} c ↦ match s, c with | .principal, k => k | .elem, _ => 0
    funcInterp := fun f ↦ nomatch f
    AtomEv := fun {_ _} r _ ↦ match r with
      | .propP => Fin 2
      | .propQ => PEmpty
      | .pred => Fin 2
    Cert := Fin 2 × Sentence (testSig (Fin 2))
    PK := Fin 2
    SK := Fin 2
    crypto := C
    LocalKnow := fun _ ↦ True
    localKnow_mono := fun _ h ↦ h
  }
  let S : Cslib.Crypto.Signature.Scheme (Fin 2) (Fin 2) ℕ (Fin 2 × ℕ) := {
    keyGen := pure (0, 0)
    sign := fun sk m ↦ pure (sk, m)
    verify := fun pk m σ ↦ decide (σ = (pk, m))
  }
  let E : Cslib.Crypto.PKE (Fin 2) (Fin 2) ℕ (Fin 2 × ℕ) := {
    keyGen := pure (0, 0)
    encrypt := fun pk m ↦ pure (pk, m)
    decrypt := fun sk ct ↦ if ct.1 = sk then some ct.2 else none
  }
  have hScorr : S.Correct := by
    intro kp hkp m σ hσ
    simp only [S, Cslib.ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkp hσ
    subst hkp; subst hσ; simp [S]
  have hEcorr : E.Correct := by
    intro kp hkp m ct hct
    simp only [E, Cslib.ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkp hct
    subst hkp; subst hct; simp [E]
  refine ⟨⟨C, C.encr_realizes 0 testP, ?_⟩, ⟨B, ?_, ?_⟩,
    ⟨S, hScorr, ?_, rfl⟩, ⟨E, hEcorr, ?_, rfl⟩⟩
  · intro h
    change C.decr (C.pub 1) (C.encr (C.prv 0) testP) = some testP at h
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [C, h01] at h
  · exact B.bhk_soundness (fun _ ↦ trivial)
      (attest_unit (testPrincipal (0 : Fin 2)) testP) B.envNil (fun _ h ↦ absurd h List.not_mem_nil)
  · rintro ⟨e⟩
    exact nomatch e
  · exact crypto_attest_verify_of_sign S hScorr (fun _ ↦ (0, 0))
      (fun _ ↦ by simp [S, Cslib.ProbComp.eval_pure]) (0 : Fin 2) 42 (0, 42)
      (by simp [S, Cslib.ProbComp.eval_pure])
  · exact crypto_pke_recover_of_encrypt E hEcorr (0, 0)
      (by simp [E, Cslib.ProbComp.eval_pure]) 42 (0, 42)
      (by simp [E, Cslib.ProbComp.eval_pure])

/-! ### 4. Multi-Principal Distributed Proof-Search Trace Witness (`Fin 2`) -/

/-- Non-degenerate 3-step distributed proof-search witness across two distinct principals `0, 1`
exercising all three distributed actions (`decomposeBackchain`, `delegateQuery`, `replyProof`) and
concluding Cyberlogic derivability via `distributedTrace_sound`. -/
theorem witness_distributedTrace_sound :
    let atomP : HAtom (testSig (Fin 2)) [] :=
      .attest (testPrincipal 0) .propP (fun i ↦ Fin.elim0 i)
    let atomQ : HAtom (testSig (Fin 2)) [] :=
      .attest (testPrincipal 1) .propQ (fun i ↦ Fin.elim0 i)
    let policy : Fin 2 → List (DFormula (testSig (Fin 2)) []) := fun p ↦
      if p = 0 then [.imp (.atom atomQ) atomP] else [.atom atomQ]
    DistributedTrace [(0 : Fin 2), 1] policy [⟨0, [], .atom atomP⟩] [] ∧
      Deriv (testSig (Fin 2))
        ((globalPolicy [(0 : Fin 2), 1] policy).map DFormula.toFormula)
        (GFormula.atom atomP).toFormula := by
  intro atomP atomQ policy
  have htr : DistributedTrace [(0 : Fin 2), 1] policy [⟨0, [], .atom atomP⟩] [] :=
    .cons (.decomposeBackchain (by simp) (by simp [policy]))
      (.cons (.delegateQuery (q := 1))
        (.cons (.replyProof (by simp) (.backchain (by simp [policy]) (.init atomQ)))
          (.refl [])))
  exact ⟨htr, distributedTrace_sound htr⟩

/-! ### 5. Needham–Schroeder Epistemic Secrecy Invariant Witness (`Fin 3`) -/

/-- Unconditional 3-principal (`A = 0`, `B = 1`, `Eve = 2`), 2-world epistemic `KripkeModel`
discharging every hypothesis of `nsp_secrecy_of_invariant` and verifying `nspSecrecySpec 0 1`. -/
theorem witness_nsp_secrecy_invariant :
    ∃ (M : KripkeModel.{0, 0} (nspSig (Fin 3) (Fin 2))) (w₀ w₁ : M.World) (n₀ : M.Dom .nonce),
      M.Sat w₀ M.envNil (nspSecrecySpec (0 : Fin 3) (1 : Fin 3)) ∧
      M.relInterp w₀ NSPRel.noncePred (fun _ ↦ n₀) ∧
      ¬ M.relInterp w₁ NSPRel.noncePred (fun _ ↦ n₀) := by
  let M : KripkeModel.{0, 0} (nspSig (Fin 3) (Fin 2)) := {
    World := Fin 2
    le := fun w v ↦ w = v
    le_refl := fun _ ↦ rfl
    le_trans := fun h₁ h₂ ↦ h₁.trans h₂
    Dom := fun s ↦ match s with | .principal => Fin 3 | .nonce => Fin 2
    ExistsAt := fun _ _ _ ↦ True
    existsAt_mono := fun _ _ ↦ trivial
    constInterp := fun {s} c ↦ match s, c with | .principal, p => p | .nonce, n => n
    const_existsAt := fun _ {_} _ ↦ trivial
    funcInterp := fun f ↦ nomatch f
    func_existsAt := fun _ {_ _ _} f _ _ ↦ nomatch f
    relInterp := fun w {_ _} r ds ↦ match r with
      | .msg1 | .msg2 | .msg3 => True
      | .noncePred => w = 0 ∧ ds 0 = 0
      | .eqPrinc => ds 0 = ds 1
    rel_mono := fun _ _ hwv hrel ↦ hwv ▸ hrel
    attestWorlds := fun _ ↦ Set.univ
    knowRel := fun Q w v ↦ w = v ∨ ((0 : Fin 3) ∉ Q ∧ (1 : Fin 3) ∉ Q)
    knowRel_of_le := fun h ↦ Or.inl h
    knowRel_trans := fun h₁ h₂ ↦ by
      rcases h₁ with rfl | hQ
      · exact h₂
      · exact Or.inr hQ
    knowRel_anti := fun hsub h ↦ by
      rcases h with rfl | ⟨h0, h1⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun hm ↦ h0 (hsub hm), fun hm ↦ h1 (hsub hm)⟩
    existsAt_of_knowRel := fun _ _ ↦ trivial
  }
  have hsat : M.Sat (0 : Fin 2) M.envNil (nspSecrecySpec (0 : Fin 3) (1 : Fin 3)) := by
    refine nsp_secrecy_of_invariant (0 : Fin 3) (1 : Fin 3) M (fun _ _ ↦ Iff.rfl)
      (0 : Fin 2) (0 : Fin 2) trivial ?_ ?_ ?_
    · intro v hv
      rcases hv with rfl | ⟨h0, _⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd rfl h0
    · intro v hv
      rcases hv with rfl | ⟨_, h1⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd rfl h1
    · intro u h0u K _ hKA hKB
      subst h0u
      refine ⟨1, Or.inr ⟨?_, ?_⟩, ?_⟩
      · intro hm; exact hKA (Set.mem_singleton_iff.mp hm).symm
      · intro hm; exact hKB (Set.mem_singleton_iff.mp hm).symm
      · intro h; exact (by decide : (1 : Fin 2) ≠ 0) h.1
  exact ⟨M, (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), hsat, ⟨rfl, rfl⟩,
    fun h ↦ (by decide : (1 : Fin 2) ≠ 0) h.1⟩

/-! ### 6. Chapter 6 Proof Checking, `checkHMO`, `PolicyLog`, FE & MIFE Witnesses -/

/-- Recursive certificate type for Chapter 6 nested HMO attestation checking
(`main.tex:971-973`). -/
inductive HMOCert : Type where
  /-- Leaf sub-certificate identifier. -/
  | leaf (id : ℕ) : HMOCert
  /-- Signed HMO body `(issuer, target, subCert)` sealed with key `signer`. -/
  | signed (signer : HospitalPrincipal) (issuer target : HospitalPrincipal)
      (subCert : HMOCert) : HMOCert

/-- Classical `Bool`-valued formula equality predicate for proof-checker witnesses. -/
noncomputable def formulaEqBool {sig : Signature.{0}} {ctx : List sig.SortId}
    (φ ψ : Formula sig ctx) : Bool := by
  classical
  exact decide (φ = ψ)

/-- `formulaEqBool` faithfully decides formula equality. -/
theorem formulaEqBool_iff {sig : Signature.{0}} {ctx : List sig.SortId}
    (φ ψ : Formula sig ctx) : formulaEqBool φ ψ = true ↔ φ = ψ := by
  classical
  simp [formulaEqBool]

/-- End-to-end Chapter 6 witness exercising:
1. positive and negative `checkProof` verdicts (`true` for `[p] ⊢ 0 ▷ p`, `false` for `[] ⊢ p`);
2. `checkHMO` accepting an honest hospital-`B` cert and rejecting an unauthorized `CA` cert;
3. `PolicyLog.policyLog_update_preserves_old_certs` across a policy version append;
4. `Cslib.Crypto.FE.cleartext (proofCheckFunctionality formulaEqBool)` via `fe_proof_check_sound`;
5. `MIFE2.cleartext (uncurriedProofCheck formulaEqBool)` via `mife_proof_check_sound`. -/
theorem witness_chapter6_privacy_stack :
    let Γ : List (Sentence (testSig (Fin 2))) := [testP]
    let pGood : ProofTerm (testSig (Fin 2)) [] := .attestI (.var 0)
    let φGood : Sentence (testSig (Fin 2)) := .attest (testPrincipal (0 : Fin 2)) testP
    let Γ₂ : List (Sentence (testSig (Fin 2))) := [testQ]
    let φ₂ : Sentence (testSig (Fin 2)) := .attest (testPrincipal (1 : Fin 2)) testQ
    @checkProof (testSig (Fin 2)) formulaEqBool (inferInstanceAs (DecidableEq TwoSort))
        [] Γ pGood φGood = true ∧
      @checkProof (testSig (Fin 2)) formulaEqBool (inferInstanceAs (DecidableEq TwoSort))
        [] ([] : List (Sentence (testSig (Fin 2)))) (.var 0) testP = false ∧
      Deriv (testSig (Fin 2)) Γ φGood ∧
      Deriv (testSig (Fin 2)) Γ₂ φ₂ ∧
      (∃ (C : KeyPairCrypto HospitalPrincipal (HMOBody HMOCert) HMOCert
            HospitalPrincipal HospitalPrincipal),
        checkHMO C (fun _ _ _ ↦ true)
          (C.encr (C.prv .hmo) ⟨.hospB, .hospC, .leaf 7⟩) .hospC = true ∧
        checkHMO C (fun _ _ _ ↦ true)
          (C.encr (C.prv .hmo) ⟨.ca, .hospC, .leaf 7⟩) .hospC = false) ∧
      (((PolicyLog.mk [(1, 10)]).append 2 20).lookup (HashedCert.mk 1 99).policyHash).bind
        (fun k ↦ some (k + (HashedCert.mk 1 99).cert)) = some 109 := by
  let : DecidableEq (testSig (Fin 2)).SortId := inferInstanceAs (DecidableEq TwoSort)
  intro Γ pGood φGood Γ₂ φ₂
  have hGood : checkProof formulaEqBool Γ pGood φGood = true := by
    simp only [Γ, pGood, φGood, checkProof_attestI, checkProof_var_cons_zero, formulaEqBool_iff]
  have hGood₂ : checkProof formulaEqBool Γ₂ pGood φ₂ = true := by
    simp only [Γ₂, pGood, φ₂, checkProof_attestI, checkProof_var_cons_zero, formulaEqBool_iff]
  have hBad : checkProof formulaEqBool ([] : List (Sentence (testSig (Fin 2)))) (.var 0) testP =
      false := rfl
  have hFE : Deriv (testSig (Fin 2)) Γ φGood := by
    refine fe_proof_check_sound formulaEqBool formulaEqBool_iff
      (Cslib.Crypto.FE.cleartext (proofCheckFunctionality formulaEqBool))
      (fe_proof_check_cleartext_correct formulaEqBool)
      (keys := ((), ())) (by simp [Cslib.Crypto.FE.cleartext, Cslib.ProbComp.eval_pure])
      Γ pGood φGood
      (sk := some Γ) (by simp [Cslib.Crypto.FE.cleartext, Cslib.ProbComp.eval_pure])
      (ct := (pGood, φGood)) (by simp [Cslib.Crypto.FE.cleartext, Cslib.ProbComp.eval_pure])
      ?_
    simp only [Cslib.Crypto.FE.cleartext, proofCheckFunctionality_eval_some, hGood]
  have hMIFE : Deriv (testSig (Fin 2)) Γ₂ φ₂ := by
    refine mife_proof_check_sound formulaEqBool formulaEqBool_iff
      (MIFE2.cleartext (uncurriedProofCheck formulaEqBool))
      (MIFE2.cleartext_correct (uncurriedProofCheck formulaEqBool))
      (keys := ((), ())) (by simp [MIFE2.cleartext_setup, Cslib.ProbComp.eval_pure])
      (tk := ()) (by simp [MIFE2.cleartext_keyGen, Cslib.ProbComp.eval_pure])
      Γ₂ (ctΓ := Γ₂) (by simp [MIFE2.cleartext_encrypt₁, Cslib.ProbComp.eval_pure])
      pGood φ₂ (ctm := (pGood, φ₂)) (by simp [MIFE2.cleartext_encrypt₂, Cslib.ProbComp.eval_pure])
      ?_
    rw [MIFE2.cleartext_decrypt]
    exact congrArg some hGood₂
  let Chmo : KeyPairCrypto HospitalPrincipal (HMOBody HMOCert) HMOCert
      HospitalPrincipal HospitalPrincipal := {
    prv := id
    pub := id
    encr := fun sk b ↦ .signed sk b.issuer b.target b.subCert
    decr := fun pk c ↦ match c with
      | .leaf _ => none
      | .signed sk iss tgt sub => if sk = pk then some ⟨iss, tgt, sub⟩ else none
    decr_encr := fun K b ↦ by simp
  }
  have hLog : (((PolicyLog.mk [(1, 10)]).append 2 20).lookup
      (HashedCert.mk 1 99).policyHash).bind
      (fun k ↦ some (k + (HashedCert.mk 1 99).cert)) = some 109 :=
    PolicyLog.policyLog_update_preserves_old_certs
      (fun k c ↦ some (k + c)) (PolicyLog.mk [(1, 10)]) (HashedCert.mk 1 99) 109 2 20 rfl
  refine ⟨hGood, hBad, hFE, hMIFE, ⟨Chmo, ?_, ?_⟩, hLog⟩
  · exact checkHMO_complete Chmo (fun _ _ _ ↦ true) .hospB .hospC (.leaf 7)
      (Or.inr (Or.inl rfl)) rfl
  · exact checkHMO_reject_unauthorized Chmo (fun _ _ _ ↦ true) .ca .hospC (.leaf 7)
      (by decide) (by decide) (by decide)

end Papers.arxiv_2304_00060
