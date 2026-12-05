module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Newman, "Reducing Trust in
   Automated Certificate Authorities via Proofs-of-Authentication", arXiv:2307.08201,
   https://arxiv.org/abs/2307.08201. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08201.GQProofOfAuth
public import Papers.arxiv_2307_08201.GuillouQuisquater
public import Papers.arxiv_2307_08201.Models
public import Papers.arxiv_2307_08201.SecurityAnalysis
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Intended-Domain Witnesses and Joint Non-Vacuity

This module constructs concrete, non-degenerate RSA keypairs, OIDC instances, Guillou–Quisquater
Proof-of-Authentication CA instances, security-parameterized families, strawman instances, and
JWK Ledgers to verify joint hypothesis satisfiability of every main theorem in
`Papers.arxiv_2307_08201`.

## Main definitions

* `Papers.arxiv_2307_08201.rsaDesc55`, `Papers.arxiv_2307_08201.rsaDesc85`: two distinct
  concrete RSA trapdoor keypairs (`N = 55 = 5 * 11`, `φ(55) = 40`, `e = 3`, `d = 27`; and
  `N = 85 = 5 * 17`, `φ(85) = 64`, `e = 3`, `d = 43`).
* `Papers.arxiv_2307_08201.concreteOIDCRSA`, `Papers.arxiv_2307_08201.concreteGQCA`:
  non-degenerate multi-modulus RSA OIDC and `k`-fold parallel GQ CA instances on `Id = Fin 2`
  and `Aud = Fin 2`.
* `Papers.arxiv_2307_08201.concreteGQCAFamily`: concrete asymptotic family with `e(λ) = 3` and
  `k(λ) = λ` satisfying `2 ^ λ ≤ 3 ^ λ`.

## Main results

* `Papers.arxiv_2307_08201.nonvacuity_gqSigma_and_extractNat`: concrete GQ acceptance and
  Bézout extraction verification on `rsaDesc55`.
* `Papers.arxiv_2307_08201.nonvacuity_gqCA_complete_and_crossCA`: completeness and cross-CA
  audience rejection on `concreteGQCA`.
* `Papers.arxiv_2307_08201.nonvacuity_gqCA_asymptotic`: joint satisfiability of the asymptotic
  unforgeability, replay-protection, and adaptive replay-protection hypotheses.
* `Papers.arxiv_2307_08201.nonvacuity_strawman_and_jwkLedger`: joint satisfiability of the
  strawman impossibility and JWK Ledger resolution theorems.
-/

public section

namespace Papers.arxiv_2307_08201

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.OracleComp Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete RSA keypairs (`N = 55` and `N = 85`, prime exponent `e = 3`) -/

/-- Concrete RSA trapdoor keypair with `p = 5`, `q = 11`, `N = 55`, `φ(55) = 40`, prime exponent
`e = 3`, and private exponent `d = 27` (`3 * 27 = 81 ≡ 1 [MOD 40]`). -/
def rsaDesc55 : RSADesc where
  p := 5
  q := 11
  e := 3
  d := 27
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Concrete RSA trapdoor keypair with `p = 5`, `q = 17`, `N = 85`, `φ(85) = 64`, prime exponent
`e = 3`, and private exponent `d = 43` (`3 * 43 = 129 ≡ 1 [MOD 64]`). -/
def rsaDesc85 : RSADesc where
  p := 5
  q := 17
  e := 3
  d := 43
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Concrete deterministic RSA message digest mapping `(sub, aud) : Fin 2 × Fin 2` to the four
distinct residues `1, 2, 3, 4` in `(ZMod pk.N)ˣ` whenever coprime to `pk.N` (always true for
`N = 55` and `N = 85`). -/
def concreteMsgDigest (pk : RSAPublicKey) (body : Fin 2 × Fin 2) : (ZMod pk.N)ˣ :=
  let m : ℕ := body.1.val + 2 * body.2.val + 1
  if h : Nat.Coprime m pk.N then
    if hN : pk.N = 0 then 1
    else
      let _ : NeZero pk.N := ⟨hN⟩
      ZMod.unitOfCoprime m h
  else 1

/-- Non-degenerate multi-modulus `OIDCRSAInstance` on `Id = Fin 2`, `Body = Fin 2 × Fin 2`,
prime exponent `e = 3`, drawing uniformly between `rsaDesc55` (`N = 55`) and `rsaDesc85`
(`N = 85`), with required audience `audTarget : Fin 2`. -/
noncomputable def concreteOIDCRSA (audTarget : Fin 2) :
    OIDCRSAInstance (Fin 2) (Fin 2 × Fin 2) 3 where
  ePrime := by decide
  keyGen := (PMF.uniformOfFintype Bool).map fun b => if b then rsaDesc55 else rsaDesc85
  keyGen_e := by
    intro desc hdesc
    simp only [PMF.mem_support_map_iff] at hdesc
    obtain ⟨b, -, rfl⟩ := hdesc
    cases b <;> rfl
  issueBody id := PMF.pure (id, audTarget)
  validBody body id := decide (body.1 = id ∧ body.2 = audTarget)
  issueBody_valid := by
    intro id body hbody
    simp only [PMF.mem_support_pure_iff] at hbody
    subst hbody
    simp
  msgDigest := concreteMsgDigest

/-- Non-degenerate `GQCAInstance` parameterized by target audience `audTarget : Fin 2` and
parallel repetition count `k : ℕ`, with randomized 2-key CA signing and injective Fiat–Shamir
hash embedding `(body, t) ↦ (body, List.ofFn t)` whose query and signature types are independent
of `k`. -/
noncomputable def concreteGQCA (audTarget : Fin 2) (k : ℕ) :
    GQCAInstance (Fin 2) (Fin 2 × Fin 2) (Fin 2) (Fin 2)
      (Fin 2 × ((Fin 2 × Fin 2) × List ℕ × List ℕ))
      ((Fin 2 × Fin 2) × List ℕ) 3 k where
  oidc := concreteOIDCRSA audTarget
  caKeyGen := (PMF.uniformOfFintype (Fin 2)).map fun s => (s, s)
  caSign sk msg := PMF.pure (sk, (msg.1, List.ofFn msg.2.1, List.ofFn msg.2.2))
  caVerify pk msg sig := decide (sig = (pk, (msg.1, List.ofFn msg.2.1, List.ofFn msg.2.2)))
  caSig_correct := by
    intro keys hkeys msg sig hsig
    simp only [PMF.mem_support_map_iff] at hkeys
    obtain ⟨s, -, rfl⟩ := hkeys
    simp only [PMF.mem_support_pure_iff] at hsig
    subst hsig
    simp
  hashPoint :=
    ⟨fun p => (p.1, List.ofFn p.2), fun p₁ p₂ h => by
      have hp := Prod.mk.inj h
      exact Prod.ext hp.1 (List.ofFn_injective hp.2)⟩

/-! ### Non-vacuity Theorem 1: Concrete GQ Protocol & Bézout Extraction -/

/-- **Concrete GQ acceptance and Bézout extraction witness**: on `rsaDesc55` (`N = 55, e = 3,
d = 27`) with target digest `y = 2 ∈ (ZMod 55)ˣ`, trapdoor signature `σ = 2 ^ 27`, commitment
randomness `r = 3`, and distinct challenges `c₁ = 1 ≠ 2 = c₂ : Fin 3`, both transcripts accept
and `gqExtractNat` recovers the exact canonical RSA signature residue `(σ : ZMod 55).val`. -/
theorem nonvacuity_gqSigma_and_extractNat :
    let y : (ZMod rsaDesc55.modulus)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let σ : (ZMod rsaDesc55.modulus)ˣ := y ^ rsaDesc55.d
    let r : (ZMod rsaDesc55.modulus)ˣ := ZMod.unitOfCoprime 3 (by decide)
    let t : (ZMod rsaDesc55.modulus)ˣ := r ^ rsaDesc55.e
    let c₁ : Fin rsaDesc55.e := ⟨1, by decide⟩
    let c₂ : Fin rsaDesc55.e := ⟨2, by decide⟩
    let z₁ : (ZMod rsaDesc55.modulus)ˣ := r * σ ^ (c₁ : ℕ)
    let z₂ : (ZMod rsaDesc55.modulus)ˣ := r * σ ^ (c₂ : ℕ)
    gqRelation rsaDesc55.modulus rsaDesc55.e σ y ∧
      (gqSigma rsaDesc55.modulus rsaDesc55.e).Accepts y t c₁ z₁ ∧
      (gqSigma rsaDesc55.modulus rsaDesc55.e).Accepts y t c₂ z₂ ∧
      gqExtractNat rsaDesc55.modulus rsaDesc55.e (y : ZMod rsaDesc55.modulus).val c₁.val
        (z₁ : ZMod rsaDesc55.modulus).val c₂.val (z₂ : ZMod rsaDesc55.modulus).val =
        (σ : ZMod rsaDesc55.modulus).val := by
  dsimp only
  set y : (ZMod rsaDesc55.modulus)ˣ := ZMod.unitOfCoprime 2 (by decide)
  set σ : (ZMod rsaDesc55.modulus)ˣ := y ^ rsaDesc55.d
  set r : (ZMod rsaDesc55.modulus)ˣ := ZMod.unitOfCoprime 3 (by decide)
  set t : (ZMod rsaDesc55.modulus)ˣ := r ^ rsaDesc55.e
  set c₁ : Fin rsaDesc55.e := ⟨1, by decide⟩
  set c₂ : Fin rsaDesc55.e := ⟨2, by decide⟩
  set z₁ : (ZMod rsaDesc55.modulus)ˣ := r * σ ^ (c₁ : ℕ)
  set z₂ : (ZMod rsaDesc55.modulus)ˣ := r * σ ^ (c₂ : ℕ)
  have hrel : gqRelation rsaDesc55.modulus rsaDesc55.e σ y := gqRelation_rsaTrapdoor rsaDesc55 y
  have hacc1 : (gqSigma rsaDesc55.modulus rsaDesc55.e).Accepts y t c₁ z₁ := by
    rw [gqSigma_accepts_iff]
    rw [gqRelation_iff] at hrel
    calc
      (r * σ ^ (c₁ : ℕ)) ^ rsaDesc55.e
          = r ^ rsaDesc55.e * (σ ^ rsaDesc55.e) ^ (c₁ : ℕ) := by
            rw [mul_pow, ← pow_mul, mul_comm (c₁ : ℕ), pow_mul]
      _ = t * y ^ (c₁ : ℕ) := by rw [hrel]
  have hacc2 : (gqSigma rsaDesc55.modulus rsaDesc55.e).Accepts y t c₂ z₂ := by
    rw [gqSigma_accepts_iff]
    rw [gqRelation_iff] at hrel
    calc
      (r * σ ^ (c₂ : ℕ)) ^ rsaDesc55.e
          = r ^ rsaDesc55.e * (σ ^ rsaDesc55.e) ^ (c₂ : ℕ) := by
            rw [mul_pow, ← pow_mul, mul_comm (c₂ : ℕ), pow_mul]
      _ = t * y ^ (c₂ : ℕ) := by rw [hrel]
  have hext : gqExtract rsaDesc55.modulus rsaDesc55.e y t c₁ z₁ c₂ z₂ = σ := by
    have hrel' : gqRelation rsaDesc55.modulus rsaDesc55.e
        (gqExtract rsaDesc55.modulus rsaDesc55.e y t c₁ z₁ c₂ z₂) y :=
      gqSigma_specialSoundness (by decide : rsaDesc55.e.Prime) y t c₁ z₁ c₂ z₂ (by decide)
        hacc1 hacc2
    rw [gqRelation_iff] at hrel hrel'
    exact (rsaEval_bijective_units rsaDesc55).injective (hrel'.trans hrel.symm)
  refine ⟨hrel, hacc1, hacc2, ?_⟩
  rw [gqExtractNat_eq_gqExtract_val y t c₁ z₁ c₂ z₂, hext]

/-! ### Non-vacuity Theorem 2: Concrete GQ CA Completeness & Multi-CA Audience Separation -/

/-- **Concrete GQ CA completeness and cross-CA audience rejection witness**:
on `concreteGQCA 0 2` vs `concreteGQCA 1 2` (`0 ≠ 1`), honest certificates for both identities
`0, 1 : Fin 2` verify with probability `1`, while replaying a `CA₀` certificate against `CA₁`
succeeds with probability `0`. -/
theorem nonvacuity_gqCA_complete_and_crossCA :
    Game.succProbability (gqCompletenessGame (concreteGQCA 0 2) 0) = 1 ∧
    Game.succProbability (gqCompletenessGame (concreteGQCA 0 2) 1) = 1 ∧
    ∀ (id : Fin 2) (desc : RSADesc) (sk₁ pk₂ : Fin 2)
      {tok : OIDCRSAToken (Fin 2 × Fin 2)}
      (_htok : tok ∈ (oidcRSAIssue (concreteGQCA 0 2).oidc desc id).support)
      {issued : GQCACert (Fin 2 × Fin 2)
        (Fin 2 × ((Fin 2 × Fin 2) × List ℕ × List ℕ)) 2 ×
        List (((Fin 2 × Fin 2) × List ℕ) × GQChallenge 3 2)}
      (_hissued : issued ∈ (gqCAIssue (concreteGQCA 0 2) sk₁ desc tok []).support)
      (reSigned : Fin 2 × ((Fin 2 × Fin 2) × List ℕ × List ℕ)),
      Game.succProbability
        ((gqCAVerify (concreteGQCA 1 2) pk₂ desc.publicKey
          (issued.1.1, issued.1.2.1, reSigned) id issued.2).map Prod.fst) = 0 := by
  refine ⟨gqCA_complete (concreteGQCA 0 2) 0, gqCA_complete (concreteGQCA 0 2) 1, ?_⟩
  intro id desc sk₁ pk₂ tok htok issued hissued reSigned
  exact gqCA_crossCAReplay_rejected_with_aud (concreteGQCA 0 2) (concreteGQCA 1 2) Prod.snd
    (by decide : (0 : Fin 2) ≠ 1)
    (fun i b hb => by
      simp only [concreteGQCA, concreteOIDCRSA, PMF.mem_support_pure_iff] at hb
      simp [hb])
    (fun b i hv => by
      simp only [concreteGQCA, concreteOIDCRSA, decide_eq_true_eq] at hv
      exact hv.2)
    id desc sk₁ pk₂ htok hissued reSigned

/-! ### Non-vacuity Theorem 3: Concrete Asymptotic `k(λ) = λ` Family & Main Theorems -/

/-- A concrete security-parameterized GQ CA family with `e(λ) = 3`, `k(λ) = λ` (so
`2 ^ λ ≤ 3 ^ λ`), and multi-modulus RSA key generation (`N ∈ {55, 85}`, `φ(N) ≥ 40`). -/
@[expose] noncomputable def concreteGQCAFamily :
    GQCAFamily (Fin 2) (Fin 2 × Fin 2) (Fin 2) (Fin 2)
      (Fin 2 × ((Fin 2 × Fin 2) × List ℕ × List ℕ))
      ((Fin 2 × Fin 2) × List ℕ) where
  e _ := 3
  k lam := lam
  inst lam := concreteGQCA 0 lam

/-- Helper proving that `concreteOIDCRSA 0` rejects any token with signature residue `0` (since
`Nat.Coprime 0 N` fails for `N = 55, 85`). -/
private theorem concreteOIDCRSA_verify_zero_false {desc : RSADesc}
    (hdesc : desc ∈ (concreteOIDCRSA 0).keyGen.support) (body : Fin 2 × Fin 2) (id : Fin 2) :
    oidcRSAVerify (concreteOIDCRSA 0) desc.publicKey (body, 0) id = false := by
  refine oidcRSAVerify_eq_false_of_not_coprime (concreteOIDCRSA 0) desc.publicKey (body, 0) id ?_
  simp only [concreteOIDCRSA, PMF.mem_support_map_iff] at hdesc
  obtain ⟨b, -, rfl⟩ := hdesc
  cases b
  · change ¬ Nat.Coprime 0 85; decide
  · change ¬ Nat.Coprime 0 55; decide

/-- Joint satisfiability witness directly instantiating `gqCA_unforgeable_asymptotic`,
`gqCA_replayProtected_asymptotic`, and `gqCA_adaptiveReplayProtected_asymptotic` on
`concreteGQCAFamily` (`e(λ) = 3`, `k(λ) = λ`, `N ∈ {55, 85}`, `φ(N) ≥ 40`). -/
theorem nonvacuity_gqCA_asymptotic :
    (∀ lam, Game.succProbability (gqCompletenessGame (concreteGQCAFamily.inst lam) 0) = 1) ∧
    (∃ A : ∀ lam, GQCAUnforgeAdversary (Fin 2) (Fin 2 × Fin 2) (Fin 2)
        (Fin 2 × ((Fin 2 × Fin 2) × List ℕ × List ℕ)) ((Fin 2 × Fin 2) × List ℕ) 3 lam,
      Negligible fun lam =>
        Game.succProbability (gqUnforgeabilityGame (concreteGQCAFamily.inst lam) (A lam))) ∧
    (∃ A : ∀ lam, GQCAReplayAdversary (Fin 2) (Fin 2 × Fin 2) (Fin 2)
        (Fin 2 × ((Fin 2 × Fin 2) × List ℕ × List ℕ)) ((Fin 2 × Fin 2) × List ℕ) 3 lam,
      Negligible fun lam =>
        Game.succProbability (gqReplayGame (concreteGQCAFamily.inst lam) 0 (A lam))) ∧
    (∃ A : ∀ lam, GQCAAdaptiveReplayAdversary (Fin 2) (Fin 2 × Fin 2) (Fin 2)
        (Fin 2 × ((Fin 2 × Fin 2) × List ℕ × List ℕ)) ((Fin 2 × Fin 2) × List ℕ) 3 lam,
      Negligible fun lam =>
        Game.succProbability (gqAdaptiveReplayGame (concreteGQCAFamily.inst lam) 0 (A lam))) := by
  refine ⟨fun lam => gqCA_complete (concreteGQCAFamily.inst lam) 0, ?_, ?_, ?_⟩
  · -- Concrete unforgeability adversary invoking `gqCA_unforgeable_asymptotic`
    let invalidOut (lam : ℕ) :
        Fin 2 × GQCACert (Fin 2 × Fin 2)
          (Fin 2 × ((Fin 2 × Fin 2) × List ℕ × List ℕ)) lam :=
      ((0 : Fin 2), ((0, 1), (fun _ => 0, fun _ => 0),
        (0, ((0, 1), List.replicate lam 0, List.replicate lam 0))))
    let A : ∀ lam, GQCAUnforgeAdversary (Fin 2) (Fin 2 × Fin 2) (Fin 2)
        (Fin 2 × ((Fin 2 × Fin 2) × List ℕ × List ℕ))
        ((Fin 2 × Fin 2) × List ℕ) 3 lam :=
      fun lam =>
        { Coins := Unit
          coins := PMF.pure ()
          forge := fun _ _ _ => pure (invalidOut lam) }
    refine ⟨A, gqCA_unforgeable_asymptotic concreteGQCAFamily A (fun _ => 0)
      ((0 : Fin 2), ((0, 0), 0)) (by fun_prop)
      (fun lam => (GQCAUnforgeAdversary.queryBounded_iff _ _).mpr fun _ _ _ =>
        IsCostBounded.pure _ 0)
      (fun lam => Nat.pow_le_pow_left (show 2 ≤ 3 by omega) lam) ?_⟩
    have hzero : ∀ lam, Game.succProbability (oidcRSAForgeGame (concreteGQCAFamily.inst lam).oidc
        (gqUnforgeExtractor (concreteGQCAFamily.inst lam) (A lam) 0
          ((0 : Fin 2), ((0, 0), 0)))) = 0 := by
      intro lam
      have hext : ∀ pk, gqUnforgeExtractor (concreteGQCAFamily.inst lam) (A lam) 0
          ((0 : Fin 2), ((0, 0), 0)) pk = PMF.pure ((0 : Fin 2), ((0, 0), 0)) :=
        gqUnforgeExtractor_eq_pure_fallback_of_pure_invalid (concreteGQCAFamily.inst lam)
          (A lam) 0 ((0 : Fin 2), ((0, 0), 0)) (invalidOut lam)
          (fun _ _ _ => rfl)
          (by simp [concreteGQCAFamily, concreteGQCA, concreteOIDCRSA, invalidOut])
      refine oidcRSAForgeGame_succProbability_eq_zero _ _ fun desc hdesc out hout => ?_
      rw [hext, PMF.mem_support_pure_iff] at hout
      subst hout
      exact concreteOIDCRSA_verify_zero_false hdesc (0, 0) 0
    simpa only [hzero] using negligible_zero
  · -- Concrete replay adversary invoking `gqCA_replayProtected_asymptotic`
    let A : ∀ lam, GQCAReplayAdversary (Fin 2) (Fin 2 × Fin 2) (Fin 2)
        (Fin 2 × ((Fin 2 × Fin 2) × List ℕ × List ℕ))
        ((Fin 2 × Fin 2) × List ℕ) 3 lam :=
      fun _ _ _ _ cert =>
        (fun _ => (cert.1, 0)) <$> OracleComp.query (cert.1, List.ofFn cert.2.1.1)
    refine ⟨A, gqCA_replayProtected_asymptotic concreteGQCAFamily 0 A ?_⟩
    have hzero : ∀ lam, Game.succProbability (oidcRSATargetForgeGame
        (concreteGQCAFamily.inst lam).oidc 0
        (gqReplaySimulator (concreteGQCAFamily.inst lam) 0 (A lam))) = 0 := by
      intro lam
      refine oidcRSATargetForgeGame_succProbability_eq_zero _ _ _ fun desc hdesc tok htok => ?_
      have hsnd := gqReplaySimulator_snd_eq_zero_of_query_const (concreteGQCAFamily.inst lam) 0
        (fun cert => (cert.1, List.ofFn cert.2.1.1)) (A lam) (fun _ _ _ => rfl)
        desc.publicKey htok
      rcases tok with ⟨body, sig⟩
      dsimp only at hsnd
      subst hsnd
      exact concreteOIDCRSA_verify_zero_false hdesc body 0
    simpa only [hzero] using negligible_zero
  · -- Concrete adaptive 1-pre-query replay adversary invoking adaptive replay protection
    let A : ∀ lam, GQCAAdaptiveReplayAdversary (Fin 2) (Fin 2 × Fin 2) (Fin 2)
        (Fin 2 × ((Fin 2 × Fin 2) × List ℕ × List ℕ))
        ((Fin 2 × Fin 2) × List ℕ) 3 lam :=
      fun lam =>
        { State := Unit
          stage1 := fun _ _ _ => (fun _ => ()) <$> OracleComp.query ((0, 0), List.replicate lam 0)
          stage2 := fun _ cert => pure (cert.1, 0) }
    refine ⟨A, gqCA_adaptiveReplayProtected_asymptotic concreteGQCAFamily 0 A
      (fun _ => 1) (fun _ => 40) (by fun_prop)
      (fun lam _ _ => (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _))
      (fun _ => by omega)
      (fun _ desc hdesc => by
        simp only [concreteGQCAFamily, concreteGQCA, concreteOIDCRSA,
          PMF.mem_support_map_iff] at hdesc
        obtain ⟨b, -, rfl⟩ := hdesc
        cases b
        · change 40 ≤ Nat.totient 85; decide
        · change 40 ≤ Nat.totient 55; decide)
      (fun lam => Nat.pow_le_pow_left (by omega) lam) ?_⟩
    have hzero : ∀ lam, Game.succProbability (oidcRSATargetForgeGame
        (concreteGQCAFamily.inst lam).oidc 0
        (gqAdaptiveReplaySimulator (concreteGQCAFamily.inst lam) 0 (A lam))) = 0 := by
      intro lam
      refine oidcRSATargetForgeGame_succProbability_eq_zero _ _ _ fun desc hdesc tok htok => ?_
      have hsnd := gqAdaptiveReplaySimulator_snd_eq_zero_of_stage2_pure
        (concreteGQCAFamily.inst lam) 0 (A lam) (fun _ _ => rfl) desc.publicKey htok
      rcases tok with ⟨body, sig⟩
      dsimp only at hsnd
      subst hsnd
      exact concreteOIDCRSA_verify_zero_false hdesc body 0
    simpa only [hzero] using negligible_zero

/-! ### Non-vacuity Theorem 4: Strawman Impossibility and JWK Ledger Resolution -/

/-- Concrete `OIDCScheme` built on `concreteOIDCRSA 0` (independent of `lam`). -/
noncomputable def concreteOIDCScheme :
    OIDCScheme RSADesc RSAPublicKey (Fin 2) (OIDCRSAToken (Fin 2 × Fin 2)) where
  generate _ := (concreteOIDCRSA 0).keyGen.map fun d => (d, d.publicKey)
  issue _ desc id := oidcRSAIssue (concreteOIDCRSA 0) desc id
  verify _ pk tok id := oidcRSAVerify (concreteOIDCRSA 0) pk tok id

/-- Concrete `BaseCertSig` for the strawman CA on `OIDCRSAToken (Fin 2 × Fin 2)`. -/
noncomputable def concreteBaseSig :
    BaseCertSig (Fin 2) (Fin 2) (OIDCRSAToken (Fin 2 × Fin 2))
      (Fin 2 × OIDCRSAToken (Fin 2 × Fin 2)) where
  keyGen _ := (PMF.uniformOfFintype (Fin 2)).map fun s => (s, s)
  sign _ sk tok := PMF.pure (sk, tok)
  verify _ pk tok sig := decide (sig = (pk, tok))

/-- **Concrete Strawman and JWK Ledger witness**:
1. `concreteOIDCScheme` is correct, `strawmanCA concreteOIDCScheme concreteBaseSig` is complete,
   and `strawmanCA` is provably NOT replay-protected (under unrestricted adversaries).
2. A concrete 3-entry strictly increasing JWK Ledger `[10 ↦ 100, 20 ↦ 200, 30 ↦ 300]` uniquely
   brackets timestamp `t = 25` at index `i = 1` (resolving to key set `200`), and extending the
   ledger by appending `(40, 400)` preserves both the bracket and the resolved key set. -/
theorem nonvacuity_strawman_and_jwkLedger :
    concreteOIDCScheme.Correct ∧
    CAScheme.Complete concreteOIDCScheme (strawmanCA concreteOIDCScheme concreteBaseSig) ∧
    ¬ CAScheme.ReplayProtected concreteOIDCScheme
        (strawmanCA concreteOIDCScheme concreteBaseSig) (fun _ => True) ∧
    (let L₁ : JWKLedger ℕ ℕ := ⟨[⟨10, 100⟩, ⟨20, 200⟩, ⟨30, 300⟩]⟩
     let L₂ : JWKLedger ℕ ℕ :=
       ⟨[⟨10, 100⟩, ⟨20, 200⟩, ⟨30, 300⟩, ⟨40, 400⟩]⟩
     L₁.StrictlyIncreasing ∧ L₁.AdjacentBracket 1 25 ∧ L₂.AdjacentBracket 1 25) := by
  have hOIDC : concreteOIDCScheme.Correct := by
    rw [OIDCScheme.correct_iff_support]
    intro lam id keys hkeys tok htok
    simp only [concreteOIDCScheme, PMF.mem_support_map_iff] at hkeys
    obtain ⟨desc, -, rfl⟩ := hkeys
    exact oidcRSAIssue_correct (concreteOIDCRSA 0) htok
  have hBase : concreteBaseSig.Correct := by
    rw [BaseCertSig.correct_iff]
    intro lam keys hkeys msg sig hsig
    simp only [concreteBaseSig, PMF.mem_support_map_iff] at hkeys
    obtain ⟨s, -, rfl⟩ := hkeys
    simp only [concreteBaseSig, PMF.mem_support_pure_iff] at hsig
    subst hsig
    simp [concreteBaseSig]
  refine ⟨hOIDC, strawmanCA_complete hOIDC hBase,
    strawmanCA_not_replayProtected concreteBaseSig hOIDC trivial, ?_⟩
  dsimp only
  let L₁ : JWKLedger ℕ ℕ := ⟨[⟨10, 100⟩, ⟨20, 200⟩, ⟨30, 300⟩]⟩
  let L₂ : JWKLedger ℕ ℕ := ⟨[⟨10, 100⟩, ⟨20, 200⟩, ⟨30, 300⟩, ⟨40, 400⟩]⟩
  have hinc : L₁.StrictlyIncreasing := by
    rw [JWKLedger.strictlyIncreasing_iff_getElem]
    intro i j hi hj hij
    change i < 3 at hi
    change j < 3 at hj
    rcases (by omega : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [L₁]
  have hbr₁ : L₁.AdjacentBracket 1 25 := by
    rw [JWKLedger.adjacentBracket_iff]
    exact ⟨by decide, by decide, by decide⟩
  have hpre : L₁.entries <+: L₂.entries := ⟨[⟨40, 400⟩], rfl⟩
  exact ⟨hinc, hbr₁, (JWKLedger.jwkLedger_prefix_preserves_bracket hpre hbr₁).1⟩

end Papers.arxiv_2307_08201
