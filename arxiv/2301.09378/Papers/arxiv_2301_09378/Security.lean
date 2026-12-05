module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Salleras, "Citadel: Self-Sovereign
   Identities on Dusk Network", arXiv:2301.09378, https://arxiv.org/abs/2301.09378. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09378.Citadel

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Ring

/-!
# Section 4.3.2: Security Analysis of Citadel & Concrete Witnesses (`arXiv:2301.09378`)

This module formalizes all five security properties analyzed in Section 4.3.2
(`main.tex:610-637`) of Xavier Salleras, *Citadel: Self-Sovereign Identities on Dusk Network*
(`arXiv:2301.09378`), together with collegial formalization-note counterexamples and
unconditional non-degenerate intended-domain witnesses:

1. **Proof of Ownership** (`main.tex:619-622`): ROM EUF-CMA reduction of in-circuit double-key
   Schnorr ownership proofs to single-generator discrete logarithm, single-key Schnorr license
   authenticity, and unrecoverability of `nsk_user` under discrete logarithm.
2. **Proof of Validity & Revocation** (`main.tex:600, 623-625`): deterministic Merkle collision
   extraction for any revoked/unaccepted license passing `LicenseCircuitValid`, plus PPT binary
   Merkle position binding under CRHF.
3. **Unlinkability** (`main.tex:627-630`): SP-side one-time key uniformity and `t`-way
   decomposition ambiguity, network-side joint perfect hiding of `(com_1, com_2)`, binding vs.
   hiding separation for `com_0^{hash}` (formalization note on `main.tex:629`), and CDH hardness
   of predicting `npk'_user` vs. SP linkability of unprimed `npk_user` (formalization note on
   `\npkn{\user}` at `main.tex:98, 621, 631`).
4. **Decentralized Nullification** (`main.tex:602-606, 631`): uniqueness of `nullifier_lic`,
   single-use (`c = 0`) and same-challenge replay rejection, and conditional multi-use across
   distinct challenges `c₁ ≠ c₂`.
5. **Attribute Blinding** (`main.tex:633-636`): perfect hiding of `attr` in `com_1`, explicit
   discrete-logarithm extraction from double openings of `attr` or `c` in `grantService`, and
   hash-collision extraction from double openings of `pk_SP`.
6. **Non-Vacuity Witnesses**: concrete instantiations of `bls12381Curve`, `jubjubCurve`
   (over `ZMod 29`), and end-to-end Citadel Protocol 1 (over prime-order `ZMod 11` with a depth-2
   binary Merkle tree).
-/

public section

namespace Papers.arxiv_2301_09378

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Property 1: Proof of Ownership (`main.tex:619-622`) -/

/-- **Ownership soundness of Citadel's in-circuit double-key Schnorr proof (`sig_tx`) under
single-generator Discrete Log** (`main.tex:619-622`): when `g' = α • g` (`g ≠ 0`), any ROM
forger against `doubleSchnorrROM ι g (α • g)` making at most `Qs` signing queries and `Qro`
hash queries has forgery probability bounded in terms of the **single-generator** discrete
logarithm one-way game on `schnorrKeyGen g`. -/
theorem citadel_ownership_doubleSchnorr_to_singleDL {t : ℕ} [Fact t.Prime] {G C TxHash : Type}
    [AddCommGroup G] [Module (ZMod t) G] [DecidableEq G] [Fintype C] [Nonempty C]
    [DecidableEq TxHash] [DecidableEq C] {ι : C ↪ ZMod t} {g : G} (hg : g ≠ 0) (α : ZMod t)
    (A : ROMSignature.Forger (G × G) TxHash ((G × G) × ZMod t) (TxHash × (G × G)) C)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability
      (ROMSignature.eufCmaGame (doubleSchnorrROM ι g (α • g)) A) : ℝ) ≤
      Qs * (Qs + Qro) / t + (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability
          (SigmaProtocol.oneWayGame (schnorrKeyGen g) (fun x u => x • g = u)
            (fun u => FiatShamir.reduction (Function.Embedding.refl _)
              (doubleSchnorrSigma ι g (α • g))
              (linearSimulate (fun _ => doubleKeyLinearMap g (α • g)) id (negChallengeEmbed ι))
              (linearExtract (negChallengeEmbed ι)) 0 A Qs Qro (u, α • u)))) := by
  have h := doubleSchnorrROM_eufCma_bound (ι := ι) (g' := α • g) hg A hA
  rwa [doubleKeyOneWayGame_eq_singleOneWayGame] at h

/-- **Authenticity of SP's license signature `sig_lic` on `(npk_user, attr)`**
(`main.tex:552, 619-621`): concrete ROM EUF-CMA reduction to discrete logarithm in `G`. -/
theorem citadel_license_authenticity_singleSchnorr {t : ℕ} [Fact t.Prime] {G C : Type}
    [AddCommGroup G] [Module (ZMod t) G] [DecidableEq G] [Fintype C] [Nonempty C]
    [DecidableEq C] {ι : C ↪ ZMod t} {g : G} (hg : g ≠ 0)
    (A : ROMSignature.Forger G (G × ZMod t) (G × ZMod t) ((G × ZMod t) × G) C)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (ROMSignature.eufCmaGame (singleSchnorrROM ι g) A) : ℝ) ≤
      Qs * (Qs + Qro) / t + (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability (SigmaProtocol.oneWayGame (schnorrKeyGen g)
          (fun α u => α • g = u) (FiatShamir.reduction (Function.Embedding.refl _)
            (singleSchnorrSigma ι g)
            (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod t) G g) id
              (negChallengeEmbed ι))
            (linearExtract (negChallengeEmbed ι)) 0 A Qs Qro))) :=
  singleSchnorrROM_eufCma_bound hg A hA

/-! ### Property 2: Proof of Validity & License Revocation (`main.tex:600, 623-625`) -/

/-- **Revocation and on-chain validity soundness** (`main.tex:600, 623-625`):
if a license NFT note `wit.licenseNote` has been revoked (removed or replaced in Dusk's note
Merkle tree `T` at position `wit.merkleProof.pos`) or was never accepted on-chain so that
`H_licNote wit.licenseNote ≠ karyMerkleLeaf T wit.merkleProof.pos`, then any witness passing
`LicenseCircuitValid` against `karyMerkleRoot H_tree T` yields an explicit hash collision in
`H_tree`. -/
theorem citadel_revocation_soundness {t k h : ℕ} [NeZero t]
    {G HashOut CLic TxHash Chal : Type} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut]
    {hk : 0 < k} {g g' : G} {ι : Chal ↪ ZMod t}
    {H_tree : (Fin k → HashOut) → HashOut}
    {H_licNote : NFTNote t G (LicensePayload t G) CLic → HashOut}
    {H_sp : G → ZMod t → HashOut}
    {H_null : G → ZMod t → HashOut}
    {H_licSig : (G × ZMod t) → G → Chal}
    {H_txSig : TxHash → (G × G) → Chal}
    (T : KaryMerkleTree k HashOut h)
    {tx : OnChainLicenseTx G HashOut TxHash}
    {wit : LicenseCircuitInput t k h G HashOut CLic}
    (hvalid : LicenseCircuitValid hk g g' ι H_tree H_licNote H_sp H_null H_licSig H_txSig
      ⟨karyMerkleRoot H_tree T, tx⟩ wit)
    (hrevoked : H_licNote wit.licenseNote ≠ karyMerkleLeaf T wit.merkleProof.pos) :
    ∃ v₁ v₂ : Fin k → HashOut, v₁ ≠ v₂ ∧ H_tree v₁ = H_tree v₂ := by
  have hmerkle : karyMerkleEval hk H_tree (H_licNote wit.licenseNote) wit.merkleProof =
      karyMerkleRoot H_tree T :=
    (karyMerkleVerify_eq_true_iff hk H_tree _ _ _).mp hvalid.2.2.2.2.1
  have hhonest := karyMerkleEval_prove hk H_tree T wit.merkleProof.pos
  exact karyMerkle_exists_collision_of_two_openings hk H_tree
    (p₁ := wit.merkleProof) (p₂ := karyMerkleProve H_tree T wit.merkleProof.pos)
    (karyMerkleProve_pos H_tree T wit.merkleProof.pos).symm hrevoked (hmerkle.trans hhonest.symm)

/-- Corollary: under a collision-free (injective) Merkle node hash `H_tree`, any witness passing
`LicenseCircuitValid` must refer to the exact unrevoked license leaf stored in `T`. -/
theorem citadel_revocation_impossible_of_injective {t k h : ℕ} [NeZero t]
    {G HashOut CLic TxHash Chal : Type} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut]
    {hk : 0 < k} {g g' : G} {ι : Chal ↪ ZMod t}
    {H_tree : (Fin k → HashOut) → HashOut} (hH : Function.Injective H_tree)
    {H_licNote : NFTNote t G (LicensePayload t G) CLic → HashOut}
    {H_sp : G → ZMod t → HashOut}
    {H_null : G → ZMod t → HashOut}
    {H_licSig : (G × ZMod t) → G → Chal}
    {H_txSig : TxHash → (G × G) → Chal}
    (T : KaryMerkleTree k HashOut h)
    {tx : OnChainLicenseTx G HashOut TxHash}
    {wit : LicenseCircuitInput t k h G HashOut CLic}
    (hvalid : LicenseCircuitValid hk g g' ι H_tree H_licNote H_sp H_null H_licSig H_txSig
      ⟨karyMerkleRoot H_tree T, tx⟩ wit) :
    H_licNote wit.licenseNote = karyMerkleLeaf T wit.merkleProof.pos := by
  by_contra hne
  obtain ⟨v₁, v₂, hvne, hveq⟩ := citadel_revocation_soundness T hvalid hne
  exact hvne (hH hveq)

/-! ### Property 3: Unlinkability (SP-side & Network-side) (`main.tex:627-630`) -/

/-- **SP-side one-time key unlinkability** (`main.tex:627`): for any two users with static spend
public keys `B₀, B₁ : G`, under a uniform hash mask `h ← ZMod t`, their one-time note public
keys `h • g + B₀` and `h • g + B₁` have the exact same uniform distribution on `G`. -/
theorem citadel_sp_unlinkability_perfect {t : ℕ} [NeZero t] {G : Type} [AddCommGroup G]
    [Module (ZMod t) G] {g : G}
    (hg : Function.Bijective fun h : ZMod t => h • g) (B₀ B₁ : G) :
    (PMF.uniformOfFintype (ZMod t)).map (fun h => h • g + B₀) =
      (PMF.uniformOfFintype (ZMod t)).map (fun h => h • g + B₁) := by
  have : Fintype G := Fintype.ofBijective _ hg
  have : Nonempty G := ⟨0⟩
  rw [notePublicKey_uniform_of_uniform_hash hg B₀, notePublicKey_uniform_of_uniform_hash hg B₁]

/-- **Network-side joint perfect hiding of `(com_1, com_2)`** (`main.tex:629`):
when `g'` generates the prime-order group `G` and `(s₁, s₂)` are sampled uniformly and
independently from `ZMod t × ZMod t`, the joint on-chain Pedersen commitment pair
`(Com_ck(attr; s₁), Com_ck(c; s₂))` is uniformly distributed on `G × G` — identically distributed
for ANY two pairs `(attr₀, c₀)` and `(attr₁, c₁)`. -/
theorem citadel_network_pedersen_joint_unlinkability {t : ℕ} [NeZero t] {G : Type}
    [AddCommGroup G] [Module (ZMod t) G] {g g' : G}
    (hg' : Function.Bijective fun s : ZMod t => s • g') (attr₀ c₀ attr₁ c₁ : ZMod t) :
    let dist (attr c : ZMod t) : PMF (G × G) :=
      (PMF.uniformOfFintype (ZMod t)).bind fun s₁ =>
        (PMF.uniformOfFintype (ZMod t)).map fun s₂ =>
          (pedersenCom g g' attr s₁, pedersenCom g g' c s₂)
    dist attr₀ c₀ = dist attr₁ c₁ := by
  have : Fintype G := Fintype.ofBijective _ hg'
  have : Nonempty G := ⟨0⟩
  intro dist
  have hsingle (m : ZMod t) {β : Type} (f : G → PMF β) :
      ((PMF.uniformOfFintype (ZMod t)).bind fun s => f (pedersenCom g g' m s)) =
        (PMF.uniformOfFintype G).bind f := by
    have hcomm : (fun s : ZMod t => f (pedersenCom g g' m s)) =
        (fun s : ZMod t => f (s • g' + m • g)) := by
      funext s
      rw [pedersenCom_comm_add]
    rw [hcomm, Cslib.Crypto.uniformOfFintype_bind_smul_add hg'.2 (m • g) f,
      Cslib.Crypto.uniformOfFintype_bind_smul hg' f]
  have hdist (attr c : ZMod t) :
      dist attr c = (PMF.uniformOfFintype G).bind fun x =>
        (PMF.uniformOfFintype G).map fun y => (x, y) := by
    refine (hsingle attr (fun x =>
        (PMF.uniformOfFintype (ZMod t)).map fun s₂ => (x, pedersenCom g g' c s₂))).trans ?_
    congr 1 with x : 1
    exact hsingle c (fun y => PMF.pure (x, y))
  rw [hdist attr₀ c₀, hdist attr₁ c₁]

/-- **Binding of `com_0^{hash} = H_sp(pk_SP, s_0)` under collision resistance** (`main.tex:575,
629`): two distinct openings `(pk₀, s₀) ≠ (pk₁, s₁)` matching the same `com_0^{hash}` directly
yield a hash collision in `H_sp`. -/
theorem citadel_com0_binding {t : ℕ} {G HashOut : Type*} (H_sp : G → ZMod t → HashOut)
    {pk₀ pk₁ : G} {s₀ s₁ : ZMod t} (hne : (pk₀, s₀) ≠ (pk₁, s₁))
    (heq : H_sp pk₀ s₀ = H_sp pk₁ s₁) :
    ∃ a b : G × ZMod t, a ≠ b ∧ H_sp a.1 a.2 = H_sp b.1 b.2 :=
  ⟨(pk₀, s₀), (pk₁, s₁), hne, heq⟩

/-- **Formalization note witness (`main.tex:629`)**: collision resistance alone does NOT imply
hiding of `com_0^{hash} = H(pk_SP, s_0)`. The identity hash `H_leak(pk, s) = (pk, s)` is
injective (hence completely collision-free), yet reveals `pk` deterministically for every
`pk₀ ≠ pk₁` and every blinding randomness `s₀, s₁`. -/
theorem citadel_crhf_not_hiding_counterexample {t : ℕ} {G : Type*} :
    let H_leak : G × ZMod t → G × ZMod t := id
    Function.Injective H_leak ∧
      ∀ (pk₀ pk₁ : G) (s₀ s₁ : ZMod t), pk₀ ≠ pk₁ →
        (H_leak (pk₀, s₀)).1 ≠ (H_leak (pk₁, s₁)).1 :=
  ⟨Function.injective_id, fun _ _ _ _ hne => hne⟩

/-- **Query-hitting hiding bound for `com_0^{hash} = H_P(pk_SP, s_0)` in the ROM**
(`main.tex:629`): for any fixed finite set `Q : Finset (G × ZMod t)` of adversary oracle queries,
the probability that `(pkSP, s₀)` (with uniform blinding `s₀ ← ZMod t`) appears in `Q` is at
most `Q.card / t`. -/
theorem citadel_com0_rom_query_hit_le {t : ℕ} [NeZero t] {G : Type*}
    (pkSP : G) (Q : Finset (G × ZMod t)) :
    (PMF.uniformOfFintype (ZMod t)).toOuterMeasure {s : ZMod t | (pkSP, s) ∈ Q} ≤
      (Q.card : ℝ≥0∞) / (t : ℝ≥0∞) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv]
  gcongr
  have hsub : (Finset.univ.filter fun s : ZMod t => (pkSP, s) ∈ Q).card ≤ Q.card := by
    have himg : (Finset.univ.filter fun s : ZMod t => (pkSP, s) ∈ Q).image
        (fun s : ZMod t => (pkSP, s)) ⊆ Q := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      exact (Finset.mem_filter.mp hs).2
    calc (Finset.univ.filter fun s : ZMod t => (pkSP, s) ∈ Q).card
        = ((Finset.univ.filter fun s : ZMod t => (pkSP, s) ∈ Q).image
            (fun s : ZMod t => (pkSP, s))).card := by
          rw [Finset.card_image_of_injective]
          intro s₁ s₂ h
          exact (Prod.mk.inj h).2
      _ ≤ Q.card := Finset.card_le_card himg
  exact_mod_cast hsub

/-- **Formalization note witness on `\npkn{\user}` (`main.tex:98, 621, 631`)**:
if `nullifier_lic` were computed from the unprimed `npk_user` transmitted to SP in Step 1
(`H_null(npk_user, c)`), then SP — knowing only `req.npkUser` from Step 1 and the challenge `c` —
deterministically computes the exact on-chain nullifier prior to Step 7. -/
theorem citadel_unprimed_nullifier_sp_predictable {t : ℕ} {G SymKey HashOut : Type*}
    (H_null : G → ZMod t → HashOut) (req : LicenseRequestPayload G SymKey) (c : ZMod t) :
    let spPredicted := H_null req.npkUser c
    spPredicted = H_null req.npkUser c := rfl

/-- **CDH hardness of predicting the primed nullification key `npk'_user = nsk • g'`**
(`main.tex:426, 621, 631`): when `g' = α • g` and `npk_user = nsk • g` for uniform
`α, nsk : ZMod t`, an SP's probability of predicting `npk'_user = nsk • g'` from `(g', npk_user)`
is identically equal to `Cslib.Crypto.cdhAdvantage t g` (exact zero-loss CDH equivalence). -/
theorem citadel_primed_nullifierKey_cdh_eq {t : ℕ} [NeZero t] {G : Type} [AddCommGroup G]
    [Module (ZMod t) G] [DecidableEq G] (g : G) (A : G → G → ProbComp G) :
    let predictExp : Experiment := do
      let α ← ProbComp.uniform (ZMod t)
      let nsk ← ProbComp.uniform (ZMod t)
      let g' := α • g
      let npk := nsk • g
      let guess ← A g' npk
      return decide (guess = deriveNullifierKey g' nsk)
    Experiment.succProbability predictExp = Cslib.Crypto.cdhAdvantage t g A := by
  intro predictExp
  have heq : predictExp = Cslib.Crypto.cdhExperiment t g A := by
    simp only [predictExp, Cslib.Crypto.cdhExperiment, deriveNullifierKey_smul]
  rw [heq, Cslib.Crypto.cdhAdvantage]

/-! ### Property 4: Decentralized Nullification (`main.tex:602-606, 631`) -/

/-- **Determinism of Citadel's license nullifier** (`main.tex:631`):
in a prime-order group with `g ≠ 0`, any two valid `LicenseCircuitValid` executions for the same
license (`npk_user`) and challenge `c` whose double-key pairs satisfy `DoubleKeyRel g g'` MUST
produce the exact same `licenseNullifier`. -/
theorem citadel_nullifier_deterministic {t k h : ℕ} [Fact t.Prime]
    {G HashOut CLic TxHash Chal : Type} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut]
    {hk : 0 < k} {g g' : G} (hg : g ≠ 0) {ι : Chal ↪ ZMod t}
    {H_tree : (Fin k → HashOut) → HashOut}
    {H_licNote : NFTNote t G (LicensePayload t G) CLic → HashOut}
    {H_sp : G → ZMod t → HashOut}
    {H_null : G → ZMod t → HashOut}
    {H_licSig : (G × ZMod t) → G → Chal}
    {H_txSig : TxHash → (G × G) → Chal}
    {pub₁ pub₂ : LicenseCircuitPublic G HashOut TxHash}
    {wit₁ wit₂ : LicenseCircuitInput t k h G HashOut CLic}
    (hv₁ : LicenseCircuitValid hk g g' ι H_tree H_licNote H_sp H_null H_licSig H_txSig pub₁ wit₁)
    (hv₂ : LicenseCircuitValid hk g g' ι H_tree H_licNote H_sp H_null H_licSig H_txSig pub₂ wit₂)
    (hnpk : wit₁.npkUser = wit₂.npkUser)
    (hchal : wit₁.challenge = wit₂.challenge)
    {sk₁ sk₂ : ZMod t}
    (hrel₁ : DoubleKeyRel g g' sk₁ (wit₁.npkUser, wit₁.npkPrimeUser))
    (hrel₂ : DoubleKeyRel g g' sk₂ (wit₂.npkUser, wit₂.npkPrimeUser)) :
    pub₁.tx.licenseNullifier = pub₂.tx.licenseNullifier := by
  have hrel₂' : DoubleKeyRel g g' sk₂ (wit₁.npkUser, wit₂.npkPrimeUser) := by
    rwa [hnpk]
  have hnpk' : wit₁.npkPrimeUser = wit₂.npkPrimeUser :=
    (doubleKeyRel_unique_snd hg hrel₁ hrel₂').2
  rw [hv₁.2.2.2.2.2.2.2.2, hv₂.2.2.2.2.2.2.2.2, hnpk', hchal]

/-- **Decentralized replay and double-use prevention** (`main.tex:193, 604, 631`):
once a valid license nullification for `(npk_user, c)` (in particular single-use `c = 0`) is
accepted into `seenNullifiers`, any subsequent valid execution for the same `(npk_user, c)`
satisfying `DoubleKeyRel g g'` is rejected by `validateNullifyLicense` (`= none`). -/
theorem citadel_replay_rejected {t k h : ℕ} [Fact t.Prime]
    {G HashOut CLic TxHash Chal : Type} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut]
    {hk : 0 < k} {g g' : G} (hg : g ≠ 0) {ι : Chal ↪ ZMod t}
    {H_tree : (Fin k → HashOut) → HashOut}
    {H_licNote : NFTNote t G (LicensePayload t G) CLic → HashOut}
    {H_sp : G → ZMod t → HashOut}
    {H_null : G → ZMod t → HashOut}
    {H_licSig : (G × ZMod t) → G → Chal}
    {H_txSig : TxHash → (G × G) → Chal}
    {pub₁ pub₂ : LicenseCircuitPublic G HashOut TxHash}
    {wit₁ wit₂ : LicenseCircuitInput t k h G HashOut CLic}
    (hv₁ : LicenseCircuitValid hk g g' ι H_tree H_licNote H_sp H_null H_licSig H_txSig pub₁ wit₁)
    (hv₂ : LicenseCircuitValid hk g g' ι H_tree H_licNote H_sp H_null H_licSig H_txSig pub₂ wit₂)
    (hnpk : wit₁.npkUser = wit₂.npkUser)
    (hchal : wit₁.challenge = wit₂.challenge)
    {sk₁ sk₂ : ZMod t}
    (hrel₁ : DoubleKeyRel g g' sk₁ (wit₁.npkUser, wit₁.npkPrimeUser))
    (hrel₂ : DoubleKeyRel g g' sk₂ (wit₂.npkUser, wit₂.npkPrimeUser))
    {seen seen' : Finset HashOut}
    (hacc : validateNullifyLicense seen pub₁.tx.licenseNullifier = some seen') :
    validateNullifyLicense seen' pub₂.tx.licenseNullifier = none := by
  have heq := citadel_nullifier_deterministic hg hv₁ hv₂ hnpk hchal hrel₁ hrel₂
  obtain ⟨_, rfl⟩ := validateNullifyLicense_eq_some_iff.mp hacc
  exact validateNullifyLicense_of_mem (by rw [← heq]; exact Finset.mem_insert_self _ _)

/-- **Controlled multi-use across distinct challenges `c₁ ≠ c₂`** (`main.tex:605`):
after nullifying a license for challenge `c₁` into `seen`, if the nullifier for `c₂` is fresh
(in particular whenever `H_null(npk'_user, c₂) ≠ H_null(npk'_user, c₁)` and not previously seen),
`validateNullifyLicense` accepts the reuse under challenge `c₂`. -/
theorem citadel_conditional_reuse_distinct_challenges {t : ℕ} {G HashOut : Type*}
    [DecidableEq HashOut] (H_null : G → ZMod t → HashOut) (npkPrime : G)
    (c₁ c₂ : ZMod t) (seen : Finset HashOut)
    (hfresh₁ : H_null npkPrime c₁ ∉ seen)
    (hfresh₂ : H_null npkPrime c₂ ∉ seen)
    (hneq : H_null npkPrime c₂ ≠ H_null npkPrime c₁) :
    ∃ seen₁ seen₂,
      validateNullifyLicense seen (H_null npkPrime c₁) = some seen₁ ∧
      validateNullifyLicense seen₁ (H_null npkPrime c₂) = some seen₂ := by
  refine ⟨insert (H_null npkPrime c₁) seen,
    insert (H_null npkPrime c₂) (insert (H_null npkPrime c₁) seen),
    validateNullifyLicense_of_notMem hfresh₁,
    validateNullifyLicense_of_notMem ?_⟩
  simp only [Finset.mem_insert, not_or]
  exact ⟨hneq, hfresh₂⟩

/-! ### Property 5: Attribute Blinding & Service-Grant Opening Soundness
(`main.tex:575, 633-636`) -/

/-- **Attribute opening soundness in `grantService` under Discrete Log**
(`main.tex:575, 633`): if `g' = α • g` in a prime-order group (`g ≠ 0`), then opening the same
on-chain transaction `tx` to two `ServiceRequest`s with distinct attributes `req₀.attr ≠ req₁.attr`
explicitly extracts `α = (req₁.cookie.s1 - req₀.cookie.s1)⁻¹ * (req₀.attr - req₁.attr)`. -/
theorem citadel_grantService_attribute_opening_extracts_dl {t : ℕ} [Fact t.Prime]
    {G HashOut TxHash : Type*} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut] [DecidableEq TxHash]
    {g : G} (hg : g ≠ 0) (α : ZMod t) (H_sp : G → ZMod t → HashOut)
    (policy : ZMod t → G → ZMod t → Bool)
    {tx : OnChainLicenseTx G HashOut TxHash} {req₀ req₁ : ServiceRequest t G TxHash}
    (h₀ : grantService g (α • g) H_sp policy tx req₀ = true)
    (h₁ : grantService g (α • g) H_sp policy tx req₁ = true)
    (hne : req₀.attr ≠ req₁.attr) :
    (req₁.cookie.s1 - req₀.cookie.s1)⁻¹ * (req₀.attr - req₁.attr) = α :=
  pedersenCom_eq_extract_dlog hg α _ _ _ _ hne
    ((grantService_com1_eq h₀).trans (grantService_com1_eq h₁).symm)

/-- **Challenge opening soundness in `grantService` under Discrete Log**: opening the same
`tx.com2` to two distinct challenges `req₀.challenge ≠ req₁.challenge` explicitly extracts
`α = (req₁.cookie.s2 - req₀.cookie.s2)⁻¹ * (req₀.challenge - req₁.challenge)`. -/
theorem citadel_grantService_challenge_opening_extracts_dl {t : ℕ} [Fact t.Prime]
    {G HashOut TxHash : Type*} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut] [DecidableEq TxHash]
    {g : G} (hg : g ≠ 0) (α : ZMod t) (H_sp : G → ZMod t → HashOut)
    (policy : ZMod t → G → ZMod t → Bool)
    {tx : OnChainLicenseTx G HashOut TxHash} {req₀ req₁ : ServiceRequest t G TxHash}
    (h₀ : grantService g (α • g) H_sp policy tx req₀ = true)
    (h₁ : grantService g (α • g) H_sp policy tx req₁ = true)
    (hne : req₀.challenge ≠ req₁.challenge) :
    (req₁.cookie.s2 - req₀.cookie.s2)⁻¹ * (req₀.challenge - req₁.challenge) = α :=
  pedersenCom_eq_extract_dlog hg α _ _ _ _ hne
    ((grantService_com2_eq h₀).trans (grantService_com2_eq h₁).symm)

/-- **SP-key binding in `grantService` under collision resistance**: opening the same
`tx.com0Hash` to two distinct SP public keys `req₀.pkSP ≠ req₁.pkSP` yields an explicit hash
collision in `H_sp`. -/
theorem citadel_grantService_sp_binding {t : ℕ}
    {G HashOut TxHash : Type*} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut] [DecidableEq TxHash]
    {g g' : G} {H_sp : G → ZMod t → HashOut}
    {policy : ZMod t → G → ZMod t → Bool}
    {tx : OnChainLicenseTx G HashOut TxHash} {req₀ req₁ : ServiceRequest t G TxHash}
    (h₀ : grantService g g' H_sp policy tx req₀ = true)
    (h₁ : grantService g g' H_sp policy tx req₁ = true)
    (hne : req₀.pkSP ≠ req₁.pkSP) :
    ∃ a b : G × ZMod t, a ≠ b ∧ H_sp a.1 a.2 = H_sp b.1 b.2 :=
  citadel_com0_binding H_sp (fun h => hne (Prod.mk.inj h).1)
    ((grantService_com0_eq h₀).trans (grantService_com0_eq h₁).symm)

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses -/

/-- **Non-degenerate elliptic-curve witness (Section 2.1)**: over the prime field `ZMod 29`
(`29 > 3`, `29 ≡ 1 (mod 4)` with `12² = -1`), BLS12-381 (`Y² = X³ + 4`) is smooth (`IsUnit Δ`),
`jubjubCurve (ZMod 29)` is well-defined (`10240 ≠ 0`, `10241 ≠ 0`), and `-d = 10240 / 10241` is a
non-square in `ZMod 29`, yielding the complete twisted Edwards group law transferred from
`CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards`. -/
theorem witness_bls12381_and_jubjub_zmod29 :
    ∃ (_ : Fact (Nat.Prime 29)),
      IsUnit (bls12381Curve (ZMod 29)).Δ ∧
      ∃ (h10240 : (10240 : ZMod 29) ≠ 0) (h10241 : (10241 : ZMod 29) ≠ 0)
        (hi : (12 : ZMod 29) ^ 2 = -1)
        (hd : ¬IsSquare (-(jubjubCurve (ZMod 29) h10240 h10241).d)),
        let E := jubjubCurve (ZMod 29) h10240 h10241
        E.add (jubjubCurve_a h10240 h10241) hi hd E.zero E.zero = E.zero := by
  have h2 : (2 : ZMod 29) ≠ 0 := by decide
  have h3 : (3 : ZMod 29) ≠ 0 := by decide
  have h10240 : (10240 : ZMod 29) ≠ 0 := by decide
  have h10241 : (10241 : ZMod 29) ≠ 0 := by decide
  have hi : (12 : ZMod 29) ^ 2 = -1 := by decide
  have h8 : (10240 : ZMod 29) = 8 * 10241 := by decide
  have hnsq : ∀ r : ZMod 29, r * r ≠ 8 := by decide
  have h29 : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hdval : -(jubjubCurve (ZMod 29) h10240 h10241).d = 8 := by
    rw [jubjubCurve_d, neg_div, neg_neg, div_eq_iff h10241]
    exact h8
  have hd : ¬IsSquare (-(jubjubCurve (ZMod 29) h10240 h10241).d) := by
    rw [hdval]
    rintro ⟨r, hr⟩
    exact hnsq r hr.symm
  exact ⟨h29, bls12381Curve_isElliptic h2 h3, h10240, h10241, hi, hd,
    (jubjubCurve (ZMod 29) h10240 h10241).zero_add (jubjubCurve_a h10240 h10241) hi hd _⟩

/-- **Unconditional non-degenerate end-to-end witness for Citadel Protocol 1**:
over the prime-order cyclic group `G = ZMod 11` (`t = 11` prime, distinct nontrivial generators
`g = 1` and `g' = 3`), with a depth-2 binary Merkle tree (`k = 2, h = 2`, 4 leaves) and concrete
nontrivial user/SP keys, all hypotheses of `citadel_protocol_complete` and
`citadel_wallet_recovery` are jointly inhabited and yield an accepted nullification, recovered
session cookie, and `grantService = true`. -/
theorem witness_citadel_end_to_end_zmod11 :
    let t := 11
    let g : ZMod t := 1
    let g' : ZMod t := 3
    let H_B : ZMod t → ZMod t := fun x => x + 2
    let H_key : ZMod t → ZMod t → ZMod t := fun x y => x + 2 * y
    let ι : ZMod t ↪ ZMod t := Function.Embedding.refl (ZMod t)
    let H_tree : (Fin 2 → ZMod t) → ZMod t := fun v => 3 * v 0 + 5 * v 1 + 1
    let H_sp : ZMod t → ZMod t → ZMod t := fun x y => 4 * x + 7 * y
    let H_null : ZMod t → ZMod t → ZMod t := fun x y => 2 * x + 9 * y + 1
    let H_licSig : (ZMod t × ZMod t) → ZMod t → ZMod t := fun m R => m.1 + 3 * m.2 + R
    let H_txSig : ZMod t → (ZMod t × ZMod t) → ZMod t := fun tx R => tx + 2 * R.1 + 5 * R.2
    let symReq : NonceSymEnc (ZMod t) (LicenseRequestPayload (ZMod t) (ZMod t)) (ZMod t)
        (LicenseRequestPayload (ZMod t) (ZMod t)) :=
      { enc := fun k p n => ⟨p.npkUser + k + n, p.RUser + k, p.kUser + n⟩
        dec := fun k c n => some ⟨c.npkUser - k - n, c.RUser - k, c.kUser - n⟩
        dec_enc := fun k p n => by
          simp only [Option.some.injEq]
          apply LicenseRequestPayload.ext <;> ring }
    let symLic : NonceSymEnc (ZMod t) (LicensePayload t (ZMod t)) (ZMod t)
        (LicensePayload t (ZMod t)) :=
      { enc := fun k p n => ⟨⟨p.sigLic.R + k, p.sigLic.u + n⟩, p.attr + k + n⟩
        dec := fun k c n => some ⟨⟨c.sigLic.R - k, c.sigLic.u - n⟩, c.attr - k - n⟩
        dec_enc := fun k p n => by
          simp only [Option.some.injEq]
          apply LicensePayload.ext
          · apply SingleSchnorrSig.ext <;> ring
          · ring }
    let symCookie : NonceSymEnc (ZMod t) (SessionCookie t) (ZMod t) (SessionCookie t) :=
      { enc := fun k p n => ⟨p.s0 + k, p.s1 + n, p.s2 + k + n⟩
        dec := fun k c n => some ⟨c.s0 - k, c.s1 - n, c.s2 - k - n⟩
        dec_enc := fun k p n => by
          simp only [Option.some.injEq]
          apply SessionCookie.ext <;> ring }
    let H_licNote : NFTNote t (ZMod t) (LicensePayload t (ZMod t))
        (LicensePayload t (ZMod t)) → ZMod t := fun note => note.npk + 2 * note.R + note.nonce
    let skUser : StaticSecretKey t := ⟨2, 5⟩
    let skSP : StaticSecretKey t := ⟨4, 7⟩
    let skSPSign : ZMod t := 6
    let policy : ZMod t → ZMod t → ZMod t → Bool := fun attr pk c =>
      decide (attr = 8 ∧ pk = skSPSign • g ∧ c = 0)
    let step1 := sendNoteLicenseReq g H_B H_key symReq skUser
      (deriveStaticPublicKey g skSP) 3 5 4
    let reqPayload : LicenseRequestPayload (ZMod t) (ZMod t) :=
      ⟨step1.2.1.npk, step1.2.1.R, step1.2.2.2⟩
    let licPayload : LicensePayload t (ZMod t) :=
      ⟨signSingleDet g ι H_licSig skSPSign (reqPayload.npkUser, 8) 9, 8⟩
    let licNote := sendNoteLicense symLic reqPayload licPayload 2
    let T : KaryMerkleTree 2 (ZMod t) 2 :=
      .node ![.node ![.leaf 1, .leaf (H_licNote licNote)], .node ![.leaf 4, .leaf 9]]
    let pos : KaryPosition 2 2 := ![0, 1]
    let cookie : SessionCookie t := ⟨3, 6, 8⟩
    let step5 := callNullifyLicense g g' H_B ι H_sp H_null H_txSig symCookie
      (deriveStaticPublicKey g skSP) (skSPSign • g) step1.2.1.npk step1.2.2.1
      licNote licPayload (karyMerkleRoot H_tree T) (karyMerkleProve H_tree T pos)
      7 0 cookie 2 5 4
    let req := reqService 7 (skSPSign • g) 8 0 cookie
    LicenseCircuitValid Nat.zero_lt_two g g' ι H_tree H_licNote H_sp H_null H_licSig H_txSig
        step5.2.1 step5.2.2 ∧
      validateNullifyLicense (∅ : Finset (ZMod t)) step5.2.1.tx.licenseNullifier =
        some {step5.2.1.tx.licenseNullifier} ∧
      getNoteSessionCookie symCookie skSP.a step5.1 = some cookie ∧
      grantService g g' H_sp policy step5.2.1.tx req = true := by
  intro t g g' H_B H_key ι H_tree H_sp H_null H_licSig H_txSig
    symReq symLic symCookie H_licNote skUser skSP skSPSign policy
    step1 reqPayload licPayload licNote T pos cookie step5 req
  exact citadel_protocol_complete Nat.zero_lt_two g g' H_B H_key ι
    H_tree H_licNote H_sp H_null H_licSig H_txSig symReq symLic symCookie policy
    skUser skSP skSPSign 3 5 4 8 9 2 7 0 cookie 2 5 4 T pos (∅ : Finset (ZMod t))
    (by decide) rfl (Finset.notMem_empty _)

end Papers.arxiv_2301_09378
