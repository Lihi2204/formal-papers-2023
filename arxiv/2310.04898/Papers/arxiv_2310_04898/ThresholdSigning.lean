module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Grierson, William J Buchanan, Craig
   Thomson, Baraq Ghaleb, Leandros Maglaras, Chris Eckl, "Scalable Multi-domain Trust
   Infrastructures for Segmented Networks", arXiv:2310.04898, https://arxiv.org/abs/2310.04898.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2310_04898.CurvesAndSignatures
public import Papers.arxiv_2310_04898.DistributedKeyGen

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Protocol 2: FROST-EdDSA Threshold Signing and Multi-Domain Trust Overlays (Sections 3.1 & 3.3)

Formalizes the multi-domain trust overlay model (Section 3.1, `main.tex:145–154`) and
Protocol 2: FROST-EdDSA Threshold Signing (Section 3.3, `main.tex:196–237`) of Grierson et al.,
*Scalable Multi-domain Trust Infrastructures for Segmented Networks* (`arXiv:2310.04898`):

1. **FROST-EdDSA Two-Round Signing** (`main.tex:202–237`):
   - Round 1 single-use nonce pairs `(a_ℓ, b_ℓ)` and commitments `(A_ℓ, B_ℓ) = (a_ℓ • g, b_ℓ • g)`.
   - Round 2 binding factors `β_ℓ = H₁(ℓ, m, n)`, effective signer commitments
     `R_ℓ = A_ℓ + β_ℓ • B_ℓ`, group commitment `R = ∑ R_ℓ`, challenge `c = H₂(R, pk, m)`,
     response shares `z_ℓ = a_ℓ + b_ℓ * β_ℓ + λ_ℓ * sk_ℓ * c`, partial verification
     `z_ℓ • g = R_ℓ + (c * λ_ℓ) • pk_ℓ`, and signature aggregation `σ = (R, ∑ z_ℓ)`.
2. **Main Threshold-Signing Theorems**:
   - `frost_partialVerify_complete` & `frost_partialVerify_sound`: completeness and share
     uniqueness (`g ≠ 0`) of partial signature verification.
   - `frost_aggregate_verifies_eddsa`: any verified set of partial responses aggregates to a
     valid standard Section 2.1 EdDSA signature (`eddsaVerify`).
   - `frost_end_to_end_dkg_signing_verifies_eddsa`: end-to-end composition of Protocol 1 (DKG)
     and Protocol 2 (Signing) over any authorized signing subset `S`, producing a valid EdDSA
     signature under `dkgGroupPublicKey`.
   - `frost_identifiable_abort` (`main.tex:143, 233`): any invalid aggregated signature identifies
     at least one signer failing partial verification.
   - `frost_binding_mismatch_rejects` (`main.tex:200`): binding factors prevent reusing a response
     share across mismatched binding values whenever `b_ℓ ≠ 0`.
   - `frost_partialVerify_literal_mul_counterexample`: concrete counterexample to the
     multiplicative notation slip `G · z_ℓ = R_ℓ · pk_ℓ · c · λ_ℓ` in `main.tex:233`.
3. **Multi-Domain Trust Overlays** (`main.tex:145–154`): overlapping trust domains (`TrustOverlay`)
   supporting independent per-domain DKG/EdDSA signing (`trustOverlay_domain_end_to_end_eddsa`)
   and threshold secrecy (`trustOverlay_domain_privacy`).
4. **Non-Vacuity Witness** (`frost_t3_n4_nonvacuity_witness`): concrete `(3, 4)` threshold
   instance over `𝔽₇` matching Table 1 Row 1 (`main.tex:273`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_04898

open Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Protocol 2: FROST-EdDSA Threshold Signing (`main.tex:202–237`) -/

section ThresholdSigning

variable {q : ℕ} [Fact q.Prime] {Party G M : Type*}
  [AddCommGroup G] [Module (ZMod q) G]

/-- Single-use nonce pair `(a_ℓ, b_ℓ)` sampled by signer `P_ℓ` in Protocol 2 Round 1 Step 1
(`main.tex:206`). -/
@[ext]
structure SigningNonce (q : ℕ) where
  /-- First single-use nonce `a_ℓ`. -/
  a : ZMod q
  /-- Second single-use nonce `b_ℓ` bound to `(m, n)` via `β_ℓ`. -/
  b : ZMod q

/-- Public nonce commitment pair `(A_ℓ, B_ℓ)` published by signer `P_ℓ` in Protocol 2 Round 1
(`main.tex:206–209`). -/
@[ext]
structure NonceCommitment (G : Type*) where
  /-- Commitment `A_ℓ = a_ℓ • g`. -/
  A : G
  /-- Commitment `B_ℓ = b_ℓ • g`. -/
  B : G

/-- Round 1 commitment generation (`main.tex:206`): maps `(a_ℓ, b_ℓ)` to `(a_ℓ • g, b_ℓ • g)`. -/
def nonceCommit (g : G) (n : SigningNonce q) : NonceCommitment G :=
  ⟨n.a • g, n.b • g⟩

/-- The `A`-component of `nonceCommit g n` is `n.a • g`. -/
@[simp] theorem nonceCommit_A (g : G) (n : SigningNonce q) :
    (nonceCommit g n).A = n.a • g := by
  rfl

/-- The `B`-component of `nonceCommit g n` is `n.b • g`. -/
@[simp] theorem nonceCommit_B (g : G) (n : SigningNonce q) :
    (nonceCommit g n).B = n.b • g := by
  rfl

/-- Round 2 Step 2 / 4.a (`main.tex:218, 227`): binding factor `β_ℓ = H₁(ℓ, m, n)`. -/
def frostBindingValue {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (m : M) (commits : S → NonceCommitment G) (l : S) : ZMod q :=
  H₁ l.1 m commits

/-- Round 2 Step 4.a (`main.tex:227`): signer `P_ℓ`'s bound commitment `R_ℓ = A_ℓ + β_ℓ • B_ℓ`. -/
def frostSignerCommitment {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (m : M) (commits : S → NonceCommitment G) (l : S) : G :=
  (commits l).A + frostBindingValue H₁ m commits l • (commits l).B

/-- Round 2 Step 2 / 4.b (`main.tex:218, 230`, summing over all participants `ℓ ∈ S`):
group commitment `R = ∑_{ℓ ∈ S} R_ℓ`. -/
def frostGroupCommitment {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (m : M) (commits : S → NonceCommitment G) : G :=
  ∑ l : S, frostSignerCommitment H₁ m commits l

/-- `frostGroupCommitment` is the sum of per-signer commitments over `S`. -/
theorem frostGroupCommitment_eq {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (m : M) (commits : S → NonceCommitment G) :
    frostGroupCommitment H₁ m commits = ∑ l : S, frostSignerCommitment H₁ m commits l := by
  rfl

/-- Round 2 Step 2 / 4.b (`main.tex:218, 230`): EdDSA signature challenge `c = H₂(R, pk, m)`. -/
def frostChallenge {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q)
    (pk : G) (m : M) (commits : S → NonceCommitment G) : ZMod q :=
  H₂ (frostGroupCommitment H₁ m commits) pk m

/-- `frostChallenge` equals `H₂ (frostGroupCommitment H₁ m commits) pk m`. -/
theorem frostChallenge_eq {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q)
    (pk : G) (m : M) (commits : S → NonceCommitment G) :
    frostChallenge H₁ H₂ pk m commits = H₂ (frostGroupCommitment H₁ m commits) pk m := by
  rfl

/-- Round 2 Step 4.d (`main.tex:236`): aggregates individual responses into the EdDSA signature
`σ = (R, ∑_{ℓ ∈ S} z_ℓ)`. -/
def frostAggregateSignature {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (m : M) (commits : S → NonceCommitment G) (z : S → ZMod q) : G × ZMod q :=
  (frostGroupCommitment H₁ m commits, ∑ l : S, z l)

/-- `frostAggregateSignature` equals `(frostGroupCommitment H₁ m commits, ∑ l : S, z l)`. -/
theorem frostAggregateSignature_eq {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (m : M) (commits : S → NonceCommitment G) (z : S → ZMod q) :
    frostAggregateSignature H₁ m commits z = (frostGroupCommitment H₁ m commits, ∑ l : S, z l) := by
  rfl

section WithFintype

variable [Fintype Party]

/-- Lagrange interpolation coefficient `λ_ℓ` at `0` for signer `l ∈ S` (`main.tex:221`),
directly reusing `Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero`. -/
noncomputable def frostLagrangeCoeff (params : Shamir.Params (ZMod q) Party)
    (S : Finset Party) (l : S) : ZMod q :=
  Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) l

/-- `frostLagrangeCoeff` equals `Shamir.Polynomial.lagrangeWeightAtZero`. -/
theorem frostLagrangeCoeff_eq (params : Shamir.Params (ZMod q) Party)
    (S : Finset Party) (l : S) :
    frostLagrangeCoeff params S l =
      Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) l := by
  rfl

/-- Round 2 Step 3 (`main.tex:221`): signer `P_ℓ`'s response share
`z_ℓ = a_ℓ + b_ℓ * β_ℓ + λ_ℓ * sk_ℓ * c`. -/
noncomputable def frostResponseShare (params : Shamir.Params (ZMod q) Party) {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q)
    (pk : G) (m : M) (commits : S → NonceCommitment G)
    (l : S) (nonce : SigningNonce q) (sk_l : ZMod q) : ZMod q :=
  nonce.a + nonce.b * frostBindingValue H₁ m commits l +
    frostLagrangeCoeff params S l * sk_l * frostChallenge H₁ H₂ pk m commits

/-- Repaired Round 2 Step 4.c (`main.tex:233`, using additive group notation matching lines
218, 227, and 230): verifies `z_ℓ • g = R_ℓ + (c * λ_ℓ) • pk_ℓ`. -/
def frostPartialVerify (params : Shamir.Params (ZMod q) Party) (g : G) {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q)
    (pk : G) (m : M) (commits : S → NonceCommitment G)
    (l : S) (pk_l : G) (z_l : ZMod q) : Prop :=
  z_l • g = frostSignerCommitment H₁ m commits l +
    (frostChallenge H₁ H₂ pk m commits * frostLagrangeCoeff params S l) • pk_l

/-- Characterization of `frostPartialVerify`. -/
theorem frostPartialVerify_iff (params : Shamir.Params (ZMod q) Party) (g : G) {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q)
    (pk : G) (m : M) (commits : S → NonceCommitment G)
    (l : S) (pk_l : G) (z_l : ZMod q) :
    frostPartialVerify params g H₁ H₂ pk m commits l pk_l z_l ↔
      z_l • g = frostSignerCommitment H₁ m commits l +
        (frostChallenge H₁ H₂ pk m commits * frostLagrangeCoeff params S l) • pk_l := by
  rfl

/-- Completeness of Protocol 2 partial signature verification (`main.tex:221–233`): every honest
signer's response share passes `frostPartialVerify`. -/
theorem frost_partialVerify_complete (params : Shamir.Params (ZMod q) Party) (g : G)
    {S : Finset Party} (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (pk : G) (m : M) (commits : S → NonceCommitment G)
    (l : S) (nonce : SigningNonce q) (sk_l : ZMod q)
    (hcomm : commits l = nonceCommit g nonce) :
    frostPartialVerify params g H₁ H₂ pk m commits l (sk_l • g)
      (frostResponseShare params H₁ H₂ pk m commits l nonce sk_l) := by
  rw [frostPartialVerify_iff]
  dsimp only [frostResponseShare, frostSignerCommitment]
  rw [hcomm, nonceCommit_A, nonceCommit_B]
  rw [add_smul, add_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    rw [mul_comm]
  · congr 1
    ring

/-- Soundness / uniqueness of partial response shares: when `g ≠ 0`, a response share `z_l`
passes `frostPartialVerify` against honest commitments and verification share `sk_l • g` if and
only if it equals the honest response share. -/
theorem frost_partialVerify_sound (params : Shamir.Params (ZMod q) Party) (g : G) (hg : g ≠ 0)
    {S : Finset Party} (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (pk : G) (m : M) (commits : S → NonceCommitment G)
    (l : S) (nonce : SigningNonce q) (sk_l z_l : ZMod q)
    (hcomm : commits l = nonceCommit g nonce) :
    frostPartialVerify params g H₁ H₂ pk m commits l (sk_l • g) z_l ↔
      z_l = frostResponseShare params H₁ H₂ pk m commits l nonce sk_l := by
  constructor
  · intro hver
    have hhon := frost_partialVerify_complete params g H₁ H₂ pk m commits l nonce sk_l hcomm
    rw [frostPartialVerify_iff] at hver hhon
    have hsub : (z_l - frostResponseShare params H₁ H₂ pk m commits l nonce sk_l) • g = 0 := by
      rw [sub_smul, hver, hhon, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)
  · rintro rfl
    exact frost_partialVerify_complete params g H₁ H₂ pk m commits l nonce sk_l hcomm

/-- **EdDSA Verification of Aggregated Threshold Signatures** (`main.tex:196–237`): if the
verification shares of `S` Lagrange-interpolate to `pk` and every partial response `z_ℓ` passes
`frostPartialVerify`, then the aggregated signature `(R, ∑ z_ℓ)` satisfies standard Section 2.1
`eddsaVerify`. -/
theorem frost_aggregate_verifies_eddsa (params : Shamir.Params (ZMod q) Party) (g : G)
    {S : Finset Party} (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (pk : G) (m : M) (commits : S → NonceCommitment G)
    (pkShare : S → G) (z : S → ZMod q)
    (hpk : ∑ l : S, frostLagrangeCoeff params S l • pkShare l = pk)
    (hver : ∀ l : S, frostPartialVerify params g H₁ H₂ pk m commits l (pkShare l) (z l)) :
    eddsaVerify g H₂ pk (frostAggregateSignature H₁ m commits z) m := by
  rw [frostAggregateSignature, eddsaVerify_iff, Finset.sum_smul]
  calc ∑ l : S, z l • g
      = ∑ l : S, (frostSignerCommitment H₁ m commits l +
          (frostChallenge H₁ H₂ pk m commits * frostLagrangeCoeff params S l) • pkShare l) := by
        refine Finset.sum_congr rfl fun l _ => (frostPartialVerify_iff ..).mp (hver l)
    _ = (∑ l : S, frostSignerCommitment H₁ m commits l) +
          ∑ l : S, frostChallenge H₁ H₂ pk m commits •
            (frostLagrangeCoeff params S l • pkShare l) := by
        rw [Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun l _ => mul_smul _ _ _
    _ = frostGroupCommitment H₁ m commits +
          H₂ (frostGroupCommitment H₁ m commits) pk m • pk := by
        rw [← Finset.smul_sum, hpk]
        rfl

/-- **End-to-End Protocol 1 (DKG) + Protocol 2 (Threshold Signing) Correctness**
(`main.tex:156–237`): given honest DKG inputs `inps` and any authorized signing coalition `S`
(`params.threshold + 1 ≤ S.card`) with honest nonce commitments, the resulting aggregated
threshold signature passes standard Section 2.1 EdDSA verification under `dkgGroupPublicKey g inps`
without any participant reconstructing `dkgGroupSecret inps`. -/
theorem frost_end_to_end_dkg_signing_verifies_eddsa (params : Shamir.Params (ZMod q) Party)
    (g : G) (inps : Party → DKGPartyInput params)
    {S : Finset Party} (hS : Shamir.authorized params S)
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (m : M) (nonces : S → SigningNonce q) :
    let commits : S → NonceCommitment G := fun l => nonceCommit g (nonces l)
    let pk := dkgGroupPublicKey g inps
    let z : S → ZMod q := fun l =>
      frostResponseShare params H₁ H₂ pk m commits l (nonces l)
        (dkgSigningShare params inps l.1)
    eddsaVerify g H₂ pk (frostAggregateSignature H₁ m commits z) m := by
  dsimp only
  refine frost_aggregate_verifies_eddsa params g H₁ H₂ (dkgGroupPublicKey g inps) m
    (fun l => nonceCommit g (nonces l))
    (fun l => dkgVerificationShare params g inps l.1) _ ?_ ?_
  · exact dkg_sum_lagrange_verificationShares params g inps hS
  · intro l
    rw [dkgVerificationShare_eq]
    exact frost_partialVerify_complete params g H₁ H₂ (dkgGroupPublicKey g inps) m
      (fun i => nonceCommit g (nonces i)) l (nonces l) (dkgSigningShare params inps l.1) rfl

/-- **Identifiable Abort / Malicious Participant Detection** (`main.tex:143, 233`): if the
aggregated signature fails EdDSA verification while the verification shares interpolate to `pk`,
then at least one signer in `S` failed partial verification `frostPartialVerify`. -/
theorem frost_identifiable_abort (params : Shamir.Params (ZMod q) Party) (g : G)
    {S : Finset Party} (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (pk : G) (m : M) (commits : S → NonceCommitment G)
    (pkShare : S → G) (z : S → ZMod q)
    (hpk : ∑ l : S, frostLagrangeCoeff params S l • pkShare l = pk)
    (hfail : ¬eddsaVerify g H₂ pk (frostAggregateSignature H₁ m commits z) m) :
    ∃ l : S, ¬frostPartialVerify params g H₁ H₂ pk m commits l (pkShare l) (z l) := by
  by_contra hall
  push Not at hall
  exact hfail (frost_aggregate_verifies_eddsa params g H₁ H₂ pk m commits pkShare z hpk hall)

/-- **Binding Sensitivity** (`main.tex:200`): a response share computed with binding factor `β`
and nonzero binding nonce `b ≠ 0` cannot verify against a different binding factor `β' ≠ β`
under the same challenge `c` and nonce commitment `(a • g, b • g)` when `g ≠ 0`. -/
theorem frost_binding_mismatch_rejects (g : G) (hg : g ≠ 0)
    (nonce : SigningNonce q) (hb : nonce.b ≠ 0)
    (β β' c lam sk : ZMod q) (hβ : β ≠ β') :
    (nonce.a + nonce.b * β + lam * sk * c) • g ≠
      (nonce.a • g + β' • (nonce.b • g)) + (c * lam) • (sk • g) := by
  intro heq
  have hsub : ((β - β') * nonce.b) • g = 0 := by
    have h1 : (nonce.a + nonce.b * β + lam * sk * c) • g =
        (nonce.a + β' * nonce.b + c * lam * sk) • g := by
      simpa only [add_smul, smul_smul, add_assoc] using heq
    have h2 : ((nonce.a + nonce.b * β + lam * sk * c) -
        (nonce.a + β' * nonce.b + c * lam * sk)) • g = 0 := by
      rw [sub_smul, h1, sub_self]
    convert h2 using 2
    ring
  have hzero : (β - β') * nonce.b = 0 := (smul_eq_zero.mp hsub).resolve_right hg
  exact mul_ne_zero (sub_ne_zero.mpr hβ) hb hzero

/-- Concrete counterexample to the literal multiplicative notation in `main.tex:233`
(`G · z_ℓ = R_ℓ · pk_ℓ · c · λ_ℓ` instead of `z_ℓ • G = R_ℓ + (c * λ_ℓ) • pk_ℓ`):
over `𝔽₅` with `g = 1`, `a = 1`, `b = 0`, `sk = 1`, `λ = 1`, `c = 1`, the honest share has
`z = 2` and `R = 1`, so `z * g = 2 ≠ 1 = R * pk * c * λ` whereas the additive verification
`z • g = R + (c * λ) • pk` holds. -/
theorem frost_partialVerify_literal_mul_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let g : ZMod 5 := 1
    let a : ZMod 5 := 1
    let sk : ZMod 5 := 1
    let lam : ZMod 5 := 1
    let c : ZMod 5 := 1
    let R : ZMod 5 := a • g
    let pk : ZMod 5 := sk • g
    let z : ZMod 5 := a + lam * sk * c
    z * g ≠ R * pk * c * lam ∧ z • g = R + (c * lam) • pk := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide, by decide⟩

end WithFintype

end ThresholdSigning

/-! ### 2. Multi-Domain Trust Overlays (`main.tex:145–154`, Figure 1) -/

/-- A multi-domain trust overlay (`main.tex:145–154`, Figure 1): a segmented network of nodes
organized into (possibly overlapping) trust domains, each carrying its own threshold and Shamir
evaluation parameters. -/
structure TrustOverlay (q : ℕ) [Fact q.Prime] (Node Domain : Type*) [DecidableEq Node] where
  /-- The finite subset of network nodes participating in each trust domain. -/
  members : Domain → Finset Node
  /-- Threshold and distinct nonzero evaluation points for each trust domain. -/
  params : ∀ d : Domain, Shamir.Params (ZMod q) (members d)

section TrustOverlays

variable {q : ℕ} [Fact q.Prime]

/-- Independent leaderless EdDSA signing per trust domain (`main.tex:147`): every domain `d` in
a multi-domain overlay executes Protocol 1 + Protocol 2 independently and produces a valid EdDSA
signature under its own domain public key, even when nodes overlap across multiple domains. -/
theorem trustOverlay_domain_end_to_end_eddsa {Node Domain G M : Type*}
    [DecidableEq Node] [AddCommGroup G] [Module (ZMod q) G]
    (overlay : TrustOverlay q Node Domain) (d : Domain) (g : G)
    (inps : overlay.members d → DKGPartyInput (overlay.params d))
    {S : Finset (overlay.members d)} (hS : Shamir.authorized (overlay.params d) S)
    (H₁ : overlay.members d → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (m : M) (nonces : S → SigningNonce q) :
    let commits : S → NonceCommitment G := fun l => nonceCommit g (nonces l)
    let pk := dkgGroupPublicKey g inps
    let z : S → ZMod q := fun l =>
      frostResponseShare (overlay.params d) H₁ H₂ pk m commits l (nonces l)
        (dkgSigningShare (overlay.params d) inps l.1)
    eddsaVerify g H₂ pk (frostAggregateSignature H₁ m commits z) m :=
  frost_end_to_end_dkg_signing_verifies_eddsa (overlay.params d) g inps hS H₁ H₂ m nonces

/-- Per-domain threshold secrecy in a multi-domain overlay (`main.tex:147`): any unauthorized
coalition `I` within domain `d` (`I.card ≤ (overlay.params d).threshold`) observes uniformly
distributed signing shares independent of domain `d`'s group secret whenever at least one member
`h` of domain `d` samples uniform DKG tail randomness. -/
theorem trustOverlay_domain_privacy {Node Domain : Type*} [DecidableEq Node]
    (overlay : TrustOverlay q Node Domain) (d : Domain)
    (I : Finset (overlay.members d)) (hI : I.card ≤ (overlay.params d).threshold)
    (h : overlay.members d) (secrets : overlay.members d → ZMod q)
    (otherTail : overlay.members d → Shamir.Randomness (overlay.params d)) :
    (Cslib.Probability.PMF.uniformOfFintype (Shamir.Randomness (overlay.params d))).map
        (fun rh (i : I) =>
          ∑ j : overlay.members d,
            Shamir.share (overlay.params d) (if j = h then rh else otherTail j) (secrets j) i) =
      Cslib.Probability.PMF.uniformOfFintype (I → ZMod q) :=
  dkg_unauthorized_view_uniform_of_honest_party (overlay.params d) I hI h secrets otherTail

end TrustOverlays

/-! ### 3. Concrete Non-Degenerate `(t = 3, n = 4)` Witness (Table 1 Row 1, `main.tex:273`) -/

/-- Unconditional non-degenerate joint-hypothesis witness matching Table 1 Row 1 (`t = 3, n = 4`,
`main.tex:273`) over `𝔽₇`: constructs a genuine 4-participant `(3, 4)` threshold instance with
distinct evaluation points `1, 2, 3, 4 ∈ 𝔽₇`, nontrivial degree-2 polynomials, nonzero group
secret, strict 3-party signing set `S = {0, 1, 2}`, and verifies simultaneously that:
1. All 4 Protocol 1 PoKs pass `dkgPokVerify`.
2. All 16 pairwise Protocol 1 shares pass `dkgShareVerify`.
3. `S` is a strict authorized signing subset (`S.card = 3 < 4`).
4. All 3 signers pass `frostPartialVerify`.
5. The aggregated signature passes standard Section 2.1 `eddsaVerify`.
6. Two overlapping trust domains over 5 nodes instantiate `TrustOverlay` with nonempty overlap. -/
theorem frost_t3_n4_nonvacuity_witness :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (params : Shamir.Params (ZMod 7) (Fin 4))
      (inps : Fin 4 → DKGPartyInput params)
      (S : Finset (Fin 4))
      (nonces : S → SigningNonce 7)
      (H_pok : Fin 4 → Unit → ZMod 7 → ZMod 7 → ZMod 7)
      (H₁ : Fin 4 → Unit → (S → NonceCommitment (ZMod 7)) → ZMod 7)
      (H₂ : ZMod 7 → ZMod 7 → Unit → ZMod 7)
      (overlay : TrustOverlay 7 (Fin 5) (Fin 2)),
      params.threshold = 2 ∧
      S.card = 3 ∧
      S ≠ Finset.univ ∧
      Shamir.authorized params S ∧
      dkgGroupSecret inps ≠ 0 ∧
      (∀ j : Fin 4, dkgPokVerify (1 : ZMod 7) H_pok () j
        (dkgCommit (1 : ZMod 7) (inps j) 0)
        (dkgPokProve (1 : ZMod 7) H_pok () j (inps j))) ∧
      (∀ j l : Fin 4, dkgShareVerify params (1 : ZMod 7)
        (dkgCommit (1 : ZMod 7) (inps j)) l (dkgShare params (inps j) l)) ∧
      (∀ l : S, frostPartialVerify params (1 : ZMod 7) H₁ H₂
        (dkgGroupPublicKey (1 : ZMod 7) inps) ()
        (fun i => nonceCommit (1 : ZMod 7) (nonces i)) l
        (dkgVerificationShare params (1 : ZMod 7) inps l.1)
        (frostResponseShare params H₁ H₂ (dkgGroupPublicKey (1 : ZMod 7) inps) ()
          (fun i => nonceCommit (1 : ZMod 7) (nonces i)) l (nonces l)
          (dkgSigningShare params inps l.1))) ∧
      eddsaVerify (1 : ZMod 7) H₂ (dkgGroupPublicKey (1 : ZMod 7) inps)
        (frostAggregateSignature H₁ () (fun i => nonceCommit (1 : ZMod 7) (nonces i))
          (fun l => frostResponseShare params H₁ H₂ (dkgGroupPublicKey (1 : ZMod 7) inps) ()
            (fun i => nonceCommit (1 : ZMod 7) (nonces i)) l (nonces l)
            (dkgSigningShare params inps l.1))) () ∧
      (overlay.members 0 ∩ overlay.members 1).Nonempty := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let params : Shamir.Params (ZMod 7) (Fin 4) :=
    { threshold := 2
      threshold_lt_card := by decide
      point := fun i => (i.val + 1 : ZMod 7)
      point_injective := by decide
      point_nonzero := by decide }
  let inps : Fin 4 → DKGPartyInput params := fun j =>
    ⟨(j.val + 1 : ZMod 7), fun k => (j.val + k.val + 1 : ZMod 7), (j.val + 2 : ZMod 7)⟩
  let S : Finset (Fin 4) := {0, 1, 2}
  let nonces : S → SigningNonce 7 := fun l =>
    ⟨(l.1.val + 1 : ZMod 7), (l.1.val + 2 : ZMod 7)⟩
  let H_pok : Fin 4 → Unit → ZMod 7 → ZMod 7 → ZMod 7 :=
    fun j _ c0 R => (j.val + 1 : ZMod 7) + c0 + R
  let H₁ : Fin 4 → Unit → (S → NonceCommitment (ZMod 7)) → ZMod 7 :=
    fun j _ _ => (j.val + 1 : ZMod 7)
  let H₂ : ZMod 7 → ZMod 7 → Unit → ZMod 7 := fun R pk _ => R + pk + 1
  let domA : Finset (Fin 5) := {0, 1, 2, 3}
  let domB : Finset (Fin 5) := {1, 2, 3, 4}
  let membersOf : Fin 2 → Finset (Fin 5) := fun d => if d = 0 then domA else domB
  let paramsOf : ∀ d : Fin 2, Shamir.Params (ZMod 7) (membersOf d) := fun d =>
    { threshold := 2
      threshold_lt_card := by fin_cases d <;> decide
      point := fun u => (u.1.val + 1 : ZMod 7)
      point_injective := by
        rintro ⟨a, _⟩ ⟨b, _⟩ hab
        apply Subtype.ext
        dsimp only at hab ⊢
        fin_cases a <;> fin_cases b <;> revert hab <;> decide
      point_nonzero := by
        rintro ⟨u, _⟩
        dsimp only
        fin_cases u <;> decide }
  let overlay : TrustOverlay 7 (Fin 5) (Fin 2) :=
    { members := membersOf
      params := paramsOf }
  have hS : Shamir.authorized params S := by
    change params.threshold + 1 ≤ S.card
    decide
  refine ⟨params, inps, S, nonces, H_pok, H₁, H₂, overlay, rfl, by decide, by decide, hS, ?_,
    fun j => dkgPok_complete (1 : ZMod 7) H_pok () j (inps j),
    fun j l => dkg_share_verify_complete params (1 : ZMod 7) (inps j) l,
    fun l => ?_,
    frost_end_to_end_dkg_signing_verifies_eddsa params (1 : ZMod 7) inps hS H₁ H₂ () nonces, ?_⟩
  · rw [dkgGroupSecret_eq]
    simp only [inps, Fin.sum_univ_four]
    decide
  · rw [dkgVerificationShare_eq]
    exact frost_partialVerify_complete params (1 : ZMod 7) H₁ H₂
      (dkgGroupPublicKey (1 : ZMod 7) inps) () (fun i => nonceCommit (1 : ZMod 7) (nonces i))
      l (nonces l) (dkgSigningShare params inps l.1) rfl
  · refine ⟨1, ?_⟩
    decide

end Papers.arxiv_2310_04898
