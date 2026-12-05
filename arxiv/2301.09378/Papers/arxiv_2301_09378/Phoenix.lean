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

public import Papers.arxiv_2301_09378.Primitives
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.Encryption.Cipher

import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Section 3 (Phoenix Transaction Model) & Section 4.2 (Private NFT Model) (`arXiv:2301.09378`)

This module formalizes Dusk Network's Phoenix transaction model (Section 3,
, `main.tex:340-447`) and the private NFT note extension
(Section 4.2, , Algorithm 1 , `main.tex:461-504`).

## Main definitions

* `StaticSecretKey`, `StaticPublicKey`, `NotePublicKey`, `deriveStaticPublicKey`,
  `deriveNotePublicKey`, `identifyNote`, `deriveNoteSecretKey`, `deriveNullifierKey`:
  two-element static keys `(a, b)` / `(A, B)`, Diffie–Hellman one-time note keys `(npk, R)`,
  view-key note scanning, and note secret / nullifier keys (`main.tex:353-384`).
* `NoteType`, `NonceSymEnc`, `CoinNote`, `mintCoinNote`, `openCoinNote`, `BalanceIntegrity`:
  Phoenix note types (`0`–`3`), transparent/obfuscated coin notes, and Equation (1) balance
  integrity (, `main.tex:386-432`).
* `NFTNote`, `mintNFT`, `openNFTNote`: Algorithm 1 (, `main.tex:470-500`)
  for transparent (`type = 2`) and obfuscated (`type = 3`) NFT notes.
* `PhoenixInputWitness`, `PhoenixTxValid`: the Phoenix spend circuit checks (Merkle membership,
  double-key Schnorr ownership, nullifier derivation, Pedersen opening, balance integrity, and
  optional public note-type enforcement, `main.tex:418-446, 502`).

## Main results

* `dh_key_symmetry`, `identifyNote_deriveNotePublicKey`, `noteSecretKey_smul_eq`,
  `noteSecretKey_unique`: completeness and uniqueness of Phoenix stealth keys.
* `noteSecretKey_recovery_le_dlAdvantage`: recovering `nsk` (even with sender knowledge of `r`
  and view key `a`) directly solves the discrete logarithm of `B = b • G` (`main.tex:383`).
* `notePublicKey_decomposition_unique`, `notePublicKey_decomposition_card`,
  `notePublicKey_uniform_of_uniform_hash`, `dh_shared_key_ddh_eq`: exact `t`-way ambiguity,
  perfect uniformity under a uniform hash mask, and DDH indistinguishability of `k_DH`.
* `paperChangeFormula_counterexample` & `repairedChange_balanceIntegrity`: formalization note
  counterexample for the reversed change sign `v - ∑ w_i` (`main.tex:399`) and proof of the
  repaired change formula `∑ w_i - v - gas` satisfying Equation (1) (`main.tex:430`).
* `openCoinNote_mintCoinNote`, `openNFTNote_mintNFT`: exact opening/decryption completeness.
* `phoenix_nullifier_unique_of_dlogRel`, `phoenix_no_double_spend`: nullifier determinism and
  double-spend rejection.
* `phoenix_nft_type_private_inflation_attack` & `phoenix_nft_type_public_excludes_nft`:
  formalization of both sides of the Section 4.2 security requirement (`main.tex:502`) that
  `type` must be public once NFT notes are introduced.
-/

public section

namespace Papers.arxiv_2301_09378

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Section 3.2: Phoenix static keys and Diffie–Hellman one-time note keys -/

/-- Static secret key `sk = (a, b) ∈ F_t²` of a Phoenix user (`main.tex:359`).
Here `a` is the view scalar (allowing delegated note scanning) and `b` is the spend scalar. -/
@[ext] structure StaticSecretKey (t : ℕ) where
  /-- View secret scalar `a`. -/
  a : ZMod t
  /-- Spend secret scalar `b`. -/
  b : ZMod t

/-- Static public key `pk = (A, B) ∈ J²` of a Phoenix user (`main.tex:360`). -/
@[ext] structure StaticPublicKey (G : Type*) where
  /-- View public point `A = a • G`. -/
  A : G
  /-- Spend public point `B = b • G`. -/
  B : G

/-- Derive static public key `(A, B) = (a • G, b • G)` from `sk = (a, b)` (`main.tex:360`). -/
@[expose] def deriveStaticPublicKey {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (sk : StaticSecretKey t) : StaticPublicKey G :=
  ⟨sk.a • g, sk.b • g⟩

/-- The view component `A` of `deriveStaticPublicKey g sk` is `sk.a • g`. -/
@[simp] theorem deriveStaticPublicKey_A {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (sk : StaticSecretKey t) :
    (deriveStaticPublicKey g sk).A = sk.a • g := rfl

/-- The spend component `B` of `deriveStaticPublicKey g sk` is `sk.b • g`. -/
@[simp] theorem deriveStaticPublicKey_B {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (sk : StaticSecretKey t) :
    (deriveStaticPublicKey g sk).B = sk.b • g := rfl

/-- One-time note public key pair `(npk, R)` attached to a Phoenix note (`main.tex:379`). -/
@[ext] structure NotePublicKey (G : Type*) where
  /-- One-time public key `npk = H_B(k_DH) • G + B`. -/
  npk : G
  /-- Ephemeral Diffie–Hellman public point `R = r • G`. -/
  R : G

/-- Sender-computed Diffie–Hellman shared key `k_DH = r • A` (`main.tex:374`). -/
@[expose] def deriveDHKey {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (r : ZMod t) (A : G) : G :=
  r • A

/-- Receiver-computed Diffie–Hellman shared key `k̃_DH = a • R` (`main.tex:379`). -/
@[expose] def recoverDHKey {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (a : ZMod t) (R : G) : G :=
  a • R

/-- Derive one-time note public key `(npk, R) = (H_B(r • A) • G + B, r • G)`
(`main.tex:372-377`). -/
@[expose] def deriveNotePublicKey {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (H_B : G → ZMod t) (pk : StaticPublicKey G) (r : ZMod t) : NotePublicKey G :=
  ⟨H_B (deriveDHKey r pk.A) • g + pk.B, r • g⟩

/-- The `npk` field of `deriveNotePublicKey`. -/
@[simp] theorem deriveNotePublicKey_npk {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (H_B : G → ZMod t) (pk : StaticPublicKey G) (r : ZMod t) :
    (deriveNotePublicKey g H_B pk r).npk = H_B (deriveDHKey r pk.A) • g + pk.B := rfl

/-- The `R` field of `deriveNotePublicKey` is `r • g`. -/
@[simp] theorem deriveNotePublicKey_R {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (H_B : G → ZMod t) (pk : StaticPublicKey G) (r : ZMod t) :
    (deriveNotePublicKey g H_B pk r).R = r • g := rfl

/-- Receiver note-scanning test `npk = H_B(a • R) • G + B` (`main.tex:379-381`). Notice that
scanning depends only on `(a, B)`, enabling view-key delegation without revealing `b`
(`main.tex:363, 608`). -/
@[expose] def identifyNote {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (H_B : G → ZMod t) (viewKey : ZMod t) (spendPub : G) (notePK : NotePublicKey G) :
    Prop :=
  notePK.npk = H_B (recoverDHKey viewKey notePK.R) • g + spendPub

/-- Note secret key `nsk = H_B(a • R) + b` computed by the receiver (`main.tex:383`). -/
@[expose] def deriveNoteSecretKey {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (H_B : G → ZMod t) (sk : StaticSecretKey t) (R : G) : ZMod t :=
  H_B (recoverDHKey sk.a R) + sk.b

/-- Nullification public key `npk' = nsk • G'` (`main.tex:426`). -/
@[expose] def deriveNullifierKey {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g' : G) (nsk : ZMod t) : G :=
  nsk • g'

/-- `deriveNullifierKey (α • g) nsk = (α * nsk) • g`. -/
theorem deriveNullifierKey_smul {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (α nsk : ZMod t) :
    deriveNullifierKey (α • g) nsk = (α * nsk) • g := by
  simp only [deriveNullifierKey, smul_smul, mul_comm]

/-- Diffie–Hellman shared-key symmetry `a • (r • G) = r • (a • G)`. -/
theorem dh_key_symmetry {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (a r : ZMod t) :
    recoverDHKey a (r • g) = deriveDHKey r (a • g) := by
  rw [recoverDHKey, deriveDHKey, smul_comm]

/-- **Completeness of Phoenix note scanning** (`main.tex:379-381`): any note public key honestly
generated for `pk = (a • G, b • G)` passes `identifyNote` using only `(a, B)`. -/
theorem identifyNote_deriveNotePublicKey {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (H_B : G → ZMod t) (sk : StaticSecretKey t) (r : ZMod t) :
    identifyNote g H_B sk.a (deriveStaticPublicKey g sk).B
      (deriveNotePublicKey g H_B (deriveStaticPublicKey g sk) r) := by
  simp only [identifyNote, deriveNotePublicKey, deriveStaticPublicKey, dh_key_symmetry]

/-- **Key-pair consistency** (`main.tex:383`): `nsk • G = npk`. -/
theorem noteSecretKey_smul_eq {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (H_B : G → ZMod t) (sk : StaticSecretKey t) (r : ZMod t) :
    deriveNoteSecretKey H_B sk (r • g) • g =
      (deriveNotePublicKey g H_B (deriveStaticPublicKey g sk) r).npk := by
  simp only [deriveNoteSecretKey, deriveNotePublicKey, deriveStaticPublicKey,
    add_smul, dh_key_symmetry]

/-- The derived note secret key `nsk` satisfies `DoubleKeyRel g g'` with `(npk, nsk • g')`. -/
theorem doubleKeyRel_noteKeys {t : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g g' : G) (H_B : G → ZMod t) (sk : StaticSecretKey t) (r : ZMod t) :
    DoubleKeyRel g g' (deriveNoteSecretKey H_B sk (r • g))
      ((deriveNotePublicKey g H_B (deriveStaticPublicKey g sk) r).npk,
       deriveNullifierKey g' (deriveNoteSecretKey H_B sk (r • g))) :=
  ⟨noteSecretKey_smul_eq g H_B sk r, rfl⟩

/-- **Uniqueness of the note secret key**: in a prime-order group with `g ≠ 0`, `nsk` is the
unique scalar satisfying `x • g = npk`. -/
theorem noteSecretKey_unique {t : ℕ} [Fact t.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod t) G] {g : G} (hg : g ≠ 0) (H_B : G → ZMod t) (sk : StaticSecretKey t)
    (r x : ZMod t)
    (hx : x • g = (deriveNotePublicKey g H_B (deriveStaticPublicKey g sk) r).npk) :
    x = deriveNoteSecretKey H_B sk (r • g) := by
  have hsub : (x - deriveNoteSecretKey H_B sk (r • g)) • g = 0 := by
    rw [sub_smul, hx, noteSecretKey_smul_eq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)

/-- **Unrecoverability of `nsk` under Discrete Log** (`main.tex:383`) & **view-key delegation
safety** (`main.tex:363`): even an adversary who knows the view secret `a`, the ephemeral nonce `r`,
`R = r • g`, and `npk = H_B(r • (a • g)) • g + B` cannot recover `nsk` for a uniform spend key
`B = b • g` with probability exceeding the discrete-logarithm advantage `dlAdvantage` of the
explicit reduction `B ↦ nsk - H_B(r • (a • g))`. -/
theorem noteSecretKey_recovery_le_dlAdvantage {t : ℕ} [Fact t.Prime] {G : Type}
    [AddCommGroup G] [Module (ZMod t) G] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (H_B : G → ZMod t) (a r : ZMod t) (recover : G → ProbComp (ZMod t)) :
    let game : Experiment := do
      let b ← ProbComp.uniform (ZMod t)
      let sk : StaticSecretKey t := ⟨a, b⟩
      let pk := deriveStaticPublicKey g sk
      let notePK := deriveNotePublicKey g H_B pk r
      let guess ← recover notePK.npk
      return decide (guess • g = notePK.npk)
    let dlAdv : G → ProbComp (ZMod t) := fun B => do
      let notePK := deriveNotePublicKey g H_B ⟨a • g, B⟩ r
      let guess ← recover notePK.npk
      return guess - H_B (deriveDHKey r (a • g))
    Experiment.succProbability game ≤ dlAdvantage t g dlAdv := by
  intro game dlAdv
  unfold dlAdvantage
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [game, dlAdv, dlExperiment,
    bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  refine PMF.bind_apply_mono_on_support _ true fun b _ => ?_
  have hnpkEq : (deriveNotePublicKey g H_B (deriveStaticPublicKey g ⟨a, b⟩) r).npk =
      (deriveNotePublicKey g H_B ⟨a • g, b • g⟩ r).npk := rfl
  rw [hnpkEq]
  refine PMF.bind_apply_mono_on_support _ true fun guess _ => ?_
  have hiff : guess • g = (deriveNotePublicKey g H_B ⟨a • g, b • g⟩ r).npk ↔
      guess - H_B (deriveDHKey r (a • g)) = b := by
    simp only [deriveNotePublicKey]
    constructor
    · intro h
      have hsub : (guess - H_B (deriveDHKey r (a • g)) - b) • g = 0 := by
        rw [sub_smul, sub_smul, h]
        abel
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)
    · intro h
      have h' : guess = H_B (deriveDHKey r (a • g)) + b := eq_add_of_sub_eq' h
      rw [h', add_smul]
  rw [decide_eq_decide.mpr hiff]

/-- **Arbitrary decomposition of `npk`** (`main.tex:627`): when `h ↦ h • g` is bijective on `G`
(a cyclic group of prime order `t` generated by `g`), for EVERY `npk : G` and EVERY candidate
spend public key `B' : G`, there exists a unique `h : ZMod t` such that `h • g + B' = npk`. -/
theorem notePublicKey_decomposition_unique {t : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod t) G] {g : G} (hg : Function.Bijective fun h : ZMod t => h • g)
    (npk B' : G) :
    ∃! h : ZMod t, h • g + B' = npk := by
  obtain ⟨h, hh⟩ := hg.2 (npk - B')
  dsimp only at hh
  refine ⟨h, by dsimp only; rw [hh, sub_add_cancel], fun h' hh' => hg.1 ?_⟩
  dsimp only at hh' ⊢
  rw [hh]
  exact eq_sub_of_add_eq hh'

/-- **Exact `t`-way ambiguity of `npk`** (`main.tex:627`): there are exactly `t` pairs
`(h, B') ∈ ZMod t × G` decomposing a fixed `npk` as `h • g + B' = npk`. -/
theorem notePublicKey_decomposition_card {t : ℕ} [NeZero t] {G : Type*} [AddCommGroup G]
    [Module (ZMod t) G] [Fintype G] [DecidableEq G] (g npk : G) :
    Fintype.card { p : ZMod t × G // p.1 • g + p.2 = npk } = t := by
  let e : ZMod t ≃ { p : ZMod t × G // p.1 • g + p.2 = npk } :=
    { toFun := fun h => ⟨(h, npk - h • g), add_sub_cancel _ _⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨h, B'⟩, hp⟩ => by
        apply Subtype.ext
        exact Prod.ext rfl (eq_sub_of_add_eq' hp).symm }
  rw [← Fintype.card_congr e, ZMod.card]

/-- **Perfect uniformity of one-time note public keys under a uniform hash mask**
(`main.tex:627`): if `h` is uniform in `ZMod t` and `g` generates `G`, then `h • g + B` is
uniform on `G`, completely independent of the user's static spend key `B`. -/
theorem notePublicKey_uniform_of_uniform_hash {t : ℕ} [NeZero t] {G : Type} [AddCommGroup G]
    [Module (ZMod t) G] [Fintype G] [Nonempty G] {g : G}
    (hg : Function.Bijective fun h : ZMod t => h • g) (B : G) :
    (PMF.uniformOfFintype (ZMod t)).map (fun h => h • g + B) = PMF.uniformOfFintype G := by
  change (PMF.uniformOfFintype (ZMod t)).bind (fun h => PMF.pure (h • g + B)) =
    PMF.uniformOfFintype G
  rw [Cslib.Crypto.uniformOfFintype_bind_smul_add hg.2 B PMF.pure,
    Cslib.Crypto.uniformOfFintype_bind_smul hg PMF.pure, PMF.bind_pure]

/-- **DDH indistinguishability of the Phoenix Diffie–Hellman shared key `k_DH = r • A`**
(`main.tex:374, 627`): distinguishing `(a • g, r • g, r • (a • g))` from `(a • g, r • g, z • g)`
for uniform `a, r, z : ZMod t` has advantage identically equal to `Cslib.Crypto.ddhAdvantage`. -/
theorem dh_shared_key_ddh_eq {t : ℕ} [NeZero t] {G : Type} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (D : G → G → G → ProbComp Bool) :
    let realExp : Experiment := do
      let a ← ProbComp.uniform (ZMod t)
      let r ← ProbComp.uniform (ZMod t)
      D (a • g) (r • g) (deriveDHKey r (a • g))
    Experiment.advantage realExp (Cslib.Crypto.ddhRandomExperiment t g D) =
      Cslib.Crypto.ddhAdvantage t g D := by
  intro realExp
  have hreal : realExp = Cslib.Crypto.ddhRealExperiment t g D := by
    simp only [realExp, Cslib.Crypto.ddhRealExperiment, deriveDHKey, smul_smul, mul_comm]
  rw [hreal, Cslib.Crypto.ddhAdvantage]

/-! ### Section 3.3 & Section 4.2: Note types, symmetric encryption, coin notes, and NFTs -/

/-- The four note types in Dusk Network with the private NFT extension (`main.tex:404-405, 464`):
transparent coin (`0`), obfuscated coin (`1`), transparent NFT (`2`), obfuscated NFT (`3`). -/
inductive NoteType where
  /-- Transparent Dusk coin note (`type = 0`). -/
  | transparentCoin
  /-- Obfuscated Dusk coin note (`type = 1`). -/
  | obfuscatedCoin
  /-- Transparent private-NFT note (`type = 2`). -/
  | transparentNFT
  /-- Obfuscated private-NFT note (`type = 3`). -/
  | obfuscatedNFT
  deriving DecidableEq, Repr

/-- Numeric type code `0, 1, 2, 3` assigned in `main.tex:404-405, 464`. -/
@[expose] def NoteType.toCode : NoteType → Fin 4
  | .transparentCoin => 0
  | .obfuscatedCoin => 1
  | .transparentNFT => 2
  | .obfuscatedNFT => 3

/-- Predicate identifying Dusk coin notes (`type ∈ {0, 1}`). -/
@[expose] def NoteType.isCoin : NoteType → Bool
  | .transparentCoin => true
  | .obfuscatedCoin => true
  | .transparentNFT => false
  | .obfuscatedNFT => false

/-- Predicate identifying private NFT notes (`type ∈ {2, 3}`). -/
@[expose] def NoteType.isNFT : NoteType → Bool
  | .transparentNFT => true
  | .obfuscatedNFT => true
  | .transparentCoin => false
  | .obfuscatedCoin => false

/-- Coin and NFT note types partition `NoteType` disjointly. -/
theorem NoteType.isCoin_eq_not_isNFT (ty : NoteType) : ty.isCoin = !ty.isNFT := by
  cases ty <;> rfl

/-- A nonce-based symmetric encryption scheme `(Enc_k(m; nonce), Dec_k(c; nonce))`
(`main.tex:413, 493`) with exact decryption correctness. -/
structure NonceSymEnc (K M N C : Type*) where
  /-- Symmetric encryption `Enc_k(m; nonce)`. -/
  enc : K → M → N → C
  /-- Symmetric decryption `Dec_k(c; nonce)`. -/
  dec : K → C → N → Option M
  /-- Correctness: decrypting with the same key and nonce recovers the plaintext. -/
  dec_enc : ∀ k m nonce, dec k (enc k m nonce) nonce = some m

/-- Lift a nonce-based symmetric encryption scheme over a finite nonce space `N` to
`CslibFrontier`'s randomized `Cslib.Crypto.Cipher` by sampling a uniform nonce. -/
noncomputable def NonceSymEnc.toCipher {K M N C : Type} [Fintype N] [Nonempty N]
    (sym : NonceSymEnc K M N C) : Cslib.Crypto.Cipher K M (N × C) where
  encrypt k m := do
    let nonce ← ProbComp.uniform N
    return (nonce, sym.enc k m nonce)
  decrypt k nc := sym.dec k nc.2 nc.1

/-- The lifted `Cslib.Crypto.Cipher` is always correct (`Cipher.Correct`). -/
theorem NonceSymEnc.toCipher_correct {K M N C : Type} [Fintype N] [Nonempty N]
    (sym : NonceSymEnc K M N C) :
    sym.toCipher.Correct := by
  intro k m nc hnc
  simp only [toCipher, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.mem_support_map_iff] at hnc
  obtain ⟨nonce, -, rfl⟩ := hnc
  exact sym.dec_enc k m nonce

/-- A Phoenix coin note `N = {type, com, pos, nonce, enc, npk, R}` (`main.tex:391, 416`). -/
@[ext] structure CoinNote (t : ℕ) (G C : Type*) where
  /-- Note type (`transparentCoin` or `obfuscatedCoin`). -/
  noteType : NoteType
  /-- Value commitment `com = Com_ck(v; s)`. -/
  com : G
  /-- Position in the Merkle tree of notes. -/
  pos : ℕ
  /-- Encryption nonce (`0` for transparent notes). -/
  nonce : ZMod t
  /-- Plaintext value `v` (transparent) or encrypted opening `Enc_{k_DH}(v || s; nonce)`. -/
  enc : Sum (ZMod t) C
  /-- One-time note public key `npk`. -/
  npk : G
  /-- Ephemeral Diffie–Hellman point `R`. -/
  R : G

/-- Mint a Phoenix coin note (`main.tex:401-416`). For transparent notes (`obfuscated = false`),
`type = 0`, `s = 0`, `nonce = 0`, and `enc = inl v`; for obfuscated notes (`obfuscated = true`),
`type = 1`, `com = pedersenCom g g' v s`, and `enc = inr (Enc_{k_DH}(v, s; nonce))`. -/
@[expose] def mintCoinNote {t : ℕ} {G C : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g g' : G) (H_B : G → ZMod t) (sym : NonceSymEnc G (ZMod t × ZMod t) (ZMod t) C)
    (obfuscated : Bool) (pk : StaticPublicKey G) (rScalar v s nonce : ZMod t) (posVal : ℕ) :
    CoinNote t G C :=
  let notePK := deriveNotePublicKey g H_B pk rScalar
  let kDH := deriveDHKey rScalar pk.A
  if obfuscated then
    { noteType := .obfuscatedCoin
      com := pedersenCom g g' v s
      pos := posVal
      nonce := nonce
      enc := Sum.inr (sym.enc kDH (v, s) nonce)
      npk := notePK.npk
      R := notePK.R }
  else
    { noteType := .transparentCoin
      com := pedersenCom g g' v 0
      pos := posVal
      nonce := 0
      enc := Sum.inl v
      npk := notePK.npk
      R := notePK.R }

/-- Receiver opening algorithm for a `CoinNote`: uses view key `a` to recover `(v, s)` and verify
the Pedersen commitment `com = v • g + s • g'`. -/
@[expose] def openCoinNote {t : ℕ} {G C : Type*} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] (g g' : G) (sym : NonceSymEnc G (ZMod t × ZMod t) (ZMod t) C)
    (viewKey : ZMod t) (note : CoinNote t G C) : Option (ZMod t × ZMod t) :=
  match note.enc with
  | Sum.inl v =>
    if pedersenCom g g' v 0 = note.com then some (v, 0) else none
  | Sum.inr ct =>
    match sym.dec (recoverDHKey viewKey note.R) ct note.nonce with
    | some (v, s) => if pedersenCom g g' v s = note.com then some (v, s) else none
    | none => none

/-- **Completeness of coin-note minting and receiver opening** (`main.tex:401-416`): for both
transparent (`obfuscated = false`) and obfuscated (`obfuscated = true`) notes, the receiver's view
key `sk.a` recovers the committed value and blinding factor and verifies `com`. -/
theorem openCoinNote_mintCoinNote {t : ℕ} {G C : Type*} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] (g g' : G) (H_B : G → ZMod t)
    (sym : NonceSymEnc G (ZMod t × ZMod t) (ZMod t) C)
    (obfuscated : Bool) (sk : StaticSecretKey t) (rScalar v s nonce : ZMod t) (posVal : ℕ) :
    openCoinNote g g' sym sk.a
      (mintCoinNote g g' H_B sym obfuscated (deriveStaticPublicKey g sk) rScalar v s nonce posVal) =
      some (v, if obfuscated then s else 0) := by
  cases obfuscated
  · simp [mintCoinNote, openCoinNote]
  · simp [mintCoinNote, openCoinNote, deriveNotePublicKey, deriveStaticPublicKey, dh_key_symmetry,
      sym.dec_enc]

/-- **Equation (1) Balance Integrity** (, `main.tex:430`):
`∑_{i=1}^m w_i - ∑_{j=1}^n v_j - gas = 0`. -/
@[expose] def BalanceIntegrity {m n : ℕ} (w : Fin m → ℕ) (v : Fin n → ℕ) (gas : ℕ) : Prop :=
  (∑ i : Fin m, (w i : ℤ)) - (∑ j : Fin n, (v j : ℤ)) - (gas : ℤ) = 0

/-- **Formalization note witness (`main.tex:399`)**: for a single input note `w = ![10]`, payment
`v = 3`, and `gas = 0`, the literal change expression `v - ∑ w_i` in `main.tex:399` is negative
(`-7 < 0`) and violates Equation (1) (`∑ w_i - (v + change) - gas = 14 ≠ 0`). -/
theorem paperChangeFormula_counterexample :
    let w : Fin 1 → ℕ := ![10]
    let v : ℕ := 3
    let literalChange : ℤ := (v : ℤ) - ∑ i : Fin 1, (w i : ℤ)
    literalChange < 0 ∧
      (∑ i : Fin 1, (w i : ℤ)) - ((v : ℤ) + literalChange) - 0 ≠ 0 := by
  decide

/-- Repaired change amount for a two-output transaction (`n = 2`): `change = ∑ w_i - v - gas`. -/
@[expose] def repairedChange {m : ℕ} (w : Fin m → ℕ) (v gas : ℕ) : ℕ :=
  (∑ i : Fin m, w i) - v - gas

/-- **Repaired two-output change satisfies Equation (1) (`eq:balance`)**: whenever the sender has
sufficient funds `v + gas ≤ ∑ w_i`, setting `v_1 = v` and `v_2 = ∑ w_i - v - gas` satisfies
`BalanceIntegrity w ![v, repairedChange w v gas] gas`. -/
theorem repairedChange_balanceIntegrity {m : ℕ} (w : Fin m → ℕ) (v gas : ℕ)
    (hfunds : v + gas ≤ ∑ i : Fin m, w i) :
    BalanceIntegrity w ![v, repairedChange w v gas] gas := by
  simp only [BalanceIntegrity, repairedChange, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hcast : (∑ i : Fin m, (w i : ℤ)) = ((∑ i : Fin m, w i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
  rw [hcast]
  omega

/-- A Private NFT note `N = {type, enc, nonce, R, npk}` minted by Algorithm 1
(, `main.tex:470-500`). -/
@[ext] structure NFTNote (t : ℕ) (G Payload C : Type*) where
  /-- Note type (`transparentNFT = 2` or `obfuscatedNFT = 3`). -/
  noteType : NoteType
  /-- Plaintext payload (transparent) or encrypted payload `Enc_k(payload; nonce)` (obfuscated). -/
  enc : Sum Payload C
  /-- Encryption nonce (`0` for transparent NFT notes). -/
  nonce : ZMod t
  /-- Ephemeral Diffie–Hellman point `R`. -/
  R : G
  /-- One-time note public key `npk`. -/
  npk : G

/-- **Algorithm 1 (, `main.tex:470-500`)**: minting algorithm for private
NFT notes on Dusk Network. -/
@[expose] def mintNFT {t : ℕ} {G K Payload C : Type*}
    (sym : NonceSymEnc K Payload (ZMod t) C)
    (isObfuscated : Bool) (npk R : G) (payload : Payload) (k : K) (nonce : ZMod t) :
    NFTNote t G Payload C :=
  if isObfuscated then
    { noteType := .obfuscatedNFT
      enc := Sum.inr (sym.enc k payload nonce)
      nonce := nonce
      R := R
      npk := npk }
  else
    { noteType := .transparentNFT
      enc := Sum.inl payload
      nonce := 0
      R := R
      npk := npk }

/-- Every note produced by Algorithm 1 (`mintNFT`) has an NFT note type (`2` or `3`), never a
coin note type (`0` or `1`). -/
theorem mintNFT_isNFT {t : ℕ} {G K Payload C : Type*}
    (sym : NonceSymEnc K Payload (ZMod t) C)
    (isObfuscated : Bool) (npk R : G) (payload : Payload) (k : K) (nonce : ZMod t) :
    (mintNFT sym isObfuscated npk R payload k nonce).noteType.isNFT = true ∧
      (mintNFT sym isObfuscated npk R payload k nonce).noteType.isCoin = false := by
  cases isObfuscated <;> simp [mintNFT, NoteType.isNFT, NoteType.isCoin]

/-- The `npk` field of an NFT note minted by `mintNFT` is `npk`. -/
@[simp] theorem mintNFT_npk {t : ℕ} {G K Payload C : Type*}
    (sym : NonceSymEnc K Payload (ZMod t) C)
    (isObfuscated : Bool) (npk R : G) (payload : Payload) (k : K) (nonce : ZMod t) :
    (mintNFT sym isObfuscated npk R payload k nonce).npk = npk := by
  cases isObfuscated <;> rfl

/-- The `R` field of an NFT note minted by `mintNFT` is `R`. -/
@[simp] theorem mintNFT_R {t : ℕ} {G K Payload C : Type*}
    (sym : NonceSymEnc K Payload (ZMod t) C)
    (isObfuscated : Bool) (npk R : G) (payload : Payload) (k : K) (nonce : ZMod t) :
    (mintNFT sym isObfuscated npk R payload k nonce).R = R := by
  cases isObfuscated <;> rfl

/-- Receiver decryption / opening of a private NFT note using symmetric key `k`. -/
@[expose] def openNFTNote {t : ℕ} {G K Payload C : Type*}
    (sym : NonceSymEnc K Payload (ZMod t) C) (k : K) (note : NFTNote t G Payload C) :
    Option Payload :=
  match note.enc with
  | Sum.inl p => some p
  | Sum.inr ct => sym.dec k ct note.nonce

/-- **Completeness of Algorithm 1 (`mintNFT`) and receiver recovery**: both transparent and
obfuscated NFT notes decrypt to the exact original `payload`. -/
theorem openNFTNote_mintNFT {t : ℕ} {G K Payload C : Type*}
    (sym : NonceSymEnc K Payload (ZMod t) C)
    (isObfuscated : Bool) (npk R : G) (payload : Payload) (k : K) (nonce : ZMod t) :
    openNFTNote sym k (mintNFT sym isObfuscated npk R payload k nonce) = some payload := by
  cases isObfuscated
  · simp [mintNFT, openNFTNote]
  · simp [mintNFT, openNFTNote, sym.dec_enc]

/-! ### Section 3.3 & Section 4.2: Phoenix transaction circuit & NFT type-publicity soundness -/

/-- Unified ledger note representation carrying both coin and NFT fields, matching the Dusk
network note layout (`main.tex:391, 466, 502`) where an NFT note occupies the same note
structure with its payload/data slot in place of a coin commitment. -/
@[ext] structure LedgerNote (t : ℕ) (G C : Type*) where
  /-- Note type (`0..3`). -/
  noteType : NoteType
  /-- Value commitment (or arbitrary group element in the value/payload slot for NFT notes). -/
  com : G
  /-- Position in the Merkle tree of notes. -/
  pos : ℕ
  /-- Encryption nonce. -/
  nonce : ZMod t
  /-- Encrypted or plaintext payload. -/
  enc : C
  /-- One-time note public key `npk`. -/
  npk : G
  /-- Ephemeral Diffie–Hellman point `R`. -/
  R : G

/-- Witness for spending a single input note inside the Phoenix transaction circuit
(`main.tex:418-432`). -/
structure PhoenixInputWitness (t k h : ℕ) (G HashOut Ctx : Type*) where
  /-- The spent input note. -/
  note : LedgerNote t G Ctx
  /-- Merkle membership proof for `H_note(note)` in the note tree. -/
  merkleProof : KaryMerkleProof k h HashOut
  /-- Nullification public key `npk' = nsk • G'`. -/
  npkPrime : G
  /-- Double-key Schnorr commitment pair `(R, R')`. -/
  sigR : G × G
  /-- Double-key Schnorr response `u`. -/
  sigU : ZMod t
  /-- Claimed coin value `w_i`. -/
  value : ℕ
  /-- Claimed Pedersen commitment blinding factor `s_i`. -/
  blinding : ZMod t
  /-- Publicly emitted nullifier `H_null(npk', pos)`. -/
  nullifier : HashOut

/-- **Phoenix transaction circuit validity** (`main.tex:418-446, 502`):
verifies Merkle membership, double-key Schnorr ownership of `(npk, npk')` on `txHash`,
nullifier derivation `H_null(npk', pos)`, Pedersen value commitment opening, Equation (1)
balance integrity, and — when `enforcePublicCoinType = true` (`main.tex:502`) — that every
spent input note has a coin note type (`type ∈ {0, 1}`). -/
@[expose] def PhoenixTxValid {t k h m n : ℕ} [NeZero t]
    {G HashOut Ctx TxHash Chal : Type} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut]
    (hk : 0 < k) (g g' : G) (ι : Chal ↪ ZMod t)
    (H_tree : (Fin k → HashOut) → HashOut)
    (H_note : LedgerNote t G Ctx → HashOut)
    (H_null : G → ℕ → HashOut)
    (H_sig : TxHash → G × G → Chal)
    (enforcePublicCoinType : Bool)
    (noteRoot : HashOut) (txHash : TxHash)
    (inputs : Fin m → PhoenixInputWitness t k h G HashOut Ctx)
    (outputValues : Fin n → ℕ) (gas : ℕ) : Prop :=
  (∀ i : Fin m,
    karyMerkleVerify hk H_tree noteRoot (H_note (inputs i).note) (inputs i).merkleProof = true ∧
    (doubleSchnorrSigma ι g g').Accepts
      ((inputs i).note.npk, (inputs i).npkPrime) (inputs i).sigR
      (H_sig txHash (inputs i).sigR) (inputs i).sigU ∧
    (inputs i).nullifier = H_null (inputs i).npkPrime (inputs i).note.pos ∧
    (inputs i).note.com = pedersenCom g g' ((inputs i).value : ZMod t) (inputs i).blinding ∧
    (enforcePublicCoinType = true → (inputs i).note.noteType.isCoin = true)) ∧
  BalanceIntegrity (fun i => (inputs i).value) outputValues gas

/-- **Nullifier determinism in Phoenix** (`main.tex:426`): for `g ≠ 0` in a prime-order group,
any two valid spend witnesses referencing the same note `(npk, pos)` whose double-key public
pairs satisfy `DoubleKeyRel g g'` MUST emit the exact same nullifier. -/
theorem phoenix_nullifier_unique_of_dlogRel {t k h m₁ m₂ n₁ n₂ : ℕ} [Fact t.Prime]
    {G HashOut Ctx TxHash Chal : Type} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut]
    {hk : 0 < k} {g g' : G} (hg : g ≠ 0) {ι : Chal ↪ ZMod t}
    {H_tree : (Fin k → HashOut) → HashOut}
    {H_note : LedgerNote t G Ctx → HashOut}
    {H_null : G → ℕ → HashOut}
    {H_sig : TxHash → G × G → Chal}
    {enf : Bool} {root₁ root₂ : HashOut} {tx₁ tx₂ : TxHash}
    {in₁ : Fin m₁ → PhoenixInputWitness t k h G HashOut Ctx}
    {in₂ : Fin m₂ → PhoenixInputWitness t k h G HashOut Ctx}
    {out₁ : Fin n₁ → ℕ} {out₂ : Fin n₂ → ℕ} {gas₁ gas₂ : ℕ}
    (hv₁ : PhoenixTxValid hk g g' ι H_tree H_note H_null H_sig enf root₁ tx₁ in₁ out₁ gas₁)
    (hv₂ : PhoenixTxValid hk g g' ι H_tree H_note H_null H_sig enf root₂ tx₂ in₂ out₂ gas₂)
    (i₁ : Fin m₁) (i₂ : Fin m₂)
    (hnpk : (in₁ i₁).note.npk = (in₂ i₂).note.npk)
    (hpos : (in₁ i₁).note.pos = (in₂ i₂).note.pos)
    {sk₁ sk₂ : ZMod t}
    (hrel₁ : DoubleKeyRel g g' sk₁ ((in₁ i₁).note.npk, (in₁ i₁).npkPrime))
    (hrel₂ : DoubleKeyRel g g' sk₂ ((in₂ i₂).note.npk, (in₂ i₂).npkPrime)) :
    (in₁ i₁).nullifier = (in₂ i₂).nullifier := by
  have hrel₂' : DoubleKeyRel g g' sk₂ ((in₁ i₁).note.npk, (in₂ i₂).npkPrime) := by
    rwa [hnpk]
  have hnpk' : (in₁ i₁).npkPrime = (in₂ i₂).npkPrime :=
    (doubleKeyRel_unique_snd hg hrel₁ hrel₂').2
  rw [(hv₁.1 i₁).2.2.1, (hv₂.1 i₂).2.2.1, hnpk', hpos]

/-- **Double-spend rejection in Phoenix**: once a note's nullifier is recorded in the seen-nullifier
set `spent`, any subsequent spend of the same note `(npk, pos)` satisfying `DoubleKeyRel` produces
a nullifier already in `spent`. -/
theorem phoenix_no_double_spend {t k h m₁ m₂ n₁ n₂ : ℕ} [Fact t.Prime]
    {G HashOut Ctx TxHash Chal : Type} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut]
    {hk : 0 < k} {g g' : G} (hg : g ≠ 0) {ι : Chal ↪ ZMod t}
    {H_tree : (Fin k → HashOut) → HashOut}
    {H_note : LedgerNote t G Ctx → HashOut}
    {H_null : G → ℕ → HashOut}
    {H_sig : TxHash → G × G → Chal}
    {enf : Bool} {root₁ root₂ : HashOut} {tx₁ tx₂ : TxHash}
    {in₁ : Fin m₁ → PhoenixInputWitness t k h G HashOut Ctx}
    {in₂ : Fin m₂ → PhoenixInputWitness t k h G HashOut Ctx}
    {out₁ : Fin n₁ → ℕ} {out₂ : Fin n₂ → ℕ} {gas₁ gas₂ : ℕ}
    (hv₁ : PhoenixTxValid hk g g' ι H_tree H_note H_null H_sig enf root₁ tx₁ in₁ out₁ gas₁)
    (hv₂ : PhoenixTxValid hk g g' ι H_tree H_note H_null H_sig enf root₂ tx₂ in₂ out₂ gas₂)
    (i₁ : Fin m₁) (i₂ : Fin m₂)
    (hnpk : (in₁ i₁).note.npk = (in₂ i₂).note.npk)
    (hpos : (in₁ i₁).note.pos = (in₂ i₂).note.pos)
    {sk₁ sk₂ : ZMod t}
    (hrel₁ : DoubleKeyRel g g' sk₁ ((in₁ i₁).note.npk, (in₁ i₁).npkPrime))
    (hrel₂ : DoubleKeyRel g g' sk₂ ((in₂ i₂).note.npk, (in₂ i₂).npkPrime))
    (spent : Finset HashOut) (hspent : (in₁ i₁).nullifier ∈ spent) :
    (in₂ i₂).nullifier ∈ spent := by
  rwa [← phoenix_nullifier_unique_of_dlogRel hg hv₁ hv₂ i₁ i₂ hnpk hpos hrel₁ hrel₂]

/-- **Section 4.2 Inflation Attack when `type` is kept private (`main.tex:502`)**:
if `enforcePublicCoinType = false`, an adversary who mints an NFT note (`noteType = .obfuscatedNFT`,
outside the balance circuit) with `com = pedersenCom g g' M 0` can spend it as a coin input and
satisfy `PhoenixTxValid` for ANY arbitrary forged coin amount `M : ℕ`. -/
theorem phoenix_nft_type_private_inflation_attack {t k : ℕ} [NeZero t]
    {G HashOut Ctx TxHash Chal : Type} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut]
    (hk : 0 < k) (g g' : G) (ι : Chal ↪ ZMod t)
    (H_tree : (Fin k → HashOut) → HashOut)
    (H_note : LedgerNote t G Ctx → HashOut)
    (H_null : G → ℕ → HashOut)
    (H_sig : TxHash → G × G → Chal)
    (txHash : TxHash) (encVal : Ctx) (sk r : ZMod t) (M : ℕ) :
    ∃ (root : HashOut) (inp : Fin 1 → PhoenixInputWitness t k 0 G HashOut Ctx),
      (inp 0).note.noteType.isNFT = true ∧
      PhoenixTxValid hk g g' ι H_tree H_note H_null H_sig false root txHash inp ![M] 0 := by
  let forgedNote : LedgerNote t G Ctx :=
    { noteType := .obfuscatedNFT
      com := pedersenCom g g' (M : ZMod t) 0
      pos := 0
      nonce := 0
      enc := encVal
      npk := sk • g
      R := 0 }
  let sigR : G × G := (r • g, r • g')
  let c : Chal := H_sig txHash sigR
  let u : ZMod t := r - ι c * sk
  let witness : PhoenixInputWitness t k 0 G HashOut Ctx :=
    { note := forgedNote
      merkleProof := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      npkPrime := sk • g'
      sigR := sigR
      sigU := u
      value := M
      blinding := 0
      nullifier := H_null (sk • g') 0 }
  refine ⟨H_note forgedNote, fun _ => witness, rfl, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, rfl, rfl, fun h => Bool.noConfusion h⟩
    · exact karyMerkleVerify_zero hk H_tree (H_note forgedNote)
    · rw [doubleSchnorr_accepts_iff]
      simp only [witness, forgedNote, sigR, u, c, sub_smul, mul_smul, sub_add_cancel, and_self]
  · simp [BalanceIntegrity, witness]

/-- **Section 4.2 Soundness when `type` is public (`main.tex:502`)**:
with `enforcePublicCoinType = true`, no NFT note (`isNFT = true`) can ever be accepted as an input
to a valid Phoenix coin transaction, and total coin outputs plus gas equal the sum of genuine
coin-typed inputs. -/
theorem phoenix_nft_type_public_excludes_nft {t k h m n : ℕ} [NeZero t]
    {G HashOut Ctx TxHash Chal : Type} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut]
    {hk : 0 < k} {g g' : G} {ι : Chal ↪ ZMod t}
    {H_tree : (Fin k → HashOut) → HashOut}
    {H_note : LedgerNote t G Ctx → HashOut}
    {H_null : G → ℕ → HashOut}
    {H_sig : TxHash → G × G → Chal}
    {root : HashOut} {txHash : TxHash}
    {inputs : Fin m → PhoenixInputWitness t k h G HashOut Ctx}
    {outputValues : Fin n → ℕ} {gas : ℕ}
    (hv : PhoenixTxValid hk g g' ι H_tree H_note H_null H_sig true root txHash inputs
      outputValues gas) :
    (∀ i : Fin m, (inputs i).note.noteType.isNFT = false) ∧
      (∑ j : Fin n, outputValues j) + gas = ∑ i : Fin m, (inputs i).value := by
  refine ⟨fun i => ?_, ?_⟩
  · have hc : (inputs i).note.noteType.isCoin = true := (hv.1 i).2.2.2.2 rfl
    rw [NoteType.isCoin_eq_not_isNFT] at hc
    cases hnft : (inputs i).note.noteType.isNFT <;> simp_all
  · have hbal := hv.2
    simp only [BalanceIntegrity] at hbal
    have h1 : (∑ i : Fin m, ((inputs i).value : ℤ)) = ((∑ i : Fin m, (inputs i).value : ℕ) : ℤ) :=
      (Nat.cast_sum _ _).symm
    have h2 : (∑ j : Fin n, (outputValues j : ℤ)) = ((∑ j : Fin n, outputValues j : ℕ) : ℤ) :=
      (Nat.cast_sum _ _).symm
    rw [h1, h2] at hbal
    omega

end Papers.arxiv_2301_09378
