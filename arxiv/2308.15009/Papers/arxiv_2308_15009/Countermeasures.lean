module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Grierson, Konstantinos Chalkias,
   William J Buchanan, Leandros Maglaras, "Double Public Key Signing Function Oracle Attack on
   EdDSA Software Implementations", arXiv:2308.15009, https://arxiv.org/abs/2308.15009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15009.Attack
public import CslibFrontier.Crypto.Computational.Signature.Scheme

import CslibFrontier.Probability.PMF.Bind

/-!
# Hardened EdDSA API Countermeasures (Section 4)

This module formalizes Section 4 (`sec:countermeasures`, `main.tex:280-362`) of Grierson,
Chalkias, Buchanan, and Maglaras, *Double Public Key Signing Function Oracle Attack on EdDSA
Software Implementations* (`arXiv:2308.15009`), instantiating both countermeasures directly as
canonical `Cslib.Crypto.Signature.Scheme` objects (matching Libsodium-style single-key APIs,
Listings `lst:libsodium`, `lst:safekeygen`, `lst:safesign`).

## Main definitions

* `EdDSAConfig.StoredKeyPair`, `EdDSAConfig.storedKeyGen`, `EdDSAConfig.signWithStoredKey`:
  Countermeasure 1 (Section 4.1, `subsec:store`, `main.tex:313-336`, Listing `lst:safekeygen`):
  storing `(sk, pk)` together with the invariant `pk = derivePublicKey sk`.
* `EdDSAConfig.signWithRederivedKey`: Countermeasure 2 (Section 4.2, `main.tex:338-361`, Listing
  `lst:safesign`): taking only `sk` and re-deriving `pk = derivePublicKey sk` on each signing call.
* `EdDSAConfig.storedSignatureScheme`, `EdDSAConfig.rederivedSignatureScheme`: canonical
  `Cslib.Crypto.Signature.Scheme` instances for Countermeasures 1 and 2.

## Main results

* `EdDSAConfig.signWithStoredKey_eq_signWithRederivedKey`: Countermeasures 1 and 2 are
  functionally identical on every `(sk, m)`.
* `EdDSAConfig.signWithStoredKey_verify`, `EdDSAConfig.signWithRederivedKey_verify`,
  `EdDSAConfig.storedSignatureScheme_correct`, `EdDSAConfig.rederivedSignatureScheme_correct`:
  honest correctness of both hardened schemes.
* `EdDSAConfig.hardened_same_message_eq`, `EdDSAConfig.hardened_same_message_diff_zero`:
  eliminating the external `pk` argument makes the signing oracle constant on fixed `(sk, m)`,
  forcing `S - S' = 0` and `e - e' = 0` and eliminating the double-public-key algebraic attack
  surface.
* `EdDSAConfig.storedSignatureScheme_eufCma_eq_rederived`,
  `EdDSAConfig.storedSignatureScheme_sufCma_eq_rederived`: exact distribution equality of the
  formal `Cslib.Crypto.Signature.Scheme` EUF-CMA and SUF-CMA experiments for Countermeasures 1
  and 2 against *every* `Forger`.
-/

public section

namespace Papers.arxiv_2308_15009

open Cslib Cslib.Crypto Cslib.Crypto.Signature

namespace EdDSAConfig

section AlgebraicCountermeasures

variable {E : Type*} [AddCommGroup E] {SK M : Type*} (cfg : EdDSAConfig E SK M)

/-- **Countermeasure 1 (`subsec:store`, `main.tex:313-336`, Listing `lst:safekeygen`)**: a stored
EdDSA keypair binding `sk` together with its derived public key `pk = derivePublicKey sk` (as in
Libsodium's 64-byte / 114-byte secret-key layout). -/
@[ext]
structure StoredKeyPair where
  /-- The secret key / seed `sk`. -/
  sk : SK
  /-- The stored public key `pk`. -/
  pk : E
  /-- Key-binding invariant ensuring `pk` matches `sk`. -/
  pk_eq : pk = cfg.derivePublicKey sk

/-- Safe keypair generation bundling `sk` with `derivePublicKey sk` (`main.tex:321-329`). -/
def storedKeyGen (sk : SK) : cfg.StoredKeyPair :=
  ⟨sk, cfg.derivePublicKey sk, rfl⟩

@[simp] theorem storedKeyGen_sk (sk : SK) : (cfg.storedKeyGen sk).sk = sk := by rfl
@[simp] theorem storedKeyGen_pk (sk : SK) :
    (cfg.storedKeyGen sk).pk = cfg.derivePublicKey sk := by rfl

/-- **Countermeasure 1 signing (`subsec:store`, `main.tex:316, 336`)**: sign `m` using the stored
keypair `(sk, pk)` without accepting an external `pk` parameter. -/
def signWithStoredKey (kp : cfg.StoredKeyPair) (m : M) : EdDSASignature E :=
  cfg.sign m kp.sk kp.pk

/-- **Countermeasure 2 signing (`main.tex:338-361`, Listing `lst:safesign`)**: accept only `sk`
and `m`, re-deriving `pk = derivePublicKey sk` on every signing invocation. -/
def signWithRederivedKey (sk : SK) (m : M) : EdDSASignature E :=
  cfg.sign m sk (cfg.derivePublicKey sk)

/-- **Functional equivalence of Countermeasures 1 and 2 (`main.tex:313-361`)**: signing with any
valid `StoredKeyPair` produces the exact same signature as signing with public-key re-derivation.
-/
theorem signWithStoredKey_eq_signWithRederivedKey (kp : cfg.StoredKeyPair) (m : M) :
    cfg.signWithStoredKey kp m = cfg.signWithRederivedKey kp.sk m := by
  simp only [signWithStoredKey, signWithRederivedKey, kp.pk_eq]

/-- Correctness of Countermeasure 1 signing under Algorithm 2. -/
theorem signWithStoredKey_verify [DecidableEq E] (kp : cfg.StoredKeyPair) (m : M)
    (hpk : cfg.c • kp.pk ≠ 0) :
    cfg.verify m (cfg.signWithStoredKey kp m) kp.pk = true := by
  rw [cfg.signWithStoredKey_eq_signWithRederivedKey, kp.pk_eq]
  exact cfg.verify_sign_eq_true m kp.sk (kp.pk_eq ▸ hpk)

/-- Correctness of Countermeasure 2 signing under Algorithm 2. -/
theorem signWithRederivedKey_verify [DecidableEq E] (sk : SK) (m : M)
    (hpk : cfg.c • cfg.derivePublicKey sk ≠ 0) :
    cfg.verify m (cfg.signWithRederivedKey sk m) (cfg.derivePublicKey sk) = true :=
  cfg.verify_sign_eq_true m sk hpk

/-- **Elimination of the double-public-key oracle surface (`main.tex:298-362`)**: because neither
hardened API accepts an adversary-supplied `pk`, any two invocations on the same `(sk, m)` (even
across Countermeasures 1 and 2) return identical signatures `(R, S) = (R', S')`. -/
theorem hardened_same_message_eq (kp : cfg.StoredKeyPair) (m : M) :
    cfg.signWithStoredKey kp m = cfg.signWithRederivedKey kp.sk m ∧
      (cfg.signWithStoredKey kp m).R = (cfg.signWithRederivedKey kp.sk m).R ∧
      (cfg.signWithStoredKey kp m).S = (cfg.signWithRederivedKey kp.sk m).S := by
  have heq := cfg.signWithStoredKey_eq_signWithRederivedKey kp m
  exact ⟨heq, congrArg EdDSASignature.R heq, congrArg EdDSASignature.S heq⟩

/-- On either hardened API, subtracting two signing responses on the same `(sk, m)` collapses the
double-PK algebraic recovery equation to `0 = s * 0` (yielding zero algebraic information about
`s`). -/
theorem hardened_same_message_diff_zero (kp : cfg.StoredKeyPair) (m : M) :
    ((cfg.signWithStoredKey kp m).S : ZMod cfg.ℓ) -
        ((cfg.signWithRederivedKey kp.sk m).S : ZMod cfg.ℓ) = 0 ∧
      (cfg.challenge (cfg.signWithStoredKey kp m).R kp.pk m : ZMod cfg.ℓ) -
        (cfg.challenge (cfg.signWithRederivedKey kp.sk m).R (cfg.derivePublicKey kp.sk) m :
          ZMod cfg.ℓ) = 0 := by
  have hσ : cfg.signWithStoredKey kp m = cfg.signWithRederivedKey kp.sk m :=
    cfg.signWithStoredKey_eq_signWithRederivedKey kp m
  have hpk : kp.pk = cfg.derivePublicKey kp.sk := kp.pk_eq
  refine ⟨by rw [hσ, sub_self], ?_⟩
  rw [hσ, hpk, sub_self]

end AlgebraicCountermeasures

/-! ### Canonical `Cslib.Crypto.Signature.Scheme` Instantiations for Countermeasures 1 & 2 -/

section HardenedSchemes

variable {E SK M : Type} [AddCommGroup E] (cfg : EdDSAConfig E SK M)

private lemma stored_signer_eq_rederived (sk : SK) :
    Signer.ofSign (fun (kp : cfg.StoredKeyPair) m ↦ pure (cfg.signWithStoredKey kp m))
        (cfg.storedKeyGen sk) =
      Signer.ofSign (fun sk' m ↦ pure (cfg.signWithRederivedKey sk' m)) sk := by
  funext log m
  simp only [Signer.ofSign, cfg.signWithStoredKey_eq_signWithRederivedKey, storedKeyGen_sk]

variable [DecidableEq E]

/-- **Countermeasure 1 as a `Cslib.Crypto.Signature.Scheme`**: given a secret-key distribution
`skGen : ProbComp SK`, key generation outputs `(derivePublicKey sk, storedKeyGen sk)` and signing
takes only `(StoredKeyPair, M)`. -/
def storedSignatureScheme (skGen : ProbComp SK) :
    Signature.Scheme E cfg.StoredKeyPair M (EdDSASignature E) where
  keyGen := (fun sk ↦ (cfg.derivePublicKey sk, cfg.storedKeyGen sk)) <$> skGen
  sign kp m := pure (cfg.signWithStoredKey kp m)
  verify pk m sig := cfg.verify m sig pk

/-- **Countermeasure 2 as a `Cslib.Crypto.Signature.Scheme`**: given `skGen : ProbComp SK`,
key generation outputs `(derivePublicKey sk, sk)` and signing takes `(SK, M)` and re-derives `pk`
on each call. -/
def rederivedSignatureScheme (skGen : ProbComp SK) :
    Signature.Scheme E SK M (EdDSASignature E) where
  keyGen := (fun sk ↦ (cfg.derivePublicKey sk, sk)) <$> skGen
  sign sk m := pure (cfg.signWithRederivedKey sk m)
  verify pk m sig := cfg.verify m sig pk

/-- `storedSignatureScheme` satisfies `Cslib.Crypto.Signature.Scheme.Correct` whenever every
generated secret key yields a non-small-order public key. -/
theorem storedSignatureScheme_correct (skGen : ProbComp SK)
    (hvalid : ∀ sk ∈ (ProbComp.eval skGen).support, cfg.c • cfg.derivePublicKey sk ≠ 0) :
    (cfg.storedSignatureScheme skGen).Correct := by
  intro keys hkeys m σ hσ
  simp only [storedSignatureScheme, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  rcases hkeys with ⟨sk, hsk, rfl⟩
  simp only [storedSignatureScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
  subst hσ
  exact cfg.signWithStoredKey_verify (cfg.storedKeyGen sk) m (hvalid sk hsk)

/-- `rederivedSignatureScheme` satisfies `Cslib.Crypto.Signature.Scheme.Correct` whenever every
generated secret key yields a non-small-order public key. -/
theorem rederivedSignatureScheme_correct (skGen : ProbComp SK)
    (hvalid : ∀ sk ∈ (ProbComp.eval skGen).support, cfg.c • cfg.derivePublicKey sk ≠ 0) :
    (cfg.rederivedSignatureScheme skGen).Correct := by
  intro keys hkeys m σ hσ
  simp only [rederivedSignatureScheme, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  rcases hkeys with ⟨sk, hsk, rfl⟩
  simp only [rederivedSignatureScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
  subst hσ
  exact cfg.signWithRederivedKey_verify sk m (hvalid sk hsk)

variable [DecidableEq M]

/-- **Exact EUF-CMA equivalence of Countermeasures 1 and 2**: for *every* forger `A`, the formal
`Cslib.Crypto.Signature.Scheme.eufCmaExperiment` distributions of `storedSignatureScheme` and
`rederivedSignatureScheme` are identically equal. -/
theorem storedSignatureScheme_eufCma_eq_rederived (skGen : ProbComp SK)
    (A : Signature.Forger E M (EdDSASignature E)) :
    ProbComp.eval ((cfg.storedSignatureScheme skGen).eufCmaExperiment A) =
      ProbComp.eval ((cfg.rederivedSignatureScheme skGen).eufCmaExperiment A) := by
  simp only [Signature.Scheme.eufCmaExperiment, eval_forgeExperiment_eq,
    storedSignatureScheme, rederivedSignatureScheme, ProbComp.eval_map,
    PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sk _ ↦ ?_
  rw [cfg.stored_signer_eq_rederived sk]

/-- **Exact SUF-CMA equivalence of Countermeasures 1 and 2**: for *every* forger `A`, the formal
`Cslib.Crypto.Signature.Scheme.sufCmaExperiment` distributions of `storedSignatureScheme` and
`rederivedSignatureScheme` are identically equal. -/
theorem storedSignatureScheme_sufCma_eq_rederived (skGen : ProbComp SK)
    (A : Signature.Forger E M (EdDSASignature E)) :
    ProbComp.eval ((cfg.storedSignatureScheme skGen).sufCmaExperiment A) =
      ProbComp.eval ((cfg.rederivedSignatureScheme skGen).sufCmaExperiment A) := by
  simp only [Signature.Scheme.sufCmaExperiment, eval_forgeExperiment_eq,
    storedSignatureScheme, rederivedSignatureScheme, ProbComp.eval_map,
    PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sk _ ↦ ?_
  rw [cfg.stored_signer_eq_rederived sk]

/-- For both hardened schemes, EUF-CMA success probability is bounded above by SUF-CMA success
probability (direct instantiation of
`Cslib.Crypto.Signature.Scheme.succProbability_eufCmaExperiment_le`). -/
theorem succProbability_stored_eufCma_le_sufCma (skGen : ProbComp SK)
    (A : Signature.Forger E M (EdDSASignature E)) :
    ((cfg.storedSignatureScheme skGen).eufCmaExperiment A).succProbability ≤
      ((cfg.storedSignatureScheme skGen).sufCmaExperiment A).succProbability :=
  Signature.Scheme.succProbability_eufCmaExperiment_le _ A

end HardenedSchemes

end EdDSAConfig

end Papers.arxiv_2308_15009
