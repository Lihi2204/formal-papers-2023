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

public import Papers.arxiv_2308_15009.EdDSA
public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Crypto.Game.Experiment

import CslibFrontier.Crypto.Game
import CslibFrontier.Probability.PMF.Bind
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Double Public Key Signing Function Oracle Attack on EdDSA

This module formalizes Section 3.1 (`sec:attack`, `main.tex:166-210`) of Grierson, Chalkias,
Buchanan, and Maglaras, *Double Public Key Signing Function Oracle Attack on EdDSA Software
Implementations* (`arXiv:2308.15009`), both algebraically and as an explicit 2-query adversary in
`CslibFrontier`'s formal forgery experiment framework (`Cslib.Crypto.forgeExperiment`).

## Main definitions

* `EdDSAConfig.signingOracle`: the fixed-`(sk, m)` public-key signing oracle
  `𝒪_{sign_{sk, m}}(pk)` accepting arbitrary public keys `pk` (`main.tex:175`).
* `recoverScalar`: Step 2.3 algebraic key-recovery formula `(S - S') * (e - e')⁻¹ mod ℓ`
  (`main.tex:195-198`).
* `EdDSAConfig.forgeSignature`: arbitrary-message signing from a recovered scalar `sRec : ZMod ℓ`
  and any adversary-chosen nonce `r*` (`main.tex:202-210`).
* `EdDSAConfig.vulnerableSigner`, `EdDSAConfig.doublePkForger`: formal `Cslib.Crypto.Signer` and
  2-query `ProbOracleComp` adversary modeling the vulnerable two-key signing API (cf. Listing 1,
  `main.tex:285-298`).
* `EdDSAConfig.doublePkEufCmaExperiment`, `EdDSAConfig.doublePkSufCmaExperiment`: EUF-CMA and
  SUF-CMA forgery experiments against the vulnerable EdDSA signing API.

## Main results

* `EdDSAConfig.signingOracle_same_R`: Step 1.3 — two oracle queries on `pk₁, pk₂` share the exact
  same commitment point `R = R'` (`main.tex:177-182`).
* `EdDSAConfig.signingOracle_S_sub_eq`: Step 2.2 — `S - S' = s * (e - e')` in `ZMod ℓ`
  (`main.tex:186-194`).
* `EdDSAConfig.recoverScalar_eq_secret_of_isUnit` and `EdDSAConfig.recoverScalar_eq_secret`:
  Step 2.3 — exact recovery of `(s : ZMod ℓ)` whenever `e - e'` is invertible mod `ℓ` (in
  particular whenever `ℓ` is prime and `e ≠ e'` in `ZMod ℓ`; `main.tex:195-198`).
* `EdDSAConfig.signingOracle_eq_of_challenge_eq`: sharpness of the non-collision hypothesis
  `e ≠ e' (mod ℓ)`.
* `EdDSAConfig.forgeSignature_verifyEqCofactored` and `EdDSAConfig.forgeSignature_verify_eq_true`:
  arbitrary-message forgery passing Algorithm 2 for any message `m*` and nonce `r*`
  (`main.tex:202-210`).
* `EdDSAConfig.doublePkAttack_forges_arbitrary_message`: end-to-end 2-query attack recovering
  `(s : ZMod ℓ)` and forging a valid signature on any target message `m*`.
* `EdDSAConfig.isQueryBounded_doublePkForger`,
  `EdDSAConfig.succProbability_doublePkEufCma_eq_one`,
  `EdDSAConfig.succProbability_doublePkSufCma_eq_one`: the 2-query adversary wins both the formal
  EUF-CMA and SUF-CMA forgery experiments on `Cslib.Crypto.forgeExperiment` with probability `1`.
-/

public section

namespace Papers.arxiv_2308_15009

open Cslib Cslib.Crypto

/-- **Step 2.3 (`main.tex:195-198`)**: algebraic private scalar recovery formula
`(S₁ - S₂) * (e₁ - e₂)⁻¹` in `ZMod ℓ`. -/
def recoverScalar (ℓ : ℕ) (S₁ S₂ : ℕ) (e₁ e₂ : ZMod ℓ) : ZMod ℓ :=
  ((S₁ : ZMod ℓ) - (S₂ : ZMod ℓ)) * (e₁ - e₂)⁻¹

namespace EdDSAConfig

section AlgebraicAttack

variable {E : Type*} [AddCommGroup E] {SK M : Type*} (cfg : EdDSAConfig E SK M)

/-- The EdDSA public-key signing oracle `𝒪_{sign_{sk, m}}(pk)` with fixed secret key `sk` and
message `m`, accepting an arbitrary adversary-supplied public key `pk` (`main.tex:175`). -/
def signingOracle (sk : SK) (m : M) (pk : E) : EdDSASignature E :=
  cfg.sign m sk pk

/-- The commitment point `R` returned by `signingOracle` equals `nonceScalar sk m • basePoint`. -/
theorem signingOracle_R (sk : SK) (m : M) (pk : E) :
    (cfg.signingOracle sk m pk).R = cfg.nonceScalar sk m • cfg.basePoint :=
  cfg.sign_R m sk pk

/-- **Step 1.3 (`main.tex:177-182`)**: querying `𝒪_{sign_{sk, m}}` with any two public keys
`pk₁` and `pk₂` returns signatures sharing the exact same commitment point `R = R'`. -/
theorem signingOracle_same_R (sk : SK) (m : M) (pk₁ pk₂ : E) :
    (cfg.signingOracle sk m pk₁).R = (cfg.signingOracle sk m pk₂).R :=
  cfg.sign_R_independent_of_pk m sk pk₁ pk₂

/-- **Step 2.1–2.2 (`main.tex:186-194`)**: subtracting the `S`-components of two oracle responses
`σ₁ = 𝒪(pk₁)` and `σ₂ = 𝒪(pk₂)` cancels the deterministic nonce `r` and yields
`S₁ - S₂ = s * (e₁ - e₂)` in `ZMod ℓ`. -/
theorem signingOracle_S_sub_eq (sk : SK) (m : M) (pk₁ pk₂ : E) :
    ((cfg.signingOracle sk m pk₁).S : ZMod cfg.ℓ) -
        ((cfg.signingOracle sk m pk₂).S : ZMod cfg.ℓ) =
      (cfg.secretScalar sk : ZMod cfg.ℓ) *
        ((cfg.challenge (cfg.signingOracle sk m pk₁).R pk₁ m : ZMod cfg.ℓ) -
          (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₂ m : ZMod cfg.ℓ)) := by
  have hR : (cfg.signingOracle sk m pk₂).R = (cfg.signingOracle sk m pk₁).R :=
    (cfg.signingOracle_same_R sk m pk₁ pk₂).symm
  have hS₁ : ((cfg.signingOracle sk m pk₁).S : ZMod cfg.ℓ) =
      (cfg.nonceScalar sk m : ZMod cfg.ℓ) +
        (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₁ m : ZMod cfg.ℓ) *
          (cfg.secretScalar sk : ZMod cfg.ℓ) :=
    cfg.sign_S_cast_zmod m sk pk₁
  have hS₂ : ((cfg.signingOracle sk m pk₂).S : ZMod cfg.ℓ) =
      (cfg.nonceScalar sk m : ZMod cfg.ℓ) +
        (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₂ m : ZMod cfg.ℓ) *
          (cfg.secretScalar sk : ZMod cfg.ℓ) := by
    have h := cfg.sign_S_cast_zmod m sk pk₂
    change ((cfg.signingOracle sk m pk₂).S : ZMod cfg.ℓ) =
      (cfg.nonceScalar sk m : ZMod cfg.ℓ) +
        (cfg.challenge (cfg.signingOracle sk m pk₂).R pk₂ m : ZMod cfg.ℓ) *
          (cfg.secretScalar sk : ZMod cfg.ℓ) at h
    rw [hR] at h
    exact h
  rw [hS₁, hS₂]
  ring

/-- **Step 2.3 (`main.tex:195-198`, general modulus)**: whenever `e₁ - e₂` is a unit in `ZMod ℓ`,
`recoverScalar` recovers the exact secret signing scalar modulo `ℓ`. -/
theorem recoverScalar_eq_secret_of_isUnit (sk : SK) (m : M) (pk₁ pk₂ : E)
    (hunit : IsUnit ((cfg.challenge (cfg.signingOracle sk m pk₁).R pk₁ m : ZMod cfg.ℓ) -
      (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₂ m : ZMod cfg.ℓ))) :
    recoverScalar cfg.ℓ (cfg.signingOracle sk m pk₁).S (cfg.signingOracle sk m pk₂).S
      (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₁ m)
      (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₂ m) =
      (cfg.secretScalar sk : ZMod cfg.ℓ) := by
  unfold recoverScalar
  rw [cfg.signingOracle_S_sub_eq sk m pk₁ pk₂, mul_assoc, ZMod.mul_inv_of_unit _ hunit, mul_one]

/-- **Step 2.3 (`main.tex:195-198`, prime order `ℓ`)**: when `ℓ` is prime and the two challenges
differ modulo `ℓ` (`e₁ ≠ e₂` in `ZMod ℓ`), `recoverScalar` recovers `(s : ZMod ℓ)`. -/
theorem recoverScalar_eq_secret [Fact cfg.ℓ.Prime] (sk : SK) (m : M) (pk₁ pk₂ : E)
    (hne : (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₁ m : ZMod cfg.ℓ) ≠
      (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₂ m : ZMod cfg.ℓ)) :
    recoverScalar cfg.ℓ (cfg.signingOracle sk m pk₁).S (cfg.signingOracle sk m pk₂).S
      (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₁ m)
      (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₂ m) =
      (cfg.secretScalar sk : ZMod cfg.ℓ) := by
  have hsub : (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₁ m : ZMod cfg.ℓ) -
      (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₂ m : ZMod cfg.ℓ) ≠ 0 :=
    sub_ne_zero.mpr hne
  exact cfg.recoverScalar_eq_secret_of_isUnit sk m pk₁ pk₂ (isUnit_iff_ne_zero.mpr hsub)

/-- **Sharpness of the distinct-challenge condition**: if the two oracle queries collide in the
challenge hash modulo `ℓ` (`e₁ = e₂` in `ZMod ℓ`), then both queries return identical signatures
`σ₁ = σ₂` (so no algebraic elimination of `r` can occur). -/
theorem signingOracle_eq_of_challenge_eq (sk : SK) (m : M) (pk₁ pk₂ : E)
    (heq : (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₁ m : ZMod cfg.ℓ) =
      (cfg.challenge (cfg.signingOracle sk m pk₁).R pk₂ m : ZMod cfg.ℓ)) :
    cfg.signingOracle sk m pk₁ = cfg.signingOracle sk m pk₂ := by
  have hR : (cfg.signingOracle sk m pk₁).R = (cfg.signingOracle sk m pk₂).R :=
    cfg.signingOracle_same_R sk m pk₁ pk₂
  have hS : ((cfg.signingOracle sk m pk₁).S : ZMod cfg.ℓ) =
      ((cfg.signingOracle sk m pk₂).S : ZMod cfg.ℓ) := by
    have hsub := cfg.signingOracle_S_sub_eq sk m pk₁ pk₂
    rw [heq, sub_self, mul_zero] at hsub
    exact sub_eq_zero.mp hsub
  have hS_nat : (cfg.signingOracle sk m pk₁).S = (cfg.signingOracle sk m pk₂).S := by
    have hval := congrArg ZMod.val hS
    have hlt₁ : (cfg.signingOracle sk m pk₁).S < cfg.ℓ := cfg.sign_S_lt m sk pk₁
    have hlt₂ : (cfg.signingOracle sk m pk₂).S < cfg.ℓ := cfg.sign_S_lt m sk pk₂
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
  exact EdDSASignature.ext hR hS_nat

/-- **Arbitrary-message forgery construction (`main.tex:202-210`)**: given the recovered modular
scalar `sRec : ZMod ℓ`, true public key `pkTrue`, any chosen nonce `rStar : ℕ`, and any target
message `mStar : M`, construct `(R*, S*)` with `R* = r* • G` and
`S* = (r* + H(R* || pkTrue || m*) * sRec.val) mod ℓ`. -/
def forgeSignature (sRec : ZMod cfg.ℓ) (pkTrue : E) (rStar : ℕ) (mStar : M) :
    EdDSASignature E :=
  let RStar := rStar • cfg.basePoint
  ⟨RStar, (rStar + cfg.challenge RStar pkTrue mStar * sRec.val) % cfg.ℓ⟩

@[simp] theorem forgeSignature_R (sRec : ZMod cfg.ℓ) (pkTrue : E) (rStar : ℕ) (mStar : M) :
    (cfg.forgeSignature sRec pkTrue rStar mStar).R = rStar • cfg.basePoint := by rfl

@[simp] theorem forgeSignature_S (sRec : ZMod cfg.ℓ) (pkTrue : E) (rStar : ℕ) (mStar : M) :
    (cfg.forgeSignature sRec pkTrue rStar mStar).S =
      (rStar + cfg.challenge (rStar • cfg.basePoint) pkTrue mStar * sRec.val) % cfg.ℓ := by rfl

/-- The forged scalar `S*` always lies in `{0, ..., ℓ - 1}`. -/
theorem forgeSignature_S_lt (sRec : ZMod cfg.ℓ) (pkTrue : E) (rStar : ℕ) (mStar : M) :
    (cfg.forgeSignature sRec pkTrue rStar mStar).S < cfg.ℓ :=
  Nat.mod_lt _ cfg.order_pos

/-- **Forged verification identity (`main.tex:203-209`)**: whenever `sRec = (s : ZMod ℓ)` and
`pkTrue = s • G`, the forged signature `(R*, S*)` satisfies the cofactored verification equation
`c • (S* • G) = c • R* + c • (H(R* || pkTrue || m*) • pkTrue)` for *every* message `m*` and *every*
nonce `r*`. -/
theorem forgeSignature_verifyEqCofactored {s : ℕ} {sRec : ZMod cfg.ℓ}
    (hs : sRec = (s : ZMod cfg.ℓ)) (rStar : ℕ) (mStar : M) :
    cfg.verifyEqCofactored mStar (cfg.forgeSignature sRec (s • cfg.basePoint) rStar mStar)
      (s • cfg.basePoint) := by
  rw [verifyEqCofactored_iff]
  simp only [forgeSignature_R, forgeSignature_S]
  have hs_smul : sRec.val • cfg.basePoint = s • cfg.basePoint := by
    apply cfg.smul_basePoint_eq_of_zmod_eq
    rw [ZMod.natCast_zmod_val, hs]
  rw [cfg.mod_order_smul_basePoint, add_nsmul, mul_nsmul', hs_smul, smul_add]

/-- **Full Algorithm 2 acceptance of forged signatures (`main.tex:202-210`)**: whenever
`sRec = (s : ZMod ℓ)` and `pkTrue = s • G` is non-small-order (`c • pkTrue ≠ 0`), `forgeSignature`
passes every check of Algorithm 2 (`cfg.verify`) on *any* message `m*` and *any* nonce `r*`. -/
theorem forgeSignature_verify_eq_true [DecidableEq E] {s : ℕ} {sRec : ZMod cfg.ℓ}
    (hs : sRec = (s : ZMod cfg.ℓ)) (hpk : cfg.c • (s • cfg.basePoint) ≠ 0)
    (rStar : ℕ) (mStar : M) :
    cfg.verify mStar (cfg.forgeSignature sRec (s • cfg.basePoint) rStar mStar)
      (s • cfg.basePoint) = true :=
  (cfg.verify_eq_true_iff _ _ _).mpr
    ⟨cfg.forgeSignature_S_lt sRec _ rStar mStar, hpk,
      cfg.forgeSignature_verifyEqCofactored hs rStar mStar⟩

/-- **End-to-end Double Public Key Signing Function Oracle Attack (`main.tex:175-210`)**:
given access to `𝒪_{sign_{sk, m₀}}`, two public keys `pk₁, pk₂` producing distinct challenges
mod `ℓ` (with prime `ℓ`), and a non-small-order true public key `pkTrue = derivePublicKey sk`, the
adversary recovers `(s : ZMod ℓ)` in 2 oracle queries and produces a signature accepted by
Algorithm 2 on *any* target message `mStar` and *any* nonce `rStar`. -/
theorem doublePkAttack_forges_arbitrary_message [DecidableEq E] [Fact cfg.ℓ.Prime]
    (sk : SK) (m₀ : M) (pk₁ pk₂ : E)
    (hpk : cfg.c • cfg.derivePublicKey sk ≠ 0)
    (hne : (cfg.challenge (cfg.signingOracle sk m₀ pk₁).R pk₁ m₀ : ZMod cfg.ℓ) ≠
      (cfg.challenge (cfg.signingOracle sk m₀ pk₁).R pk₂ m₀ : ZMod cfg.ℓ))
    (rStar : ℕ) (mStar : M) :
    recoverScalar cfg.ℓ (cfg.signingOracle sk m₀ pk₁).S (cfg.signingOracle sk m₀ pk₂).S
        (cfg.challenge (cfg.signingOracle sk m₀ pk₁).R pk₁ m₀)
        (cfg.challenge (cfg.signingOracle sk m₀ pk₁).R pk₂ m₀) =
        (cfg.secretScalar sk : ZMod cfg.ℓ) ∧
      cfg.verify mStar
        (cfg.forgeSignature
          (recoverScalar cfg.ℓ (cfg.signingOracle sk m₀ pk₁).S (cfg.signingOracle sk m₀ pk₂).S
            (cfg.challenge (cfg.signingOracle sk m₀ pk₁).R pk₁ m₀)
            (cfg.challenge (cfg.signingOracle sk m₀ pk₁).R pk₂ m₀))
          (cfg.derivePublicKey sk) rStar mStar)
        (cfg.derivePublicKey sk) = true := by
  have hrec := cfg.recoverScalar_eq_secret sk m₀ pk₁ pk₂ hne
  refine ⟨hrec, ?_⟩
  rw [cfg.derivePublicKey_eq_smul sk] at hpk ⊢
  exact cfg.forgeSignature_verify_eq_true hrec hpk rStar mStar

end AlgebraicAttack

/-! ### Game-Based EUF-CMA and SUF-CMA Break in `CslibFrontier` (`Cslib.Crypto.forgeExperiment`) -/

section GameBreak

variable {E SK M : Type} [AddCommGroup E] (cfg : EdDSAConfig E SK M)

/-- Vulnerable EdDSA signing policy (`Cslib.Crypto.Signer`) modeling APIs such as OpenGNB
(Listing 1, `main.tex:285-298`) that accept both the message `m` and an adversary-supplied public
key `pkIn` as separate inputs to `sign`. -/
def vulnerableSigner : Signer SK (M × E) (EdDSASignature E) :=
  Signer.ofSign fun sk q ↦ pure (cfg.sign q.1 sk q.2)

/-- Explicit 2-query `ProbOracleComp` adversary executing Steps 1–2 and arbitrary-message forgery
against `vulnerableSigner` (`main.tex:175-210`). Given `pkTrue`, it queries `(m₀, pk₁)` and
`(m₀, pk₂)`, recovers `sRec`, and outputs
`((mStar, pkTrue), forgeSignature sRec pkTrue rStar mStar)`. -/
def doublePkForger (m₀ : M) (pk₁ pk₂ : E) (mStar : M) (rStar : ℕ) :
    E → ProbOracleComp (fun _ : M × E ↦ EdDSASignature E) ((M × E) × EdDSASignature E) :=
  fun pkTrue ↦ do
    let σ₁ ← ProbOracleComp.query (m₀, pk₁)
    let σ₂ ← ProbOracleComp.query (m₀, pk₂)
    let e₁ : ZMod cfg.ℓ := cfg.challenge σ₁.R pk₁ m₀
    let e₂ : ZMod cfg.ℓ := cfg.challenge σ₁.R pk₂ m₀
    let sRec := recoverScalar cfg.ℓ σ₁.S σ₂.S e₁ e₂
    return ((mStar, pkTrue), cfg.forgeSignature sRec pkTrue rStar mStar)

/-- The adversary `doublePkForger` makes at most `2` queries to the signing oracle. -/
theorem isQueryBounded_doublePkForger (m₀ : M) (pk₁ pk₂ : E) (mStar : M) (rStar : ℕ) (pkTrue : E) :
    (cfg.doublePkForger m₀ pk₁ pk₂ mStar rStar pkTrue).IsQueryBounded 2 := by
  unfold doublePkForger
  have h1 :
      (ProbOracleComp.query (spec := fun _ : M × E ↦ EdDSASignature E) (m₀, pk₁)).IsQueryBounded
        1 :=
    ProbOracleComp.IsQueryBounded.query (m₀, pk₁)
  have h2 :
      (ProbOracleComp.query (spec := fun _ : M × E ↦ EdDSASignature E) (m₀, pk₂)).IsQueryBounded
        1 :=
    ProbOracleComp.IsQueryBounded.query (m₀, pk₂)
  have hrest : ∀ σ₁ : EdDSASignature E,
      (ProbOracleComp.query (spec := fun _ : M × E ↦ EdDSASignature E) (m₀, pk₂) >>=
        fun σ₂ ↦ pure ((mStar, pkTrue), cfg.forgeSignature
          (recoverScalar cfg.ℓ σ₁.S σ₂.S (cfg.challenge σ₁.R pk₁ m₀) (cfg.challenge σ₁.R pk₂ m₀))
          pkTrue rStar mStar)).IsQueryBounded 1 :=
    fun _ ↦ OracleComp.IsCostBounded.bind h2 (fun _ ↦ OracleComp.IsCostBounded.pure _ 0)
  exact OracleComp.IsCostBounded.bind h1 hrest

private lemma eval_runLogWith_doublePkForger (sk : SK) (pkTrue : E)
    (m₀ : M) (pk₁ pk₂ : E) (mStar : M) (rStar : ℕ) :
    ProbComp.eval ((cfg.doublePkForger m₀ pk₁ pk₂ mStar rStar pkTrue).runLogWith
        (cfg.vulnerableSigner sk)) =
      PMF.pure
        (((mStar, pkTrue),
          cfg.forgeSignature
            (recoverScalar cfg.ℓ (cfg.sign m₀ sk pk₁).S (cfg.sign m₀ sk pk₂).S
              (cfg.challenge (cfg.sign m₀ sk pk₁).R pk₁ m₀)
              (cfg.challenge (cfg.sign m₀ sk pk₁).R pk₂ m₀))
            pkTrue rStar mStar),
          [((m₀, pk₁), cfg.sign m₀ sk pk₁), ((m₀, pk₂), cfg.sign m₀ sk pk₂)]) := by
  simp only [doublePkForger, vulnerableSigner, Signer.ofSign, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, ProbOracleComp.logOracle_run, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.map, Function.comp_apply, PMF.pure_bind, List.nil_append, List.cons_append]

variable [DecidableEq E] [DecidableEq M]

/-- EUF-CMA forgery experiment (`Cslib.Crypto.forgeExperiment` with `freshMessage`) against the
vulnerable two-argument EdDSA signing API. The candidate `((mStar, pkOut), sig)` must verify under
the true public key `pkTrue` (`pkOut = pkTrue` and `cfg.verify mStar sig pkTrue = true`) and
`(mStar, pkOut)` must not have been queried. -/
def doublePkEufCmaExperiment (keyGen : ProbComp (E × SK))
    (A : E → ProbOracleComp (fun _ : M × E ↦ EdDSASignature E) ((M × E) × EdDSASignature E)) :
    Experiment :=
  forgeExperiment keyGen cfg.vulnerableSigner
    (fun pkTrue _ q sig ↦ decide (q.2 = pkTrue) && cfg.verify q.1 sig pkTrue)
    freshMessage A

/-- SUF-CMA forgery experiment (`Cslib.Crypto.forgeExperiment` with `freshPair`) against the
vulnerable two-argument EdDSA signing API. -/
def doublePkSufCmaExperiment (keyGen : ProbComp (E × SK))
    (A : E → ProbOracleComp (fun _ : M × E ↦ EdDSASignature E) ((M × E) × EdDSASignature E)) :
    Experiment :=
  forgeExperiment keyGen cfg.vulnerableSigner
    (fun pkTrue _ q sig ↦ decide (q.2 = pkTrue) && cfg.verify q.1 sig pkTrue)
    freshPair A

/-- **EUF-CMA Break with Probability `1` (`main.tex:175-210`)**: for any key generator producing
valid non-small-order EdDSA keypairs `(derivePublicKey sk, sk)` where `pk₁, pk₂` yield distinct
challenges modulo prime `ℓ` on `m₀`, the 2-query adversary `doublePkForger` wins the formal
EUF-CMA experiment `doublePkEufCmaExperiment` on any fresh message `mStar ≠ m₀` with probability
`1`. -/
theorem succProbability_doublePkEufCma_eq_one [Fact cfg.ℓ.Prime]
    (keyGen : ProbComp (E × SK))
    (m₀ : M) (pk₁ pk₂ : E) (mStar : M) (rStar : ℕ)
    (hfresh : mStar ≠ m₀)
    (hkeys : ∀ keys ∈ (ProbComp.eval keyGen).support,
      keys.1 = cfg.derivePublicKey keys.2 ∧
      cfg.c • keys.1 ≠ 0 ∧
      (cfg.challenge (cfg.signingOracle keys.2 m₀ pk₁).R pk₁ m₀ : ZMod cfg.ℓ) ≠
        (cfg.challenge (cfg.signingOracle keys.2 m₀ pk₁).R pk₂ m₀ : ZMod cfg.ℓ)) :
    Experiment.succProbability
      (cfg.doublePkEufCmaExperiment keyGen (cfg.doublePkForger m₀ pk₁ pk₂ mStar rStar)) = 1 := by
  have heval : ProbComp.eval
      (cfg.doublePkEufCmaExperiment keyGen (cfg.doublePkForger m₀ pk₁ pk₂ mStar rStar)) =
      PMF.pure true := by
    rw [doublePkEufCmaExperiment, eval_forgeExperiment_eq]
    have hbind : ((ProbComp.eval keyGen).bind fun ⟨pkTrue, sk⟩ ↦
        (ProbComp.eval ((cfg.doublePkForger m₀ pk₁ pk₂ mStar rStar pkTrue).runLogWith
          (cfg.vulnerableSigner sk))).map fun ⟨⟨q, sig⟩, log⟩ ↦
            (decide (q.2 = pkTrue) && cfg.verify q.1 sig pkTrue) && freshMessage q sig log) =
        (ProbComp.eval keyGen).bind fun _ ↦ PMF.pure true := by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pkTrue, sk⟩ hmem ↦ ?_
      dsimp only
      obtain ⟨hpkEq, hpkNe, hne⟩ := hkeys (pkTrue, sk) hmem
      rw [cfg.eval_runLogWith_doublePkForger sk pkTrue m₀ pk₁ pk₂ mStar rStar]
      simp only [PMF.map, Function.comp_apply, PMF.pure_bind]
      have hattack := cfg.doublePkAttack_forges_arbitrary_message sk m₀ pk₁ pk₂
        (hpkEq ▸ hpkNe) hne rStar mStar
      have hpkEq' : pkTrue = cfg.derivePublicKey sk := hpkEq
      have hver : cfg.verify mStar
          (cfg.forgeSignature (recoverScalar cfg.ℓ (cfg.sign m₀ sk pk₁).S (cfg.sign m₀ sk pk₂).S
            (cfg.challenge (cfg.sign m₀ sk pk₁).R pk₁ m₀)
            (cfg.challenge (cfg.sign m₀ sk pk₁).R pk₂ m₀)) pkTrue rStar mStar)
          pkTrue = true := by
        rw [hpkEq']
        exact hattack.2
      have hfm : freshMessage (mStar, pkTrue)
          (cfg.forgeSignature (recoverScalar cfg.ℓ (cfg.sign m₀ sk pk₁).S (cfg.sign m₀ sk pk₂).S
            (cfg.challenge (cfg.sign m₀ sk pk₁).R pk₁ m₀)
            (cfg.challenge (cfg.sign m₀ sk pk₁).R pk₂ m₀)) pkTrue rStar mStar)
          [((m₀, pk₁), cfg.sign m₀ sk pk₁), ((m₀, pk₂), cfg.sign m₀ sk pk₂)] = true := by
        simp only [freshMessage, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq, decide_eq_true_eq]
        rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hfresh hm
      simp only [hver, hfm, decide_true, Bool.and_self]
    rw [hbind, PMF.bind_const]
  apply NNReal.coe_injective
  rw [Experiment.coe_succProbability, heval]
  simp

/-- **SUF-CMA Break with Probability `1` (`main.tex:175-210`)**: the same 2-query adversary also
wins the formal SUF-CMA experiment `doublePkSufCmaExperiment` with probability `1`. -/
theorem succProbability_doublePkSufCma_eq_one [Fact cfg.ℓ.Prime]
    (keyGen : ProbComp (E × SK))
    (m₀ : M) (pk₁ pk₂ : E) (mStar : M) (rStar : ℕ)
    (hfresh : mStar ≠ m₀)
    (hkeys : ∀ keys ∈ (ProbComp.eval keyGen).support,
      keys.1 = cfg.derivePublicKey keys.2 ∧
      cfg.c • keys.1 ≠ 0 ∧
      (cfg.challenge (cfg.signingOracle keys.2 m₀ pk₁).R pk₁ m₀ : ZMod cfg.ℓ) ≠
        (cfg.challenge (cfg.signingOracle keys.2 m₀ pk₁).R pk₂ m₀ : ZMod cfg.ℓ)) :
    Experiment.succProbability
      (cfg.doublePkSufCmaExperiment keyGen (cfg.doublePkForger m₀ pk₁ pk₂ mStar rStar)) = 1 := by
  have hle : Experiment.succProbability
      (cfg.doublePkEufCmaExperiment keyGen (cfg.doublePkForger m₀ pk₁ pk₂ mStar rStar)) ≤
      Experiment.succProbability
      (cfg.doublePkSufCmaExperiment keyGen (cfg.doublePkForger m₀ pk₁ pk₂ mStar rStar)) :=
    succProbability_forgeExperiment_freshMessage_le _
  have heq1 := cfg.succProbability_doublePkEufCma_eq_one keyGen m₀ pk₁ pk₂ mStar rStar hfresh hkeys
  have htop : Experiment.succProbability
      (cfg.doublePkSufCmaExperiment keyGen (cfg.doublePkForger m₀ pk₁ pk₂ mStar rStar)) ≤ 1 :=
    Game.succProbability_le_one _
  exact le_antisymm htop (heq1 ▸ hle)

end GameBreak

end EdDSAConfig

end Papers.arxiv_2308_15009
