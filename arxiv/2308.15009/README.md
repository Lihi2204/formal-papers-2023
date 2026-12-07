# Double Public Key Signing Function Oracle Attack on EdDSA Software Implementations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sam Grierson, Konstantinos Chalkias, William J Buchanan, and
Leandros Maglaras, *Double Public Key Signing Function Oracle Attack on EdDSA Software
Implementations* (`arXiv:2308.15009`).

## Source & Attribution

- **Title**: *Double Public Key Signing Function Oracle Attack on EdDSA Software Implementations*
- **Author(s)**: Sam Grierson, Konstantinos Chalkias, William J Buchanan, Leandros Maglaras
- **Copyright**: Copyright © 2023 Sam Grierson, Konstantinos Chalkias, William J Buchanan, Leandros Maglaras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.15009 (`arXiv:2308.15009`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical definitions, curve geometry, signing and verification
algorithms, algebraic key-recovery and forgery proofs, formal security-game breaks, API
countermeasures, and non-degenerate curve witnesses from `main.tex`
(`arXiv:2308.15009`). All declarations live inside `namespace Papers.arxiv_2308_15009` with zero
`sorry`s and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

| Module | Paper Sections (`main.tex`) | Contents |
| --- | --- | --- |
| `Papers.arxiv_2308_15009.TwistedEdwards` | §2 (`L87-95, L141`) | Twisted Edwards curves `a x² + y² = 1 + d x² y²`, bridge from `CslibFrontier`'s `EdwardsCurve`, decompression identities, completeness, and full `AddCommGroup` law (`CompleteTwistedEdwards.Point`). |
| `Papers.arxiv_2308_15009.GroupStructure` | §2 (`L89, L97-120`) | Curve group decomposition `E ≃+ ZMod ℓ × ZMod c`, point order trichotomy (small / mixed / prime order), and the Table 1 Ed448 modulus formalization note. |
| `Papers.arxiv_2308_15009.EdDSA` | §2.1–2.2 (`L121-164`) | Scalar clamping, Algorithm 1 (`alg:sign`), Algorithm 2 (`alg:vrfy`), signature malleability and uniqueness, small-order SBS analysis, cofactored vs. cofactorless verification, and Algorithm 2 formalization notes. |
| `Papers.arxiv_2308_15009.Attack` | §3.1 (`L166-210`) | 2-query algebraic private-scalar recovery (`recoverScalar`), arbitrary-message forgery (`forgeSignature`), and formal `Cslib.Crypto.forgeExperiment` EUF-CMA and SUF-CMA breaks with probability `1`. |
| `Papers.arxiv_2308_15009.Countermeasures` | §4 (`L280-362`) | Hardened Libsodium-style API countermeasures (stored keypair vs. on-the-fly public-key re-derivation) as `Cslib.Crypto.Signature.Scheme` instances, correctness, and exact EUF-CMA/SUF-CMA distribution equivalence. |
| `Papers.arxiv_2308_15009.Witness` | Non-vacuity across §2–4 | Explicit complete twisted Edwards curve `E_{-1, 2}(𝔽_37)` of order `40 = 8 * 5` witnessing every headline theorem unconditionally. |
| `Papers.arxiv_2308_15009` | Umbrella | Re-exports all six submodules above. |

## Main Formalized Results

All names below are in `namespace Papers.arxiv_2308_15009`.

- **Twisted Edwards Curve Arithmetic (`main.tex:87-95, 141`)**:
  - `TwistedEdwardsCurve`, `TwistedEdwardsCurve.ofEdwardsCurve`, `TwistedEdwardsCurve.add`,
    `TwistedEdwardsCurve.denom_ne_zero`, `TwistedEdwardsCurve.add_assoc`, and
    `CompleteTwistedEdwards.instAddCommGroupPoint` prove completeness and full abelian group
    structure over any field `F` with `IsSquare a` and `¬ IsSquare d`.
  - `TwistedEdwardsCurve.sq_x_mul_eq`, `TwistedEdwardsCurve.sq_x_eq_of_a_eq_neg_one`, and
    `TwistedEdwardsCurve.sq_x_eq_of_a_eq_one` establish the general decompression equation and its
    Ed25519 (`a = -1`) and Ed448 (`a = 1`) specializations.
- **Curve Group Structure & Point Classification (`main.tex:117-120`)**:
  - `GroupDecomposition.natCard_eq`, `GroupDecomposition.addOrderOf_basePoint`,
    `GroupDecomposition.addOrderOf_torsionGen`, `GroupDecomposition.existsUnique_decomp`,
    `GroupDecomposition.order_trichotomy`, `GroupDecomposition.isSmallOrder_iff_exists_torsionGen`,
    `GroupDecomposition.isSmallOrder_iff_cofactor_smul_eq_zero`, and
    `GroupDecomposition.isPrimeOrder_iff_addOrderOf_eq`.
- **EdDSA Signing, Verification & Verification Pitfalls (`main.tex:121-164`)**:
  - `clampScalar`, `eight_dvd_clampScalar`, `EdDSAConfig.sign` (Algorithm 1, `alg:sign`),
    `EdDSAConfig.sign_R_independent_of_pk`, `EdDSAConfig.verify` (Algorithm 2, `alg:vrfy`), and
    `EdDSAConfig.verify_sign_eq_true`.
  - Signature malleability and canonical uniqueness (`main.tex:147`):
    `EdDSAConfig.verifyEqCofactored_add_mul_order` and `EdDSAConfig.verify_S_unique`.
  - Small-order public key SBS vulnerability and rejection (`main.tex:162`):
    `EdDSAConfig.smallOrder_verifyEqCofactored_any_message` and
    `EdDSAConfig.verify_eq_false_of_smallOrder`.
  - Cofactored vs. cofactorless verification and torsion clearing (`main.tex:164`):
    `EdDSAConfig.verifyEqCofactorless_agree_of_order_smul`,
    `EdDSAConfig.verifyEqCofactorless_disagree_of_mixedOrder`,
    `EdDSAConfig.verifyEqCofactored_add_torsion`, and
    `EdDSAConfig.verifyEqCofactoredBadOrder_fails_clear`.
- **Double Public Key Signing Function Oracle Attack (`main.tex:166-210`)**:
  - Algebraic recovery and forgery: `EdDSAConfig.signingOracle_same_R` (Step 1.3),
    `EdDSAConfig.signingOracle_S_sub_eq` (Step 2.1–2.2),
    `EdDSAConfig.recoverScalar_eq_secret_of_isUnit` and `EdDSAConfig.recoverScalar_eq_secret`
    (Step 2.3), `EdDSAConfig.signingOracle_eq_of_challenge_eq` (sharpness of `e ≠ e' (mod ℓ)`),
    `EdDSAConfig.forgeSignature_verify_eq_true`, and
    `EdDSAConfig.doublePkAttack_forges_arbitrary_message`.
  - Formal cryptographic security-game breaks via `Cslib.Crypto.forgeExperiment`:
    `EdDSAConfig.isQueryBounded_doublePkForger` (`2` oracle queries),
    `EdDSAConfig.succProbability_doublePkEufCma_eq_one` (EUF-CMA winning probability `1`), and
    `EdDSAConfig.succProbability_doublePkSufCma_eq_one` (SUF-CMA winning probability `1`).
- **Hardened API Countermeasures (`main.tex:280-362`)**:
  - Countermeasure 1 (stored `(sk, pk)` pair, §4.1 `subsec:store`) and Countermeasure 2 (on-the-fly
    re-derivation, §4.2) formalized as `EdDSAConfig.storedSignatureScheme` and
    `EdDSAConfig.rederivedSignatureScheme` (`Cslib.Crypto.Signature.Scheme`).
  - `EdDSAConfig.signWithStoredKey_eq_signWithRederivedKey`,
    `EdDSAConfig.hardened_same_message_diff_zero`, `EdDSAConfig.storedSignatureScheme_correct`,
    `EdDSAConfig.rederivedSignatureScheme_correct`,
    `EdDSAConfig.storedSignatureScheme_eufCma_eq_rederived`,
    `EdDSAConfig.storedSignatureScheme_sufCma_eq_rederived`, and
    `EdDSAConfig.succProbability_stored_eufCma_le_sufCma`.
- **Concrete Non-Degenerate Witnesses (`Witness.lean`)**:
  - `witnessCurve` (`E_{-1, 2}(𝔽_37)` with `a = -1`, `d = 2`, `|E| = 40 = 8 * 5`),
    `witnessDecomp`, `witnessConfig`, `witness_natCard`, `witness_verify_sign`,
    `witness_doublePk_attack`, `witness_doublePkEufCma_eq_one`, `witness_doublePkSufCma_eq_one`,
    `witness_smallOrder_sbs_attack`, `witness_mixedOrder_cofactorless_disagreement`,
    `witness_badOrder_cofactor_fails`, and `witness_countermeasures_correct_and_equiv`.

## Upstream Reuse

This formalization builds directly on the following upstream library modules:

- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards` (`EdwardsCurve`,
    `EdwardsCurve.Point`, `EdwardsCurve.add`, `EdwardsCurve.denom_ne_zero`,
    `EdwardsCurve.mul_xy_eq_zero_of_two_eq_zero`)
  - `CslibFrontier.Crypto.Game.Forgery` (`Cslib.Crypto.Signer`, `forgeExperiment`, `freshMessage`,
    `freshPair`, `eval_forgeExperiment_eq`, `succProbability_forgeExperiment_freshMessage_le`)
  - `CslibFrontier.Crypto.Game.Experiment` (`Cslib.Crypto.Experiment`,
    `Experiment.succProbability`, `Experiment.coe_succProbability`)
  - `CslibFrontier.Crypto.Computational.Signature.Scheme` (`Cslib.Crypto.Signature.Scheme`,
    `Forger`, `Correct`, `eufCmaExperiment`, `sufCmaExperiment`,
    `succProbability_eufCmaExperiment_le`)
  - `CslibFrontier.Probability.PMF.Bind` (`Cslib.Probability.PMF.bind_congr_on_support`)
  - `CslibFrontier.Languages.Probabilistic.Oracle.QueryCount` (`ProbOracleComp.IsQueryBounded`)
- **`Mathlib`**:
  - `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point` (`WeierstrassCurve.Affine.Point`
    `AddCommGroup`, used for the birational transport proving twisted Edwards associativity)
  - `Mathlib.Data.ZMod.Basic`, `Mathlib.FieldTheory.Finite.Basic`,
    `Mathlib.GroupTheory.OrderOfElement`.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2308.15009`), we recorded
three minor mathematical typos in the source prose/pseudocode, each resolved cleanly in the
formalized definitions and witnessed by compiling proofs under standard Lean axioms:

1. **Ed448 field modulus (`main.tex:89`, Table 1 `main.tex:105`, `arXiv:2308.15009`)**: The text
   and Table 1 write the Ed448 field prime as $p = 2^{448} - 2^{244} - 1$ rather than the RFC 8032
   Goldilocks prime $2^{448} - 2^{224} - 1$. In `GroupStructure.lean`, `dvd_paperEd448Modulus` and
   `not_prime_paperEd448Modulus` prove that $181 \mid (2^{448} - 2^{244} - 1)$ and therefore the
   printed modulus is composite. Both `ed448RfcPrime` and `paperEd448Modulus` are recorded in
   `GroupStructure.lean`.
2. **Algorithm 2 point-encoding range check (`main.tex:156` vs. `main.tex:141`, `arXiv:2308.15009`)**:
   Line 2 of Algorithm 2 checks `|pk| ≥ ℓ` and `|R| ≥ ℓ` alongside `S ≥ ℓ`, whereas canonical
   point decompression (`main.tex:141`) reduces the $y$-coordinate modulo the field prime $p$, not
   the subgroup order $\ell$. For Ed25519 ($p = 2^{255} - 19$,
   $\ell = 2^{252} + 27742317777372353535851937790883648493$), the canonical RFC 8032 base point
   $G$ itself has $y_G = 4/5 \bmod p \ge \ell$, proved in `EdDSA.lean` as
   `ed25519Order_le_basePointY`. Accordingly, `EdDSAConfig.verify` retains the scalar range check
   `S < ℓ` (operating on already-decoded curve points `pk, R : E`).
3. **Algorithm 2 small-order public key quantifier (`main.tex:157` vs. `main.tex:162`, `arXiv:2308.15009`)**:
   Line 3 of Algorithm 2 literally writes `pk = t · T_c` for $\forall t \in \{0,\ldots,c-1\}$ and
   $\forall T_c \in E_{a,d}$. Whenever $c \ge 2$ and $E$ contains any nonzero point, that
   universally quantified condition is false for every `pk : E` (proved in `EdDSA.lean` as
   `not_literal_alg2_smallOrder_check`), so it would fail to reject small-order public keys. The
   prose in `main.tex:162` clarifies the intended existential check
   `∃ t < c, pk = t • T_c` (equivalently `c • pk = 0` when $\gcd(c, \ell) = 1$, proved in
   `GroupDecomposition.isSmallOrder_iff_cofactor_smul_eq_zero`), which `EdDSAConfig.verify`
   implements directly.

Two additional precision remarks reflected faithfully in the Lean statements:

- **Decompression formula (`main.tex:141`)**: The printed formula
  $x = \pm\sqrt{(y^2 - 1)/(d y^2 + 1)}$ corresponds to the Ed25519 parameter $a = -1$; in
  `TwistedEdwards.lean`, we prove the general twisted Edwards identity $x^2(d y^2 - a) = y^2 - 1$
  (`TwistedEdwardsCurve.sq_x_mul_eq`) together with both the $a = -1$ (`sq_x_eq_of_a_eq_neg_one`)
  and $a = 1$ (`sq_x_eq_of_a_eq_one`) specializations.
- **Modular scalar recovery and challenge non-collision (`main.tex:195-198`)**: Step 2.3 recovers
  the secret scalar modulo $\ell$ (which is exact for arbitrary-message forgery since
  $\ell \cdot G = 0$) and requires $e \not\equiv e' \pmod{\ell}$ so that $(e - e')^{-1} \bmod \ell$
  exists (`EdDSAConfig.recoverScalar_eq_secret`); `EdDSAConfig.signingOracle_eq_of_challenge_eq`
  shows this hypothesis is sharp, since colliding challenges produce identical oracle outputs.
