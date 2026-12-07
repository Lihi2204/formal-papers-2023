# A Multiparty Commutative Hashing Protocol based on the Discrete Logarithm Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Daniel Zentai, Mihail Plesa, and Robin Frot,
*A Multiparty Commutative Hashing Protocol based on the Discrete Logarithm Problem*
(`arXiv:2311.17498`).

## Source & Attribution

- **Title**: *A Multiparty Commutative Hashing Protocol based on the Discrete Logarithm Problem*
- **Author(s)**: Daniel Zentai, Mihail Plesa, Robin Frot
- **Copyright**: Copyright © 2023 Daniel Zentai, Mihail Plesa, Robin Frot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.17498 (`arXiv:2311.17498v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, security reductions, protocols, and
algebraic/privacy properties in Sections 2–5 and Section 7 of `arXiv:2311.17498` inside
`namespace Papers.arxiv_2311_17498`, proved unconditionally under standard Lean axioms.
Section 6 (*Implementation results*) consists solely of empirical Python runtime measurements and
curve-fit timings on Apple M1 Max hardware and is outside the scope of mathematical formalization.

### Upstream Reuse

Where definitions and theorems exist in upstream libraries, this formalization imports and builds
directly on their canonical carriers:

- **Mathlib**: `WeierstrassCurve`, `WeierstrassCurve.Affine.Point` (`AddCommGroup`),
  `IsPrimitiveRoot`, `ZMod`, and `Lagrange.basis`.
- **Cslib**: `Cslib.Crypto.Negligible` and `Cslib.Crypto.Protocols.SecretSharing.Shamir`
  (`Params`, `share`, `reconstruct`).
- **CslibFrontier**: `Cslib.Crypto.OneWay`, `Cslib.Crypto.OneWayOn`,
  `Cslib.Crypto.CollisionResistant`, `Cslib.Crypto.CollisionResistantForOn`,
  `Cslib.Crypto.HashFamily`, `Cslib.Crypto.HashFamily.oneWay_keyDigest`,
  `Cslib.Crypto.PrimeOrderGroupFamily`, `Cslib.Crypto.CyclicGroupFamily`,
  `Cslib.Crypto.schnorrGroups`, `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit`,
  `Cslib.Crypto.PrimeOrderGroupFamily.groupHash`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.collisionResistantForOn_groupHash`,
  `Cslib.Crypto.PrimeOrderGroupFamily.extractNat`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommitLaw_eq_uniform_of_ne_zero`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero`, and
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_restrict_share`.

## Modules & Source Correspondence

| Module | Source section (`main.tex`) | Main declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2311_17498.Preliminaries` | Sections 2–3 (`L147–190`) | `Negligible`, `IsNegligibleReal`, `negligible_iff_isNegligibleReal`, `HashFunction`, `OneWay`, `OneWayForOn`, `CollisionResistantForOn`, `IsDiscreteLog`, `PrimeOrderDiscreteLog`, `CyclicDiscreteLog`, `IsCommutativeHash`, `isCommutativeHash_exists_collision`, `not_collisionResistantForOn_of_polyTime_collision` |
| `Papers.arxiv_2311_17498.ChaumVanHeijstPfitzmann` | Section 4 (`L191–258`) | `SafePrimeParams`, `safePrimeParams7`, `cvhpHash`, `cvhpMultiHash`, `cvhpHash_collision_extract`, `not_cvhpMultiHash_eq_cvhpHash_sum`, `cvhpProtocol_dataOwner_dependent_counterexample`, `cvhpProtocolOutput_injective_message`, `schnorrDescOfSafePrime`, `primeOrderHash`, `primeOrderMultiHash`, `primeOrderMultiHash_eq_hash_sum`, `primeOrderProtocolRun_honest`, `primeOrderProtocolRun_owner_independent`, `primeOrderProtocolRun_perm_independent`, `primeOrderProtocolRun_injective_message`, `primeOrderProtocol_party_share_uniform`, `primeOrderMultiHash_oneWayForOn`, `schnorrMultiHash_oneWayForOn`, `primeOrderMultiHash_not_collisionResistantForOn` |
| `Papers.arxiv_2311_17498.SafePrimeOneWay` | Section 4 Theorem 1 (`L226–228`, literal Def. 7) | `SafePrimeGroup.Desc`, `safePrimeCyclicGroups`, `safePrimePrimitiveHashSetup`, `encodedSafePrimeMultiHash`, `safePrimeMultiHash_oneWayForOn` |
| `Papers.arxiv_2311_17498.EllipticCurveHash` | Section 5 (`L260–307`) | `IsECDiscreteLog`, `ecCvhpHash`, `ecCvhpHash_zero_zero`, `ecCvhpHash_collision_extract`, `EllipticCurveGroup.Desc`, `EllipticCurveGroup.desc5_7`, `ellipticCurveGroups`, `ecGroupHash_collisionResistantForOn`, `ecMultiHash_oneWayForOn`, `ecPointProtocolRun_honest`, `ecPointProtocolRun_owner_perm_independent` |
| `Papers.arxiv_2311_17498.ThresholdProtocol` | Section 7 (`L383–442`) | `lagrangeWeightAtZero_eq_prod`, `shamir_reconstruct_eq_sum_prod`, `lagrange_factor_eq_inv_one_sub`, `div_eq_prod_adjacent_quotients`, `lagrange_factor_from_adjacent_quotients`, `multiplyProtocol`, `multiplyProtocol_correct`, `multiplyProtocol_p1_view_uniform`, `multiplyProtocol_p2_view_uniform`, `multiplyProtocol_server_view_eq_of_mul_eq`, `thresholdProtocolRun_honest`, `thresholdProtocolRun_subset_and_owner_independent`, `thresholdProtocol_unauthorized_privacy`, `thresholdProtocol_doublePlaintext_honest`, `thresholdProtocol_corruptedServer_test_iff`, `thresholdProtocol_randomMask_uniform`, `thresholdProtocol_primitiveRoot_counterexample` |
| `Papers.arxiv_2311_17498` | All formalized sections | Re-exports all five submodules |

## Formalization Notes

1. **Exponent order in Section 4 (Equation (1), `main.tex:234–238`; Protocol, `main.tex:215–219`) and Section 7 (`main.tex:412`)**:
   In Definition 7 (`main.tex:195–197`, `arXiv:2311.17498`), `p = 2q + 1` is a safe prime and
   `a, b` are primitive elements of `GF(p)ˣ`, which have multiplicative order `p - 1 = 2q` rather
   than `q`, so `a ^ q = b ^ q = -1 ≠ 1` in `GF(p)ˣ`. Consequently, evaluating
   `h(x, y) = a ^ x * b ^ y mod p` on canonical representatives `x, y ∈ GF(q)` does not commute
   with addition in `GF(q)`:
   - Equation (1) (`H(x₁, …, xₙ, y₁, …, yₙ) = h(∑ xᵢ, ∑ yᵢ)` with sums in `GF(q)`) fails for
     every safe prime `p = 2q + 1`, every pair of primitive roots `a, b`, and every `n ≥ 2`
     (proved by `Papers.arxiv_2311_17498.not_cvhpMultiHash_eq_cvhpHash_sum`, inhabited on
     `p = 7, q = 3, a = 3, b = 5` via `safePrimeParams7`).
   - Data-owner independence of the Section 4 protocol (`main.tex:131, 144, 215–219`) fails for
     primitive roots of order `2q` (witnessed on `p = 7, q = 3, a = 3, b = 5` by
     `Papers.arxiv_2311_17498.cvhpProtocol_dataOwner_dependent_counterexample`).
   - The Section 7 threshold product equation (`main.tex:412`) likewise differs by the sign factor
     `a ^ q = -1` when integer exponent sums cross an odd multiple of `q` (witnessed on
     `p = 7, q = 3` by `Papers.arxiv_2311_17498.thresholdProtocol_primitiveRoot_counterexample`).

   **Repair & preservation of Theorem 1**: Restricting `a, b` to generators of the unique order-`q`
   quadratic-residue subgroup `G_q ⊂ GF(p)ˣ` (`Cslib.Crypto.schnorrGroups`, constructed from any
   safe prime with `q ≥ 3` by `schnorrDescOfSafePrime`) restores Equation (1), Section 4
   data-owner independence, Theorem 1 (`primeOrderMultiHash_oneWayForOn` /
   `schnorrMultiHash_oneWayForOn`), and Section 7 threshold correctness
   (`thresholdProtocolRun_honest`) verbatim. Moreover, Theorem 1 (`main.tex:226–228`) itself
   remains true even under the literal Definition 7 primitive-root parameters of order `2q`,
   which we prove directly without Equation (1) in
   `Papers.arxiv_2311_17498.safePrimeMultiHash_oneWayForOn`.

2. **Codomain of the elliptic-curve hash in Definition 9 (`main.tex:270–272`)**:
   Definition 9 states `h : (ℤ / nℤ)² → ℰ_p \ {𝒪}` with `h(k, l) = k · A + l · B` (also written
   `ℤ \ nℤ` in the source text). However, `h(0, 0) = 𝒪` (proved by
   `Papers.arxiv_2311_17498.ecCvhpHash_zero_zero`), and `n` pairs `(k, l)` map to `𝒪`. We
   formalize `h` into the full elliptic-curve group `ℰ_p` (`W.toAffine.Point`), under which
   Theorem 2 (`ecCvhpHash_collision_extract` and `ecGroupHash_collisionResistantForOn`) holds
   without restriction.

3. **Message type in the Section 5 elliptic-curve protocol (`main.tex:287, 299`)**:
   Line 287 describes the plaintext `m` as a point of `ℰ_p`, whereas Step 2 (`main.tex:299`)
   computes `h(k₁ + m, l₁)`, adding `m` to the scalar `k₁`. We formalize both interpretations:
   scalar messages `m ∈ ZMod n` via `primeOrderProtocolRun ellipticCurveGroups` (matching Step 2
   directly) and curve-point messages `m ∈ W.toAffine.Point` via `ecPointProtocolRun` (sending
   `m + h(k₁, l₁)`).

4. **Notational conventions**:
   In Section 2, Definition 1 (`main.tex:151`) is formalized on nonnegative probability/advantage
   functions `ℕ → ℝ≥0` (`Cslib.Crypto.Negligible`) and proved equivalent to the literal
   inverse-polynomial bound (`negligible_iff_isNegligibleReal`); Definition 5 (`main.tex:173`)
   uses exponents in `ℕ` / `ZMod |G|` rather than `G`; in Section 3 (`main.tex:189`), a swapped
   tuple differs from the original whenever the two swapped coordinates are distinct (`2 ≤ n` and
   `Nontrivial X`); in Section 7 (`main.tex:397, 441`), Shamir evaluation points `xᵢ` and
   doubled plaintexts `(m₁, m₂)` lie in `GF(q)` matching `main.tex:389` (with distinct nonzero
   `xᵢ` and nonzero blinding factors `r₁, r₂, r_S` in `Multiply`).
