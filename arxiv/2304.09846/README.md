# Weakening Assumptions for Publicly-Verifiable Deletion (`arXiv:2304.09846`)

Complete Lean 4 (`v4.36.0`) formalization of *Weakening Assumptions for Publicly-Verifiable
Deletion* by James Bartusek, Dakshita Khurana, Giulio Malavolta, Alexander Poremba, and Michael
Walter (`arXiv:2304.09846`).

Every definition, imported lemma, claim, construction, theorem, and remark compiled in
`main.tex` is formalized and proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2304_09846`,
with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Weakening Assumptions for Publicly-Verifiable Deletion*
- **Author(s)**: James Bartusek, Dakshita Khurana, Giulio Malavolta, Alexander Poremba, Michael Walter
- **Copyright**: Copyright © 2023 James Bartusek, Dakshita Khurana, Giulio Malavolta, Alexander Poremba, Michael Walter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.09846 (`arXiv:2304.09846`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Mapping

All declarations live in `namespace Papers.arxiv_2304_09846` and are re-exported by
`Papers/arxiv_2304_09846.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Imported Theorem (`lemma:gentle-measurement`, L819–821) | `gentle_measurement`, `gentle_measurement_abort` | `QuantumInfo.lean` |
| Imported Theorem (`impthm:DS`, L823–827) | `distinguishing_implies_mapping`; `QCircuit.dsReverse`, `QCircuit.dsReverse_prob_ge` | `QuantumInfo.lean`, `DSReverse.lean` |
| Theorem (`thm:main`, L835–873) | `main_theorem`, `main_theorem_onBasis` | `MainTheorem.lean` |
| Claim (`claim:hyb2`, L911–917) | `claim_hyb2` | `MainTheorem.lean` |
| Claim (`claim:hyb1`, L919–946) | `claim_hyb1`, `claim_hyb1_onBasis` | `MainTheorem.lean` |
| Claim (`Advt(Hyb_0) = negl(λ)`, L948–954) | `claim_hyb0_eq_two_mul_hyb1`, `main_theorem` | `MainTheorem.lean` |
| PKE with PVD syntax (L1013–1021) | `PKEWithPVD` | `PVDSyntax.lean` |
| Definition (`def:correctness-deletion`, L1023–1025) | `CorrectnessOfDeletion` | `PVDSyntax.lean` |
| Definition (`def:security-deletion`, L1027–1035) | `CertifiedDeletionSecurity`, `SemanticSecurePKEWithPVD`, `EverlastingDeletionSecurity`, `PKEWithPVD.evPKE` | `PVDSyntax.lean` |
| Construction (`const:PKE-PVD-OWF`, L1039–1048) | `pkePVDFromOWF` | `PKEFromOWF.lean` |
| Theorem (`thm:PKE-security`, L1050–1060) | `thm_pke_security`, `pke_pvd_owf_correctness_of_decryption`, `pke_pvd_owf_correctness_of_deletion`, `pke_pvd_owf_semantic_security`, `pke_pvd_owf_everlasting_deletion` | `PKEFromOWF.lean` |
| Remark (OWF generic compiler, L1062–1066) | `remark_generic_pvd_compiler_from_owf`, `thm_commitment_pvd_owf`, `thm_abe_pvd_owf`, `thm_fhe_pvd_owf`, `thm_we_pvd_owf`, `thm_tre_pvd_owf` | `GenericPrimitives.lean`, `GenericCompiler.lean` |
| Definition (`def:owsg`, L1075–1092) | `OneWayStateGenerator` | `OWSGDefs.lean` |
| Theorem (`thm:main-OWSG`, L1107–1124) | `main_theorem_owsg`, `main_theorem_owsg_onStateGen`, `main_theorem_owsg_multi` | `OWSGMain.lean` |
| Construction (`const:PVD-OWSG`, L1130–1140) | `pkePVDFromOWSG` | `OWSGPKE.lean` |
| Remark (`t(λ)`-copy quantum `vk`, L1142–1144) | `pkePVDFromOWSGMulti`, `thm_pke_owsg_multi_security` | `OWSGPKE.lean` |
| Theorem (security of `const:PVD-OWSG`, L1146–1154) | `thm_pke_owsg_security`, `pke_pvd_owsg_correctness_of_decryption`, `pke_pvd_owsg_correctness_of_deletion`, `pke_pvd_owsg_semantic_security`, `pke_pvd_owsg_everlasting_deletion` | `OWSGPKE.lean` |
| Final Theorem (OWSG generic compiler, L1161–1167) | `thm_generic_pvd_compiler_from_owsg`, `thm_commitment_pvd_owsg`, `thm_abe_pvd_owsg`, `thm_fhe_pvd_owsg`, `thm_we_pvd_owsg`, `thm_tre_pvd_owsg` | `GenericPrimitives.lean`, `GenericCompiler.lean` |

## Module Structure

- `QuantumInfo.lean`: finite-dimensional quantum states, orthogonal projectors, `optionBlock`,
  Winter's gentle measurement lemma (`gentle_measurement`, `gentle_measurement_abort`),
  distinguishing-implies-mapping (`distinguishing_implies_mapping`), deletion superposition states,
  and computational/Hadamard measurement laws.
- `QuantumCircuits.lean`, `CircuitComposition.lean`, `CircuitDecoh.lean`, `CircuitGadgets.lean`,
  `CryptoGadgets.lean`: concrete gate-based QPT circuit families (`QCircuit`, `QPTFamily`) with
  exact CPTP channel semantics, sequential composition, parallel tensor products, classical
  decoherence, deletion-state preparation, and equality/OR/NOT-AND/routing/inner-product gadgets.
- `DSReverse.lean`: explicit QPT reversal circuit `QCircuit.dsReverse` implementing the
  distinguishing-implies-mapping reduction with quadratic lower bound `QCircuit.dsReverse_prob_ge`.
- `HybridTools.lean`: negligible-function closure helpers, reference-register slicing
  (`sliceLeft`), and purified deletion-state projection identities.
- `MainTheorem.lean`: Section 3 (`QOneWayFunction`, `OWFQuantumOp`, `owfHyb0`/`1`/`2`,
  `claim_hyb2`, `claim_hyb1`, `main_theorem`, and non-vacuity witness `semanticSecureOWFOp_nonvacuous`).
- `PVDSyntax.lean`: Section 4 syntax (`PKEWithPVD`, `CorrectnessOfDecryption`,
  `CorrectnessOfDeletion`, `CertifiedDeletionSecurity`, `PQPKE`, shared `pvdDecCircuit`).
- `PKEFromOWF.lean`: Section 4 OWF-based PKE-with-PVD compiler (`pkePVDFromOWF`, `thm_pke_security`,
  and unconditional non-degenerate witness `trivialPQPKE` / `pke_pvd_owf_correctness_nonvacuous`).
- `OWSGDefs.lean`, `OWSGMain.lean`: Section 5 OWSG definition (`OneWayStateGenerator`), `t(λ)`-copy
  tensor-power preparation, hybrid states (`owsgHyb0`/`1`/`2`), and `main_theorem_owsg` /
  `main_theorem_owsg_multi`.
- `OWSGPKE.lean`: Section 5 OWSG-based PKE-with-PVD compiler (`pkePVDFromOWSG`,
  `pkePVDFromOWSGMulti`, `thm_pke_owsg_security`, `thm_pke_owsg_multi_security`, and non-degenerate
  witness `pke_pvd_owsg_correctness_nonvacuous`).
- `GenericPrimitives.lean`, `GenericCompiler.lean`: shared compiler combinators and full OWF/OWSG
  PVD instantiations for Commitment (`PQCommitment` with Unruh/BK23 statistical sum-binding and
  unconditional witness `trivialPQCommitment`), ABE (`PQABE` with multi-key query expansion),
  FHE (`PQFHE` with `PV.Eval` and homomorphic evaluation correctness), Witness Encryption
  (`PQWitnessEncryption`), and Timed-Release Encryption (`PQTimedReleaseEncryption`), bundled in
  `remark_generic_pvd_compiler_from_owf` and `thm_generic_pvd_compiler_from_owsg`.

## Upstream Libraries Reused

- `Cslib`: `Cslib.Crypto.Negligible` (`Negligible`, `negligible_zero`),
  `Cslib.Foundations.Data.Nat.PolynomialBound` (`PolynomiallyBounded`).
- `CslibFrontier`: `CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing`
  (`IsDensityMatrix`, `traceDistance`, `traceNorm`), `CslibFrontier.Foundations.Quantum.DensityMatrix.Pure`
  (`pureState`, `ket`, `prodState`, `Qubits`), `CslibFrontier.Foundations.Quantum.Bipartite`,
  `CslibFrontier.Computability.Circuit.Quantum.HadamardLayer` (`Circuit`, `GateCode`,
  `hadamardAllMatrix`), `CslibFrontier.Crypto.Negligible.Basic`,
  `CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure`,
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`.
- `Mathlib`: finite-dimensional matrix algebra, Kronecker products, spectral calculus (`CFC.sqrt`),
  `ZMod 2`, and `EuclideanSpace`.

## Formalization Notes

- **Zero-string length in `thm:main` (`main.tex:838`)**: In the display equation of `thm:main`,
  the second argument is written `0^\lambda` while the first input has domain `{0,1}^{n(\lambda)}`
  (and `main.tex:942` and `thm:main-OWSG` at `main.tex:1109` write `0^{n(\lambda)}`). The
  formalization consistently uses `bitZero (n k)` matching the `n(\lambda)`-bit domain.
- **Distinct pair sampling `x_0 \neq x_1` (`main.tex:865, 1043, 1113, 1135`)**: While `thm:main`
  explicitly conditions on `x_0 \neq x_1`, the informal descriptions of `const:PKE-PVD-OWF`,
  `thm:main-OWSG`, and `const:PVD-OWSG` sample `x_0, x_1 \leftarrow \{0,1\}^{n(\lambda)}` without
  repeating the conditioning. When `x_0 = x_1` and `b = 1`, the vector
  `\frac{1}{\sqrt{2}}(\ket{x_0} - \ket{x_1})` vanishes (an event of negligible probability
  `2^{-n(\lambda)}`). Throughout the formalization, pairs are sampled uniformly from
  `distinctPairs (n k)` (requiring `0 < n k`, implied by OWF/OWSG security).
- **Decryption vs. deletion prose in `thm:PKE-security` (`main.tex:1055`)**: The opening sentence
  of the proof of `thm:PKE-security` attributes the Hadamard-basis orthogonality argument
  (`(x_0 \oplus x_1) \cdot w = b`) to "correctness of deletion", whereas it actually establishes
  *correctness of decryption* (`CorrectnessOfDecryption`), while *correctness of deletion*
  (`def:correctness-deletion`) follows from computational-basis measurement yielding `x_0` or `x_1`
  and passing `PV.Vrfy`. Both properties are proved in full for both the OWF and OWSG compilers.
- **OWSG verification copies and probabilistic acceptance (`main.tex:1115, 1138, 1143`)**: In
  `thm:main-OWSG` and `const:PVD-OWSG`, public verification tests whether `Ver(x', \phi_{x_i})`
  accepts for some `i \in \{0, 1\}` using fresh verification copies of `\phi_{x_0}, \phi_{x_1}`
  (distinct from the `t(\lambda)` copies handed to the adversary), and Remark `main.tex:1143`
  generalizes the verification key to `(\phi_{x_0}^{\otimes t}, \phi_{x_1}^{\otimes t})`. Both the
  general `t(\lambda)`-copy setting (`main_theorem_owsg_multi`, `thm_pke_owsg_multi_security`) and
  the `t = 1` specialization (`main_theorem_owsg`, `thm_pke_owsg_security`) are formalized, using a
  disjoint two-tag decomposition `w_0 + w_1 = pAccept` (`owsgVrfy` / `owsgMultiVrfy`) so the
  Gentle Measurement step handles non-deterministic quantum verification cleanly.
- **Circuit model and generic primitive instantiations (`main.tex:817, 1062–1066, 1161–1167`)**:
  QPT algorithms are formalized as non-uniform polynomial-width, polynomial-gate-count families of
  unitary-plus-measurement quantum circuits (`QPTFamily`). In `GenericPrimitives.lean` and
  `GenericCompiler.lean`, each of the five additional primitives is modeled with its native
  security and functionality: Unruh/BK23 statistical sum-binding for quantum commitments
  (`PQCommitment`), multi-key selective ABE via explicit key-query expansion `evalKeyQueries`
  (`PQABE`), plain classical FHE with compiled Hadamard-measurement evaluation `PQFHE.pvEval`
  (`PQFHE`), instance-indexed witness encryption (`PQWitnessEncryption`), and timed-release
  encryption (`PQTimedReleaseEncryption`) whose decryption circuit `dec k` is an arbitrary
  `T(\lambda)`-time circuit (not restricted to `QPTFamily`) so correctness and IND-CPA security
  against QPT adversaries are jointly consistent.
