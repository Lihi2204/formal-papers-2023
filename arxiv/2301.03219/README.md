# Formal Matrix Rings: Isomorphism Problem (`arXiv:2301.03219v1`)

Lean 4 formalization of P. A. Krylov and A. A. Tuganbaev, *Formal Matrix Rings: Isomorphism Problem* (`arXiv:2301.03219v1`) inside `namespace Papers.arxiv_2301_03219`, built on `Ring.FormalMatrixPairing` and `Ring.FormalMatrix` (`PaperLib.RingTheory.Morita.FormalMatrix.Defs`), `TwoSidedIdeal.primeRadical` (`PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical`), `IsIndecomposableRing` (`PaperLib.RingTheory.SimpleModule.ExactAlgebra`), and `IsLeftOreDomain` (`PaperLib.RingTheory.OreLocalization.LeftOreDomain`). All sound definitions, Section 2 lemmas and remarks, the $(n, m)$-condition for commutative, local, and left/right principal ideal domains, Theorem 3.1.1, Corollary 3.2, and the $k \le 2$ / $n \le 2$ cases of Theorem 3.1.2 are proved under standard Lean axioms, while the unrestricted converse assertion in Theorem 3.1.2 is refuted under all standing and local paper hypotheses by an explicit $10 \times 10$ counterexample (`Papers.arxiv_2301_03219.theorem_3_1_part2_false`; see `## Refuted Key Results` and `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Formal Matrix Rings: Isomorphism Problem*
- **Author(s)**: Piotr Krylov, Askar Tuganbaev
- **Copyright**: Copyright © 2023 Piotr Krylov, Askar Tuganbaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.03219 (`arXiv:2301.03219v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 3.1.2** (`main.tex:146`, proof at `main.tex:160`, `arXiv:2301.03219v1`): Refuted under all standing and local paper hypotheses by `Papers.arxiv_2301_03219.theorem_3_1_part2_false` and `Papers.arxiv_2301_03219.isEmpty_formalMatrix_ringEquiv_counterexample` (with standing-hypothesis non-vacuity verified in `Papers.arxiv_2301_03219.theorem_3_1_hypotheses_nonvacuous`); see `## Formalization Notes` below for full mathematical details. No downstream results depend on refuted Theorem 3.1.2 (Corollary 3.2 is independent of Theorem 3.1.2 and is formalized unconditionally in `Papers.arxiv_2301_03219.corollary_3_2`).

## Formalization Notes

### Theorem 3.1.2 (`main.tex:146`, proof at `main.tex:160`, `arXiv:2301.03219v1`): Non-Uniqueness of $(s1)$-Factor Systems for $k \ge 3$ Blocks

- **Source statement**: Under the standing hypotheses that $R$ is a nontrivial associative unital ring, $n \ge 2$, $R/P(R)$ is indecomposable and satisfies the $(n, m)$-condition, and $s \in Z(R) \cap P(R)$, Theorem 3.1.2 asserts that if $s^2 \ne 1$ and $s^2 \ne s$, then any two $(s1)$-formal matrix rings $K_1 = M(n, R, \Sigma_1)$ and $K_2 = M(n, R, \Sigma_2)$ whose principal factor matrices $S$ and $T$ have the same canonical form must be isomorphic. The proof (`main.tex:160`, referencing `main.tex:122`) cites Lemma 4.7 of Chen, Deng, and Su (*Czech. Math. J.* 70 (2020), 693–709) to conclude that $S$ uniquely determines all remaining factors $s_{ijk}$.
- **Mathematical discrepancy**: For $k \ge 3$ diagonal blocks, without an additional symmetry restriction such as $s_{ijk} = s_{kji}$, the principal factor matrix $S = (s_{iji})$ does not uniquely determine $s_{ijk}$ for pairwise distinct block indices $(i, j, k)$ whenever $s \in Z(R) \cap P(R)$ satisfies $s^2 \ne 1$ and $s^2 \ne s$ (even when $s^2 \ne 0$, e.g., $s = x \in \mathbb{Q}[x]/(x^3)$): for $i, j, k$ in distinct blocks, $s_{iji} = s$ only constrains the product $s_{ijk} s_{jik} = s$, which is satisfied by $\{s_{ijk}, s_{jik}\} = \{1, s\}$ in either cyclic orientation. Consequently, any cyclic ordering of $k \ge 3$ blocks defines a valid binary $(s1)$-factor system with $s_{iji} = s$ between distinct blocks and $s_{iji} = 1$ within each block.
- **Disproof & positive scope**:
  1. In `Papers/arxiv_2301_03219/Counterexample.lean` (`Papers.arxiv_2301_03219.isEmpty_formalMatrix_ringEquiv_counterexample` and `Papers.arxiv_2301_03219.theorem_3_1_part2_false`, together with joint standing-hypothesis non-vacuity `Papers.arxiv_2301_03219.theorem_3_1_hypotheses_nonvacuous`), we construct an explicit counterexample with $n = 10$ ($k = 4$ blocks of sizes $1, 2, 3, 4$) over the commutative dual-number ring $R = \mathrm{DualNumber}\,\mathbb{Q} \cong \mathbb{Q}[x]/(x^2)$ with central element $s = \varepsilon = \mathrm{DualNumber.eps} \in P(R)$, verifying $s^2 = 0 \ne 1$, $s^2 = 0 \ne s$, and $R/P(R) \simeq+* \mathbb{Q}$ indecomposable and satisfying the $(n, m)$-condition.
  2. The two cyclic block orders $0 \to 1 \to 2 \to 3 \to 0$ (`counterexampleFactorSystem₁`) and $0 \to 2 \to 1 \to 3 \to 0$ (`counterexampleFactorSystem₂`) define binary $(\varepsilon, 1)$-factor systems on `Fin 10` whose principal factor matrices coincide and are already in canonical block form (`counterexample_principalFactorMatrix_eq`, `counterexample_isBlockCanonicalForm`).
  3. Any ring isomorphism $K_1 \simeq+* K_2$ is $\mathbb{Q}$-linear and maps $P(K_1)^2$ isomorphically onto $P(K_2)^2$, whereas $\dim_{\mathbb{Q}} P(K_1)^2 = 146 \ne 149 = \dim_{\mathbb{Q}} P(K_2)^2$, proving `IsEmpty (FormalMatrix (Fin 10) (DualNumber ℚ) counterexampleFactorSystem₁ ≃+* FormalMatrix (Fin 10) (DualNumber ℚ) counterexampleFactorSystem₂)` and `Papers.arxiv_2301_03219.theorem_3_1_part2_false`.
  4. In `Papers/arxiv_2301_03219/IsomorphismTheorem.lean` (`theorem_3_1_part2_of_two_blocks`, `theorem_3_1_part2_of_le_two`), we also formalize the positive cases of Theorem 3.1.2 that hold unconditionally for $k \le 2$ blocks or $n \le 2$.

## Scope & Summary of Results

All sound definitions, lemmas, theorems, corollaries, and remarks in `main.tex` (`arXiv:2301.03219v1`) are formalized inside `namespace Papers.arxiv_2301_03219` under standard Lean axioms, together with the refutation of the unrestricted converse in Theorem 3.1.2:

- **`Papers/arxiv_2301_03219/FactorSystem.lean`**:
  - `FactorSystem`, `FactorSystem.toFormalMatrixPairing`: central factor systems $\{s_{ijk}\}$ over a unital associative ring $R$ satisfying $s_{iik} = 1 = s_{ikk}$ and $s_{ijk} s_{ik\ell} = s_{ij\ell} s_{jk\ell}$ (equations (1)), bridged to `Ring.FormalMatrixPairing`.
  - `s_commute_left`, `s_commute_right`, `s_self_diag`, `s_three_eq_one`, `s_three_eq_two`, `s_three_eq_three`: derived factor relations (2)–(3).
  - `FactorSystem.reindex`, `FactorSystem.principalFactorMatrix`, `FactorSystem.factorMatrix`: permutation reindexing $\tau\Sigma$, principal factor matrix $S = (s_{iji})$, and slice matrices $S_k = (s_{ikj})$.
  - `FormalMatrix` (abbreviating `Ring.FormalMatrix fs.toFormalMatrixPairing`), `FormalMatrix.equivMatrixOfEqOne`, `FormalMatrix.equivMatrixOfTrivial`, `FormalMatrix.reindexRingEquiv`, `FormalMatrix.equivMatrixOfIsUnit`: the formal matrix ring $M(n, R, \Sigma)$, canonical isomorphism $M(n, R, \Sigma) \simeq+* M(n, R, \tau\Sigma)$, and isomorphism $M(n, R, \Sigma) \simeq+* M(n, R)$ when all factors are invertible.
- **`Papers/arxiv_2301_03219/CanonicalForm.lean`**:
  - `FactorSystem.principal_triple_trichotomy` (Lemma 2.1): trichotomy for $\{s_{iji}, s_{iki}, s_{jkj}\}$ when every factor is either non-invertible or $1$.
  - `FactorSystem.principalSetoid` (Lemma 2.2): equivalence relation $i \sim j \iff s_{iji} = 1$.
  - `FactorSystem.exists_perm_blockForm` (Lemma 2.3): existence of a permutation $\tau$ reducing $\tau S$ to diagonal blocks of $1$s with non-invertible off-diagonal entries.
  - `FactorSystem.IsBinary`, `IsBlockCanonicalForm`, `FactorSystem.exists_perm_canonicalForm`, `sameCanonicalForm_iff_exists_blockEquiv` (Remark 2.4): binary $(s1)$-factor systems, canonical block form, and uniqueness of canonical form up to block permutation.
- **`Papers/arxiv_2301_03219/PrimeRadical.lean`**:
  - `ringPrimeRadical`, `RingEquiv.ringPrimeRadical_quotient`: Baer–McCoy prime radical $P(R)$ and isomorphism invariance of $R/P(R)$.
  - `blockOffDiagRadical`, `ringPrimeRadical_formalMatrix_eq`, `quotientPrimeRadicalRingEquiv`: explicit description of $P(M(n, R, \Sigma))$ for binary $(s1)$-formal matrix rings with $s \in P(R)$ and $R/P(R)$ nontrivial, yielding $M(n, R, \Sigma)/P(M(n, R, \Sigma)) \simeq+* \prod_{r=1}^k M(n_r, R/P(R))$.
- **`Papers/arxiv_2301_03219/IsomorphismTheorem.lean`**:
  - `IsIndecomposableRing.matrix`, `RingEquiv.exists_equiv_factors_of_isIndecomposableRing`: indecomposability of $M(n, R/P(R))$ and uniqueness of finite product decompositions into indecomposable rings.
  - `SatisfiesMatrixRankInvariance`, `CommRing.satisfiesMatrixRankInvariance`, `IsLocalRing.satisfiesMatrixRankInvariance`, `satisfiesMatrixRankInvariance_of_injective_to_divisionRing`, `IsLeftOreDomain.satisfiesMatrixRankInvariance`, `IsPrincipalIdealRing.satisfiesMatrixRankInvariance`, `IsRightPrincipalIdealRing.satisfiesMatrixRankInvariance`: the $(n, m)$-condition for rings, proved for nontrivial commutative rings, local rings, left Ore domains, and left/right principal ideal domains.
  - `theorem_3_1_part1` (Theorem 3.1.1): if $R/P(R)$ is indecomposable and satisfies the $(n, m)$-condition and $s \in P(R)$, then isomorphic $(s1)$-formal matrix rings have the same canonical form of principal factor matrices.
  - `corollary_3_2` (Corollary 3.2): $K_1/P(K_1) \simeq+* K_2/P(K_2)$ if and only if $S$ and $T$ have the same canonical form.
  - `theorem_3_1_part2_of_two_blocks`, `theorem_3_1_part2_of_le_two`: sufficiency of equal canonical forms when $s^2 \ne 1$, $s^2 \ne s$, and either $k \le 2$ blocks or $n \le 2$.
- **`Papers/arxiv_2301_03219/Counterexample.lean`**:
  - `theorem_3_1_hypotheses_nonvacuous`, `theorem_3_1_part1_hypotheses_nonvacuous`, `theorem_3_1_part2_of_le_two_hypotheses_nonvacuous`: joint non-vacuity witnesses for Theorem 3.1.1, Corollary 3.2, and the $k \le 2$ / $n \le 2$ cases of Theorem 3.1.2.
  - `isEmpty_formalMatrix_ringEquiv_counterexample`, `theorem_3_1_part2_false`: explicit $10 \times 10$ ($k = 4$ blocks of sizes $1, 2, 3, 4$) counterexample over $\mathrm{DualNumber}\,\mathbb{Q}$ with $s = \varepsilon$, refuting the unrestricted statement of Theorem 3.1.2 under all standing and local hypotheses.
