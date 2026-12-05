# Testing Tensor Product Bézier Surfaces for Coincidence (`arXiv:2310.18337v1`)

Lean 4 formalization of Krassimira Vlachkova, *"Testing tensor product Bézier surfaces for coincidence: A comprehensive solution"* (`arXiv:2310.18337v1`; compiled LaTeX source `CAGD_IGS2023templateKRASSI-ARXIV.tex`, lines 1–1181).

## Scope

All definitions, proofs, repaired theorems, examples, counterexamples, universal disproofs, and standing-hypothesis non-vacuity witnesses in `Papers/arxiv_2310_18337/` compile with zero `sorry`s inside `namespace Papers.arxiv_2310_18337` **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Because several central claims of `arXiv:2310.18337v1` are false as stated under the paper's standing hypotheses (Remark 1, `Proposition 1(i) →`, `Proposition 1(ii) →`, `Lemma 1 →`, `Lemma 2`, `Theorem 1 →`, `Lemma 3 →`, `Claim 1` / `(e126)` odd-degree uniqueness, `Lemma 4`, `Theorem 2 →`, and `Remark 4`; see [`## Refuted Key Results`](#refuted-key-results) and [Formalization Notes](#formalization-notes)), this formalization proves every well-posed definition, sound `←` direction, exact reparameterization characterization, blossoming identity, repaired theorem, algorithm soundness guarantee, and all five Section 3 numerical examples, formally disproves each refuted claim on genuine irreducible `EuclideanSpace ℝ (Fin 3)` surfaces (paired with standing-hypothesis non-vacuity witnesses), and omits the strictly dependent broken downstream directions.

## Source & Attribution

- **Title**: *Testing tensor product Bézier surfaces for coincidence: A comprehensive solution*
- **Author(s)**: Krassimira Vlachkova
- **Copyright**: Copyright © 2023 Krassimira Vlachkova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.18337 (`arXiv:2310.18337v1`); arXiv cs.CG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All refutations below hold **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) while retaining all Section 1–2 standing hypotheses on irreducible surfaces in `EuclideanSpace ℝ (Fin 3)` (with joint satisfiability of the standing and repaired hypotheses proved in `Papers.arxiv_2310_18337.sameDeg_standing_hypotheses_nonvacuous` and `Papers.arxiv_2310_18337.bilinear_standing_hypotheses_nonvacuous`). See [Formalization Notes](#formalization-notes) for mathematical details and repaired statements.

1. **Remark 1 (`rmk5`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:163-165`, and `ρ ≠ 0` claims at lines `258, 442`, `arXiv:2310.18337v1`)**: Disproved by `Papers.arxiv_2310_18337.rmk5_counterexample_deg11`, `Papers.arxiv_2310_18337.not_rmk5_collinear_01`, `Papers.arxiv_2310_18337.rmk5_counterexample_both_collinear`, `Papers.arxiv_2310_18337.not_rmk5_both_collinear`, `Papers.arxiv_2310_18337.tpbRho_zero_of_irreducibleTPB`, `Papers.arxiv_2310_18337.not_tpbRho_ne_zero_of_irreducibleTPB` (see [Formalization Notes](#formalization-notes)). Omits strictly dependent downstream results (depend on refuted `rmk5`): unconditional rank `> 1` / non-collinearity of `{ρ, ρ^{1,0}}` and `{ρ, ρ^{0,1}}` for arbitrary irreducible TPB surfaces, and unconditional nonvanishing `ρ ≠ 0` in the proofs of `Lemma 1`, `Lemma 2`, `Lemma 3`, `Lemma 4` (line 537), and Step 2 of `Algorithm 2`. (Repaired statements take explicit `tpbRho ≠ 0` and `LinearIndependent` hypotheses.)

2. **Proposition 1(i) (`→`) (`proposition1`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:173-181`, `arXiv:2310.18337v1`)**: Disproved by `Papers.arxiv_2310_18337.lem1_prop1_thm1_counterexample`, `Papers.arxiv_2310_18337.not_prop1_i_fwd`, `Papers.arxiv_2310_18337.prop1_i_areCoincident_gridTranspose_counterexample`, `Papers.arxiv_2310_18337.not_prop1_i_fwd_areCoincident` (see [Formalization Notes](#formalization-notes)). Omits strictly dependent downstream results (depend on refuted `proposition1`): `Lemma 1` (`→`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:208-216`) in literal `HaveCoincidence` form, `Theorem 1` (`→`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:328-330`) in literal `HaveCoincidence` form, and completeness of `Algorithm 1` (`alg1`, lines `359-394`) for general `HaveCoincidence`. (`Proposition 1(i) ←`, `Theorem 1 ←`, exact `HasAffineReparam`/`HasDihedralAffineReparam` characterizations, and `Algorithm 1` soundness for `HasAffineReparam` are formalized.)

3. **Lemma 1 (`lem1`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:208-216`, `arXiv:2310.18337v1`)**: Disproved by `Papers.arxiv_2310_18337.not_lem1_collinear_tpbRho` via `Papers.arxiv_2310_18337.lem1_prop1_thm1_counterexample` (see [Formalization Notes](#formalization-notes)). Omits strictly dependent downstream results (depend on refuted `lem1`): necessity of Steps 2.1–2.2 of `Algorithm 1` for ruling out general `HaveCoincidence` (valid only for ruling out `HasAffineReparam`/`HasDihedralAffineReparam`).

4. **Lemma 2 (`lem3`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:299-301`, `arXiv:2310.18337v1`)**: Disproved by `Papers.arxiv_2310_18337.lem3_infinite_solutions`, `Papers.arxiv_2310_18337.not_lem3_unique_k2`, `Papers.arxiv_2310_18337.not_lem3_unique_k10` (see [Formalization Notes](#formalization-notes)). Omits strictly dependent downstream results (depend on refuted `lem3`): unconditioned uniqueness of `(k2)`/`(k10)` and the uniqueness step in the proof of `Theorem 1` without Remark 1 linear independence and `tpbRho ≠ 0`. (Repaired uniqueness is proved in `Papers.arxiv_2310_18337.sameDegSysK2_unique` and `Papers.arxiv_2310_18337.sameDegSysK10_unique`.)

5. **Theorem 1 (`→`) (`thm1`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:328-330`, `arXiv:2310.18337v1`)**: Disproved by `Papers.arxiv_2310_18337.not_thm1_fwd` (see [Formalization Notes](#formalization-notes)). Omits strictly dependent downstream results (depend on refuted `thm1`): completeness of `Algorithm 1` (`alg1`, lines `359-394`) for arbitrary same-degree `HaveCoincidence`.

6. **Proposition 1(ii) (`→`) (`proposition1`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:182-195`, `arXiv:2310.18337v1`)**: Disproved by `Papers.arxiv_2310_18337.lem2_prop1_ii_thm3_counterexample`, `Papers.arxiv_2310_18337.not_prop1_ii_fwd` (see [Formalization Notes](#formalization-notes)). Omits strictly dependent downstream results (depend on refuted `proposition1`): `Lemma 3` (`→`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:418-420`) in literal `HaveCoincidence` form, `Theorem 2` (`→`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:606-608`) in literal `HaveCoincidence` form, and completeness of `Algorithm 2` (`alg2`, lines `667-704`) for general `HaveCoincidence`. (`Proposition 1(ii) ←`, `Theorem 2 ←`, exact `HasBilinearReparam` characterization, and `Algorithm 2` soundness for `HasBilinearReparam` are formalized.)

7. **Lemma 3 (`lem2`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:418-420`, `arXiv:2310.18337v1`)**: Disproved by `Papers.arxiv_2310_18337.not_lem2_collinear_bdryDelta` via `Papers.arxiv_2310_18337.lem2_prop1_ii_thm3_counterexample` (see [Formalization Notes](#formalization-notes)). Omits strictly dependent downstream results (depend on refuted `lem2`): necessity of Step 2 of `Algorithm 2` for ruling out general `HaveCoincidence` (valid only for ruling out `HasBilinearReparam`).

8. **Claim 1 (`c1` / `(e325)`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:574-576`) and `(e126)` odd-degree uniqueness (`line 585`, `arXiv:2310.18337v1`)**: Disproved by `Papers.arxiv_2310_18337.claim1_three_rational_roots`, `Papers.arxiv_2310_18337.not_claim1_odd_unique_e126`, `Papers.arxiv_2310_18337.claim1_four_rational_roots`, `Papers.arxiv_2310_18337.not_claim1_at_most_two` (see [Formalization Notes](#formalization-notes)). Omits strictly dependent downstream results (depend on refuted `c1`): the rank-2 `≤ 2` bound of `Lemma 4` (`CAGD_IGS2023templateKRASSI-ARXIV.tex:502-503`) and the claim in `Algorithm 2` / `Theorem 2` proof that rank-2 `(k6)` admits at most two solutions (`≤ 256` proved instead). (Sharp repaired bounds `≤ 4` in general and `≤ 2` in degenerate or `(1, 1)` cases are proved in `Papers.arxiv_2310_18337.bilinearSysE325_ncard_le_four`, `bilinearSysE325_ncard_le_two_of_degenerate`, `bilinearSysE325_ncard_le_two_of_one_one`.)

9. **Lemma 4 (`lem4`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:501-504`, `arXiv:2310.18337v1`)**: Disproved by `Papers.arxiv_2310_18337.lem4_rank2_four_solutions`, `Papers.arxiv_2310_18337.not_lem4_rank2_at_most_two`, `Papers.arxiv_2310_18337.lem4_rank3_collinear_quad_infinite`, `Papers.arxiv_2310_18337.not_lem4_rank3_unique` (see [Formalization Notes](#formalization-notes)). Omits strictly dependent downstream results (depend on refuted `lem4`): unguarded rank-3 uniqueness without `QuadNonCollinear`, rank-2 `≤ 2` solution bound even under `QuadNonCollinear`, and the `at most two solutions` appeal in the proof of `Theorem 2` (`CAGD_IGS2023templateKRASSI-ARXIV.tex:612`) and `Algorithm 2` (`lines 616-619`). (Repaired rank-3 uniqueness under `QuadNonCollinear` and rank-2 `≤ 256` finiteness are proved in `BilinearAlg.lean`.)

10. **Theorem 2 (`→`) (`thm3`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:606-608`, `arXiv:2310.18337v1`)**: Disproved by `Papers.arxiv_2310_18337.not_thm3_fwd` (see [Formalization Notes](#formalization-notes)). Omits strictly dependent downstream results (depend on refuted `thm3`): completeness of `Algorithm 2` (`alg2`, lines `667-704`) for arbitrary `(n, m)` / `(n + m, n + m)` `HaveCoincidence`.

11. **Remark 4 (`rmk2`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:712-717`, `arXiv:2310.18337v1`)**: Disproved by `Papers.arxiv_2310_18337.rmk2_deg_nm_counterexample`, `Papers.arxiv_2310_18337.not_rmk2_bdryDelta_collinear` (see [Formalization Notes](#formalization-notes)). Omits strictly dependent downstream results (depend on refuted `rmk2`): the claimed `(n, n + m)` / `(n + m, m)` extension of Lemma 3, `(k6)`, and Algorithm 2 (mixed-degree coincidence soundness for `(n + m, m)` is proved in `Papers.arxiv_2310_18337.haveCoincidence_of_mixedNMReparam`).

## Module Map

| Module | Contents & Source Sections |
| :--- | :--- |
| [Papers/arxiv_2310_18337.lean](Papers/arxiv_2310_18337/) | Umbrella module re-exporting all 15 formalized submodules |
| [Defs.lean](Papers/arxiv_2310_18337/Defs.lean) | TPB evaluation (`(ee1)`), `tpbLocus`, coincidence relations (Def. 1), dihedral grid symmetries, finite differences (`(e02)`, `bdryDelta`), irreducibility (Def. 2) |
| [Monomials.lean](Papers/arxiv_2310_18337/Monomials.lean) | Monomial/Bernstein change of basis, Vandermonde uniqueness, `monomialToTPB`, curve irreducibility criteria |
| [Blossoming.lean](Papers/arxiv_2310_18337/Blossoming.lean) | Rectangular blossoming (`(e225)`, `(e14)`), Corollary 1 (`(e226)`), `gridFlip 3` orientation identity |
| [SameDegree.lean](Papers/arxiv_2310_18337/SameDegree.lean) | Affine reparameterization (`reparamTPBAffine`), `Proposition 1(i) ←`, `Lemma 1` under `HasAffineReparam`, `Remark 2`, systems `(k2)`/`(k10)` |
| [SameDegreeAlg.lean](Papers/arxiv_2310_18337/SameDegreeAlg.lean) | `(k2) ↔ (k10)`, repaired `Lemma 2` uniqueness, `Theorem 1 ←`, `HasAffineReparam`/`HasDihedralAffineReparam` equivalences, `Algorithm 1` soundness |
| [TriangularBlossoming.lean](Papers/arxiv_2310_18337/TriangularBlossoming.lean) | Triangular blossoming (`(e31)`, `(e32)`), repaired Corollary 2 (`(e300)`), evaluation on `Polynomial.triBezierPatch` |
| [BilinearAndDegreeNM.lean](Papers/arxiv_2310_18337/BilinearAndDegreeNM.lean) | Bilinear reparameterization (`reparamTPBBilinear`), `Proposition 1(ii) ←`, `Lemma 3` under `HasBilinearReparam`, `(k6)`, mixed-degree `(n + m, m)` (`Remark 4`) |
| [BilinearClaim1.lean](Papers/arxiv_2310_18337/BilinearClaim1.lean) | Matrix `M` (`(m1)`), rank reduction, `(e23)`, repaired Claim 1 (`≤ 4` general via Rolle's theorem, `≤ 2` degenerate and `(1, 1)`) |
| [BilinearAlg.lean](Papers/arxiv_2310_18337/BilinearAlg.lean) | `QuadNonCollinear`, repaired `Lemma 4` (rank-3 uniqueness, rank-2 `≤ 256` finiteness), `Theorem 2 ←`, `HasBilinearReparam` characterization, `Algorithm 2` soundness |
| [BilinearRemark3.lean](Papers/arxiv_2310_18337/BilinearRemark3.lean) | `Remark 3` non-uniqueness of bilinear coincidence decompositions on a non-rectangular hexagon |
| [ErrataCounterexamples.lean](Papers/arxiv_2310_18337/ErrataCounterexamples.lean) | Disproofs and counterexamples for `Remark 1`, `tpbRho ≠ 0`, `Proposition 1(i) →`, `Lemma 1`, `Theorem 1 →`, `Lemma 2`, plus `sameDeg_standing_hypotheses_nonvacuous` |
| [ErrataBilinearProp1.lean](Papers/arxiv_2310_18337/ErrataBilinearProp1.lean) | Disproofs and counterexamples for `Lemma 3`, `Proposition 1(ii) →`, `Theorem 2 →`, `Claim 1`/`(e126)`, and `Remark 4` |
| [ErrataBilinearLem4.lean](Papers/arxiv_2310_18337/ErrataBilinearLem4.lean) | Disproofs and counterexamples for `Lemma 4` (rank-2 4 solutions with `QuadNonCollinear`; rank-3 collinear-quad infinite family) plus `bilinear_standing_hypotheses_nonvacuous` |
| [Examples1to3.lean](Papers/arxiv_2310_18337/Examples1to3.lean) | Section 3 Examples 1, 2 (Table 1) and 3 (Table 2), including `gridFlip 1` orientation and `p_{3,5}` Table 2 correction (`ex3S2_raw_ne_ex3S2`) |
| [Examples5to6.lean](Papers/arxiv_2310_18337/Examples5to6.lean) | Section 3 Example 4 (Table 3, trapezoid shared domain) and Example 5 (Table 4, hexagon two-patch decomposition, rank-2 check, `d_1 = 1` & `p_{6,1}` corrections) |

## Canonical Shared Carriers

The formalization builds directly on `Mathlib` and `PaperLib` carriers:
- `EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 2)` for ambient 3D points and 2D parameter points,
- `Polygon (EuclideanSpace ℝ (Fin 2)) 4` (`bilinearQuad`, `.HasNondegenerateVertices ℝ`) for bilinear parameter quadrilaterals,
- `Bezier.bernsteinEval` and `Bezier.evalCurve` (`PaperLib.NumericalAnalysis.Approximation.BezierBlossom.Univariate`), bridged to `bernsteinPolynomial ℝ n i`,
- `Polynomial.stdSimplex2D`, `Polynomial.triBernstein`, and `Polynomial.triBezierPatch` (`PaperLib.NumericalAnalysis.SimplexSpline.TriangularBezier`) for Corollary 2 triangular patches,
- `Collinear ℝ`, `Coplanar ℝ`, `Matrix.rank`, `LinearIndependent ℝ`, `Convex ℝ`, `exists_hasDerivAt_eq_zero`, and `intermediate_value_Icc` from `Mathlib`.

## Formalization Notes

This document records the mathematical statement discrepancies, counterexamples, repaired hypotheses, and typographical/table discrepancies identified while formalizing Krassimira Vlachkova, *"Testing tensor product Bézier surfaces for coincidence: A comprehensive solution"* (`arXiv:2310.18337v1`; compiled source `CAGD_IGS2023templateKRASSI-ARXIV.tex`, lines 1–1181).

All counterexamples, universal disproofs, repaired theorems, and non-vacuity proofs live inside `namespace Papers.arxiv_2310_18337` on genuine irreducible `EuclideanSpace ℝ (Fin 3)` surfaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Standing-Hypothesis Non-Vacuity Witnesses

To verify that all Section 1–2 standing and repaired hypotheses are jointly satisfiable on non-planar irreducible surfaces:

- **Section 2.1 (`sameDeg_standing_hypotheses_nonvacuous`, `ErrataCounterexamples.lean`)**: Exhibits non-planar irreducible degree-`(2, 2)` surfaces satisfying `¬ GridEqUpToSymm p₁ p₂`, `tpbRho p₁ ≠ 0`, `tpbRho p₂ ≠ 0`, `LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁]`, `LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁]`, `HaveCoincidence`, `HaveCoincidentPart`, `HasAffineReparam`, and a unique solution to `SameDegSysK2`.
- **Section 2.2 (`bilinear_standing_hypotheses_nonvacuous`, `ErrataBilinearLem4.lean`)**: Exhibits non-planar irreducible degree-`(2, 2)` and degree-`(4, 4)` surfaces satisfying `tpbRho p₁ ≠ 0`, `∀ k, bdryDelta p₂ k ≠ 0`, Remark 1 linear independence, `rank(M) = 3`, `HaveCoincidence`, `HaveCoincidentPart`, `HasBilinearReparam`, `BilinearSysK6`, and `QuadNonCollinear` on a convex nondegenerate parallelogram domain quadrilateral.

---

### Refuted Statements, Counterexamples, and Repaired Versions

### 1. Remark 1 (`rmk5`, lines 163–165) and `tpbRho ≠ 0` (lines 258, 442)
- **Source claim (`arXiv:2310.18337v1`, `CAGD_IGS2023templateKRASSI-ARXIV.tex:163-165, 258, 442`)**: If a TPB surface $S$ is irreducible, then $\boldsymbol{\rho} \neq \mathbf{0}$ and $\boldsymbol{\rho}$ is non-collinear to both $\boldsymbol{\rho}^{1,0}$ and $\boldsymbol{\rho}^{0,1}$.
- **Discrepancy**: None of these three properties follows from curve-wise irreducibility (`IsIrreducibleTPB`):
  - Degree-`(1, 1)` $S(u, v) = (u + uv/2, v, 0)$ is irreducible with $\boldsymbol{\rho} \neq \mathbf{0}$ and $\boldsymbol{\rho}^{0,1} \neq \mathbf{0}$, yet $\{0, \boldsymbol{\rho}, \boldsymbol{\rho}^{0,1}\}$ is collinear (`rmk5_counterexample_deg11`, `not_rmk5_collinear_01`).
  - Degree-`(2, 2)` $S(u, v) = (u, v, u^2 v^2 + u v^2 + u^2 v + u^2 + v^2)$ is irreducible with $\boldsymbol{\rho}, \boldsymbol{\rho}^{1,0}, \boldsymbol{\rho}^{0,1}$ all nonzero, yet both $\{0, \boldsymbol{\rho}, \boldsymbol{\rho}^{1,0}\}$ and $\{0, \boldsymbol{\rho}, \boldsymbol{\rho}^{0,1}\}$ are collinear (`rmk5_counterexample_both_collinear`, `not_rmk5_both_collinear`).
  - Degree-`(2, 2)` $S(u, v) = (u, v, u^2 + v^2)$ is irreducible (`IsIrreducibleTPB`), yet $\boldsymbol{\rho} = \mathbf{0}$ (`tpbRho_zero_of_irreducibleTPB`, `not_tpbRho_ne_zero_of_irreducibleTPB`).
  - (By contrast, boundary top differences `bdryDelta p₂ k` are genuinely nonzero for irreducible surfaces: `IsIrreducibleTPB.bdryDelta_ne_zero`.)
- **Treatment**: Downstream uniqueness/rank statements take explicit `tpbRho ≠ 0` and `LinearIndependent` hypotheses rather than deriving them from `IsIrreducibleTPB`.

### 2. Proposition 1(i) (`→`) (`proposition1`, lines 173–181)
- **Source claim (`CAGD_IGS2023templateKRASSI-ARXIV.tex:173-181`)**: Irreducible TPB surfaces $S_1, S_2$ of the same degree $(n, m)$ have coincidence (`HaveCoincidence`) if and only if $S_2(s, t) = S_1((1-s)a + sb, (1-t)c + td)$ (`HasAffineReparam`).
- **Discrepancy**: The forward implication fails in two distinct ways even under all standing hypotheses:
  1. Two irreducible degree-`(2, 1)` surfaces $S_1(u, v) = (u^2(1 + v), u + v, 0)$ and $S_2(s, t) = (s + t, s^2(1 + t), 0)$ satisfy `IsIrreducibleTPB`, `¬ GridEqUpToSymm`, `tpbRho ≠ 0`, and `HaveCoincidence` (both loci lie in $S(u, v) = (2u, 2v, 0)$), yet neither `HasAffineReparam` nor `HasDihedralAffineReparam` holds (`lem1_prop1_thm1_counterexample`, `not_prop1_i_fwd`).
  2. Even for literally coincident loci (`AreCoincident`) of equal degree $(2, 2)$, $p_2 = \mathrm{gridTranspose}\, p_1$ satisfies `¬ GridEqUpToFlips p₁ p₂`, `AreCoincident p₁ p₂`, and `¬ HasAffineReparam p₁ p₂` (`prop1_i_areCoincident_gridTranspose_counterexample`, `not_prop1_i_fwd_areCoincident`).
- **Treatment**: Formalized the sound `←` directions (`haveCoincidence_of_hasAffineReparam`, `haveCoincidence_of_hasDihedralAffineReparam`); omits the false `→` direction.

### 3. Lemma 1 (`lem1`, lines 208–216, proof lines 218–282)
- **Source claim (`CAGD_IGS2023templateKRASSI-ARXIV.tex:208-216`)**: If irreducible same-degree surfaces $S_1, S_2$ have coincidence, then $\boldsymbol{\rho}_1, \boldsymbol{\rho}_2$ are collinear and $(\boldsymbol{\rho}_1, \boldsymbol{\rho}_2, \boldsymbol{\rho}_1^{1,0}, \boldsymbol{\rho}_2^{1,0})$ and $(\boldsymbol{\rho}_1, \boldsymbol{\rho}_2, \boldsymbol{\rho}_1^{0,1}, \boldsymbol{\rho}_2^{0,1})$ are coplanar.
- **Discrepancy**: Fails under general `HaveCoincidence` with all standing hypotheses (`lem1_prop1_thm1_counterexample`, `not_lem1_collinear_tpbRho`). In addition, `(e4)` requires $1 \le n$, `(e6)` requires $1 \le m$, and line 276 writes $s = 0$ instead of $t = 0$.
- **Repair**: Holds unconditionally under `HasAffineReparam` (`collinear_tpbRho_of_hasAffineReparam`, `coplanar_tpbRho10_of_hasAffineReparam`, `coplanar_tpbRho01_of_hasAffineReparam`), and collinearity of $\{\boldsymbol{\rho}_1, \boldsymbol{\rho}_2\}$ holds under `HasDihedralAffineReparam` (`collinear_tpbRho_of_hasDihedralAffineReparam`, accounting for `gridTranspose` when $n = m$ in `sameDegSysK2_or_gridTranspose_of_hasDihedralAffineReparam`).

### 4. Lemma 2 (`lem3`, lines 299–301, proof lines 303–325)
- **Source claim (`CAGD_IGS2023templateKRASSI-ARXIV.tex:299-301`)**: If system `(k2)` is consistent, then it has a unique solution (relying on Remark 1 to assert system rank $> 1$ and claiming `(k2) ↔ (k10)`).
- **Discrepancy**:
  1. For irreducible degree-`(2, 2)` $S_1(u, v) = (u, v, u^2 v^2 + u^2 + v^2)$ and $p_2 = \mathrm{reparamTPBAffine}\, p_1\, 1\, 3\, (1/2)\, (3/2)$ (which satisfy all standing hypotheses including `¬ GridEqUpToSymm`, `tpbRho ≠ 0`, and `HaveCoincidence`), $(4, 1/t, 3/t, t/2, 3t/2)$ solves both `(k2)` and `(k10)` for every $t \neq 0$, yielding infinitely many solutions (`lem3_infinite_solutions`, `not_lem3_unique_k2`, `not_lem3_unique_k10`).
  2. The equivalence `(k2) ↔ (k10)` requires $\kappa \neq 0$ (`sameDegSysK2_iff_sameDegSysK10`).
- **Repair**: Uniqueness of both `SameDegSysK2` and `SameDegSysK10` is proved under `1 ≤ n`, `1 ≤ m`, `tpbRho p₁ ≠ 0`, `tpbRho p₂ ≠ 0`, `LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁]`, and `LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁]` (`sameDegSysK2_unique`, `sameDegSysK10_unique`).

### 5. Theorem 1 (`→`) (`thm1`, lines 328–335) and Algorithm 1 (`alg1`, lines 359–394)
- **Source claim (`CAGD_IGS2023templateKRASSI-ARXIV.tex:328-335`)**: Irreducible same-degree surfaces $S_1, S_2$ have coincidence iff `(k10)` is consistent and the control polygon from its unique solution agrees with $S_2$ up to the eight symmetries.
- **Discrepancy**: The `→` implication fails under general `HaveCoincidence` (`not_thm1_fwd`, via `lem1_prop1_thm1_counterexample`). Consequently, Algorithm 1 can certify coincidence or refute `HasAffineReparam`, but cannot certify `¬ HaveCoincidence` from `.different`.
- **Repair**: Proved the sound `←` direction (`haveCoincidence_of_sameDegSysK10_and_gridEq`), the exact control-polygon characterizations (`hasAffineReparam_iff_exists_sameDegSysK10`, `hasDihedralAffineReparam_iff_exists_sameDegSysK10`), and Algorithm 1 soundness (`sameDegAlgSharedPatch_sound`, `sameDegAlg_coincidentPart_sound`, `not_hasAffineReparam_of_sameDegAlgOutcome_different`).

### 6. Proposition 1(ii) (`→`) (`proposition1`, lines 182–195) and Theorem 2 (`→`) (`thm3`, lines 606–613)
- **Source claim (`CAGD_IGS2023templateKRASSI-ARXIV.tex:182-195, 606-613`)**: Irreducible surfaces $S_1, S_2$ of degrees $(n, m)$ and $(n + m, n + m)$ have coincidence iff a bilinear transformation `(k5)` exists (resp. iff `(k6)` is consistent and matches $S_2$).
- **Discrepancy**: Both `→` directions fail on the degree-`(1, 1)` / `(2, 2)` counterexample $S_1(u, v) = (u + uv, v + u, 0)$ and $S_2(s, t) = (s + t, (s^2 + 1)(t^2 + 1), 0)$, which have coincidence inside $S(a, b) = (4a, 4b, 0)$ and satisfy all standing hypotheses, yet have no bilinear reparameterization and inconsistent `(k6)` (`lem2_prop1_ii_thm3_counterexample`, `not_prop1_ii_fwd`, `not_thm3_fwd`).
- **Repair**: Proved the sound `←` directions (`haveCoincidence_of_hasBilinearReparam`, `haveCoincidence_of_bilinearSysK6_and_gridEq`), exact `HasBilinearReparam` characterization (`hasBilinearReparam_iff_exists_bilinearSysK6`), and Algorithm 2 soundness (`bilinearAlg_coincidentPart_sound`, `not_hasBilinearReparam_of_bilinearAlgOutcome_different`).

### 7. Lemma 3 (`lem2`, lines 418–458)
- **Source claim (`CAGD_IGS2023templateKRASSI-ARXIV.tex:418-420`)**: If irreducible surfaces $S_1, S_2$ of degrees $(n, m)$ and $(n + m, n + m)$ have coincidence, then $\boldsymbol{\rho}, \boldsymbol{\delta}_1, \dots, \boldsymbol{\delta}_4$ are collinear.
- **Discrepancy**: Fails on the same degree-`(1, 1)` / `(2, 2)` counterexample under `HaveCoincidence` with all standing hypotheses (`lem2_prop1_ii_thm3_counterexample`, `not_lem2_collinear_bdryDelta`).
- **Repair**: Holds unconditionally under `HasBilinearReparam` (`collinear_tpbRho_bdryDelta_of_hasBilinearReparam`).

### 8. Claim 1 (`c1` / `(e325)`, lines 566–576) and `(e126)` Odd-Degree Uniqueness (lines 583–585)
- **Source claim (`CAGD_IGS2023templateKRASSI-ARXIV.tex:574-576, 583-585`)**: System `(e325)` ($x^n y^m = \kappa_1$, $\alpha x + \beta y = Cxy$) has at most two real solutions, and when $n + m$ is odd, `(e126)` has a unique real solution.
- **Discrepancy**:
  - For odd $n + m = 3$ ($n = 1, m = 2, \alpha = 1, \beta = 1, C = 7/12, \kappa_1 = 48$), both `(e325)` and `(e126)` admit **three** distinct rational solutions: $(3, 4)$, $(12, 2)$, and $(4/3, -6)$ (`claim1_three_rational_roots`, `not_claim1_odd_unique_e126`).
  - For $n = 2, m = 2, \alpha = 1, \beta = 1, C = 1, \kappa_1 = 625/36$, both `(e325)` and `(e126)` admit **four** distinct rational solutions: $(5/2, 5/3)$, $(5/3, 5/2)$, $(5/6, -5)$, and $(-5, 5/6)$ (`claim1_four_rational_roots`, `not_claim1_at_most_two`).
- **Repair**: Proved the sharp general bound `≤ 4` via Rolle's theorem for $1 \le n, 1 \le m, \kappa \neq 0, (\alpha, \beta, C) \neq (0, 0, 0)$ (`bilinearSysE325_finite`, `bilinearSysE325_ncard_le_four`), plus the sharp `≤ 2` bounds when $\alpha = 0 \lor \beta = 0 \lor C = 0$ (`bilinearSysE325_ncard_le_two_of_degenerate`) or $n = m = 1$ (`bilinearSysE325_ncard_le_two_of_one_one`).

### 9. Lemma 4 (`lem4`, lines 501–504)
- **Source claim (`CAGD_IGS2023templateKRASSI-ARXIV.tex:501-504`)**: If `(k6)` is consistent and $\mathrm{rank}(\boldsymbol{\rho}, \boldsymbol{\rho}^{1,0}, \boldsymbol{\rho}^{0,1}) = 3$, it has a unique solution; if rank $= 2$, it has at most two solutions.
- **Discrepancy**: Both parts fail as stated:
  - **Rank 2**: Irreducible non-planar surfaces of degrees `(2, 2)` and `(4, 4)` satisfying Remark 1 linear independence, `rank(M) = 2`, `HaveCoincidence`, and `HasBilinearReparam` admit **four** distinct integer solutions to `(k6)`, all satisfying `QuadNonCollinear` and `Polygon.HasNondegenerateVertices` (`lem4_rank2_four_solutions`, `not_lem4_rank2_at_most_two`). (Even up to `GridEqUpToSymm`, Example 4 and rank-2 symmetry allow more than one `(k6)` solution, and Claim 1's true edge bound is `≤ 4` rather than `≤ 2`.)
  - **Rank 3**: When the domain quadrilateral is collinear, irreducible surfaces of degrees `(1, 1)` and `(2, 2)` with `rank(M) = 3` admit **infinitely many** solutions to `(k6)` (`lem4_rank3_collinear_quad_infinite`, `not_lem4_rank3_unique`).
- **Repair**: Proved rank-3 uniqueness under `QuadNonCollinear` and `∀ k, bdryDelta p₂ k ≠ 0` (`bilinearSysK6_unique_of_rank_three`, `bilinearSysK6_unique_of_vecMatrix_rank_three`, `bilinearSysK6_unique_of_matrix_rank_three`), and proved rank-2 finiteness with bound `≤ 256` (`4^4`) under `QuadNonCollinear`, `tpbRho p₁ ≠ 0`, and `∀ k, bdryDelta p₂ k ≠ 0` (`bilinearSysK6_quadNonCollinear_finite_of_rank_two`, `bilinearSysK6_quadNonCollinear_finite_of_matrix_rank_two`).

### 10. Remark 4 (`rmk2`, lines 712–717)
- **Source claim (`CAGD_IGS2023templateKRASSI-ARXIV.tex:712-717`)**: The mixed-degree cases $(n, n + m)$ and $(n + m, m)$ are analogous to $(n + m, n + m)$ with the same arguments.
- **Discrepancy**: For degrees $(n, m)$ and $(n + m, m)$, matching degrees forces $u(s, t)$ to depend only on $s$ (`reparamTPBMixedNM`), and the $t$-boundary curves of $S_2$ have degree $m$ rather than $n + m$, so `(e20)` and `(k6)` fail and their top differences need not be collinear with $\boldsymbol{\rho}_1$. Proved on an explicit irreducible `(2, 1)` / `(3, 1)` pair (`rmk2_deg_nm_counterexample`, `not_rmk2_bdryDelta_collinear`), alongside the sound mixed-degree coincidence theorem (`haveCoincidence_of_mixedNMReparam`).

---

### Formula, Index, and Typographical Discrepancies

1. **Surface locus definition (line 138)**: Defines $L(S)$ as $(u, v, S(u, v))$ in $\mathbb{R}^3$; from line 90 and Definition 1, the intended object is the image $S([0, 1]^2) \subseteq \mathbb{R}^3$ (`tpbLocus`).
2. **Lemma 1 differentiation evaluation (line 276)**: Writes $s = 0$ instead of $t = 0$ when evaluating $\partial^{n+m-1}/\partial s^n \partial t^{m-1}$.
3. **Equation `(e14)` and Corollary 1 `(e226)` parameter order (lines 340, 350–355)**: Placing $\nu$ copies of $a$ before $n - \nu$ copies of $b$ (and $\mu$ copies of $c$ before $m - \mu$ copies of $d$) yields control points whose Bernstein surface evaluates to $S((1-s)b + sa, (1-t)d + tc)$ (`evalTPB_cor1ControlPoint`) rather than $S((1-s)a + sb, (1-t)c + td)$; applying `gridFlip 3` recovers the direct reparameterization (`evalTPB_gridFlip_three_cor1ControlPoint`, `gridFlip_three_cor1ControlPoint_eq_reparamTPBAffine`).
4. **Algorithm 1 (`alg1`, lines 359–394)**:
   - Step 5 lists eight symmetries even when $n \neq m$ (where only four flip symmetries exist; `GridEqUpToSymm` handles both cases cleanly) and omits checking `gridTranspose` when solving `(k10)` for $n = m$.
   - Line 388 prints $D = \emptyset$ for the shared domain $G = \emptyset$.
5. **Lemma 4 proof notes (lines 537, 598)**:
   - Line 537 invokes `"By Remark 1"` (`rmk5`, which compiles as Remark 1) to assert $\mathrm{rank}(M) > 1$ (with a minor wording typo `"greater that 1"`), but $\mathrm{rank}(M) > 1$ does not follow from irreducibility alone since Remark 1 is false in general.
   - Line 598 `(e33)` prints $d_1 = a_1 + x_1$ instead of $d_1 = a_1 + x_2$.
6. **Vertex coordinate typo (line 621)**: Prints $A(a_1, b_1)$ instead of $A(a_1, a_2)$.
7. **Corollary 2 (`cor2`, `(e300)`, lines 637–663)**:
   - Line 638 prints $\nu = 0, \dots, n,\ \mu = 0, \dots, m$ instead of the simplex condition $\nu + \mu \le n + m$.
   - Line 640 omits $\sum_{i=0}^n \sum_{j=0}^m (c_{ij} / \binom{n+m}{i,j})$ from the right-hand expanded sum while writing an extra division by $\binom{n+m}{i,j}$ before $b_{ij}^\triangle$ (which already divides by $\binom{n+m}{i,j}$ in `(e32)`).
   - Lines 640–643 print the four inner summations in reverse order ($j_\beta, j_\alpha, i_\beta, i_\alpha$ outer-to-inner), whereas the bounds depend in order $i_\alpha$ (outer), $i_\beta$, $j_\alpha$, $j_\beta$ (inner). (`cor2ControlPoint` and `triBlossom_eq_cor2ControlPoint` formalize the corrected closed form.)
8. **Algorithm 2 (`alg2`, lines 667–704)**:
   - Step 2 divides by $\boldsymbol{\rho}$ (which can vanish for general irreducible surfaces), line 685 prints $k_i$ for $\kappa_i$, and line 698 prints $D = \emptyset$ for $G = \emptyset$.

---

### Section 3 Examples and Table Discrepancies

1. **Example 1 (line 727, Table 1)**: Prints $(a^*, b^*, c^*, d^*) = (0, 1/2, 1/6, 3/4)$, swapping the $u$-interval $(1/6, 3/4)$ and $v$-interval $(0, 1/2)$ (`ex1_reparamTPBAffine_eq`, `ex1_sameDegSysK10`).
2. **Example 2 (lines 804–806, Table 1)**: Prints $(-1/5, 1/2, 1/6, 3/4)$, again swapping the $(u, v)$ parameter intervals relative to $(1/6, 3/4, -1/5, 1/2)$ (`ex2_reparamTPBAffine_eq`, `ex2_sameDegSysK10`), and references Fig. 1b for $S_1$ (actually Fig. 1a) and Fig. 1b for the coincident part (actually Fig. 2b).
3. **Example 3 (lines 808–898, Table 2)**:
   - Line 810 prints $S_3$ in place of $S_2$ (`Surfaces S₁ and S₃...`).
   - Line 810 prints the quadrilateral vertices as $(0, 1/2, 1/2, 0, 1, 1/2, 1/2, 1)$, which reparameterizes $S_1$ to `gridFlip 1 ex3S2` (`ex3_reparamTPBBilinear_gridFlip_eq`) whereas `ex3S2` itself corresponds to $(1/2, 0, 0, 1/2, 1/2, 1, 1, 1/2)$ (`ex3_reparamTPBBilinear_eq`).
   - Table 2 (line 875) prints $\mathbf{p}_{35} = (2703/320, 97/64, -7/40)$ instead of $(703/320, 97/64, -7/40)$ (`ex3S2_raw_ne_ex3S2`).
4. **Example 4 (lines 900–1021, Table 3)**:
   - Compiles as Example 4 and Table 3 matching Fig. 4 (the internal `.tex` source labels are `example6` and `table5`, which is why the Lean definitions use the `ex6` prefix).
   - Line 960 contains a stray `)` in $\mathbf{p}_{13} = (63/32, -23423/138240), 116701/276480)$.
   - As expected for `rank(M) = 2` (`ex6S1_bilinearVecMatrix_rank`), both listed tuples solve `(k6)` (`ex6_bilinearSysK6`, `ex6_alt_bilinearSysK6`), and the first reproduces `ex6S2`.
5. **Example 5 (lines 1023–1156, Table 4)**:
   - Line 1024 prints $d_1 = -1$ instead of $d_1 = 1$ in `(1/2, -1/2, 0, 1/3, 1/2, 7/6, -1, 2/3)` (`ex5_reparamTPBBilinear_eq`, `ex5_bilinearSysK6`).
   - Line 1024 also states that `(k6)` has a unique solution, although `bilinearVecMatrix` of `ex5S1` has rank 2 (`ex5S1_bilinearVecMatrix_rank`, `ex5S1_not_linearIndependent`, since all three corner vectors have $x = 0$), so rank-3 uniqueness of Lemma 4 does not apply.
   - Caption of Fig. 5 (line 1047, `nm-hexagon`) references Table 3 instead of Table 4.
   - Table 4 (line 1144) duplicates $\mathbf{p}_{60} = (0, 17/15, -203/405)$ at $\mathbf{p}_{61}$ instead of $(1/6, 7631/4860, -3151/7290)$ (`ex5S2_raw_ne_ex5S2`).
