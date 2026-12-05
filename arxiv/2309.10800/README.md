# Quantum Algorithm for Estimating Betti Numbers Using Cohomology Approach (`arXiv:2309.10800`)

Lean 4 (`v4.36.0`) formalization of Nhat A. Nghiem, Xianfeng David Gu, and Tzu-Chieh Wei,
*"Quantum Algorithm for Estimating Betti Numbers Using Cohomology Approach"* (`arXiv:2309.10800`).

## Source & Attribution

- **Title**: *Quantum Algorithm for Estimating Betti Numbers Using Cohomology Approach*
- **Author(s)**: Nhat A. Nghiem, Xianfeng David Gu, Tzu-Chieh Wei
- **Copyright**: Copyright © 2023 Nhat A. Nghiem, Xianfeng David Gu, Tzu-Chieh Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.10800 (`arXiv:2309.10800`); arXiv:2309.10800
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

All sound definitions, discrete Hodge-theoretic results, simplicial cohomology / Betti number
identities, classical Algorithm 1 soundness, and block-encoding algebra from `arXiv:2309.10800`
are formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Several key original claims of `arXiv:2309.10800` — including the claimed
`O(polylog(|S_r|))` quantum complexity of `theorem:rthBetti` and `theorem: mainresult`, the
Frobenius norm and invertibility claims of `lemma: ACP` and Eqns. `(619)`/`(661)`, the size and
sparsity claims of `lemma: generallinearequation`, the Hermitian-dilation square-root step of
`lemma: entrycomputablematrix` / `lemma: nghiem2025refined`, the QSVT polynomial-inversion degree
claim in Appendix F (`sec: invertinglarge`), and Step 7 of `alg: quantumbettinumber` — do not hold
as stated under the paper's standing and local hypotheses and are formally disproved below on
canonical carriers (`Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`). Strictly dependent
downstream complexity claims are omitted rather than wrapped conditionally.

## Refuted Key Results

Every disproof below is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on genuine canonical carriers satisfying all standing and local
hypotheses of `arXiv:2309.10800`, accompanied by explicit non-vacuity witnesses
(`Papers.arxiv_2309_10800.isClosedSurfaceTriangulation_tetrahedronBoundary`,
`Papers.arxiv_2309_10800.isClosedSurfaceTriangulation_bipyramid`, and
`Papers.arxiv_2309_10800.isClosedSurfaceTriangulation_torusOrKlein`):

- **`theorem:rthBetti` (`main.tex:291-300`, `arXiv:2309.10800`) and `theorem: mainresult` (`main.tex:705-715`, `arXiv:2309.10800`) — Polylogarithmic Quantum Betti-Number Estimation**:
  Disproved by `Papers.arxiv_2309_10800.quantum_query_lower_bound_betti_one` and
  `Papers.arxiv_2309_10800.not_polylog_quantum_betti_estimation`, using the explicit family of
  closed, connected, uniform 6-regular triangulated 2-manifolds
  `Papers.arxiv_2309_10800.torusOrKlein` (`|S₀| = 3M`, `|S₁| = 9M`, `|S₂| = 6M`, `|S₃| = 0`;
  `β₁ = 2` on the flat torus via `Papers.arxiv_2309_10800.bettiNumber_one_torus` vs. `β₁ = 1`
  on every twisted flat Klein bottle via `Papers.arxiv_2309_10800.bettiNumber_one_klein`). Any
  quantum algorithm querying the full simplex-intersection oracle
  `Papers.arxiv_2309_10800.tkInputOracle` (`Section II.A`, `main.tex:179-200`) to estimate `β₁`
  within multiplicative error `ε' < 1/3` and failure probability `ξ ≤ 1/2` requires
  `(1 - 2 √(ξ (1 - ξ))) √M ≤ 2 √2 · T`, i.e. `T = Ω(√|S₁|)`, refuting `O(polylog(|S₁|))`.
- **`lemma: ACP` (`main.tex:622-630`, `1343-1388`, `arXiv:2309.10800`) and Literal Matrix Inverses `A⁻¹`, `K⁻¹` (`main.tex:619`, `661`)**:
  Frobenius norm formulas disproved on *every* closed triangulated 2-manifold by
  `Papers.arxiv_2309_10800.not_lemma_ACP_normA` (exact value `√(48|S₂|)` proved in
  `Papers.arxiv_2309_10800.frobenius_norm_matrixA`, not `√40 |S₂|`),
  `Papers.arxiv_2309_10800.not_lemma_ACP_normC` (exact value `√(3|S₂|)` proved in
  `Papers.arxiv_2309_10800.frobenius_norm_matrixC`, not `√3 |S₂|`), and
  `Papers.arxiv_2309_10800.not_lemma_ACP_normP` (exact value `√(8|S₁|)` proved in
  `Papers.arxiv_2309_10800.frobenius_norm_matrixP`, not `√2 |S₁|`). Literal invertibility of
  `A` and `K` is disproved on *every* closed triangulated 2-manifold / nonempty simplicial complex
  by `Papers.arxiv_2309_10800.matrixA_mulVec_ones`,
  `Papers.arxiv_2309_10800.matrixA_not_isUnit`,
  `Papers.arxiv_2309_10800.matrixK_mulVec_ones`, and
  `Papers.arxiv_2309_10800.matrixK_not_isUnit`.
- **`lemma: generallinearequation` (`main.tex:745-748`, `1487-1526`, `arXiv:2309.10800`) — Equal Matrix Dimensions and `O(r)` Sparsity**:
  Claim that `A^r, C^r, P^r` all have size `|S_r| × |S_r|` is disproved at `r = 1` for every
  closed triangulated 2-manifold by
  `Papers.arxiv_2309_10800.not_lemma_generallinearequation_equal_sizes` (since `3|S₂| = 2|S₁|`
  forces `|S₂| ≠ |S₁|`). Claim that `P^r` has row sparsity `O(r)` is disproved at `r = 0` on the
  closed triangulated 2-sphere bipyramid family `Papers.arxiv_2309_10800.bipyramidComplex`
  (`m ≥ 3`) by `Papers.arxiv_2309_10800.bipyramid_northPole_degree_ge` (north-pole vertex
  degree `≥ m`, unbounded as `m → ∞`).
- **`lemma: entrycomputablematrix` and `lemma: nghiem2025refined` (`main.tex:910-971`, `arXiv:2309.10800`) — Hermitian-Dilation Square-Root Block Encoding and Polylogarithmic Complexity**:
  Positive-semidefinite square-root identity `(‖A‖_F⁻² Aᴴ A)^{1/2} = ‖A‖_F⁻¹ A` is disproved for
  every Hermitian matrix with a negative Rayleigh quotient by
  `Papers.arxiv_2309_10800.not_psd_sqrt_eq_hermitian_of_neg_rayleigh`, and for every nonzero
  matrix's Hermitian dilation `A' = [[0, A], [Aᴴ, 0]]` by
  `Papers.arxiv_2309_10800.not_psd_eq_smul_hermitianDilation`. Top-left block extraction
  `(CFC.sqrt (c • (A')ᴴ A')) * (X ⊗ I)` vanishes identically for every square matrix `A` by
  `Papers.arxiv_2309_10800.hermitianDilation_psd_sqrt_mul_swap_topLeft_eq_zero`, and
  `Tr(‖A‖_F⁻² Aᴴ A) = 1` forces `κ_G ≥ rank(A)` by
  `Papers.arxiv_2309_10800.normalized_gram_trace_eq_one_and_min_eig_le_inv_rank`.
- **Appendix F (`sec: invertinglarge`, `main.tex:1562-1592`, `arXiv:2309.10800`) — `O(log ‖A‖_F)` QSVT Inversion of `A / ‖A‖_F`**:
  Rescaling `P'(x) = ‖A‖_F P(x)` violates the QSVT boundedness condition `|P'(x)| ≤ 1` on `[-1, 1]`
  by `Papers.arxiv_2309_10800.appendixF_rescaled_poly_violates_qsvt_bound`, and any QSVT-bounded
  real polynomial approximating `1 / (κ F x)` within `ε < 1/4` on `[1 / (κ F), 1 / F]`
  (`κ ≥ 2, F ≥ 2`) satisfies `Q.natDegree ≥ (√3 / 2)(1/2 - 2ε) κ F = Ω(κ F)` by
  `Papers.arxiv_2309_10800.appendixF_poly_degree_lower_bound` and
  `Papers.arxiv_2309_10800.not_log_degree_qsvt_matrix_inversion`.
- **Algorithm 2 Step 7 (`alg: quantumbettinumber`, `main.tex:697`, `arXiv:2309.10800`) — Rank Preservation Under Top-Left `Γ × Γ` Truncation**:
  Disproved by `Papers.arxiv_2309_10800.not_algorithm2_step7_topLeft_submatrix_preserves_rank`
  and `Papers.arxiv_2309_10800.algorithm2_step7_topLeft_submatrix_rank_counterexample` (an
  orthogonal projection `H` on `ℝ²` with `rank(H) = 1` whose top-left `1 × 1` submatrix has rank
  `0`).

**Downstream results not formalized (depend on refuted `lemma: ACP`, `lemma: generallinearequation`,
`lemma: entrycomputablematrix`, `lemma: nghiem2025refined`, `sec: invertinglarge`,
`alg: quantumbettinumber` Step 7, `theorem: mainresult`, and `theorem:rthBetti`)**:
the quantum complexity upper bounds of `alg: quantumbettinumber` (`main.tex:688-702`),
`theorem: mainresult` (`main.tex:705-715`, both multiplicative `β₁` and normalized `β₁/|S₁|`
clauses, whose proof chain depends directly on Appendix F, `lemma: entrycomputablematrix` /
`lemma: nghiem2025refined`, `lemma: ACP`, `A⁻¹`/`K⁻¹`, and Step 7 of `alg: quantumbettinumber`),
and `theorem:rthBetti` (`main.tex:291-300`, whose proof chain additionally relies on
`lemma: generallinearequation`).

## Formalization Notes

1. **Query-complexity obstruction for `theorem:rthBetti` (`main.tex:291-300`) and `theorem: mainresult` (`main.tex:705-715`)**:
   In the input model of Section II.A (`main.tex:179-200`), a triangulated 2-manifold is accessed
   via simplex-intersection and adjacency/incidence queries (`f(σ, τ)` and `F_r, G_r`). The
   triangulation family `Papers.arxiv_2309_10800.torusOrKlein M x` (`M ≥ 3`, `x : Fin M → Bool`)
   consists of closed, connected, uniform 6-regular triangulated surfaces with `|S₀| = 3M`,
   `|S₁| = 9M`, `|S₂| = 6M`, `|S₃| = 0`, where `x = 0` yields the flat torus `T²` (`β₁ = 2`) and
   every single-twist string `x = Cslib.Quantum.marked z` yields the flat Klein bottle `K²`
   (`β₁ = 1`). Notice that `main.tex` does not assume orientability in Theorems 1 or 2, and every
   entry of `tkInputOracle M x` depends on at most two coordinates of `x`. Applying Ambainis's
   value adversary bound (`Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value`)
   establishes `T = Ω(√M) = Ω(√|S₁|)` (`quantum_query_lower_bound_betti_one`,
   `not_polylog_quantum_betti_estimation`).
2. **Frobenius norms, geometric factor, and singularity of `A` and `K` (`lemma: ACP`, `main.tex:611-665`, `1283-1388`)**:
   In `main.tex:1283`, the area of an equilateral triangle of side length `a` is written as
   `√3 a² / 2` (rather than `√3 a² / 4`, as used at `main.tex:207`); `equilateral_2d_constants`
   records the exact equilateral area `√3 a² / 4`, dual-edge weight `w = 1/√3`, and ratio
   `1 / (w |f|) = 4 / a²`, while `regular_tetrahedron_3d_constants` verifies the 3D regular
   tetrahedron geometric ratios at `main.tex:1559`. For the uniform matrices `A`, `C`, `P` of
   `main.tex:622-630` and `1343-1388`, each row of `A` has diagonal `-6` and three off-diagonal
   entries `2`, giving squared row norm `36 + 3 · 4 = 48` (not `36 + 4 = 40`) and total Frobenius
   norm `‖A‖_F = √(48 |S₂|)` (`frobenius_norm_matrixA`, `not_lemma_ACP_normA`). Similarly, each
   row of `C` has three `1`s giving `‖C‖_F = √(3 |S₂|)` (`frobenius_norm_matrixC`,
   `not_lemma_ACP_normC`), and each row of `P` has two `±2` entries giving `‖P‖_F = √(8 |S₁|)`
   (`frobenius_norm_matrixP`, `not_lemma_ACP_normP`). Moreover, both `A` and `K` have constant
   row sum `0`, so `A *ᵥ 1 = 0` and `K *ᵥ 1 = 0` (`matrixA_not_isUnit`, `matrixK_not_isUnit`);
   consequently, the literal inverses `A⁻¹` (`main.tex:619`) and `K⁻¹` (`main.tex:661`) do not
   exist on any closed surface triangulation. In `SimplicialHodge.lean`,
   `exists_pseudoinverse_harmonic_projection` establishes the exact well-posed Moore–Penrose
   pseudoinverse harmonic projection `P_H = id - dCurr* A⁺ dCurr - dPrev K⁺ dPrev*`, which
   recovers the full soundness of classical Algorithm 1 (`algorithm1_rank_eq_finrank_harmonic`).
3. **Dimensions and sparsity in `lemma: generallinearequation` (`main.tex:745-748`, `1487-1526`)**:
   At `r = 1` on any closed triangulated 2-manifold, double-counting edge-face incidences gives
   `3|S₂| = 2|S₁|` (`three_mul_card_faces_eq_two_mul_card_edges`), so `|S₂| ≠ |S₁|` and the
   matrices `A¹` (`|S₂| × |S₂|`), `C¹` (`|S₂| × |S₁|`), and `P¹` (`|S₁| × |S₂|`) cannot all be
   `|S₁| × |S₁|` (`not_lemma_generallinearequation_equal_sizes`). Furthermore, at `r = 0`, the
   number of `1`-simplices incident to a `0`-simplex can be arbitrarily large on closed
   triangulated 2-manifolds, as witnessed by the `m`-gonal bipyramid 2-sphere `bipyramidComplex m`
   (`isClosedSurfaceTriangulation_bipyramid`, `bipyramid_northPole_degree_ge`).
4. **Hermitian-dilation square-root construction (`lemma: entrycomputablematrix` / `lemma: nghiem2025refined`, `main.tex:910-971`)**:
   Step 1 of `lemma: nghiem2025refined` — tracing out the second register of
   `‖A‖_F⁻¹ ∑ i j, A j i |i, j⟩` to obtain `‖A‖_F⁻² (Aᴴ A)ᵀ` — holds verbatim and is proved in
   `partialTraceRight_column_state`. However, Step 2 asserts that taking the positive square root
   `(‖A‖_F⁻² Aᴴ A)^{1/2}` recovers `‖A‖_F⁻¹ A` (which fails for every Hermitian matrix with a
   negative Rayleigh quotient by `not_psd_sqrt_eq_hermitian_of_neg_rayleigh`), and applies this to
   the Hermitian dilation `A' = [[0, A], [Aᴴ, 0]]` followed by multiplying by `X ⊗ I`. Because the
   positive semidefinite square root of `(A')ᴴ A' = diag(A Aᴴ, Aᴴ A)` is block-diagonal, it never
   equals a positive multiple of `A'` for any `A ≠ 0` (`not_psd_eq_smul_hermitianDilation`), and
   multiplying it by `X ⊗ I` always has top-left block `0`
   (`hermitianDilation_psd_sqrt_mul_swap_topLeft_eq_zero`). In addition,
   `Tr(‖A‖_F⁻² Aᴴ A) = 1` forces its smallest positive eigenvalue to be at most `1 / rank(A)`
   (`normalized_gram_trace_eq_one_and_min_eig_le_inv_rank`), so its condition number grows at
   least as `rank(A)` rather than remaining `O(1)`.
5. **QSVT polynomial inversion of `A / ‖A‖_F` (Appendix F, `sec: invertinglarge`, `main.tex:1562-1592`)**:
   Appendix F proposes approximating `x ↦ 1 / (‖A‖_F x)` on `[1 / (κ ‖A‖_F), 1 / ‖A‖_F]` in
   degree `O(log ‖A‖_F)` by multiplying an approximation `P` by `‖A‖_F`. This rescaling violates
   the mandatory QSVT bound `|P'(x)| ≤ 1` on `[-1, 1]`
   (`appendixF_rescaled_poly_violates_qsvt_bound`), and Bernstein's inequality
   (`Polynomial.sqrt_mul_abs_eval_derivative_le` from
   `CslibFrontier.Foundations.Analysis.MarkovBrothersInequality`) proves that any QSVT-bounded
   polynomial achieving error `ε < 1/4` on `[1 / (κ F), 1 / F]` requires degree `Ω(κ F)`
   (`appendixF_poly_degree_lower_bound`, `not_log_degree_qsvt_matrix_inversion`).
6. **Top-left `Γ × Γ` submatrix truncation in Algorithm 2 Step 7 (`alg: quantumbettinumber`, `main.tex:697`)**:
   Even for an exact harmonic projection `ℍ = P_{H_Δ} W` with `W = I` and `Γ ≥ β > 0`, the
   top-left `Γ × Γ` submatrix `ℍ_Γ` need not have rank `β`
   (`not_algorithm2_step7_topLeft_submatrix_preserves_rank`,
   `algorithm2_step7_topLeft_submatrix_rank_counterexample`).
7. **Discrete vs. smooth background results and cited QSVT primitives**:
   The paper's differential-geometry background (`theorem: hodgedecompo`,
   `theorem: dualharmonicderham`, `theorem: dualsimderham`, `main.tex:1153-1185`) is formalized in
   the discrete simplicial setting actually used by the algorithms
   (`discrete_hodge_decomposition`, `discreteHodgeCohomologyEquiv`,
   `finrank_simplicialHarmonicSpace_eq_bettiNumber` connecting directly to
   `TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization K) r`). Cited literature black boxes from
   Appendix A (`lemma: As`, `lemma: amp_amp`, `lemma: matrixinversion`, `lemma: statepreparation`,
   `lemma: positive`) are external published results invoked only inside the refuted quantum
   complexity chains; all constructive block-encoding lemmas whose algebraic proofs appear in
   Section IV.A and Appendix A (`def: blockencode` + 3 corollaries, `lemma: product`,
   `lemma: tensorproduct`, `lemma: sumencoding`, `lemma: scale`, `lemma: improveddme`, and
   `lemma: nghiem2025refined` Step 1) are proved directly under standard Lean axioms in
   `BlockEncoding.lean`.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [BlockEncoding.lean](Papers/arxiv_2309_10800/BlockEncoding.lean) | `IsBlockEncoding`, `IsApproxBlockEncoding`, exact QSVT block-encoding algebra (`lemma: product`, `lemma: tensorproduct`, `lemma: scale`, `lemma: sumencoding`, `lemma: improveddme`, Step 1 partial trace), and formal refutations of `lemma: entrycomputablematrix`, `lemma: nghiem2025refined`, and Appendix F (`sec: invertinglarge`). |
| [DiscreteMatrices.lean](Papers/arxiv_2309_10800/DiscreteMatrices.lean) | Input-model matrices (`F_r`, `G_r`), `IsClosedSurfaceTriangulation`, Poincaré dual cells, discrete Hodge star & weighted adjoint codifferential, 2D equilateral / 3D regular-tetrahedron constants, exact Frobenius norms and refutations of `lemma: ACP` and `A⁻¹`/`K⁻¹`, `tetrahedronBoundary` witness, and `bipyramidComplex` refutations of `lemma: generallinearequation`. |
| [SimplicialHodge.lean](Papers/arxiv_2309_10800/SimplicialHodge.lean) | Finite-dimensional discrete Hodge decomposition, discrete Hodge isomorphism, Moore–Penrose pseudoinverse harmonic projection, classical Algorithm 1 soundness (`algorithm1_rank_eq_finrank_harmonic`), combinatorial Dirac operator, `dim H^r_Δ(K) = TauCeti.bettiNumber ℝ \|K\| r`, Euler–Poincaré formula, and refutation of Algorithm 2 Step 7. |
| [TorusKlein.lean](Papers/arxiv_2309_10800/TorusKlein.lean) | Explicit flat 6-regular triangulated surface family `torusOrKlein M x`, cell bijections (`3M, 9M, 6M, 0`), `IsClosedSurfaceTriangulation`, and connectivity `β₀ = 1`. |
| [TorusKleinHomology.lean](Papers/arxiv_2309_10800/TorusKleinHomology.lean) | Exact wrap-independent 2-cycle orientation table `stripSign`, proving `β₂(T²) = 1, β₁(T²) = 2` (`bettiNumber_one_torus`) and `β₂(K²) = 0, β₁(K²) = 1` (`bettiNumber_one_klein`). |
| [QueryLowerBound.lean](Papers/arxiv_2309_10800/QueryLowerBound.lean) | Full simplex-intersection input oracle `tkInputOracle`, locality bound, and `Ω(√\|S₁\|)` quantum query lower bound (`quantum_query_lower_bound_betti_one`, `not_polylog_quantum_betti_estimation`) refuting `theorem: mainresult` and `theorem:rthBetti`. |
| [arxiv-2309.10800.lean](Papers/arxiv_2309_10800/) | Umbrella entrypoint re-exporting all six modules. |

## Upstream Declarations Reused

- **`Mathlib`**: `AbstractSimplicialComplex`, `EuclideanSpace`, `LinearMap.adjoint`,
  `Submodule.starProjection`, `Matrix.unitaryGroup`, `Matrix.kroneckerMap`, `Matrix.PosSemidef`,
  `Matrix.IsHermitian.eigenvalues`, `CFC.sqrt`, `Matrix.frobeniusNormedAddCommGroup`, `Matrix.rank`,
  `exists_deriv_eq_slope`.
- **`TauCeti`**: `AbstractSimplicialComplex.RealizationCell`, `TauCeti.OrderedSimplicialChain`,
  `TauCeti.OrderedSimplicialChain.boundary`, `TauCeti.orderedSimplicialChainComplex`,
  `TauCeti.orderedSimplicialHomologyIsoSingularHomology`, `AbstractSimplicialComplex.Realization`,
  `TauCeti.bettiNumber`.
- **`Cslib` & `CslibFrontier`**: `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`,
  `Cslib.Quantum.partialTraceRight` (`CslibFrontier.Foundations.Quantum.DensityMatrix`),
  `Polynomial.sqrt_mul_abs_eval_derivative_le`
  (`CslibFrontier.Foundations.Analysis.MarkovBrothersInequality`), `Cslib.Quantum.marked`
  (`CslibFrontier.Computability.QueryComplexity.Quantum.Search`),
  `Cslib.Quantum.ValueState`, `Cslib.Quantum.runValue`, `Cslib.Quantum.measureProb`,
  `Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value`
  (`CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary`).

## Source Item Correspondence

| Source Item (`main.tex`) | Status | Lean Declaration(s) (`Papers.arxiv_2309_10800.*`) |
| :--- | :--- | :--- |
| `alg: bettinumber` (`274-287`) | Proved (with pseudoinverse repair) | `exists_pseudoinverse_harmonic_projection`, `algorithm1_rank_eq_finrank_harmonic` |
| `theorem:rthBetti` (`291-300`) | Refuted / Downstream omitted | `quantum_query_lower_bound_betti_one`, `not_polylog_quantum_betti_estimation` |
| `def: blockencode` + 3 Cors (`572-593`) | Proved | `IsBlockEncoding`, `IsApproxBlockEncoding`, `IsBlockEncoding.action_decomp`, `blockEncoding_self`, `blockEncoding_pad_left`, `blockEncoding_pauliZ_one` |
| `lemma: ACP` (`622-630`, `1343-1388`) | Refuted & repaired | `frobenius_norm_matrixA`, `not_lemma_ACP_normA`, `frobenius_norm_matrixC`, `not_lemma_ACP_normC`, `frobenius_norm_matrixP`, `not_lemma_ACP_normP`, `matrixA_not_isUnit`, `matrixK_not_isUnit` |
| `alg: quantumbettinumber` (`688-702`) | Step 7 refuted / Downstream omitted | `not_algorithm2_step7_topLeft_submatrix_preserves_rank`, `algorithm2_step7_topLeft_submatrix_rank_counterexample` |
| `theorem: mainresult` (`705-715`) | Refuted / Downstream omitted | `quantum_query_lower_bound_betti_one`, `not_polylog_quantum_betti_estimation` |
| `lemma: generallinearequation` (`745-748`, `1487-1526`) | Refuted | `not_lemma_generallinearequation_equal_sizes`, `isClosedSurfaceTriangulation_bipyramid`, `bipyramid_northPole_degree_ge` |
| `lemma: product` (`844-847`) | Proved | `blockEncoding_product` |
| `lemma: tensorproduct` (`849-854`) | Proved | `blockEncoding_tensorProduct` |
| `lemma: As` (`856-859`) | Cited external (used in refuted chain) | — |
| `lemma: sumencoding` (`862-865`) | Proved | `blockEncoding_linearCombination` |
| `lemma: scale` (`867-878`) | Proved | `ryGate`, `ryGate_mem_unitaryGroup`, `blockEncoding_scale` |
| `lemma: amp_amp` (`881-898`) | Cited external (used in refuted chain) | — |
| `lemma: matrixinversion` (`901-906`) | Cited external (used in refuted chain) | — |
| `lemma: entrycomputablematrix` (`910-917`) | Refuted | `hermitianDilation`, `not_psd_eq_smul_hermitianDilation`, `hermitianDilation_psd_sqrt_mul_swap_topLeft_eq_zero` |
| `lemma: nghiem2025refined` (`920-928`, `935-971`) | Step 1 proved; Step 2 & complexity refuted | `partialTraceRight_column_state`, `not_psd_sqrt_eq_hermitian_of_neg_rayleigh`, `normalized_gram_trace_eq_one_and_min_eig_le_inv_rank` |
| `lemma: statepreparation` (`930-933`) | Cited external (used in refuted chain) | — |
| `lemma: improveddme` (`939-942`) | Proved | `blockEncoding_densityMatrix` |
| `lemma: positive` (`945-950`) | Cited external (used in refuted chain) | — |
| Def. Simplices (`982-1022`) | Canonical reuse | `AbstractSimplicialComplex`, `AbstractSimplicialComplex.RealizationCell`, `SimplexSet` |
| `def: chaingroup` (`1027-1036`) | Canonical reuse | `TauCeti.OrderedSimplicialChain`, `SimplicialCochain` |
| `theorem: hodgedecompo` (`1153-1166`) | Proved (discrete) | `discrete_hodge_decomposition`, `discrete_hodge_decomposition_elem`, `discrete_hodge_components_unique` |
| `theorem: dualharmonicderham` (`1171-1177`) | Proved (discrete) | `discreteHodgeCohomologyEquiv` |
| `theorem: dualsimderham` (`1179-1185`) | Proved | `finrank_simplicialHarmonicSpace_eq_bettiNumber` |
| `lemma: discreteform` (`1216-1231`) | Proved | `discreteHodgeStar`, `discreteHodgeStar_ratio`, `weightedCodiff`, `weightedInner_d_eq_weightedInner_codiff`, `equilateral_2d_constants` |
| `lemma: poincaredualityconstruction` (`1425-1442`) | Proved | `poincareDualCell`, `poincareDualCell_down_closed`, `singleton_mem_poincareDualCell`, `card_le_of_mem_poincareDualCell` |
| `lemma: generalcodiffoperator` (`1458-1483`) | Proved | `hodgeStar_sign_sq`, `weightedCodiff`, `weightedInner_d_eq_weightedInner_codiff`, `regular_tetrahedron_3d_constants` |
| Appendix F `sec: invertinglarge` (`1562-1592`) | Refuted | `appendixF_rescaled_poly_violates_qsvt_bound`, `appendixF_poly_degree_lower_bound`, `not_log_degree_qsvt_matrix_inversion` |
