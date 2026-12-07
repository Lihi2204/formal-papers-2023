# Eigenvectors of Graph Laplacians: A Landscape (`arXiv:2301.08369v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of J.-G. Caputo and A. Knippel,
*Eigenvectors of graph Laplacians: a landscape* (`arXiv:2301.08369v1`). All fourteen submodules in
[`Papers/arxiv-2301.08369/`](.) compile with zero `sorry` strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiom pillars.

## Source & Attribution

- **Title**: *Eigenvectors of graph Laplacians: a landscape*
- **Author(s)**: J. -G. Caputo, A. Knippel
- **Copyright**: Copyright © 2023 J. -G. Caputo, A. Knippel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.08369 (`arXiv:2301.08369`; version `arXiv:2301.08369v1`, arXiv math.SP 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, lemmas, propositions, theorems,
  special-graph spectral formulas, eigenvalue-preserving/shifting transformations, `λ`-subgraph
  Schur-complement analysis, text- and table-specified examples (`Table 1` including `3 ± √5` and
  `0`, `C_6ᶜ`, `5.6 → 5.23`, `C_3 ⊔ C_4` regular expansion, `Fig. 13`, `Fig. 14`, `Table 2`), and
  small-graph `1s`–`6s` landscape and minimality classifications (`|V| ≤ 6`, all `30` graphs
  `5.1..5.30` and all `113` entries `6.1..6.112`, `6.87B`) from `ck.tex`
  (`arXiv:2301.08369v1`) are formalized inside `namespace Papers.arxiv_2301_08369`. Note that
  the `.eps` figure files referenced via `\epsfig` in `ck.tex` are absent from
  `arXiv:2301.08369`, so purely graphical figure-only illustrations without
  text/table specifications are outside the staged text source.
- **Open conjectures & errata**: Two open remarks in Section 6.2 (`ck.tex:1206`, asking whether
  Case (iii) admits non-soft-node realizations when `L'` and `bar{Δ}` share an eigenvector, and
  `ck.tex:1230`, conjecturing Case (iv) has no solutions) remain explicitly separated: Case (iii)'s
  question is open in the literature, while Case (iv)'s claim (`ck.tex:1208-1210`) is refuted on a
  connected counterexample (`case_iv_connected_counterexample`). All source discrepancies and sharp
  repairs are documented with compiling counterexamples in [Formalization Notes](#formalization-notes) and
  [`Errata.lean`](Papers/arxiv_2301_08369/Errata.lean).

## Canonical Shared Carriers Used

All results are stated directly on shared `Mathlib` and `PaperLib` types:

- **Graphs & Laplacians**: `SimpleGraph`, `SimpleGraph.lapMatrix`, `SimpleGraph.degMatrix`,
  `SimpleGraph.adjMatrix`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.Copy`,
  `SimpleGraph.weightedLapMatrix`, `SimpleGraph.extendAtRoot`, `SimpleGraph.coneGraph`,
  `SimpleGraph.IsGeneralizedLaplacian`.
- **Classical graph families & bases**: `SimpleGraph.Colorable`, `SimpleGraph.cycleGraph`,
  `SimpleGraph.pathGraph`, `SimpleGraph.starGraph`, `completeBipartiteGraph`,
  `completeMultipartiteGraph`, `SimpleGraph.cycleFourierBasis`, `SimpleGraph.pathLaplacianBasis`,
  `SimpleGraph.pathLaplacianEigenvalue`.
- **Graph operations & algebraic tools**: `SimpleGraph.Subgraph.IsPerfectMatching`,
  `SimpleGraph.boxProd`, `Matrix.kronecker`, `SimpleGraph.lapMatrix_add_compl`,
  `Matrix.IsHermitian.eigenvectorBasis`, `num_dvd_of_is_root`, `den_dvd_of_is_root`.

## Module Map

| Module | Source sections | Key formalized content |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2301_08369/Defs.lean) | Sec. 2 (`ck.tex:174-259`) | `IsLapEigenvector`, `IsWeightedLapEigenvector`, `IsSoftNode`, Merris's `n - 1` degree vanishing theorem, `k`-partite/cycle/chain/clique bridges |
| [`IntegralityAndSoftness.lean`](Papers/arxiv_2301_08369/IntegralityAndSoftness.lean) | Sec. 2.1, 6.1 (`ck.tex:260-316, 1024-1046`) | Integer eigenvectors for integer `λ`, Rational Root Lemma, integer-or-irrational eigenvalues, `IsLambdaGraph`, `IsLambdaSoftGraph`, `IsLambdaMinimal`, `IsLambdaSoftMinimal` |
| [`CliquesAndMultipartite.lean`](Papers/arxiv_2301_08369/CliquesAndMultipartite.lean) | Sec. 3.1–3.2 (`ck.tex:321-376`) | Characteristic polynomials, spectra, and eigenvectors for `K_n`, `S_n` (repaired `λ = n` eigenvector), `K_{n₁,n₂}`, and `K_{s₁,...,sₚ}` (repaired multiplicity `p - 1`) |
| [`PreservingTransforms.lean`](Papers/arxiv_2301_08369/PreservingTransforms.lean) | Sec. 4 (`ck.tex:507-780`) | Link (single- and two-graph), articulation, soldering (unweighted and weighted), regular expansion (harmonic characterization and `x_i ≠ 0` hypothesis), soft-square gadget |
| [`ShiftingTransforms.lean`](Papers/arxiv_2301_08369/ShiftingTransforms.lean) | Sec. 5 (`ck.tex:783-1016`) | Soft-node insertion (`λ + k` and weighted `λ + k w`), universal soft-node cone (`λ + 1`), alternate perfect matchings (`λ ± 2`), Cartesian product `G □ H` and `P_n □ P_m`, graph complement `Gᶜ` (`|V| - λ`) and `6.35`/`6.101` |
| [`CyclesAndChains.lean`](Papers/arxiv_2301_08369/CyclesAndChains.lean) | Sec. 3.3–3.4 (`ck.tex:381-504`) | Exact trigonometric eigenpairs and characteristic polynomials for `cycleGraph n` and `pathGraph n`, sharp `4 ∣ n` cycle zero-count bound, odd-divisor chain criterion, odd-`n` shared cycle/chain eigenpairs |
| [`LambdaSubgraphs.lean`](Papers/arxiv_2301_08369/LambdaSubgraphs.lean) | Sec. 6.2–6.3 (`ck.tex:1051-1347`) | Cross-coupling Laplacian `δ`, repaired Thm. 6.5 (`|B₁| = 1`), Schur complement `Δ` and denominator-cleared spectrum, Cases (i)–(iv), repaired Thm. 6.7 (`sliart`), Fig. 13 and Fig. 14 |
| [`LandscapeCatalog.lean`](Papers/arxiv_2301_08369/LandscapeCatalog.lean) | Sec. 6.10, App. A–B (`ck.tex:1524-1566, 1684-2330`) | `crsGraph5`, `crsGraph6`, connectivity and edge counts, `265` verified `appB5Rows`/`appB6Rows`, `6.31` family, irrational soft spectra of `5.16`, `5.21`, `5.24`, `5.30` |
| [`MinimalSoftGraphs.lean`](Papers/arxiv_2301_08369/MinimalSoftGraphs.lean) | Sec. 6.4–6.9 (`ck.tex:1368-1520`) | Global uniqueness of `P₃` for minimal `1`-soft graphs, infinite minimal cycle families `C_{4q}` (`λ = 2`) and `C_{3r}` (`λ = 3`), complete tripartite `K_{a,b,c}` minimality |
| [`SubgraphMinimalityCheckers.lean`](Papers/arxiv_2301_08369/SubgraphMinimalityCheckers.lean) | Sec. 6.5–6.11 (`ck.tex:1410-1595`) | Fraction-free full-column-rank non-softness and proper connected subgraph exhaustion certifying minimality of `5.22`, `6.73`, `6.93`, `6.70` |
| [`LandscapeClassification.lean`](Papers/arxiv_2301_08369/LandscapeClassification.lean) | App. B (`ck.tex:1901-2330`) | Complete decidable `1s..6s` classification on `crsGraph5` and `crsGraph6`, exact counts modulo graph coincidences |
| [`MinimalClassification.lean`](Papers/arxiv_2301_08369/MinimalClassification.lean) | Sec. 6.11, App. B (`ck.tex:1568-1595`) | Complete minimal `1s..6s` classification up to `6` vertices (`14` generators, proper subgraph copies for all `192` non-minimal pairs, combined counts `(1, 1, 3, 3, 3, 3)`) |
| [`LandscapeConnections.lean`](Papers/arxiv_2301_08369/LandscapeConnections.lean) | Sec. 6.4–6.9, 6.11 (`ck.tex:1398-1595`) | Explicit graph isomorphisms linking `1s..6s` families and systematic `(λ + 1)`-soft construction rules |
| [`Errata.lean`](Papers/arxiv_2301_08369/Errata.lean) | All sections | Compiling connected- and domain-graph counterexamples and sharp repairs for every mathematical and catalog discrepancy in [Formalization Notes](#formalization-notes) |

## Formalization Notes

Statement discrepancies, missing hypotheses, and catalog misprints observed while formalizing
J.-G. Caputo and A. Knippel, *Eigenvectors of graph Laplacians: a landscape* (`arXiv:2301.08369v1`,
`ck.tex`). Every item below has a compiling counterexample on genuine
domain graphs and a sharp repair proved under standard Lean axioms in
[`Errata.lean`](Papers/arxiv_2301_08369/Errata.lean) and the corresponding section modules.

### Section 3: Special Graphs

1. **Star top eigenvector (`ck.tex:337`, Section 3.1)**
   - *Discrepancy*: For `S_n` (`n ≥ 2`) and `λ = n`, the text writes `(n + 1) e¹ - ∑_{k=2}^n eᵏ`,
     whose coordinate sum is `2 ≠ 0`, violating orthogonality to `1`.
   - *Counterexample & repair*: [`star_printed_topVec_fails_and_repaired`](Papers/arxiv_2301_08369/Errata.lean#L108) shows
     that `v_bad` fails `IsLapEigenvector (starGraph ⟨0, _⟩) n` for all `n ≥ 2`, while `(n - 1) e⁰ -
     ∑_{k ≠ 0} eᵏ` (`starTopVec`, proved in `isLapEigenvector_starTopVec`) succeeds.

2. **Complete multipartite top-eigenvalue multiplicity (`ck.tex:373`, Section 3.2)**
   - *Discrepancy*: The spectrum of `K_{n₁,...,nₚ}` lists the top eigenvalue `n = ∑ nᵢ` with
     multiplicity `p` (`n^p`) rather than `p - 1` (`n^{p-1}`).
   - *Counterexample & repair*: [`completeMultipartite_top_rootMultiplicity`](Papers/arxiv_2301_08369/Errata.lean#L132) proves
     that for any `p ≥ 1` and nonempty part sizes, `(G.lapMatrix ℝ).charpoly.rootMultiplicity n =
     p - 1 ≠ p` (from `charpoly_lapMatrix_completeMultipartiteGraph` in `CliquesAndMultipartite.lean`).

3. **Cycle top eigenvalue index and half-zero reachability (`ck.tex:404-405, 445`, Section 3.3)**
   - *Discrepancies*:
     1. For `n = 2p`, the eigenvalue `4` is written as `λ_{2p} = μ_p`, whereas in 1-based indexing of
        Eq. `val_cyc` (`ck.tex:386`) `4 = μ_{p+1} = 4 sin²(p π / (2p))` and `μ_p < 4` for `p ≥ 2`
        (e.g., `μ₂ = 2` on `C₄`).
     2. The bound `≤ n / 2` zeros is said to be reached for all even `n`, which fails when `n ≡ 2 (mod 4)`
        (e.g., `C₆` has no eigenvector with `3` zeros).
   - *Counterexample & repair*: [`cycle_printed_index_and_max_zeros`](Papers/arxiv_2301_08369/Errata.lean#L187) records both
     the shifted index `cycleEigenvalue (2 * p) p = 4` (`μ_p < 4`) and the sharp iff condition
     `4 ∣ n` for reaching `(n : ℝ) / 2` zero coordinates for `n ≥ 3` (`CyclesAndChains.lean`).

4. **Chain odd-divisor zero criterion (`ck.tex:464-465`, Section 3.4)**
   - *Discrepancy*: For odd `k`, the text states that every vertex `j` (1-indexed) with `2j - 1 ∣ n`
     is a zero entry of `v^k`. However, `2·1 - 1 = 1 ∣ n` always fails (`v₁^k ≠ 0`), and at `n = 9`,
     `k = 3` (odd), `j = 2` (`2j - 1 = 3 ∣ 9`), `v₂³ ≠ 0`.
   - *Counterexample & repair*: [`chain_printed_odd_divisors_counterexample`](Papers/arxiv_2301_08369/Errata.lean#L207) and
     `isZero_chainVec_iff_dvd_gcd` in `CyclesAndChains.lean` prove the exact criterion: `(n /
     gcd(n, 2j - 1)) ∣ (k - 1)` with odd quotient.

### Section 4: Preserving Transformations

5. **Regular expansion when `x_i = 0` or `H` is disconnected (`ck.tex:643-651, 678-679, 697-699`, Section 4.4)**
   - *Discrepancies*:
     1. Step `p x_n = λ x_n` deduces `λ = p` without requiring `x_i ≠ 0`; when `x_i = 0`, expanding
        at `i` still preserves `λ` even for `λ ≠ p`.
     2. If `x_i = 0`, `λ ≠ p`, and `H` is disconnected, Eq. `cond_contrac` (`ck.tex:699`) can hold for
        a non-constant harmonic vector `y` without extending to a `λ`-eigenvector on the expanded
        graph unless `λ = p` or `H` is connected.
   - *Counterexample & repair*: [`regularExpand_zero_root_and_disconnected_counterexample`](Papers/arxiv_2301_08369/Errata.lean#L227)
     exhibits a connected `5`-vertex graph at `λ = 2 ≠ p = 1` where constant expansion via `K₂`
     succeeds while `H = K₂ ⊔ K₂` with harmonic `y = (1, 1, -1, -1)` satisfies `cond_contrac` yet
     fails to afford `λ = 2`. Sharp conditions (`x_i ≠ 0` or `H.Connected` / constant `y`) are proved
     in `PreservingTransforms.lean`.

6. **Weighted soft-square edge weights (`ck.tex:760-761`, Section 4.5)**
   - *Discrepancy*: Deleting edge `ij` (`x_i = -x_j`) removes `2 w_{ij} x_i` from row `i`, whereas
     the proof sets `w_{ik} = α w_{ij}` and `w_{il} = (1 - α) w_{ij}` (summing to `w_{ij}` instead of
     `2 w_{ij}`).
   - *Counterexample & repair*: [`softSquare_unscaled_weight_fails_and_repaired`](Papers/arxiv_2301_08369/Errata.lean#L344)
     shows that on `K₂` (`w ≡ 1, λ = 2, x = (1, -1)`), the unscaled weights fail for every `α : ℝ`,
     while `2 α w_{ij}` and `2 (1 - α) w_{ij}` (with symmetric partner weights at `j`) succeed for
     all `α : ℝ`.

### Sections 6.2 & 6.3: `λ`-Subgraphs and Concrete Examples

7. **Theorem 6.5 (`ck.tex:1095-1101`, Section 6.2)**
   - *Discrepancy*: Neither `p = 1` with `X_{n} = 0` nor `p > 1` with `X ≠ 0` on the boundary
     forces `X = X''(1:n)` or `X(1:n-p) = 0`.
    - *Counterexamples & repair*: `thm65_counterexample_soft` (`P₃ ⊂ S₄`, soft attachment vertex)
      and `thm65_counterexample_multi` (`P₃ ⊂ C₆`, `p = 2` non-soft boundary) in `LambdaSubgraphs.lean`
      (and [`sec62_and_sec63_errata_summary`](Papers/arxiv_2301_08369/Errata.lean#L712)); sharp rigidity holds when `|B₁| = 1`,
      `X_{v₀} ≠ 0`, and `dim ker(L - λI) = 1` (`exists_smul_eq_of_card_eq_one_finrank`).

8. **Rational Schur eigenvalues (`ck.tex:1154-1156`, Section 6.2)**
   - *Discrepancy*: Because `Δ = -bᵀ a⁻¹ b + c` has rational non-integer entries, Theorem 2.10
     (`eintirra`) does not restrict eigenvalues of `Δ` itself to integers or irrationals (`2/3` can
     occur).
   - *Counterexample & repair*: [`sec62_and_sec63_errata_summary`](Papers/arxiv_2301_08369/Errata.lean#L712) (`crossSchurMatrix_rational_noninteger_eigenvalue`
     with eigenvalue `2/3`), repaired by clearing a common denominator `D > 0` (`denominatorCleared_eigenvalue_int_or_irrational`
     in `LambdaSubgraphs.lean`).

9. **Theorem 6.7 (`ck.tex:1170-1197`, Section 6.2)**
   - *Discrepancy*: Assuming `X' ≠ 0` does not force `Δ = 0` (`X'` can lie in `ker Δ` with `Δ ≠ 0`
     whenever `|B₂| ≥ 2`), and `Δ = 0` with no isolated boundary vertices forces a surjection `B₁ → B₂`
     rather than `|B₁| = |B₂|` or `c_{ii} = 1` unless `|B₁| ≤ |B₂|`.
   - *Counterexamples & repair*: `thm67_counterexample_nonzero_schur` (`|B₂| = 2, Δ ≠ 0`) and
     `thm67_counterexample_surj` (`|B₁| = 2, |B₂| = 1, Δ = 0, c = (2) ≠ 1`), repaired in Parts A and B
     in `LambdaSubgraphs.lean`.

10. **Case (iv) existence and projection equations (`ck.tex:1208-1231`, Section 6.2)**
    - *Discrepancies*:
      1. Case (iv) asserts `({\bar Δ} + L') X' = λ X'` has no nonzero solution when `λ ≠ 0` is not
         an eigenvalue of `L'` and `L'` shares no eigenvector with `bar{Δ}`.
      2. Eq. `ck.tex:1224` and Eq. `ck.tex:1228` omit the `∑_i` cross-coupling sum (factoring out
         `α_m`) and carry a spurious `ν_m` factor on the right-hand side (`λ α_m ν_m` vs `λ α_m`).
    - *Counterexamples & repair*: [`case_iv_connected_counterexample`](Papers/arxiv_2301_08369/Errata.lean#L458) constructs
      connected `G = K₄` and `G' = P₄` at `λ = 4` satisfying all hypotheses of Case (iv) (in fact,
      every common eigenvector of `L'` and `bar{Δ}` is constant) yet admitting a connected solution
      `X' = (5, -3, -3, 1)` on `G''`; [`case_iv_printed_projection_eqs_false`](Papers/arxiv_2301_08369/Errata.lean#L630)
      refutes both printed projection equations for every orthonormal eigenbasis pair `(V_eig, W_eig)`
      on the same graph, repaired by `case_iv_orthogonal_projection` in `LambdaSubgraphs.lean`.

11. **Concrete matrices & dimensions in Section 6.3 (`ck.tex:1250-1254, 1289-1293, 1340-1344`)**
    - *Discrepancies*:
      1. Fig. 13 left (`ck.tex:1250-1254`) prints two wrong rows in `L`: row 2 `(0, 1, 1)` instead
         of `(-1, 2, -1)` and row 3 `(-1, -1, 2)` instead of `(0, -1, 1)` (asymmetric and failing
         `L *ᵥ 1 = 0`).
      2. Fig. 13 right (`ck.tex:1289-1293`, `p = p' = 3`) prints `b` as a `3 × 4` matrix
         `[[1,0,0,0],[0,1,0,0],[0,0,1,0]]` (`p × n'`) instead of the `3 × 3` identity `I₃`
         (`p × p'`), making `-bᵀ a⁻¹ b + c` dimension-mismatched (`4 × 4` vs `3 × 3`).
      3. Fig. 14 (`ck.tex:1340-1344`) prints `bar{Δ}` as a `3 × 3` matrix while `L'` is `4 × 4`
         (omitting the fourth zero row and column needed to form `bar{Δ} + L'`).
    - *Verification*: [`sec63_concrete_matrix_errata`](Papers/arxiv_2301_08369/Errata.lean#L751), `fig13LeftG_lapMatrix_eq`,
      `fig13Right_example`, and `fig14_example` in `LambdaSubgraphs.lean`.

### Sections 6.5–6.11 & Appendices A–B

12. **Small-graph generation & minimal generator counts (`ck.tex:1428-1595`)**
    - *Discrepancies*:
      1. Section 6.5 (`ck.tex:1428-1430`) states `2s` graphs stem from `5.5` and `5.1`, whereas `5.5`
         has `C₄` (`5.7`) as a proper subgraph, `5.5` has no subgraph copy in `6.104` (only `5.7` does),
         and `5.1` (`K₂`) is not `2`-soft.
      2. Section 6.6 (`ck.tex:1468`) lists `5.3` (`P₃`) as a `3s` generator; Section 6.9 (`ck.tex:1511-1512`)
         lists `6.2` as a `6s` generator (`6.9 ⊑ 6.2`).
      3. Section 6.11 (`ck.tex:1580-1587`) states that minimal `2`-soft graphs are unique (whereas `C₈`
         is minimal `2`-soft and non-isomorphic to `C₄`), counts distinct minimal `λ`-soft graphs up to
         `6` vertices as `(1, 1, 2, 2, 4, -)` instead of `(1, 1, 3, 3, 3, 3)`, and describes three
         distinct minimal `5`-soft constructions that all yield `5.15 = K_{3,1,1}`. Systematic `(λ + 1)`
         rules (`ck.tex:1590-1595`) preserve softness without preserving minimality (e.g., `5.11` at
         `λ = 5`).
    - *Formalization*: [`sec65_to_sec611_errata_summary`](Papers/arxiv_2301_08369/Errata.lean#L796) plus `LandscapeConnections.lean`
      and `MinimalClassification.lean`.

13. **Section 6.10 & `Table tab7aa` (`ck.tex:1538-1543, 1564`)**
    - *Discrepancies*: `tab7aa` swaps `λ₄` and `λ₅` on `5.21` (actually `λ₃ = (7 - √5)/2` and `λ₅ =
      (7 + √5)/2`), copy-pastes `5.21`'s eigenvectors (vanishing at index `3`) onto `5.30 = P₅` (whose
      `(3 ± √5)/2` eigenvectors vanish strictly at index `2` and never at `3`, with `(3 - √5)/2 = λ₂`),
      and `ck.tex:1564` describes `5.21` as inserting a soft node on `P₅` instead of adding the
      alternate matching `{(0, 4), (1, 3)}`.
    - *Counterexample & repair*: [`tab7aa_graph5_30_and_5_21_errata`](Papers/arxiv_2301_08369/Errata.lean#L838) and
      `graph5_30_soft_spectrum` / `graph5_21_soft_spectrum` in `LandscapeCatalog.lean`.

14. **Appendix A & B catalog, vector, omitted-pair, and `links`-column discrepancies (`ck.tex:1728-2322`)**
    - *Discrepancies*:
      1. Appendix A repeats `6.86 = 6.87`, lists `6.87B ≃g 6.91`, and misprints `6.104` as `103` at
         `ck.tex:1885` (`6.103 ≄g 6.104`).
      2. Appendix B lists `6.74` in `tab3b` (`6.74` lacks eigenvalue `2`), lists `6.92` in `tab3b`
         (`6.92` affords `2` without a soft node), flips one sign in `5.13@3` (`ck.tex:2069`), `6.49@4`
         (`ck.tex:2197`), and `6.9@6` (`ck.tex:2322`), omits commas in `5.15@2` (`ck.tex:1993`) and
         `6.61@4` (`ck.tex:2203`), cites non-`3`-soft `5.3` / non-subgraph `5.2` in `tab5`, and omits
         `14` soft `(graph, λ)` pairs (`5.4@4`, `6.102@1`, `6.112@1`, `6.87B@2`, `6.45@3`, `6.50@3`,
         `6.65@3`, `6.87B@3`, `6.2@4`, `6.4@4`, `6.7@4`, `6.8@4`, `6.54@4`, `6.21@6`).
      3. `15` graphs across `16` Appendix B entries have misprinted `links` column counts (`6.53` in
         `tab3a`: `9` vs `8`; `5.11` & `5.13` in `tab5`: `7, 6` vs `9, 8`; `5.18` & `5.19` in `tab6b`:
         `7, 7` vs `6, 6`; `6.9, 6.13, 6.14, 6.16, 6.18, 6.31` in `tab6a`: `10, 10, 10, 10, 10, 9`
         vs `12, 11, 11, 11, 11, 10`; `6.1..6.4, 6.9` in `tab8a`: `13, 13, 12, 12, 11` vs
         `15, 14, 13, 13, 12`).
    - *Formalization*: [`appendixA_and_B_errata_summary`](Papers/arxiv_2301_08369/Errata.lean#L895) and
      [`appendixB_links_column_repairs`](Papers/arxiv_2301_08369/Errata.lean#L968).
