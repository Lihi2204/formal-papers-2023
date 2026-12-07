# On the Spectrum of the Hodge Laplacian on Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the spectrum of the Hodge Laplacian on sequences* by Hannah Santa Cruz
Baur and Vladimir Itskov (`arXiv:2310.10969`).

## Formalization Notes

The following mathematical discrepancies were identified in the compiled source
`main.tex` of Hannah Santa Cruz Baur and Vladimir Itskov,
*On the spectrum of the Hodge Laplacian on sequences* (`arXiv:2310.10969`). Each entry is backed by
a machine-checked counterexample and a sharp amended theorem in the Lean 4 formalization.

### 1. Upper index bound in Proposition `prop:Laplacian`

- **Source location**: Section 4.1, Proposition `prop:Laplacian` (`main.tex`, line 726).
- **Note**: The second sum in the displayed statement of Proposition `prop:Laplacian` runs
  over $j = 0, \dots, i$ (i.e., $j \le i$). Because the diagonal $j = i$ contribution is already
  extracted into the third sum over $\sigma^{\times_i +_i : a}$, including $j = i$ in the second
  sum double-counts the diagonal swap terms. Notably, the proof of Proposition `prop:Laplacian` in
  `main.tex` (lines 745 and 772) correctly derives the strict bound $j = 0, \dots, i - 1$ ($j < i$).
- **Counterexample**: `Papers.arxiv_2310_10969.erratum_propLaplacian_counterexample` (in
  `Papers/arxiv_2310_10969/SequenceLaplacian.lean`) constructs an explicit strictly positive,
  length-normalized weight function `erratumWeight` on the full sequence complex over `Fin 2` (with
  `sum_erratumWeight_eq_one` verifying $\sum_{\sigma \in X_n} w(\sigma) = 1$ for every $n \ge -1$)
  and proves that at degree $n = 0$ and basis cochain $e_{(0)}$, the printed formula with $j \le i$
  is strictly unequal to $L_0(e_{(0)})$.
- **Formalization**: Replace the upper limit of the second sum with $j < i$ ($j = 0, \dots, i - 1$).
  Proved in `Papers.arxiv_2310_10969.hodgeLaplacian_fullSeq_basisVec`.

### 2. Vertex-weight range $(0, 1)^m$ vs. $(0, \infty)^m$ in Observation `obs:norm dist` and Theorem `prop:IndSimpLap`

- **Source location**: Section 2.3, Definition `def:ind model` (`main.tex`, lines 358–367) and
  Observation `obs:norm dist` (`main.tex`, lines 371–382); Section 3 & Section 5.2, Theorem
  `prop:IndSimpLap` (`main.tex`, lines 547–561 and 2468–2482).
- **Note**:
  1. Definition `def:ind model` restricts the vertex-weight vector $(w_1, \dots, w_m)$ of a
     simplicial independent vertices model to the open unit cube $(0, 1)^m$, and Observation
     `obs:norm dist` asserts that for any $(p_1, \dots, p_m) \in (0, 1)^m$, the empty-set-normalized
     distribution $p_\varnothing(\xi) = \prod_{i \in \xi} p_i (1 - p_i)^{-1}$ has vertex-weight
     vector $(p_1 (1 - p_1)^{-1}, \dots, p_m (1 - p_m)^{-1}) \in (0, 1)^m$. Whenever $p_i \ge 1/2$,
     however, $p_i (1 - p_i)^{-1} \ge 1 \notin (0, 1)$.
  2. In Theorem `prop:IndSimpLap`, the ambient weight function is allowed to take arbitrary strictly
     positive values $w : 2^{[m]} \to \mathbb{R}_{>0}$ with $w(\varnothing) = 1$. Consequently, if
     condition (i) uses the strict $(0, 1)^m$ restriction of Definition `def:ind model`, the
     implication (ii) $\Rightarrow$ (i) fails whenever any singleton weight $w(\{i\}) \ge 1$.
- **Counterexamples**:
  - `Papers.arxiv_2310_10969.erratum_obsNormDist_counterexample` (in
    `Papers/arxiv_2310_10969/SimplicialComplex.lean`) exhibits $p = (2/3, 1/3) \in (0, 1)^2$ for
    which $p_1 / (1 - p_1) = 2 \notin (0, 1)$, giving a counterexample to `IsStrictUnitSimplicialIndModel` for
    `normSimplicialDist p`.
  - `Papers.arxiv_2310_10969.erratum_propIndSimpLap_unit_counterexample` (in
    `Papers/arxiv_2310_10969/SimplicialLaplacian.lean`) exhibits $w(\xi) = 2^{|\xi|}$ on $2^{[2]}$,
    which satisfies $w(\varnothing) = 1$ and $L_n = 4 I_{C^n}$ for all $n \ge -1$, yet fails
    `IsStrictUnitSimplicialIndModel`.
- **Formalization**: Define the simplicial independent vertices model (`IsSimplicialIndModel`) with
  strictly positive vertex weights $(w_1, \dots, w_m) \in (0, \infty)^m$. With this domain,
  `isSimplicialIndModel_normSimplicialDist`, `isSimplicialIndModel_iff_hodgeLaplacian_smul_id`,
  `hodgeLaplacian_eq_sum_vertex_weights_smul_id`, and `cor_simplicial_dist` all hold unconditionally
  for all $(p_1, \dots, p_m) \in (0, 1)^m$ and all positive weights $w : 2^{[m]} \to \mathbb{R}_{>0}$
  with $w(\varnothing) = 1$.

### 3. Degree range for scalar uniqueness in Theorem `prop:IndSimpLap`

- **Source location**: Section 3 & Section 5.2, Theorem `prop:IndSimpLap` (`main.tex`, lines
  558–560 and 2479–2481).
- **Note**: The "Moreover" clause of Theorem `prop:IndSimpLap` states that if
  $L_n = \alpha_n I_{C^n}$ for all $n \ge -1$, then $\alpha_n$ is constant with respect to $n$ and
  equals $\sum_{i=1}^m w_i$. However, for $n \ge m$, the full simplex $2^{[m]}$ has no
  $n$-dimensional faces (since every subset has cardinality at most $m$, hence dimension at most
  $m - 1$), so $C^n(2^{[m]}) = \{0\}$ and $L_n = \alpha_n I_{C^n}$ holds vacuously for every
  $\alpha_n \in \mathbb{R}$.
- **Counterexample**: `Papers.arxiv_2310_10969.erratum_propIndSimpLap_high_deg_counterexample`
  (in `Papers/arxiv_2310_10969/SimplicialLaplacian.lean`) exhibits $w(\xi) = (1/2)^{|\xi|}$ on
  $2^{[2]}$, which is even a strict $(0, 1)^2$ independent vertices model with $w(\varnothing) = 1$,
  such that $L_2 = 0 \cdot I_{C^2}$ while $\sum_{i=1}^2 w_i = 1 \ne 0$.
- **Formalization**: For an independent vertices model $(2^{[m]}, w)$, the identity
  $L_n = (\sum_{i=1}^m w_i) I_{C^n}$ holds for all $n \ge -1$
  (`hodgeLaplacian_eq_sum_vertex_weights_smul_id`), and uniqueness
  $\alpha_n = \sum_{i=1}^m w_i$ holds for every degree $-1 \le n \le m - 1$ where $C^n(2^{[m]})$ is
  nontrivial (`hodgeLaplacian_smul_id_eq_sum_vertex_weights`).

## Source & Attribution

- **Title**: *On the spectrum of the Hodge Laplacian on sequences*
- **Author(s)**: Hannah Santa Cruz Baur, Vladimir Itskov
- **Copyright**: Copyright © 2023 Hannah Santa Cruz Baur, Vladimir Itskov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.10969 (`arXiv:2310.10969v1`); arXiv math.AT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All definitions, observations, lemmas, propositions, theorems, corollaries, and examples compiled
from `main.tex` (`arXiv:2310.10969`, single compiled LaTeX source)
are formalized inside `namespace Papers.arxiv_2310_10969` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Where a compiled source statement required repair due to a mathematical discrepancy in the preprint
(the `j ≤ i` vs. `j < i` index bound in Proposition `prop:Laplacian`, the `(0, 1)^m` vs. `(0, ∞)^m`
vertex-weight domain in Observation `obs:norm dist` and Theorem `prop:IndSimpLap`, and the
`-1 ≤ n ≤ m - 1` scalar-uniqueness range in Theorem `prop:IndSimpLap`), the formalization proves
both the sharp amended statement and a compiling counterexample to the printed statement; see
`## Formalization Notes`.

The four inline TikZ figures in Section 4.2 are schematic illustrations of the algebraic eigenbasis
action already captured by `eigBasisVec`, `hodgeLaplacian_indSeq_apply_sum_all`, and
`hodgeLaplacian_indSeq_eigBasisVec`.

## Module Map

| Module | Paper sections & results |
| --- | --- |
| `Papers.arxiv_2310_10969.Defs` | Sections 2.1, 2.4, 2.5 (`def:ACC`, `def::Laplacian`): abstract cell complexes, arbitrary degree-orthogonal inner products (`GradedInnerProduct`, `CochainSpace`, `gradedHodgeLaplacian`), diagonal positive cell weights (`PositiveCellWeight`, `WeightedCochain`), coboundary operators, cohomology, `upLaplacian`, `downLaplacian`, `hodgeLaplacian` (built on `ContinuousLinearMap.hodgeLaplacian`), and positive spectra `posSpectrum`. |
| `Papers.arxiv_2310_10969.HodgeTheory` | Section 2.5 (`lemma:Laplacians`, `thm:Erckmann`, `thm:Hodge`, `cor:hodge`): positivity and self-adjointness of `L_n`, `L_n^up`, `L_n^down`, Eckmann isomorphism `H^n(X) ≃ₗ[ℝ] ker L_n`, orthogonal Hodge decomposition `C^n(X) = ker L_n ⊕ B^+ ⊕ B^-`, and spectral decomposition `Spec_*(L_n) = Spec_*(L_n^up) + Spec_*(L_n^down)` and `Spec_*(L_n^up) = Spec_*(L_{n+1}^down)` for arbitrary degree-orthogonal inner products `GradedInnerProduct`, plus diagonal-weight specializations and global weight-scaling invariance. |
| `Papers.arxiv_2310_10969.SequenceComplex` | Sections 2.1–2.3, 4.1 (`ex:seqcpx`, `eq:wpsigma`, `weightsum`, `def:ind seq`, `defs`, `compositions`): sequence complexes, full sequence complexes `fullSeqCellComplex`, conditional-length weights `condLengthWeight`, independent vertices sequence weights `PositiveSeqWeight`/`IndSeqWeight`, and the `glue`, `remove`, `swap`, and `Swapped` operations with composition laws. |
| `Papers.arxiv_2310_10969.SequenceLaplacian` | Sections 4.1–4.2 (Observation, `prop:Laplacian`, `cor:IndLaplacian`, `eigvec`): explicit coboundary and adjoint formulas on full sequence complexes, general weighted sequence Hodge Laplacian (repaired `j < i` bound + `erratum_propLaplacian_counterexample`), and independent vertices Laplacian formulas on basis cochains and arbitrary cochains. |
| `Papers.arxiv_2310_10969.SequenceSpectrum` | Sections 3 & 4.2 (`def:eig basis`, Basis Lemma, full & abridged `bigThm`, Example, Corollary): shifted cochain tensor product `cochainTensor`, eigenbasis `{f^{a,w}(η)}` (`eigBasis`), eigenvector theorem `hodgeLaplacian_indSeq_eigBasisVec`, full eigenspace and spectrum formulas (`eigenspace_hodgeLaplacian_indSeq`, `finrank_eigenspace_hodgeLaplacian_indSeq`, `posSpectrum_hodgeLaplacian_indSeq`, `mem_posSpectrum_hodgeLaplacian_indSeq_iff`), explicit `λ = 1` and `λ = 2` eigenspaces, trivial cohomology `subsingleton_cohomology_fullSeq`, and concrete non-vacuity verification on `Fin 3`. |
| `Papers.arxiv_2310_10969.SimplicialComplex` | Sections 2.1–2.3, 5.1 (`ex:simplicial`, `obs:moment`, `def:ind model`, `obs:norm dist`, `prop:simpLapl`, `lemma:scaling`): augmented abstract simplicial complexes on `PreAbstractSimplicialComplex`, full simplex cell complex, moment map, independent simplicial distributions, empty-set normalization (`normSimplicialDist_eq_prod`, `isSimplicialIndModel_normSimplicialDist`, `erratum_obsNormDist_counterexample`), explicit full-simplex Hodge Laplacian formula, and scaling invariance. |
| `Papers.arxiv_2310_10969.SimplicialLaplacian` | Sections 3, 5.1–5.2 (matrix/graph Laplacian, `prop:IndSimpLap`, `cor:simplicial`): matrix identities `W_n⁻¹ D_nᵀ W_{n+1} D_n` and `D_{n-1} W_{n-1}⁻¹ D_{n-1}ᵀ W_n`, weighted graph combinatorial Laplacian identification on `SimpleGraph`, main simplicial independent vertices equivalence `isSimplicialIndModel_iff_hodgeLaplacian_smul_id` with scalar uniqueness `hodgeLaplacian_smul_id_eq_sum_vertex_weights` (plus `erratum_propIndSimpLap_unit_counterexample` and `erratum_propIndSimpLap_high_deg_counterexample`), and `cor_simplicial_momentMap` / `cor_simplicial_dist`. |
| `Papers.arxiv_2310_10969` | Root export module re-exporting all submodules above. |
