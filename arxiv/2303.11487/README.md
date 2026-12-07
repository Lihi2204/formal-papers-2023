# On the Properties of the Mean Orbital Pseudo-Metric

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the properties of the mean orbital pseudo-metric* by Fangzhou Cai,
Dominik Kwietniak, Jian Li, and Habibeh Pourmand (`arXiv:2303.11487v1`).

## Formalization Notes

The notes below record verified mathematical discrepancies in the compiled source
`main.tex` (`arXiv:2303.11487v1`, *On the properties of the mean
orbital pseudo-metric* by Fangzhou Cai, Dominik Kwietniak, Jian Li, and Habibeh Pourmand).

### 1. Finite-Horizon $\bar{E}_n$ Is a Pseudometric, Not a Metric (Section 3)

- **Location**: `main.tex`, Section 3, line 293 (immediately after
  the definition of $\bar{E}_n$ on lines 288–292).
- **Source statement**: The text states that "for each $n \in \mathbb{N}$ the function $\bar{E}_n$
  is a continuous metric on $X$."
- **Note**: For $n \ge 2$, $\bar{E}_n$ need not separate distinct points of $X$, because
  permuting orbit segments allows two distinct points with the same $n$-element orbit multiset to
  have distance $0$. Hence $\bar{E}_n$ is in general only a continuous pseudometric on $X$ (it is
  a metric for $n = 1$, where $\bar{E}_1(x, y) = d(x, y)$).
- **Formal counterexample**: `Papers.arxiv_2303_11487.meanOrbitalDistN_bool_not_two_eq_zero` in
  `Papers/arxiv_2303_11487/Defs.lean` takes the compact metric dynamical system `(Bool, Bool.not)`
  with the discrete metric and proves `meanOrbitalDistN Bool.not 2 false true = 0` while
  `false ≠ true`.
- **Repair formalized**: `Papers/arxiv_2303_11487/Defs.lean` proves all continuous pseudometric
  properties of `meanOrbitalDistN` (`meanOrbitalDistN_nonneg`, `meanOrbitalDistN_self`,
  `meanOrbitalDistN_comm`, `meanOrbitalDistN_triangle`, `continuous_meanOrbitalDistN`) and the
  metric identity `meanOrbitalDistN_one`. No downstream results in Sections 3–4 rely on
  point-separation of $\bar{E}_n$.

### 2. Unnormalized Display of the Weyl Pseudometric $D_W$ (Section 1)

- **Location**: `main.tex`, Section 1 (Introduction), lines 150–151.
- **Source statement**: The introduction displays the Weyl pseudometric as
  $$D_W(x, y) = \limsup_{n - m \to \infty} \frac{1}{n} \sum_{k=m}^{n} d(T^k(x), T^k(y)),$$
  dividing by $n$ and summing up to $k = n$ instead of dividing by the block length $n - m$ and
  summing over $m \le k < n$.
- **Note**: Because the denominator is $n$ rather than $n - m$, arbitrarily long blocks of
  disagreement occurring at sparse positions $m \gg n - m$ are damped to $0$, whereas the true
  Weyl pseudometric used in Section 4 (`\label{thm:mean-eq}`, line 829:
  $\limsup_{n - m \to \infty} \frac{1}{n - m} \sum_{k=m}^{n-1} d(T^k(x), T^k(y))$) detects them
  with value $1$.
- **Formal counterexample**: `Papers.arxiv_2303_11487.section1WeylDisplay_lt_weylDist_witness`
  in `Papers/arxiv_2303_11487/ShiftExample.lean` constructs sequences `x, y : ℕ → Bool` under
  `fullShiftMap` (with `y` taking value `true` on blocks $[4^r, 4^r + 2^r)$ for $r \ge 1$ and `x`
  identically `false`) and proves that `weylDist fullShiftMap x y = 1` whereas the literal
  Section 1 display evaluates to `0`.
- **Repair formalized**: `Papers.arxiv_2303_11487.weylDist` in
  `Papers/arxiv_2303_11487/Defs.lean` uses the standard block-normalized formula matching
  Theorem 4.8, characterized by `weylDist_lt_iff` and used throughout
  `Papers/arxiv_2303_11487/MeanEquicontinuity.lean`.

## Source & Attribution

- **Title**: *On the properties of the mean orbital pseudo-metric*
- **Author(s)**: Fangzhou Cai, Dominik Kwietniak, Jian Li, Habibeh Pourmand
- **Copyright**: Copyright © 2022 Fangzhou Cai, Dominik Kwietniak, Jian Li, Habibeh Pourmand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.11487 (`arXiv:2303.11487v1`); DOI: https://doi.org/10.1016/j.jde.2022.02.019; Journal of Differential Equations
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, theorems, corollaries, examples, and substantive
remarks from Sections 1–4 of `main.tex` (`arXiv:2303.11487v1`) are
formalized inside `namespace Papers.arxiv_2303_11487` and proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open
conjectures. Remark 4.13 (noting that the approach generalizes to actions of countable Abelian
groups) is a commentary remark without a formal statement in the paper and is not separately
generalized.

Two minor inaccuracies in the source preprint (the claim in Section 3 that $\bar{E}_n$ is a metric
rather than a pseudometric for $n \ge 2$, and the unnormalized display of $D_W$ in Section 1) are
documented with compiling Lean counterexamples and adjusted formulations in
`## Formalization Notes`.

## Module Map

| Module | Contents | Paper correspondence (`arXiv:2303.11487v1`) |
| --- | --- | --- |
| `Papers.arxiv_2303_11487` | Umbrella re-export of all paper modules | Sections 1–4 |
| `Papers.arxiv_2303_11487.WassersteinBridge` | Real $1$-Wasserstein metric $W_1$, Birkhoff–von Neumann permutation-matching identity for empirical occupation measures, weak* compatibility and uniform equivalence with the Lévy–Prokhorov metric | Section 3 |
| `Papers.arxiv_2303_11487.Defs` | $\bar{E}_n$, $\bar{E}$, distribution measures $\hat{\omega}_T(x)$ and compact hyperspace carrier, $D_W$, equicontinuity predicates, Banach ergodic averages, $\bar{E}_2$ pseudometric witness | Sections 1–4 (`\label{eq:mean-metric}`, Section 4 definitions) |
| `Papers.arxiv_2303_11487.DensityEquivalence` | Permutation-mismatch density $\widetilde{E}$, finite-horizon and asymptotic sandwich bounds, uniform equivalence of $\bar{E}$ and $\widetilde{E}$, metric independence on compact metrizable spaces | Section 3 (Lemma 3.1 `\label{lemma:1}`, Remark 3.2) |
| `Papers.arxiv_2303_11487.DistributionContinuity` | $\bar{E}_n = W_1$, uniform equivalence of $\bar{E}_n$ and $\rho$, eventual closeness, uniform Hausdorff continuity of $\hat{\omega}_T$, generic-point inverse continuity, unique ergodicity criterion, $W_1$ convergence of generic points | Section 3 (Lemma 3.3, Cor 3.4, Lemma 3.5, Thm 3.6, Cors 3.7–3.10, Cor 3.12) |
| `Papers.arxiv_2303_11487.ShiftBlockConstruction` | One-sided binary full shift, symbol-count lower bound on $\bar{E}_n$, alternating-block sequences $x, y$ with $\bar{E}(x, y) = 1$, inclusion $\hat{\omega}_S(x) \subseteq K$ | Subsection 3.1 |
| `Papers.arxiv_2303_11487.ShiftExample` | Exact equalities $\hat{\omega}_S(x) = \hat{\omega}_S(y) = K$ with concrete block lengths $a_n = 2^{n^2}$ and $\bar{E}(x, y) = 1$, plus Section 1 $D_W$ display witness | Subsection 3.1, Section 1 vs. Section 4 |
| `Papers.arxiv_2303_11487.OrbitClosureEquicontinuity` | Orbit-closure unique ergodicity under continuous $\hat{\omega}_T$, unique ergodicity from $\bar{E}$-continuity and a dense orbit, singleton Hausdorff identity, six-way measure/equicontinuity loop | Section 4 (Lemma 4.1, Lemma 4.2, Remark 4.3, Theorem 4.4 items (1)–(6)) |
| `Papers.arxiv_2303_11487.ErgodicAverages` | Weak* continuity of integration, uniform equicontinuity and uniform convergence of Birkhoff averages, Banach ergodic averages, reconstruction of continuous generic measures | Section 4 (Theorem 4.4 items (6)–(9) and integral formula) |
| `Papers.arxiv_2303_11487.MeanEquicontinuity` | Full nine-way Theorem 4.4 with integral limit formula and closedness of ergodic measures, isometries and compact group rotations, four-way mean/Weyl equicontinuity Theorem 4.8, $\{\bar{E}_n\}$-equicontinuity Theorem 4.12, intended-domain witnesses | Section 4 (Theorem 4.4, Remark 4.7, Theorem 4.8, Theorem 4.12) |

## Key Formalized Results

- **Lemma 3.1 & Remark 3.2**: `meanOrbitalDist_uniformEquiv_meanOrbitalDensityDist` and
  `meanOrbitalDist_uniformEquiv_of_compatible_metric`
- **Lemma 3.3 & Corollary 3.4**: `meanOrbitalDistN_eq_wassersteinOneDist_occupationMeasure`,
  `exists_meanOrbitalDistN_lt_of_levyProkhorovDist_lt`, and
  `exists_levyProkhorovDist_lt_of_meanOrbitalDistN_lt`
- **Lemma 3.5 & Theorem 3.6**: `exists_eventually_levyProkhorovDist_occ_lt_of_meanOrbitalDist_lt`
  and `uniformContinuous_distributionMeasuresCompacts_meanOrbitalDist`
- **Corollaries 3.7–3.10 & 3.12**: `distributionMeasures_eq_of_meanOrbitalDist_eq_zero`,
  `exists_dist_lt_imp_meanOrbitalDist_le_of_isGenericPoint`,
  `distributionMeasures_eq_iff_meanOrbitalDist_eq_zero_of_isGenericPoint`,
  `isUniquelyErgodic_iff_forall_meanOrbitalDist_eq_zero`,
  `tendsto_meanOrbitalDistN_wassersteinOneDist_of_isGenericPoint`, and
  `tendsto_meanOrbitalDist_zero_iff_tendsto_wassersteinOneDist`
- **Subsection 3.1 Example**: `exists_fullShift_distributionMeasures_eq_not_meanOrbitalDist_zero`
- **Lemmas 4.1–4.2 & Remark 4.3**:
  `isUniquelyErgodic_orbitClosureRestrict_of_continuous_distributionMeasuresCompacts`,
  `isUniquelyErgodic_of_isMeanOrbitalContinuous_of_dense_orbit`, and
  `continuous_iff_continuous_distributionMeasuresCompacts_of_isGenericPoint`
- **Theorem 4.4**: `meanOrbitalContinuous_tfae` and
  `birkhoffAverage_limit_eq_integral_of_isMeanOrbitalContinuous`
- **Remark 4.7**: `Isometry.isMeanOrbitalContinuous`, `Isometry.isMinimalSubset_orbitClosure`,
  `Isometry.isUniquelyErgodic_iff_exists_dense_orbit`,
  `Isometry.forall_ergodic_isGenericPoint_orbitClosure_uniquelyErgodic_minimal`, and
  `TopologicalGroup.leftRotation_isMeanOrbitalContinuous_and_isUniquelyErgodic_iff_dense_orbit`
- **Theorem 4.8**: `meanEquicontinuous_tfae`
- **Theorem 4.12**: `isMeanOrbitalContinuous_iff_isMeanOrbitalNEquicontinuous`
- **Intended-domain witnesses**: `irrational_circleRot_witness`,
  `id_unitAddCircle_meanEquicontinuous_not_isUniquelyErgodic`, and
  `not_isMeanOrbitalContinuous_fullShiftMap`
