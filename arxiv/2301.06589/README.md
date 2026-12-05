# Plastic Pairs of Metric Spaces (`arXiv:2301.06589v1`)

Lean 4 formalization of **Plastic pairs of metric spaces** by V. Kadets and O. Zavarzina (`arXiv:2301.06589v1`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing V. Kadets and O. Zavarzina, *Plastic pairs of metric spaces* (`arXiv:2301.06589v1`, `main.tex`).

### 1. Small-Cardinality Boundary $N \ge 3$ in Theorem 2.7

- **Source location**: `main.tex`, Subsection 2.2, display definition of $M(N)$ (lines 243–250), Theorem 2.6 (`\label{theor2}`, lines 276–278), and Theorem 2.7 (`\label{theo-fin-sharp}`, lines 300–366) in `arXiv:2301.06589v1`.
- **Informal statement**: For $N \in \mathbb{N}$, $M(N)$ is defined as $k(k+1)$ for $N = 2k+1$ ($k \ge 2$), $(2k-1)(2k+1)$ for $N = 4k$ ($k \ge 2$), $(2k-1)(2k+3)$ for $N = 4k+2$ ($k \ge 2$), and $N$ otherwise ($N \in \{1, 2, 3, 4, 6\}$). Theorem 2.6 proves $\delta_{X, X}(\varepsilon) \ge \frac{\varepsilon}{M(N) - 1}$ for every metric space $X$ with $|X| \le N$ and $\varepsilon > 0$ (well-defined with positive denominator $M(N) - 1 \ge 1$ whenever $N \ge 2$). Theorem 2.7 states unconditionally that the estimate from Theorem 2.6 cannot be improved.
- **Note**: In the proof of Theorem 2.7, Case 1 (`N ≠ 3, 4, 6`, line 305) uses the decompositions $N = 2k+1, 4k, 4k+2$ for $k \ge 2$ ($N = 5$ and $N \ge 7$) and Case 2 (line 347) treats $N \in \{3, 4, 6\}$, leaving out $N = 2$ (as well as $N = 1$, where $M(1) - 1 = 0$). At $N = 2$, the formula $\frac{\varepsilon}{M(2) - 1} = \frac{\varepsilon}{2 - 1} = \varepsilon$ is finite, yet every bijection $f \colon X \to X$ on any metric space $X$ with $|X| \le 2$ either is the identity or swaps the two points of $X$ and is therefore an isometry by symmetry of the metric. Consequently, no self-bijection on a space with $|X| \le 2$ ever increases any pairwise distance, so every $\delta \ge 0$ (for example $\delta = 2\varepsilon > \varepsilon = \frac{\varepsilon}{M(2) - 1}$) is vacuously an admissible $\varepsilon$-plasticity defect and $\delta_{X, X}(\varepsilon) = \infty$.
- **Resolution & Lean verification**:
  - For all $N \ge 3$ and $\varepsilon > 0$, sharpness holds in full (`Papers.arxiv_2301_06589.exists_sharpFiniteMetricSpace`, `Papers.arxiv_2301_06589.exists_card_eq_plasticityModulus_lt`, and `Papers.arxiv_2301_06589.iInf_plasticityModulus_fin_eq` in `Papers/arxiv_2301_06589/FiniteSharpness.lean`).
  - For $N = 2$ and every $\varepsilon > 0$, `Papers.arxiv_2301_06589.isAdmissiblePlasticityDefect_two_mul_of_card_le_two` and `Papers.arxiv_2301_06589.iInf_plasticityModulus_fin_two_eq_top` in `Papers/arxiv_2301_06589/FiniteSharpness.lean` verify on genuine finite metric spaces that $2\varepsilon > \frac{\varepsilon}{M(2) - 1}$ is admissible for every metric space of cardinality at most $2$ and that the infimum over $2$-point metric spaces equals $\top$.

## Source & Attribution

- **Title**: *Plastic pairs of metric spaces*
- **Author(s)**: V. Kadets, O. Zavarzina
- **Copyright**: Copyright © 2024 V. Kadets, O. Zavarzina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.06589 (`arXiv:2301.06589v1`, formalized version `arXiv:2301.06589v1`); DOI: https://doi.org/10.1016/j.jmaa.2023.127435; Journal of Mathematical Analysis and Applications (Rank #118)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, proposition, theorem, corollary, claim, remark proof, and example in `arXiv:2301.06589v1` is formalized inside `namespace Papers.arxiv_2301_06589` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture hypotheses. Problems 2.4, 2.8, and 3.9 in the source text are open research questions posed by the authors rather than asserted results; the accompanying remark after Problem 2.4 is proved in full.

General reusable definitions and properties of noncontractive mappings, metric expansions, qualitative expand-contract and strong plasticity, `[0, ∞]`-valued plasticity moduli (`Metric.plasticityModulus`, `Metric.strongPlasticityModulus`), uniform plasticity, finite-space strong plasticity, and expand-contract plasticity of closed balls in real inner product spaces reside in `PaperLib.Topology.MetricSpace.Plasticity`. Non-strict `ε`-separation reuses `Metric.IsSeparatedBy` from `PaperLib.Topology.MetricSpace.SeparatedSet`.

See `## Formalization Notes` for a formalization note on the small-cardinality boundary $N \ge 3$ in the finite sharpness statement.

## Module Structure & Source Correspondence

| Module | Source section / labels | Key formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv_2301_06589/HilbertBall.lean` | Section 1 | Equivalence bridges on `Metric.*`; nonlinear shift $x \mapsto (\sqrt{1 - \|x\|^2}, x_0, x_1, \dots)$ on the closed unit ball $B_{\ell_2}$ of `lp (fun _ : ℕ ↦ ℝ) 2` proving `hilbertUnitBall_ecPlastic_and_not_stronglyPlastic`. |
| `Papers/arxiv_2301_06589/FinitePairs.lean` | Section 2 & Subsection 2.1 (`\label{sec-finite}`, Remark after `\label{prob-fin-4}`) | Finite-cardinality plasticity dichotomies; pairwise distance sums $\sigma(A)$; quantitative bound $\delta_{X,Y}(\varepsilon) \ge \varepsilon / (\frac{N(N-1)}{2} - 1)$ for $N \ge 3$ (`ofReal_le_plasticityModulus_of_pairwiseDistSum_le`) and uniform EC-plasticity for all $N$ (`isUniformlyECPlasticPair_of_pairwiseDistSum_le`); proper measurements $\psi : \mathcal{M}_N \to [0, \infty)$ and transformed sums $\sigma_g$. |
| `Papers/arxiv_2301_06589/FiniteSharpness.lean` | Subsection 2.2 | Maximal two-orbit period $M(N)$ (`maxOrbitPeriod`) and LCM characterization (`maxOrbitPeriod_eq_max_lcm`); orbit-iteration bound $\delta_{X,X}(\varepsilon) \ge \varepsilon / (M(N) - 1)$ (`ofReal_div_maxOrbitPeriod_sub_one_le_plasticityModulus`); coprime two-cycle and single-cycle $N$-point sharpness constructions (`exists_sharpFiniteMetricSpace`, `iInf_plasticityModulus_fin_eq`) for $N \ge 3$. |
| `Papers/arxiv_2301_06589/InfiniteNonUniform.lean` | Subsection 2.3 (`\label{subsec-finite-applic}`, lines 368–394) | Countable disjoint-union metric space `NonUniformPlasticSpace` with vanishing self-plasticity modulus on $(0, 1)$ (`plasticityModulus_nonUniformPlasticSpace_eq_zero`) yet every noncontractive self-map a bijective isometry (`bijective_and_isometry_of_isNoncontractive_nonUniformPlasticSpace`, `exists_infinite_stronglyPlastic_not_uniformlyECPlastic`). |
| `Papers/arxiv_2301_06589/TotallyBounded.lean` | Subsections 3.1 & 3.2 (`\label{sec-pl-tboun-theo1}`, unlabelled theorem lines 478–507) | Open-ball $\varepsilon$-net functional $\alpha(X, \varepsilon)$ (`netDistInf`) and EC-plasticity of $(Y, X)$ (`isECPlasticPair_of_netDistInf_le`); $\varepsilon$-separated sum functional $s(X, \varepsilon)$ (`sepDistSup`), maximal separated cardinality $N(X, \varepsilon)$ (`maxSepCard`), quantitative contraction lemma (`exists_dist_le_sub_of_sepDistSup_ge`), and uniform strong plasticity of totally bounded pairs under $s(X, \delta) \ge s(Y, \delta)$ (`isUniformlyStronglyPlasticPair_of_sepDistSup_ge`). |
| `Papers/arxiv_2301_06589/CompactUpgrade.lean` | Subsection 3.3 | Totally bounded Euclidean subspaces $X = [0, 1] \cup \{3\}$ and $Y = [0, 1) \cup \{4\}$ that form a strongly plastic but not uniformly strongly plastic pair (`closedIntervalPoint_halfOpenIntervalPoint_stronglyPlastic_not_uniform`); compact ultrafilter upgrade proving `isUniformlyStronglyPlasticPair_of_compactSpace`. |
