# Plastic Pairs of Metric Spaces (`arXiv:2301.06589v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Plastic pairs of metric spaces** by V. Kadets and O. Zavarzina (`arXiv:2301.06589v1`).

## Formalization Notes

The notes below record statement clarifications and boundary repairs identified while formalizing V. Kadets and O. Zavarzina, *Plastic pairs of metric spaces* (`arXiv:2301.06589v1`, `main.tex`).

### 1. Small-Cardinality Boundary $N \ge 3$ in Theorem 2.7

- **Source location**: `main.tex`, Subsection 2.2, display definition of $M(N)$ (lines 243–250), Theorem 2.6 (lines 276–278), and Theorem 2.7 (lines 300–366) in `arXiv:2301.06589v1`.
- **Informal statement**: For $N \in \mathbb{N}$, $M(N)$ is defined as $k(k+1)$ for $N = 2k+1$ ($k \ge 2$), $(2k-1)(2k+1)$ for $N = 4k$ ($k \ge 2$), $(2k-1)(2k+3)$ for $N = 4k+2$ ($k \ge 2$), and $N$ otherwise ($N \in \{1, 2, 3, 4, 6\}$). Theorem 2.6 proves $\delta_{X, X}(\varepsilon) \ge \frac{\varepsilon}{M(N) - 1}$ for every metric space $X$ with $|X| \le N$ and $\varepsilon > 0$. Theorem 2.7 states unconditionally that the estimate from Theorem 2.6 cannot be improved.
- **Note**: In the proof of Theorem 2.7, Case 1 (`N ≠ 3, 4, 6`, line 305) uses the decompositions $N = 2k+1, 4k, 4k+2$ for $k \ge 2$ ($N = 5$ and $N \ge 7$) and Case 2 (line 347) treats $N \in \{3, 4, 6\}$, omitting $N = 2$ (as well as $N \le 1$, where $M(N) - 1 \le 0$). At $N = 2$, the formula $\frac{\varepsilon}{M(2) - 1} = \frac{\varepsilon}{2 - 1} = \varepsilon$ is finite, yet every bijection $f \colon X \to X$ on any metric space $X$ with $|X| \le 2$ either is the identity or swaps the two points of $X$ and is therefore an isometry by symmetry of the metric. Consequently, no self-bijection on a space with $|X| \le 2$ ever increases any pairwise distance, so every $\delta \ge 0$ (for example $\delta = 2\varepsilon > \varepsilon = \frac{\varepsilon}{M(2) - 1}$) is vacuously an admissible $\varepsilon$-plasticity defect and $\delta_{X, X}(\varepsilon) = \infty$.
- **Resolution & Lean verification**:
  - For all $N \ge 3$ and $\varepsilon > 0$, sharpness holds in full (`Papers.arxiv_2301_06589.exists_sharpFiniteMetricSpace`, `Papers.arxiv_2301_06589.exists_card_eq_plasticityModulus_lt`, and `Papers.arxiv_2301_06589.iInf_plasticityModulus_fin_eq` in `Papers/arxiv_2301_06589/FiniteSharpness.lean`).
  - For $N = 2$ and every $\varepsilon > 0$, `Papers.arxiv_2301_06589.isAdmissiblePlasticityDefect_two_mul_of_card_le_two` and `Papers.arxiv_2301_06589.iInf_plasticityModulus_fin_two_eq_top` verify on genuine finite metric spaces that $2\varepsilon > \frac{\varepsilon}{M(2) - 1}$ is admissible for every metric space of cardinality at most $2$ and that the infimum over $2$-point metric spaces equals $\top$ (and `iInf_plasticityModulus_fin_le_one_eq_top` covers $N \le 1$).

### 2. Denominator-Positivity Guards in Theorems 2.1 and 2.6 and Lemma 3.5

- **Theorem 2.1** (`main.tex`, lines 185–206): The explicit lower bound $\delta_{X,Y}(\varepsilon) \ge \varepsilon \left(\frac{N(N-1)}{2} - 1\right)^{-1}$ requires $N \ge 3$ for positivity of the denominator $\frac{N(N-1)}{2} - 1$ (`ofReal_le_plasticityModulus_of_pairwiseDistSum_le` in `FinitePairs.lean`). For $N \le 2$, `plasticityModulus_eq_top_of_pairwiseDistSum_le_of_card_le_two` establishes $\delta_{X,Y}(\varepsilon) = \top$, and `isUniformlyECPlasticPair_of_pairwiseDistSum_le` holds unconditionally for all $N \in \mathbb{N}$.
- **Theorem 2.6** (`main.tex`, lines 276–299): The explicit lower bound $\delta_{X,X}(\varepsilon) \ge \frac{\varepsilon}{M(N) - 1}$ requires $N \ge 2$ for positivity of $M(N) - 1$ (`ofReal_div_maxOrbitPeriod_sub_one_le_plasticityModulus` in `FiniteSharpness.lean`). For $N \le 1$, `plasticityModulus_self_eq_top_of_card_le_one` establishes $\delta_{X,X}(\varepsilon) = \top$, and `isUniformlyECPlasticSpace_of_card_le` holds unconditionally for all $N \in \mathbb{N}$.
- **Lemma 3.5 and Theorem 3.6** (`main.tex`, lines 527–603): The displayed upper bound $\delta < \frac{\varepsilon}{N_{\varepsilon/9}(N_{\varepsilon/9} - 1) - 6}$ requires $N_{\varepsilon/9} \ge 4$ so that $N_{\varepsilon/9}(N_{\varepsilon/9} - 1) - 6 > 0$ (at $N_{\varepsilon/9} = 3$ the denominator vanishes, and for $N_{\varepsilon/9} \le 2$ it is negative). In `TotallyBounded.lean`, `exists_dist_le_sub_of_sepDistSup_ge` gives the cleared-denominator form $\delta \cdot (N_{\varepsilon/9}(N_{\varepsilon/9} - 1) - 6) < \varepsilon$ for all $N_{\varepsilon/9} \in \mathbb{N}$, `exists_dist_le_sub_of_sepDistSup_ge_of_four_le_maxSepCard` gives the divided form under $4 \le N_{\varepsilon/9}$, and `isUniformlyStronglyPlasticPair_of_sepDistSup_ge` (Theorem 3.6) guards the denominator via $\max(N(N-1)-6, 1)$.

### 3. Unordered Pairwise Distance Sum $\sigma(A)$ in Eq. (2.1) and Section 3

- **Source location**: `main.tex`, Eq. (2.1) (line 182), the display defining $\sigma_g(A)$ (line 221), and proofs at lines 203, 415, 446, 473, 503–506, 515, 555–575.
- **Note**: Eq. (2.1) writes $\sigma(A) = \sum_{a, b \in A} d(a, b)$, which denotes the unordered pairwise distance sum $\frac{1}{2} \sum_{a \in A} \sum_{b \in A} d(a, b) = \sum_{\{a, b\} \subseteq A} d(a, b)$ ("sum of pairwise distances between the elements", `main.tex`, line 415), as shown by the $\frac{N(N-1)}{2} - 1$ term count in Theorem 2.1 (line 203) and every calculation in Section 3 (in particular $s(Y, \delta) \ge \operatorname{diam} Y$ in Corollary 3.4, line 515). Accordingly, `pairwiseDistSum`, `finsetPairwiseDistSum`, `setPairwiseDistSum`, and `transformedPairwiseDistSum` formalize the unordered pairwise distance sum, matching both the displayed formulas and exact additive slacks in Lemma 3.2, Theorem 3.3, and Lemma 3.5.

## Source & Attribution

- **Title**: *Plastic pairs of metric spaces*
- **Author(s)**: V. Kadets, O. Zavarzina
- **Copyright**: Copyright © 2024 V. Kadets, O. Zavarzina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.06589 (`arXiv:2301.06589v1`, formalized version `arXiv:2301.06589v1`); DOI: https://doi.org/10.1016/j.jmaa.2023.127435; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, proposition, theorem, corollary, claim, remark proof, and example in `arXiv:2301.06589v1` is formalized inside `namespace Papers.arxiv_2301_06589` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture hypotheses. Problems 2.4, 2.8, and 3.9 in the source text are open research questions posed by the authors rather than asserted results; the accompanying remark after Problem 2.4 is proved in full.

General reusable definitions and properties of noncontractive mappings, metric expansions, qualitative expand-contract and strong plasticity, `[0, ∞]`-valued plasticity moduli (`Metric.plasticityModulus`, `Metric.strongPlasticityModulus`), uniform plasticity, finite-space strong plasticity, and expand-contract plasticity of closed balls in real inner product spaces reside in `PaperLib.Topology.MetricSpace.Plasticity`. Non-strict `ε`-separation reuses `Metric.IsSeparatedBy` from `PaperLib.Topology.MetricSpace.SeparatedSet`.

See `## Formalization Notes` for notes on small-cardinality boundaries, denominator-positivity guards, and the unordered pairwise distance sum convention.

## Module Structure & Source Correspondence

| Module | Source section / labels | Key formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv_2301_06589/HilbertBall.lean` | Section 1 | Equivalence bridges on `Metric.*`; nonlinear shift $x \mapsto (\sqrt{1 - \|x\|^2}, x_0, x_1, \dots)$ on the closed unit ball $B_{\ell_2}$ of `lp (fun _ : ℕ ↦ ℝ) 2` proving `hilbertUnitBall_ecPlastic_and_not_stronglyPlastic`. |
| `Papers/arxiv_2301_06589/FinitePairs.lean` | Section 2 & Subsection 2.1, Remark after Problem 2.4 | Finite-cardinality plasticity dichotomies; unordered pairwise distance sums $\sigma(A)$; quantitative bound $\delta_{X,Y}(\varepsilon) \ge \varepsilon / (\frac{N(N-1)}{2} - 1)$ for $N \ge 3$ (`ofReal_le_plasticityModulus_of_pairwiseDistSum_le`) and uniform EC-plasticity for all $N$ (`isUniformlyECPlasticPair_of_pairwiseDistSum_le`); proper measurements $\psi : \mathcal{M}_N \to [0, \infty)$ and transformed sums $\sigma_g$. |
| `Papers/arxiv_2301_06589/FiniteSharpness.lean` | Subsection 2.2 | Maximal two-orbit period $M(N)$ (`maxOrbitPeriod`) and LCM characterization (`maxOrbitPeriod_eq_max_lcm`); orbit-iteration bound $\delta_{X,X}(\varepsilon) \ge \varepsilon / (M(N) - 1)$ for $N \ge 2$ (`ofReal_div_maxOrbitPeriod_sub_one_le_plasticityModulus`) and all-$N$ uniform EC-plasticity (`isUniformlyECPlasticSpace_of_card_le`); coprime two-cycle and single-cycle $N$-point sharpness constructions (`exists_sharpFiniteMetricSpace`, `iInf_plasticityModulus_fin_eq`) for $N \ge 3$. |
| `Papers/arxiv_2301_06589/InfiniteNonUniform.lean` | Subsection 2.3 (lines 368–394) | Countable disjoint-union metric space `NonUniformPlasticSpace` with vanishing self-plasticity modulus on $(0, 1)$ (`plasticityModulus_nonUniformPlasticSpace_eq_zero`) yet every noncontractive self-map a bijective isometry (`bijective_and_isometry_of_isNoncontractive_nonUniformPlasticSpace`, `exists_infinite_stronglyPlastic_not_uniformlyECPlastic`). |
| `Papers/arxiv_2301_06589/TotallyBounded.lean` | Subsections 3.1 & 3.2 (Theorem 3.1, Lemma 3.2, Theorem 3.3, Corollary 3.4, Lemma 3.5, Theorem 3.6) | Open-ball $\varepsilon$-net functional $\alpha(X, \varepsilon)$ (`netDistInf`) and EC-plasticity of $(Y, X)$ (`isECPlasticPair_of_netDistInf_le`); $\varepsilon$-separated sum functional $s(X, \varepsilon)$ (`sepDistSup`), maximal separated cardinality $N(X, \varepsilon)$ (`maxSepCard`), quantitative contraction lemma (`exists_dist_le_sub_of_sepDistSup_ge`), and uniform strong plasticity of totally bounded pairs under $s(X, \delta) \ge s(Y, \delta)$ (`isUniformlyStronglyPlasticPair_of_sepDistSup_ge`). |
| `Papers/arxiv_2301_06589/CompactUpgrade.lean` | Subsection 3.3 | Totally bounded Euclidean subspaces $X = [0, 1] \cup \{3\}$ and $Y = [0, 1) \cup \{4\}$ that form a strongly plastic but not uniformly strongly plastic pair (`closedIntervalPoint_halfOpenIntervalPoint_stronglyPlastic_not_uniform`); compact ultrafilter upgrade proving `isUniformlyStronglyPlasticPair_of_compactSpace`. |
