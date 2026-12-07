# Deterministic Volume Approximation of Restricted Independent Set Polytopes (`arXiv:2312.03906v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor mathematical and typographical discrepancies observed in the compiled TeX source of David Gamarnik and Devin Smedira, *Computing the Volume of a Restricted Independent Set Polytope Deterministically* (`arXiv:2312.03906v1`), together with the amended definitions/statements used in the formalization and explicit counterexamples verified in [`Papers/arxiv_2312_03906/Errata.lean`](Papers/arxiv_2312_03906/Errata.lean) under standard Lean axioms.

### Summary of Statement Discrepancies and Repairs

#### 1. Degree exponent typo in Equation `(1)` (`sections/definitions.tex:26`)

- **Source text (`arXiv:2312.03906v1`)**: Equation `(1)` defines $\alpha_\Delta \in (0, 1)$ via
  $$\frac{2\Delta(1 - \alpha)}{\alpha}\left(\frac{(1-\alpha)^d}{\alpha^d} - 1\right) = 1,$$
  writing the local vertex degree symbol $d$ (introduced on `sections/definitions.tex:4`) in the exponent in place of the maximum degree $\Delta$. (Compare Theorem 15 (Bounded Gradient) at `sections/correlation_decay.tex:174`, which uses $d$, and its corollary on line 175 for maximum degree $\Delta$.)
- **Counterexample**: `Papers.arxiv_2312_03906.eq1_alphaThreshold_counterexample` (`Errata.lean`) proves that at $\Delta = 3$, $d = 1$, and $\alpha = 47/100$, the literal left-hand side `eq1LiteralLHS 3 1 (47/100)` equals $1908/2209 < 1$, whereas `corrDecayFactor 3 (47/100) > 1` and $47/100 < \alpha_3$; moreover, the unique root $\alpha_0 \in (0, 1/2)$ of the $d = 1$ equation strictly satisfies $\alpha_0 < 47/100 < \alpha_3$.
- **Formalization**: `corrDecayFactor` and `alphaThreshold` (`Defs.lean`) use the intended maximum degree $\Delta$ in both prefactor and exponent, matching `sections/correlation_decay.tex:174–175, 195–198` and recovering $\alpha_3 \in (0.487, 0.488)$.

#### 2. Missing denominator truncation when $N - b < \lfloor (1-\alpha)N \rfloor$ and positivity convention (`sections/definitions.tex:118–130`, `sections/preliminaries.tex:42–53, 63`)

- **Source text (`arXiv:2312.03906v1`)**: In the definition of $f_n$ (Equation `(4)`, `sections/definitions.tex:119`), Proposition 2 (`sections/definitions.tex:123–130`), and Lemma 4 (`sections/preliminaries.tex:44`), the denominator sum runs over $m \in [0, (1-\alpha)N]$. However, when the root vertex $v$ has constrained neighbors in $\beta$ whose maximum assigned value $b$ satisfies $N - b < M = \lfloor (1-\alpha)N \rfloor$ (which occurs whenever any constrained neighbor has value $b > \alpha N$), assigning $x_v = m > N - b$ is infeasible in $Z(G, (\beta, v \leftarrow m))$ even though $U_m = \sum_{\bar{n} \in S_m^d} x^1(\bar{n}_1)\cdots x^d(\bar{n}_d)$ can remain strictly positive (e.g., when $v$ has no unconstrained neighbors, $U_m = 1$). Notice that Algorithm 1 (`sections/algorithms.tex:34`) already applies the truncation $\min\{(1-\alpha)N + 1, N - b + 1\}$ in its base case.
  Additionally, Definition 1 (`sections/preliminaries.tex:63`) writes $w_k > 0$ on $0 \le k \le (1-\alpha)N$, whereas infeasible entries ($k > N - b$ or extensions of infeasible partial assignments) necessarily equal $0$.
- **Counterexample**: `Papers.arxiv_2312_03906.untruncated_recursionDenom_counterexample` and `Papers.arxiv_2312_03906.untruncated_marginalProb_counterexample` (`Errata.lean`) take $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`), $N = 6$, $\alpha = 1/3$ ($M = 4$), $v = 0$, and $\beta(1) = 4$ ($b = 4$, $N - b = 2 < 4$), verifying all standing feasibility assumptions (`IsFeasibleAssign`, `IsFeasibleMarginalDist`, `IsPrefixAlphaInvariant`) and showing:
  - untruncated denominator `recursionDenom 4 6 0 0 x = 5`, versus the true truncated denominator `recursionDenom 4 6 4 0 x = 3`;
  - untruncated ratio `1/5 ≠ 1/3 = marginalProb K_2 univ 4 6 β 0 0`;
  - untruncated normalizing sum $\sum_{n=0}^4 x(G, v \leftarrow 0, \beta) U_n = 5/3 \neq 1$;
  - untruncated operator output `recursionMap 4 6 0 0 x 3 = 1/5 ≠ 0 = marginalProb K_2 univ 4 6 β 0 3`.
- **Formalization**: `recursionDenom` and `recursionMap` (`Recursion.lean`) truncate the denominator sum at $\min(\lfloor(1-\alpha)N\rfloor, N - b)$ (and return $0$ for $n > \min(M, N - b)$), agreeing with `f_n` whenever $b + M \le N$ (`recursionMap_eq_untruncated`). `IsFeasibleProbDist` and `IsFeasibleMarginalDist` (`FeasibleDist.lean`) relax $w_k > 0$ to $w_k \ge 0$ while enforcing $0$ outside feasible assignments, and `marginalProb_eq_recursionMap` (`Recursion.lean`) holds unconditionally.

#### 3. Missing prefix $\alpha$-invariance in Definition 1 (`sections/preliminaries.tex:69–70`, `sections/correlation_decay.tex:45–52`)

- **Source text (`arXiv:2312.03906v1`)**: Definition 1 (`sections/preliminaries.tex:69–70`) enforces $y^j(\bar{n}_j) = y^j(\bar{m}_j)$ only when *all* coordinates of both $\bar{n}_j$ and $\bar{m}_j$ lie in $[0, \alpha N]$. In Lemma 10 (`sections/correlation_decay.tex:45–55`) and Theorem 14 (`sections/correlation_decay.tex:150`), $A_j(n, \bar{n}_j)$ sums over suffix coordinates $n_{j+1}, \ldots, n_d \in S_n$ that can exceed $\alpha N$, requiring $y^{j'}(\bar{n}_{j'}) = y^{j'}(\bar{m}_{j'})$ whenever coordinates agree or both lie in $[0, \alpha N]$ (prefix $\alpha$-invariance). Both true Gibbs marginals and `ApproxProb` outputs satisfy this stronger invariance because coordinates $\le \alpha N$ never restrict adjacent vertices constrained to $[0, (1-\alpha)N]$.
- **Counterexample**: `Papers.arxiv_2312_03906.abSame_counterexample_without_alphaInvariance` (`Errata.lean`) works on $\perp : \mathrm{SimpleGraph}(\mathrm{Fin}\ 2)$ with $N = 6$, $\alpha = 1/3$ ($M = 4$, $A = 2$), constructing a strictly positive marginal family $y$ on $[0, 4]^{j+1}$ satisfying every condition of `IsFeasibleMarginalDist` (including Equation `(8)` on $[0, \alpha N]^{j+1}$) that fails `IsPrefixAlphaInvariant` and violates Lemma 10: `suffixSumA 4 6 2 y 3 ⟨0, _⟩ ![0] = 7/8 ≠ 15/16 = suffixSumA 4 6 2 y 3 ⟨0, _⟩ ![2]`.
- **Formalization**: `IsPrefixAlphaInvariant` (`FeasibleDist.lean`) captures prefix $\alpha$-invariance, is proved for `trueMarginals` (`trueMarginals_isPrefixAlphaInvariant`) and internally for `ApproxProb` (yielding `approxProb_alpha_congr` and `approxProb_error_bound`), is preserved by convex interpolation (`linear_interpolation_prefixAlphaInvariant`), and is used in `CorrelationDecay.lean` to prove Lemma 10 and Theorem 14.

#### 4. Non-integer $\alpha N$ offset in Lemma 8 (`sections/preliminaries.tex:110–114`)

- **Source text (`arXiv:2312.03906v1`)**: Lemma 8 states $\frac{\alpha}{1-\alpha} \le \sum_{i=0}^{\alpha N} y_i \le 1$ for any feasible probability distribution. Because the plateau $[0, \lfloor \alpha N \rfloor]$ has $\lfloor \alpha N \rfloor + 1$ integer points and the full support $[0, \lfloor (1-\alpha)N \rfloor]$ has $\lfloor (1-\alpha)N \rfloor + 1$ points, the lower bound $\frac{\alpha}{1-\alpha}$ can fail slightly when $\alpha N \notin \mathbb{N}$.
- **Counterexample**: `Papers.arxiv_2312_03906.probability_bound_noninteger_counterexample` (`Errata.lean`) sets $\alpha = 49/100 \in (\alpha_3, 1/2)$ and $N = 51$ ($\lfloor\alpha N\rfloor = 24$, $\lfloor(1-\alpha)N\rfloor = 26$); the strictly positive uniform distribution $w_k = 1/27$ on $[0, 26]$ is a feasible probability distribution, yet $\sum_{i=0}^{24} w_i = 25/27 < 49/51 = \alpha / (1 - \alpha)$.
- **Formalization**: `feasibleProbDist_sum_alphaFloor_bounds` (`FeasibleDist.lean`) proves the sharp unconditional bound $\frac{\lfloor \alpha N \rfloor + 1}{\lfloor (1-\alpha)N \rfloor + 1} \le \sum_{i=0}^{\lfloor \alpha N \rfloor} y_i \le 1$, and `feasibleProbDist_sum_alphaFloor_ge_ratio` establishes $\frac{\alpha}{1-\alpha}$ when $\alpha N \in \mathbb{N}$ and $0 < \alpha \le 1/2$.

#### 5. Finite-$N$ `+1` and indexing offsets in Lemma 12 (`sections/correlation_decay.tex:80–100`)

- **Source text (`arXiv:2312.03906v1`)**: Lemma 12 (`sections/correlation_decay.tex:85, 87`) states $L \le (1-\alpha)N$ and $\partial L / \partial y^j(\bar{n}_j) \le \frac{(1-\alpha)N}{(\alpha N)^{j-1}}$, omitting the `+1` arising from $0$-based indexing over $0 \le m \le \lfloor (1-\alpha)N \rfloor$ (which contains $\lfloor (1-\alpha)N \rfloor + 1$ summands). Similarly, the proof at line 97 writes $(\alpha N)^{-j}$ whereas the $1$-based index $j \in [1, d]$ has exponent $j - 1$, and Theorem 14 states $\frac{j(1-2\alpha)(1-\alpha)^j}{\alpha^{2j+1} N^j}$ at line 126 via an upper bound on $\left(\frac{1-\alpha}{\alpha}\right)^j - 1$ computed at line 161.
- **Counterexamples**: On $G = \perp : \mathrm{SimpleGraph}(\mathrm{Fin}\ 1)$ with $N = 6$, $\alpha = 1/3$ ($M = 4$, $(1-\alpha)N = 4$), `Errata.lean` proves:
  - `upper_bound_denom_counterexample`: `recursionDenom 4 6 0 1 y = 5 > 4` for the uniform distribution on $[0, 2]$ (and `22/5 > 4` for the strictly positive uniform distribution on $[0, 4]$);
  - `upper_bound_partialDerivL_counterexample`: `partialDerivL 4 6 0 1 y' ⟨0, _⟩ ![0] = 5 > 4` for the strictly positive uniform distribution on $[0, 4]$.
- **Formalization**: `CorrelationDecay.lean` proves the exact finite-$N$ bounds with $M + 1 = \lfloor(1-\alpha)N\rfloor + 1$ and $A + 1 = \lfloor\alpha N\rfloor + 1$ (`recursionDenom_le_allowedUpper_add_one`, `partialDerivU_le`, `partialDerivL_le`, `partialDerivF_loose_bound`, `partialDerivF_tighter_bound`), yielding `gradL1Norm_le_corrDecayRatioFactor` (`corrDecayRatioFactor Δ (M+1) (A+1)`). `Asymptotics.lean` proves `corrDecayRatioFactor Δ (M+1) (A+1) ≤ corrDecayFactor Δ α` whenever $\alpha N \in \mathbb{N}$ and asymptotic contraction below $1$ for large $N$, while `SharpGradBounds.lean` and `SharpContraction.lean` establish a uniform finite-$N$ gradient contraction bound `exists_uniform_gradL1Norm_lt` valid for **every** $N \ge 2$ without any threshold $N_0$ (even for non-integer $\alpha N$). Also `partialDerivF_tighter_bound_of_int` recovers the continuous expression when $\alpha N \in \mathbb{N}$.

#### 6. Omitted leading `1 +` in Theorem 17 (`sections/algorithms.tex:112, 125`)

- **Source text (`arXiv:2312.03906v1`)**: Both the theorem statement (`sections/algorithms.tex:112`) and proof (`sections/algorithms.tex:125`) write
  $$1 - O(1/m) \le \frac{\hat Z(G)}{Z(G)} \le O(1/m),$$
  omitting the leading `1 +` in the upper bound. (Also, `sections/algorithms.tex:118` contains a minor factor typo `((1-\alpha)\alpha N + 1)m^2` inside `\log_c`, written as `((1-\alpha)N + 1)m^2` on line 120.)
- **Counterexample**: `Papers.arxiv_2312_03906.counting_algorithm_rhs_typo_counterexample` (`Errata.lean`) shows for any $m \ge 2$ on $G = \perp : \mathrm{SimpleGraph}(\mathrm{Fin}\ m)$ ($\alpha = 1/3 > \alpha_0 = 0$, $N = 6$) with exact marginal estimates ($\hat Z / Z = 1$), the multiplicative bounds $1 - 1/m \le (1-\delta)^m \le \hat Z / Z \le (1+\delta)^m$ hold for all $0 < \delta < 1/m^2$, yet $\hat Z / Z \le c/m$ fails whenever $0 < c \le m - 1$, and no universal constant $C$ satisfies $1 \le C/n$ for all $n \ge 2$.
- **Formalization**: `approxZ_one_div_m` and `approxZ_eps` (`Counting.lean`) prove the repaired upper bounds $1 + 1/m$ and $1 + \varepsilon$ for every $N \ge 2$ (using `exists_uniform_gradL1Norm_lt`), and `approxZ_one_exact` covers the degenerate $N = 1$ case where $M = 0$, $Z = 1$, and `approxZ G 0 α 1 = 1` in $|V| + 1$ work (for $N = 1$, $N^{O(\Delta \log Nm)} = 1$ does not bound $|V| + 1$ when $|V| \ge 1$).

#### 7. Polytope volume formula for $\alpha \ge 1/2$ (`main.tex:127, 246`)

- **Source text (`arXiv:2312.03906v1`)**: In the introduction (`main.tex:246`), the paper notes that for $\alpha \ge 1/2$ the edge constraints $x_u + x_v \le 1$ become redundant and states that the volume of $\mathcal{P}_{\mathrm{IS}}(G, \alpha)$ is $(1/2)^{|V|}$ (see also the abstract at `main.tex:127`). Because $x_v \in [0, 1 - \alpha]$ for each $v \in V$, the true volume when the edge constraints are redundant is $(1 - \alpha)^{|V|}$ for $1/2 \le \alpha \le 1$ (and $0$ when $\alpha > 1$), which equals $(1/2)^{|V|}$ only at $\alpha = 1/2$.
- **Counterexample**: `Papers.arxiv_2312_03906.half_le_volume_counterexample` (`Errata.lean`) proves `polytopeVolume (restrictedIndepSetPolytope G α) = (1 - α) ^ m ≠ (1 / 2) ^ m` for every $m \ge 1$, every $G : \mathrm{SimpleGraph}(\mathrm{Fin}\ m)$, and every $\alpha \in (1/2, 1]$ (as well as `polytopeVolume = 0 ≠ (1 / 2) ^ m` for $\alpha > 1$), with explicit witness $G = \perp$ on `Fin 1` and $\alpha = 3/4$ giving volume $1/4 \neq 1/2$.
- **Formalization**: `polytopeVolume_restrictedIndepSetPolytope_of_half_le` (`Defs.lean`) proves the exact formula $(1 - \alpha)^{|V|}$ for $1/2 \le \alpha \le 1$, and `approxVolumeWithWork` / `approxVolume_fqptdas` (`MainResult.lean`) handle the entire regime $\alpha \in (\alpha_\Delta, 1)$ accordingly.

## Source & Attribution

- **Title**: *Computing the Volume of a Restricted Independent Set Polytope Deterministically*
- **Author(s)**: David Gamarnik, Devin Smedira
- **Copyright**: Copyright © 2023 David Gamarnik, Devin Smedira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03906 (`arXiv:2312.03906v1`); arXiv cs.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 (`v4.36.0`) formalization of every compiled definition, lemma, proposition, theorem, algorithm, asymptotic estimate, and obstacle result in Gamarnik–Smedira (`arXiv:2312.03906v1`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2312_03906` and use Mathlib's `SimpleGraph`, `Finset`, `MeasureTheory.volume` (Lebesgue measure on `V → ℝ`), and real/complex analysis directly. Minor statement discrepancies identified during formalization (such as the degree exponent typo in Equation `(1)`, denominator truncation when $N - b < \lfloor(1-\alpha)N\rfloor$, prefix $\alpha$-invariance in Definition 1, finite-$N$ `+1`/floor offsets, the missing `1 +` in Theorem 17, and $(1 - \alpha)^{|V|}$ vs $(1/2)^{|V|}$ for $\alpha > 1/2$) are amended in the formalization and accompanied by explicit counterexamples in [`Errata.lean`](Papers/arxiv_2312_03906/Errata.lean) and `## Formalization Notes`.

## Main Results Formalized

- **Theorem 1 ([`MainResult.lean`](Papers/arxiv_2312_03906/MainResult.lean))**:
  - `approxVolumeWithWork`, `approxVolume`, `approxVolumeWork`: deterministic volume approximation algorithm combining the exact box formula $(1 - \alpha)^{|V|}$ for $1/2 \le \alpha < 1$ and the scaled counting algorithm `approxZ / N ^ |V|` for $\alpha < 1/2$.
  - `approxVolume_fqptdas`, `approxVolume_fqptdas_of_two_le`, `approxVolume_one_div_m`: for every maximum degree $\Delta$ and $\alpha \in (\alpha_\Delta, 1)$, produces a $(1 \pm \varepsilon)$ relative approximation to `polytopeVolume (restrictedIndepSetPolytope G α)` in quasi-polynomial work $(\max(|V|, 2)/\min(\varepsilon, 1))^{K(\Delta + 1)\log(\max(|V|, 2)/\min(\varepsilon, 1))}$ (and $|V|^{K(\Delta+1)\log|V|}$ work for $\varepsilon = 1/|V|$ when $|V| \ge 2$).
  - `approxVolume_nonvacuity_k4`: concrete joint-satisfiability witness on the $3$-regular complete graph $K_4$ at $\Delta = 3$, $\alpha = 488/1000 \in (\alpha_3, 1/2)$, and $\varepsilon = 1/4$.
- **Polytopes & Discretization ([`Defs.lean`](Papers/arxiv_2312_03906/Defs.lean), [`PolytopeVolume.lean`](Papers/arxiv_2312_03906/PolytopeVolume.lean))**:
  - `indepSetPolytope`, `restrictedIndepSetPolytope`, `polytopeVolume`, positivity for $\alpha < 1$, exact formula for $1/2 \le \alpha \le 1$, `corrDecayFactor`, and the threshold `alphaThreshold`.
  - Induced prefix graphs $G_n$ (`inducedPrefixGraph`), polytopes $\mathcal{Q}$ (`polytopeQ`), lattice approximations $\mathcal{U}$ and $\mathcal{L}$ (`upperLatticeU`, `lowerLatticeL`), `volume_bound`, and `volume_approximation`.
- **Recursive Structure & Feasible Distributions ([`Recursion.lean`](Papers/arxiv_2312_03906/Recursion.lean), [`FeasibleDist.lean`](Papers/arxiv_2312_03906/FeasibleDist.lean))**:
  - Telescoping partition-function expansion (`telescoping_partitionFn`, `telescoping_approx_ratio`), `recursive_deconstruction`, `normalizing_term`, and `marginalProb_eq_recursionMap` (Proposition 2).
  - `IsFeasibleProbDist`, `IsFeasibleMarginalDist`, `IsPrefixAlphaInvariant`, feasibility of `trueMarginals`, `closure_recursionMap`, `linear_interpolation_marginalDist`, `feasibleProbDist_le_inv_alphaFloor_add_one` / `feasibleProbDist_le_inv_alpha_mul`, and `feasibleProbDist_sum_alphaFloor_bounds` / `feasibleProbDist_sum_alphaFloor_ge_ratio`.
- **Correlation Decay, Finite-$N$ Bounds & Asymptotics ([`CorrelationDecay.lean`](Papers/arxiv_2312_03906/CorrelationDecay.lean), [`SharpGradBounds.lean`](Papers/arxiv_2312_03906/SharpGradBounds.lean), [`SharpContraction.lean`](Papers/arxiv_2312_03906/SharpContraction.lean), [`Asymptotics.lean`](Papers/arxiv_2312_03906/Asymptotics.lean))**:
  - Prefix/suffix split (`prefixProdB`, `suffixSumA`, `recursionNum_eq_sum_prefixProdB_suffixSumA`), `AB Bound`, Lemma 10, `recursionDenom_ge_alphaFloor_add_one`, finite-$N$ Lemma 12 bounds, `partialDerivF_loose_bound`, `partialDerivF_tighter_bound`, `gradL1Norm_le_corrDecayRatioFactor`, and mean-value contraction `recursionMap_contraction` / `recursionMap_contraction_of_gradBound`.
  - Sharp finite-$N$ gradient bounds and uniform contraction (`exists_uniform_gradL1Norm_lt`) holding for every $N \ge 2$ without any $N_0$ threshold.
  - $\alpha_3 \in (0.487, 0.488)$ (`alphaThreshold_three_bounds`), $\Delta^2(1/2 - \alpha_\Delta) \to 1/8$ (`tendsto_sq_mul_half_sub_alphaThreshold`), divergence for $\gamma < 2$ (`tendsto_corrDecayFactor_sub_pow_of_lt_two`), and large-$N$ contraction (`exists_N0_corrDecayRatioFactor_lt`).
- **Deterministic Counting & Obstacles ([`Algorithms.lean`](Papers/arxiv_2312_03906/Algorithms.lean), [`Counting.lean`](Papers/arxiv_2312_03906/Counting.lean), [`Obstacles.lean`](Papers/arxiv_2312_03906/Obstacles.lean))**:
  - Algorithm 1 (`approxProbWithWork`), geometric correlation-decay error bounds (`approxProb_error_bound`, `approxProb_error_bound_uniform`), and work bound `approxProbWork_le`.
  - Algorithm 2 (`approxZWithWork`), `approxZWork_le`, `approxZ_eps` and repaired `approxZ_one_div_m` for every $N \ge 2$ (plus integer-$\alpha N$ specialization `approxZ_eps_of_int` and exact $N = 1$ theorem `approxZ_one_exact`).
  - Singleton interpolation-polynomial root accumulation around $z = 1$ (`singletonPartitionPoly_interpolationObstructionRoot`, `tendsto_interpolationObstructionRoot_one`) and explicit $13$-vertex depth-$2$ tree counterexample at $\alpha = 0, N = 1$ proving $\|\nabla f_{0,0}\|_1 = 1135360/776161 > 1$ and $\|Df(4/5, 1/5)\| > 1$ (`one_lt_gradL1Norm_obstacleTree`, `one_lt_opNorm_fderiv_symmRecursion_four`).

## Module Inventory

| Module | Purpose |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2312_03906/Defs.lean) | Polytopes, Lebesgue volume, $\alpha_\Delta$, relaxed independent sets, partition functions, marginals |
| [`Recursion.lean`](Papers/arxiv_2312_03906/Recursion.lean) | Telescoping product, truncated recursion operator $f_{n,b}$, Lemmas 3–4, Proposition 2 |
| [`FeasibleDist.lean`](Papers/arxiv_2312_03906/FeasibleDist.lean) | Definition 1 (feasible distributions), prefix $\alpha$-invariance, Lemmas 5–8 |
| [`PolytopeVolume.lean`](Papers/arxiv_2312_03906/PolytopeVolume.lean) | Induced prefix graphs, $\mathcal{Q}, \mathcal{U}, \mathcal{L}$, Lemma 18, Theorem 19 |
| [`CorrelationDecay.lean`](Papers/arxiv_2312_03906/CorrelationDecay.lean) | Partial derivatives, Lemmas 9–12, Theorems 13–15, MVT contraction |
| [`SharpGradBounds.lean`](Papers/arxiv_2312_03906/SharpGradBounds.lean) | Sharp finite-$N$ bounds on $L$, $U_n$, and $\partial f_n / \partial y^j$ for all $N \ge 2$ |
| [`SharpContraction.lean`](Papers/arxiv_2312_03906/SharpContraction.lean) | Uniform finite-$N$ gradient $\ell_1$-norm contraction (`exists_uniform_gradL1Norm_lt`) for all $N \ge 2$ |
| [`Asymptotics.lean`](Papers/arxiv_2312_03906/Asymptotics.lean) | Numerical bounds on $\alpha_3$, $\Delta^2(1/2 - \alpha_\Delta) \to 1/8$, finite-$N$ contraction factor limits |
| [`Algorithms.lean`](Papers/arxiv_2312_03906/Algorithms.lean) | Algorithm 1 (`ApproxProb`), Lemma 16, uniform `approxProb_error_bound_uniform`, work bound |
| [`Counting.lean`](Papers/arxiv_2312_03906/Counting.lean) | Algorithm 2 (`ApproxZ`), Theorem 17 (`approxZ_eps`, `approxZ_one_div_m`, `approxZ_one_exact`, `approxZ_eps_of_int`) |
| [`Obstacles.lean`](Papers/arxiv_2312_03906/Obstacles.lean) | Singleton interpolation root accumulation at $1$ and $\alpha = 0$ tree contraction barriers |
| [`Errata.lean`](Papers/arxiv_2312_03906/Errata.lean) | Explicit counterexamples for the statement discrepancies documented in `## Formalization Notes` |
| [`MainResult.lean`](Papers/arxiv_2312_03906/MainResult.lean) | Algorithm for `vol(P_IS(G, α))`, Theorem 1 FQPTDAS, and $K_4$ non-vacuity check |
