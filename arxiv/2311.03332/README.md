# Learning Hard-Constrained Models with One Sample (`arXiv:2311.03332v1`)

Formalization in Lean 4 of Andreas Galanis, Alkis Kalavasis, and Anthimos Vardis Kandiros,
*"Learning Hard-Constrained Models with One Sample"* (`arXiv:2311.03332v1`), proved entirely
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero axioms
beyond Lean's core logic and zero `sorry`s.

## Source & Attribution

- **Title**: *Learning Hard-Constrained Models with One Sample*
- **Author(s)**: Andreas Galanis, Alkis Kalavasis, Anthimos Vardis Kandiros
- **Copyright**: Copyright © 2023 Andreas Galanis, Alkis Kalavasis, Anthimos Vardis Kandiros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.03332 (`arXiv:2311.03332v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Axioms**: Every theorem, lemma, definition, and counterexample is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular, Lemma 5.1 of Bhattacharya–Ramanan (2021) (first-derivative second-moment bound for $H$-colorings) is proved directly from first principles via single-site Glauber exchangeable pairs (`hcolNPLGrad_l2_sq_expectation_le`).
- **Scope note on estimators & runtime**: For the estimation theorems (Theorem 1, Theorem 3, Corollary 4, and Corollary 5), the formalization constructs the constrained Maximum Pseudo-Likelihood minimizers (`hardSatMPLEstimator` and `hcolMPLEstimator`) and proves their non-asymptotic $O(1 / \sqrt{n})$ statistical consistency guarantees at probability $\ge 1 - \varepsilon$. Explicit Turing-machine/RAM linear-time runtime bounds are part of the algorithmic discussion in the text and are not separately modeled.
- **Clarifications & repairs**: Four source discrepancies discovered during formalization (the numerical approximation $2/\lambda < 6.45$ vs. $2/\lambda \in (7, 78/11)$, $e^{-\beta}$ vs. $e^{-|\beta|}$ for negative $\beta$ in the Hard-SAT coupling lemmas, open vs. closed neighborhood disjointness in 2-hop independence, and the $K_{1,n}$ vs. $K_{2,n}$ witness in the Dobrushin impossibility proof) are documented with compiling Lean counterexamples and repaired proofs in [Formalization Notes](#formalization-notes).

## Module Architecture

### Reusable Probability Library Additions (`PaperLib/`)

- `PaperLib.Probability.Combinatorics.LocalLemmaDistribution`: Asymmetric and symmetric Lovász Local Lemma conditional distribution bounds (`asymmetric_lovasz_local_lemma_cond_le_of_blockSigma`).
- `PaperLib.Probability.Coupling.SequentialDominance`: Prefix-conditioned stochastic dominance and sequential Chernoff bounds for real and Boolean random variables (`measureReal_sum_ge_of_prefix_cond_ge`, `measureReal_sum_bool_lt_le_exp_of_prefix_cond_ge`, `pmf_sum_bool_lt_le_exp_of_prefix_cond_ge`).

### Paper Modules (`Papers/arxiv-2311.03332/`)

- `Papers/arxiv-2311.03332.lean`: Root export module.
- [`Defs.lean`](Papers/arxiv_2311_03332/Defs.lean): General MPL objective (`siteCondProb`, `mplObjective`, `IsMPLEstimate`), exponential families (`expFamilyPMF`, `expFamilyMeasure`), Hard-SAT model (`CNFClause`, `CNFFormula`, `hardSatPMF`, `hardSatNPL`, `hardSatMPLEstimator`), and unique root `hardSatLambda` with `seven_lt_two_div_hardSatLambda`, `two_div_hardSatLambda_lt`, and `not_two_div_hardSatLambda_le_645`.
- [`HardSatDerivatives.lean`](Papers/arxiv_2311_03332/HardSatDerivatives.lean): Non-identifiable cyclic $k$-SAT instances (`hardSat_non_identifiable`), analytic derivatives of `hardSatNPL` (`hardSatNPLDeriv1_eq_sum_condExp_sub`, `hardSatNPLDeriv2_eq_sum_variance`, `hardSatNPLDeriv2_eq_sum_flippable`), and exchangeable-pairs second-moment bound (`integral_hardSatNPLDeriv1_sq_le`).
- [`HardSatCoupling.lean`](Papers/arxiv_2311_03332/HardSatCoupling.lean): Marking lemma (`exists_hardSat_marking`), tilted LLL (`hardSat_asymmetric_lll_cond_le`), negative-$\beta$ counterexample (`exists_neg_beta_flippable_counterexample`), repaired flippable bounds (`exists_markedFlippable_prob_ge_half`, `exists_flippable_prob_ge_half`), sequential dominance (`sequential_sum_tail_dominance`), coupling (`hardSat_coupling_lower_bound`), and Theorem 1 (`hard_sat_impossibility`, `hard_sat_parameter_estimation`, `hard_sat_parameter_estimation_rational`).
- [`HColoringDefs.lean`](Papers/arxiv_2311_03332/HColoringDefs.lean): $H$-colorings and proper $q$-colorings (`IsHColoring`, `properColoringDigraph`, `hcolPMF`, `hcolPMF_add_const`), 1-/2-rainbow counts, `hcolNPL`, `hcolNPLGrad`, `hcolNPLHess`, `hcolMPLEstimator`, Dobrushin/DS conditions, Rainbow/2-Rainbow conditions, and `HasUnconstrainedColor`.
- [`HColoringNegative.lean`](Papers/arxiv_2311_03332/HColoringNegative.lean): Exponential-family KL-variance identity (`toReal_klDiv_expFamilyMeasure`), single-star erratum (`dobrushinInfluence_singleStarGraph_leaf_center_eq_one`, `not_satisfiesDobrushinHCol_singleStarGraph`), $K_{2,n}$ Dobrushin counterexample (`dobrushin_insufficient`), $C_{2(n+2)}$ Dobrushin–Shlosman counterexample (`dobrushin_shlosman_insufficient`), disjoint $K_q$ Rainbow counterexample (`proper_coloring_rainbow_insufficient`), and Theorem 2 (`hcoloring_negative_results`).
- [`HColoringPositive.lean`](Papers/arxiv_2311_03332/HColoringPositive.lean): Directional derivatives and convexity optimality of `hcolNPL`, direct exchangeable-pairs bound (`hcolNPLGrad_l2_sq_expectation_le`), directional curvature lower bound (`hcolSiteHess_quadForm_ge_of_canRecolor_last`), Hessian strong convexity (`hcolNPLHess_quadForm_ge_of_twoRainbow`), and Theorem 3 (`hcol_parameter_estimation`).
- [`HColoringApplications.lean`](Papers/arxiv_2311_03332/HColoringApplications.lean): Greedy 2-hop independent sets (`IsTwoHopIndependent`, `exists_twoHopIndependent_card_ge`), $K_2$ open-neighborhood counterexample (`openNeighborhood_coupling_counterexample_k2`), repaired $q$-coloring coupling (`properColoring_coupling_lower_bound`), Corollary 4 (`proper_coloring_nonidentifiable_of_le`, `proper_coloring_parameter_estimation`), and Corollary 5 (`permissive_parameter_estimation`).

## Result Coverage

| Source Item (`output.tex`, `arXiv:2311.03332v1`) | Lean Declaration(s) |
| :--- | :--- |
| `def:mpl`, `eq:mpl` (lines 655–671) | `siteCondProb`, `mplObjective`, `IsMPLEstimate` |
| `eq:hard_sat`, `eq:MPLkSAT` (lines 448–453, 695–702) | `CNFFormula`, `hardSatPMF`, `hardSatNPL`, `mplObjective_hardSatPMF_eq_hardSatNPL`, `hardSatMPLEstimator` |
| `t:hard_sat` (lines 464–478, 788–816) | `hard_sat_impossibility`, `hard_sat_parameter_estimation`, `hard_sat_parameter_estimation_rational` |
| `lemma:upper_bound` (lines 708–741, 980–1036) | `integral_hardSatNPLDeriv1_sq_le` |
| `l:marked_unmarked` (lines 763–768, 1040–1052) | `exists_hardSat_marking` |
| `lemma:flippableone` (lines 770–776) | `exists_flippable_prob_ge_half` |
| `l:coupling` (lines 781–785, 1135–1164) | `hardSat_coupling_lower_bound` |
| `theorem: hard-sat non-identifiable` (lines 904–919) | `hardSat_non_identifiable` |
| `lemma:derivatives hard-sat` (lines 746–751, 928–973) | `hardSatNPLDeriv1_eq_sum_condExp_sub`, `hardSatNPLDeriv2_eq_sum_variance`, `hardSatNPLDeriv2_eq_sum_flippable` |
| `lemma:LLL` (lines 1058–1074) | `hardSat_asymmetric_lll_cond_le` |
| `lemma:flippable` (lines 1078–1110) | `exists_markedFlippable_prob_ge_half` |
| `lem:dominance` (lines 1130–1133) | `sequential_sum_tail_dominance` |
| `eq:h_coloring`, `fn:betaqzero` (lines 486–495) | `IsHColoring`, `properColoringDigraph`, `hcolPMF`, `hcolPMF_add_const`, `hcolParamBox` |
| `eq:strong-rainbow` (lines 544–551) | `twoRainbowCount`, `SatisfiesTwoRainbow` |
| `theorem:negative results` (lines 516–536) | `hcoloring_negative_results` |
| `lemma:exp family kl` (lines 1443–1465) | `klDiv_expFamilyMeasure_ne_top`, `toReal_klDiv_expFamilyMeasure` |
| `def:dobrushin` (lines 1487–1504) | `dobrushinInfluence`, `SatisfiesDobrushinHCol`, `SatisfiesDobrushinShlosmanHCol` |
| `thm:dobrushin insufficient` (lines 1508–1562) | `dobrushin_insufficient` |
| `thm:ds insufficient` (lines 1565–1585) | `dobrushin_shlosman_insufficient` |
| `cond:1`, `eq:rainbow` (lines 1589–1600) | `SatisfiesRainbowSeq` |
| `t:q_coloring_2` (lines 1602–1628) | `proper_coloring_rainbow_insufficient` |
| `lemma:proper coloring first derivative` (lines 1642–1645) | `hcolNPLGrad_l2_sq_expectation_le` |
| `l:eigenvalue` (lines 839–846, 1652–1669) | `hcolSiteHess_quadForm_ge_of_canRecolor_last` |
| `l:strong_conv` (lines 1674–1701) | `hcolNPLHess_quadForm_ge_of_twoRainbow` |
| `theorem:positive result h-colorings` (lines 555–569, 1710–1735) | `hcol_parameter_estimation` |
| `lemma:coupling-lower bound` (lines 862–869, 1745–1785) | `properColoring_coupling_lower_bound` |
| `t:q_coloring` (lines 578–593, 1788–1800) | `proper_coloring_nonidentifiable_of_le`, `proper_coloring_parameter_estimation` |
| `cor:permissive` (lines 602–612, 1806–1845) | `permissive_parameter_estimation` |

## Formalization Notes

All references below are to the compiled text of Andreas Galanis, Alkis Kalavasis, and Anthimos
Vardis Kandiros, *"Learning Hard-Constrained Models with One Sample"*, `arXiv:2311.03332v1`
(`output.tex`).

### 1. Numerical Approximation of $2 / \lambda$ (`output.tex`, lines 473, 762, 790)

- **Compiled statement**: In Section 3.1 (`output.tex`, line 762), $\lambda \in (0, 1/2)$ is
  defined as the unique root of $\mathrm{KL}(\lambda \parallel 1/2)\log_2 e = \lambda / 2$, where
  $\mathrm{KL}(x \parallel y) = x \ln(x/y) + (1 - x)\ln((1 - x)/(1 - y))$, and the text states
  $2/\lambda \approx 6.45$. The proof of Theorem 1 (`output.tex`, line 790)
  subsequently writes $2/\lambda < 6.45$, and the statement of Theorem 1 (`output.tex`, line 473)
  writes $6.45 \log(dk) + \Theta(1)$ in the threshold denominator.
- **Mathematical discrepancy**: On $(0, 1/2)$, $g(r) := \mathrm{KL}(r \parallel 1/2)\log_2 e - r/2$
  is strictly decreasing with $g(11/39) > 0$ and $g(2/7) < 0$ (equivalent to
  $4^4 \cdot 10^{10} < 2^2 \cdot 7^{14}$). Thus $\lambda \in (11/39, 2/7)$, so
  $7 < 2/\lambda < 78/11 < 7.1$ ($2/\lambda \approx 7.0808$), and $2/\lambda \le 6.45$ is false.
  (The value $6.45$ corresponds instead to an alternative equation with base-2 log or another
  constant.)
- **Formalized refutation and repair**: In [`Defs.lean`](Papers/arxiv_2311_03332/Defs.lean),
  `Papers.«arxiv-2311.03332».seven_lt_two_div_hardSatLambda`,
  `Papers.«arxiv-2311.03332».two_div_hardSatLambda_lt`, and
  `Papers.«arxiv-2311.03332».not_two_div_hardSatLambda_le_645` prove $7 < 2/\lambda < 78/11$ and
  refute $2/\lambda \le 6.45$. In [`HardSatCoupling.lean`](Papers/arxiv_2311_03332/HardSatCoupling.lean),
  `Papers.«arxiv-2311.03332».hard_sat_parameter_estimation` uses the exact constant
  `2 / hardSatLambda`, alongside `Papers.«arxiv-2311.03332».hard_sat_parameter_estimation_rational`
  with the valid rational bound `71 / 10`.

### 2. Missing Absolute Value on $\beta$ in Hard-SAT Coupling Lemmas (`output.tex`, lines 772, 782, 1080, 1107)

- **Compiled statement**: Lemma 9 (line 772), Lemma 10 (line 782), and Lemma 16 (lines 1080 and
  1107) state the clause-width threshold with $\log(1 + e^{-\beta})$ in the denominator (rather
  than $\log(1 + e^{-|\beta|})$).
- **Mathematical discrepancy**: While Theorem 1 (`output.tex`, line 473) uses $\log(1 + e^{-B})$
  with $|\beta^\star| \le B$, the un-absoluted denominator $\log(1 + e^{-\beta})$ diverges to
  $+\infty$ as $\beta \to -\infty$, making the inequality $k \ge (2 \log(dk) + C_0) /
  (\lambda \log(1 + e^{-\beta}))$ hold for fixed $k, d$ and any constant $C_0$ once $\beta \ll 0$.
  At negative $\beta$, positive literals fail with probability $(1 + e^\beta)^{-1}$ while negated
  literals fail with probability $e^\beta / (1 + e^\beta)$, so a general clause of width $m$ fails
  under $\mu_\beta$ with probability at most $(1 + e^{-|\beta|})^{-m}$ rather than
  $(1 + e^{-\beta})^{-m}$.
- **Formalized counterexample and repair**: In [`HardSatCoupling.lean`](Papers/arxiv_2311_03332/HardSatCoupling.lean),
  `Papers.«arxiv-2311.03332».exists_neg_beta_flippable_counterexample` constructs the 5-variable,
  6-clause 3-SAT formula `negBetaCounterexampleFormula` ($k = 3, d = 4$) and, for any constant
  $C_0 \in \mathbb{R}$, exhibits $\beta < 0$ satisfying the un-absoluted threshold inequality while
  `(1, 0, 0, 0, 0)` is the unique satisfying assignment of weight at most $1$ and has no flippable
  variables, so $\Pr_{\Phi, \beta}[e_0 = 1] < 1/2$ and
  $\Pr_{\Phi, \beta}[\sum_{i \in R} g_i \ge |R|/3] < 1/2$ for every nonempty $R$ and marking $M$.
  Replacing $e^{-\beta}$ by $e^{-|\beta|}$ repairs `exists_markedFlippable_prob_ge_half`,
  `exists_flippable_prob_ge_half`, and `hardSat_coupling_lower_bound`, preserving Theorem 1 Part 2
  (`hard_sat_parameter_estimation`) under $|\beta^\star| \le B$.

### 3. Neighborhood Disjointness in 2-Hop Independence and Star Witness in Theorem 20 (`output.tex`, lines 864, 1528–1562, 1744, 1812)

- **Compiled statements**:
  1. Lemma 12 (line 864) and its uses on lines 1744 and 1812
     define a 2-hop independent set $R \subseteq V$ as vertices having mutually disjoint *open*
     neighborhoods ($\mathcal{N}_G(u) \cap \mathcal{N}_G(v) = \emptyset$).
  2. In the proof of Theorem 20 (lines 1528–1562), the authors
     use the single-center star $K_{1, n}$ ($1$ center $v$, $n$ leaves $u_1, \dots, u_n$) and write
     that leaf-to-center Dobrushin influences equal $R_{u_i, v} = 1 - 1/q < 1$.
- **Mathematical discrepancies**:
  1. Disjoint open neighborhoods permit adjacent vertices $u, v \in R$ with no common neighbor;
     recoloring $u$'s neighbor $v$ alters $e_u^{rq}(\sigma)$ directly. On $G = K_2$ ($d = 1, q = 3,
     r = 0, \bm\beta^\star = 0$), vertices $0$ and $1$ have disjoint open neighborhoods $\{1\}$ and
     $\{0\}$, and the prefix event $e_0^{0,2}(\sigma) = 1$ has positive probability, yet changing
     nothing leaves $\Pr[e_1^{0,2}(\sigma) = 1 \mid e_0^{0,2}(\sigma) = 1] = 0 <
     1 / (1 + 3^2 \exp 0)$.
  2. On the single-center star $K_{1, m}$ ($m \ge 1, q \ge 3$), changing the center $\sigma_v$ from
     $0$ to $1$ shifts the conditional leaf distribution $\pi_{u_1}(\cdot \mid \sigma_v)$ between
     disjoint supports $\{1, \dots, q-1\}$ and $\{0\}$, giving total variation distance
     $R_{u_1, v} = 1$ and failing Dobrushin's condition $\sum_{w \in \mathcal{N}(u_1)} R_{u_1, w} < 1$.
- **Formalized counterexamples and repairs**:
  1. `Papers.«arxiv-2311.03332».openNeighborhood_coupling_counterexample_k2` in
     [`HColoringApplications.lean`](Papers/arxiv_2311_03332/HColoringApplications.lean) formalizes the $K_2$ counterexample.
     Requiring disjoint *closed* neighborhoods (`Papers.«arxiv-2311.03332».IsTwoHopIndependent`,
     whose greedy size satisfies $|R| \ge |V| / (d + 1)^2$ via
     `exists_twoHopIndependent_card_ge`) repairs `properColoring_coupling_lower_bound`, Corollary 4
     (`proper_coloring_parameter_estimation`), and Corollary 5
     (`permissive_parameter_estimation`).
  2. `Papers.«arxiv-2311.03332».dobrushinInfluence_singleStarGraph_leaf_center_eq_one` and
     `Papers.«arxiv-2311.03332».not_satisfiesDobrushinHCol_singleStarGraph` in
     [`HColoringNegative.lean`](Papers/arxiv_2311_03332/HColoringNegative.lean) formalize the $K_{1, m}$ discrepancy.
     Replacing $K_{1, n}$ with the twin-center complete bipartite graph $K_{2, n}$
     (`twinStarGraph n`) makes every Dobrushin entry identically $0$
     (`dobrushinInfluence_twinStarGraph_eq_zero`), proving Theorem 20 (`dobrushin_insufficient`)
     and Theorem 2 Part 1 (`hcoloring_negative_results`) as stated.

### 4. Minor Indexing and Constant Notes in Hard-SAT Lemmas (`output.tex`, lines 740, 911–918)

- **Lemma 13** (`output.tex`, lines 911–918): The cyclic index wrap-around is written
  $f(i) = i \bmod (n + 1)$ (instead of modular indexing on $[n]$), and the variable degree of the
  constructed formula is $k \cdot 2^{k - 1} \le (k + 1) 2^{k - 1}$. In [`HardSatDerivatives.lean`](Papers/arxiv_2311_03332/HardSatDerivatives.lean),
  `nonIdFormula` uses `Fin n` modular arithmetic and proves `nonIdFormula_isKSAT` for any
  $d \ge k \cdot 2^{k - 1}$.
- **Lemma 7** (`output.tex`, line 740): Chatterjee's exchangeable-pairs bound yields
  $\frac{1 + d(k - 1)}{2} n \le k d n$, formalized in
  `integral_hardSatNPLDeriv1_sq_le_of_isBoundedClauseSAT` and `integral_hardSatNPLDeriv1_sq_le`.
