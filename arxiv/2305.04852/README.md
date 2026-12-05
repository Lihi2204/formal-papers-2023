# Isotonic Subgroup Selection

Lean 4 formalization of *Isotonic subgroup selection* by Manuel M. Müller, Henry W. J. Reeve,
Timothy I. Cannings, and Richard J. Samworth (`arXiv:2305.04852v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies noted while formalizing *Isotonic subgroup
selection* by Manuel M. Müller, Henry W. J. Reeve, Timothy I. Cannings, and Richard J. Samworth
(`arXiv:2305.04852v1`, `ISS.tex`). Each item below identifies the compiled source location, exhibits
a genuine counterexample proved under standard Lean axioms, and points to the amended formulation
and downstream results established in `Papers.«arxiv-2305.04852»`.

### 1. Equal-Covariate Ties in the Induced Graph (Definition 2, `ISS.tex:420–426`)

* **Source statement**: For $\bm{z} = (z_1, \dots, z_m) \in (\mathbb{R}^d)^m$, Definition 2(i)
  defines the edge set of the induced graph $\mathcal{G}(\bm{z}) = ([m], E)$ by placing
  $(i_0, i_1) \in E$ whenever $i_0 \ne i_1$, $z_{i_1} \preccurlyeq z_{i_0}$, and no $i_2 \notin
  \{i_0, i_1\}$ satisfies $z_{i_1} \preccurlyeq z_{i_2} \preccurlyeq z_{i_0}$, and states that
  $\mathcal{G}(\bm{z})$ is a directed acyclic graph (DAG) for every $\bm{z} \in (\mathbb{R}^d)^m$.
* **Observation**: When $m = 2$ and $z_1 = z_2$, both $(1, 2)$ and $(2, 1)$ belong to the literal
  edge set, forming a directed 2-cycle (`Papers.«arxiv-2305.04852».not_isDAG_literalInducedEdges_tie`
  in `Defs.lean`).
* **Resolution**: Breaking ties on equal covariates by index order via `covLexLt` ($z_{i_1} \prec
  z_{i_0}$, or $z_{i_1} = z_{i_0}$ and $i_1 < i_0$) yields an acyclic graph and polyforest-weighted
  DAG for all $\bm{z} \in (\mathbb{R}^d)^m$ (`Papers.«arxiv-2305.04852».inducedDAG`,
  `Papers.«arxiv-2305.04852».isDAG_inducedDAG`,
  `Papers.«arxiv-2305.04852».isPolyforestWeightedDAG_inducedWeightedDAG`), coinciding with the
  literal edge set whenever covariates are pairwise distinct.

### 2. Lower-Ball Centering and Disconnected Covariate Support in Multivariate Power Bounds (`ISS.tex:687–713, 1433–1449`)

* **Source statements**:
  1. Lemma 17 (`ISS.tex:1433–1442`) asserts high probability rejection at points in the
     $\ell_\infty$-ball $\bar{B}_\infty(y_j - r_s \bm{1}_d, r_s)$ using regression lower bounds at
     points dominating $y_j - 2 r_s \bm{1}_d$ only via an upper-set property.
  2. Theorem 7 (`ISS.tex:687–695`) and Corollary 8 (`ISS.tex:697–713`) state polynomial decay of
     worst-case expected missed-volume regret over arbitrary $P \in \mathcal{P}_{\mathrm{Mon}, d}(\sigma)
     \cap \mathcal{P}_{\mathrm{Reg}, d}(\tau, \theta, \gamma, \lambda)$ for $d \ge 2$.
* **Observation**:
  1. In dimension $d = 2$, $\bar{B}_\infty(y_j - r_s \bm{1}_2, r_s)$ contains points that do not
     coordinatewise dominate $y_j - 2 r_s \bm{1}_2$ when combined with an unaligned support boundary
     (`Papers.«arxiv-2305.04852».not_lemma_hoeffding_for_power_bound_dim_two` in
     `TubeConcentration.lean`).
  2. In dimension $d = 2$, taking $\mu$ to be the equal-weight uniform mixture on the three unit
     squares $A_L = [0, 1] \times [6, 7]$, $B_P = [5, 6] \times [3, 4]$, and $A_R = [8, 9] \times
     [8, 9]$ with $\tau = 0$, $\eta \ge 0$ on $A_L$ and $A_R$, and $\eta \le -39 < 0$ on $B_P$, we
     have $P \in \mathcal{P}_{\mathrm{Mon}, 2}(1) \cap \mathcal{P}_{\mathrm{Reg}, 2}(0, 1, 1, 4)$
     with disconnected active support $\mathcal{X}_0(\eta) \cap \mathrm{supp}(\mu) = A_L \cup A_R$,
     yet `issSelectionSet` misses $A_L$ (mass $1/3$) with probability at least $7/8$ for
     arbitrarily large sample sizes $n$ (`Papers.«arxiv-2305.04852».not_thm_powerBound_disconnected_support`
     in `DisconnectedSupport.lean`).
* **Resolution**: Centering the lower sub-ball at $y_j - (r_s / 2) \bm{1}_d$ with radius $r_s / 2$
  keeps it strictly inside $[y_j - r_s \bm{1}_d, y_j]$ (`Papers.«arxiv-2305.04852».lemma_hoeffding_for_power_bound`),
  and adding `d = 1 ∨ OrdConnected (superLevelSet τ P.regFun ∩ P.marginal.support)` yields both the
  finite-sample regret bound and minimax-rate corollary in full generality
  (`Papers.«arxiv-2305.04852».thm_powerBound`, `Papers.«arxiv-2305.04852».cor_powerBound` in
  `Power.lean`).

### 3. Varying-Marginal Boundary Density Range (Lemma 22, `ISS.tex:1732–1734`)

* **Source statement**: Lemma 22 claims that the varying-marginal antichain construction belongs to
  $\mathcal{P}_{\mathrm{Reg}, d}(\tau, \theta, \gamma, \lambda)$ for every $\theta > 1$.
* **Observation**: Near the boundary of $[0, 1]^d$, intersecting $\bar{B}_\infty(x, r)$ with $[0,
  1]^d$ reduces Lebesgue volume by up to $2^{-d}$, and the reduced cell weight further scales cell
  mass, violating the lower density bound $\mu(\bar{B}_\infty(x, r)) \ge \theta^{-1} r^d$ when
  $\theta \in (1, 2)$ and $d = q = 2$
  (`Papers.«arxiv-2305.04852».not_varyingMarginalLaw_mem_classReg_of_lt_two` in `LowerBound.lean`).
* **Resolution**: Membership in `classReg` holds for $\theta \ge 4^d$
  (`Papers.«arxiv-2305.04852».lemma_antichain_distributions_properties_varyingMarginal`), and by
  monotonicity of `classReg` in $\theta$ (`\theta_1 \le \theta_2`), both Proposition 21
  (`Papers.«arxiv-2305.04852».prop_lowerBoundParametric`) and Theorem 9
  (`Papers.«arxiv-2305.04852».thm_lowerBound`) hold unconditionally for every $\theta > 1$ (adjusting
  only the $\theta$-dependent prefactor when $\theta < 4^d$).

### 4. Mixing-Measure Normalization and Exponent Convention in Classification $p$-Values (`ISS.tex:808, 2032, 2036–2038`)

* **Source statements**:
  1. Lemma 23 (`ISS.tex:2036–2038`) states conditional super-uniformity
     $\mathbb{P}_P(\check{p}_{\tau, \nu}(x, \mathcal{D}) \le \alpha \mid \mathcal{D}_X) \le
     \alpha$ for arbitrary $\tau \in \mathbb{R}$ and any measure $\nu$ supported on $[\tau, 1]$.
  2. Definitions 11 and 13 (`ISS.tex:808, 2032`) write exponent $n - \check{S}_k$ on $1 - \tau$ and
     $1 - t$, whereas the proof (`ISS.tex:2040–2050`) defines $L_k(t; z_1, \dots, z_k) = t^{s_k} (1
     - t)^{k - s_k}$.
* **Observation**: In Ville's inequality (`ISS.tex:2055`), $\mathbb{E}[\Lambda_0] = \nu([\tau, 1])$,
  requiring $\tau \in [0, 1)$ and $\nu([\tau, 1]) \le 1$. Taking $d = n = 1$, $\tau = \alpha = 1/2$,
  $\nu = 2 \delta_{1/2}$, and $P = \delta_0 \times \delta_0$ satisfies all stated hypotheses while
  yielding conditional rejection probability $1 > 1/2$
  (`Papers.«arxiv-2305.04852».not_validLocalPValClassificationGeneralisation_unbounded_measure` in
  `BoundedInference.lean`).
* **Resolution**: Adding $\tau \in [0, 1)$ and $\nu([\tau, 1]) \le 1$ restores conditional
  super-uniformity (`Papers.«arxiv-2305.04852».condSampleMeasure_pCheckGen_le_le`). Moreover, since
  $(1 - t)^{n - k} \le (1 - \tau)^{n - k}$ on $t \in [\tau, 1]$ for $k \le n$, the martingale form
  ($k - \check{S}_k$, `pCheckGen`, `pCheck`) is pointwise bounded above by the literal display form
  ($n - \check{S}_k$, `pCheckGenLiteralN`, `pCheckLiteralN`), so both satisfy conditional
  super-uniformity (`Papers.«arxiv-2305.04852».pCheckGen_le_pCheckGenLiteralN`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pCheckGenLiteralN_le_le`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pCheck_le_le`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pCheckLiteralN_le_le`).

### 5. Symmetric Conditional Errors and Conditional Medians (`ISS.tex:829`)

* **Source statement**: Following Lemma 12, the text remarks that if $\eta$ is increasing and the
  conditional distribution of $Y - \eta(X)$ given $X$ is symmetric about zero, then $P \in
  \mathcal{P}_{\mathrm{Q}, d}(1/2)$.
* **Observation**: Because $\zeta_{1/2}(x) = \inf \{y \in \mathbb{R} : P_x((-\infty, y]) \ge 1/2\}$
  returns the lower endpoint of a flat median plateau, heteroscedastic symmetric bimodal errors
  ($Y - \eta(x) = 0$ for $x < 0$ and $\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$ for $x \ge 0$,
  with increasing $\eta(x) = \frac{1}{2}\mathbf{1}_{[0, \infty)}(x)$) yield $\zeta_{1/2}(-1) = 0 >
  -1/2 = \zeta_{1/2}(1)$, so $P \notin \mathcal{P}_{\mathrm{Q}, 1}(1/2)$
  (`Papers.«arxiv-2305.04852».not_mem_classQuantile_half_of_symmetric_heteroscedastic` in
  `QuantileTreatment.lean`).
* **Resolution**: Under either homoscedastic location-shift errors
  (`Papers.«arxiv-2305.04852».mem_classQuantile_of_location_shift`) or positive mass adjacent to the
  center of symmetry ($P_x((-\infty, y]) < 1/2$ for all $y < \eta(x)$,
  `Papers.«arxiv-2305.04852».condQuantile_half_eq_regFun_of_symmetric`,
  `Papers.«arxiv-2305.04852».mem_classQuantile_half_of_symmetric`), $\zeta_{1/2} = \eta$ and $P \in
  \mathcal{P}_{\mathrm{Q}, d}(1/2)$ hold.

### 6. Flat-Plateau CDFs in Conditional Treatment Ranking (`ISS.tex:843–851`)

* **Source statement**: In Section 4.3.1, assuming $\tilde{Y} - \tilde{\eta}^\ell(x) \mid (X = x,
  T = \ell)$ has a continuous distribution function $F$ with $F(t) = 1 - F(-t)$ and $\pi(x) = 1/2$,
  the text states that $\eta^*(x) = \frac{1}{2} F(\tilde{\eta}^1(x)) + \frac{1}{2}
  F(-\tilde{\eta}^0(x)) \ge 1/2$ holds if and only if $\eta(x) = \tilde{\eta}^1(x) -
  \tilde{\eta}^0(x) \ge 0$, so $\mathcal{X}_{1/2}(\eta^*) = \mathcal{X}_0(\eta)$.
* **Observation**: By symmetry, $\eta^*(x) = \frac{1}{2} + \frac{1}{2}(F(\tilde{\eta}^1(x)) -
  F(\tilde{\eta}^0(x)))$. Monotonicity of $F$ always yields $\mathcal{X}_0(\eta) \subseteq
  \mathcal{X}_{1/2}(\eta^*)$ (`Papers.«arxiv-2305.04852».superLevelSet_zero_hteFun_subset`), but if
  $F$ is constant ($= 1/2$) on $[-1, 1]$ (for example the bimodal uniform law $\frac{1}{2}
  \mathrm{Unif}[-2, -1] + \frac{1}{2}\mathrm{Unif}[1, 2]$ with $\tilde{\eta}^1 = -1/2$ and
  $\tilde{\eta}^0 = 1/2$), then $\eta(x) = -1 < 0$ while $\eta^*(x) = 1/2$, so
  $\mathcal{X}_{1/2}(\eta^*) \ne \mathcal{X}_0(\eta)$
  (`Papers.«arxiv-2305.04852».not_superLevelSet_ipwNonnegIndicatorLaw_eq_of_flat_cdf` in
  `QuantileTreatment.lean`).
* **Resolution**: Requiring `StrictMono F` (satisfied in particular by homoscedastic Gaussian errors
  with unknown positive variance) yields $\mathcal{X}_{1/2}(\eta^*) = \mathcal{X}_0(\eta)$ and
  membership of $(X, Y^*)$ in $\mathcal{P}_{\mathrm{BddUpp}, d}(1/2)$
  (`Papers.«arxiv-2305.04852».superLevelSet_ipwNonnegIndicatorLaw_eq`,
  `Papers.«arxiv-2305.04852».ipwNonnegIndicatorLaw_mem_classBddUpp`,
  `Papers.«arxiv-2305.04852».superLevelSet_ipwNonnegIndicatorLaw_eq_of_gaussian`).

### 7. Ancestor Rejections in the Any-Parent Meijer–Goeman Bottleneck Lemma (Lemma 30, `ISS.tex:2669–2674, 2824`)

* **Source statement**: Lemma 30 asserts that if $p_{i_1^*}, p_{i_2^*} > \alpha$ and $p_i > \alpha /
  2^{q-1}$ on a subset $I'_A \subseteq I_A$ with $I_A \setminus I'_A$ an induced upper set, then
  $\mathcal{R}_\alpha^{\mathrm{MG}, \omega, \bm{v}}(\mathcal{G}(\mathcal{D}_{X, m}), \bm{p}) \cap
  I'_A = \emptyset$ for both $\omega \in \{0, 1\}$.
* **Observation**: In the any-parent variant ($\omega = 1$), step 3 of Algorithm 3 (`ISS.tex:2247`)
  rejects all DAG ancestors of any newly rejected node. If a node in the upper signal set $I_A
  \setminus I'_A$ is a leaf receiving full leaf budget and rejects, any ancestor of that leaf lying
  in $I'_A$ is rejected in step 3 even when its own $p$-value exceeds $\alpha / 2^{q-1}$
  (`Papers.«arxiv-2305.04852».not_disjoint_rMG_anyParent_counterexample` in
  `MeijerGoemanBottleneck.lean`).
* **Resolution**: Because the true $(\tau + \epsilon)$-superlevel set $U_0$ is an upper set in
  $\mathbb{R}^d$, no point in $A \setminus U_0$ can be a coordinatewise ancestor ($\succeq$) of a
  point in $U_0$. Strengthening the hypothesis from $I_A \setminus I'_A$ being upper to no node of
  $I'_A$ having an ancestor in $I_A \setminus I'_A$ restores Lemma 30 for both $\omega \in \{0, 1\}$
  (`Papers.«arxiv-2305.04852».lemma_negativeMG_problematic_setup`,
  `Papers.«arxiv-2305.04852».lemma_negativeMG_problematic_setup_subset_upper`), and setting $\delta =
  1/4$ in place of $\delta = 1/2$ at `ISS.tex:2824` (since Lemma 28 requires $\delta < 1/2$) proves
  Proposition 24 (`Papers.«arxiv-2305.04852».prop_negative_res_MG_finite_sample` in
  `MeijerGoeman.lean`) unconditionally for both $\omega \in \{0, 1\}$.

## Source & Attribution

- **Title**: *Isotonic subgroup selection*
- **Author(s)**: Manuel M. Müller, Henry W. J. Reeve, Timothy I. Cannings, Richard J. Samworth
- **Copyright**: Copyright © 2023 Manuel M. Müller, Henry W. J. Reeve, Timothy I. Cannings, Richard J. Samworth
- **Source**: https://arxiv.org/abs/2305.04852 (`arXiv:2305.04852v1`); arXiv math.ST (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

Given independent observations $\mathcal{D} = ((X_1, Y_1), \dots, (X_n, Y_n)) \sim P^n$ on
$\mathbb{R}^d \times \mathbb{R}$ with regression function $\eta(x) = \mathbb{E}_P(Y \mid X = x)$
monotone with respect to the coordinatewise order $\preccurlyeq$ and a target threshold
$\tau \in \mathbb{R}$, the isotonic subgroup selection procedure $\hat{A}^{\mathrm{ISS}}$ outputs a
data-dependent upper set $\hat{A}(\mathcal{D}) \subseteq \mathbb{R}^d$ satisfying uniform
finite-sample Type I error control
$$\mathbb{P}_P\bigl(\hat{A}(\mathcal{D}) \subseteq \mathcal{X}_\tau(\eta)\bigr) \ge 1 - \alpha$$
while minimizing the worst-case expected missed-volume regret
$\mathbb{E}_P\{\mu(\mathcal{X}_\tau(\eta) \setminus \hat{A}(\mathcal{D}))\}$.

All mathematical definitions, algorithms, lemmas, propositions, theorems, and corollaries in
Sections 1–5 and Appendices A, C, and D of `arXiv:2305.04852v1` are formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical simulation plots and empirical data
illustrations in Sections 5–6 and Appendix B (`ACTG 175` clinical trial and `Auto MPG` regression
plots, Monte Carlo runtime curves) contain no additional mathematical theorems beyond the
regularity-class monotonicity and convergence exponent formalized from Section 5
(`Papers.«arxiv-2305.04852».classReg_subset_classReg`, `Papers.«arxiv-2305.04852».regExponent`).

Where compiled statements in `ISS.tex` (`arXiv:2305.04852v1`) omit boundary or geometric hypotheses
needed for validity (such as index tie-breaking on equal covariates in Definition 2, order
connectedness of active covariate support in Theorem 7 and Corollary 8, boundary density range in
Lemma 22, sub-probability normalization $\nu([\tau, 1]) \le 1$ and $\tau \in [0, 1)$ in Lemma 23,
homoscedasticity or unique-median positivity in the Section 4.2.3 median remark, strict CDF
monotonicity in Section 4.3.1, and non-ancestor $p$-value bounds for the any-parent Meijer–Goeman
variant in Lemma 30), both an explicit counterexample theorem under standard Lean axioms and the
amended theorem together with all downstream consequences are formalized; see `## Formalization Notes` for
details.

## Module Map

### Paper Modules (`Papers/arxiv-2305.04852/`)

| Module | Contents |
|:--- |:--- |
| `DefsBase.lean` | Covariate-response laws, coordinate partial order, concomitant orderings, local Stouffer–LIL martingale $p$-value `pHat`, finite directed graphs and polyforests |
| `Defs.lean` | Induced covariate DAGs and nearest-neighbor polyforests (`inducedDAG`, `inducedWeightedDAG`), tie-breaking counterexample (`not_isDAG_literalInducedEdges_tie`), `rISS`, `issSelectionSet`, distributional classes (`classMon`, `classUpp`, `classMar`, `classReg`), `typeIControlSets` |
| `Auxiliary.lean` | Paper-facing wrappers for Appendix D: Howard et al. LIL and normal-mixture boundaries, Gaussian shift testing bounds, product total-variation subadditivity, and `logPlus` inequalities |
| `Validity.lean` | Conditional super-uniformity of `pHat` (Lemmas 1 and 13), polyforest FWER control of `rISS` (Lemma 2), and subgroup Type I error control of `issSelectionSet` over `classMon` and `classUpp` (Theorem 3) |
| `PowerBase.lean` | Margin/density impossibility propositions (Propositions 5 and 14), containment `classReg ⊆ classMar` (Proposition 6), active support packing, and paired-hypercube tube geometry (Lemma 15) |
| `UnivariatePower.lean` | Dimension-free sample-point reduction and sharp univariate regret upper bound `thm_powerBound_1d` over `classMon 1 σ ∩ classMar 1 τ β ν` (Theorem 4) |
| `TubeConcentration.lean` | Binomial Chernoff lower-cell occupancy (Lemma 16 / `lemma_chernoff_for_power_bound`), asymmetric-ball counterexample (`not_lemma_hoeffding_for_power_bound_dim_two`), and repaired uniform Stouffer–LIL concentration (`lemma_hoeffding_for_power_bound`) |
| `Power.lean` | Multivariate finite-sample regret upper bound `thm_powerBound` (Theorem 7) and optimal-subsample rate `cor_powerBound` (Corollary 8) |
| `DisconnectedSupport.lean` | Two-component diagonal support counterexample `not_thm_powerBound_disconnected_support` showing `OrdConnected` active support is indispensable in Theorem 7 and Corollary 8 for $d \ge 2$ |
| `LowerBoundBase.lean` | Grid-cell partitions of $[0, 1]^d$, Dilworth-style central slice antichain of size $\ge q^{d-1}/d$, and upper-grid partition lemma (Lemma 18) |
| `AntichainLowerBound.lean` | Antichain hypercube laws (`antichainLaw`), membership in `classMon ∩ classReg` (Lemma 20), conditional quantile coupling reduction, and $\alpha$-dependent minimax lower bound `prop_lowerBound_alpha_multivariate` (Proposition 19) |
| `LowerBound.lean` | Varying-marginal hypercube laws (`varyingMarginalLaw`), boundary counterexample (`not_varyingMarginalLaw_mem_classReg_of_lt_two`), amended Lemma 22, Proposition 21 (`prop_lowerBoundParametric`), and minimax lower bound `thm_lowerBound` (Theorem 9) |
| `Extensions.lean` | General Borel `pValSelectionSet` Type I error engine, normal-mixture local $p$-value `pTilde`, boundary inversion, and `issTildeSelectionSet` validity (Section 4.1) |
| `GaussianInference.lean` | Finite-product Ville maximal inequality (`mul_measure_pi_exists_ge_le`), Gaussian classes `classNormal` and `classNormalUpp`, unknown-variance local $p$-value `pBar`, Lemma 10 (`condSampleMeasure_pBar_le_le`), and `issBarSelectionSet` (Section 4.2.1) |
| `BoundedInference.lean` | Bounded classes `classBdd` and `classBddUpp`, Hoeffding inclusions, `incompleteBeta`, `pCheck` and `pCheckGen` (plus `n - \check{S}_k` variants), unnormalized-measure counterexample, amended Lemmas 11 and 23, and `issCheckSelectionSet` (Section 4.2.2) |
| `QuantileTreatment.lean` | Conditional quantiles `condQuantile` and `classQuantile`, Lemma 12 (`condSampleMeasure_pHat_quantile_le_le`, `condSampleMeasure_pCheck_quantile_le_le`), symmetric-median counterexample and repairs, HTE inverse propensity weighting `ipwLaw` (`regFun_ipwLaw`), conditional treatment ranking `ipwNonnegIndicatorLaw` (flat-CDF counterexample and strict-CDF theorem), and `classReg_subset_classReg` / `regExponent` (Sections 4.2.3, 4.3, 5) |
| `MeijerGoemanDefs.lean` | Topological-order-invariant Meijer–Goeman budget propagation (`mgBudget`) and DAG rejection `rMG` for $\omega \in \{0, 1\}$ (Algorithm 3), `mgSelectionSet`, `upperHullControlSets`, and bottleneck law `mgLaw` (Lemma 25) |
| `MeijerGoemanBottleneck.lean` | Any-parent disjointness counterexample (`not_disjoint_rMG_anyParent_counterexample`), ancestor-repaired bottleneck Lemma 30 (`lemma_negativeMG_problematic_setup`), and `mgSelectionSet` Type I error control |
| `MeijerGoemanConcentration.lean` | Grid-atom occupancy Chernoff bound (Lemma 26), bottleneck $p$-value anticoncentration (Lemma 27), superlevel slice Chernoff bound (Lemma 28), and uniform strip anticoncentration (Lemma 29) |
| `MeijerGoeman.lean` | $m$-point upper-hull minimax lower bound `prop_lowerBound_m` (Proposition 31) and finite-sample suboptimality `prop_negative_res_MG_finite_sample` of `mgSelectionSet` (Proposition 24) |

 Umbrellas: `Papers/arxiv-2305.04852.lean` re-exports all twenty modules above. Supporting
 paper-independent results are provided in
 `PaperLib.InformationTheory.KullbackLeibler.GaussianShiftTesting`,
 `PaperLib.Probability.Coupling.ConditionalQuantile`, and
 `PaperLib.Statistics.Sequential.SubgaussianMixture`.

## Source Correspondence

| Source Item (`ISS.tex`, `arXiv:2305.04852v1`) | Lean Declaration(s) in `Papers.«arxiv-2305.04852»` |
|:--- |:--- |
| Definition 1 | `lowerIndices`, `lowerCount`, `orderedLowerIndex`, `martingaleSum`, `issLILBoundary`, `pHat` |
| Definition 2 | `covLexLt`, `inducedEdges`, `inducedDAG`, `inducedPolyforestEdges`, `inducedWeightedDAG`, `not_isDAG_literalInducedEdges_tie` |
| Definition 3 | `DAGTestingProcedure`, `IsValidDAGTestingProcedure` |
| Algorithm 1 | `rISSBudget`, `rISSStep`, `rISS` |
| Algorithm 2 | `issSelectionSet` |
| Definition 4 | `classMon`, `classUpp` |
| Lemma 1 & Lemma 13 | `lemma_validLocalPValStouffer`, `lemma_validLocalPValStoufferGeneralised` |
| Definition 6 | `IsGLower`, `IsGConsistent`, `ControlsFWER` |
| Lemma 2 | `lemma_sparseMG_valid` |
| Theorem 3 | `thm_validSelectionSet`, `thm_validSelectionSet_classUpp` |
| Definition 7 & 1D Example | `classMar`, `mem_classMar_of_unitCubeUnif_dim_one` |
| Theorem 4 | `thm_powerBound_1d` |
| Proposition 5 | `prop_maxMinNegativeResultMultivariateNoDensityBound` |
| Proposition 14 | `prop_gaussianTestingMonoNotEnough` |
| Definition 8 | `classReg` |
| Proposition 6 | `prop_containment` |
| Lemma 15 | `lemma_geomLemmaForPowerBound` |
| Lemma 16 | `lemma_chernoff_for_power_bound` |
| Lemma 17 | `not_lemma_hoeffding_for_power_bound_dim_two`, `lemma_hoeffding_for_power_bound` |
| Theorem 7 & Corollary 8 | `not_thm_powerBound_disconnected_support`, `thm_powerBound`, `cor_powerBound` |
| Lemma 18 | `lemma_partition`, `exists_antichain_grid_card_ge` |
| Proposition 19 & Lemma 20 | `prop_lowerBound_alpha_multivariate`, `antichainLaw_mem_classMon_inter_classReg` |
| Proposition 21 & Lemma 22 | `prop_lowerBoundParametric`, `not_varyingMarginalLaw_mem_classReg_of_lt_two`, `lemma_antichain_distributions_properties_varyingMarginal` |
| Theorem 9 | `thm_lowerBound` |
| Definition 9 | `pTildeTerm`, `pTilde`, `condSampleMeasure_pTilde_le_le`, `issTildeSelectionSet` |
| Definition 10 & Lemma 10 | `classNormal`, `classNormalUpp`, `sigmaHat0Sq`, `meanResp1`, `sigmaHat1Sq`, `pBar`, `condSampleMeasure_pBar_le_le`, `issBarSelectionSet` |
| Definitions 11 & 13, Lemmas 11 & 23 | `classBdd`, `classBddUpp`, `pCheck`, `pCheckLiteralN`, `pCheckGen`, `pCheckGenLiteralN`, `not_validLocalPValClassificationGeneralisation_unbounded_measure`, `condSampleMeasure_pCheckGen_le_le`, `condSampleMeasure_pCheck_le_le`, `issCheckSelectionSet` |
| Definition 12 & Lemma 12 | `CovariateResponseLaw.condQuantile`, `classQuantile`, `condQuantileIndicatorSample`, `condSampleMeasure_pHat_quantile_le_le`, `condSampleMeasure_pCheck_quantile_le_le`, `not_mem_classQuantile_half_of_symmetric_heteroscedastic`, `mem_classQuantile_half_of_symmetric` |
| Section 4.3 & Section 4.3.1 | `HTELaw`, `ipwResponse`, `ipwLaw`, `regFun_ipwLaw`, `ipwNonnegIndicatorLaw`, `regFun_ipwNonnegIndicatorLaw_eq`, `not_superLevelSet_ipwNonnegIndicatorLaw_eq_of_flat_cdf`, `superLevelSet_ipwNonnegIndicatorLaw_eq` |
| Section 5 | `classReg_subset_classReg`, `regExponent` |
| Algorithm 3 & Proposition 24 | `mgBudget`, `rMG`, `mgSelectionSet`, `lemma_negativeMG_distribution`, `lemma_negativeMG_chernoff`, `lemma_negativeMG_grid_pvalues`, `lemma_negativeMG_chernoff_superlevelset`, `lemma_negativeMG_uniform`, `not_disjoint_rMG_anyParent_counterexample`, `lemma_negativeMG_problematic_setup`, `prop_lowerBound_m`, `prop_negative_res_MG_finite_sample` |
| Appendix D | `howard_uniform_bound_lil`, `howard_uniform_bound_nm`, `lemma_gaussianTesting`, `cor_gaussianTesting2`, `lemma_tvProductMeasure_a`, `lemma_tvProductMeasure_b`, `logPlus_mul_le`, `log_le_logPlus_log_add`, `logPlus_le_rpow_div` |
