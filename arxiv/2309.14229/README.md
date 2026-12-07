# On the Expressive Power of Mod-$p$ Linear Forms on the Boolean Cube (`arXiv:2309.14229v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Karam's paper *"On the expressive power of mod-$p$ linear forms on
the Boolean cube"* (`arXiv:2309.14229v1`).

## Formalization Notes

All main theorems and propositions of `arXiv:2309.14229v1` hold under standard Lean axioms. Below we
record four minor local statement or intermediate-display discrepancies encountered while
formalizing `main.tex` (`arXiv:2309.14229v1`), together with the
amended statements and compiling Lean counterexamples in `namespace Papers.arxiv_2309_14229`.

### 1. Density Bound in the Bounded-Support Zero-Subcube Example (`arXiv:2309.14229v1`, Section 1.3, `main.tex` lines 226–232)

- **Source text**: For an arbitrary integer $k \ge 1$ and each $k$-element subset $I \subseteq [n]$,
  the subcube $\mathcal{A}_I = \{x \in \{0, 1\}^n : \forall i \in I,\, x_i = 0\}$ is stated to have
  density at least $2^{-(p - 1)}$ inside $\{0, 1\}^n$ by appealing to Proposition 2.2
  (`main.tex` line 301).
- **Observation**: The subcube $\mathcal{A}_I$ is cut out by $k$ independent coordinate equations
  (rather than a single mod-$p$ equation when $k \ge p$) and has exact density $2^{-k}$
  (`subsetDensity_zeroSubcube`). Thus the lower bound $2^{-(p - 1)} \le \delta(\mathcal{A}_I)$ holds
  for $k \le p - 1$ (`inv_two_pow_pred_le_subsetDensity_zeroSubcube`) and fails whenever $k \ge p$,
  whereas the separation inequality $\mathbb{P}_{\mathcal{A}_I}(\varphi_I = 0) -
  \mathbb{P}_{\mathcal{A}_J}(\varphi_I = 0) \ge 1/2$ holds unconditionally for all $k \ge 1$ and
  distinct $k$-subsets $I \neq J$ (`half_le_subsetProb_zeroSubcube_sub`).
- **Counterexample in `Examples.lean`**: `not_inv_two_pow_pred_le_subsetDensity_zeroSubcube` (and
  concrete witness `not_inv_two_pow_pred_le_subsetDensity_zeroSubcube_fin_four` for $p = 3$,
  $k = 3$, $n = 4$, $I = \{0, 1, 2\}$, where $\delta(\mathcal{A}_I) = 1/8 < 1/4 = 2^{-(3 - 1)}$).

### 2. Conditioning Argument on the Left-Hand Side of the Markov Inequality Display (`arXiv:2309.14229v1`, Section 2.2, `main.tex` line 318)

- **Source text**: Immediately after writing $\mathbb{J}(X \mid Y) = \mathbb{E}_{y \sim Y}
  \mathbb{J}(X \mid Y = y)$, the Markov inequality display in Section 2.2 prints
  $\mathbb{J}(X) \ge \mathbb{P}[Y = y]\,\mathbb{J}(X \mid Y = y)$ (omitting $\mid Y$ on the
  left-hand side).
- **Observation**: Since conditioning increases negentropy ($\mathbb{J}(X \mid Y) \ge \mathbb{J}(X)$),
  Markov's inequality on $\mathbb{J}(X \mid Y) = \sum_y \mathbb{P}[Y = y]\,\mathbb{J}(X \mid Y = y)$
  yields $\mathbb{J}(X \mid Y) \ge \mathbb{P}[Y = y]\,\mathbb{J}(X \mid Y = y)$ (which is the form
  subsequently used in Section 3.1, line 436, and Section 3.3, line 541). The unconditioned
  inequality fails when $X$ is individually uniform while determined by $Y$.
- **Amended statement & counterexample in `SubsetNegentropy.lean`**:
  `mul_subsetNegentropy_cond_le_condNegentropy` and
  `mul_subsetFamilyNegentropy_cond_le_subsetFamilyCondNegentropy` prove the conditioned inequality;
  `exists_fin_one_bool_markov_unconditional_counterexample` refutes the unconditioned display on
  $\{0, 1\}^1$ with $X = Y = x_0$ ($\mathbb{J}(X) = 0 < \frac{1}{2}\log 2 =
  \mathbb{P}[Y = 0]\,\mathbb{J}(X \mid Y = 0)$).

### 3. Intermediate Conditioning Set in the Proof of Proposition 3.1 (`arXiv:2309.14229v1`, Section 3.1, `main.tex` lines 432–436)

- **Source text**: In the proof of Proposition 3.1,
  for $T \subseteq \mathcal{F}$ with $|T| \le k$ and $I = I_{\mathcal{A}} = I_{\mathcal{B}}$, the
  intermediate calculation applies Lemma 2.5 directly to the pair
  $(T \setminus I, I)$ to bound $\mathbb{J}_{\mathcal{A}}(T \setminus I \mid I) \le 2 k \eta$.
- **Observation**: Lemma 2.5 requires $|T_1| + |U| \le k$, whereas
  $|I|$ can exceed $k$ even when $|T| \le k$. Replacing the decomposition on $I$ by the intersection
  $I' = T \cap I$ gives $|T \setminus I| + |T \cap I| = |T| \le k$ and $\mathrm{TV}_{\mathcal{A},
  \mathcal{B}}(T \cap I) \le \mathrm{TV}_{\mathcal{A}, \mathcal{B}}(I) \le \eta$ by data processing,
  so Proposition 3.1 itself holds verbatim without
  any change to its hypotheses or conclusion (`subsetTV_le_of_eq_irreducibleSupport`).
- **Counterexample to the intermediate inequality in `CloseDistributions.lean`**:
  `exists_irreducibleSupport_condNegentropy_gt` constructs a concrete subset of $\{0, 1\}^5$ at
  $k = 2$ where $|T| = 1 \le 2$, $|I| = 4 > 2$, and $\mathbb{J}_{\mathcal{A}}(T \setminus I \mid I)
  = \log 2 > 4\eta = 2 k \eta$ for all $\eta \in (0, (\log 2)/4)$.

### 4. Type of the Density Constant $A$ in Proposition 3.5 (`arXiv:2309.14229v1`, Section 3.3, `main.tex` line 567)

- **Source text**: Proposition 3.5 introduces `positive
  integers A, C > 0` and states $|Q| \ge A s$, whereas its proof (`main.tex` lines 586–588) and
  Theorem 1.7 (`main.tex` line 253, $c_\omega > 0$ with $|Q| \ge
  c_\omega s$) construct a positive real density factor $A = (\varepsilon'/B)^B
  (\varepsilon''/C)^C (\eta / p^C)^{p^C} \in (0, 1]$ (equivalently $|Q| \ge s / A_{\mathrm{inv}}$
  for a positive integer $A_{\mathrm{inv}} \ge 1$).
- **Amended statements & counterexample in `OverlapBoundedBelow.lean`**:
  `exists_set_Q_for_overlap` proves Proposition 3.5 for a
  positive real constant `0 < A_real : ℝ` with `A_real * s ≤ #Q` (and
  `exists_set_Q_for_overlap_nat_div` gives `1 ≤ A_inv : ℕ` with `s / A_inv ≤ #Q`);
  `not_exists_pos_nat_mul_set_Q_for_overlap` shows on $\{0, 1\}^1$ ($p = 2, m = 2, s = 2$,
  $\mathcal{A}_0 = \{0\}, \mathcal{A}_1 = \{1\}$, $\delta = 1/2, \eta = 1/4, \alpha = 1/2,
  \varepsilon = 1/8$) that no positive integer $A \ge 1$ can satisfy $|Q| \ge A s$.

## Source & Attribution

- **Title**: *On the expressive power of mod-$p$ linear forms on the Boolean cube*
- **Author(s)**: Thomas Karam
- **Copyright**: Copyright © 2023 Thomas Karam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.14229 (`arXiv:2309.14229v1`); arXiv `math.CO` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, lemmas, propositions, theorems, and separation examples of
`arXiv:2309.14229v1` are formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms. All
paper-specific declarations reside inside `namespace Papers.arxiv_2309_14229` and are stated on
canonical types (`Finset (Fin n → Bool)`, `(Fin n → ZMod p) →ₗ[ZMod p] ZMod p`, `PMF`, and
`MeasureTheory.Measure`).

The main results establish quantitative Ramsey-type bounds on how well distributions of modulo-$p$
linear forms can simultaneously separate dense subsets $\mathcal{A}_1, \dots, \mathcal{A}_s \subseteq
\{0, 1\}^n$ (each of density at least $\delta > 0$):

1. **Bounded-coordinate close distributions** (`exists_subfamily_diam_le_of_depends_on_le`): for a
   superpolynomial number $s$ of $\delta$-dense subsets and sufficiently large $n$, there is a
   subfamily $S \subseteq [s]$ of size at least $s / (n + 1)^{c_{\mathrm{TV}}(\delta, \nu, k)}$ on
   which every function depending on at most $k$ coordinates has total-variation diameter at most
   $\nu$.
2. **Almost positive correlations for all mod-$p$ linear forms** (`almost_positive_correlations`):
   for every prime $p$, integer $m \ge 2$, and $\delta, \nu, \varepsilon > 0$, there exists
   $C_{\mathrm{cor}}(\delta, \nu, \varepsilon, p, m) > 0$ such that every family of $s \ge 1$
   subsets of $\{0, 1\}^n$ of density at least $\delta$ contains a subfamily $R \subseteq [s]$ of
   size at least $s / (n + 1)^{C_{\mathrm{cor}}}$ on which at least $(1 - \varepsilon)|R|^m$ of the
   $m$-tuples $(i_1, \dots, i_m) \in R^m$ satisfy
   $\mathrm{cor}_{\mathcal{A}_{i_1}, \dots, \mathcal{A}_{i_m}}(\varphi) \ge -\nu$ simultaneously
   for all mod-$p$ linear forms $\varphi$.
3. **Dimension-free positive overlap for all mod-$p$ linear forms** (`overlap_bounded_below`): for
   every prime $p$, integer $m \ge 2$, and $\delta, \nu, \varepsilon > 0$, there exists a
   dimension-independent constant $c_\omega(\delta, \nu, \varepsilon, p, m) > 0$ such that every
   family of $s \ge 1$ subsets of $\{0, 1\}^n$ of density at least $\delta$ contains a subfamily
   $Q \subseteq [s]$ of size at least $c_\omega s$ on which at least $(1 - \varepsilon)|Q|^m$ of
   the $m$-tuples in $Q^m$ satisfy
   $\omega_{\mathcal{A}_{i_1}, \dots, \mathcal{A}_{i_m}}(\varphi) \ge 2^{-(m + 1)(p - 1)} - \nu$
   simultaneously for all mod-$p$ linear forms $\varphi$.
4. **Sharpness counterexamples** (`Examples.lean`): exponential families without close
   distributions (`p = 2` hyperplanes and block-constant mod-$p$ forms for general primes $p$),
   zero-subcube polynomial separation for bounded-support forms, and pairwise negative correlation
   $2^{-(p - 1)} - 1 / p < 0$ for linear-in-$n$ families when $p \ge 3$.

## Module Structure

### Shared Prerequisites in `PaperLib`

- `PaperLib/Combinatorics/BooleanFunction/BooleanCube.lean`: Boolean-to-`ZMod p` cube embeddings,
  cube counting probabilities, uniform and subset probability measures, coordinate linear forms, and
  support-distance balls.
- `PaperLib/Combinatorics/BooleanFunction/LinearForms.lean`: Fourier character-sum decay and
  equidistribution of well-separated $k$-tuples of mod-$p$ linear forms
  (Proposition 2.1), multilinear polynomial reduction, and
  the $0$ vs. $2^{-k(p - 1)}$ nonzero probability dichotomy
  (Proposition 2.2).
- `PaperLib/Combinatorics/SetFamily/IteratedBallCover.lean`: set and metric-entropy common
  element lemmas (Lemma 2.8) and iterated common-core / $3r$-ball covering
  extractions.
- `PaperLib/InformationTheory/Entropy/Negentropy.lean`: discrete, conditional, and subset
  negentropy, Kullback–Leibler and Pinsker bounds, chain rules, conditional Markov fiber bounds, and
  quantitative quadratic equidistribution.

### Paper Modules (`Papers/arxiv_2309_14229/`)

- `Proximity.lean`: Section 1.2 proximity functionals (`pmfTV`, `pmfDiam`, `pmfCor`, `pmfOverlap`)
  and their Boolean-cube subset counterparts (`subsetTV`, `subsetDiam`, `subsetCor`,
  `subsetOverlap`).
- `ProximityHierarchy.lean`: Section 1.2 uniform-all-but-one estimates, centered-product
  counterexample on `ZMod 3`, the four-level qualitative and quantitative proximity hierarchy, and
  probability-simplex $\ell^1$-covering pigeonhole lemmas.
- `Examples.lean`: Section 1.1 probabilistic dependence of linearly independent mod-$p$ forms
  (`linearIndependent_conditioning_drop`, `linearIndependent_conditioning_drop_zmod_three`) and
  Section 1.3 counterexamples (`exists_exp_family_zmod_two_hyperplanes`,
  `exists_exp_family_no_close_distributions`, zero-subcube bounded-support separation, and odd-prime
  negative-correlation families).
- `SubsetNegentropy.lean`: Section 2.2 subset entropy and negentropy for heterogeneous function
  families, low-negentropy approximate equidistribution
  (Lemma 2.3), and conditional Markov fiber
  inequalities (Markov inequality display in Section 2.2).
- `Irreducible.lean`: Section 2.2 irreducible subfamilies (Definition 2.4), the
  3-coordinate parity benchmark, low conditional negentropy outside the irreducible support
  (Lemma 2.5), and Erdős–Rado sunflower cardinality bounds
  (Proposition 2.6).
- `BiasedForms.lean`: Section 2.3 bounded support-ball covering of biased mod-$p$ linear forms on
  dense cube subsets (`exists_supportBall_cover_biased_linearForms`, Proposition 2.7).
- `CloseDistributions.lean`: Section 3.1 distributional proximity via shared irreducible supports
  (Proposition 3.1), bounded-irreducible-family extraction
  (Proposition 3.2), and bounded-coordinate close distributions
  (Proposition 1.3).
- `AlmostPositiveCorrelations.lean`: Section 3.2 structural extraction
  (Proposition 3.3) and main correlation theorem
  (`almost_positive_correlations`, Theorem 1.6).
- `OverlapCore.lean`: Section 3.3 lower bound on distributional overlap inside $r$-balls around
  $\Phi$ (`exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset`,
  Proposition 3.4).
- `OverlapBoundedBelow.lean`: Section 3.3 dimension-free structural extraction
  (`exists_set_Q_for_overlap`, Proposition 3.5) and main overlap theorem
  (`overlap_bounded_below`, Theorem 1.7).

See `## Formalization Notes` for minor statement discrepancies and formalization notes recorded with compiling
counterexamples.
