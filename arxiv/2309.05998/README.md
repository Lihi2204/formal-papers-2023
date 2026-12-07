# Ancestral Reproductive Bias in Continuous-Time Branching Trees under Various Sampling Schemes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Lukas Igelbrink and Jasper Ischebeck, *Ancestral reproductive bias in
continuous-time branching trees under various sampling schemes* (`arXiv:2309.05998v2`, J. Math. Biol.
89, 11 (2024)), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s.

## Formalization Notes

The notes below record minor mathematical statement discrepancies and scope clarifications relative
to the compiled LaTeX source `II.tex` of Jan Lukas Igelbrink and Jasper Ischebeck, *Ancestral
reproductive bias in continuous-time branching trees under various sampling schemes*
(`arXiv:2309.05998v2`, DOI `10.1007/s00285-024-02105-9`), together with compiling counterexamples
and amended formulations verified under standard Lean axioms.

### 1. Normalization Denominator in the Conditional Density of $S$ (`II.tex:183`, Section 2)

- **Compiled source statement**: In Section 2 (`II.tex:183`), the
  conditional density of the largest marker $S$ given $\{N_T > 0\}$ is written as
  $$\frac{F_T'(s)}{1 - F_t(0)}.$$
- **Discrepancy and repair**: Because $S$ is the maximum marker among individuals alive at horizon
  $T$ (and does not depend on the intermediate time $t$), the conditioning event is $\{N_T > 0\}$
  with probability $\mathbf{P}(N_T > 0) = 1 - F_T(0)$, matching Equation (2.2) (`II.tex:180`).
  In `Papers/arxiv_2309_05998/UniformRateBias.lean`,
  `Papers.arxiv_2309_05998.cond_bhUnifMaxMarker_pos` proves the conditional density formula with
  denominator `1 - bhPGF ν μ T 0`.
- **Compiling counterexample**:
  `Papers.arxiv_2309_05998.rateBias_density_denom_ne_counterexample`
  (`Papers/arxiv_2309_05998/ErrataCounterexamples.lean`) exhibits the Bellman–Harris process with
  supercritical binary offspring distribution $\nu = \frac{1}{4}\delta_0 + \frac{3}{4}\delta_2$
  (`binaryOffspringMeasure (1 / 4) 0 (3 / 4)`), deterministic lifetime $\mu = \delta_1$
  (`Measure.dirac 1`), $t = 0$, and $T = 1$, where $1 - F_0(0) = 1 \neq \frac{3}{4} = 1 - F_1(0)$
  and $\int_0^1 \frac{F_1'(s)}{1 - F_0(0)}\,\mathrm{d}s = \frac{3}{4} \neq 1$.

### 2. Renewal Survival Boundary Inequalities (`II.tex:257, 292, 304, 312, 328, 348`, Sections 4–6)

- **Compiled source statements**:
  - In the induction step of Section 4 (`II.tex:257`), Theorem 5.1 (`II.tex:292`, `304`, `328`),
    and Theorem 6.1 (`II.tex:348`), the renewal survival event for $j$ reproduction events up to
    horizon $T$ (or $T - t_1$) is written with a non-strict upper inequality $\tau_{j+1} \ge T$
    (or $\tau_j' \ge T - t_1$ at `II.tex:257`), whereas Section 2 (`II.tex:166`) and the $j = 0$
    step of Section 4 (`II.tex:240`) write $\tau_{j+1} > T$ and $\mu((T, \infty))$.
  - At `II.tex:312` (the $j = 0$ case in the proof of Theorem 5.1), the survival probability is
    written $\mathbf{P}(\tau_1 \le T)$ instead of $\mathbf{P}(\tau_1 > T)$.
- **Discrepancy and repair**: Because $(N_t)_{t \ge 0}$ is right-continuous with left limits
  (`II.tex:161`), an individual born at time $B_u$ with lifetime $\xi_u$ is alive at time $T$ if
  and only if $B_u \le T < B_u + \xi_u$, corresponding to the strict renewal slice
  `Papers.arxiv_2309_05998.bhRenewalSlice T j` ($\tau_j \le T < \tau_{j+1}$). Whenever $\mu$ has
  an atom at $T$, the weak inequality $\tau_{j+1} \ge T$ includes the boundary $\{\tau_{j+1} = T\}$
  where the individual has already died, and $\mathbf{P}(\tau_1 \le T)$ at `II.tex:312` is the
  complement of the $j = 0$ survival event $\mathbf{P}(\tau_1 > T)$. All main lineage theorems in
  `UniformAncestral.lean`, `ConditionedMarker.lean`, and `GeigerSampling.lean` are stated and
  proved on `bhRenewalSlice T j`.
- **Compiling counterexamples**:
  - `Papers.arxiv_2309_05998.dirac_one_renewal_boundary_counterexample`
    (`Papers/arxiv_2309_05998/ErrataCounterexamples.lean`) shows at $\nu = \frac{1}{4}\delta_0 +
    \frac{3}{4}\delta_2$, $\mu = \delta_1$, and $T = 1$ that $\mathbf{P}(\tau_1 \le 1) =
    \mathbf{P}(\tau_1 \ge 1) = 1$, while the $j = 0$ renewal slice has mass
    $\mathbf{P}(\tau_1 > 1) = 0$, matching
    $\mathbf{P}(N_1 > 0, J = 0) = 0$.
  - `Papers.arxiv_2309_05998.bhMarkedCampbell_dirac_one_zero_counterexample`
    (`Papers/arxiv_2309_05998/ConditionedMarker.lean`) witnesses the same boundary at $\mu = \delta_1$,
    $T = 1$, $j = 0$ for the marked Campbell measure.

### 3. Left-Sibling Range $k_i = 0$ in Theorem 6.1 (`II.tex:345`, Section 6)

- **Compiled source statement**: Theorem 6.1 (`II.tex:345`) states the joint lineage law for
  $k_i \in \{1, \ldots, \ell_i - 1\}$.
- **Discrepancy and repair**: When the surviving child at reproduction event $i$ receives the
  smallest marker among its $\ell_i$ siblings (as depicted in Figure 3,
  `figures/geiger.tikz`, and covered by Lemma 6.2 `II.tex:363` for
  $0 \le k < \ell$), one has $K_i = 0$, which occurs with positive probability
  $\mathbf{P}(N_{T - t_i} > 0) > 0$. In `Papers/arxiv_2309_05998/GeigerSampling.lean`,
  `Papers.arxiv_2309_05998.measure_bhGeiger_lineage_eq` proves the joint lineage formula of
  Theorem 6.1 for all `k i < ℓ i` (and `measure_bhGeiger_lineage_eq_of_one_le` records the
  restriction `1 ≤ k i ∧ k i ≤ ℓ i - 1`).
- **Compiling witness**: `Papers.arxiv_2309_05998.exists_bhGeiger_witness`
  (`Papers/arxiv_2309_05998/GeigerSampling.lean`) proves on $\nu = \frac{1}{4}\delta_0 +
  \frac{3}{4}\delta_2$, $\mu = \delta_1$, $T = 2$ that the joint event with $(k_1, k_2) = (0, 0)$
  has strictly positive mass $\frac{9}{16} > 0$ (and $(k_1, k_2) = (1, 0)$ has mass
  $\frac{9}{64} > 0$).

### 4. Formalization Notes on Implicit Notation (`II.tex:191-195`, `II.tex:317`)

- **Discrete-time generation count (`II.tex:191-195`, Section 2)**: For deterministic unit
  lifetimes $\mu = \delta_1$ at $T = n \in \mathbb{N}$, Equation (2.1) (Theorem 2.1) specializes to
  fixed length $J = n$, which is left implicit on the left-hand side of `II.tex:193`.
  `Papers.arxiv_2309_05998.ae_length_bhUnifPicked_dirac_one` (`UniformRateBias.lean`) proves that
  `(bhUnifPicked n ω).length = n` holds almost surely on `{0 < bhPopSize ω.1 n}`, and
  `measure_bhUnif_dirac_one_natCast` proves the resulting product formula.
- **Disjoint point-measure decomposition (`II.tex:317`, Section 5)**: In `II.tex:317`, the formal
  differential identity $\mathbf{1}_{\{\exists\,\mathrm{marker} \in \mathrm{d}s\}} =
  \sum_{k=1}^{\ell_1} \mathbf{1}_{\{\mathcal{U}_k \cap \mathrm{d}s \neq \emptyset\}}$ is
  formalized directly via atomic point-measure addition `bhMarkerPointMeasure` on standard Borel
  marker spaces in `Papers/arxiv_2309_05998/ConditionedMarker.lean`.

### 5. Rate-Bias Stabilization Scope (`II.tex:187`, Section 2)

- **Compiled source statement**: Following the exponential-lifetime (`μ = Exp(r)`) discussion of
  Equation (2.2), `II.tex:187` remarks that in the critical and supercritical case, for fixed
  $u < T$ and $\ell \in \mathbb{N}$, $B(T - u, T, \ell) \to 1$ as $T \to \infty$ because $S \to 1$
  in probability.
- **Formalized theorems and general-$\mu$ critical boundary**:
  In `Papers/arxiv_2309_05998/ErrataCounterexamples.lean`, this stabilization is proved:
  1. For **all** general non-explosive Bellman–Harris lifetime distributions $\mu$ whenever $S \to 1$
     in probability on $\{N_T > 0\}$ (`tendsto_bhRateBias_atTop_of_tendsto_survival_ratio`);
  2. Unconditionally in the **supercritical** case (`[IsSupercriticalOffspring ν]`,
     `offspringMean ν * μ.real {0} < 1`) for **all** general Bellman–Harris lifetime distributions
     $\mu$ (`tendsto_bhRateBias_atTop_of_isSupercriticalOffspring`, specializing to
     `tendsto_bhRateBias_nnrealExpMeasure_atTop`);
  3. Unconditionally (with no second-moment assumption on $\nu$) in the **non-degenerate critical**
     case (`[IsCriticalOffspring ν]`, `ν.real {1} < 1`) both for exponential lifetimes
     $\mu = \mathrm{Exp}(r)$ (`tendsto_bhRateBias_nnrealExpMeasure_atTop_of_isCriticalOffspring`)
     and for discrete-time Galton–Watson lifetimes $\mu = \delta_1$
     (`tendsto_bhRateBias_dirac_one_atTop_of_isCriticalOffspring`).
  4. Under heavy-tailed infinite-mean lifetime distributions (e.g. $\mu((T, \infty)) \sim
     T^{-\alpha}$ with $\alpha \in (0, 1)$), a critical Bellman–Harris population conditioned on
     $\{N_T > 0\}$ converges to a non-degenerate finite Sibuya limit rather than diverging to $\infty$,
     so $S \not\to 1$ in probability and $B(T - u, T, \ell) \not\to 1$ unconditionally without
     moment/tail hypotheses on $\mu$ (Goldstein-type critical renewal theory).

## Source & Attribution

- **Title**: *Ancestral reproductive bias in continuous time branching trees under various sampling schemes*
- **Author(s)**: Jan Lukas Igelbrink, Jasper Ischebeck
- **Copyright**: Copyright © 2023 Jan Lukas Igelbrink, Jasper Ischebeck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.05998 (`arXiv:2309.05998v2`); DOI: https://doi.org/10.1007/s00285-024-02105-9; J. Math. Biol. 89, 11 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper gives unified probabilistic proofs, via random marker assignments on Ulam–Harris trees,
of the joint law of reproduction times $(T_1, \ldots, T_J)$ and offspring sizes $(L_1, \ldots, L_J)$
along the ancestral lineage of an individual alive at time $T$ in a general Bellman–Harris branching
process (`ProbabilityTheory.bhTreeMeasure`) under three sampling schemes:

1. **Uniformly chosen alive individual (`Sections 2–4`)**: Assigning i.i.d. $\mathrm{Unif}[0, 1]$
   markers to all individuals alive at time $T$ and selecting the argmax realizes a uniform draw
   from the surviving population whose maximal marker $S$ plays the role of the generating-function
   parameter $s \in [0, 1]$ (`measure_bhUnif_lineage_eq`). Integrating over $s$ yields the biased
   compound renewal mixture (`cond_bhUnif_lineage_marginal_eq`), the ancestral rate bias
   $B(t, T, \ell)$ (`bhRateBias`), its asymptotic stabilization $B(T - u, T, \ell) \to 1$ as
   $T \to \infty$ (`tendsto_bhRateBias_atTop_of_isSupercriticalOffspring`,
   `tendsto_bhRateBias_nnrealExpMeasure_atTop_of_isCriticalOffspring`,
   `tendsto_bhRateBias_dirac_one_atTop_of_isCriticalOffspring`, and
   `tendsto_bhRateBias_atTop_of_tendsto_survival_ratio`), the exponential Cox-process specialization
   (`μ = \mathrm{Exp}(r)`: `measure_bhUnif_lineage_nnrealExpMeasure`,
   `cond_bhUnif_lineage_marginal_nnrealExpMeasure`, `bhRateBias_mul_exp_rate_eq_integral_cond`),
   and the discrete-time Galton–Watson ($\mu = \delta_1$) specialization.
2. **Conditioning on a prescribed marker value (`Section 5`)**: For general markers in a standard
   Borel space $E$ satisfying identical tree-independent marginals $\nu$ (`IsTreeIndependentMarker`,
   `(M1)`) and almost-sure pairwise distinctness (`HasPairwiseDistinctAliveMarkers`, `(M2)`),
   disintegrating the marked-tree Campbell measure (`bhMarkedCampbell`) shows that the conditional
   lineage law given an individual at time $T$ has marker $s$ is unbiased
   (`condKernel_bhMarkedCampbell_eq`) and specializes to a time-homogeneous Poisson process of rate
   $r \sum_\ell \ell p_\ell$ when $\mu = \mathrm{Exp}(r)$
   (`condKernel_bhMarkedCampbell_nnrealExpMeasure_eq`). A correlated branching Brownian motion
   process (`bbmPos` on `bbmMeasure`) is constructed explicitly to verify `(M1)`, `(M2)`, and
   strictly positive sibling covariance (`covariance_bbmPos_root_children_cond_pos`).
3. **Geiger's leftmost surviving ancestral lineage (`Section 6`)**: Assigning i.i.d.
   $\mathrm{Unif}[0, 1]$ markers at birth and selecting the lexicographically minimal ancestral
   marker sequence (`bhGeigerPicked`) determines the joint law of $(J, T_1, \ldots, T_J, L_1,
   \ldots, L_J)$ together with the counts $(K_1, \ldots, K_J)$ of extinct left siblings at each
   branching event (`measure_bhGeiger_lineage_eq`).

All statements are formalized in `namespace Papers.arxiv_2309_05998` and proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Section 7
(`Biological perspectives`, `II.tex:374-389`) consists of heuristic biological discussion and
requires no formal theorem statements. See `## Formalization Notes` for minor statement
discrepancies in `II.tex` and their compiling counterexamples.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `AncestralLineage.lean` | Sections 2, 4, 5, 6 | `bhLineageTimesLen`, `bhLineageOffspringLen`, `bhRenewalVec`, `bhRenewalSlice`, `lintegral_tsum_bhAliveAtSet_lineage`, `lintegral_tsum_bhAliveAtSet_lineage_pow_sub_one` |
| `UniformMaxMarkers.lean` | Section 3 (Equation (3.1)) | `finMaxEReal`, `finMaxReal`, `finArgmax`, `finsetArgmax`, `map_finMaxReal_uniformMeasure`, `indepFun_finsetArgmax_sup'` |
| `BlockMaxMarkers.lean` | Sections 3–4 | `blockMax`, `blockMaxSup`, `blockArgmax`, `enriched_block_indep_ident`, `measure_blockMax_lt_eq_pgf` |
| `BlockMaxLaws.lean` | Section 3 (Lemma 3.1, Corollary 3.2) | `measure_blockArgmax_mem_eq_lintegral`, `map_blockMaxSup_eq_withDensity`, `map_blockMaxSup_restrict_eq_eq_withDensity` |
| `UniformAncestral.lean` | Sections 2, 4 (Theorem 2.1) | `bhUnifMeasure`, `bhUnifPicked`, `bhUnifMaxMarker`, `measure_bhUnifPicked_and_bhUnifMaxMarker_cond`, `measure_bhUnif_lineage_eq` |
| `UniformRateBias.lean` | Section 2 (Corollary 2.2; rate-bias Equation (2.2)) | `cond_bhUnif_lineage_marginal_eq`, `cond_bhUnifMaxMarker_pos`, `bhRateBias`, `bhRateBias_eq_integral_cond_bhUnifMaxMarker`, `measure_bhUnif_lineage_nnrealExpMeasure`, `cond_bhUnif_lineage_marginal_nnrealExpMeasure`, `bhRateBias_mul_exp_rate_eq_integral_cond`, `measure_bhUnif_dirac_one_natCast` |
| `ConditionedMarker.lean` | Section 5 (Theorem 5.1, Remark 5.2) | `IsTreeIndependentMarker`, `HasPairwiseDistinctAliveMarkers`, `bhMarkerPointMeasure`, `bhMarkedCampbell`, `condKernel_bhMarkedCampbell_eq`, `condKernel_bhMarkedCampbell_nnrealExpMeasure_eq` |
| `ConditionedMarkerBBM.lean` | Section 5 (`II.tex:280`) | `bbmOffspringMeasure`, `bbmMeasure`, `bbmPos`, `isTreeIndependentMarker_bbmPos`, `hasPairwiseDistinctAliveMarkers_bbmPos`, `covariance_bbmPos_root_children_cond_pos`, `condKernel_bbm_eq` |
| `LeftmostMaxMarkers.lean` | Section 6 (Lemma 6.2) | `geigerMinMarker`, `geigerLeftCount`, `geigerArgmin`, `measure_geigerArgmin_eq_and_geigerLeftCount_eq`, `measure_geigerLeftCount_eq`, `measure_geigerLeftCount_restrict_eq` |
| `GeigerLineage.lean` | Section 6 (`II.tex:336-343`) | `bhAncestralMarkers`, `bhGeigerPicked`, `bhGeigerLeftSiblings`, `bhGeigerPicked_lex_min`, `bhGeigerPicked_cons`, `bhGeigerLeftSiblings_cons` |
| `GeigerSampling.lean` | Section 6 (Theorem 6.1) | `measure_bhGeiger_lineage_eq`, `measure_bhGeiger_lineage_eq_of_offspringMean`, `measure_bhGeiger_lineage_eq_of_one_le`, `exists_bhGeiger_witness` |
| `ErrataCounterexamples.lean` | Section 2 (`II.tex:187`) & Formalization notes | `tendsto_bhPGF_atTop_of_isSupercriticalOffspring`, `tendsto_bhRateBias_atTop_of_isSupercriticalOffspring`, `tendsto_bhRateBias_nnrealExpMeasure_atTop_of_isCriticalOffspring`, `tendsto_bhRateBias_dirac_one_atTop_of_isCriticalOffspring`, `rateBias_density_denom_ne_counterexample`, `dirac_one_renewal_boundary_counterexample` |
