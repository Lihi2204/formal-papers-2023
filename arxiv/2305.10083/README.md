# Characterization of Exchangeable Measure-Valued Pólya Urn Sequences

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hristo Sariev** and **Mladen Savov**, *"Characterization of exchangeable
measure-valued Pólya urn sequences"*, `arXiv:2305.10083v4` (*Electronic Journal of Probability*,
2024, Vol. 29, paper no. 73, 1–23, DOI: `10.1214/24-EJP1132`).

## Formalization Notes

The notes below document formalization conventions and supplementary witnesses in this Lean 4
formalization of Hristo Sariev and Mladen Savov, *"Characterization of exchangeable measure-valued
Pólya urn sequences"*, `arXiv:2305.10083v4` (`manuscript_submit_arxiv.tex`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Sequence indexing**:
   The manuscript uses 1-based sequence indexing ($X_1, X_2, \dots$), whereas the Lean formalization
   uses 0-based `ℕ`-indexing (`X : ℕ → Ω → 𝕏`), with initial marginal $X_0 \sim \nu$ and
   predictive distributions for $X_{n+1}$ given $(X_0, \dots, X_n)$.

2. **Section 3.1, Theorem 3.7 — $\mathcal{G}$-measurability of the conull properness set $F$**:
   In `arXiv:2305.10083v4`, Section 3.1 states that a sub-$\sigma$-algebra
   $\mathcal{G} \subseteq \mathcal{X}$ is countably generated under $\nu$ if and only if there
   exists a regular conditional distribution $\mu$ of $\nu$ given $\mathcal{G}$ and a set
   $F \in \mathcal{G}$ with $\nu(F) = 1$ such that $\mu_x(A) = \delta_x(A)$ for all
   $A \in \mathcal{G}$ and $x \in F$. In `Papers/arxiv_2305_10083/GeneralRepresentation.lean`,
   this exact equivalence is proved in `isCountablyGeneratedUnder_iff_exists_proper_mem`, and
   Theorem 3.7 is formalized in `IsMVPS.exists_isRegularCondDist_of_exchangeable` and
   `IsMVPS.exists_isRegularCondDist_and_isCountablyGeneratedUnder_of_exchangeable`. As a
   supplementary sharpness witness, `exists_proper_measurable_not_isCountablyGeneratedUnder`
   constructs a probability measure $\nu$ on $\mathbb{R} \times \mathrm{Bool}$, a
   sub-$\sigma$-algebra $\mathcal{G}$, a regular conditional distribution $\kappa$, and a
   $\nu$-conull Borel set $F = \mathbb{R} \times \{\mathrm{false}\} \in \mathcal{X} \setminus
   \mathcal{G}$ on which $\kappa(z, A) = \delta_z(A)$ for all $z \in F$ and $A \in \mathcal{G}$,
   showing that the condition $F \in \mathcal{G}$ cannot be weakened to $F \in \mathcal{X}$.

3. **Section 3.1, Theorem 3.9, and Section 3.3, Theorem 3.14 — Normalized stick-breaking directing
   laws**:
   In `arXiv:2305.10083v4`, Theorem 3.9 expresses the directing random measure as
   $\tilde{P}(\cdot) \stackrel{w}{=} \sum_{j=1}^\infty V_j \frac{R_{Z_j}(\cdot)}{R_{Z_j}(\mathbb{X})}$,
   where $(V_j)_{j \ge 1}$ are Sethuraman stick-breaking weights with parameters
   $(\theta / m, \nu)$ and $m > 0$ satisfies $R_x(\mathbb{X}) = m$ for $\nu$-a.e. $x$. In
   `Papers/arxiv_2305_10083/GeneralRepresentation.lean`, this normalized law is proved for every
   $m > 0$ in `IsMVPS.hasLaw_directing_normalizeKernel_stickBreaking_of_exchangeable` and
   `IsMVPS.hasLaw_directing_smul_stickBreaking_of_exchangeable` (with unit-mass specialization
   `IsMVPS.hasLaw_directing_stickBreaking_of_exchangeable_of_unit_mass`), alongside the $m = 2$
   witness `exists_exchangeable_mvps_directing_law_ne_unnormalized_stickBreaking` confirming that
   the $R_{Z_j}(\mathbb{X})$ normalization is necessary whenever $m \ne 1$. Similarly, following
   Theorem 3.14, `Papers/arxiv_2305_10083/Singular.lean` establishes the almost-sure Lebesgue
   decomposition `IsMVPS.ae_directing_singularPart_and_rnDeriv_of_decomposition` and the
   normalized split stick-breaking directing law
   `IsMVPS.hasLaw_directing_smul_singular_rnDeriv_stickBreaking_of_decomposition` (with unit-mass
   specialization `IsMVPS.hasLaw_directing_singular_rnDeriv_stickBreaking_of_unit_mass`), while
   `Papers/arxiv_2305_10083/SingularAtoms.lean` provides the accompanying $m = 2$ witness
   `exists_mvps_directing_law_ne_unnormalized_singular_stickBreaking`.

4. **Section 3.2, Theorem 3.13 — Explicit Dirichlet marginal hypotheses and unsplit laws**:
   In `Papers/arxiv_2305_10083/PartitionMixtures.lean`, distinctness of the chosen cell indices
   `Function.Injective k` is explicit so that the cells
   $(D_{k_1}, \dots, D_{k_j}, \bigcap_{i=1}^j D_{k_i}^c)$ form a disjoint partition of
   $\mathbb{X}$. Because `TauCeti.Probability.dirichletMeasure` is totalized to the zero measure
   whenever any concentration parameter is nonpositive, the library provides both the
   positive-parameter formulation `IsMVPS.hasLaw_directing_partition_fin_snoc_dirichletMeasure`
   (and null-complement companion
   `IsMVPS.hasLaw_directing_partition_fin_dirichletMeasure_of_compl_null`) and unsplit
   formulations valid for arbitrary injective $k : \mathrm{Fin}\,j \to \mathbb{N}$ without
   positivity hypotheses: `IsMVPS.hasLaw_directing_partition_fin_snoc_pos_dirichletMeasure`
   (stating almost-sure vanishing on $\nu$-null cells and `TauCeti.Probability.dirichletMeasure`
   on the positive-mass cells) and
   `IsMVPS.hasLaw_directing_partition_fin_snoc_degenerateDirichletMeasure` (via
   `degenerateDirichletMeasure`, which agrees with `dirichletMeasure` when all parameters are
   strictly positive).

5. **Section 4, Remark 4.1 — Outside-model proof note**:
   Remark 4.1 in Section 4 of `manuscript_submit_arxiv.tex` discusses an extension of the balance
   argument (Theorem 3.2) when the Section 2 non-null replacement requirement
   ($R_x(\mathbb{X}) > 0$ for all $x$) is relaxed to permit $R_x(\mathbb{X}) = 0$ on a measurable
   set $Z$ with $0 < \nu(Z) < 1$. Because `IsReplacementKernel`
   (`Papers/arxiv_2305_10083/Model.lean`) encodes the standing non-null assumption
   $0 < R_x(\mathbb{X}) < \infty$ of Section 2, this outside-model proof note has no standalone
   Lean declaration.

## Source & Attribution

- **Title**: *Characterization of exchangeable measure-valued Pólya urn sequences*
- **Author(s)**: Hristo Sariev, Mladen Savov
- **Copyright**: Copyright © 2024 Hristo Sariev, Mladen Savov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.10083 (`arXiv:2305.10083`, `arXiv:2305.10083v4`); DOI: https://doi.org/10.1214/24-EJP1132; Electronic Journal of Probability 2024, Vol. 29, paper no. 73, 1–23
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, propositions, theorems, corollaries, examples, and in-model remarks (Remarks 3.3,
3.6, 3.8, and 3.15) of `arXiv:2305.10083v4` (`manuscript_submit_arxiv.tex`) are formalized inside
`namespace Papers.arxiv_2305_10083` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no additional axioms or conditional hypotheses (see Note 5
regarding the outside-model proof note Remark 4.1). Formalization conventions and supplementary
witnesses are documented in `## Formalization Notes`.

## Module Map

All modules reside under `Papers/arxiv_2305_10083/`:

- **`Papers/arxiv_2305_10083/Model.lean`**: Measure-valued Pólya urn sequence predicate `IsMVPS`,
  coordinate prefix tuples `prefixTuple` and $\sigma$-algebras `prefixSigma`, finite nonzero
  replacement kernels `IsReplacementKernel`, scalar-rescaled kernels `scaleKernel` and
  `isMVPS_iff_div_scaleKernel`, normalized kernels `normalizeKernel`, additive urn measures
  `mvpsUrnMeasure`, predictive transition kernels `mvpsPredictiveKernel`, balanced replacement
  kernels `IsBalancedKernel` and `IsBalancedMVPS`, path-law uniqueness, product-measure domination,
  and canonical Ionescu–Tulcea trajectory existence `mvpsTrajLaw` / `isMVPS_mvpsTrajLaw` (Section
  2, Equation (2.4)).
- **`Papers/arxiv_2305_10083/Predictive.lean`**: Predictive characterization of sequence
  exchangeability `exchangeable_iff_predictive_condDistrib` and
  `exchangeable_iff_predictive_characterization`, MVPS two-step predictive symmetry specialization
  `IsMVPS.exchangeable_iff_twoStep_symm`, and i.i.d. MVPS characterization
  `IsMVPS.iIndepFun_and_identDistrib_iff` / `IsMVPS.iIndepFun_and_identDistrib_iff_real`
  (Theorem 2.1 and Proposition 3.1).
- **`Papers/arxiv_2305_10083/KDS.lean`**: Sufficiency of regular conditional distribution
  reinforcement for exchangeability and marginal stationarity of balanced MVPSs,
  `IsMVPS.exchangeable_of_isBalanced_of_isRegularCondDist` and
  `IsBalancedMVPS.exchangeable_of_isRegularCondDist` (Theorem 3.5).
- **`Papers/arxiv_2305_10083/TwoStepIdentity.lean`**: Null-set preservation
  `IsMVPS.ae_apply_eq_zero_of_measure_eq_zero`, separable pullback support transfer
  `exists_conull_twoStepMeasure_symm`, and the denominator-cleared quadratic urn identity
  `master_symm_eq` (Section 4 proof preliminaries).
- **`Papers/arxiv_2305_10083/Balance.lean`**: Proof that every unbalanced exchangeable MVPS is
  i.i.d. (`IsMVPS.iIndepFun_and_identDistrib_of_exchangeable_of_not_isBalancedKernel`), balanced
  parameter rescaling equivalence `IsMVPS.div_scaleKernel_iff_and_ae_measureReal_univ_eq_one` and
  constant-kernel reformulation `IsMVPS.of_iIndepFun_baseKernel` (Remark 3.3), Markov-kernel
  reformulation `IsMVPS.exists_isMarkovKernel_of_exchangeable` (Corollary 3.4), $\nu$-triviality
  of $\mathcal{G}$ for unbalanced RCD kernels
  `IsMVPS.trivial_and_iIndepFun_of_exchangeable_of_isRegularCondDist` (Remark 3.6), and
  Markov-kernel reversibility and fiberwise self-equality `IsMVPS.compProd_symm_of_exchangeable`,
  `IsMVPS.ae_iter_compProd_symm_of_exchangeable`, and
  `IsMVPS.exists_ae_univ_kernel_eq_on_fiber_of_exchangeable` (Theorem 3.2 and Section 4).
- **`Papers/arxiv_2305_10083/PolyaStickBreaking.lean`**: Event-supremum total-variation distance
  `tvSupDist`, bridge `tvSupDist_eq_half_tvDist` to `MeasureTheory.tvDist`, countable generating
  algebra reduction and Giry measurability, `kernelStickBreakingMeasure`, and the converse
  Blackwell–MacQueen Pólya sequence theorem
  `isMVPS_polya_of_isDirichletProcess_of_conditionallyIIDWith` (Example 2.2).
- **`Papers/arxiv_2305_10083/StickBreakingLimit.lean`**: Identity-kernel regular conditional
  distribution `isRegularCondDist_id`, Pólya sequence exchangeability `IsMVPS.exchangeable_polya`,
  Dirichlet-process and Sethuraman directing laws `IsMVPS.isDirichletProcess_directing_polya` and
  `IsMVPS.hasLaw_directing_sethuramanMeasure_polya`, and proper-RCD stick-breaking directing laws
  and almost-sure total-variation predictive convergence
  `IsMVPS.hasLaw_directing_kernelStickBreakingMeasure` and
  `IsMVPS.ae_tendsto_tvSupDist_mvpsPredictiveKernel` (Example 2.2 and Theorem 3.9).
- **`Papers/arxiv_2305_10083/GeneralRepresentation.lean`**: Countable generation under $\nu$
  (`IsCountablyGeneratedUnder`), properness equivalence
  `isCountablyGeneratedUnder_iff_exists_proper_mem` and sharpness witness
  `exists_proper_measurable_not_isCountablyGeneratedUnder`, necessary and sufficient RCD
  characterization of exchangeable MVPSs `IsMVPS.exists_isRegularCondDist_of_exchangeable` and
  `IsMVPS.exchangeable_iff_exists_isRegularCondDist` (Theorem 3.7), countably generated reduction
  `IsMVPS.exists_isCountablyGeneratedUnder_and_ae_eq_of_isRegularCondDist` (Remark 3.8),
  almost-sure predictive convergence in `tvSupDist` and `MeasureTheory.tvDist`, and normalized /
  unit-mass stick-breaking directing laws plus $m = 2$ non-normalization witness
  `exists_exchangeable_mvps_directing_law_ne_unnormalized_stickBreaking` (Theorem 3.9).
- **`Papers/arxiv_2305_10083/AbsolutelyContinuous.lean`**: Countable measurable partitions
  `IsCountableMeasurablePartition`, conditional kernel `partitionCondMeasure`, generated
  $\sigma$-algebra `partitionSigma`, proper RCD `partitionRCDKernel`, cell label `partitionLabel`,
  countable partition characterization under $\nu$-a.e. absolute continuity
  `IsMVPS.exists_partition_of_exchangeable_of_ae_absolutelyContinuous`,
  `IsMVPS.ae_absolutelyContinuous_iff_exists_partition_of_exchangeable`, and
  `IsMVPS.exchangeable_iff_exists_partition_of_ae_absolutelyContinuous` (Theorem 3.10), and
  automatic absolute continuity and partition representation for discrete base measures
  `IsMVPS.ae_absolutelyContinuous_of_exchangeable_of_countable_support` and
  `IsMVPS.exists_partition_of_exchangeable_of_countable_support` (Example 3.12).
- **`Papers/arxiv_2305_10083/FiniteColorUrns.lean`**: Finite-color base measures `urnProbMeasure`
  and `urnWeightBaseMeasure`, matrix replacement kernels `urnMatrixKernel`, one-step marginal
  identity `IsMVPS.urn_prob_eq_sum_predictive`, non-reinforcement of zero-initial-weight colors
  `IsMVPS.urn_matrix_eq_zero_of_weight_eq_zero`, $k$-color block-diagonal nuance characterization
  `IsMVPS.exchangeable_urn_iff_block_diagonal` and positive-support reduction, and complete
  three-color (`Fin 3`) five-family classification `IsMVPS.exchangeable_threeColor_urn_iff` with
  i.i.d. and $\mathrm{Dirichlet}(w_0/m, w_1/m, w_2/m)$ endpoints (Example 3.11).
- **`Papers/arxiv_2305_10083/PartitionMixtures.lean`**: Almost-sure cluster-mixture directing
  representation `IsMVPS.ae_directing_eq_sum_cond_of_partition`, cluster-label Dirichlet process
  `IsMVPS.isDirichletProcess_map_partitionLabel_directing`, finite-dimensional Dirichlet marginals
  `IsMVPS.hasLaw_directing_partition_fin_snoc_dirichletMeasure`,
  `IsMVPS.hasLaw_directing_partition_fin_snoc_pos_dirichletMeasure`, and
  `IsMVPS.hasLaw_directing_partition_fin_snoc_degenerateDirichletMeasure` (Theorem 3.13), and
  hierarchical Dirichlet process cluster-label mixture characterization
  `IsMVPS.exists_dirichletProcessMixture_of_ae_absolutelyContinuous` with diffuse Gaussian witness
  `exists_gaussian_twoCluster_mvps_dirichletProcessMixture`.
- **`Papers/arxiv_2305_10083/Singular.lean`**: Universal measurable separation of singular and
  absolutely-continuous replacement regimes
  `IsMVPS.exists_measurableSet_singular_absolutelyContinuous_decomposition` (Theorem 3.14),
  strict sub-unit support property
  `IsMVPS.ae_exists_measurableSet_normalizeKernel_eq_one_and_measure_lt_one_of_not_iIndepFun`
  (Remark 3.15), almost-sure Lebesgue decomposition of the directing random measure
  `IsMVPS.ae_directing_singularPart_and_rnDeriv_of_decomposition`, and normalized / unit-mass
  split stick-breaking directing laws.
- **`Papers/arxiv_2305_10083/SingularAtoms.lean`**: Piecewise hybrid singular /
  absolutely-continuous kernel `hybridSingularKernel`, reversibility, `hybridSigma` regular
  conditional distribution, exchangeability, directing stick-breaking law, and Gaussian trajectory
  witness (Example 3.16), $m = 2$ non-normalization witness
  `exists_mvps_directing_law_ne_unnormalized_singular_stickBreaking`, balance and base diffuseness
  under $\nu$-singularity `IsMVPS.isBalancedKernel_and_nullSingletonClass_of_ae_mutuallySingular`,
  and purely atomic singular dichotomy
  `IsMVPS.ae_singleton_pos_and_eq_or_mutuallySingular_of_ae_mutuallySingular_of_ae_diffusePart`
  with symmetric-Dirac witness `symmDiracKernel` (Proposition 3.17).
