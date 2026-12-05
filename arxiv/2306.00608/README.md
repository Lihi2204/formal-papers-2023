# Formalization of *On the Effectiveness of Hybrid Mutual Information Estimation*

## Formalization Notes

The following discrepancies and typographical omissions occur in the compiled TeX source of
Marco Federici, David Ruhe, and Patrick Forré, *On the Effectiveness of Hybrid Mutual Information
Estimation* (`arXiv:2306.00608v1`, 2023). Each substantive formula discrepancy is verified by an
explicit Lean theorem inside `Papers.arxiv_2306_00608`.

1. **Missing `+ 1` constant offset in the NWJ batch formula (`appendix/discriminative.tex`, line 7)**
   - **Source text**: The NWJ batch estimator is written literally as
     $\frac{1}{B}\sum_{i=1}^B g_\phi(x_i, y_i) - \frac{1}{e\, B K}\sum_{i=1}^B\sum_{j=1}^K e^{g_\phi(x_i, y'_{i,j}) + 1}$,
     which simplifies algebraically to
     $\frac{1}{B}\sum_{i=1}^B g_\phi(x_i, y_i) - \frac{1}{B K}\sum_{i=1}^B\sum_{j=1}^K e^{g_\phi(x_i, y'_{i,j})}$.
     By contrast, the dual bound `eq:kl_dual` (`sections/mutual_information.tex`, line 75) and the
     $\alpha = 1$ endpoint of NWJ+InfoNCE (`appendix/discriminative.tex`, lines 28–33) both carry
     the $+1$ offset (`fenchelDualKL`, `nwjInfoNCEBatchEstimate 1`).
   - **Formalization resolution**: `nwjBatchEstimate` formalizes the literal formula from line 7 of
     `appendix/discriminative.tex`, `nwjInfoNCEBatchEstimate_one` establishes the exact relation
     `nwjInfoNCEBatchEstimate 1 g pos neg = nwjBatchEstimate g pos neg + 1`, and
     `nwjBatchEstimate_add_one_eq_fenchelDualKL` identifies `nwjBatchEstimate + 1` with
     `fenchelDualKL` on the empirical batch measures.
   - **Witness**: `Papers.arxiv_2306_00608.nwjBatchEstimate_const_zero_eq_neg_one` proves that for
     the zero critic $g \equiv 0$ on any non-empty batch ($0 < B, 0 < K$), `nwjBatchEstimate`
     evaluates to `-1` while `nwjInfoNCEBatchEstimate 1` evaluates to `0`.

2. **Sign omission in SMILE clipping bounds (`appendix/discriminative.tex`, line 38)**
   - **Source text**: The SMILE estimator displays $CLIP(g_\phi(x_i, y'_{i,j}), \tau, \tau)$ with both
     clipping endpoints written as $+\tau$ rather than $[-\tau, \tau]$ (cf. Song and Ermon, 2020,
     *Understanding the Limitations of Variational Mutual Information Estimators*).
   - **Formalization resolution**: `clipCrit t τ` and `smileBatchEstimate` implement the standard
     two-sided symmetric clipping $\max(-\tau, \min(\tau, t))$ onto $[-\tau, \tau]$, so that
     unbounded small negative scores remain clipped at $-\tau$ and `smileBatchEstimate` coincides with
     `mineBatchEstimate` whenever $|g| \le \tau$ (`smileBatchEstimate_eq_mineBatchEstimate`).
   - **Witness**: `Papers.arxiv_2306_00608.clipCrit_ne_upper_clip_of_lt` proves that for every
     $\tau > 0$ and $t < \tau$, the symmetric clip `clipCrit t τ` differs strictly from the literal
     upper-only expression $\max(\tau, \min(\tau, t)) = \tau$.

3. **Typographical omission in Appendix C.1 & inequality symbol in Appendix C.2 (`appendix/proofs.tex`, lines 8 and 15)**
   - **Source text**: Line 8 writes $\mathbb{E}\!\left[\frac{p(x, y)}{p(x)p(y)}\right]$ where
     $\mathbb{E}\!\left[\log \frac{p(x, y)}{p(x)p(y)}\right]$ is intended by line 7 and Eq. (1). Line 15
     writes $\mathrm{Var}_r[e^{f(x,y)}] \ge \mathbb{E}_r[(e^{f(x,y)})^2] - \mathbb{E}_r[e^{f(x,y)}]^2$,
     whereas equality holds by definition of variance.
   - **Formalization resolution**: `mutualInfo_eq_variationalMILowerBound_add_klDiv` formalizes
     the exact log-likelihood ratio decomposition from Eq. (1)–(2) and lines 7 and 9, and
     `variance_exp_critic_eq_sq_mul_toReal_chiSqDiv` proves the exact variance identity
     $\mathrm{Var}_R[e^f] = Z_f(R)^2 \chi^2(q \Vert R)$.

## Source & Attribution

- **Title**: *On the Effectiveness of Hybrid Mutual Information Estimation*
- **Author(s)**: Marco Federici, David Ruhe, Patrick Forré
- **Copyright**: Copyright © 2023 Marco Federici, David Ruhe, Patrick Forré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.00608 (`arXiv:2306.00608v1`); arXiv stat.ML (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical results, decompositions, variational bounds,
bias–variance inequalities, Predictive Quantization identities, discriminative batch estimator
relations, and benchmark mutual-information invariances in the compiled text of `arXiv:2306.00608v1`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms
and zero external megatheorems.

- **Formalized**: Sections 2–3 (general variational MI bound, energy reparameterization,
  Donsker–Varadhan gap decomposition, constant-critic domination, discriminative specialization,
  Fenchel-dual / NWJ bound, $\chi^2$ and exponential KL variance lower bounds, GM / Barber–Agakov /
  DoE generative bounds, iterative gap minimization, hybrid variance reduction), Section 4
  (Predictive Quantization proposal `pqProposal`, $I_{r_Q}(P) = I(Q(X); Y)$, strict gap
  reduction, classifier lower bound with tightness characterization, Algorithm 1 fiber-mixture
  batch-shuffling identity), Section 5 analytical properties (independent stacking additivity and
  diffeomorphism / noise / constant padding invariance), Appendix B discriminative batch
  estimators and inequalities, and Appendix C proofs, together with non-degenerate finite-space
  witnesses (`Bool × Bool` and `Fin 4 × Fin 4`).
- **Out of scope**: Empirical training runs (Adam optimization of MLPs, Monte Carlo batch
  sampling variance trajectories, and discrete-time Langevin particle trajectory binning plots in
  Section 5 and Appendices D–E).
- **Source discrepancies**: Two typographical discrepancies in the Appendix B batch formulas and
  two minor typographical omissions in Appendix C proofs are documented with Lean counterexamples
  in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2306_00608/Defs.lean) | Core definitions (`variationalMILowerBound`, `criticPartition`, `criticTilt`, `unnormKL`, `fenchelDualKL`, `condProposal`, `pqProposal`) and foundational API |
| [`VariationalBounds.lean`](Papers/arxiv_2306_00608/VariationalBounds.lean) | Variational decomposition, energy reparameterization, hybrid bound, Donsker–Varadhan tightness, discriminative specialization, and iterative optimality |
| [`GenerativeBounds.lean`](Papers/arxiv_2306_00608/GenerativeBounds.lean) | Conditional proposal RN decomposition and discrete GM, Barber–Agakov, and DoE bounds |
| [`BiasVariance.lean`](Papers/arxiv_2306_00608/BiasVariance.lean) | Fenchel-dual / NWJ lower bound, exact $\chi^2$ variance identity, exponential KL variance lower bound, and `Bool × Bool` witness |
| [`PredictiveQuantization.lean`](Papers/arxiv_2306_00608/PredictiveQuantization.lean) | PQ proposal probability measure, $I_{r_Q}(P) = I(Q(X); Y)$, strict gap reduction, classifier bound, and Algorithm 1 fiber mixture |
| [`DiscriminativeEstimators.lean`](Papers/arxiv_2306_00608/DiscriminativeEstimators.lean) | Appendix B batch estimators (NWJ, MINE, InfoNCE, JS, NWJ+InfoNCE, SMILE), ordering bounds, empirical measure bridge, and discrepancy witnesses |
| [`BenchmarkInvariances.lean`](Papers/arxiv_2306_00608/BenchmarkInvariances.lean) | Independent pair stacking additivity, diffeomorphism / noise / constant invariances, and end-to-end `Fin 4 × Fin 4` hybrid PQ witness |

## Canonical Upstream Carriers Reused

- `InformationTheory.klDiv` (`Mathlib.InformationTheory.KullbackLeibler.Basic`)
- `InformationTheory.mutualInfo`, `InformationTheory.mutualInfoRV`,
  `InformationTheory.klDiv_prod_eq_mutualInfo_add`, `InformationTheory.mutualInfo_map_prodMap_le`
  (`PaperLib.InformationTheory.KullbackLeibler.MutualInformation`)
- `InformationTheory.chiSqDiv`, `InformationTheory.klDiv_le_chiSqDiv`,
  `InformationTheory.klDiv_le_ofReal_log_one_add_toReal_chiSqDiv`
  (`PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds`)
- `InformationTheory.variance_rnDeriv_eq_toReal_chiSqDiv`,
  `InformationTheory.integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one`
  (`PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments`)
- `MeasureTheory.Measure.tilted` (`Mathlib.MeasureTheory.Measure.Tilted`) and
  `ProbabilityTheory.gibbsPartition`, `ProbabilityTheory.gibbsPosterior`,
  `ProbabilityTheory.gibbsPosterior_eq_tilted`
  (`PaperLib.InformationTheory.KullbackLeibler.GibbsVariational`)
- `MeasureTheory.Measure.fitLaw`, `TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw`,
  `TauCeti.klDiv_fitLaw` (`TauCeti.InformationTheory.KullbackLeibler.Projection`)
- `InformationTheory.shannonEntropyReal`, `InformationTheory.shannonEntropyRVReal`,
  `InformationTheory.condEntropyReal`, `InformationTheory.condEntropyRVReal`,
  `InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal`
  (`PaperLib.InformationTheory.Entropy.Conditional`)
- `TauCeti.llr_add_llr` (`TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference`)

## Statement Correspondence (`arXiv:2306.00608v1`)

| Source location | Description | Lean declaration(s) |
|:--- |:--- |:--- |
| `sections/introduction.tex` (`eq:mi_def`, `eq:mi_lbound`) | Variational bound $I_q(P, Q) \le I(P)$ and gap $\mathrm{KL}(P \Vert Q)$ | `mutualInfo_eq_variationalMILowerBound_add_klDiv`, `variationalMILowerBound_le_toReal_mutualInfo`, `variationalMILowerBound_eq_toReal_mutualInfo_iff` |
| `sections/mutual_information.tex` (Eqs. 3–6) | Importance-sampling normalization and energy reparameterization $F = \log r + f$ | `criticPartition_eq_criticPartition_sub_llr`, `criticTilt_eq_criticTilt_sub_llr`, `criticPartition_llr_add`, `criticTilt_llr_add` |
| `sections/mutual_information.tex` (`eq:general_bound`, Eqs. 8–10) | Hybrid decomposition, Donsker–Varadhan tightness, and constant-critic domination | `variationalMILowerBound_criticTilt_eq_add_unnormKL`, `unnormKL_le_toReal_klDiv`, `unnormKL_optimal_critic`, `le_sSup_variationalMILowerBound_criticTilt` |
| `sections/mutual_information.tex` (Sec. 3.1, `eq:kl_dual`, `eq:variance`) | Discriminative specialization, Fenchel-dual / NWJ bound, and $\chi^2$/exponential variance lower bound | `variationalMILowerBound_criticTilt_prod_marginals`, `fenchelDualKL_le_unnormKL`, `variance_exp_critic_eq_sq_mul_toReal_chiSqDiv`, `sq_mul_exp_klDiv_sub_one_le_variance_exp_critic`, `variance_exp_optimal_critic_prod_ge` |
| `sections/mutual_information.tex` (Sec. 3.2, `eq:I_r`, `tab:generative`) | Conditional proposal decomposition and GM / Barber–Agakov / DoE bounds | `variationalMILowerBound_condProposal_eq_kernel`, `variationalMILowerBound_eq_integral_log_add_shannonEntropyReal`, `variationalMILowerBound_condProposal_eq_add_shannonEntropyReal`, `variationalMILowerBound_condProposal_le_doe`, `variationalMILowerBound_le_gm_marginal_surrogate` |
| `sections/mutual_information.tex` (Sec. 3.3, `eq:energy_objective`) | Iterative variational-gap minimization equivalences and hybrid variance-bound reduction | `isMaxOn_variationalMILowerBound_iff_isMinOn_klDiv`, `isMaxOn_unnormKL_iff_isMaxOn_variationalMILowerBound`, `isMaxOn_unnormKL_iff_isMinOn_klDiv`, `hybrid_optimal_critic_variance_bound_lt_discriminative` |
| `sections/mutual_information.tex` (Sec. 4, `eq:quantized_info`, `alg:pq`) | PQ proposal, $I_{r_Q} = I(Q(X); Y)$, strict gap reduction, classifier bound, and conditional batch shuffling | `isProbabilityMeasure_pqProposal`, `klDiv_pqProposal_prod_marginals_eq_of_countable`, `mutualInfo_eq_mutualInfoRV_quant_add_klDiv_pqProposal`, `klDiv_pqProposal_lt_mutualInfo`, `pq_classifier_lower_bound`, `pqProposal_eq_fiber_mixture` |
| `sections/experiments.tex` (lines 67, 92) | Independent stacking additivity and diffeomorphism / noise / constant padding invariance | `mutualInfo_pairProd`, `mutualInfo_piProd`, `mutualInfo_replicate`, `mutualInfo_map_measurableEquiv`, `mutualInfo_append_noise_const_equiv` |
| `appendix/discriminative.tex` (`app:discriminative_estimators`) | NWJ, MINE, InfoNCE, JS, NWJ+InfoNCE, SMILE batch estimators and bounds | `nwjBatchEstimate_le_mineBatchEstimate`, `mineBatchEstimate_le_infoNCEBatchEstimate`, `infoNCEBatchEstimate_le_log`, `nwjInfoNCEBatchEstimate_one`, `nwjInfoNCEBatchEstimate_zero`, `mineBatchEstimate_eq_unnormKL` |
| `appendix/proofs.tex` (`app:proofs`) | Appendix C.1–C.3 proofs (composition, variance, hybrid supremum) | `mutualInfo_eq_variationalMILowerBound_add_klDiv`, `variance_exp_critic_eq_sq_mul_toReal_chiSqDiv`, `sSup_generative_le_sSup_hybrid` |
