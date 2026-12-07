# Inexact Proximal Methods for Weakly Convex Functions (`arXiv:2307.15596v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pham Duy Khanh, Boris S. Mordukhovich, Vo Thanh Phat, and Dat Ba Tran,
*Inexact Proximal Methods for Weakly Convex Functions* (`arXiv:2307.15596v2`, `main.tex`), conducted inside `namespace Papers.arxiv_2307_15596` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external axiomatizations.

## Source & Attribution

- **Title**: *Inexact proximal methods for weakly convex functions*
- **Author(s)**: Pham Duy Khanh, Boris S. Mordukhovich, Vo Thanh Phat, Dat Ba Tran
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2307.15596 (`arXiv:2307.15596v2`); arXiv math.OC (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Mathematical scope**: Formalizes all definitions, algorithms, lemmas, propositions, theorems, corollaries, and remarks across Section 2, Section 3, and the analytical theory of Section 4 (the nonconvex image restoration problem, primal-dual formulation, and duality-gap stopping rule). Section 4's empirical MATLAB R2021a runtime and iteration-count benchmarks on random Gaussian matrices (the numerical tables of Section 4) are computational timing tables rather than mathematical theorems and lie outside the formalization.
- **Indexing & parameter conventions**: Algorithmic iteration sequences are `0`-indexed (`k = 0` corresponds to paper iteration `k = 1`). Compatibility bounds `(0, \varrho^{-1})` and `(0, (L + \varrho)^{-1})` are expressed without division by zero as `ϱ * lam < 1` and `(L + ϱ) * lam < 1` so the convex case `ϱ = 0` is handled uniformly.

## Formalization Notes

All locations below refer to `main.tex` (`arXiv:2307.15596v2`). Each statement repair is accompanied by a compiled Lean 4 counterexample (under standard Lean axioms) satisfying all stated assumptions of the literal source formulation, together with the proved repaired theorem in `Papers.arxiv_2307_15596`.

### 1. Stepsize Upper Bound and Disjunction in Proposition 3.7 (`main.tex:577-591`)

- **Source statement (`main.tex:578-582`)**: Assumes $0 < \tau_1 \le \tau_2 < 2L$ in Eq. (3.6) and concludes *"either $\inf f(x^k) > -\infty$, or (i)–(iv)"* hold.
- **Mathematical notes**:
  1. *Stepsize bound (`τ₂ < 2L` vs. `τ₂ < 2 / L`)*: By the $L$-descent inequality, $f(x^{k+1}) \le f(x^k) - t_k (1 - \frac{L}{2} t_k) \|d^k\|^2$, which requires $t_k < 2 / L$ rather than $t_k < 2L$ (compare Khanh–Mordukhovich–Tran, Theorem 5.3). For $L = 2$ and $f(x) = x^2$ (`SatisfiesDescent f 2`), taking constant stepsize $t_k = 2 < 2L = 4$ (with $x_0 = 1$, $\varepsilon_0 = r_0 = 1/2$, $\mu = \theta = 1/2$, $g_k = 2 x_k$) yields $x_k = (-1)^k (3^k + 1)/2$ with $\inf_k f(x_k) \ge 0$, yet $\varepsilon_k = 1/2 \not\to 0$ and the cluster set is empty.
  2. *Disjunction vs. implication*: Under the literal inclusive disjunction *"either $\inf f(x^k) > -\infty$, or (i)–(iv)"*, whenever $\inf_k f(x^k) = -\infty$ the assertions (i)–(iv) would have to hold. For $L = 1$ and $f(x) = x$ (`SatisfiesDescent f 1`) with $t_k = 1 < 2/L = 2$, $x_0 = 0$, $\varepsilon_0 = r_0 = 1/4$, $\mu = \theta = 1/2$, and $g_k = 1$, we have $x_k = -(3/4) k$, so $\inf_k f(x_k) = -\infty$ while $\varepsilon_k = 1/4 \not\to 0$. The intended conclusion is the implication `BddBelow (Set.range (f ∘ S.x)) → (i)–(iv)`.
- **Counterexample**: `Papers.arxiv_2307_15596.errata_counterexample_prop_3_7_tau2_and_disjunction` (`Papers/arxiv_2307_15596/ErrataCounterexamples.lean`).
- **Repaired theorem**: `Papers.arxiv_2307_15596.convergence_irg_constant` (`Papers/arxiv_2307_15596/ContinuousFramework.lean`), assuming `htau₂ : tau₂ < 2 / L` and `hbdd : BddBelow (Set.range (f ∘ S.x))`, proves `(i)–(iv)`.

### 2. Stepsize Upper Bound and Parameter-Ratio Hypothesis in Proposition 3.8 (`main.tex:593-602`)

- **Source statement (`main.tex:593-602`)**: Carries over Eq. (3.6) ($0 < \tau_1 \le \tau_2 < 2L$) from Proposition 3.7 and assumes only the Kurdyka–Łojasiewicz property of $f$ at an accumulation point $\bar{x}$, without assuming $\theta \le \mu$. (Unlike Theorem 3.12, Proposition 3.8 does not require $\varepsilon_0 \le r_0$: assuming $\theta \le \mu$ alone implies $\varepsilon_k \le \max\{1, \varepsilon_0 / r_0\}\, r_k$ and hence $\|\nabla f(x^k)\| \le (1 + 2 \max\{1, \varepsilon_0 / r_0\})\|d^k\|$ at non-null steps.)
- **Mathematical notes**:
  1. *Stepsize bound (`τ₂ < 2L` vs. `τ₂ < 2 / L`)*: For $L = 2$, $f(x) = x^2$ (`SatisfiesDescent f 2`), $t_k = 1 < 2L = 4$ (exceeding $2/L = 1$ at the boundary), $\varepsilon_0 = r_0 = 1/4$, $\mu = \theta = 1/2$, $x_0 = 1$, and $g_k = (9/4)(-1)^k$, the scheme generates $x_k = (-1)^k$. Here $\bar{x} = 1$ is a cluster point where $f$ satisfies the KL property with $\psi(t) = 2\sqrt{t}$, yet $x_k \not\to 1$ and $\nabla f(1) = 2 \neq 0$.
  2. *Omitted hypothesis `θ ≤ μ`*: As explicitly assumed in Theorem 3.12 (`main.tex:695`), Theorem 3.17 (`main.tex:928`), and Theorem 3.22 (`main.tex:1133`), bounding $\|\nabla f(x^k)\| / \|d^k\|$ at non-null iterations (Remark 3.2(iii)) requires $\varepsilon_k / r_k$ to remain bounded, which follows inductively from $\theta \le \mu$. When $\theta > \mu$ (even with $\varepsilon_0 \le r_0$ and $t_k = 1 < 2/L$), both full-sequence convergence and R-linear convergence can fail:
     - *Failure of full-sequence convergence*: For $f(u, v) = (v^2 - \log(1 + v^2)) / 4$ on $\mathbb{R}^2$ (`SatisfiesDescent f 1`, $L = 1$), $t_k = 1 < 2/L = 2$, $\varepsilon_0 = r_0 = 1/64$, $\mu = 1/8 < \theta = 1/2$, and $x_0 = (0, 1/2)$, choosing $g_k = (\pm \varepsilon_k, v_k^3 / (2(1 + v_k^2)))$ with alternating horizontal sign produces infinitely many null and non-null steps with $v_k \to 0$ while $u_k$ oscillates across $[0, 1]$, so a KL cluster point $\bar{x} = (\bar{u}, 0)$ exists yet $x_k \not\to \bar{x}$.
     - *Failure of R-linear convergence*: For $f(u, v) = v^2 / 2$ on $\mathbb{R}^2$ ($L = 1$), $t_k = 1 < 2/L = 2$, $\varepsilon_0 = r_0 = 1$, and $\mu = 1/4 < \theta = 1/2$, the iterates converge to a limit $\bar{x} = (\bar{u}, 0)$ where $f$ satisfies the KL property with exponent $q = 1/2$ ($\psi(t) = \sqrt{2}\, t^{1/2}$), with both null and non-null iteration sets infinite, yet the non-null subsequence satisfies $v_{j_k} \ge (6 j_k + 2)^{-3/2}$ and fails to converge R-linearly.
- **Counterexamples**: `Papers.arxiv_2307_15596.errata_counterexample_prop_3_8_kl` (`Papers/arxiv_2307_15596/ErrataCounterexamples.lean`) and `Papers.arxiv_2307_15596.prop38_theta_gt_mu_divergent_counterexample` (`Papers/arxiv_2307_15596/Prop38OscillationCounterexample.lean`).
- **Repaired theorems**: `Papers.arxiv_2307_15596.convergence_irg_kl` and `Papers.arxiv_2307_15596.convergence_irg_kl_rates` (`Papers/arxiv_2307_15596/ContinuousFramework.lean`), assuming `htau₂ : tau₂ < 2 / L` and `htheta_le : S.theta ≤ S.mu` (omitting `S.eps 0 ≤ S.r 0`), prove full-sequence convergence to a stationary point together with R-linear ($q \in (0, 1/2]$) and polynomial ($q \in (1/2, 1)$) non-null convergence rates.

### 3. Continuity Guard in Remark 2.14(v) (`main.tex:428`)

- **Source statement (`main.tex:428`)**: States that the inverse image of a subanalytic set under a subanalytic mapping is subanalytic, without explicitly stating continuity (unlike Remark 2.14(iii)).
- **Mathematical note**: For a discontinuous subanalytic map, preimages of unbounded subanalytic sets need not be subanalytic. Taking $f(x) = 1/x$ for $x \neq 0$ and $f(0) = 0$ (semialgebraic, hence subanalytic) and $T = \{n + 1 : n \in \mathbb{N}\}$ (a locally finite union of singletons, hence subanalytic), the preimage $f^{-1}(T) = \{1/(n+1) : n \in \mathbb{N}\}$ accumulates at $0$ and is not subanalytic at $0$.
- **Counterexample**: `Papers.arxiv_2307_15596.not_subanalytic_preimage_discontinuous` (`Papers/arxiv_2307_15596/TameClosure.lean`).
- **Repaired theorem**: `Papers.arxiv_2307_15596.subanalytic_preimage` (`Papers/arxiv_2307_15596/TameClosure.lean`) assumes `Continuous f` alongside `Subanalytic.IsSubanalyticMap f` and `Subanalytic.IsSubanalytic T`.

### 4. Finiteness (`≠ ⊥`) Guard in Remark 2.15(iii) and Moreau Envelope (`main.tex:439, 445-446`)

- **Source statement (`main.tex:439, 445-446`)**: States that $f(x) := \inf_{y \in S} h(x, y)$ is semialgebraic whenever $h$ and $S$ are semialgebraic, and consequently that the Moreau envelope $e_\lambda g$ of any proper, l.s.c., semialgebraic function $g$ is semialgebraic.
- **Mathematical note**: Without prox-boundedness or a finite-below (`≠ ⊥`) guard, marginal infima and Moreau envelopes can take the value $-\infty$: e.g., $h(x, y) = -y^2$ has $\inf_{y \in \mathbb{R}} h(x, y) = -\infty$, and the proper, l.s.c., semialgebraic function $g(x) = -x^4$ satisfies $e_\lambda g(x) = -\infty$ for all $\lambda > 0$ and all $x$. The finite-valued graphs of both $\inf_{y \in S} h(x, y)$ and $e_\lambda g$ are unconditionally semialgebraic, and for $\varrho$-weakly convex $g$ with $\varrho \lambda < 1$, `e_λ g ≠ ⊥` holds automatically.
- **Counterexamples**: `Papers.arxiv_2307_15596.counterexample_marginal_inf_eq_bot` and `Papers.arxiv_2307_15596.counterexample_moreauEnv_semialgebraic_eq_bot` (`Papers/arxiv_2307_15596/TameClosure.lean`).
- **Formalized theorems**: Unconditional graph semialgebraicity (`isSemialgebraic_marginal_inf_graph`, `isSemialgebraic_highOrderMoreauEnv_graph`), `≠ ⊥`-guarded `IsSemialgebraicEReal` statements (`isSemialgebraic_marginal_inf`, `isSemialgebraicEReal_highOrderMoreauEnv`), and the weakly convex specialization discharging `≠ ⊥` (`isSemialgebraicEReal_highOrderMoreauEnv_of_weaklyConvex`) in `Papers/arxiv_2307_15596/TameClosure.lean`.

### 5. Minor Typographical Slips Resolved Inline

- In Proposition 3.20 (`main.tex:1025`), the statement writes `k ∉ \N` (natural numbers) where the proof (`main.tex:1035`) uses `k ∉ \mathcal{N}` (the null iteration set); `properties_surrogate`, `properties_surrogate_explicit`, and `properties_surrogate_toReal` (`IPGMGlobalKL.lean`) formalize the intended `k ∉ nullIterSet A.x`.
- In the proof of Proposition 3.20 (`main.tex:1037`), the constant `C` is written `C₁ / (4 C₂²)` instead of `C₁² / (4 C₂²)` from Theorem 3.17 (`main.tex:933`) and Eq. (3.35) (`main.tex:1020`); `ipgmConst` and `ipgmSurrogateConst` (`Defs.lean`) use the consistent `C₁² / (4 C₂²)`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2307_15596.Defs` | Core definitions (`SatisfiesDescent`, `IsWeaklyConvex`, `proxOp`, `weakEpsSubdiff`, `IsKLDesingularizer`, `HasDesingularizedKLAt`, `HasKLPropertyAt`, `klPowerFun`) and algorithm records (`InexactZeroScheme`, `InexactPPM`, `InexactPGM`, `forwardBackwardSurrogate`, `InexactFB`). |
| `Papers.arxiv_2307_15596.Preliminaries` | Section 2 descent/`C²` characterizations, weak-convexity/proximal single-valuedness equivalences, quadratic/weak `ε`-subdifferential calculus and sum rules, and KL equivalence lemmas. |
| `Papers.arxiv_2307_15596.TameClosure` | Section 2.3 closure properties for canonical subanalytic (`Subanalytic.*`), semialgebraic, and o-minimal sets/functions, marginal infima, Moreau envelopes, subdifferential graphs, and sharpness counterexamples for Remarks 2.14–2.15. |
| `Papers.arxiv_2307_15596.OMinimalKL` | Power-law Kurdyka–Łojasiewicz theorem in polynomially bounded o-minimal structures (including `ℝ_an`). |
| `Papers.arxiv_2307_15596.ContinuousFramework` | Section 3.1 continuous zero-finding scheme invariants, Ostrowski cluster-point theorem, inexact reduced gradient convergence under KL, and discrete tail power-law rate lemma. |
| `Papers.arxiv_2307_15596.InexactPPM` | Section 3.2 Moreau envelope regularity, reduction to `InexactZeroScheme`, and subsequential, global, and rate convergence of IPPM. |
| `Papers.arxiv_2307_15596.InexactPGM` | Section 3.3 (Part 1) composite gradient mapping properties, weak `ε`-subdifferential decomposition, one-step direction estimate, adaptive descent, and stationarity of IPGM. |
| `Papers.arxiv_2307_15596.IPGMGlobalKL` | Section 3.3 (Part 2) forward-backward envelope and augmented surrogate smoothness, surrogate properties at non-null steps, and global convergence and rates of IPGM under KL. |
| `Papers.arxiv_2307_15596.SurrogateKL` | Section 3.3 (Part 3) KL property of `forwardBackwardSurrogate` for analytic + semialgebraic and purely semialgebraic objectives. |
| `Papers.arxiv_2307_15596.ComparisonAndImage` | Remark 3.24 (IPGM vs. `InexactFB` comparison) and Section 4 analytical theory for nonconvex image restoration. |
| `Papers.arxiv_2307_15596.WitnessesAndErrata` | Concrete 2D non-vacuity witnesses for `InexactPPM` and `InexactPGM`. |
| `Papers.arxiv_2307_15596.Prop38OscillationCounterexample` | Explicit 2D oscillatory divergent counterexample showing `θ ≤ μ` is necessary for full-sequence convergence in Proposition 3.8. |
| `Papers.arxiv_2307_15596.ErrataCounterexamples` | Explicit Lean counterexamples to the uncorrected statements of Proposition 3.7 and Proposition 3.8. |

## Paper-to-Lean Declaration Map

### Section 2: Preliminaries & Tame Geometry

- Definition 2.1 (descent condition): `SatisfiesDescent` (`Defs.lean`).
- Remark 2.2: `satisfiesDescent_iff_convexOn`, `SatisfiesDescent.of_hasLipschitzGrad` (`Preliminaries.lean`).
- Proposition 2.3: `prop_characterize_descent_tfae`, `hasLipschitzGrad_of_satisfiesDescent_both` (`Preliminaries.lean`).
- Definition 2.4: `IsWeaklyConvex`, `shiftQuad` (`Defs.lean`, `Preliminaries.lean`).
- Remark 2.5: `IsWeaklyConvex.mono`, `isWeaklyConvex_of_convex`, `isWeaklyConvex_coe_iff_satisfiesDescent_neg`, `proxObj_strongConvexOn`, `proxObj_quadratic_growth_of_weaklyConvex`, `IsWeaklyConvex.lowerRegular`, `IsWeaklyConvex.innerFrechetSubdiff_eq_innerLimitingSubdiff` (`Preliminaries.lean`).
- Proposition 2.6: `proxOp_lipschitzWith_of_weaklyConvex`, `prox_singleValued_iff_weaklyConvex_and_lipschitz` (`Preliminaries.lean`).
- Definition 2.7: `TauCeti.epsSubdifferential` (`TauCeti`).
- Proposition 2.8: `epsSubdiff_quadratic_psd`, `epsSubdiff_quadratic_matrix_posSemidef` (`Preliminaries.lean`).
- Corollary 2.9: `epsSubdiff_half_norm_sq_div` (`Preliminaries.lean`).
- Definition 2.10: `weakEpsSubdiff`, `example_neg_sq_weaklyConvex_empty_epsSubdiff` (`Defs.lean`, `Preliminaries.lean`).
- Remark 2.11: `weakEpsSubdiff_zero_eq_epsSubdifferential`, `weakEpsSubdiff_eq_iInter_rho`, `weakEpsSubdiff_eq_iInter_eps`, `zero_mem_weakEpsSubdiff_iff` (`Preliminaries.lean`).
- Proposition 2.12: `weakEpsSubdiff_eq_image_epsSubdifferential`, `weakEpsSubdiff_sum_supset`, `weakEpsSubdiff_sum_eq_of_intrinsicInterior`, `weakEpsSubdiff_sum_subset_of_intrinsicInterior` (`Preliminaries.lean`).
- Definition 2.13: `IsKLDesingularizer`, `HasDesingularizedKLAt`, `HasKLPropertyAt`, `klPowerFun`, `hasKLPropertyAt_iff_hasLocalSubdiffKLAt`, `hasKLPropertyAt_of_nonstationary`, `exists_lojasiewiczProfile_subdiffKL_of_isDefinableEReal_of_isPolynomiallyBounded` (`Defs.lean`, `Preliminaries.lean`, `OMinimalKL.lean`).
- Remark 2.14: `subanalytic_closure_union_inter`, `subanalytic_closure_biUnion_biInter`, `subanalytic_closure_prod`, `subanalytic_closure_comp`, `subanalytic_closure_alg`, `subanalytic_of_analyticOnNhd`, `subanalytic_preimage`, `subanalytic_tuple_map`; continuity counterexample `not_subanalytic_preimage_discontinuous` (`TameClosure.lean`).
- Remark 2.15: `semialgebraic_closure_add_mul`, `semialgebraic_closure_comp`, `isDefinable_marginal_inf_graph`, `isSemialgebraic_marginal_inf_graph`, `isDefinableEReal_marginal_inf`, `isSemialgebraic_marginal_inf`, `isDefinable_highOrderMoreauEnv_graph`, `isSemialgebraic_highOrderMoreauEnv_graph`, `isDefinableEReal_highOrderMoreauEnv`, `isSemialgebraicEReal_highOrderMoreauEnv`, `isDefinableEReal_highOrderMoreauEnv_of_weaklyConvex`, `isSemialgebraicEReal_highOrderMoreauEnv_of_weaklyConvex`, `isSubanalytic_of_isSemialgebraic`, `isSubanalyticMap_of_isSemialgebraicMap`, `isSubanalytic_graph_of_isSemialgebraicEReal`, `isDefinable_restrictedAnalytic_of_isSemialgebraic`, `isDefinableEReal_restrictedAnalytic_of_isSemialgebraicEReal`, `isSemialgebraic_frechetSubdiff_graph`, `isSemialgebraic_limitingSubdiff_graph`, `isSemialgebraic_innerFrechetSubdiff_graph`, `isSemialgebraic_innerLimitingSubdiff_graph`; `⊥`-necessity counterexamples `counterexample_marginal_inf_eq_bot`, `counterexample_moreauEnv_semialgebraic_eq_bot` (`TameClosure.lean`).

### Section 3: Inexact Proximal Methods

- Algorithm 1 & Definition 3.1: `InexactZeroScheme`, `nullIterSet`, `nonNullIndex`, `nonNullSeq` (`Defs.lean`).
- Remark 3.2: `InexactZeroScheme.nullIter_mem_iff_tfae`, `InexactZeroScheme.eps_le_r_all`, `InexactZeroScheme.tendsto_eps_zero_iff_infinite_nullIter`, `InexactZeroScheme.tendsto_r_zero_iff_infinite_nullIter`, `InexactZeroScheme.norm_d_eq_of_notMem_nullIter`, `InexactZeroScheme.r_lt_norm_d_of_notMem_nullIter`, `InexactZeroScheme.eps_le_norm_d_of_notMem_nullIter`, `InexactZeroScheme.norm_G_le_three_mul_norm_d`, `InexactZeroScheme.bounds_of_finite_nullIter` (`ContinuousFramework.lean`).
- Proposition 3.3: `InexactZeroScheme.tendsto_eps_zero_iff_exists_infinite_g_tendsto`, `InexactZeroScheme.tendsto_g_iff_tendsto_d_along_infinite`, `InexactZeroScheme.tendsto_G_of_tendsto_g_or_d_along_infinite` (`ContinuousFramework.lean`).
- Lemma 3.4: `ostrowski_clusterSet_compact_connected`, `tendsto_of_isolated_clusterSet_of_ostrowski` (`ContinuousFramework.lean`).
- Theorem 3.5: `convergence_zero_scheme` (`ContinuousFramework.lean`).
- Proposition 3.6: `nonNullIndex_strictMono`, `nonNullIndex_notMem_nullIter`, `nonNullSeq_succ_eq`, `nonNullSeq_ne_succ`, `exists_tendsto_atTop_eq_nonNullSeq`, `clusterSet_nonNullSeq_eq`, `tendsto_iff_tendsto_nonNullSeq` (`ContinuousFramework.lean`).
- Proposition 3.7 (repaired): `convergence_irg_constant` (`ContinuousFramework.lean`); counterexample `errata_counterexample_prop_3_7_tau2_and_disjunction` (`ErrataCounterexamples.lean`).
- Proposition 3.8 (repaired): `convergence_irg_kl`, `convergence_irg_kl_rates` (`ContinuousFramework.lean`); counterexamples `errata_counterexample_prop_3_8_kl` (`ErrataCounterexamples.lean`) and `prop38_theta_gt_mu_divergent_counterexample` (`Prop38OscillationCounterexample.lean`).
- Algorithm 2: `InexactPPM` (`Defs.lean`).
- Proposition 3.9: `hasGradientAt_moreauEnv_of_weaklyConvex`, `gradient_moreauEnv_of_weaklyConvex`, `contDiff_one_moreauEnv_of_weaklyConvex`, `satisfiesDescent_moreauEnv_of_weaklyConvex`, `stationary_of_moreauEnv_stationary` (`InexactPPM.lean`).
- Remark 3.10: `InexactPPM.norm_gSeq_sub_gradient_le`, `InexactPPM.toInexactZeroScheme` (`InexactPPM.lean`).
- Theorem 3.11: `convergence_ppm` (`InexactPPM.lean`).
- Theorem 3.12 (generalized by omitting redundant `ε₀ ≤ r₀`): `convergence_kl_ppm`, `convergence_kl_ppm_rates` (`InexactPPM.lean`).
- Remark 3.13: `compositeProxOp_isMinOn_quadApprox`, `compositeProxOp_fermat`, `continuous_forwardStep`, `continuous_compositeProxOp`, `continuous_gradMap`, `stationary_of_gradMap_eq_zero` (`InexactPGM.lean`).
- Algorithm 3: `InexactPGM` (`Defs.lean`).
- Proposition 3.14: `InexactPGM.norm_p_sub_compositeProxOp_le`, `InexactPGM.x_succ_eq_add_step_smul_dir`, `InexactPGM.lam_le_step`, `InexactPGM.step_le_two_mul_lam`, `InexactPGM.norm_gSeq_sub_gradMap_le`, `InexactPGM.inner_gradMap_dir_le`, `InexactPGM.toInexactZeroScheme` (`InexactPGM.lean`).
- Proposition 3.15: `InexactPGM.exists_weakEpsSubdiff_decomp` (`InexactPGM.lean`).
- Proposition 3.16: `ipgmC1`, `ipgmC2`, `InexactPGM.dir_norm_sq_est_ereal`, `InexactPGM.dir_norm_sq_est` (`Defs.lean`, `InexactPGM.lean`).
- Theorem 3.17: `ipgmConst`, `stationarity_of_pgm` (`Defs.lean`, `InexactPGM.lean`).
- Remark 3.18: `InexactPGM.adaptive_descent_ereal`, `InexactPGM.adaptive_descent` (`InexactPGM.lean`).
- Definition 3.19 & Eq. (3.35): `VariationalAnalysis.forwardBackwardEnvelope`, `forwardBackwardSurrogate`, `hasGradientAt_forwardBackwardEnvelope_of_weaklyConvex`, `contDiff_one_toReal_forwardBackwardSurrogate` (`Defs.lean`, `IPGMGlobalKL.lean`).
- Proposition 3.20: `properties_surrogate_explicit`, `properties_surrogate`, `properties_surrogate_toReal` (`IPGMGlobalKL.lean`).
- Lemma 3.21: `rpow_tail_le_of_rpow_succ_le_sub` (`ContinuousFramework.lean`).
- Theorem 3.22: `convergence_rate_ipgm`, `convergence_rate_ipgm_rates` (`IPGMGlobalKL.lean`).
- Remark 3.23: `remark_kl_surrogate_analytic_semialgebraic`, `remark_kl_surrogate_semialgebraic`, `remark_kl_surrogate_semialgebraic_of_contDiff_two` (`SurrogateKL.lean`).
- Algorithm 4 & Remark 3.24: `InexactFB`, `InexactFB.objective_strict_descent`, `ipgm_convex_stopping_choices`, `ipgm_convex_second_choice` (`Defs.lean`, `ComparisonAndImage.lean`).

### Section 4: Nonconvex Image Restoration & Non-Vacuity Witnesses

- Section 4 nonconvex image restoration problem, Lipschitz gradient `L = 2 ‖A‖₁ ‖A‖_∞`, real-analyticity, semialgebraic convex `g`, primal-dual weak duality, duality-gap stopping rule, exact `ipgmSurrogateConst = λ / 512`, and global KL convergence + rates: `imageRestoreObj_nonneg`, `analyticOnNhd_imageRestoreSmooth`, `gradient_imageRestoreSmooth`, `lipschitzGrad_imageRestoreSmooth`, `satisfiesDescent_imageRestoreSmooth`, `isWeaklyConvex_zero_imageRestoreNonsmooth`, `isSemialgebraicEReal_imageRestoreNonsmooth`, `imageRestore_weak_duality`, `imageRestore_dualGap_primal_eq`, `imageRestore_stop_by_dual_gap`, `imageRestore_ipgmSurrogateConst_eq`, `imageRestore_ipgm_converges`, `imageRestore_ipgm_converges_rates` (`ComparisonAndImage.lean`).
- Joint 2D non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` with infinitely many null and non-null steps and non-convex weakly convex regularizers: `exists_nontrivial_inexactPPM_2d` and `exists_nontrivial_inexactPGM_2d` (`WitnessesAndErrata.lean`).
