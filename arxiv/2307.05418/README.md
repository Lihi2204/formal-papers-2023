# Stability and Genericity of Bang-Bang Controls in Affine Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alberto Domínguez Corella and Gerd Wachsmuth, *"Stability and Genericity of Bang-Bang Controls in Affine Problems"* ([arXiv:2307.05418v2](https://arxiv.org/abs/2307.05418v2), *SIAM Journal on Control and Optimization*, 2024, DOI: [10.1137/23m1586446](https://doi.org/10.1137/23m1586446)).

## Source & Attribution

- **Title**: *Stability and Genericity of Bang-Bang Controls in Affine Problems*
- **Author(s)**: Alberto Domínguez Corella, Gerd Wachsmuth
- **Copyright**: Copyright © 2024 Alberto Domínguez Corella, Gerd Wachsmuth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.05418v2 (`arXiv:2307.05418v2`); DOI: https://doi.org/10.1137/23m1586446; SIAM Journal on Control and Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, corollaries, repairs, and counterexamples reside in `namespace Papers.arxiv_2307_05418`, compile without `sorry`, and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized sections**: All numbered definitions, assumptions, lemmas, propositions, theorems, and corollaries of **Section 2** (abstract model, weak compactness, bang-bang characterization, growth modulus), **Section 3** (dentability, Radon–Nikodým property, Tikhonov well-posedness, Stegall's variational principle, genericity of bang-bang strict global minimizers), **Section 4** (localized/local/global solution mappings, upper/lower hemicontinuity characterization, local and global stability under linear perturbations), **Section 5** (first-order optimality, strong metric subregularity of the optimality mapping, $L^p$-Tikhonov regularization), **Section 6.1** (affine ODE optimal control example and verification of the standing assumption, plus an explicit 1D joint non-vacuity witness), and **Appendix A.1–A.2** (equi-integrability, measurable normal-cone frames, Visintin's extremal Schur property, extreme-point characterization of $L^p$ selections, and the weak clustering principle).
- **Repaired source statements**: Three statements in the source manuscript require side conditions for literal validity (Lemma `exissequ` in Appendix A.2, Proposition `imbang` in Section 4.2, and Theorem `regloc` in Section 5.3). For each, both a standard-Lean-axioms counterexample to the literal statement and a sharp repaired theorem are formalized; all downstream results in the paper remain unaffected and are proved in full. See [Formalization Notes](#formalization-notes) for details.
- **Expository examples not formalized**: **Sections 6.2 and 6.3** (elliptic PDE control and 2D Navier–Stokes velocity tracking) are prose illustrations citing external PDE well-posedness and regularity theorems (`[Casaselliptic]`, `[Elliptic]`, `[Casasfluids]`) with no numbered theorems, lemmas, or formal proofs in the source paper; they are outside the formalized scope.

## Module Architecture

| Module | Source Section | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 2, 4, 5 | `feasibleSet`, `StandingAssumption`, `minimalityRadius`, `strictMinimalityRadius`, `IsBangBang`, `dualityPairing`, `localizedSolMap`, `HasLocalStabilityProp`, `stabilityRadius`, `HasObjGateauxDerivAt`, `SwitchingAssumption`, `optimalityMap`, `IsStronglySubregular`, `subregularityRadius`, `pRegObjective` |
| `EquiIntegrable.lean` | Appendix A.1 | `equiIntegrable_of_isCompact_closure_toWeakSpace`, `tight_of_isCompact_closure_toWeakSpace`, `tendsto_of_tendsto_toWeakSpace_of_ae_le_liminf` |
| `MeasurableNormalCone.lean` | Appendix A.1 | `isEffrosMeasurable_convexNormalCone`, `exists_measurable_orthonormalFrame_convexNormalCone_ae` |
| `Visintin.lean` | Appendix A.1 | `tendsto_inner_of_tendsto_toWeakSpace_of_normalFrame`, `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints`, `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_sigmaFinite`, `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_const` |
| `Clustering.lean` | Appendix A.2 | `lpSelectionSet`, `exists_distinct_midpoint_mem_lpSelectionSet`, `extremePoints_lpSelectionSet_eq`, `exists_seq_extremePoints_tendsto_toWeakSpace`, `exists_seq_norm_sub_eq_and_tendsto_toWeakSpace` |
| `WeakCompactness.lean` | Section 2.1 | `isCompact_toWeakSpace_feasibleSet`, `isSeqCompact_toWeakSpace_feasibleSet`, `exists_globalMinimizer`, `exists_globalMinimizer_perturbed` |
| `BangBang.lean` | Section 2.2 | `tendsto_of_tendsto_toWeakSpace_of_isBangBang`, `exists_seq_norm_sub_eq_and_tendsto_toWeakSpace_of_not_isBangBang`, `isBangBang_iff_forall_tendsto_of_tendsto_toWeakSpace`, `exists_norm_sub_eq_and_obj_le_add_of_not_isBangBang` |
| `Growth.lean` | Section 2.3 | `isBangBang_and_isStrictLocalMinimizer_of_growth`, `exists_monotone_growth_of_isStrictLocalMinimizer_of_isBangBang` |
| `Genericity.lean` | Sections 3.1–3.3 | `slice`, `IsDentable`, `HasRNP`, `hasRNP_feasibleSet`, `IsStrongMinimizer`, `isStrongMinimizer_iff_isBangBang_and_isStrictGlobalMinimizer`, `IsWellPosed`, `isWellPosed_iff_exists_isBangBang_isStrictGlobalMinimizer`, `IsResidualSet`, `IsGenericSet` |
| `Stegall.lean` | Section 3.3 | `isGenericSet_isWellPosed_perturbedObj`, `isGenericSet_exists_isBangBang_isStrictGlobalMinimizer`, `exists_norm_le_and_isBangBang_isStrictGlobalMinimizer` |
| `Hemicontinuity.lean` | Sections 4.1–4.2 | `nonempty_localizedSolMap`, `isClosed_localizedSolMap`, `lowerHemicontinuousAt_zero_iff_seq`, `upperHemicontinuousAt_and_isCompact_zero_iff_seq`, `isBangBang_of_lowerHemicontinuousAt_localizedSolMap`, `isBangBang_of_lowerHemicontinuousAt_localizedSolMap_of_lt_strictMinimalityRadius`, `hemicontinuity_tfae_localizedSolMap`, `hemicontinuity_tfae_globalSolMap`, `isBangBang_of_unique_isLocalMinimizer_of_upperHemicontinuousAt_localSolMap`, `imbang_counterexample` |
| `Stability.lean` | Section 4.3 | `isLocallyStableAt_iff_isBangBang_and_isStrictLocalMinimizer`, `stabilityRadius_eq_strictMinimalityRadius_of_isBangBang_of_isStrictLocalMinimizer`, `stabilityRadius_eq_strictMinimalityRadius_of_isLocallyStableAt`, `isGloballyStableAt_iff_isBangBang_and_isStrictGlobalMinimizer`, `stabilityRadius_eq_top_of_isGloballyStableAt` |
| `Subregularity.lean` | Sections 5.1–5.3 | `nonneg_dualityPairing_of_isLocalMinimizer`, `isCriticalPoint_of_isLocalMinimizer`, `subregularityRadius_le_criticalRadius`, `isLocallyIsolatedCriticalPoint_of_isStronglySubregular`, `isBangBang_of_isStronglySubregular`, `isStronglySubregular_iff_isBangBang_and_isLocallyIsolatedCriticalPoint`, `subregularityRadius_eq_criticalRadius_of_isStronglySubregular`, `hasObjGateauxDerivAt_pRegObjective`, `tendsto_zero_of_isLocalMinimizer_pRegObjective` |
| `ODEExample.lean` | Section 6.1 | `AffineODEData`, `integral_gronwall`, `existsUnique_affineODEState`, `affineODEState`, `tendsto_affineODEState_of_tendsto_toWeakSpace`, `affineODEObj`, `affineODE_standingAssumption`, `odeWitness_standingAssumption`, `odeWitness_switchingAssumption`, `odeWitness_isBangBang`, `odeWitness_isStrictGlobalMinimizer`, `odeWitness_isStronglySubregular` |
| `Errata.lean` | Errata witnesses | `exissequ_counterexample_unbounded`, `regloc_counterexample_open_ball` |

## Source Correspondence Index

- **Appendix A.1 (`stability_bang_bang.tex:1080–1270`)**:
  - Lemma `lem:equi-integrable` → `equiIntegrable_of_isCompact_closure_toWeakSpace`, `tight_of_isCompact_closure_toWeakSpace`
  - Lemma `lem:weak_gives_strong_nonneg` → `tendsto_of_tendsto_toWeakSpace_of_ae_le_liminf`
  - Lemma `measissues` → `isEffrosMeasurable_convexNormalCone`, `isEffrosMeasurable_convexNormalCone_of_isCompact`
  - Lemma `norconlem` → `exists_measurable_orthonormalFrame_convexNormalCone`, `exists_measurable_orthonormalFrame_convexNormalCone_ae`
  - Lemma `preplemapp` → `tendsto_inner_of_tendsto_toWeakSpace_of_normalFrame`
  - Theorem `Visintinthm` → `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints`
  - Corollary `corynq` → `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_sigmaFinite`, `tendsto_of_tendsto_toWeakSpace_of_ae_mem_extremePoints_of_isCompact_convex`
- **Appendix A.2 (`stability_bang_bang.tex:1276–1336`)**:
  - Definition $\mathcal S^p_G$ → `lpSelectionSet`
  - Lemma `extpointlem` → `exists_distinct_midpoint_mem_lpSelectionSet`, `extremePoints_lpSelectionSet_eq`
  - Lemma `exissequ` (repaired) → `exists_seq_extremePoints_tendsto_toWeakSpace`; counterexample `exissequ_counterexample_unbounded`
  - Theorem `Clustering` → `exists_seq_norm_sub_eq_and_tendsto_toWeakSpace`
- **Section 2 (`stability_bang_bang.tex:148–346`)**:
  - Eq. (`conset`), (`cost`), Assumption `standingass` → `feasibleSet`, `StandingAssumption`
  - Proposition `wcfs` → `isCompact_toWeakSpace_feasibleSet`, `isSeqCompact_toWeakSpace_feasibleSet`
  - Proposition 2.4 → `exists_globalMinimizer`, `exists_globalMinimizer_perturbed`
  - Proposition 2.5 → `tendsto_of_tendsto_toWeakSpace_of_isBangBang`
  - Proposition `csequences` → `exists_seq_norm_sub_eq_and_tendsto_toWeakSpace_of_not_isBangBang`
  - Theorem `cor:equiv` → `isBangBang_iff_forall_tendsto_of_tendsto_toWeakSpace`
  - Corollary `VpCasas` → `exists_norm_sub_eq_and_obj_le_add_of_not_isBangBang`
  - Proposition 2.10 → `isBangBang_and_isStrictLocalMinimizer_of_growth`
  - Proposition `growthbang` → `exists_monotone_growth_of_isStrictLocalMinimizer_of_isBangBang`
- **Section 3 (`stability_bang_bang.tex:365–497`)**:
  - Dentability & RNP → `slice`, `IsDentable`, `HasRNP`
  - Proposition `RNPconset` → `hasRNP_feasibleSet` (proved directly via $L^2$-norm maximization)
  - Proposition `strongmin` → `isStrongMinimizer_iff_isBangBang_and_isStrictGlobalMinimizer`
  - Corollary `wpbb` → `isWellPosed_iff_exists_isBangBang_isStrictGlobalMinimizer`
  - Theorem `Stegallvp` → `isGenericSet_isWellPosed_perturbedObj` (self-contained proof via Baire Category and $L^2$-norm maximization)
  - Theorem `bbg` → `isGenericSet_exists_isBangBang_isStrictGlobalMinimizer`
  - Corollary `bbSteg` → `exists_norm_le_and_isBangBang_isStrictGlobalMinimizer`
- **Section 4 (`stability_bang_bang.tex:509–781`)**:
  - Proposition `exisper`, `nonemptysm` → `nonempty_localizedSolMap`, `isClosed_localizedSolMap`, `nonempty_and_isClosed_localizedSolMap`
  - Sequential LHC / `uhc` → `lowerHemicontinuousAt_zero_iff_seq`, `upperHemicontinuousAt_and_isCompact_zero_iff_seq`
  - Proposition `imbang` (repaired) → `isBangBang_of_lowerHemicontinuousAt_localizedSolMap`, `isBangBang_of_lowerHemicontinuousAt_localizedSolMap_of_lt_strictMinimalityRadius`; counterexample `imbang_counterexample`
  - Proposition 4.6 → `upperHemicontinuousAt_localizedSolMap_of_isBangBang`
  - Theorem `thmhemi` → `hemicontinuity_tfae_localizedSolMap`
  - Corollary `corgbl` → `hemicontinuity_tfae_globalSolMap`
  - Corollary 4.10 → `isBangBang_of_unique_isLocalMinimizer_of_upperHemicontinuousAt_localSolMap`
  - Theorem `lclystable` → `isLocallyStableAt_iff_isBangBang_and_isStrictLocalMinimizer`, `stabilityRadius_eq_strictMinimalityRadius_of_isBangBang_of_isStrictLocalMinimizer`, `stabilityRadius_eq_strictMinimalityRadius_of_isLocallyStableAt`
  - Global stability corollary → `isGloballyStableAt_iff_isBangBang_and_isStrictGlobalMinimizer`
- **Section 5 (`stability_bang_bang.tex:795–931`)**:
  - Lemma `Fonc` → `nonneg_dualityPairing_of_isLocalMinimizer`, `isCriticalPoint_of_isLocalMinimizer`
  - Proposition `genprop0` → `subregularityRadius_le_criticalRadius`, `isLocallyIsolatedCriticalPoint_of_isStronglySubregular`
  - Lemma `lemma0` → `isBangBang_of_isStronglySubregular`, `isBangBang_of_isLocalMinimizer_of_isStronglySubregular`
  - Theorem `subregthm` → `isStronglySubregularWith_of_lt_criticalRadius`, `isStronglySubregular_iff_isBangBang_and_isLocallyIsolatedCriticalPoint`, `subregularityRadius_eq_criticalRadius_of_isStronglySubregular`
  - Theorem `regloc` (repaired) → `hasObjGateauxDerivAt_pRegObjective`, `tendsto_zero_of_isLocalMinimizer_pRegObjective`; counterexample `regloc_counterexample_open_ball`
- **Section 6.1 (`stability_bang_bang.tex:965–1000`)**:
  - Equations `costexa1`–`consetexa1`, verification of `standingass`, and concrete joint non-vacuity witness → `AffineODEData`, `existsUnique_affineODEState`, `tendsto_affineODEState_of_tendsto_toWeakSpace`, `affineODE_standingAssumption`, `odeWitness_standingAssumption`, `odeWitness_switchingAssumption`, `odeWitness_isBangBang`, `odeWitness_isStrictGlobalMinimizer`, `odeWitness_isStronglySubregular`

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2307_05418'
lake exe axioms --module 'Papers.arxiv_2307_05418'
```

## Formalization Notes

This document records three minor statement discrepancies identified while formalizing Alberto Domínguez Corella and Gerd Wachsmuth, *"Stability and Genericity of Bang-Bang Controls in Affine Problems"* ([arXiv:2307.05418v2](https://arxiv.org/abs/2307.05418v2), `stability_bang_bang.tex`, DOI: `10.1137/23m1586446`). In all three cases, an explicit counterexample to the literal statement is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), a sharp repaired theorem is proved in the formalization, and all downstream results in the paper hold intact without modification.

---

### 1. Missing Integrable Bound in Lemma `exissequ` (`stability_bang_bang.tex:1295–1306`)

### Literal Source Statement
Lemma `exissequ` (`stability_bang_bang.tex:1295–1306`, `arXiv:2307.05418v2`) assumes that $(X, \mathcal A, \mu)$ is a non-atomic $\sigma$-finite measure space, $F : X \twoheadrightarrow \mathbb R^m$ is measurable with nonempty compact convex values, $p \in [1, \infty)$, and $f \in L^p(X)^m$ satisfies $f(x) \in F(x)$ a.e., and concludes that there exists $\{f_n\}_{n \in \mathbb N} \subset L^p(X)^m$ with $f_n(x) \in \mathrm{ext}\,F(x)$ a.e. and $f_n \rightharpoonup f$ weakly in $L^p(X)^m$.

### Discrepancy and Counterexample
Over a non-finite $\sigma$-finite measure space, compact-convex-valued measurable multifunctions $F$ need not admit an $L^p$-integrable upper bound, so $\mathcal S^p_{\mathrm{ext}\,F}$ can be empty even when $\mathcal S^p_F$ is nonempty (note that the cited reference `[Anhand, Proposition 6.4.27]` includes an $L^p$-integrably bounded assumption).

- **Formalized counterexample**: `Papers.arxiv_2307_05418.exissequ_counterexample_unbounded` in [`Errata.lean`](Papers/arxiv_2307_05418/Errata.lean) constructs $(X, \mu) = (\mathbb R, \mathrm{volume})$, $m = 1$, $p = 1$, $F(x) = \{v \in \mathbb R^1 : v_0 \in [-1, 1]\}$, and $f = 0 \in \mathcal S^1_F$. Every a.e. selection of $\mathrm{ext}\,F(x) = \{-1, 1\}$ has norm $1$ a.e. and therefore fails to be $L^1$-integrable on $\mathbb R$, so $\mathcal S^1_{\mathrm{ext}\,F} = \emptyset$.

### Repair and Downstream Impact
- **Repaired theorem**: `Papers.arxiv_2307_05418.exists_seq_extremePoints_tendsto_toWeakSpace` in [`Clustering.lean`](Papers/arxiv_2307_05418/Clustering.lean) adds the missing $L^p$-integrable domination assumption (`∃ g : X → ℝ, MemLp g p μ ∧ ∀ᵐ x ∂μ, ∀ v ∈ F x, ‖v‖ ≤ g x`).
- **Downstream results**: Theorem `Clustering` (`stability_bang_bang.tex:1310–1336`) applies Lemma `exissequ` only to $G(x) = [\alpha(x), \beta(x)]$ for $\alpha, \beta \in L^1(X)^m$, which is automatically dominated by $|\alpha| + |\beta| \in L^1(X)$. Hence Theorem `Clustering` and all main sections (which work under finite measure and compact $U$) hold without additional hypotheses.

---

### 2. Missing Localization / Membership Hypothesis in Proposition `imbang` (`stability_bang_bang.tex:570–607`)

### Literal Source Statement
Proposition `imbang` (`stability_bang_bang.tex:570–607`, `arXiv:2307.05418v2`) assumes that $u^* \in \mathcal U$ is a strict local minimizer and that there exists $\gamma > 0$ such that the localized solution mapping $\mathcal S_{u^*,\gamma}$ is lower hemicontinuous at $0$, and concludes that $u^*$ is bang-bang.

### Discrepancy and Counterexample
When $\gamma \ge \bar r_{u^*}$ (where $\bar r_{u^*}$ is the minimality radius of $u^*$), $u^*$ need not be a global minimizer on the $\gamma$-ball $\{u \in \mathcal U : \|u - u^*\|_{L^1} \le \gamma\}$, so $\mathcal S_{u^*,\gamma}(0)$ need not equal $\{u^*\}$ (indeed $u^*$ may fail to belong to $\mathcal S_{u^*,\gamma}(0)$, contrary to line 586 of the source proof).

- **Formalized counterexample**: `Papers.arxiv_2307_05418.imbang_counterexample` in [`Hemicontinuity.lean`](Papers/arxiv_2307_05418/Hemicontinuity.lean) takes $X = [0, 1]$ with Lebesgue measure, $m = 1$, $U = [-1, 1]$,
  $$\mathcal J(u) = \Bigl(\int_0^1 u(t)\,dt\Bigr)^2 \Bigl(1 - 2\int_0^1 u(t)\,dt\Bigr) + \int_0^1 \Bigl(\int_0^x u(t)\,dt - x\int_0^1 u(t)\,dt\Bigr)^2\,dx,$$
  $u^* \equiv 0$, and $\gamma = 2$. Then $u^*$ is a non-bang-bang strict local minimizer ($\mathcal J(u) > 0$ for $0 < \|u\|_{L^1} \le 1/4$), while on $\{u \in \mathcal U : \|u - u^*\|_{L^1} \le 2\}$ the linear objective $\mathcal J(u) - \langle \xi, u \rangle$ attains its unique minimum at $\tilde u \equiv 1$ for every $\|\xi\|_{L^\infty} < 7/8$. Thus $\mathcal S_{u^*,2}$ is constantly $\{\tilde u\}$ near $0$ and is lower hemicontinuous at $0$, yet $u^*$ is not bang-bang.

### Repair and Downstream Impact
- **Repaired theorems**: `Papers.arxiv_2307_05418.isBangBang_of_lowerHemicontinuousAt_localizedSolMap` (assuming $u^* \in \mathcal S_{u^*,\gamma}(0)$) and `Papers.arxiv_2307_05418.isBangBang_of_lowerHemicontinuousAt_localizedSolMap_of_lt_strictMinimalityRadius` (assuming $0 < \gamma < \hat r_{u^*}$) in [`Hemicontinuity.lean`](Papers/arxiv_2307_05418/Hemicontinuity.lean).
- **Downstream results**: Theorem `thmhemi` (`stability_bang_bang.tex:658–673`), Corollary `corgbl`, and Theorem `lclystable` assume $\gamma \in (0, \hat r_{u^*})$ (or $\gamma < \hat\gamma_{u^*} \le \hat r_{u^*}$) and hold verbatim.

---

### 3. Open-Ball vs. Closed-Ball Localization in Theorem `regloc` (`stability_bang_bang.tex:915–931`)

### Literal Source Statement
Theorem `regloc` (`stability_bang_bang.tex:915–931`, `arXiv:2307.05418v2`) states that if $u^* \in \mathcal U$ is a critical point and the optimality mapping $\Phi$ is strongly subregular at $u^*$, then for every $\varepsilon > 0$ there exists $\eta_\varepsilon > 0$ such that $\eta < \eta_\varepsilon$ implies $\|u_\eta - u^*\|_{L^1} < \varepsilon$ for every local minimizer $u_\eta$ of $\mathcal P_p(\eta)$ satisfying $\|u_\eta - u^*\|_{L^1} < \hat\kappa_{u^*}$.

### Discrepancy and Counterexample
By definition of $\hat\kappa_{u^*}$, strong metric subregularity furnishes a uniform $(\varepsilon, \delta_\varepsilon)$-modulus on each smaller closed ball $\{u \in \mathcal U : \|u - u^*\|_{L^1} \le \kappa\}$ with $0 < \kappa < \hat\kappa_{u^*}$, rather than uniformly across the full open ball $\|u - u^*\|_{L^1} < \hat\kappa_{u^*}$. As a result, sequences of local minimizers $u_\eta$ inside the open $\hat\kappa_{u^*}$-ball can fail to converge to $u^*$ (e.g., if critical points approach the boundary of the $\hat\kappa_{u^*}$-ball or cluster near a boundary degenerate critical point).

- **Formalized counterexample**: `Papers.arxiv_2307_05418.regloc_counterexample_open_ball` in [`Errata.lean`](Papers/arxiv_2307_05418/Errata.lean) uses $X = [0, 1]$ with Lebesgue measure, $m = 1$, $U = [-1, 1]$, $p = 2$, $\mathcal J(u) = \varphi(\int_0^1 u(t)\,dt)$ with the $C^1$ potential
  $$\varphi(x) = \begin{cases} x^3 + \frac{1}{2} x^4 \sin(1/x), & x < 0, \\ x^3, & x \ge 0, \end{cases}$$
  and $u^* \equiv -1$. Then $u^*$ is a bang-bang local minimizer with $\Phi$ strongly subregular at $u^*$ and $\hat\kappa_{u^*} = 1$, yet for arbitrarily small $\eta_k \to 0^+$ the regularized functional $\mathcal P_2(\eta_k)$ has local minimizers $u_{\eta_k}$ satisfying $1/2 \le \|u_{\eta_k} - u^*\|_{L^1} < 1 = \hat\kappa_{u^*}$.

### Repair and Downstream Impact
- **Repaired theorem**: `Papers.arxiv_2307_05418.tendsto_zero_of_isLocalMinimizer_pRegObjective` in [`Subregularity.lean`](Papers/arxiv_2307_05418/Subregularity.lean) restricts $u_\eta$ to any smaller closed ball $\|u_\eta - u^*\|_{L^1} \le \kappa$ with $0 < \kappa < \hat\kappa_{u^*}$. Theorem `regloc` is the final result of Section 5 and has no downstream theorems in the paper depending on it.
