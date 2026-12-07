# Formalization of *A note on null distance and causality encoding* (`arXiv:2306.17128v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on null distance and causality encoding*
- **Author(s)**: Gregory J. Galloway
- **Copyright**: Copyright © 2023 Gregory J. Galloway (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.17128 (`arXiv:2306.17128v1`); arXiv gr-qc (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, theorems, corollaries, remarks, and spacetime examples in Gregory J. Galloway's preprint *A note on null distance and causality encoding* (`main.tex`, `arXiv:2306.17128v1`, lines 296–409).

- **Statement discrepancy and repair**: One remark at `main.tex:360` (*"Future and past Cauchy hypersurfaces are necessarily connected."*) is false in general for one-sided future-only or past-only Cauchy hypersurfaces. The Lean formalization commits explicit connected `2`-dimensional wedge spacetime counterexamples (`not_isPreconnected_futureCauchy_wedge_counterexample` and `not_isPreconnected_pastCauchy_wedge_counterexample`) together with the sharp two-sided repair (`isPreconnected_of_both_future_and_past_cauchy`, assuming both `IsFutureCauchy` and `IsPastCauchy`), and proves all downstream theorems in full; see [Formalization Notes](#formalization-notes).

## Module Structure

### Paper Formalization (`Papers/arxiv_2306_17128/`)

- [`Papers/arxiv_2306_17128/Defs.lean`](Papers/arxiv_2306_17128/Defs.lean): Definitions of `IsFutureCausallyComplete` and `IsPastCausallyComplete`, ambient-closure characterization, time-reversal duality, subsequence extraction, compactness criteria, and piecewise-smooth null distance (`IsPastCausalCurveOn`, `IsPiecewiseCausalCurveOn`, `piecewiseNullLength_eq_sum`, `piecewiseNullEDist`, `piecewiseNullDist`).
- [`Papers/arxiv_2306_17128/FutureCausalCompleteness.lean`](Papers/arxiv_2306_17128/FutureCausalCompleteness.lean): Equivalence `piecewiseNullDist = nullDist`, equivalence of `IsCauchySurface` and `IsLipCauchySurface` on time-function level sets under global hyperbolicity, equivalence `CausalLe ↔ LipCausalLe` under `IsGloballyHyperbolic`, Theorems 1–2 (`ssglobal_theorem`, `ssglobal_theorem_piecewiseNullDist`, `bgglobal_theorem`, `bgglobal_theorem_isCauchySurface`), properness characterizations (`proper_iff_forall_compact_cauchy`, `proper_iff_forall_compact_isCauchySurface`), Penrose's compactness property for `J⁻(p) ∩ S`, future-Cauchy encoding remarks, Galloway's Lemma 4 (`fcc_lemma`), Theorem 3 (`gglobal_theorem`, `gglobal_theorem_piecewiseNullDist`), Corollary 5 (`gglobal2_corollary`, `gglobal2_corollary_piecewiseNullDist`), and Cauchy-slice remarks.
- [`Papers/arxiv_2306_17128/PuncturedMinkowski.lean`](Papers/arxiv_2306_17128/PuncturedMinkowski.lean): General `(1 + n)`-dimensional (`n ≥ 1`) punctured Minkowski space `(EuclideanSpace ℝ (Fin n) × ℝ) \ {(0, 1)}` slices (`t = t₀ < 1`) and hyperboloids (`t = √(a² + ∑ i, (x i)²)` for `a ∈ (0, 1)`).
- [`Papers/arxiv_2306_17128/Examples.lean`](Papers/arxiv_2306_17128/Examples.lean): Connected `2`-dimensional wedge counterexamples for one-sided future/past Cauchy hypersurfaces, disconnected time-function level-set witness, non-encoding punctured Minkowski witnesses (`not_encodesCausality_timeFunction_witness`, `not_encodesCausality_piecewiseNullDist_witness`), and compact-slice `Circle × ℝ` witnesses (`compact_slice_circle_prod_witness`, `compact_slice_circle_prod_piecewise_witness`).
- [Formalization Notes](#formalization-notes): Details of the `main.tex:360` connectedness discrepancy, Lean counterexamples, two-sided repair, and `main.tex:318` piecewise-smooth vs. locally Lipschitz causality equivalence results.

### Supporting Lorentzian Geometry Infrastructure (`PaperLib/Geometry/Lorentzian/`)

Built on canonical `TauCeti` and `Mathlib` smooth-manifold Lorentzian carriers (`ContMDiffNondegenerateMetric`, `IsLorentzianMetric`, `TimeOrientation`, `IsTimeFunction`, `IsLocallyAntiLipschitzTimeFunction`, `CausalLe`, `LipCausalLe`, `IsCauchySurface`, `IsLipCauchySurface`, `IsGloballyHyperbolic`, `IsLipGloballyHyperbolic`, `lorentzProdMetric`, `TauCeti.sphereRoundMetric`):

- `Chronology.lean`, `TimelikeFlow.lean`, `ChronologyPushUp.lean`, `PiecewiseCausalCone.lean`: Chronological relations `I±`, complete past-timelike flow, push-up lemmas, and piecewise causal cones.
- `HalfInextendibleCurve.lean`, `NullCausalityEncoding.lean`, `ProperTimeFunction.lean`: Half-inextendible causal curves, unit-speed limit curve construction, master causality encoding theorem (`encodesCausality_of_forall_pastInextendible_meets_levelSet`), `IsProperTimeFunction`, and characterization via compact Lipschitz Cauchy level sets.
- `AcausalSurface.lean`, `CauchyHorizon.lean`, `CauchyHorizonGenerator.lean`, `CauchyHorizonSlice.lean`: Acausal sets, `edgeSet`, `IsAcausalHypersurface`, `D±`/`H±` (`futureCauchyDev`, `pastCauchyDev`, `futureCauchyHorizon`, `pastCauchyHorizon`), `IsFutureCauchy`/`IsPastCauchy`, Penrose's null geodesic generator theorem (Thm. 5.12), O'Neill's interior domain-of-dependence lemma (Lem. 14.51), Penrose Prop. 5.20, and future-Cauchy global hyperbolicity and encoding.
- `OpenSpacetime.lean`: Smooth Lorentzian metric and time-orientation restrictions to open submanifolds `U : Opens X`, Lipschitz/timelike curve lifting, and open-spacetime `IsTimeFunction` / `IsLocallyAntiLipschitzTimeFunction` transfer.

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Edgeless acausal $C^0$ spacelike hypersurface (`lines 305–309`) | `Manifold.edgeSet`, `Manifold.IsAcausalHypersurface`, `Manifold.IsEdgelessAcausal` |
| Cauchy hypersurface & global hyperbolicity (`line 310`) | `TauCeti.Manifold.IsCauchySurface`, `TauCeti.Manifold.IsGloballyHyperbolic`, `TauCeti.Manifold.IsLipCauchySurface`, `TauCeti.Manifold.IsLipGloballyHyperbolic`, `Papers.arxiv_2306_17128.causalLe_iff_lipCausalLe_of_isGloballyHyperbolic`, `Papers.arxiv_2306_17128.isLipCauchySurface_levelSet_iff_isCauchySurface_of_isLipGloballyHyperbolic` |
| Level sets of $\tau$ are edgeless acausal hypersurfaces (`lines 313–314`) | `Manifold.isEdgelessAcausal_levelSet`, `Manifold.isAcausalHypersurface_levelSet` |
| Level sets of a time function need not be connected (`line 314`) | `Papers.arxiv_2306_17128.not_isPreconnected_levelSet_witness` |
| Null length, null distance, locally anti-Lipschitz (`lines 317–334`) | `Papers.arxiv_2306_17128.IsPastCausalCurveOn`, `Papers.arxiv_2306_17128.IsPiecewiseCausalCurveOn`, `Papers.arxiv_2306_17128.piecewiseNullLength_eq_sum`, `Papers.arxiv_2306_17128.piecewiseNullDist`, `Papers.arxiv_2306_17128.piecewiseNullDist_eq_nullDist`, `TauCeti.Manifold.nullDist`, `PaperLib.Geometry.Lorentzian.IsLocallyAntiLipschitzTimeFunction` |
| Global causality encoding & non-encoding counterexample (`lines 336–340`) | `Manifold.EncodesCausality`, `Papers.arxiv_2306_17128.encodesCausality_iff_piecewiseNullDist`, `Papers.arxiv_2306_17128.not_encodesCausality_timeFunction_witness`, `Papers.arxiv_2306_17128.not_encodesCausality_piecewiseNullDist_witness` |
| Theorem 1 (`lines 344–346`) | `Papers.arxiv_2306_17128.ssglobal_theorem`, `Papers.arxiv_2306_17128.ssglobal_theorem_piecewiseNullDist` |
| Properness $\leftrightarrow$ compact Cauchy level sets (`lines 349–353`) | `Papers.arxiv_2306_17128.proper_iff_forall_compact_cauchy`, `Papers.arxiv_2306_17128.proper_iff_forall_compact_isCauchySurface`, `Papers.arxiv_2306_17128.isLipGloballyHyperbolic_of_proper` |
| Theorem 2 (`lines 356–358`) | `Papers.arxiv_2306_17128.bgglobal_theorem`, `Papers.arxiv_2306_17128.bgglobal_theorem_isCauchySurface` |
| Future-Cauchy remark (`line 360`) | `Papers.arxiv_2306_17128.bgglobal_remark_futureCauchy`, `Papers.arxiv_2306_17128.bgglobal_remark_futureCauchy_piecewiseNullDist` |
| Connectedness remark for one-sided Cauchy slices (`line 360`) | Refuted by `not_isPreconnected_futureCauchy_wedge_counterexample`, `not_isPreconnected_pastCauchy_wedge_counterexample`; repaired by `isPreconnected_of_both_future_and_past_cauchy` |
| Future and past Cauchy $\implies$ Cauchy hypersurface (`line 361`) | `Papers.arxiv_2306_17128.isCauchySurface_of_isFutureCauchy_and_isPastCauchy`, `Papers.arxiv_2306_17128.isLipCauchySurface_of_isFutureCauchy_and_isPastCauchy` |
| Future & past causal completeness (`lines 363–364`) | `Papers.arxiv_2306_17128.IsFutureCausallyComplete`, `Papers.arxiv_2306_17128.IsPastCausallyComplete` |
| Punctured $(1+n)$-Minkowski slice $t = t_0 < 1$, $n \ge 1$ (`lines 364–365`) | `Papers.arxiv_2306_17128.puncturedMinkowski_slice_isFutureCausallyComplete_not_isFutureCauchy` |
| Punctured $(1+n)$-Minkowski hyperboloid $t = \sqrt{a^2 + \sum_i (x^i)^2}$, $a \in (0, 1)$, $n \ge 1$ (`line 365`) | `Papers.arxiv_2306_17128.puncturedMinkowski_hyperboloid_isFutureCausallyComplete_neither` |
| Compact $\implies$ future/past causally complete (`line 366`) | `Papers.arxiv_2306_17128.isFutureCausallyComplete_of_isCompact`, `Papers.arxiv_2306_17128.isPastCausallyComplete_of_isCompact` |
| Future Cauchy $\implies$ future causally complete & compact $J^-(p) \cap S$ (`line 366`) | `Papers.arxiv_2306_17128.isFutureCausallyComplete_of_isFutureCauchy`, `Papers.arxiv_2306_17128.isPastCausallyComplete_of_isPastCauchy`, `Papers.arxiv_2306_17128.isCompact_lipCausalPast_inter_of_isFutureCauchy_paper` |
| Theorem 3 (`lines 371–373`) | `Papers.arxiv_2306_17128.gglobal_theorem`, `Papers.arxiv_2306_17128.gglobal_theorem_piecewiseNullDist` |
| Lemma 4 (`lines 377–397`) | `Papers.arxiv_2306_17128.fcc_lemma` |
| Corollary 5 (`lines 402–404`) & compact witness | `Papers.arxiv_2306_17128.gglobal2_corollary`, `Papers.arxiv_2306_17128.gglobal2_corollary_piecewiseNullDist`, `Papers.arxiv_2306_17128.compact_slice_circle_prod_witness`, `Papers.arxiv_2306_17128.compact_slice_circle_prod_piecewise_witness` |
| Final remark: compact level sets are Cauchy (`line 408`) | `Papers.arxiv_2306_17128.gglobal2_remark_cauchy`, `Papers.arxiv_2306_17128.gglobal2_remark_cauchy_isCauchySurface` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2306_17128.Defs Papers.arxiv_2306_17128.FutureCausalCompleteness Papers.arxiv_2306_17128.PuncturedMinkowski Papers.arxiv_2306_17128.Examples
lake exe axioms --module Papers.arxiv_2306_17128.Defs
lake exe axioms --module Papers.arxiv_2306_17128.FutureCausalCompleteness
lake exe axioms --module Papers.arxiv_2306_17128.PuncturedMinkowski
lake exe axioms --module Papers.arxiv_2306_17128.Examples
```

## Formalization Notes

This document records statement discrepancies and mathematical convention details between the compiled LaTeX source `main.tex` (`arXiv:2306.17128v1`) and the formalized theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Connectedness of One-Sided Future and Past Cauchy Hypersurfaces (`main.tex:360`)

- **Source passage (`main.tex:360`, `arXiv:2306.17128v1`)**:
  > *"Future and past Cauchy hypersurfaces are necessarily connected."*

- **Mathematical note**:
  Under the paper's standing conventions (`main.tex:299–310` and `main.tex:360`), a spacetime $(M, g)$ is a smooth connected time-oriented Lorentzian manifold of dimension $\ge 2$, an acausal $C^0$ spacelike hypersurface is an acausal subset $S \subset M$ disjoint from its edge points, $S$ is *future Cauchy* if $H^+(S) = \emptyset$, and $S$ is *past Cauchy* if $H^-(S) = \emptyset$.

  In general, requiring only one Cauchy horizon to vanish ($H^+(S) = \emptyset$ alone, or $H^-(S) = \emptyset$ alone) does **not** force $S$ to be connected. On the connected $2$-dimensional open wedge spacetime
  $$W = \{(x, t) \in \mathbb{R}^2 : x \neq 0 \text{ or } t < 0\}$$
  equipped with the smooth Lorentzian metric $g = \varphi(x, t)^2 \, \mathrm{d}x^2 - \mathrm{d}t^2$, where $\varphi(x, t) = 1 + (x^2 + \eta(-t))^{-1}$ for a smooth nonnegative transition function $\eta$ vanishing on $(-\infty, 0]$ and strictly positive on $(0, \infty)$ (with future-pointing vector field $\partial_t$), the level set
  $$S = \{(x, 0) \in W\} = \{(x, 0) : x < 0\} \cup \{(x, 0) : x > 0\}$$
  of the time function $\tau(x, t) = t$ is a nonempty disconnected acausal $C^0$ spacelike hypersurface. The metric factor $\varphi(x, t) \ge 1 + x^{-2}$ narrows the light cones enough for $t \ge 0$ that no past-inextendible causal curve in $W$ from $\{t > 0\}$ can converge to the removed ray $\{x = 0, t \ge 0\}$, giving $D^+(S) = \{t \ge 0\}$ (closed in $W$) and hence $H^+(S) = \emptyset$. At the same time, $S$ fails to be past Cauchy ($H^-(S) \neq \emptyset$, since $(2, -1) \in D^-(S)$ while $(0, -1) \notin D^-(S)$ in the connected region $\{t < 0\}$). Reversing the time orientation yields a nonempty disconnected past Cauchy hypersurface with $H^-(S) = \emptyset$ and $H^+(S) \neq \emptyset$.

- **Formal refutation in Lean (`Papers/arxiv_2306_17128/Examples.lean`)**:
  - `Papers.arxiv_2306_17128.not_isPreconnected_futureCauchy_wedge_counterexample`: exhibits a smooth connected $2$-dimensional Lorentzian spacetime $(X, g, \tau_{\mathrm{or}})$ and a nonempty disconnected future Cauchy hypersurface $S$ with $\neg \mathrm{IsPastCauchy}\,\tau_{\mathrm{or}}\,S$ and $\neg \mathrm{IsPreconnected}\,S$.
  - `Papers.arxiv_2306_17128.not_isPreconnected_pastCauchy_wedge_counterexample`: time-dual counterexample exhibiting a nonempty disconnected past Cauchy hypersurface $S$ with $\neg \mathrm{IsFutureCauchy}\,\tau_{\mathrm{or}}\,S$ and $\neg \mathrm{IsPreconnected}\,S$.

- **Sharp repair (`Papers/arxiv_2306_17128/FutureCausalCompleteness.lean` and `PaperLib/Geometry/Lorentzian/CauchyHorizonSlice.lean`)**:
  - `Papers.arxiv_2306_17128.isPreconnected_of_both_future_and_past_cauchy` (and `Manifold.isPreconnected_of_isFutureCauchy_and_isPastCauchy`, `Manifold.IsLipCauchySurface.isPreconnected`): when a hypersurface $S$ is **both** future Cauchy and past Cauchy (hence, when nonempty, a Cauchy hypersurface in a connected spacetime), $S$ is necessarily preconnected/connected (via continuous projection along a complete timelike vector field from the connected spacetime onto $S$).
  - Every downstream result in `main.tex` depends only on the Cauchy and future-Cauchy global encoding results rather than connectedness of a one-sided future or past Cauchy hypersurface, so all remaining definitions, lemmas, theorems, corollaries, and examples hold unconditionally as formalized.

### 2. Locally Lipschitz vs. Piecewise-Smooth Causal Conventions (`main.tex:318`)

- **Paper conventions (`main.tex:310–338`)**:
  Galloway's preprint defines null length and null distance $\hat{d}_\tau$ over piecewise-smooth causal curves (each subinterval smoothly future-causal or past-causal), Cauchy hypersurfaces via piecewise-smooth inextendible future-causal curves (`IsCauchySurface`), and global hyperbolicity (`IsGloballyHyperbolic`) using piecewise-smooth causal diamonds $J(p, q)$, while working alongside the standard locally Lipschitz Chruściel / Burtscher–García-Heveling / Sakovich–Sormani encoding literature.

- **Exact equivalences proved locally (`Papers/arxiv_2306_17128/`)**:
  - `piecewiseNullDist_eq_nullDist` (`piecewiseNullEDist_eq_nullEDist`): on every smooth Lorentzian spacetime admitting a time function $\tau$, the piecewise-smooth null distance `piecewiseNullDist τ_or τ` equals the locally Lipschitz null distance `nullDist τ_or τ` identically (via smooth timelike flow push-up smoothing).
  - `isLipCauchySurface_levelSet_iff_isCauchySurface_of_isLipGloballyHyperbolic` (and `isLipCauchySurface_levelSet_of_isGloballyHyperbolic`): on every globally hyperbolic or Lipschitz globally hyperbolic spacetime, `IsCauchySurface` and `IsLipCauchySurface` coincide identically on every level set of a time function $\tau$.
  - `causalLe_iff_lipCausalLe_of_isGloballyHyperbolic`: on every `IsGloballyHyperbolic` spacetime, `CausalLe` and `LipCausalLe` coincide identically.
  - Direct piecewise-smooth formulations of the paper's results: `ssglobal_theorem_piecewiseNullDist`, `bgglobal_theorem_isCauchySurface` (using `IsGloballyHyperbolic`, `IsCauchySurface`, `CausalLe`, and `piecewiseNullDist`), `proper_iff_forall_compact_isCauchySurface`, `bgglobal_remark_futureCauchy_piecewiseNullDist`, `isCauchySurface_of_isFutureCauchy_and_isPastCauchy`, `gglobal_theorem_piecewiseNullDist`, `gglobal2_corollary_piecewiseNullDist`, `gglobal2_remark_cauchy_isCauchySurface`, `not_encodesCausality_piecewiseNullDist_witness`, and `compact_slice_circle_prod_piecewise_witness`.

- **Remaining curve-class scope**:
  Upgrading `LipCausalLe → CausalLe` and `IsLipGloballyHyperbolic → IsGloballyHyperbolic` in general spacetimes without an a priori `IsGloballyHyperbolic` hypothesis requires Lorentzian normal convex neighborhoods and null geodesic theory, which are not yet in `PaperLib`. Consequently, Theorems 1 and 3 (`ssglobal_theorem`, `ssglobal_theorem_piecewiseNullDist`, `gglobal_theorem`, `gglobal_theorem_piecewiseNullDist`), Corollary 5 (`gglobal2_corollary`, `gglobal2_corollary_piecewiseNullDist`), and `IsLocallyAntiLipschitzTimeFunction` use the standard locally Lipschitz causality (`LipCausalLe`, `IsLipGloballyHyperbolic`) together with `piecewiseNullDist`, while Theorem 2 (`bgglobal_theorem_isCauchySurface`) and the compact-slice `Circle × ℝ` witness (`compact_slice_circle_prod_piecewise_witness`) hold directly under the full piecewise-smooth `IsGloballyHyperbolic`, `IsCauchySurface`, `CausalLe`, and `piecewiseNullDist` formulations.
