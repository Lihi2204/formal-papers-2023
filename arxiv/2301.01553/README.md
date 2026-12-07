# Non-density of $C^0$-stable mappings on non-compact manifolds

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shunsuke Ichiki, *"Non-density of $C^0$-stable mappings on non-compact manifolds"* (`arXiv:2301.01553v2`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Shunsuke Ichiki, *"Non-density of $C^0$-stable mappings on non-compact manifolds"* (`arXiv:2301.01553v2`, `main.tex`).

### 1. Missing hypothesis $\dim P \ge 1$ in the main statements

- **Source location**: `arXiv:2301.01553v2` (`main.tex`), Section 1 (Theorem 1.3, lines 200–203; Corollary 1.4, lines 205–208; Theorem 1.6, lines 218–221; Corollary 1.7, lines 223–226) and Section 2 (Theorem 2.2, lines 263–271).
- **Note**: In `arXiv:2301.01553v2`, the statements assume only that $N$ is a non-compact smooth manifold (or arbitrary smooth manifold in the two characterization corollaries) and $P$ is a smooth manifold, without excluding $\dim P = 0$. However, when $\dim P = 0$ (for example $P = \mathbb{R}^0$, a nonempty $0$-dimensional smooth manifold with the discrete topology), the strong Whitney $C^\infty$-topology on $C^\infty(N, P)$ is discrete: for every $f \in C^\infty(N, P)$, the $0$-jet condition $g(x) = f(x)$ for all $x \in N$ defines the open singleton $\{f\}$. Consequently, every $f \in C^\infty(N, P)$ is both $C^\infty$-stable and $C^0$-stable (via the identity diffeomorphisms on $N$ and $P$), and no map $f : N \to P$ has any topologically critical point. In addition, the dimension pair $(n, 0)$ satisfies Mather's nice-dimension inequalities (`Manifold.isNiceDimension_zero_right`). Thus for $N = \mathbb{R}$ and $P = \mathbb{R}^0$:
  - the sets of $C^0$-stable and $C^\infty$-stable maps both equal all of $C^\infty(\mathbb{R}, \mathbb{R}^0)$ and are therefore dense, contradicting Theorem 1.6 and Theorem 1.3;
  - no nonempty open subset $\mathscr{U} \subseteq C^\infty(\mathbb{R}, \mathbb{R}^0)$ consists of non-$C^0$-stable maps, contradicting Theorem 2.2;
  - $C^\infty$-stable and $C^0$-stable maps are dense in $C^\infty(\mathbb{R}, \mathbb{R}^0)$ even though $\mathbb{R}$ is non-compact, contradicting Corollary 1.4 and Corollary 1.7.

  In Section 3 of `arXiv:2301.01553v2`, the proof implicitly uses $p = \dim P \ge 1$ when forming the $p$-th coordinate $\frac{1}{2}\sum_{i=1}^n x_i^2 + \gamma_p(\alpha)$ of $\eta_\alpha$ (line 373), when invoking Lemma 2.3 (where $m$ is taken to be a positive integer on line 274), and when applying the density of $\mathscr{U}_{p+1}$ with $p + 1 \ge 2$ (line 646).
- **Lean counterexamples** (on the genuine non-compact $1$-manifold $N = \mathbb{R}$ and nonempty $0$-manifold $P = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;0)$ in [MainTheorem.lean](Papers/arxiv_2301_01553/MainTheorem.lean)):
  - `Papers.arxiv_2301_01553.counterexample_dim_target_zero_theorem_1_6`
  - `Papers.arxiv_2301_01553.counterexample_dim_target_zero_theorem_1_3`
  - `Papers.arxiv_2301_01553.counterexample_dim_target_zero_theorem_2_2`
  - `Papers.arxiv_2301_01553.counterexample_dim_target_zero_corollary_1_4`
  - `Papers.arxiv_2301_01553.counterexample_dim_target_zero_corollary_1_7`
- **Amended statements** (with the sharp hypothesis `hp : 1 ≤ Module.finrank ℝ F` in [MainTheorem.lean](Papers/arxiv_2301_01553/MainTheorem.lean)):
  - `Papers.arxiv_2301_01553.theorem_2_2` (Theorem 2.2)
  - `Papers.arxiv_2301_01553.theorem_1_6` (Theorem 1.6)
  - `Papers.arxiv_2301_01553.theorem_1_3` (Theorem 1.3)
  - `Papers.arxiv_2301_01553.corollary_1_4` (Corollary 1.4)
  - `Papers.arxiv_2301_01553.corollary_1_7` (Corollary 1.7)

### 2. Explicit manifold nonemptiness hypotheses (`[Nonempty P]` and `[Nonempty N]`)

- **Source location**: `arXiv:2301.01553v2` (`main.tex`), Section 1 (Theorem 1.3, lines 200–203; Corollary 1.4, lines 205–208; Theorem 1.6, lines 218–221; Corollary 1.7, lines 223–226) and Section 2 (Theorem 2.2, lines 263–271).
- **Note**: In `arXiv:2301.01553v2`, manifolds are tacitly assumed nonempty. When $P = \emptyset$ and $N = \mathbb{R}$, the mapping space $C^\infty(N, P)$ is empty, so every subset of $C^\infty(N, P)$ is vacuously dense (contradicting Theorem 1.3, Corollary 1.4, Theorem 1.6, and Corollary 1.7) and no nonempty open subset $\mathscr{U} \subseteq C^\infty(N, P)$ exists (contradicting Theorem 2.2). Similarly, in Corollary 1.4, if $N = \emptyset$ is modeled as a $9$-manifold and $P = \mathbb{R}^9$, then $N$ is compact and $C^\infty$-stable maps are vacuously dense in $C^\infty(N, P)$, whereas $(9, 9)$ is not nice. Accordingly, the formalized statements make `[Nonempty P]` explicit (in Theorems 1.3, 1.6, 2.2 and Corollaries 1.4, 1.7) and `[Nonempty N]` explicit in Corollary 1.4.
- **Lean counterexamples** (in [MainTheorem.lean](Papers/arxiv_2301_01553/MainTheorem.lean)):
  - `Papers.arxiv_2301_01553.counterexample_isEmpty_target_theorem_1_6`
  - `Papers.arxiv_2301_01553.counterexample_isEmpty_target_theorem_1_3`
  - `Papers.arxiv_2301_01553.counterexample_isEmpty_target_theorem_2_2`
  - `Papers.arxiv_2301_01553.counterexample_isEmpty_target_corollary_1_4`
  - `Papers.arxiv_2301_01553.counterexample_isEmpty_target_corollary_1_7`
  - `Papers.arxiv_2301_01553.counterexample_isEmpty_source_corollary_1_4`

## Source & Attribution

- **Title**: *Non-density of C0-Stable Mappings on Non-compact Manifolds*
- **Author(s)**: Shunsuke Ichiki
- **Copyright**: Copyright © 2023 Shunsuke Ichiki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.01553 (`arXiv:2301.01553v2`); DOI: https://doi.org/10.1093/imrn/rnad288; *International Mathematics Research Notices*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical results of `arXiv:2301.01553v2` — Remark 2.1; Theorem 2.2; Lemma 2.3; Lemmas 3.1–3.3; the multi-jet normal crossings avoidance step; Theorem 1.6; Remark 1.8 (2); Theorem 1.3; Proposition 1.2; and the combined characterizations `corollary_1_4` (Corollary 1.4) and `corollary_1_7` (Corollary 1.7, pairing Ichiki's non-density theorems directly with Mather's proper-stability density theorems, Theorem 1.1 and Theorem 1.5, from `PaperLib.Geometry.Manifold.WhitneyTopology.MatherStability`) — are formalized in Lean 4.

In `arXiv:2301.01553v2`, the statements of Theorem 1.3, Corollary 1.4, Theorem 1.6, Corollary 1.7, and Theorem 2.2 omit the necessary conditions $\dim P \ge 1$ and manifold nonemptiness (when $\dim P = 0$, every smooth map into $P$ is isolated in the strong Whitney $C^\infty$-topology and hence both $C^\infty$- and $C^0$-stable; when $P = \emptyset$ or $N = \emptyset$ in Corollary 1.4, density holds vacuously). The formalized theorems make `1 ≤ Module.finrank ℝ F` and `[Nonempty P]` (plus `[Nonempty N]` in Corollary 1.4) explicit, and `MainTheorem.lean` includes compiling counterexamples on $N = \mathbb{R}$, $P = \mathbb{R}^0$ and on `Empty` manifolds; see `## Formalization Notes`. Standard manifold standing assumptions (finite-dimensional boundaryless smooth Hausdorff manifolds, and second-countable manifolds $N$ and $P$ where required) are also made explicit in the Lean signatures.

## Section-to-Module Mapping

All paper-specific declarations live in `namespace Papers.arxiv_2301_01553` under [Papers/arxiv_2301_01553/](Papers/arxiv_2301_01553/):

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1, Theorem 1.5 | `PaperLib.Geometry.Manifold.WhitneyTopology.MatherStability` | `PaperLib.Manifold.mather_1971_proper_smooth_stability_dense`, `PaperLib.Manifold.mather_1973_proper_topological_stability_dense`, `PaperLib.Manifold.mather_1971_smooth_stability_dense_of_compactSpace`, `PaperLib.Manifold.mather_1973_topological_stability_dense_of_compactSpace` |
| Section 1, Proposition 1.2, Theorem 1.3, Corollary 1.4, Theorem 1.6, Corollary 1.7, Remark 1.8 (2) | [MainTheorem.lean](Papers/arxiv_2301_01553/MainTheorem.lean) | `proposition_1_2`, `theorem_1_3`, `corollary_1_4`, `theorem_1_6`, `corollary_1_7`, `remark_1_8_part2` |
| Section 2, Remark 2.1 | [MainTheorem.lean](Papers/arxiv_2301_01553/MainTheorem.lean) | `remark_2_1_part1`, `remark_2_1_part2`, `remark_2_1_part3`, `remark_2_1_part3_critical_not_preserved` |
| Section 2, Theorem 2.2 | [MainTheorem.lean](Papers/arxiv_2301_01553/MainTheorem.lean) | `theorem_2_2` |
| Section 2, Lemma 2.3 | [CriticalPointLemma.lean](Papers/arxiv_2301_01553/CriticalPointLemma.lean) | `hessianMatrix`, `isOpen_setOf_bilinear_posDef`, `isLocalMin_of_fderiv_eq_zero_of_posDef`, `exists_critical_of_norm_grad_sub_lt`, `isTopologicallyCriticalPoint_of_fderiv_eq_zero_of_hessianMatrix_posDef`, `lemma_2_3` |
| Section 3, STEP 1, Eq. (3.1) | [ExhaustionFamily.lean](Papers/arxiv_2301_01553/ExhaustionFamily.lean) | `exists_target_diffeomorph_euclidean`, `ExhaustionBumpFamily`, `exists_exhaustionBumpFamily` |
| Section 3, STEP 2, Eqs. (3.2)–(3.3) | [StepConstruction.lean](Papers/arxiv_2301_01553/StepConstruction.lean) | `ExhaustionBumpFamily.delta`, `ExhaustionBumpFamily.chartJetOpen`, `ExhaustionBumpFamily.openO`, `ExhaustionBumpFamily.openU`, `ExhaustionBumpFamily.f_mem_openU` |
| Section 3, STEP 2, Lemma 3.1 | [StepConstruction.lean](Papers/arxiv_2301_01553/StepConstruction.lean) | `ExhaustionBumpFamily.lemma_3_1` |
| Section 3, STEP 3, Lemma 3.2, Lemma 3.3, density of $\mathscr{U}_d$ | [PerturbationDensity.lean](Papers/arxiv_2301_01553/PerturbationDensity.lean) | `ExhaustionBumpFamily.perturbation`, `ExhaustionBumpFamily.lemma_3_2`, `ExhaustionBumpFamily.lemma_3_3`, `ExhaustionBumpFamily.dense_U_d` |
| Section 3, STEP 3 end (multi-jet criticality strata and avoidance of $p+1$ critical points in one fiber) | [MultiJetStratum.lean](Papers/arxiv_2301_01553/MultiJetStratum.lean), [NormalCrossingsAvoidance.lean](Papers/arxiv_2301_01553/NormalCrossingsAvoidance.lean) | `MultiCritFiberSet`, `multiJetStratum`, `isEmbeddedSubmanifold_multiJetStratum`, `codim_multiJetStratum_gt`, `exists_mem_nhds_not_hasDistinctCriticalFiber_of_diffeomorph`, `exists_mem_nhds_not_hasDistinctTopCriticalFiber_of_diffeomorph` |
| Sharpness counterexamples for $\dim P = 0$ and empty manifolds | [MainTheorem.lean](Papers/arxiv_2301_01553/MainTheorem.lean) | `counterexample_dim_target_zero_theorem_1_6`, `counterexample_dim_target_zero_theorem_1_3`, `counterexample_dim_target_zero_theorem_2_2`, `counterexample_dim_target_zero_corollary_1_4`, `counterexample_dim_target_zero_corollary_1_7`, `counterexample_isEmpty_target_theorem_1_6`, `counterexample_isEmpty_target_theorem_1_3`, `counterexample_isEmpty_target_theorem_2_2`, `counterexample_isEmpty_target_corollary_1_4`, `counterexample_isEmpty_target_corollary_1_7`, `counterexample_isEmpty_source_corollary_1_4` |
