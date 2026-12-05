# On the $UC$ and $UC^{*}$ Properties and the Existence of Best Proximity Points in Metric Spaces

Lean 4 formalization of Vasil Zhelinski and Boyan Zlatanov, *"On the $UC$ and $UC^{*}$ properties and the existence of best proximity points in metric spaces"*, `arXiv:2303.05850v2` (2023).

## Scope

All sound definitions, lemmas, propositions, theorems, corollaries, concrete normed-space examples, and non-vacuity witnesses from `Annual_FMI_Zhelinski-Zlatanov-revised.tex` (`arXiv:2303.05850v2`) are formalized in Lean 4 inside `namespace Papers.arxiv_2303_05850`. For the two remaining `v2` source claims that do not hold as written (Example 2.16 and Theorem 6.3), compiling standard-Lean-axioms disproofs/counterexamples and the sharp statements proved by the paper's arguments are formalized and documented in [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes); no downstream results in the paper depend on them.

## Source & Attribution

- **Title**: *On the UC and UC* properties and the existence of best proximity points in metric spaces*
- **Author(s)**: Vasil Zhelinski, Boyan Zlatanov
- **Copyright**: Copyright © 2023 Vasil Zhelinski, Boyan Zlatanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.05850 (`arXiv:2303.05850v2`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- [`Papers/arxiv_2303_05850.lean`](Papers/arxiv_2303_05850/): Top-level module re-exporting all eight submodules.
- [`Papers/arxiv_2303_05850/Defs.lean`](Papers/arxiv_2303_05850/Defs.lean): Cyclic and coupled cyclic maps (`IsCyclicPairMap`, `IsCoupledCyclicPair`), best proximity points (`IsBestProximityPt`, `IsCoupledBestProximityPt`), cyclic contractions and Suzuki cyclic contractions (`IsCyclicContraction`, `IsSuzukiCyclicContraction`, `IsCoupledCyclicContraction`), properties $UC$, $UC^{*}$, $RUC^{*}$, and $BUC$ (`HasUC`, `HasUCStarCond`, `HasUCStar`, `HasRUCStar`, `HasBUC`), strict and uniform convexity bridges (`strictConvexSpace_iff_norm_add_lt_two`, `uniformConvexSpace_iff_modulusOfConvexity_pos_Ioc`, `UniformConvexSpace.isUCED`), positive-property gauges and $\phi$-uniformly convex sets (`HasPositivePropertyAbout`, `IsUniformlyConvexSetAbout`), $UCED$ (`IsUCED`, `isUCED_iff_forall`), and directional modulus of convexity (`directionalModulusOfConvexity`, `IsUniformlyConvexInDirection`) on canonical `Metric.setDist` (`PaperLib.Geometry.FermatSteiner.Basic`) and `TauCeti.modulusOfConvexity`.
- [`Papers/arxiv_2303_05850/ProximityTheorems.lean`](Papers/arxiv_2303_05850/ProximityTheorems.lean): Best proximity point and coupled best proximity point existence and uniqueness theorems under uniform convexity, $UC$, $UC^{*}$, $RUC^{*}$, and $BUC$ (Theorems 2.5, 2.14, 2.25, 3.5, 3.6, 3.8, 3.10; Propositions 2.11, 2.18, 2.20, 2.21; Lemmas 2.6, 2.7, 2.9, 3.1, 3.4, 3.7, 3.9).
- [`Papers/arxiv_2303_05850/ConvexityCharacterization.lean`](Papers/arxiv_2303_05850/ConvexityCharacterization.lean): Uniformly convex sets (`IsUniformlyConvexSet`) and geometric characterizations of $UC$ and $BUC$ via uniformly convex sets and uniformly convex sets about $\phi$, together with characterizations of uniform convexity and directional midpoint-collinear convexity of Banach spaces (Definition 4.1; Theorems 4.2, 4.7, 5.3, 6.3; Corollary 5.4; Lemmas 5.1, 5.2, 6.1).
- [`Papers/arxiv_2303_05850/ExamplesPlanarUC.lean`](Papers/arxiv_2303_05850/ExamplesPlanarUC.lean): Planar examples in $(\mathbb{R}^2, \|\cdot\|_1)$, $(\mathbb{R}^2, \|\cdot\|_2)$, and $(\mathbb{R}^2, \|\cdot\|_\infty)$ illustrating asymmetry and failure of $UC$ and validity of $BUC$ (Examples 2.15, 2.16, 3.3).
- [`Papers/arxiv_2303_05850/ExamplesHyperbola.lean`](Papers/arxiv_2303_05850/ExamplesHyperbola.lean): Hyperbolic branch examples in $(\mathbb{R}^2, \|\cdot\|_\infty)$ exhibiting uniform convexity about a set, properties $BUC$ and $RUC^{*}$ without property $UC$ or $UC^{*}$, and an explicit cyclic contraction best proximity point (Examples 4.4, 4.6, 4.8, 7.1).
- [`Papers/arxiv_2303_05850/ExamplesLpSum.lean`](Papers/arxiv_2303_05850/ExamplesLpSum.lean): Strictly convex complete $\ell^2$-direct sum $\ell^2(\mathbb{N}; (\mathbb{R}^2, \|\cdot\|_{n+2}))$ failing $BUC$ and $UC$ on closed balls (Example 7.2).
- [`Papers/arxiv_2303_05850/Errata.lean`](Papers/arxiv_2303_05850/Errata.lean): Compiling Lean 4 counterexamples and universal Banach-space disproof on genuine carriers (including complete Banach-space verification `instCompleteSpaceErrata48Plane`) for the two remaining `arXiv:2303.05850v2` statement discrepancies (Example 2.16 and Theorem 6.3).
- [`Papers/arxiv_2303_05850/NonVacuity.lean`](Papers/arxiv_2303_05850/NonVacuity.lean): Unconditional non-degenerate joint-hypothesis witness theorems on $\mathbb{R}$ (`nonvacuity_cyclicContraction_and_suzuki`, `nonvacuity_coupledCyclicContraction`, `nonvacuity_isUCED_proposition18`, `nonvacuity_closedBall_uc_and_dir`).

## Source-to-Lean Correspondence (`Annual_FMI_Zhelinski-Zlatanov-revised.tex`, `arXiv:2303.05850v2`)

| Source item (`Annual_FMI_Zhelinski-Zlatanov-revised.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 2.1 (L85–91, modulus of convexity) | `TauCeti.modulusOfConvexity`, `uniformConvexSpace_iff_modulusOfConvexity_pos_Ioc` | `Defs.lean` |
| Definition 2.2 (L93–95, cyclic map) | `IsCyclicPairMap` | `Defs.lean` |
| Definition 2.3 (L97–100, best proximity point) | `Metric.setDist`, `setDist_eq_sInf`, `IsBestProximityPt` | `Defs.lean` |
| Definition 2.4 (L102–108, cyclic contraction) | `IsCyclicContraction` | `Defs.lean` |
| Theorem 2.5 (L110–114, Eldred–Veeramani best proximity) | `existsUnique_bestProximityPt_of_uniformConvexSpace` | `ProximityTheorems.lean` |
| Lemma 2.6 (L121–123, Eldred–Veeramani Lemma 3.7) | `eldredVeeramani_lemma6` | `ProximityTheorems.lean` |
| Lemma 2.7 (L125–134, Eldred–Veeramani Lemma 3.8) | `eldredVeeramani_lemma7` | `ProximityTheorems.lean` |
| Definition 2.8 (L136–138, strictly convex Banach space) | `StrictConvexSpace`, `strictConvexSpace_iff_norm_add_lt_two` | `Defs.lean` |
| Lemma 2.9 (L142–145, strictly convex uniqueness) | `eq_of_dist_eq_setDist_of_strictConvexSpace` | `ProximityTheorems.lean` |
| Definition 2.10 (L151–156, property $UC$) | `HasUC` | `Defs.lean` |
| Proposition 2.11 (L162–165, uniformly convex $\implies UC$) | `hasUC_of_uniformConvexSpace` | `ProximityTheorems.lean` |
| Proposition 2.12 (L167–170, $\mathrm{dist}(A,B) = 0 \implies UC$) | `hasUC_of_setDist_eq_zero` | `Defs.lean` |
| Proposition 2.13 (L172–175, monotonicity of $UC$) | `HasUC.mono` | `Defs.lean` |
| Theorem 2.14 (L179–187, Suzuki cyclic best proximity under $UC$) | `existsUnique_bestProximityPt_of_hasUC_suzuki` | `ProximityTheorems.lean` |
| Example 2.15 (L197–217, planar $\ell^1 / \ell^2 / \ell^\infty$ $UC$) | `hasUC_ex15_AB_l1`, `not_hasUC_ex15_BC_linfty`, `hasUC_ex15_BC_l2` | `ExamplesPlanarUC.lean` |
| Example 2.16 (L225–238, planar $\ell^\infty / \ell^2$ $UC$; see notes) | `hasUC_ex16_AB_linfty`, `hasUC_ex16_CB_linfty`, `not_hasUC_ex16_BC_linfty`, `hasUC_ex16_BC_l2`, `example16_AB_right_seq_not_tendsto` | `ExamplesPlanarUC.lean`, `Errata.lean` |
| Definition 2.17 (L241–249, $UCED$) | `directionalModulusOfConvexity`, `IsUCED`, `isUCED_iff_forall`, `UniformConvexSpace.isUCED` | `Defs.lean` |
| Proposition 2.18 (L251–253, $UCED$ + compact closure $\implies UC$) | `hasUC_of_isUCED_of_isCompact_closure` | `ProximityTheorems.lean` |
| Definition 2.19 (L257–270, property $UC^{*}$) | `HasUCStarCond`, `HasUCStar` | `Defs.lean` |
| Definition 19a (L274–286, restricted property $RUC^{*}$, unnumbered in Section 2) | `HasRUCStar`, `HasUCStar.hasRUCStar` | `Defs.lean` |
| Proposition 2.20 (L288–291, $\mathrm{dist}(A,B) = 0 \implies UC^{*}$) | `hasUCStar_of_setDist_eq_zero` | `ProximityTheorems.lean` |
| Proposition 2.21 (L293–296, uniformly convex $\implies UC^{*}$) | `hasUCStar_of_uniformConvexSpace` | `ProximityTheorems.lean` |
| Definition 2.22 (L298–302, coupled best proximity point) | `IsCoupledBestProximityPt` | `Defs.lean` |
| Definition 2.23 (L304–306, coupled cyclic map) | `IsCoupledCyclicPair` | `Defs.lean` |
| Definition 2.24 (L308–315, coupled cyclic contraction) | `IsCoupledCyclicContraction` | `Defs.lean` |
| Theorem 2.25 (L319–326, coupled best proximity under $UC^{*}$) | `exists_coupledBestProximityPt_of_hasUCStar` | `ProximityTheorems.lean` |
| Lemma 3.1 (L362–369, $UC$ / $BUC$ Cauchy criterion) | `cauchySeq_of_hasUC_of_eventually_le`, `cauchySeq_of_hasBUC_of_eventually_le` | `ProximityTheorems.lean` |
| Definition 3.2 (L381–393, property $BUC$) | `HasBUC` | `Defs.lean` |
| Example 3.3 (L399–413, shifted hyperbolic regions in $\ell^2 / \ell^\infty$) | `setDist_ex28`, `hasUC_ex28_l2`, `not_hasUC_ex28_linfty`, `hasBUC_ex28_l2`, `hasBUC_ex28_linfty` | `ExamplesPlanarUC.lean` |
| Lemma 3.4 (L419–432, boundedness from distance limit) | `isBounded_of_tendsto_dist_of_eventually_le` | `ProximityTheorems.lean` |
| Theorem 3.5 (L442–444, $BUC \implies RUC^{*}$) | `HasBUC.hasRUCStar`, `HasBUC.hasUCStarCond`, `HasUC.hasUCStar` | `ProximityTheorems.lean` |
| Theorem 3.6 (L482–490, cyclic contraction under $BUC$) | `existsUnique_bestProximityPt_of_hasBUC_contraction` | `ProximityTheorems.lean` |
| Lemma 3.7 (L494–501, boundedness of Suzuki cyclic iterates) | `isBounded_iterate_of_isSuzukiCyclicContraction` | `ProximityTheorems.lean` |
| Theorem 3.8 (L586–594, Suzuki cyclic best proximity under $BUC$) | `existsUnique_bestProximityPt_of_hasBUC_suzuki` | `ProximityTheorems.lean` |
| Lemma 3.9 (L611–620, boundedness of coupled iterates) | `isBounded_coupled_iterate_of_contraction` | `ProximityTheorems.lean` |
| Theorem 3.10 (L657–663, coupled best proximity under $BUC$) | `exists_coupledBestProximityPt_of_hasBUC` | `ProximityTheorems.lean` |
| Definition 4.1 (L669–671, uniformly convex set) | `IsUniformlyConvexSet`, `isUniformlyConvexSet_closedBall_zero_one` | `ConvexityCharacterization.lean` |
| Theorem 4.2 (L678–680, uniformly convex set $\implies UC$) | `IsUniformlyConvexSet.hasUC` | `ConvexityCharacterization.lean` |
| Definition 4.3 (L705–710, positive property about $A$) | `HasPositivePropertyAbout` | `Defs.lean` |
| Example 4.4 (L714–738, hyperbola positive property) | `hasPositivePropertyAbout_hyperbolaUpperSet` | `ExamplesHyperbola.lean` |
| Definition 4.5 (L740–742, uniformly convex set about $\phi$) | `IsUniformlyConvexSetAbout` | `Defs.lean` |
| Example 4.6 (L746–794, hyperbola uniformly convex about $\phi$) | `isUniformlyConvexSetAbout_hyperbolaUpperSet` | `ExamplesHyperbola.lean` |
| Theorem 4.7 (L796–798, uniformly convex about $\phi \implies BUC$) | `IsUniformlyConvexSetAbout.hasBUC` | `ConvexityCharacterization.lean` |
| Example 4.8 (L836–860, hyperbola branches: $BUC, RUC^{*}$ without $UC, UC^{*}$) | `hasBUC_hyperbolaUpper_lowerBranch`, `hasRUCStar_hyperbolaUpper_lowerBranch`, `not_hasUC_hyperbolaUpper_lowerBranch`, `not_forall_hasRUCStar_imp_hasUCStar` | `ExamplesHyperbola.lean` |
| Lemma 5.1 (L867–870, norm midpoint limit) | `tendsto_norm_of_tendsto_norm_add` | `ConvexityCharacterization.lean` |
| Lemma 5.2 (L880–883, closed-ball $UC$ limit) | `tendsto_norm_sub_zero_of_hasUC_closedBall` | `ConvexityCharacterization.lean` |
| Theorem 5.3 (L916–918, uniform convexity via closed-ball $UC$) | `uniformConvexSpace_of_hasUC_closedBall` | `ConvexityCharacterization.lean` |
| Corollary 5.4 (L925–927, uniform convexity via convex-pair $UC$) | `uniformConvexSpace_of_forall_convex_hasUC` | `ConvexityCharacterization.lean` |
| Lemma 6.1 (L934–937, directional closed-ball $UC$ limit) | `tendsto_norm_sub_zero_of_hasUC_closedBall_dir` | `ConvexityCharacterization.lean` |
| Definition 6.2 (L972–975, $UCED$ / directional modulus) | `directionalModulusOfConvexity`, `IsUniformlyConvexInDirection` | `Defs.lean` |
| Theorem 6.3 (L977–979, collinear midpoint convexity; see notes) | `exists_midpoint_lt_of_hasUC_closedBall_dir`, `theorem48_chord_direction_counterexample`, `not_theorem48_literal` | `ConvexityCharacterization.lean`, `Errata.lean` |
| Example 7.1 (L992–1068, hyperbola cyclic contraction best proximity) | `isCyclicContraction_example49Map`, `isBestProximityPt_example49Map`, `unique_bestProximityPt_example49Map` | `ExamplesHyperbola.lean` |
| Example 7.2 (L1073–1118, $\ell^2$-direct sum: strictly convex, not $BUC$) | `instStrictConvexSpaceExample50Space`, `completeSpace_example50Space`, `not_hasBUC_example50`, `not_hasUC_example50` | `ExamplesLpSum.lean` |

## Refuted Key Results

- **Theorem 6.3** (`Annual_FMI_Zhelinski-Zlatanov-revised.tex:977-985`, `arXiv:2303.05850v2`):
  The universal Banach-space statement concluding uniform convexity in direction $p / \|p\|$ (`IsUniformlyConvexInDirection`, Definition 6.2, which controls all unit-sphere chords $x - y = \lambda (p / \|p\|)$) is refuted under standard Lean axioms by `Papers.arxiv_2303_05850.not_theorem48_literal` (with concrete two-dimensional Banach-space witness `Papers.arxiv_2303_05850.theorem48_chord_direction_counterexample` on `Errata48Plane`, and standing-hypothesis non-vacuity witness `Papers.arxiv_2303_05850.nonvacuity_closedBall_uc_and_dir`). The exact midpoint-collinear property established by the proof of Theorem 6.3 is formalized in `Papers.arxiv_2303_05850.exists_midpoint_lt_of_hasUC_closedBall_dir`.
  All subsequent definitions, lemmas, propositions, theorems, corollaries, and examples in `arXiv:2303.05850v2` are independent of Theorem 6.3 and are formalized in full (zero downstream results depend on it).

- **Example 2.16** (`Annual_FMI_Zhelinski-Zlatanov-revised.tex:225-238` and Figure 2 `fig2.eps`, `arXiv:2303.05850v2`):
  The assertion in $(\mathbb{R}^2, \|\cdot\|_\infty)$ that $(B, C)$ satisfies property $UC$ regardless of the unit ball in $\mathbb{R}^2$ (`Annual_FMI_Zhelinski-Zlatanov-revised.tex:237`) is refuted by `Papers.arxiv_2303_05850.not_hasUC_ex16_BC_linfty` (while the reversed orientation $(C, B)$ satisfies $UC$, formalized in `Papers.arxiv_2303_05850.hasUC_ex16_CB_linfty` and paired in `Papers.arxiv_2303_05850.example16_orientation_erratum`), and the assertion that minimizing sequences $(a_n, b_n) \in A \times B$ satisfy $\lim_{n\to\infty} b_n = (2, 0)$ (`Annual_FMI_Zhelinski-Zlatanov-revised.tex:231-232`) is refuted by `Papers.arxiv_2303_05850.example16_AB_right_seq_not_tendsto`.
  All subsequent definitions, lemmas, propositions, theorems, corollaries, and examples in `arXiv:2303.05850v2` are independent of these two misstated assertions in Example 2.16 and are formalized in full (zero downstream results depend on them).

## Formalization Notes

In `arXiv:2303.05850v2` (`2023-09-12`), the authors updated the manuscript and resolved several statement issues present in `v1` (Lemma 2.7, Example 3.3, Theorem 3.5 via Definition 19a $RUC^*$, and Lemma 3.9), so all of those results now match `arXiv:2303.05850v2` directly. Two statement discrepancies remain in the compiled `v2` source (`Annual_FMI_Zhelinski-Zlatanov-revised.tex`):

1. **Orientation reversal and right-sequence limit in Example 2.16** (`Annual_FMI_Zhelinski-Zlatanov-revised.tex:225-238` and Figure 2 `fig2.eps`, `arXiv:2303.05850v2`):
   For $A = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 \le 1\}$, $B = [2, 4] \times [-1, 1]$, and $C = \{(x, y) \in \mathbb{R}^2 : 5 \le x \le 6,\, (x - 6)^2 + y^2 \le 1\} \cup \{(x, y) \in \mathbb{R}^2 : 6 \le x \le 7,\, |y| \le 7 - x\}$ in $(\mathbb{R}^2, \|\cdot\|_\infty)$, we have $\mathrm{dist}(A, B) = \mathrm{dist}(B, C) = 1$. For $(A, B)$, taking $a_n = (1, 0) \in A$ and $b_n = (2, 1) \in B$ yields $\|a_n - b_n\|_\infty = 1$ with $b_n \not\to (2, 0)$ (`Papers.arxiv_2303_05850.example16_AB_right_seq_not_tendsto`), although $a_n \to (1, 0)$ and $(A, B)$ satisfies property $UC$ (`Papers.arxiv_2303_05850.hasUC_ex16_AB_linfty`). For $(B, C)$ in $(\mathbb{R}^2, \|\cdot\|_\infty)$, $(5, 0)$ is the unique point of $C$ at distance $1$ from $B$, so $(C, B)$ satisfies property $UC$ (`Papers.arxiv_2303_05850.hasUC_ex16_CB_linfty`), whereas taking $x_n = (4, 1) \in B$, $z_n = (4, -1) \in B$, and $y_n = (5, 0) \in C$ gives $\|x_n - y_n\|_\infty = \|z_n - y_n\|_\infty = 1$ with $\|x_n - z_n\|_\infty = 2 \not\to 0$, refuting $UC$ for $(B, C)$ (`Papers.arxiv_2303_05850.not_hasUC_ex16_BC_linfty`, paired with `hasUC_ex16_CB_linfty` in `Papers.arxiv_2303_05850.example16_orientation_erratum`); in $(\mathbb{R}^2, \|\cdot\|_2)$, $(B, C)$ satisfies $UC$ (`Papers.arxiv_2303_05850.hasUC_ex16_BC_l2`).

2. **Collinear midpoints vs. parallel chords in Theorem 6.3** (`Annual_FMI_Zhelinski-Zlatanov-revised.tex:977-985`, `arXiv:2303.05850v2`):
   Theorem 6.3 assumes $B \subseteq B_X^c$ is nonempty with $\mathrm{dist}(B, B_X) \ge 1$, $p \in B$ satisfies $\mathrm{dist}(p, B_X) = \mathrm{dist}(B, B_X)$, and $(B_X, B)$ has property $UC$, and concludes that $X$ is uniformly convex in the direction $p / \|p\|$ (`IsUniformlyConvexInDirection`, Definition 6.2, which quantifies over all unit-sphere chords $x - y = \lambda (p / \|p\|)$ with $\|x - y\| \ge \varepsilon$). The proof of Theorem 6.3 scales vectors with $x + z = \lambda p$ so that the midpoint $\frac{1}{2}(x + z)$ lies on the ray through $p$, rather than controlling off-axis chords parallel to $p / \|p\|$. On the two-dimensional real Banach space `Errata48Plane` (certified complete via `instCompleteSpaceErrata48Plane`) with closed unit ball $\{(u, v) \in \mathbb{R}^2 : |v| \le 1 \text{ and } |u| + \frac{1}{2}v^2 \le 1\}$, taking $B = \{p\}$ with $p = (2, 0)$ satisfies all hypotheses of Theorem 6.3 (`Papers.arxiv_2303_05850.theorem48_chord_direction_counterexample`), while $x = (1/2, 1)$ and $y = (-1/2, 1)$ have $\|x\| = \|y\| = 1$, $x - y = p / \|p\|$, and $\|(x + y)/2\| = \|(0, 1)\| = 1$ (`Papers.arxiv_2303_05850.not_theorem48_literal`). The exact midpoint-collinear conclusion established by the proof is formalized in `Papers.arxiv_2303_05850.exists_midpoint_lt_of_hasUC_closedBall_dir`.

3. **Minor notation/indexing normalizations**:
   In `Annual_FMI_Zhelinski-Zlatanov-revised.tex:413` (following Example 3.3), $\{y_n\} \subset A$ is a notation slip for $\{y_n\} \subset B$. In Example 7.2 (`Annual_FMI_Zhelinski-Zlatanov-revised.tex:1073-1118`), the summands $E_n$ are indexed from $n = 2$ and sequences from $n = 1$, which we reindex cleanly from $n = 0$ via $E_{n+2}$.
