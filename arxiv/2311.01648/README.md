# The Role of Soil Surface in a Sustainable Semiarid Ecosystem (`arXiv:2311.01648v1`)

Lean 4 formalization of the analytical mathematical results in Swadesh Pal, Malay Banerjee, and
Roderick Melnik, *The Role of Soil Surface in a Sustainable Semiarid Ecosystem* (`arXiv:2311.01648v1`).

## Formalization Notes

The following two statement discrepancies in the compiled source (`main.tex`, `arXiv:2311.01648v1`) are resolved by adjusted formulations with counterexample theorems proved under standard Lean axioms in `Papers/arxiv_2311_01648/WaterPlant.lean`:

1. **Linear stability condition for the upper vegetated equilibrium $(u_1, v_1)$ (`main.tex:161, 169, 322, 354`, `arXiv:2311.01648v1`)**:
   - **Source statement**: The text asserts that for $\alpha > 2\beta$, the upper vegetated steady state $(u_1, v_1)$ is linearly stable (with trace $a_{11} + a_{22} < 0$).
   - **Discrepancy & counterexample**: At $(u_1, v_1)$, $\det J(u_1, v_1) = \beta(v_1^2 - 1) > 0$ holds for all $\alpha > 2\beta > 0$, while $\mathrm{tr}\, J(u_1, v_1) = \beta - (1 + v_1^2)$ is strictly negative if and only if $\beta < 1 + v_1^2$ (`Papers.arxiv_2311_01648.isHurwitzStable_waterPlantJacobian_upper_iff`). For $0 < \beta \le 2$ (including Table 1's $\beta = 0.45$) this holds automatically because $v_1 > 1$ (`Papers.arxiv_2311_01648.isHurwitzStable_waterPlantJacobian_upper_of_le_two`), whereas for $\beta > 2$ and $\alpha$ close to $2\beta$ the equilibrium is linearly unstable; e.g., at $(\alpha, \beta) = (6.1, 3)$, $(u_1, v_1) = (2.5, 1.2)$ has $1 + v_1^2 = 2.44 < 3$ and is not Hurwitz stable (`Papers.arxiv_2311_01648.waterPlantJacobian_upper_unstable_counterexample`).
   - **Formalization**: Downstream two-species Turing and advection threshold theorems (`one_lt_criticalWaterDiffusion_waterPlant`, `isTuringUnstable_waterPlantSwappedJacobian_iff`, `exists_growing_cos_mode_waterPlant_of_gt_critical`, `exists_waterPlantDispC_neg_iff`, `exists_pos_root_waterPlantAdvDispMatrix_of_gt_critical`, `waterPlantAdvDispMatrix_flat_zero_du_re_neg`, `waterPlantAdvDispMatrix_zero_du_advection_threshold`) assume the sharp temporal stability hypothesis $\beta < 1 + v_1^2$, and `Papers.arxiv_2311_01648.isHurwitzStable_ecosystemJacobian_upper_iff` states the unrestricted equivalence $\beta < 1 + v_1^2 \land \mu\gamma v_1/(v_1 + h) < \eta$.

2. **Sign selection in the critical water diffusivity formula $d_u^c$ (`main.tex:354-355`, `arXiv:2311.01648v1`)**:
   - **Source statement**: On `main.tex:355`, the critical Turing diffusivity is printed with $\pm$,
     $$d_u^c = \frac{a_{11} a_{22} - 2 a_{12} a_{21} \pm \sqrt{(a_{11} a_{22} - 2 a_{12} a_{21})^2 - a_{11}^2 a_{22}^2}}{a_{22}^2},$$
     accompanied by the claim that $C(k^2)$ changes sign for a range of $k > 0$ when $d_u > d_u^c$.
   - **Discrepancy & counterexample**: Negative values of $C(k^2)$ at $k^2 > 0$ additionally require $d_u a_{22} + a_{11} > 0$, which excludes the $-$ root $d_u^- < -a_{11}/a_{22}$. For example, at the temporally stable equilibrium $(\alpha, \beta) = (2.5, 1)$ with $(u_1, v_1) = (0.5, 2)$, choosing $d_u = 5$ satisfies $d_u^- = 11 - \sqrt{96} < 5$, yet $C(k^2) = 5 k^4 + 3 > 0$ for all $k^2 \ge 0$ (`Papers.arxiv_2311_01648.criticalWaterDiffusion_minus_branch_counterexample`).
   - **Formalization**: `Papers.arxiv_2311_01648.criticalWaterDiffusion` uses strictly the $+$ root, which is proved necessary and sufficient for $C(k^2)$ to become negative at some $k^2 > 0$ (`Papers.arxiv_2311_01648.exists_waterPlantDispC_neg_iff`) and for Turing instability (`Papers.arxiv_2311_01648.isTuringUnstable_waterPlantSwappedJacobian_iff`).

## Source & Attribution

- **Title**: *The Role of Soil Surface in a Sustainable Semiarid Ecosystem*
- **Author(s)**: Swadesh Pal, Malay Banerjee, Roderick Melnik
- **Copyright**: Copyright © 2023 Swadesh Pal, Malay Banerjee, Roderick Melnik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.01648 (`arXiv:2311.01648v1`); arXiv q-bio.PE (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **PDE Formulation & Non-Dimensionalization (`Methods`)**:
   - Classical reaction-advection-diffusion PDE predicates for the two-species Klausmeier water-plant model (`\ref{STMV}`), the dimensional three-species water-plant-herbivore model with Holling type II grazing (`\ref{NSTMV}`), and its non-dimensional counterpart (`\ref{NDSTMV}`).
   - Proof that the parameter and coordinate rescaling transforms classical solutions of the dimensional three-species PDE into classical solutions of the non-dimensional PDE (`isNondimEcosystemSol_rescale`), specialization to the herbivore-free two-species system (`isDimensionalEcosystemSol_of_waterPlant`), and exact verification of the parameter calibration identities in Table 1.
2. **Two-Species Water-Plant Equilibria, Stability & Turing/Advection Thresholds (`Results` & `Methods`)**:
   - Complete algebraic classification of equilibria of `\ref{SEQ1}` across $\alpha < 2\beta$ (unique bare state $(\alpha, 0)$), $\alpha = 2\beta$ (saddle-node threshold), and $\alpha > 2\beta$ (three distinct equilibria $(u_0, v_0)$, $(u_1, v_1)$, $(u_2, v_2)$ with exact ordering $0 < u_1 < \beta < u_2 < \alpha$ and $0 < v_2 < 1 < v_1$).
   - Partial-derivative verification of `waterPlantJacobian`, linear stability (`Matrix.IsHurwitzStable`) of $(u_0, v_0)$ for all $\beta > 0$, linear instability of $(u_2, v_2)$ for all $\alpha > 2\beta > 0$, exact stability criterion $\beta < 1 + v_1^2$ at $(u_1, v_1)$ (holding unconditionally for all $0 < \beta \le 2$), and a concrete counterexample (`waterPlantJacobian_upper_unstable_counterexample`) when $\beta > 2$ (see `## Formalization Notes`).
   - Flat-ground Turing dispersion polynomial (`\ref{SWPML}`) and explicit dispersion root characterization (`λ±(k²)`), small-wavenumber positivity of $C(k^2)$, exact sign-change threshold $d_u > d_u^c$ with $d_u^c > 1$ (plus counterexample `criticalWaterDiffusion_minus_branch_counterexample` ruling out the $-$ branch of `main.tex:355`, see `## Formalization Notes`), existence of exponentially growing linearized cosine modes on $\mathbb{R}^2$ above $d_u^c$ and unstable transverse modes irrespective of downhill flow $(a_x, a_y)$, absence of stationary Turing instability and strict negative growth rates at $d_u = 0$ on flat ground, and a single sharp critical downhill-flow advection threshold $a_x^c > 0$ at $d_u = 0, a_y = 0$.
3. **Three-Species Ecosystem Equilibria, Bifurcations & Role of Soil Surface (`Results` & `Methods`)**:
   - Complete classification of boundary ($w = 0$) and interior ($w \ne 0$) equilibria of `\ref{SEQ}`, including uniqueness of $(u_*, v_*, w_*)$ for $\mu\gamma \ne \eta$ and strict positivity equivalence $\eta < \mu\gamma$ and $v_2 < v_* < v_1$ (for $\alpha > 2\beta$).
   - Partial-derivative verification of `ecosystemJacobian`, linear stability of the water-only steady state $(\alpha, 0, 0)$, linear instability of $(u_2, v_2, 0)$, exact stability criterion $\beta < 1 + v_1^2 \land \mu\gamma v_1/(v_1 + h) < \eta$ and transcritical bifurcation exchanging stability between $(u_1, v_1, 0)$ and $(u_*, v_*, w_*)$ at $\mu\gamma v_1 / (v_1 + h) = \eta$, Routh–Hurwitz / Hopf bifurcation characterization of $(u_*, v_*, w_*)$, concrete instability at $\gamma = 0.11$, and existence of a Hopf crossing $\gamma_H \in (0.1, 0.11)$ at the Fig. 1 / Fig. 6 baseline.
   - Proof that on flat ground without groundwater diffusion ($d_u = 0$), stationary Turing instability cannot arise for any herbivore diffusivity $d_w \ge 0$ (with full Hurwitz stability across all $d_w \ge 0$ and all wavenumbers at the paper's baseline parameters), whereas sufficient groundwater diffusion ($d_u = 500$, even at $d_w = 0$) induces stationary Turing instability.

Numerical finite-difference PDE simulations and graphical bifurcation/pattern figures (Figures 1–6) are computational experiments outside the scope of these analytical proofs. See [Formalization Notes](#formalization-notes) for two minor source statement clarifications resolved with counterexamples and sharp conditions.

## Module Map

- [`Papers/arxiv_2311_01648.lean`](Papers/arxiv_2311_01648/): Root umbrella importing all submodules.
- [`Papers/arxiv_2311_01648/Defs.lean`](Papers/arxiv_2311_01648/Defs.lean): PDE predicates, non-dimensionalization maps, equilibrium definitions, Jacobians, dispersion relations, and critical water diffusivity.
- [`Papers/arxiv_2311_01648/Nondim.lean`](Papers/arxiv_2311_01648/Nondim.lean): Non-dimensionalization scaling theorem, two-species specialization, and Table 1 parameter calibration identities.
- [`Papers/arxiv_2311_01648/WaterPlant.lean`](Papers/arxiv_2311_01648/WaterPlant.lean): Two-species equilibrium classification, linear stability, flat-ground Turing dispersion, critical water diffusion threshold, and downhill-advection threshold.
- [`Papers/arxiv_2311_01648/Ecosystem.lean`](Papers/arxiv_2311_01648/Ecosystem.lean): Three-species equilibrium classification, transcritical and Hopf bifurcations, and flat-ground groundwater diffusion analysis.
- [Formalization Notes](#formalization-notes): Record of source statement discrepancies.
