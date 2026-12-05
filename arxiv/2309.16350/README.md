# Intrinsic Hölder Spaces for Fractional Kinetic Operators (`arXiv:2309.16350v1`)

Lean 4 formalization of Maria Manfredini, Stefano Pagliarani, and Sergio Polidoro, *"Intrinsic
Hölder spaces for fractional kinetic operators"* (`ManfrediniPagliaraniPolidoro_arxiv.tex`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero imported megatheorems and zero open
conjecture axioms.

## Formalization Notes

This document records the two statement discrepancies identified while formalizing Maria Manfredini,
Stefano Pagliarani, and Sergio Polidoro, *"Intrinsic Hölder spaces for fractional kinetic
operators"* (`ManfrediniPagliaraniPolidoro_arxiv.tex`,
`arXiv:2309.16350v1`, DOI `10.1007/s00028-025-01062-0`). Both discrepancies occur in Section 5
and admit concrete counterexamples on canonical objects together with adjusted formulations proved in full
along with all downstream local results.

All counterexample theorems and amended results below are proved strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Constant-Factor Exponent in the Local Connecting Lemma (Lemma 17, `lem:connect`)

* **Source location**: `ManfrediniPagliaraniPolidoro_arxiv.tex:1910-1927` (`arXiv:2309.16350v1`, Section 5, Lemma 17 — 4th numbered item in Section 5, label `lem:connect`).
* **Printed statement**: The lemma asserts that for sufficiently small $h \in \mathbb{R}^d$, there
  exist $w \in \mathbb{R}^d$ with $\|w\| = 1$ and $\tau \ge 0$ satisfying
  $$|\tau| \le \frac{2}{\|B_{12}\|} |h|^{\frac{1}{\vartheta + 1}}$$
  such that $g_{w,\tau}(z) = (t, x + h, v)$.
* **Note**: By scaling in $B_{12} w$ within
  $$g_{w,\tau}(z) = (t,\, x + \tau^{\vartheta + 1} B_{12} w + O(\tau^{2\vartheta + 1}),\, v),$$
  solving $\tau^{\vartheta + 1} B_{12} w \approx h$ scales $\tau$ as
  $\|B_{12}^{-1} h\|^{\frac{1}{\vartheta + 1}}$ rather than $\|B_{12}\|^{-1} |h|^{\frac{1}{\vartheta + 1}}$
  (notice that $\|B_{12}^{-1}\|$ replaces $\|B_{12}\|^{-1}$ for general non-orthogonal invertible
  $B_{12}$, and more directly the power $\frac{1}{\vartheta + 1}$ is missing from the constant
  factor even when $B_{12}$ is a scalar multiple of the identity).
* **Formal counterexample**:
  - `Papers.arxiv_2309_16350.erratum_lem_connect_counterexample` (`Papers/arxiv_2309_16350/KolmogorovConnect.lean`)
  - Uses $d = 1$, $\vartheta = 1$, and the rank-$1$ non-degenerate drift
    $$B = \begin{pmatrix} 0 & 10 \\ 0 & 0 \end{pmatrix},$$
    for which $B_{12} = 10 I_1$, $\|B_{12}\| = 10$, and $g_{w,\tau}(z) = (t, x + 10 \tau^2 w, v)$.
    For every $\varepsilon > 0$ and $h = (\min(\varepsilon, 1)) e_0$, any $w$ with $\|w\| = 1$ and
    $\tau \ge 0$ realizing $g_{w,\tau}(z) = (t, x + h, v)$ satisfies $\tau^2 = \|h\| / 10$, whereas
    $$\left(\frac{2}{\|B_{12}\|} \|h\|^{1/2}\right)^2 = \frac{\|h\|}{25} < \frac{\|h\|}{10} = \tau^2.$$
* **Adjusted formulation and downstream restoration**:
  - `Papers.arxiv_2309_16350.exists_connectMap_eq` (`Papers/arxiv_2309_16350/KolmogorovConnect.lean`)
  - Proves for every $d \ge 1$, every rank-$d$ non-degenerate `B : BlockDrift d`, and every
    $\vartheta > 0$ that there exists $\varepsilon > 0$ such that every $\|h\| \le \varepsilon$ is
    connected by $g_{w,\tau}$ with $\|w\| = 1$, $0 \le \tau$, and
    $$\tau \le 2 \|B_{12}^{-1}\|^{\frac{1}{\vartheta + 1}} \|h\|^{\frac{1}{\vartheta + 1}}.$$
  - All downstream local spatial Hölder estimates and commutator steps (`local_holder_x_of_le_one_add_theta`,
    `step_XBi_of_IH_loc`, `localIntrinsicHolder_characterization`, and `localTaylor_bound`) are
    proved in full using this amended bound.

---

### 2. Homogeneous vs. Inhomogeneous Local Seminorm in Theorem 16 (`th:main_loc`) when $B_{22} \neq 0$

* **Source location**: `ManfrediniPagliaraniPolidoro_arxiv.tex:1845-1873` (`arXiv:2309.16350v1`, Section 5, Theorem 16 — 3rd numbered item in Section 5, label `th:main_loc`, local seminorm inequality `eq:maintheorem_part1_loc` and local Taylor estimate `eq:estim_tay_n_loc`).
* **Printed statement**: For general non-homogeneous Kolmogorov drift $B$ (with rank-$d$ $B_{12}$ and
  possibly nonzero $B_{11}, B_{21}, B_{22}$), Theorem 16 asserts the homogeneous local seminorm
  estimates
  $$\|Y_B^k \partial_v^\beta \partial_x^\gamma u\|_{C^{\alpha - \vartheta k - (1+\vartheta)|\gamma| - |\beta|}(\Omega_0)} \le \|u\|_{C^\alpha(\Omega_0)}$$
  (`eq:maintheorem_part1_loc`) and
  $$|u(z) - T_\alpha u(z_0; z)| \le c \|u\|_{C^\alpha(\Omega_0)} \|z_0^{-1} \circ z\|^\alpha$$
  (`eq:estim_tay_n_loc`) using the pure homogeneous seminorm $\|u\|_{C^\alpha(\Omega_0)}$ from
  Definition 14 (Section 5, `def:C_alpha_spaces_local`, which contains no zero-order $\sup_{\Omega_0}|u|$ or
  intermediate derivative suprema).
* **Note**: Unlike the homogeneous Galilean case ($B_{11}=B_{21}=B_{22}=0$),
  when $B_{22} \neq 0$ the commutator identity (`eq:commutator2`) is
  $$B_{12} \nabla_x u = [\nabla_v, Y_B] u - B_{22} \nabla_v u,$$
  so spatial derivatives pick up lower-order $Z_{B, B_{22} e_i} u$ terms and the flow $e^{\tau Y_B}$
  mixes $x$ and $v$. In particular, for the viscous Langevin drift
  $$B = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$$
  ($d = 1$, $B_{12} = B_{22} = I_1$) and $u(t, x, v) = (x_0 - v_0)^2$, the drift satisfies
  $e^{\tau B} (\xi_1, \xi_2) = (\xi_1, \xi_2) + (e^\tau - 1)(\xi_2, \xi_2)$, so $x_0 - v_0$ is
  invariant along $Y_B$. Hence $Y_B u \equiv 0$, $Z_{B,0} u(t, x, v) = -2(x_0 - v_0)$ with
  $Y_B(Z_{B,0} u) \equiv 0$ and $Z_{B,0}^2 u \equiv 2$ constant. Thus for $\vartheta = 1$ and
  $\alpha = 5/2$, $u \in C^{5/2}(\mathbb{R}^3)$ has homogeneous seminorm
  $\|u\|_{C^{5/2}(K)} = 0$ on every compact $K$, whereas $\partial_{x_0} u(t, x, v) = 2(x_0 - v_0)$
  has strictly positive $C^{1/2}(K)$-seminorm on $K = \overline{\Omega_0}$ for the unit ball
  $\Omega_0$ around $1$ (contradicting `eq:maintheorem_part1_loc`),
  and around $z_0 = 1$, $T_{5/2} u(1; (0, (\varepsilon e_0, 0))) = 0$ while
  $u(0, (\varepsilon e_0, 0)) = \varepsilon^2 > 0$ (contradicting `eq:estim_tay_n_loc`).
* **Formal counterexamples and non-vacuity witness**:
  - `Papers.arxiv_2309_16350.erratum_th_main_loc_part1_counterexample` (`Papers/arxiv_2309_16350/LocalTaylor.lean`):
    provides a counterexample to the literal homogeneous seminorm inequality `eq:maintheorem_part1_loc` for all $C \in \mathbb{R}$.
  - `Papers.arxiv_2309_16350.erratum_th_main_loc_taylor_counterexample` (`Papers/arxiv_2309_16350/LocalTaylor.lean`):
    provides a counterexample to the literal homogeneous Taylor bound `eq:estim_tay_n_loc` for every open neighborhood
    $U$ of $\zeta_0 = 1$, every $\Omega_0$, and every $c \in \mathbb{R}$.
  - `Papers.arxiv_2309_16350.exists_nontrivial_inLocalIntrinsicHolder_langevin` (`Papers/arxiv_2309_16350/LocalTaylor.lean`):
    verifies non-vacuity for $B = \mathrm{langevinBlockDrift}\ 1\ 1$ ($B_{22} \neq 0$,
    $B.\mathrm{NonDegenerate}$) and strict positivity of the inhomogeneous local norm.
* **Adjusted formulations proved in full**:
  - **General non-homogeneous drift ($B$ arbitrary rank-$d$ non-degenerate)**:
    - `Papers.arxiv_2309_16350.localIntrinsicHolder_characterization` (`Papers/arxiv_2309_16350/LocalTaylor.lean`):
      proves existence of $Y_B^k \partial_v^\beta \partial_x^\gamma u \in C^{\alpha - \deg}(\Omega)$
      for all $\vartheta k + (1+\vartheta)|\gamma| + |\beta| < \alpha$, together with the quantitative
      estimate
      $$\|Y_B^k \partial_v^\beta \partial_x^\gamma u\|_{\widetilde{C}^{\alpha - \deg}(K)} \le C \|u\|_{\widetilde{C}^\alpha(K)}$$
      in the full inhomogeneous local norm `localInhomogeneousNorm` (adding $\sup_K |u|$ recursively),
      with $C \ge 1$ independent of $u$ and $K$.
    - `Papers.arxiv_2309_16350.localTaylor_bound` (`Papers/arxiv_2309_16350/LocalTaylor.lean`):
      proves $|u(z) - T_\alpha u(z_0; z)| \le c \|u\|_{\widetilde{C}^\alpha(\overline{\Omega_0})} \|z_0^{-1} \circ z\|_\vartheta^\alpha$
      on connected open $U, \Omega_0$ with $\zeta_0 \in U$, $\overline{U} \subseteq \Omega_0$, and
      $\overline{\Omega_0} \subseteq \Omega$ compact.
  - **Homogeneous Galilean specialization ($B = \mathrm{galileanBlockDrift}\ d$, i.e. $B_{11}=B_{21}=B_{22}=0$)**:
    - `Papers.arxiv_2309_16350.localIntrinsicHolder_galilean_characterization` (`Papers/arxiv_2309_16350/LocalTaylor.lean`):
      proves the exact sharp constant-$1$ homogeneous seminorm bound
      $\|Y_B^k \partial_v^\beta \partial_x^\gamma u\|_{C^{\alpha-\deg}(K)} \le \|u\|_{C^\alpha(K)}$.
    - `Papers.arxiv_2309_16350.localTaylor_galilean_bound` (`Papers/arxiv_2309_16350/LocalTaylor.lean`):
      proves the local Taylor remainder bound with the original homogeneous seminorm
      $\|u\|_{C^\alpha(\overline{\Omega_0})}$.

## Source & Attribution

- **Title**: *Intrinsic Hölder spaces for fractional kinetic operators*
- **Author(s)**: Maria Manfredini, Stefano Pagliarani, Sergio Polidoro
- **Copyright**: Copyright © 2025 Maria Manfredini, Stefano Pagliarani, Sergio Polidoro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.16350 (`arXiv:2309.16350v1` formalized); DOI: https://doi.org/10.1007/s00028-025-01062-0; *Journal of Evolution Equations*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

Every compiled mathematical definition, construction, example, remark, lemma, proposition, and
theorem across Sections 1–5 of `arXiv:2309.16350v1` is formalized and proved in
`Papers.arxiv_2309_16350` strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Two statement discrepancies in Section 5 (`lem:connect` and `th:main_loc`) are disproved on
canonical examples under all standing paper hypotheses and amended (with full downstream
local results proved); see [Formalization Notes](#formalization-notes):

1. **Lemma 17 (`lem:connect`, Section 5)**: The printed factor `2 / ‖B₁₂‖` swaps `‖B₁₂⁻¹‖^(1/(ϑ+1))` for
   `‖B₁₂‖⁻¹`; disproved by `erratum_lem_connect_counterexample` and amended by
   `exists_connectMap_eq`.
2. **Theorem 16 (`th:main_loc`, Section 5)**: For general non-homogeneous Kolmogorov drifts with `B₂₂ ≠ 0`,
   the literal homogeneous local seminorm fails in both parts (`erratum_th_main_loc_part1_counterexample`,
   `erratum_th_main_loc_taylor_counterexample` on `langevinBlockDrift 1 1` and `(x₀ - v₀)^2`);
   repaired generally in the inhomogeneous local norm `localInhomogeneousNorm`
   (`localIntrinsicHolder_characterization`, `localTaylor_bound`) and proved sharp in the original
   homogeneous seminorm for `galileanBlockDrift d` (`localIntrinsicHolder_galilean_characterization`,
   `localTaylor_galilean_bound`).

## Architecture and Module Map

All paper modules live in `namespace Papers.arxiv_2309_16350` and build directly on
`PaperLib.Analysis.KineticTransport.GalileanGroup` (`GalileanGroup`, `KolmogorovGroup`,
`galileanShearCLM`) and `TauCeti.Analysis.ODE.GlobalSolution`.

| Module | Sections | Key Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2309_16350.lean`](Papers/arxiv_2309_16350/) | All | Top-level public export of all 20 modules |
| [`KineticOperators.lean`](Papers/arxiv_2309_16350/KineticOperators.lean) | §1, §2.1 | `PhaseSpace`, `leftTranslate`, `dilateFun`, `YDeriv`, `ZiDeriv`, `XiDeriv`, `ZiDeriv_YDeriv_sub_YDeriv_ZiDeriv`, `hormander_bracket_span`, `kineticNonlocalOp`, `fractionalKineticOp`, `nonlinearFractionalKineticOp`, `LieDifferentiableAt`, `lieDeriv` |
| [`IntrinsicHolder.lean`](Papers/arxiv_2309_16350/IntrinsicHolder.lean) | §2.2 | `InZHolder`, `InYHolder`, `jumpIndexSet`, `InIntrinsicHolder`, `intrinsicHolderSeminorm`, `mixedDeriv`, `intrinsicTaylorPoly`, `ϑ = 1/3` and `ϑ = 4/3` examples |
| [`FlowTaylor.lean`](Papers/arxiv_2309_16350/FlowTaylor.lean) | §3 | `abs_sub_taylorY_le` (Remark 10), `iterZDeriv`, `abs_sub_taylorZDir_le`, `abs_sub_taylorZ_le` (Remark 11) |
| [`IntrinsicPrelims.lean`](Papers/arxiv_2309_16350/IntrinsicPrelims.lean) | §3 | `expY_neg_expZ_neg_expY_expZ_step`, Proposition 12 (`holder_x_of_le_one_add_theta`) |
| [`IntrinsicTaylorCore.lean`](Papers/arxiv_2309_16350/IntrinsicTaylorCore.lean) | §4 | `PartialXExists`, `PartialVExists`, `IterYExists`, `MixedDerivExists`, `SpatialPart1`, `clairaut_2d_zero`, `continuous_of_inIntrinsicHolder`, `XiDeriv_partialX_eq_update`, `contDiff_spatial_of_spatialPart1`, `abs_sub_taylorX_le` |
| [`IntrinsicTaylorPart1.lean`](Papers/arxiv_2309_16350/IntrinsicTaylorPart1.lean) | §4.1 | `Part1At`, `intrinsicTaylor_of_part1` (Steps I–II) |
| [`IntrinsicTaylor.lean`](Papers/arxiv_2309_16350/IntrinsicTaylor.lean) | §2.2, §4.2 | `part1At_of_inIntrinsicHolder`, `XiDeriv_eq_commutator`, Theorem 7 (`intrinsicHolder_characterization`, `intrinsicTaylor_bound`), Remark 8 (`intrinsicTaylor_bound_le_min`) |
| [`IntrinsicTaylorRemarks.lean`](Papers/arxiv_2309_16350/IntrinsicTaylorRemarks.lean) | §2.2 | Remark 9 (`partialV_partialX_continuous`, `partialV_partialX_eq_partialX_partialV`, `exists_ZiDeriv_YDeriv_ne`), `exists_nontrivial_inIntrinsicHolder` |
| [`KolmogorovConnect.lean`](Papers/arxiv_2309_16350/KolmogorovConnect.lean) | §5 | `BlockDrift`, `BlockDrift.NonDegenerate`, `BlockDrift.invB₁₂`, `galileanBlockDrift`, `langevinBlockDrift`, `expYB`/`expZB`/`expXB`, `commutator_YB_ZB`, `z₆_eq`, `connectMap_eq`, `erratum_lem_connect_counterexample`, `exists_connectMap_eq` |
| [`LocalHolder.lean`](Papers/arxiv_2309_16350/LocalHolder.lean) | §5 | `exitRadius`, `domainExitRadius`, `ZBiDeriv`, `InLocalZHolder`, `InLocalYHolder`, `InLocalIntrinsicHolder`, `localIntrinsicHolderSeminorm`, `localInhomogeneousNorm`, `local_holder_x_le_min`, `continuousOn_of_inLocalIntrinsicHolder_le_min` |
| [`LocalFlowTaylor.lean`](Papers/arxiv_2309_16350/LocalFlowTaylor.lean) | §5 | `mixedDerivB`, `quasiDistB`, `intrinsicTaylorPolyB`, `inLocalIntrinsicHolder_mono`, `continuousOn_of_inLocalIntrinsicHolder`, `abs_sub_taylorYB_le` |
| [`LocalFlowTaylorExt.lean`](Papers/arxiv_2309_16350/LocalFlowTaylorExt.lean) | §5 | `clairaut_2d_ball`, `ZBDeriv_eq_sum_ZBiDeriv`, `abs_sub_taylorZBi_le`, `abs_sub_taylorZBDir_le` |
| [`LocalSpatialHolder.lean`](Papers/arxiv_2309_16350/LocalSpatialHolder.lean) | §5 | `exists_compact_thickening_loc`, `connectMap_step_bounds_loc`, `local_four_step_diff_le`, `local_holder_x_of_le_one_add_theta`, `local_holder_x_galilean_of_le_one_add_theta` |
| [`LocalVelTaylor.lean`](Papers/arxiv_2309_16350/LocalVelTaylor.lean) | §5 | `ZBiDeriv_comm`, `abs_sub_taylorZB_le`, `localMixedDerivExists`, `LocalPart1Qual`, `localPartialXExists_of_step` |
| [`LocalSpatialTaylor.lean`](Papers/arxiv_2309_16350/LocalSpatialTaylor.lean) | §5 | `XBiDeriv_partialXB_eq_update`, `contDiffOn_spatial_of_localSpatialPart1`, `abs_sub_taylorXB_of_step` |
| [`LocalTaylorSteps.lean`](Papers/arxiv_2309_16350/LocalTaylorSteps.lean) | §5 | Monomial and splitting estimates (`intrinsicTaylorPolyB_eq_full_split`) |
| [`LocalTaylorPart1.lean`](Papers/arxiv_2309_16350/LocalTaylorPart1.lean) | §5 | `localTaylor_of_part1_compact`, `localTaylor_galilean_of_part1_compact`, `localTaylor_of_part1_nbhd`, `localTaylor_galilean_of_part1_nbhd` |
| [`LocalSpatialCommutator.lean`](Papers/arxiv_2309_16350/LocalSpatialCommutator.lean) | §5 | `YBDeriv_ZBDeriv_eq_sum`, `ZBDeriv_B22_eq_sum`, `commutator_I8_bound_loc`, `loop_YB_tail_loc`, `loop_ZB_tail_loc` |
| [`LocalSpatialStep.lean`](Papers/arxiv_2309_16350/LocalSpatialStep.lean) | §5 | `step_XBi_of_IH_loc`, `step_XBi_galilean_of_IH_loc`, `partialXB_uniform_of_step_loc`, `partialXB_seminorm_le_of_step_on` |
| [`LocalTaylor.lean`](Papers/arxiv_2309_16350/LocalTaylor.lean) | §5 | `localPart1Qual_of_inLocalIntrinsicHolder`, `localXBiDeriv_eq_commutator`, Theorem 16 (`localIntrinsicHolder_characterization`, `localTaylor_bound`), Galilean sharp theorems (`localIntrinsicHolder_galilean_characterization`, `localTaylor_galilean_bound`), Note 2 counterexamples, `exists_nontrivial_inLocalIntrinsicHolder_langevin` |

## Source Correspondence

| Source Item (`ManfrediniPagliaraniPolidoro_arxiv.tex`) | Lean Declaration(s) (`Papers.arxiv_2309_16350`) | Status |
|:--- |:--- |:--- |
| §1 `e1`, `eq:Y`, `e1_prot`, `eq:kernel_prot`, `e1_prot-p`, `eq:kernel_prot-p` | `kineticNonlocalOp`, `YDeriv`, `fractionalLaplacianKernel`, `fractionalKineticOp`, `nonlinearFractionalKineticOp` | Formalized |
| §1 `eq:Z_fields`, `eq:commutator`, `eq:hormander` | `ZiDeriv`, `ZiDeriv_YDeriv_sub_YDeriv_ZiDeriv`, `fderiv_lieBracket_vel_drift`, `hormander_bracket_span` | Formalized |
| §2.1 `eq:translation`, `eq:translation_invariance`, `eq:dilation`, `eq:dilation_invariance` | `leftTranslate`, `fractionalKineticOp_leftTranslate`, `dilateFun`, `YDeriv_dilateFun`, `ZDeriv_dilateFun`, `fractionalKineticOp_dilateFun` | Formalized |
| §2.1 `eq:def_curva_integrale_campo`, Definition 1 (`def:intrinsic_alpha_Holder3`) | `globalSolution_driftFieldVec`, `globalSolution_velFieldVec`, `LieDifferentiableAt`, `lieDeriv` | Formalized |
| §2.2 Definition 2 (`def:intrinsic_alpha_Holder`) | `InZHolder`, `zHolderSeminorm`, `InYHolder`, `yHolderSeminorm` | Formalized |
| §2.2 `index`, Definition 3 (`def:C_alpha_spaces`, `e9`–`e11`) | `jumpIndexSet`, `InIntrinsicHolder`, `intrinsicHolderSeminorm`, `inIntrinsicHolder_iff_*` | Formalized |
| §2.2 Examples 4–6 (`ϑ = 1/3`, `ex:kappa_3_2` `ϑ = 4/3`, Taylor example) | `jumpIndexSet_one_third_mem`, `inIntrinsicHolder_one_third_*`, `jumpIndexSet_four_thirds_mem`, `inIntrinsicHolder_four_thirds_*`, `intrinsicTaylorPoly_four_thirds_*` | Formalized |
| §2.2 `eq:TAy_pol` | `multiNorm`, `multiFactorial`, `multiPow`, `homDeg`, `mixedDeriv`, `intrinsicTaylorPoly` | Formalized |
| §2.2 Theorem 7 (`th:main`, `eq:maintheorem_part1_global`, `eq:estim_tay_n`) | `intrinsicHolder_characterization`, `intrinsicTaylor_bound` (and `exists_nontrivial_inIntrinsicHolder`) | Formalized |
| §2.2 Remark 8 (`rcaa`) | `intrinsicTaylor_bound_le_min` | Formalized |
| §2.2 Remark 9 (`rem-dx-dv`) | `partialV_partialX_continuous`, `partialV_partialX_eq_partialX_partialV`, `exists_ZiDeriv_YDeriv_ne` | Formalized |
| §3 Remark 10 (`rem:eq:mean_value_Yn`) | `exists_lagrange_remainder_Y`, `abs_sub_taylorY_le` | Formalized |
| §3 Remark 11 (`rem:eq:mean_value_Zn`) | `abs_sub_taylorZDir_le`, `abs_sub_taylorZ_le` | Formalized |
| §3 Proposition 12 (`prop:holder_x`, `eq:claim`) | `expY_neg_expZ_neg_expY_expZ_step`, `holder_x_of_le_one_add_theta` | Formalized |
| §4.1–§4.2 Steps I–II & Commutator Proof | `intrinsicTaylor_of_part1`, `part1At_of_inIntrinsicHolder`, `XiDeriv_eq_commutator` | Formalized |
| §5 Block Drift, `eq:commutator2`, Flows & Group Law (`eq:translation_non`) | `BlockDrift`, `BlockDrift.NonDegenerate`, `BlockDrift.invB₁₂`, `galileanBlockDrift`, `langevinBlockDrift`, `commutator_YB_ZB`, `expYB`, `expZB`, `expXB` | Formalized |
| §5 Exit Distances, Definition 13 (`def:intrinsic_alpha_Holder_local`), Definition 14 (`def:C_alpha_spaces_local`), Remark 15 (Monotonicity) | `exitRadius`, `domainExitRadius`, `InLocalZHolder`, `InLocalYHolder`, `InLocalIntrinsicHolder`, `localIntrinsicHolderSeminorm`, `localInhomogeneousNorm`, `inLocalIntrinsicHolder_mono` | Formalized |
| §5 `eq:TAy_pol_non`, `eq:gamma_k1_ter_non`, `eq:def_g1` | `intrinsicTaylorPolyB`, `z₆_eq`, `wPrime`, `connectMap_eq` | Formalized |
| §5 Lemma 17 (`lem:connect`, `eq:g1_estim`) | `erratum_lem_connect_counterexample`, `exists_connectMap_eq` | Counterexample + adjusted formulation (`## Formalization Notes`) |
| §5 Theorem 16 (`th:main_loc`, `eq:maintheorem_part1_loc`, `eq:estim_tay_n_loc`) | `erratum_th_main_loc_part1_counterexample`, `erratum_th_main_loc_taylor_counterexample`, `localIntrinsicHolder_characterization`, `localTaylor_bound`, `localIntrinsicHolder_galilean_characterization`, `localTaylor_galilean_bound` | Counterexamples + adjusted formulations (`## Formalization Notes`) |
