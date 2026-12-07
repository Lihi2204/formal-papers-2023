# Formalization of `arXiv:2312.12684v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of F. W. Nijhoff and D. J. Zhang, *"On the Lagrangian multiform structure of the extended lattice Boussinesq system"*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record verified mathematical discrepancies in `main.tex` (`arXiv:2312.12684v3`, F. W. Nijhoff and D. J. Zhang, *"On the Lagrangian multiform structure of the extended lattice Boussinesq system"*).

### 1. Sign in the `u_{001}` Corner Euler--Lagrange Equation `(3.5c)`

- **Source location**: `main.tex`, Section 3, equation `(3.5c)` (`\label{eq:CELc}`, line 478, `arXiv:2312.12684v3`).
- **Note**: Compiled equation `(3.5c)` prints `+(p-q+\wh{\ol{u}}-\wt{\ol{u}})(p+q-\wh{\wt{\ol{u}}})` with a `+` sign when differentiating `(\square \mathcal{L}^{(3)})_{pqr}` with respect to `\ol{u} = u(n, m, l + 1)`. In `(\square \mathcal{L}^{(3)})_{pqr}`, `\ol{u}` enters through `\mathcal{L}^{(3)}_{pq}(\ol{u}, \wt{\ol{u}}, \wh{\ol{u}}, \wh{\wt{\ol{u}}})`, where the product term enters with `- (p + q + \ol{u})(p + q - \wh{\wt{\ol{u}}})(p - q + \wh{\ol{u}} - \wt{\ol{u}})`, so its partial derivative with respect to `\ol{u}` is `-(p - q + \wh{\ol{u}} - \wt{\ol{u}})(p + q - \wh{\wt{\ol{u}}})`.
- **Lean counterexample on an intended-domain 3D solution**:
  - `uRat3D n m l := 1 / (n / 3 + m / 2 + l + 1 / 5)` solves the 3D coupled pure lattice Boussinesq system (`extBoussinesq3D_uRat3D` at `⟨0, 0, 1⟩`, `(p, q, r) = (3, 2, 1)`) everywhere on `ℤ^3` with nonvanishing quad denominators (`uRat3D_quadDenom_*_ne_zero`).
  - `cornerELBSQU001_uRat3D` proves the repaired expression `cornerELBSQU001` (`-` sign) vanishes for all `(n, m, l)`, matching the exact variational derivative `hasDerivAt_cubeActionBSQ_corner`.
  - `cornerELBSQCompiledU001_uRat3D_ne_zero` proves that the compiled `+` expression evaluates to `3300 / 391 ≠ 0` at `(n, m, l) = (0, 0, 0)`.

## Source & Attribution

- **Title**: *On the Lagrangian multiform structure of the extended lattice Boussinesq system*
- **Author(s)**: F. W. Nijhoff, D. J. Zhang
- **Copyright**: Copyright © 2023 The author(s) (F. W. Nijhoff and D. J. Zhang; distributed under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2312.12684 (`arXiv:2312.12684v3`); DOI: `https://doi.org/10.46298/ocnmp.12759`; *Open Communications in Nonlinear Mathematical Physics*, Special Issue in Memory of Decio Levi (2024), `ocnmp:12759`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical systems, Lagrangians, discrete Euler--Lagrange variational equivalences, multiform 2-forms and elementary 3-cube actions, all eight corner Euler--Lagrange equations, variable separation to lattice potential KdV, potential reduction (`F_r`, `G_r`) to the 9-point scalar equation, the double-zero decompositions `(3.6a)`--`(3.6c)` and variational equivalence `(3.7a)`--`(3.7b)`, the coupled 2D non-potential system `(3.8a)`--`(3.8b)`, and the Section 4 hierarchy linear combination (`M`-level linearity/closure and `M = 3`) in `main.tex` (`arXiv:2312.12684v3`), together with global non-degenerate 2D/3D rational and 1-soliton witnesses; the `M \to \infty` speculative paragraph at the end of Section 4 (`lines 635–643`) contains heuristic remarks and no formal mathematical statements.
- **Formalization notes**: One sign discrepancy in compiled equation `(3.5c)` (`+` instead of `-` before `(p - q + \wh{\ol{u}} - \wt{\ol{u}})(p + q - \wh{\wt{\ol{u}}})`) is documented with a compiling Lean counterexample in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Paper section / equation | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1 | `Papers/arxiv_2312_12684/Defs.lean`, `Lagrangians.lean` | `BoussinesqCoeffs`, `dispPoly`, `ExtBoussinesq2D`, `PureBoussinesq2D`, `LatticePotentialKdV2D`, `DiscreteWave2D`, `FullBoussinesq2D`, `lpKdV_iff_extBoussinesq2D`, `fullBoussinesq2D_of_extBoussinesq2D` |
| Sec. 2 (`\label{eq:LBSQLagr}`--`\label{eq:fullBSQ}`) & Sec. 4 (`M = 3`) | `Papers/arxiv_2312_12684/Defs.lean`, `Lagrangians.lean` | `lagrangianTriv`, `lagrangianKdV`, `lagrangianBSQ`, `lagrangianExtBSQ`, `lagrangianHierarchy`, `lagrangianHierarchy_three`, `hasDerivAt_quadPatchAction_extBSQ_zero_iff_fullBSQ`, `hasDerivAt_quadPatchAction_triv_zero_iff_linearWave`, `hasDerivAt_quadPatchAction_kdv_zero_iff`, `hasDerivAt_quadPatchAction_bsq_zero_iff` |
| Sec. 3 (`\label{eq:LBSQmulti}`--`\label{eq:boxL}`) & Sec. 4 (general `M`, `M = 3`) | `Papers/arxiv_2312_12684/CubeAction.lean` | `lagrangianExtBSQ_skew`, `extBSQTwoForm`, `extBSQSurfaceAction`, `extBSQSurfaceAction3D_eq_of_cubeFlip`, `cubeActionExtBSQ_eq_linear_comb`, `cubeActionHierarchy_eq_sum`, `cubeActionHierarchy_eq_zero_of_closed`, `cubeActionHierarchy_three`, `cubeExteriorDeriv_extBSQTwoForm3D`, `cubeActionKdV_eq`, `cubeActionBSQ_eq`, `lkpCube_eq_zero_of_extBoussinesq3D`, `hasFDerivAt_cubeActionExtBSQ` |
| Sec. 3 (`\label{eq:CELe}`--`\label{eq:CELd}`, potential reduction `F_r, G_r`) | `Papers/arxiv_2312_12684/CornerEquations.lean` | `cornerELKdVU001`, `cornerELKdVU110`, `hasDerivAt_cubeActionKdV_*`, `lpKdV_of_cornerELKdV_separated`, `cornerELBSQU001`, `cornerELBSQCompiledU001`, `cornerELBSQU110`, `cornerELExtBSQ`, `hasDerivAt_cubeActionExtBSQ_corner_eq`, `cornerELBSQU001_sub_shiftR_lkpCube`, `cornerELBSQU110_add_shiftRInv_lkpCube`, `potentialFr_eq_of_pureBoussinesq3D`, `potentialGr_eq_of_pureBoussinesq3D`, `potentialGr_sub_eq_potentialFr_add_iff_fullBSQ` |
| Sec. 3 (`\label{eq:DoubleZero}`, non-potential 2D system) | `Papers/arxiv_2312_12684/DoubleZero.lean` | `cubeActionTriv_doubleZero`, `cubeActionKdV_doubleZero`, `cubeActionBSQ_doubleZero`, `cubeActionExtBSQ_doubleZero`, `lkpCube_eq_mul_sub_*`, `cubeActionExtBSQ_eq_log_one_sub`, `cubeActionExtBSQ_eq_zero_of_lkpCube`, `doubleZeroPrefactor_cyclic_eq`, `cubeClosure_and_cornerCritical_of_doubleZero_extBSQ`, `cornerELExtBSQ_u001_eq_of_lkpCube`, `doubleZero_iff_hasDerivAt_cubeActionExtBSQ_corner`, `nonPotentialExtBSQ2D_of_doubleZero` |
| Global 2D & 3D witnesses + `(3.5c)` counterexample | `Papers/arxiv_2312_12684/Lagrangians.lean`, `Witnesses.lean` | `uSol2D`, `extBoussinesq2D_soliton`, `uRat3D`, `extBoussinesq3D_uRat3D`, `cornerELBSQU001_uRat3D`, `cornerELBSQCompiledU001_uRat3D_ne_zero`, `cubeActionBSQCompiled_eq_cubeActionBSQ_uRat3D`, `uSol3D`, `extBoussinesq3D_soliton`, `doubleZeroDualBSQ_soliton`, `nonPotentialExtBSQ2D_soliton`, `hasDerivAt_cubeActionExtBSQ_soliton`, `extBSQSurfaceAction3D_eq_of_cubeFlip_soliton` |
