# Impulsive Feedback Control for Dosing Applications (`arXiv:2311.06087v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the mathematical framework and theorems in Alexander Medvedev, Anton Proskurnikov,
and Zhanybai T. Zhusubaliyev, *Impulsive feedback control for dosing applications*, staged from
`arXiv:2311.06087` (`v1`, `ecc24.tex`).

## Scope & Overview

This formalization covers all mathematical definitions, impulsive differential equation solutions,
return-map fixed-point and Jacobian stability results, asymptotic transient output bounds,
1-cycle output-corridor feasibility conditions, saturated piecewise-affine controller design
equations, and certified numerical enclosures for the neuromuscular blockade (*atracurium*)
benchmark in Sections II–VII of `arXiv:2311.06087v1`, proved without `sorry` or additional axioms:

- **Three-compartment PK/PD Wiener plant & pulse-modulated impulsive trajectories**
  (`Papers.arxiv_2311_06087.Plant`, `Papers.arxiv_2311_06087.ImpulsiveDynamics`):
  - Third-order cascaded pharmacokinetic transfer function $W(s)$ (`Papers.arxiv_2311_06087.pkTransferFun`) and
    pharmacodynamic Hill function $\varphi(\bar{y})$ (`Papers.arxiv_2311_06087.hillPD`), with exact derivative
    (`Papers.arxiv_2311_06087.hillPDDeriv`), two-sided inverse $\varphi^{-1}(y)$ (`Papers.arxiv_2311_06087.hillPDInv`), strict
    antitonicity, and concentration-corridor equivalence (`Papers.arxiv_2311_06087.mem_Icc_hillPD_iff`).
  - Cascaded state-space realization `(Papers.arxiv_2311_06087.cascadeMatrix, Dynamics.cascadeInput,
    Dynamics.cascadeOutput)` with $C B = 0$, relative degree $3$, transfer-function realization,
    Metzler orthant positivity, Hurwitz stability, and closed-form matrix-exponential entries.
  - Admissible modulation functions (`Papers.arxiv_2311_06087.IsAdmissibleModulation`), firing schedules
    (`Papers.arxiv_2311_06087.firingTime`), discrete pre-jump rollouts (`Papers.arxiv_2311_06087.preJumpState`), continuous-time
    piecewise-smooth impulsive trajectories (`Papers.arxiv_2311_06087.impulsiveState`,
    `Papers.arxiv_2311_06087.IsImpulsiveSolution`) with existence, uniqueness, global output continuity across
    bolus jumps, and closed-loop feedback rollouts (`Papers.arxiv_2311_06087.closedLoopPreJump`,
    `Papers.arxiv_2311_06087.closedLoopTSeq`, `Papers.arxiv_2311_06087.closedLoopLamSeq`).
- **1-cycle periodic orbits, return map, and local orbital stability**
  (`Papers.arxiv_2311_06087.OneCycle`):
  - Non-existence of constant equilibria (`Papers.arxiv_2311_06087.not_exists_const_impulsiveState`,
    `Papers.arxiv_2311_06087.not_isImpulsiveSolution_const`, `Papers.arxiv_2311_06087.not_exists_const_closedLoop_impulsiveState`).
  - Pre-jump return map $Q(\xi) = e^{\Phi(C \xi) A}(\xi + F(C \xi) B)$ (`Papers.arxiv_2311_06087.returnMap`),
    invertibility of $I - e^{T A}$, unique pre-jump fixed point
    $X = \lambda (I - e^{T A})^{-1} e^{T A} B$ (`Papers.arxiv_2311_06087.oneCycleFixedPoint`) vs. post-jump state
    $X + \lambda B = \lambda (I - e^{T A})^{-1} B$ (`Papers.arxiv_2311_06087.oneCyclePostJump`), and linear output
    agreement $C X = C (X + \lambda B)$.
  - Normalized 1-cycle output profile $\xi_T(\tau) = C e^{\tau A} (I - e^{T A})^{-1} B$
    (`Papers.arxiv_2311_06087.xiProfile`), $T$-periodicity, and continuous output range characterization.
  - Exact Fréchet derivative $Q'(X) = e^{T A} + K C$ (`Papers.arxiv_2311_06087.returnJacobian`,
    `Papers.arxiv_2311_06087.hasFDerivAt_returnMap`) and Schur-linearized local asymptotic stability
    (`Papers.arxiv_2311_06087.isDiscreteLocallyAsymptoticallyStable_returnMap`,
    `Papers.arxiv_2311_06087.exists_nhds_tendsto_closedLoop_oneCycle`).
- **Asymptotic transient output bounds (`Lemma 1`)**
  (`Papers.arxiv_2311_06087.TransientBounds`):
  - Ultimate $\limsup_{t \to \infty} \bar{y}(t)$ and $\liminf_{t \to \infty} \bar{y}(t)$ bounds
    (`Papers.arxiv_2311_06087.limsup_impulsiveLinearOutput_le`, `Papers.arxiv_2311_06087.liminf_impulsiveLinearOutput_ge`, and
    closed-loop / `IsImpulsiveSolution` counterparts) established via piecewise-$C^1$ integrating
    factors across the three-compartment cascade for arbitrary positive rates $a_1, a_2, a_3 > 0$
    and gains $g_1, g_2 > 0$.
- **Control problem specifications & output-corridor feasibility (`Corollary 1`, `Corollary 2`,
  `Lemma 2`)** (`Papers.arxiv_2311_06087.Feasibility`):
  - Formal specifications of Control Problem 1 (`Papers.arxiv_2311_06087.SolvesControlProblem1`) and Control
    Problem 2 (`Papers.arxiv_2311_06087.SolvesControlProblem2`).
  - Necessary 1-cycle dose inequalities (`Corollary 1`: `Papers.arxiv_2311_06087.oneCycle_necess_bounds`,
    `Papers.arxiv_2311_06087.oneCycle_necess_lam_max`).
  - Exponential sufficient feasibility condition (`Corollary 2`:
    `Papers.arxiv_2311_06087.exists_oneCycle_inOutputCorridor_of_exp_le`,
    `Papers.arxiv_2311_06087.exists_oneCycle_inOutputCorridor_of_exp_lt`).
  - Exact profile ratio condition and minimal feasible dose $\lambda_{\mathrm{opt}} =
    \bar{y}_{\min} / \min_{\tau \in [0, T]} \xi_T(\tau)$ (`Lemma 2`:
    `Papers.arxiv_2311_06087.oneCycleWienerOutput_mem_Icc_iff`, `Papers.arxiv_2311_06087.exists_oneCycle_inOutputCorridor_iff`,
    `Papers.arxiv_2311_06087.isLeast_oneCycle_inOutputCorridor_dose`).
- **Saturated affine controller synthesis & certified NMB benchmark**
  (`Papers.arxiv_2311_06087.Design`):
  - Saturated piecewise-affine modulation functions (`Papers.arxiv_2311_06087.satAffine`, `Papers.arxiv_2311_06087.designPhi`,
    `Papers.arxiv_2311_06087.designF`), chain-rule slope formulas, and Control Problem 1 synthesis theorem
    (`Papers.arxiv_2311_06087.solvesControlProblem1_synthesized`).
  - Weighted row-sum Schur stability criterion (`Papers.arxiv_2311_06087.isSchurStable_of_weighted_row_sum_lt_one`)
    and certified rational enclosures for the atracurium benchmark fixed point, return-map
    Jacobian stability, and Control Problem 1 satisfaction
    (`Papers.arxiv_2311_06087.nmb_benchmark_solvesControlProblem1`).

*(Numerical bifurcation diagrams obtained via floating-point continuation in Section VII are
outside the scope of deductive proof, while the underlying return-map equations and fixed-point
formulas are formalized in full.)*

## Section-to-Module Mapping

| Source section (`ecc24.tex`, `arXiv:2311.06087v1`) | Lean module(s) | Main declarations |
|:--- |:--- |:--- |
| Section II (Neuromuscular Blockade, Eqs. (1)–(2)) | `Plant.lean`, `Design.lean` | `Papers.arxiv_2311_06087.pkTransferFun`, `Papers.arxiv_2311_06087.hillPD`, `Papers.arxiv_2311_06087.hillPDDeriv`, `Papers.arxiv_2311_06087.hillPDInv`, `Papers.arxiv_2311_06087.nmbMatrix` |
| Section III (Eqs. (3)–(6)) | `Plant.lean`, `ImpulsiveDynamics.lean` | `Papers.arxiv_2311_06087.cascadeMatrix`, `Papers.arxiv_2311_06087.cascadeInput`, `Papers.arxiv_2311_06087.cascadeOutput`, `Papers.arxiv_2311_06087.IsAdmissibleModulation`, `Papers.arxiv_2311_06087.impulsiveState`, `Papers.arxiv_2311_06087.IsImpulsiveSolution` |
| Section IV (Impulsive Control Problem, Control Problems 1–2, Eqs. (8)–(13)) | `ImpulsiveDynamics.lean`, `OneCycle.lean`, `Feasibility.lean` | `Papers.arxiv_2311_06087.not_exists_const_impulsiveState`, `Papers.arxiv_2311_06087.returnMap`, `Papers.arxiv_2311_06087.oneCycleFixedPoint`, `Papers.arxiv_2311_06087.oneCyclePostJump`, `Papers.arxiv_2311_06087.returnJacobian`, `Papers.arxiv_2311_06087.hasFDerivAt_returnMap`, `Papers.arxiv_2311_06087.SolvesControlProblem1`, `Papers.arxiv_2311_06087.SolvesControlProblem2` |
| Section V.A (Lemma 1, Corollary 1, Eqs. (14)–(16)) | `TransientBounds.lean`, `Feasibility.lean` | `Papers.arxiv_2311_06087.limsup_impulsiveLinearOutput_le`, `Papers.arxiv_2311_06087.liminf_impulsiveLinearOutput_ge`, `Papers.arxiv_2311_06087.oneCycle_necess_bounds`, `Papers.arxiv_2311_06087.oneCycle_necess_lam_max` |
| Section V.B (Corollary 2, Lemma 2, Eqs. (17)–(20)) | `Feasibility.lean` | `Papers.arxiv_2311_06087.exists_oneCycle_inOutputCorridor_of_exp_lt`, `Papers.arxiv_2311_06087.xiProfile_pos`, `Papers.arxiv_2311_06087.oneCycleWienerOutput_mem_Icc_iff`, `Papers.arxiv_2311_06087.exists_oneCycle_inOutputCorridor_iff`, `Papers.arxiv_2311_06087.isLeast_oneCycle_inOutputCorridor_dose` |
| Section VI–VII (Design & Bifurcation Analysis, Eqs. (21)–(24)) | `Design.lean` | `Papers.arxiv_2311_06087.designPhi`, `Papers.arxiv_2311_06087.designF`, `Papers.arxiv_2311_06087.solvesControlProblem1_synthesized`, `Papers.arxiv_2311_06087.nmb_fixedPoint_zero_bounds`, `Papers.arxiv_2311_06087.isSchurStable_nmb_returnJacobian`, `Papers.arxiv_2311_06087.nmb_benchmark_solvesControlProblem1` |

## Formalization Notes

1. **Section IV, lines 187–193, Equation (11) (`ecc24.tex`, `arXiv:2311.06087v1`)**:
   - **Note**: Rewriting the pre-jump 1-cycle fixed-point relation
     $X = \mathrm{e}^{T A}(X + \lambda B)$ (Eq. (10)) gives
     $(I - \mathrm{e}^{T A}) X = \lambda \mathrm{e}^{T A} B$, so for invertible $I - \mathrm{e}^{T A}$
     the unique pre-jump state $X = x(t_n^-)$ is
     $$X = \lambda (I - \mathrm{e}^{T A})^{-1} \mathrm{e}^{T A} B.$$
     Equation (11) displays $X = \lambda (I - \mathrm{e}^{T A})^{-1} B$, omitting
     the factor $\mathrm{e}^{T A}$; that expression equals the post-jump state
     $X + \lambda B = x(t_n^+)$ rather than the pre-jump fixed point $X$. Because $C B = 0$, both
     vectors share the same output $C X = C(X + \lambda B)$, and substituting
     $X + \lambda B = \lambda (I - \mathrm{e}^{T A})^{-1} B$ into Eq. (9) leaves the
     1-cycle output profile formula $\xi_T(\tau) = C \mathrm{e}^{\tau A}(I - \mathrm{e}^{T A})^{-1} B$
     in Eq. (18) and the numerical fixed point in Eq. (22) unaffected.
   - **Formalized counterexample & amended formula (`Papers.arxiv_2311_06087.OneCycle`)**:
     - `Papers.arxiv_2311_06087.oneCyclePostJump` defines the post-jump vector
       $\lambda (I - \mathrm{e}^{T A})^{-1} B$, while `Papers.arxiv_2311_06087.oneCycleFixedPoint` defines the
       repaired pre-jump fixed point $\lambda (I - \mathrm{e}^{T A})^{-1} \mathrm{e}^{T A} B$.
     - `Papers.arxiv_2311_06087.oneCyclePostJump_sub_exp_mulVec` computes the exact nonzero residual
       $X_{\mathrm{post}} - \mathrm{e}^{T A}(X_{\mathrm{post}} + \lambda B) =
       \lambda (I - \mathrm{e}^{T A}) B$, and
       `Papers.arxiv_2311_06087.oneCyclePostJump_ne_exp_mulVec_cascade` proves that for every three-compartment
       cascaded plant (`Papers.arxiv_2311_06087.cascadeMatrix` with $a_1, a_2, a_3 > 0$, $T > 0$, and
       $\lambda \ne 0$), $\lambda (I - \mathrm{e}^{T A})^{-1} B$ fails to satisfy
       $X = \mathrm{e}^{T A}(X + \lambda B)$.
     - `Papers.arxiv_2311_06087.eq_oneCycleFixedPoint_iff` and `Papers.arxiv_2311_06087.existsUnique_fixedPoint_oneCycle`
       establish that `Papers.arxiv_2311_06087.oneCycleFixedPoint` is the unique solution of the pre-jump
       fixed-point equation, and `Papers.arxiv_2311_06087.dotProduct_oneCycleFixedPoint_eq_oneCyclePostJump`
       verifies that $C X = C X_{\mathrm{post}}$ whenever $C B = 0$.

## Source & Attribution

- **Title**: *Impulsive feedback control for dosing applications*
- **Author(s)**: Alexander Medvedev, Anton Proskurnikov, Zhanybai T. Zhusubaliyev
- **Copyright**: Copyright © 2023 Alexander Medvedev, Anton Proskurnikov, Zhanybai T. Zhusubaliyev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.06087 (`arXiv:2311.06087`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
