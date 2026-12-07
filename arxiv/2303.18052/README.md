# Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Samir Adly and Ba Khiet Le**, *Sliding Mode Observer for Set-valued Lur'e
Systems and Chattering Removing* (`arXiv:2303.18052v2`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s or custom axioms.

## Source & Attribution

- **Title**: *Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing*
- **Authors / Creators**: Samir Adly (Laboratoire XLIM, Université de Limoges) and Ba Khiet Le
  (Optimization Research Group, Ton Duc Thang University)
- **Source Preprint**: `arXiv:2303.18052v2` (submitted 2023-03-30, revised 2023-06-11),
  https://arxiv.org/abs/2303.18052 (`math.OC`)
- **Copyright**: Copyright © 2023 Samir Adly, Ba Khiet Le (retained under the source license)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: https://creativecommons.org/licenses/by/4.0/ ;
  full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: Pursuant to Section 5 of the `CC BY 4.0` legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work and this adaptation are
  provided "as-is" and "as-available", without warranties or representations of any kind, express,
  implied, statutory, or otherwise.
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2303_18052/` and this
  companion `README.md` (`## Formalization Notes`)
  constitute an AI-generated formal mathematical adaptation of `arXiv:2303.18052v2`, translating the
  preprint's definitions, assumptions, lemmas, remarks, theorems, and examples into machine-checked
  Lean 4 proofs and documenting statement clarifications and repairs under `## Formalization Notes`.
- **Non-Endorsement**: Neither Samir Adly, Ba Khiet Le, nor any licensor endorses this formalization
  or any use made of it.

## Mathematical Scope

Every mathematical definition, standing assumption, lemma, remark claim, theorem, continuous
guiding-function approximation, and analytical benchmark claim in `arXiv:2303.18052v2` (Sections
1–6) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on
Euclidean spaces `EuclideanSpace ℝ (Fin n)` and Bochner-integral differential inclusions, with all
paper-specific declarations placed in `namespace Papers.arxiv_2303_18052`:

- **Included**:
  - The isotropic unit-ball radial set-valued signum $\mathrm{Sign} : E \rightrightarrows E$
    (Section 2 & Figure 1 / `sign.tex`), its norm-subdifferential identity and maximal monotonicity,
    finite-time square-root Lyapunov settling with exact first hitting times, and global Filippov
    existence under affine linear growth (`PaperLib.Analysis.ODE.UnitBallSignum`).
  - The perturbed set-valued Lur'e plant (Eq. (4), Section 1), Lemma 1 (Eq. (5), Section 2),
    Assumptions 1–4 and Assumption 4' (Eqs. (6)–(8), Section 3), Remark 1, Lemma 2 (both
    boundedness and state-Lipschitz continuity of $h(x, u)$), the full-order sliding mode observer
    (Eq. (9)), Theorem 3 (local/global Filippov existence, finite-time plant blow-up analysis, and
    uniqueness of observer Eq. (9) and plant Eq. (4) trajectories), Theorem 4 (Eqs. (10)–(14),
    exponential convergence of the full-order observer), Remark 2, the constant-gain sliding mode
    observer (Eq. (15)), Theorem 5 (Eqs. (16)–(17), exponential state decay under Assumption 4'
    with $\gamma' = L_1$ and explicit finite-time output-error vanishing), and Remark 3(i)–(ii)
    (gain bounds and monotone-operator extensions).
  - Block-partitioned Lur'e systems on `Fin (q + d)`, Assumption 4'' (Eqs. (18)–(20), Section 4),
    coordinate transformation from Eq. (21) to uncertainty-free $z$-dynamics (Eq. (22)), the
    reduced-order observer (Eq. (23)), growth-free local and global reduced-order observer
    existence, Theorem 6 (Eq. (24), quantitative exponential decay and asymptotic convergence), and
    Remark 4(i)–(ii) establishing both the general implication from Assumption 4 to Assumption 4''
    with $Q = P_{22}$ and a strict feasibility separation witness where full-order Assumption 4 is
    infeasible.
  - Classical rational and square-root sigmoids, their strict sub-unit bounds and nonzero
    steady-state equilibrium under constant disturbance, the time-dependent guiding-function
    approximation $\mathrm{Sign}_\delta(t, x)$ (Eq. (25), Section 5), its agreement with
    $\mathrm{Sign}(x)$ for $\|x\| \ge \delta(t) > 0$, joint continuity, Fréchet differentiability
    at $x = 0$, boundary-sphere corner analysis at $\|x\| = \delta(t)$, and complete analytical
    proofs for all three Section 6 benchmarks (Example 1 in 1D and 3D, Example 2, and Example 3
    including Eq. (26)).
- **Expository & graphical context**:
  - Section 1 Eqs. (1)–(3) (`Adly_Le_R1.tex`, lines 259–299) summarize background results from Le
    (2022) `[L3]`.
  - Figure 1 (`sign.tex`) depicts the scalar set-valued signum (`ODE.setValuedSgn`), and
    Figures 2–9 illustrate numerical simulation trajectories for the guiding-function approximation
    and Examples 1–3 whose governing dynamics and convergence properties are proved analytically
    in Sections 5–6.

## Module Architecture & Source Mapping

| Module | Source Coverage (`arXiv:2303.18052v2`) | Key Lean Declarations |
| :--- | :--- | :--- |
| `PaperLib.Analysis.ODE.UnitBallSignum` | Section 2 (`Sign` & Figure 1 / `sign.tex`), square-root settling, linear-growth Filippov inclusions | `ODE.unitBallSgn`, `ODE.isMaximalMonotone_unitBallSgn`, `ODE.exists_hitting_time_eq_zero_of_ae_deriv_le_neg_mul_sqrt`, `ODE.exists_isNonautDiffInclusionSolFrom_of_linear_growth` |
| `Papers.arxiv_2303_18052.Preliminaries` | Section 1 Eq. (4); Section 2 $P > 0$ & Lemma 1 (Eq. (5)); Section 3 Assumptions 1–4, 4' (Eqs. (6)–(8)) & Remark 1 | `Papers.arxiv_2303_18052.euclideanCLM`, `Papers.arxiv_2303_18052.posDef_iff_isSymm_and_exists_pos_inner_ge`, `Papers.arxiv_2303_18052.transpose_mul_inv_mul_transpose_mul_euclideanCLM_eq`, `Papers.arxiv_2303_18052.IsLurePlantSolFrom`, `Papers.arxiv_2303_18052.IsLureFeedbackAssump1`, `Papers.arxiv_2303_18052.IsLureLipschitzAssump2`, `Papers.arxiv_2303_18052.IsLureUncertaintyAssump3`, `Papers.arxiv_2303_18052.IsLureObserverLMIAssump4` |
| `Papers.arxiv_2303_18052.FullOrderExistence` | Section 3 Eq. (9), Theorem 3(i) (global affine-growth / local growth-free Filippov existence & cubic blow-up) | `Papers.arxiv_2303_18052.lureFullObserverField`, `Papers.arxiv_2303_18052.IsLureFullObserverSolFrom`, `Papers.arxiv_2303_18052.exists_isLurePlantSolFrom`, `Papers.arxiv_2303_18052.exists_isLureFullObserverSolFrom`, `Papers.arxiv_2303_18052.exists_local_isLurePlantSolOn`, `Papers.arxiv_2303_18052.exists_local_isLureFullObserverSolOn`, `Papers.arxiv_2303_18052.not_exists_isLurePlantSolFrom_cubic_feedback` |
| `Papers.arxiv_2303_18052.FullOrderObserver` | Section 3 Lemma 2 (Lipschitz part), Theorem 3(i)–(iii) (growth-free observer existence & uniqueness), Theorem 4 (Eqs. (10)–(14)), Remark 3(ii) | `Papers.arxiv_2303_18052.observerGain_lipschitz_of_hasFullRowRank`, `Papers.arxiv_2303_18052.exists_isLureFullObserverSolFrom_of_plantSol`, `Papers.arxiv_2303_18052.fullOrderObserver_unique`, `Papers.arxiv_2303_18052.lurePlant_unique`, `Papers.arxiv_2303_18052.fullOrderObserver_exp_bound`, `Papers.arxiv_2303_18052.fullOrderObserver_exp_converges`, `Papers.arxiv_2303_18052.exists_fullOrderObserver_witness_fin_two` |
| `Papers.arxiv_2303_18052.ConstantGainObserver` | Section 3 Lemma 2 (boundedness part), Remark 2(ii), Eq. (15), Theorem 5 (Eqs. (16)–(17)), Remark 3(i)–(ii) | `Papers.arxiv_2303_18052.observerGain_norm_le_of_hasFullRowRank`, `Papers.arxiv_2303_18052.IsLureConstGainObserverSolFrom`, `Papers.arxiv_2303_18052.not_converges_printedPlusBetaObserver`, `Papers.arxiv_2303_18052.constGainObserver_exp_converges`, `Papers.arxiv_2303_18052.constGainObserver_output_error_finite_time_bound`, `Papers.arxiv_2303_18052.constGainObserver_output_error_finite_time` |
| `Papers.arxiv_2303_18052.BlockMatrices` | Section 4 block matrices and Euclidean block splitting on `Fin (q + d)` | `Papers.arxiv_2303_18052.block2x2Fin`, `Papers.arxiv_2303_18052.blockRowsFin`, `Papers.arxiv_2303_18052.blockColsFin`, `Papers.arxiv_2303_18052.finAddVec`, `Papers.arxiv_2303_18052.finAddFst`, `Papers.arxiv_2303_18052.finAddSnd` |
| `Papers.arxiv_2303_18052.ReducedOrderObserver` | Section 4 Assumption 4'' (Eqs. (18)–(20)), Eqs. (21)–(24), Theorem 6, Remark 4(i)–(ii) | `Papers.arxiv_2303_18052.IsLureReducedObserverAssump4Prime`, `Papers.arxiv_2303_18052.isLureReducedObserverSolFrom_transformed`, `Papers.arxiv_2303_18052.reducedOrderObserver_exp_bound`, `Papers.arxiv_2303_18052.reducedOrderObserver_tendsto_zero`, `Papers.arxiv_2303_18052.exists_reducedObserverAssump4Prime_strict_witness` |
| `Papers.arxiv_2303_18052.ReducedOrderAnalysis` | Section 4 Eq. (23), Theorem 6 (growth-free existence), Remark 4(ii) (Assumption 4 $\implies$ Assumption 4'' with $Q = P_{22}$) | `Papers.arxiv_2303_18052.IsLureObserverLMIAssump4With.to_reducedObserverAssump4Prime`, `Papers.arxiv_2303_18052.IsLureObserverLMIAssump4.to_reducedObserverAssump4Prime`, `Papers.arxiv_2303_18052.exists_local_isLureReducedObserverSolOn`, `Papers.arxiv_2303_18052.exists_isLureReducedObserverSolFrom_of_plantSol` |
| `Papers.arxiv_2303_18052.ChatteringApprox` | Section 5 sigmoids & Eq. (25); Section 6 Example 1 (1D and 3D) | `Papers.arxiv_2303_18052.rationalSigmoid`, `Papers.arxiv_2303_18052.sqrtSigmoid`, `Papers.arxiv_2303_18052.guidingSgn`, `Papers.arxiv_2303_18052.expGuidingFun`, `Papers.arxiv_2303_18052.continuousOn_guidingSgn`, `Papers.arxiv_2303_18052.hasFDerivAt_guidingSgn_zero`, `Papers.arxiv_2303_18052.not_differentiableAt_guidingSgn_real_delta`, `Papers.arxiv_2303_18052.exists_example1_exact_sliding_sol`, `Papers.arxiv_2303_18052.exists_example1_guidingSgn_ode_sol`, `Papers.arxiv_2303_18052.tendsto_zero_example1_dim3_guidingSgn_ode` |
| `Papers.arxiv_2303_18052.LureExample` | Section 6 Example 2 and Example 3 (Eq. (26)) | `Papers.arxiv_2303_18052.example2Feedback`, `Papers.arxiv_2303_18052.isMaximalMonotone_example2Feedback`, `Papers.arxiv_2303_18052.isLureObserverLMIAssump4_example2`, `Papers.arxiv_2303_18052.exists_unique_example2_plant_and_observers_exp_converge`, `Papers.arxiv_2303_18052.not_exists_lmiAssump4_example3`, `Papers.arxiv_2303_18052.isLureObserverLMIAssump4With_example3`, `Papers.arxiv_2303_18052.exists_example3_plant_and_observer_exp_converges`, `Papers.arxiv_2303_18052.isLureReducedObserverAssump4Prime_example3` |

## Formalization Notes

Two local statement discrepancies in `arXiv:2303.18052v2` (`Adly_Le_R1.tex`) were identified and resolved with machine-checked counterexamples and sharp repaired theorems (no downstream results are omitted):

1. **Global forward plant existence without a growth condition** (Section 3, Theorem 3(i), `Adly_Le_R1.tex:421-430`, `arXiv:2303.18052v2`):
   Theorem 3(i) asserts that Assumptions 1–4 yield solutions for both the plant Eq. (4) and the full-order observer Eq. (9). Pointwise boundedness of $\mathcal{F}(z)$ guarantees local forward Filippov solutions (`Papers.arxiv_2303_18052.exists_local_isLurePlantSolOn`, `Papers.arxiv_2303_18052.exists_local_isLureFullObserverSolOn`), whereas global forward existence on $[t_0, \infty)$ for the plant requires an affine linear growth or uniform boundedness condition on $\mathcal{F}$ (or a passivity matrix $Q > 0$ with $B^{\mathrm{T}} Q = C$), since Assumption 4 stabilizes $A - L F$ and $C - K F$ rather than the open-loop plant. Under Assumptions 1–4 alone, `Papers.arxiv_2303_18052.not_exists_isLurePlantSolFrom_cubic_feedback` exhibits a `Fin 1` maximally monotone operator $\mathcal{F}(z) = \{z^3 - 1\}$ with smooth $f_1, f_2, h$ and constant $\theta, u$ whose plant trajectory $\dot{x} = x^3 + 1$ from $x(0) = 1$ escapes before $t = 1$. The sharp repaired global existence results are `Papers.arxiv_2303_18052.exists_isLurePlantSolFrom`, `Papers.arxiv_2303_18052.exists_isLurePlantSolFrom_of_bdd`, `Papers.arxiv_2303_18052.exists_isLureFullObserverSolFrom`, and the growth-free observer existence theorem `Papers.arxiv_2303_18052.exists_isLureFullObserverSolFrom_of_plantSol` given any global plant trajectory.

2. **Sign of the discontinuous injection term in Eq. (15)** (Section 3, Theorem 5, Eq. (15), `Adly_Le_R1.tex:555-567`, `arXiv:2303.18052v2`):
   Eq. (15) (line 559) prints $+\beta P^{-1} F^{\mathrm{T}} \mathrm{Sign}(e_y)$ (and $\tilde{x}$ for $\dot{\tilde{x}}$ on the left-hand side), whereas the proof (lines 572 and 585) uses the dissipative sign $-\beta P^{-1} F^{\mathrm{T}} \mathrm{Sign}(e_y)$ consistent with Eq. (9) (line 406). On a scalar system satisfying every hypothesis of Theorem 5 (`Papers.arxiv_2303_18052.not_converges_printedPlusBetaObserver`), a trajectory of the printed $+\beta$ inclusion (`Papers.arxiv_2303_18052.IsLurePrintedPlusBetaObserverSolFrom`) maintains $\|e_y(t)\| \ge 1$ for all $t \ge 0$. The repaired statements `Papers.arxiv_2303_18052.constGainObserver_exp_bound`, `Papers.arxiv_2303_18052.constGainObserver_exp_converges`, `Papers.arxiv_2303_18052.constGainObserver_output_error_finite_time_bound`, and `Papers.arxiv_2303_18052.constGainObserver_output_error_finite_time` use `Papers.arxiv_2303_18052.lureConstGainObserverField` with $-\beta P^{-1} F^{\mathrm{T}} \mathrm{Sign}(e_y)$.

## Typographical & Formalization Conventions

In addition to the two items in `## Formalization Notes`, the Lean signatures make the following standard typographical and domain conventions of `arXiv:2303.18052v2` (`Adly_Le_R1.tex`) explicit:

- **Symmetry of $P > 0$**: Section 2 (lines 322–325) defines $P > 0$ via $\langle P x, x \rangle \ge
  a \|x\|^2$, while Lemma 1 (line 367) and the Lyapunov/eigenvalue arguments in Section 3 use real
  symmetric positive-definite matrices (`Matrix.PosDef`, characterized in
  `Papers.arxiv_2303_18052.posDef_iff_isSymm_and_exists_pos_inner_ge`).
- **Minor index, transpose, and proof-constant typos**: Assumption 1 (line 377) writes
  $\mathcal{F} : \mathbb{R}^n \rightrightarrows \mathbb{R}^n$ for the feedback dimension
  $\mathbb{R}^m \rightrightarrows \mathbb{R}^m$ of Eq. (4) (line 312); Remark 1 (line 393) writes
  $\in$ for subspace inclusion $\subseteq$; Lemma 2 (line 401) and Remark 4(i) (line 769) omit the
  transpose on $h$ in $(F P^{-1} F^{\mathrm{T}})^{-1} F f_2 = h^{\mathrm{T}}$ and
  $P f_2 = F^{\mathrm{T}} h^{\mathrm{T}}$; Theorem 3's proof omits $-L F \tilde{e}$ on line 435,
  prints $f_1(x_2, u)\theta(t)$ for $f_2(x_2, u)\theta(t)$ on line 461, and omits $\|P\|$, $\beta$,
  and $\|Q\|$ factors in the intermediate Gronwall constants $\rho_1, \rho_2$ (lines 443, 452, 474);
  Theorem 5 (lines 567, 587) writes $\mathrm{im}(P^{-1} F)$ for $\mathrm{im}(P^{-1} F^{\mathrm{T}})$;
  Section 4 (line 664) writes $F_q \in R^{q \times q}$ for $\mathbb{R}^{q \times q}$; and
  Section 5 (line 786) writes $\delta > 0$ for the sigmoid smoothing constant $\varepsilon > 0$.
- **Initial-time threshold guard in Theorem 5**: When the initial estimation error already satisfies
  the smallness bound at $t_0$, the logarithm formula for $t_1$ on line 608 can lie below $t_0$;
  `Papers.arxiv_2303_18052.constGainObserver_output_error_finite_time_bound` sets
  $t_1 = t_0 + \max(0, \dots)$ so $t_1 \ge t_0$ holds unconditionally.
- **Boundary-sphere regularity of $\mathrm{Sign}_\delta(t, x)$ in Section 5**: Section 5, Eq. (25)
  (line 807) accurately states that $\mathrm{Sign}_\delta(t, x)$ is jointly continuous in $(t, x)$
  (`Papers.arxiv_2303_18052.continuousOn_guidingSgn`), while lines 314 and 795 informally describe
  it as a "smooth approximation"/"smooth approximate". In fact $\mathrm{Sign}_\delta$ is Fréchet
  differentiable at $x = 0$ (`Papers.arxiv_2303_18052.hasFDerivAt_guidingSgn_zero`) and away from
  the guiding sphere (`Papers.arxiv_2303_18052.differentiableAt_guidingSgn_of_lt`,
  `Papers.arxiv_2303_18052.differentiableAt_guidingSgn_of_gt`), with a radial derivative jump from
  $(\delta(t)(1 + M\delta(t))^N)^{-1} > 0$ to $0$ on $\|x\| = \delta(t) > 0$
  (`Papers.arxiv_2303_18052.not_differentiableAt_guidingSgn_real_delta`); joint continuity
  suffices for global classical $C^1$ ODE trajectories
  (`Papers.arxiv_2303_18052.exists_hasDerivAt_and_tendsto_zero_of_scalar_guidingSgn_ode`).
