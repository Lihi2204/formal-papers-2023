# How to Train Your Neural Control Barrier Function: Learning Safety Filters for Complex Input-Constrained Systems

Lean 4 formalization of the mathematical definitions, dynamic programming principles, control barrier function (CBF) safety guarantees, and Hamilton–Jacobi viscosity PDE theory from:

> Oswin So, Zachary Serlin, Makai Mann, Jake Gonzales, Kwesi Rutledge, Nicholas Roy, and Chuchu Fan,
> *How to Train Your Neural Control Barrier Function: Learning Safety Filters for Complex Input-Constrained Systems*,
> `arXiv:2310.15478v1` (2023).

## Formalization Notes

1. **Discounted dynamic programming formula in Section III-C (Eq. (19))**:
   - **Location**: Section III-C, Eq. (19), which states
     $$V^{h,\pi}_\lambda(x_0) = \max\left\{ \sup_{0 \le s \le t} \tilde{h}(x_s, \lambda),\; \tilde{h}(x_t, \lambda) + e^{-\lambda t} V^{h,\pi}_\lambda(x_t) \right\},$$
     omitting the terminal discounted cost term $+ e^{-\lambda s} h(x_s)$ inside the first supremum.
   - **Counterexample (`Papers.arxiv_2310_15478.not_eq_pncbf_disc_loss` in `Papers/arxiv_2310_15478/DiscountedHJ.lean`)**: For the constant safe cost $h(x) \equiv -1$, discount rate $\lambda = 1$, and horizon $t = 0$, the discounted value function satisfies $V^{h,\pi}_\lambda(x_0) = -1$, whereas $\sup_{0 \le s \le 0} \tilde{h}(x_s, \lambda) = 0$, so the right-hand side of Eq. (19) evaluates to $\max\{0, -1\} = 0 \ne -1$.
   - **Amended statement (`Papers.arxiv_2310_15478.discountedPolicyValue_dynamicProgramming` in `Papers/arxiv_2310_15478/DiscountedHJ.lean`)**: Including $+ e^{-\lambda r} h(x_r)$ inside the finite-horizon supremum—matching the exact derivation in Appendix A, Eq. (A.8)—yields the valid dynamic programming identity
     $$V^{h,\pi}_\lambda(x_0) = \max\left\{ \sup_{0 \le r \le t} \left\{ \tilde{h}(x_r, \lambda) + e^{-\lambda r} h(x_r) \right\},\; \tilde{h}(x_t, \lambda) + e^{-\lambda t} V^{h,\pi}_\lambda(x_t) \right\}.$$

2. **Undiscounted training loss typography in Section III-A (Eq. (15))**:
   - **Location**: Section III-A, Eq. (15), which prints $\max_{t \le s \le T} h(x_T)$ and $V^{h,\pi}_\theta h(x_T)$ in the heuristic neural-network regression objective in place of $\max_{t \le s \le T} h(x_s)$ and $V^{h,\pi}_\theta(x_T)$. Because Eq. (15) is an informal training loss rather than a theorem, the formalization models the underlying exact dynamic programming identity (`Papers.arxiv_2310_15478.policyValue_dynamicProgramming`, Eq. (14)).

## Source & Attribution

- **Title**: *How to Train Your Neural Control Barrier Function: Learning Safety Filters for Complex Input-Constrained Systems*
- **Author(s)**: Oswin So, Zachary Serlin, Makai Mann, Jake Gonzales, Kwesi Rutledge, Nicholas Roy, Chuchu Fan
- **Copyright**: Copyright © 2023 Oswin So, Zachary Serlin, Makai Mann, Jake Gonzales, Kwesi Rutledge, Nicholas Roy, Chuchu Fan; Copyright © 2023 Massachusetts Institute of Technology (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.15478 (`arXiv:2310.15478v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All definitions, propositions, theorems, and corollaries in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Control-affine safety filters, CBF-QP selection, and Section II counterexamples** (`Basic.lean`): closed-loop control-affine flows (`closedLoopField`, `IsClosedLoopFlow`), safe controller synthesis (`IsSafePolicy`), zeroing CBF certification (`isSafePolicy_of_zcb`), existence/uniqueness/minimal invasiveness of the minimum-norm CBF-QP safety filter (`cbfQpFilter`, `cbfQpFilter_eq_nominal_of_mem`), the double-integrator HOCBF validity characterization (`doubleIntegrator_hocbf_valid_iff`), and shifted exponential CLF safe-set emptiness (`shifted_eclf_empty_safeSet`).
- **Policy value functions as CBFs and policy distillation** (`PolicyValueCBF.lean`): the avoid set `avoidSetOfCost` (Eq. (10)), undiscounted maximum-over-time policy value function `policyValue` (Eq. (11)), lower bound `self_le_policyValue` (Eq. (13a)), monotonicity along trajectories (`policyValue_antitone_along_flow`), dynamic programming identity `policyValue_dynamicProgramming` (Eq. (14)), directional derivative nonpositivity `fderiv_policyValue_closedLoop_nonpos` (Eq. (13b)), **Theorem 1** (`policyValue_isZeroingControlBarrier`), and **Theorem 2** (`pncbf_fwdinvariance`, including maximality among `π`-forward-invariant safe sets).
- **Discounted policy value function, Bellman contraction, and Hamilton–Jacobi viscosity PDE** (`DiscountedHJ.lean`): the discounted running integral and value function `discountedPolicyValue` (Eqs. (16)–(17)), undiscounted specialization `discountedPolicyValue_zero`, discounted dynamic programming principle `discountedPolicyValue_dynamicProgramming` (Eq. (A.8)), disproof of the unadjusted loss formula (`not_eq_pncbf_disc_loss`, see `## Formalization Notes`), strict contraction estimate `abs_discountedBellmanOp_sub_le` for the discounted Bellman operator, **Theorem 3** (`discountedPolicyValue_viscosity_solution`, viscosity supersolution and subsolution properties for Eq. (A.9)), and its undiscounted corollary `policyValue_viscosity_solution` (Eq. (12)).
- **End-to-end non-vacuity witness** (`Witnesses.lean`): concrete two-dimensional actuated system on `EuclideanSpace ℝ (Fin 2)` with unit-ball actuator limits jointly instantiating `IsClosedLoopFlow`, `IsTrajCostBounded`, Theorem 1, Theorem 2, and Theorem 3 (`witnessPlanarPncbf`).
- **Empirical experiments**: Sections IV and V report numerical simulation experiments (double integrator, Segway, F-16, two-agent quadcopter) and hardware robotics experiments (custom quadrotors and quadruped obstacle avoidance) that evaluate learned neural controllers empirically and contain no mathematical theorem statements.

## Module Map

| File | Key Declarations | Paper Correspondence |
|:--- |:--- |:--- |
| `Papers/arxiv_2310_15478.lean` | Root public export module | Full paper entry point |
| `Papers/arxiv_2310_15478/Basic.lean` | `closedLoopField`, `IsClosedLoopFlow`, `IsSafePolicy`, `cbfQpFilter`, `doubleIntegrator_hocbf_valid_iff`, `shifted_eclf_empty_safeSet` | Section II (Eq. (1), Problem 1, Problem 2, Eqs. (4a)–(4b), Eq. (5), HOCBF and eCLF examples) |
| `Papers/arxiv_2310_15478/PolicyValueCBF.lean` | `avoidSetOfCost`, `policyValue`, `policyValue_dynamicProgramming`, `policyValue_isZeroingControlBarrier`, `pncbf_fwdinvariance` | Sections III-A & III-B (Eqs. (10)–(11), Eqs. (13a)–(13b), Eq. (14), Theorem 1, Theorem 2) |
| `Papers/arxiv_2310_15478/DiscountedHJ.lean` | `discountedPolicyValue`, `discountedPolicyValue_dynamicProgramming`, `not_eq_pncbf_disc_loss`, `abs_discountedBellmanOp_sub_le`, `discountedPolicyValue_viscosity_solution`, `policyValue_viscosity_solution` | Section III-C & Appendix A (Eqs. (16)–(19), Eq. (A.8), Theorem 3, Eq. (A.9)) |
| `Papers/arxiv_2310_15478/Witnesses.lean` | `witnessPlanarPncbf` | Joint two-dimensional actuated non-vacuity witness |
