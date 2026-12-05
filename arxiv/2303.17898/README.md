# Formalization of `arXiv:2303.17898v1`

## Formalization Notes

All notes below refer strictly to the compiled text of François Rottenberg, *Information-Theoretic Study of Time-Domain Energy-Saving Techniques in Radio Access*, `arXiv:2303.17898v1` (`main.tex` `\input` graph stopping at `\end{document}`).

### 1. Finite-Frame Peak-Constrained Greedy Clipping (`prop:optimal`)

- **Source location**: `Section/Opt_allocation.tex:295–297` (`prop:optimal`), calling Algorithm 1 (`alg:max_constraint`, lines `262–284`), and proof in `Section/Appendix.tex:295–297` (`Appendix:proof_prop_optimal`).
- **Note**: Proposition `prop:optimal` claims that under `(As1)`–`(As2)` and `(As5)`, Algorithm 1 (`alg:max_constraint`) solves the finite-$N$ peak-constrained problem `eq:basic_problem` by starting from the unconstrained minimizer of `lemma:no_max_problem` and iteratively clamping one slot at a time to $P_{\max}$ whenever the unconstrained slot power exceeds $P_{\max}$. Because the active objective $p_n \mapsto p_n^\alpha$ is strictly concave for $0 < \alpha < 1$, clamping a slot to $P_{\max}$ can lock the search into a suboptimal boundary configuration when an interior uniform allocation across more slots achieves lower total power.
- **Compiling counterexample (`prop_optimal_counterexample` in [ConstrainedOpt.lean](Papers/arxiv_2303_17898/ConstrainedOpt.lean))**:
  Take $N = 2$, $T = 1$, $P_0 = 0$, $P_{\mathrm{sleep}}(t) = 0$, $\gamma = 1$, $\sigma^2 = 1$, $\alpha = 1/2$, $P_{\max} = 6$, and $R = 3/2$. All hypotheses `(As1)`–`(As5)` hold (`0 < 2`, `0 < 1`, constant antitone $P_{\mathrm{sleep}} \le P_0$, $\alpha \in (0, 1]$, and $R = 3/2 \le \log_2(1 + 6) = R_{\max}$).
  - The unconstrained optimum of `lemma:no_max_problem` activates $N_{\mathrm{a}} = 1$ slot with power $p_0 = 2^{3} - 1 = 7 > 6 = P_{\max}$ (since $\frac{1}{2}\sqrt{7} < \sqrt{\sqrt{8}-1}$).
  - Algorithm 1 therefore clamps one slot to $P_{\max} = 6$ and allocates the residual rate $3 - \log_2 7 = \log_2(8/7)$ to the second slot with power $1/7 \le 6$, yielding consumed power $(\sqrt{6} + \sqrt{1/7})/2 \approx 1.4136$.
  - Meanwhile, the feasible interior uniform allocation $q = (\sqrt{8}-1, \sqrt{8}-1)$ satisfies $0 \le \sqrt{8}-1 \le 6$ and achieves strictly lower consumed power $\sqrt{\sqrt{8}-1} \approx 1.3522 < (\sqrt{6} + \sqrt{1/7})/2$.
- **Amended statement ([ConstrainedOpt.lean](Papers/arxiv_2303_17898/ConstrainedOpt.lean))**:
  - `two_level_of_peak_optimal` proves via bounded two-slot optimality (`twoSlotObj_box_min` in [LambertAndConvexity.lean](Papers/arxiv_2303_17898/LambertAndConvexity.lean)) that in any optimal allocation for `eq:basic_problem` with $\gamma > 0$, all strictly interior active slots ($0 < p_n < P_{\max}$) share a single common power level (and for $\alpha = 1$, all active slots share a single level).
  - `exists_two_level_optimal` (and `optConstrainedPower_eq_twoLevelGridAlloc` under `(As4)`) proves that a global minimum of `eq:basic_problem` under `(As1)`–`(As2)` and `(As5)` is always achieved by a two-level allocation with $n_{\max}$ slots at $P_{\max}$ and $n_{\mathrm{mid}}$ slots at the residual uniform power $p_{\mathrm{mid}}$ (`nMax + nMid ≤ N`), obtained by minimizing over the finite feasible grid $(n_{\max}, n_{\mathrm{mid}})$.
  - Note that the asymptotic single-user scaling theorem `theor:main_SU_result` does **not** rely on `prop:optimal` in our formalization (`SingleUserAsymptotics.lean`), as the linear-regime lower bound (`linear_lower_bound_of_feasible`) follows directly slot-by-slot from the convexity and optimality of `rateCostFn` at `tildeRate`.

### 2. Successive Sleep Mode Index Set (`section:successive_sleep`, `theor:successive_sleep_mode`)

- **Source location**: `Section/Reducing_P_sleep.tex:11` (definition of $\mathcal{S}_R$) and `Section/Reducing_P_sleep.tex:18–30` (`theor:successive_sleep_mode`).
- **Note**: `Section/Power_consumption_model.tex:193–200` and Table 2 define the $S + 1$ modes $s \in \{0, \dots, S\}$, where mode $0$ represents no sleep ($T_0 = 0$) and mode $S$ is the deepest sleep mode (e.g., $S = 4$, hibernating sleep in Table 2; and `Remark` on line `211` states that constant sleep `(As4)` corresponds to $S = 1$ with $P_{\mathrm{sleep}} = P_1$, $T_1 = 0$). However, `Section/Reducing_P_sleep.tex:11` defines $\mathcal{S}_R = \{s \mid s \in \{0, \dots, S-1\} \text{ and } N R / R_{\max} \le N_{\mathrm{a},s}^+\}$, omitting the deepest sleep mode $s = S$.
- **Compiling counterexamples ([SuccessiveSleep.lean](Papers/arxiv_2303_17898/SuccessiveSleep.lean))**:
  - `feasibleModesTrunc_excludes_constSleep`: when $S = 1$ (the `(As4)` specialization), the truncated index set $\{0, \dots, S-1\} = \{0\}$ excludes the sole sleep mode $s = 1$.
  - `feasibleModesTrunc_suboptimal_counterexample`: for $S = 2$ with $T_s = (0, 0, 1)$, $P_s = (2, 1, 0)$ (so $P_0 = 2$), $T = 1$, $\sigma^2 = 1$, $\gamma = 1$, $\alpha = 1/2$, $P_{\max} = 100$, and $R = 1$, all `(As1)`–`(As3)` and `(As5)` assumptions hold, yet for all sufficiently large $N$, every candidate in the truncated set `{0, 1}` exceeds the true optimal power `optSuccessiveSleepPower` by at least a strictly positive constant $c > 0$ independent of $N$ (because $R_{\mathrm{a}}(0) < R_{\mathrm{a}}(1) < R_{\mathrm{a}}(2)$ strictly).
- **Amended statement ([SuccessiveSleep.lean](Papers/arxiv_2303_17898/SuccessiveSleep.lean))**:
  - Defining `feasibleModes` over all `s : Fin (S + 1)` (i.e., $s \in \{0, \dots, S\}$) makes `0 ∈ feasibleModes` unconditionally under `(As5)` (`zero_mem_feasibleModes`) and restores the $O(1/N)$ asymptotic optimality guarantee in `theor_successive_sleep_mode` (both for fixed slot duration $T$ and for fixed frame duration $N T_N = T_{\mathrm{frame}}$ in `theor_successive_sleep_mode_fixedFrame` and `table2_fixedFrame_isBigO`).
  - We also note a minor boundary difference when $T_s / T \notin \mathbb{Z}$: exact entry into mode $s$, $T_s \le (N - N_{\mathrm{a}}) T$, requires $N_{\mathrm{a}} \le N - \lceil T_s / T \rceil$ (`modeSlotCapCeil`) rather than $N - \lfloor T_s / T \rfloor$ (`modeSlotCapFloor`), a difference of at most one slot (`modeSlotCapFloor_le_ceil_add_one`) that disappears at order $O(1/N)$ in the continuous-sleep-energy objective `piecewiseSleepEnergy`.

### 3. Minor Notation Note in Appendix Proof (`Section/Appendix.tex:328`)

- **Source location**: `Section/Appendix.tex:328` (`Appendix:proof_theorem_main_SU_result`, Case (iv)).
- **Note**: In the displayed formula at `Appendix.tex:328` for Case (iv) ($R \le R_{\max} \le R_{\mathrm{a}}$), the numerator writes $P_0 - P_{\mathrm{sleep}} + \gamma P_{\mathrm{a}}^{\alpha}$ in place of $P_0 - P_{\mathrm{sleep}} + \gamma P_{\max}^{\alpha}$ (equivalently $\tilde{P}^\alpha$, as $\tilde{P} = P_{\max}$ in Case (iv)). The theorem statement itself (`Section/Opt_allocation.tex:329`) correctly states $\tilde{P}^\alpha$, and our formalization proves the theorem as stated in `Section/Opt_allocation.tex` (`theor_main_SU_result` in [SingleUserAsymptotics.lean](Papers/arxiv_2303_17898/SingleUserAsymptotics.lean)).

## Source & Attribution

- **Title**: *Information-Theoretic Study of Time-Domain Energy-Saving Techniques in Radio Access*
- **Author(s)**: François Rottenberg
- **Copyright**: Copyright © 2023 François Rottenberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.17898 (`arXiv:2303.17898v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, assumptions `(As1)`–`(As6)`, lemmas, propositions, theorems, and corollaries of François Rottenberg's paper (`arXiv:2303.17898v1`, `Section/Introduction.tex`, `Section/Power_consumption_model.tex`, `Section/Opt_allocation.tex`, `Section/Reducing_P_sleep.tex`, `Section/TDMA.tex`, and `Section/Appendix.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved assumptions.

Two statement discrepancies identified during formalization (`prop:optimal` in `Section/Opt_allocation.tex` and the upper index of $\mathcal{S}_R$ in `Section/Reducing_P_sleep.tex`) are shown not to hold as stated via counterexample and replaced by repaired optimality theorems; see `## Formalization Notes`. Compiled numerical parameters from Tables 1 and 2 (`supplyEfficiency_table1_eq`, `table2Thresh`, `table2Power`, `table2_isSuccessiveSleep`, `table2_fixedFrame_isBigO`) are formalized directly; Python-generated simulation plots illustrating the analytical regimes are numerical evaluations rather than mathematical theorems.

The Lambert $W$ closed form (`eq:R_a_delta_0`) reuses `Real.lambertW` from `PaperLib.Analysis.SpecialFunctions.LambertW`, combined with Mathlib convexity, integration, and `Asymptotics.IsBigO` libraries. All declarations reside inside `namespace Papers.arxiv_2303_17898`.

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Root entry point | `Papers/arxiv_2303_17898.lean` | Re-exports all eight modules below |
| Sec. 1–2 (`idealConsPower`, `(As1)`–`(As4)`, `prop:concavity_E_sleep`, Tables 1–2) | [Model.lean](Papers/arxiv_2303_17898/Model.lean) | `slotRate`, `avgRate`, `idealConsPower_jensen_le`, `paPower_concaveOn`, `sleepEnergy_concaveOn`, `IsSuccessiveSleep`, `piecewiseSleepEnergy`, `sleepEnergy_piecewiseSleepPower_eq`, `avgConsPowerConstSleep`, `table2_isSuccessiveSleep` |
| Appendix A (`lemma:uniform_should_be`) & B (`lemma:convexity`) | [LambertAndConvexity.lean](Papers/arxiv_2303_17898/LambertAndConvexity.lean) | `twoSlotPartner`, `twoSlotObj`, `twoSlotObj_box_min`, `twoSlotObj_unconstrained_min`, `uniform_active_of_optimal`, `rateCostFn`, `strictConvexOn_expRateAux`, `rateCostFn_strictConvexOn`, `rateCostFn_convexOn` |
| Sec. 3 (`R_a`, `eq:R_a_delta_0`, scaling remarks, `\tilde{R}`, `\tilde{P}`) | [CharRate.lean](Papers/arxiv_2303_17898/CharRate.lean) | `dimlessRateCost`, `existsUnique_isMinOn_dimlessRateCost`, `charRate`, `charRate_isMinOn`, `rateCostFn_strictAntiOn_Ioc_charRate`, `rateCostFn_strictMonoOn_Ici_charRate`, `charRate_eq_lambertW`, `charRateAux_mono_delta`, `charRateAux_zero_strictAnti_alpha`, `maxSlotRate`, `charPower`, `tildeRate`, `tildePower` |
| Sec. 3.1–3.2 (`lemma:PA_var_problem`, `lemma:no_max_problem`) | [UnconstrainedOpt.lean](Papers/arxiv_2303_17898/UnconstrainedOpt.lean) | `IsRateFeasible`, `uniformActivePower`, `unconstrainedSlotCost`, `ceilfloor`, `ceilfloor_isMin_of_unimodal`, `unconstrainedOptSlots`, `lemma_no_max_problem_general`, `lemma_no_max_problem_constSleep`, `lemma_PA_var_problem` |
| Sec. 3.3–3.4 (`(As5)`, `theor:main_SU_result`, `corol:EE_SE_trade_off`, `corol:max_EE`) | [SingleUserAsymptotics.lean](Papers/arxiv_2303_17898/SingleUserAsymptotics.lean) | `IsConstrainedFeasible`, `optConstrainedPower`, `linear_lower_bound_of_feasible`, `exp_lower_bound_of_feasible`, `roundNat`, `linearFeasAlloc_feasible`, `linearRoundAlloc_power_isBigO`, `theor_main_SU_result`, `bandwidth`, `spectralEff`, `energyEff`, `asymptOptEE`, `corol_EE_SE_trade_off`, `corol_max_EE` |
| Sec. 3.3 (`alg:max_constraint`, `prop:optimal`) | [ConstrainedOpt.lean](Papers/arxiv_2303_17898/ConstrainedOpt.lean) | `twoLevelAlloc`, `algMaxLoop`, `algMaxAlloc`, `algMaxAlloc_isConstrainedFeasible`, `algMaxAlloc_optimal_of_unconstrained_le`, `prop_optimal_counterexample`, `two_level_of_peak_optimal`, `exists_two_level_optimal`, `optConstrainedPower_eq_twoLevelGridAlloc` |
| Sec. 4 (`section:successive_sleep`, `theor:successive_sleep_mode`) | [SuccessiveSleep.lean](Papers/arxiv_2303_17898/SuccessiveSleep.lean) | `modeSlotCapFloor`, `modeSlotCapCeil`, `feasibleModes`, `feasibleModesTrunc`, `modeAlloc`, `modeConsPower`, `bestModePower`, `optSuccessiveSleepPower`, `theor_successive_sleep_mode`, `theor_successive_sleep_mode_fixedFrame`, `table2_fixedFrame_isBigO`, `feasibleModesTrunc_excludes_constSleep`, `feasibleModesTrunc_suboptimal_counterexample` |
| Sec. 5 (`(As6)`, `theor:TDMA_not_binding`) | [TDMA.lean](Papers/arxiv_2303_17898/TDMA.lean) | `tdmaActiveSlots`, `tdmaConsPower`, `IsTdmaFeasible`, `IsTdmaFeasibleAssump`, `exists_isTdmaFeasible_iff_as6`, `optTdmaConsPower`, `tdmaConsPower_linear_lower_bound`, `tdmaConsPower_round_isBigO`, `optTdmaConsPower_linear_asymptotics`, `theor_TDMA_not_binding` |
