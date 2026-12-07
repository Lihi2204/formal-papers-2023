# Notification Timing for On-Demand Personnel Scheduling (`arXiv:2312.06139`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, optimization models, algorithms, structural
propositions, lemmas, corollaries, and theorems in **Notification Timing for On-Demand Personnel
Scheduling** by Prakash Gawas, Antoine Legrain, and Louis-Martin Rousseau (`arXiv:2312.06139`,
2023; revised 2025-04-08).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source of
Prakash Gawas, Antoine Legrain, and Louis-Martin Rousseau, *Notification Timing for On-Demand
Personnel Scheduling* (`arXiv:2312.06139v3`, 2023; revised 2025-04-08), together with the
corresponding counterexamples and amended formulations proved under standard Lean axioms in
`Papers.arxiv_2312_06139`.

### 1. Potential-Bump Count of Schedule $S_2^*$ in Example 1 / Figure 1(c)

- **Source location**: `pdes.tex`, Section 2.5, lines 160–162 and Figure 1(c) (lines 167 and
  242–276).
- **Source statement**: For the 6-employee instance $M = 6$, $H = 10$, and
  $\mathbf{r} = [4, 1, 5, 3, 2, 5]$, Figure 1(c) and the accompanying text state that the schedule
  $S_2^* = [0, 3, 3, 5, 5, 5]$ (notifying $E_5$ one unit earlier than in the canonical no-bump
  schedule $[0, 3, 3, 5, 6, 6]$) incurs $B(S_2^*) = 1$ potential bump and belongs to the optimal
  schedule set $\mathscr{O}_{\mathrm{NTP}}(I)$.
- **Discrepancy & counterexample**: Under $S_2^* = [0, 3, 3, 5, 5, 5]$, the employee response times
  are $\mathbf{e} = [4, 4, 8, 8, 7, 10]$. Both senior employees $E_3$ ($e_3 = 8$) and $E_4$
  ($e_4 = 8$) respond strictly after $E_5$ ($e_5 = 7$), so $B(S_2^*) = 2$, whereas Figure 1(b)'s
  schedule $S_1^* = [0, 2, 2, 4, 5, 5]$ achieves the minimum feasible value $B(S_1^*) = 1$.
  Moreover, in every optimal schedule for this instance, the unique potential bump is $E_1$
  potentially bumping $E_2$, and no employee potentially bumps $E_5$.
- **Lean declarations** (`Papers/arxiv_2312_06139/NoBumpMakespan.lean`):
  `totalPotentialBumps_example1ScheduleC`, `not_isOptimalPotentialSchedule_example1ScheduleC`,
  `figure1c_discrepancy`, `potentialBumpSet_of_isOptimal_example1`,
  `four_notMem_potentialBumpSet_of_isOptimal_example1`.

### 2. Binary Input-Size Blowup in the Explicit Per-Employee Subset-Sum Reduction

- **Source location**: `pdes.tex`, Section 2.6 (lines 286–340) and Section 2.8, Theorem 2.3 (lines
  594–597); `appendix.tex`, Proof of Theorem 3 (lines 346–352).
- **Source statement**: Section 2.6 specifies an $\mathrm{NTP}$ decision instance via an explicit
  per-employee delay vector $\mathbf{r} = [r_1, \dots, r_M]$ with $r_i \in \mathbb{Z}^+$, maps a
  $\mathrm{Subset\text{-}Sum}$ instance $([a_j]_{j \in A}, W)$ (encoded in binary following Karp 1972
  and Garey and Johnson 1979) to an explicit schedule instance of $M = N + \sum_{j \in A} a_j + 1$
  employees (with $r_i = 0$ on the first stable block in the response-delay definition, Eq. (10)),
  states that this construction runs in polynomial operations, and concludes in Theorem 2.3 (Appendix
  Theorem 3) that $\mathrm{NTP}(I)$ is $\mathrm{NP}$-complete.
- **Discrepancy, counterexample & repair**: Under binary integer encoding, a single-item
  $\mathrm{Subset\text{-}Sum}$ instance with $a_1 = 2^m$ and $W = 1$ has bit length $O(m)$, whereas
  writing out an explicit delay list of $M = 2^m + 2$ employees requires $\Omega(2^m)$ bits, which
  exceeds every polynomial in input bit length (making the explicit per-employee construction
  pseudo-polynomial / unary-polynomial rather than polynomial-time in binary). Representing
  consecutive identical-delay employee groups as compact $(c_k, d_k)$ `(count, delay)` blocks (and
  shifting delays and horizon uniformly by $+1$ via `NTPInstance.shiftDelay 1` so all delays lie in
  $\mathbb{Z}^+$ without altering feasibility or potential bumps) yields a genuine polynomial-time
  many-one reduction of $2N + 1$ blocks from positive binary $\mathrm{Subset\text{-}Sum}$, while
  block-uniform schedule flattening preserves polynomial-size $\mathrm{NP}$ certificates and
  establishes unconditional $\mathrm{NP}$-completeness. (Explicit per-employee $\mathrm{NTP}$ is
  also proved unconditionally in $\mathrm{NP}$ and polynomial-time reducible to the compact block
  formulation.)
- **Lean declarations** (`Papers/arxiv_2312_06139/CompactNTP.lean`,
  `Papers/arxiv_2312_06139/Complexity.lean`):
  `two_pow_sub_one_le_length_explicitReducedNTPList`, `explicit_reduction_blowup_superpolynomial`,
  `ntpDecisionLanguage_inNP`, `compactBlockUniform_exists_opt`,
  `polyTimeManyOneReducible_ntpDecision_compactNTP`, `compactNTPDecisionLanguage_inNP`,
  `polyTimeManyOneReducible_posSubsetSum_compactNTP`, `compactNTPDecisionLanguage_isNPComplete`.

### 3. Batch-Concurrency Equality Constraint in `MIP_{DNTP-S}`

- **Source location**: `dntp.tex`, Section 3.1, first-stage batch-concurrency constraint (line 47)
  and prose explanation (line 72).
- **Source statement**: To enforce the operational cap of notifying at most $W$ employees per
  decision epoch, the first-stage constraint in `MIP_{DNTP-S}` writes the equality
  $s_i + 1 = s_{i + W}$ for all $i, i + W \in \mathcal{E}$ (whereas the single-scenario counterpart
  in `appendix.tex`, Section EC.3, line 457, writes the inequality $s_i + 1 \le s_{i + W}$).
- **Discrepancy, counterexample & repair**: Under seniority monotonicity ($s_i \le s_j$ for
  $i < j$), notifying at most $W$ employees in every epoch is equivalent to the inequality
  $s_i + 1 \le s_{i + W}$, whereas the equality $s_i + 1 = s_{i + W}$ rules out feasible schedules
  that wait more than one epoch between notification batches (for instance, $M = 4$, $W = 2$,
  $H = 10$, $s = [0, 0, 5, 5]$ notifies at most $2$ employees per epoch yet has
  $s_1 + 1 = 1 \ne 5 = s_3$). First-stage feasibility is formalized with the inequality
  $s_i + 1 \le s_{i + W}$.
- **Lean declarations** (`Papers/arxiv_2312_06139/OnlineAndDynamic.lean`):
  `eqws9_equality_counterexample`, `card_notified_at_le_iff_step_le`, `IsDNTPSFirstStageFeasible`.

### 4. Omitted Mutual Exclusivity $\bar{z}_{i\omega} + \hat{z}_{i\omega} \le 1$ in `MIP_{DNTP-S}`

- **Source location**: `dntp.tex`, Section 3.1, Table 3 (lines 30–31) and second-stage recourse
  constraints (lines 57–65).
- **Source statement**: In `MIP_{DNTP-S}`, binary variables
  $\bar{z}_{i\omega}, \hat{z}_{i\omega} \in \{0, 1\}$ represent whether employee $i$ responds within
  $H$ and receives a shift ($\bar{z}_{i\omega} = 1$) or responds within $H$ and does not receive a
  shift ($\hat{z}_{i\omega} = 1$), with the big-$M$ bump constraint written as
  $s_i - s_j + \delta_{ij\omega} \le \delta_{ij\omega} y_{ij\omega} + (H + r_{i\omega})(1 - \bar{z}_{i\omega} + \hat{z}_{i\omega})$.
- **Discrepancy, counterexample & repair**: The second-stage recourse constraints do not include the
  mutual-exclusivity constraint $\bar{z}_{i\omega} + \hat{z}_{i\omega} \le 1$. Without it, setting
  $\bar{z}_{1\omega} = \hat{z}_{1\omega} = 1$ makes $1 - \bar{z}_{1\omega} - \hat{z}_{1\omega} = -1 \le 0$
  in the response-window constraints while evaluating $1 - \bar{z}_{1\omega} + \hat{z}_{1\omega} = 1$
  in the big-$M$ bump constraint, deactivating the bump indicator $y_{12\omega}$ at zero cost: for
  $M = 2$, $L = 1$, $H = D = 10$, $G = 100$, $\mathbf{r} = [2, 1]$, and $\mathbf{s} = [0, 0]$, the
  unconstrained system admits $\bar{z} = [1, 0]$, $\hat{z} = [1, 1]$, $y = 0$, $\theta = 0$ with
  objective $0$, whereas adding $\bar{z}_{i\omega} + \hat{z}_{i\omega} \le 1$ (`DNTPSRecourse`)
  enforces the true optimal recourse cost $1$.
- **Lean declarations** (`Papers/arxiv_2312_06139/OnlineAndDynamic.lean`):
  `VerbatimDNTPSRecourse`, `DNTPSRecourse`, `dntps_mutual_exclusivity_counterexample`.

### 5. Incompatibility of the Adjacent-Delay Constraint with the Concurrency Cap in `MIP_{NTP2}`

- **Source location**: `appendix.tex`, Section EC.3, concurrency-cap constraint (line 457) and
  adjacent-delay constraint (line 465).
- **Source statement**: In the single-scenario full-information model `MIP_{NTP2}`, the additional
  adjacent-delay constraint adds $s_{i+1} - s_i \le H(1 - z_i)$ whenever $r_{i+1} \ge r_i$,
  alongside the per-epoch concurrency cap $s_i + 1 \le s_{i+W}$.
- **Discrepancy, counterexample & repair**: When $W + 1$ consecutive employees have nondecreasing
  response delays, the adjacent-delay constraint forces simultaneous notification $s_{i+1} = s_i$
  whenever $z_i = 1$, directly conflicting with $s_i + 1 \le s_{i+W}$. For $M = L = 3$, $W = 2$,
  $H = D = 10$, $G = 100$, and $\mathbf{r} = [1, 1, 1]$, every solution satisfying the
  adjacent-delay constraint is forced to push at least one employee outside the horizon
  ($\theta \ge 1$, objective $\ge 100$), whereas omitting it in `MIPNTP2Solution` allows the
  feasible schedule $\mathbf{s} = [0, 0, 1]$ with zero vacancies and objective $0$, matching exact
  integer-schedule evaluation (`mipNTP2Objective_ofIntegerSchedule`,
  `mipNTP2Objective_ge_of_integer_schedule`).
- **Lean declarations** (`Papers/arxiv_2312_06139/OnlineAndDynamic.lean`):
  `MIPNTP2Solution`, `HasEqwo13Constraint`, `mipNTP2_eqwo13_counterexample`,
  `mipNTP2Objective_ofIntegerSchedule`, `mipNTP2Objective_ge_of_integer_schedule`.

## Source & Attribution

- **Title**: *Notification Timing for On-Demand Personnel Scheduling*
- **Author(s)**: Prakash Gawas, Antoine Legrain, Louis-Martin Rousseau
- **Copyright**: Copyright © 2023–2025 Prakash Gawas, Antoine Legrain, Louis-Martin Rousseau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.06139 (`arXiv:2312.06139v3`, 2023; revised 2025-04-08); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations and theorems in `Papers.arxiv_2312_06139` (and the supporting complexity-theory
modules `PaperLib.Computability.Complexity.PolynomialTime.BinaryNat`,
`PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList`, and
`PaperLib.Computability.Complexity.SubsetSum`) are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external axioms and no assumed open
conjectures.

Every mathematical definition, MIP formulation, algorithm, proposition, lemma, corollary, theorem,
and worked mathematical example in the compiled source (`POMS_Template_V1.tex`, `intro.tex`,
`pdes.tex`, `dntp.tex`, `appendix.tex`) is formalized:

- **Offline preference-driven bump dynamics & MIP equivalence** (`Section 2.2–2.4`, `Appendix EC.1–EC.2`):
  chronological employee response simulation, sequential and static bump chains (`Algorithm 2`),
  worst-case upper bound and exactness of potential bumps under identical preferences (`Theorem 2.1`,
  `Corollary 2.1`; Appendix `Theorem 1`), and exact equivalence between discrete integer notification
  schedules and continuous real solutions of `MIP_{NTP}` (`Section 2.4`).
- **No-bump makespan & worked Gantt example** (`Section 2.5`, `Appendix EC.2`): canonical
  point-wise minimal No-Bump Schedule (NBS), closed-form minimum NBS makespan $C_0^*$
  (`Proposition 2.1`; Appendix `Proposition 1`), uniform delay-shift invariance, and complete
  analysis of `Example 1` / `Figure 1`.
- **Subset-Sum reduction & binary $\mathrm{NP}$-completeness** (`Section 2.6–2.8`, `Appendix EC.2`):
  critical/stable/last employee partition, block schedules (`Definition 2.1`, Section 2.7),
  `Propositions 2.2–2.6` (Appendix `Propositions 2–6`), `Corollaries 2.2–2.4` (Appendix
  `Corollaries 1–3`), `Lemmas 2.1–2.3` (Appendix `Lemmas 1–3`), `Theorem 2.2` (Appendix
  `Theorem 2`), `Example 2` / `Figure 2`, unconditional `InNP` membership of explicit
  binary-encoded $\mathrm{NTP}$, proof of exponential binary blowup of the explicit per-employee
  delay list, and unconditional $\mathrm{NP}$-completeness (`Theorem 2.3`; Appendix `Theorem 3`)
  over deterministic multi-stack Turing machines (`Turing.FinTM2`) for compact `(count, delay)`
  block-encoded $\mathrm{NTP}$ via polynomial-time Karp reduction from positive binary
  $\mathrm{Subset\text{-}Sum}$.
- **Online impossibility, stochastic recourse models & PFAs** (`Section 2.9`, `Section 3`,
  `Appendix EC.2–EC.3`): causal discrete-epoch online policies, adversarial online lower bound and
  unbounded competitive ratio (`Theorem 2.4`; Appendix `Theorem 4`), two-stage stochastic recourse
  model `MIP_{DNTP-S}` and Wait-and-See lower bound, single-scenario full-information model
  `MIP_{NTP2}` and integer-schedule exactness, and Policy Function Approximations (`NA`,
  `NAW(\eta, w)`, and `ONP` `Algorithm 1`).

Empirical numerical tables and Gurobi benchmark plots on proprietary industrial shift records in
`Section 4` (`exp.tex`) and `Figures EC.1–EC.2` (`appendix.tex`) report experimental simulation
statistics rather than mathematical propositions and are outside the theorem scope. Statement
discrepancies identified during formalization, together with their compiling counterexamples and
repairs, are documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2312_06139/BumpModel.lean` | Offline `NTPInstance`, shift-preference bump chains (`Algorithm 2`), `Theorem 2.1`, `Corollary 2.1`, and continuous–discrete `MIP_{NTP}` equivalence. |
| `Papers/arxiv_2312_06139/NoBumpMakespan.lean` | Schedule makespan, `IsNoBumpSchedule`, `canonicalNBS`, `Proposition 2.1`, delay-shift invariance, and `Example 1` / `Figure 1` analysis. |
| `Papers/arxiv_2312_06139/SubsetSumReduction.lean` | `SubsetSumInstance`, `reducedNTP`, `blockSchedule` (Section 2.7), `Propositions 2.2–2.6`, `Corollaries 2.2–2.4`, `Lemmas 2.1–2.3`, `Theorem 2.2`, and `Example 2` / `Figure 2`. |
| `Papers/arxiv_2312_06139/CompactNTP.lean` | Explicit binary `ntpDecisionLanguage` (`InNP`), super-polynomial blowup of explicit per-employee reduction, `CompactNTPInstance`, and block-uniform schedule optimality. |
| `Papers/arxiv_2312_06139/Complexity.lean` | Binary serialization of `CompactNTPInstance`, polynomial-time Karp reductions from explicit `NTP` and positive binary `Subset-Sum`, and unconditional `IsNPComplete` (`Theorem 2.3`). |
| `Papers/arxiv_2312_06139/OnlineAndDynamic.lean` | Causal online policies, `Theorem 2.4` adversarial impossibility, `MIP_{DNTP-S}` and `MIP_{NTP2}` recourse formulations, counterexamples and repairs, and `NA` / `NAW` / `ONP` (`Algorithm 1`). |
