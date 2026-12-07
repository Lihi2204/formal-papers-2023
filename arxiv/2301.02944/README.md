# Quantum Honest Byzantine Agreement as a Distributed Quantum Algorithm (`arXiv:2301.02944`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, quantum gate identities,
circuit decompositions, associative measuring neuron model, and hardware decoherence/capacity
calculations from Marcus Edwards, *Quantum Honest Byzantine Agreement as a Distributed Quantum
Algorithm* (`arXiv:2301.02944`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Honest Byzantine Agreement as a Distributed Quantum Algorithm*
- **Author(s)**: Marcus Edwards
- **Copyright**: Copyright © 2023 Marcus Edwards (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.02944 (`arXiv:2301.02944v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers every mathematical definition, quantum gate identity, circuit
decomposition, probability/normalization calculation, and decoherence-budget scaling bound in
`main.tex` (Sections 1–5), built directly on canonical upstream
quantum-circuit, measurement, Grover/BBBV query-complexity, and Byzantine-protocol carriers from
`CslibFrontier` (`Cslib.Quantum.*`, `Cslib.Distributed.Byzantine.*`) and `PaperLib`
(`Matrix.groverMatrix`, `Matrix.bitsEquiv`).

Three concrete statement/calculation discrepancies in `main.tex` (the Eq. (4) normalization
formula relative to Eq. (3), the Eq. (6) gate-time sum, and the algebraic step from
`main.tex:371` to `main.tex:375, 385`) are formally documented below under
[Formalization Notes](#formalization-notes) with compiling disproof theorems and sharp repairs
proved under standard Lean axioms. Informal qualitative discussion (cognitive-architecture
analogies, IBM hardware queue commentary, and quantum-commitment prose referencing Unruh [5])
is outside the formal theorem scope.

## Module Structure

| Module | Source Coverage (`main.tex`) | Key Formalized Declarations (`Papers.arxiv_2301_02944.*`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2301_02944/Gates.lean` | §3.1, §4 (`main.tex:112-155, 241-300`) | `u1Matrix`, `u1Gate`, `u2Matrix`, `u2Gate`, `tGate_eq_u1`, `tDagGate_eq_u1`, `hadamard_eq_u2`, `czCircuit_matrix_eq_czGate`, `cczCircuit_matrix_eq_cczGate`, `toffoliCircuit_matrix_eq_toffoli`, `groverDiffusionGate`, `groverDiffusionMatrix_eq_submatrix_groverMatrix`, `simplifiedDiffusion2Circuit_matrix`, `groverDiffusion2Circuit_matrix`, `grover_two_qubit_single_step_exact` |
| `Papers/arxiv_2301_02944/Neuron.lean` | §3.1, Def. 2, Eqs. (1)–(4) (`main.tex:82-194`) | `neuronOutputDist`, `neuronOutputProb`, `oracleU`, `oracleU_eval_join_ket`, `oracleU_tags_matching_state`, `oracleU_fixes_mismatched_input`, `weightZScore`, `repetitionCount`, `weightZScore_fin_one`, `repetitionCount_fin_one_one`, `two_le_of_weightStdDev_pos`, `sum_weightZScore_eq_zero`, `sum_weightZScore_sq`, `repetitionCount_mono`, `weightZScore_affine_invariant`, `abs_weightZScore_le_sqrt_pred`, `ketPlus_measureProb`, `ketMinus_measureProb`, `senderEncode_measureProb`, `receiverState`, `receiverState_of_injective`, `receiverState_equal_weights_mono`, `receiverState_overcomes_bias_iff`, `receiverState_norm_sq`, `not_norm_sq_eq_one_of_paperEq4LHS_eq_one` |
| `Papers/arxiv_2301_02944/Timing.lean` | §4, §5, Eqs. (5)–(8) (`main.tex:207-412`) | `HardwareTimingParams`, `melbourneParams`, `projected1msParams`, `projected5msParams`, `timeEq5_melbourne`, `timeTwoCCZ_melbourne`, `timeEq6_melbourne_eq`, `timeEq6_melbourne_ne_640`, `timeRep_melbourne_comparison`, `tAssoc_le_of_le`, `tAssoc_weightZScore_bounds`, `solve_L371_iff`, `solve_L371_worstCase_iff`, `paper_L375_eq_true_iff`, `paper_L385_not_solution_of_L371`, `paper_L385_melbourne_discrepancy`, `capacityMaxNTrue_pos_iff`, `capacityMaxNTrue_melbourne_thresholds`, `capacityMaxNTrue_future_thresholds`, `capacityMaxNPaper_pos_iff`, `capacityMaxNPaper_melbourne_threshold`, `capacityMaxNPaper_future_thresholds` |
| `Papers/arxiv_2301_02944/Protocol.lean` | §1–§3, §5 (`main.tex:55-98, 193-206, 400-425`) | `honest_majority_dominates_receiver_output`, `zero_coincidence_outputs_null_only`, `coincidenceMajorityProtocol`, `coincidenceMajorityProtocol_solves_honest`, `coincidenceMajorityProtocol_validity_of_two_mul_lt`, `grover_quadratic_speedup_bridge`, `bbbv_quadratic_lower_bound_bridge`, `intended_domain_six_qubit_witness` |

## Upstream Carriers Reused

- **`CslibFrontier`**:
  - `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.measure`, `Cslib.Quantum.measureProb` (`CslibFrontier.Foundations.Quantum.Measurement`)
  - `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.unitaryEquiv`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.hadamardMatrix`, `Cslib.Quantum.Gate.not`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.Gate.toffoli` (`CslibFrontier.Computability.Circuit.Quantum.Basic`, `GateMatrix`)
  - `Cslib.Quantum.pauliZ` (`CslibFrontier.Foundations.Quantum.Pauli`)
  - `Cslib.Quantum.grover`, `Cslib.Quantum.grover_success`, `Cslib.Quantum.card_sub_two_le` (`CslibFrontier.Computability.QueryComplexity.Quantum.Grover`, `Search`)
  - `Cslib.Distributed.Byzantine.Protocol`, `Cslib.Distributed.Byzantine.Protocol.SolvesByzantineAgreement` (`CslibFrontier.Computability.Distributed.Byzantine.Basic`)
- **`PaperLib`**:
  - `Matrix.groverMatrix`, `Matrix.groverMatrix_mul_self` (`PaperLib.LinearAlgebra.Matrix.Permutative.Grover`)
  - `Matrix.bitsEquiv` (`PaperLib.LinearAlgebra.Matrix.WalshHadamard`)

## Formalization Notes

### 1. Receiver State Normalization: Eq. (3) vs. Eq. (4) (`main.tex:178, 188`, `arXiv:2301.02944`)

Eq. (3) (`main.tex:178`) defines the receiver state as
$$|X_k\rangle = b_k |0^{\otimes l}\rangle + \sum_i \sum_{j \neq i} (\langle x_i | x_j \rangle w_{ki} w_{kj}) |x_i\rangle,$$
and Eq. (4) (`main.tex:188`) writes the normalization condition as
$$b_k^2 + \sum_i \sum_{j \neq i} \delta(x_i, x_j) (w_{ki} w_{kj})^2 = 1.$$
When multiple inputs share the same computational basis state $v$, their amplitudes in Eq. (3)
add *before* taking the squared norm, and any input with $x_i = 0^{\otimes l}$ interferes with
$b_k$. In contrast, Eq. (4) sums the squares of individual ordered-pair terms $(w_{ki} w_{kj})^2$.

- **Disproof / gap characterization:** `Papers.arxiv_2301_02944.receiverState_norm_sq_sub_paperEq4LHS_single_cluster`
  proves that for $m$ identical non-zero inputs with uniform weight $c$,
  $\||X_k\rangle\|^2 - \mathrm{Eq4LHS} = ((m(m-1))^2 - m(m-1)) c^4$.
  `Papers.arxiv_2301_02944.not_norm_sq_eq_one_of_paperEq4LHS_eq_one` gives a concrete
  6-qubit counterexample ($l = 6$, $m = 2$, $b_k = 0$, $x_0 = x_1 \neq 0^6$, $w_0 = w_1 = 2^{-1/4} > 0$)
  where `paperEq4LHS = 1` yet $\||X_k\rangle\|^2 = 2 \neq 1$.
- **Sharp repair:** `Papers.arxiv_2301_02944.receiverState_norm_sq` and
  `Papers.arxiv_2301_02944.receiverState_norm_sq_of_ne_zero` establish the exact squared norm
  of $|X_k\rangle$. On pairwise distinct inputs (`Function.Injective x`), both expressions
  coincide and equal $b_k^2$ (`Papers.arxiv_2301_02944.paperEq4LHS_eq_norm_sq_of_injective`).

### 2. Gate-Time Arithmetic in Eq. (6) and Two-CCZ Count in Eq. (5) (`main.tex:241, 253, 302-328`, `arXiv:2301.02944`)

- **Eq. (6) arithmetic sum (`main.tex:317`):** The paper writes
  $T(D) \doteq 2 \cdot 0\text{ ns} + 4 \cdot 70\text{ ns} + 1 \cdot 350\text{ ns} = 640\text{ ns}$,
  whereas $0 + 280 + 350 = 630\text{ ns}$. This is formalized in
  `Papers.arxiv_2301_02944.timeEq6_melbourne_eq` and
  `Papers.arxiv_2301_02944.timeEq6_melbourne_ne_640`, yielding a corrected repetition duration
  $T_{\mathrm{rep}} = 2100 + 630 = 2730\text{ ns}$ instead of $2740\text{ ns}$
  (`Papers.arxiv_2301_02944.timeRep_melbourne_comparison`).
- **Eq. (5) two-CCZ CX count (`main.tex:241, 302, 307`):** The prose states that each `CCZ`
  requires $6$ `CX` gates and $U_{ki}$ requires up to two `CCZ` gates (plus $6$ $X$ gates), yet
  Eq. (5) computes $2 \cdot 0\text{ ns} + 6 \cdot 350\text{ ns} = 2100\text{ ns}$ (counting
  $6$ `CX` gates rather than $2 \times 6 = 12$ `CX` gates). `Papers.arxiv_2301_02944.timeEq5_melbourne`
  verifies the literal arithmetic `2100`, while `Papers.arxiv_2301_02944.timeTwoCCZ_melbourne`
  and `Papers.arxiv_2301_02944.timeRep_melbourne_comparison` record the $12$-`CX` duration
  (`4200 ns`, giving $T_{\mathrm{rep}} = 4830\text{ ns}$).
- **Simplified 2-qubit diffusion circuit gate counts (`main.tex:253, 312`):** `main.tex:253`
  states that the simplified 2-qubit Grover diffusion operator uses `6` single-qubit gates and `1 CX`
  gate, which `simplifiedDiffusion2Circuit` (`Gates.lean:824-831`) realizes exactly up to global
  phase `-1` (`simplifiedDiffusion2Circuit_matrix`) using `2 H`, `2 X`, `2 Z = u1(π)`, and `1 CX`
  (via $H X H = Z$ on wire `1`; `simplifiedDiffusion2Circuit_gate_counts`), whereas `main.tex:312`
  refers in prose to "four Hadamard gates, two X gates and one CX gate" and Eq. (6)
  (`main.tex:317`) writes $2 \cdot 0\text{ ns} + 4 \cdot 70\text{ ns} + 1 \cdot 350\text{ ns}$.

### 3. Participant-Capacity Algebra (`main.tex:371-398, 410`, `arXiv:2301.02944`)

From the continuous decoherence-budget balance (`main.tex:371`),
$$\frac{22.40\,\mu\text{s}}{2740\text{ ns}} - \sum b_k = \frac{|P|}{2}\,\max(N_i),$$
multiplying both sides by $2/|P|$ distributes over both terms on the left-hand side, giving
$$\max(N_i \mid |P|) = \frac{2}{|P|}\cdot\frac{T_2}{T_{\mathrm{rep}}} - \frac{2}{|P|}\sum b_k,$$
which in the worst case $\sum b_k = |P|/2$ ($b_k = 1$, `main.tex:380`) reduces to
$$\max(N_i \mid |P|) = \frac{2}{|P|}\cdot\frac{T_2}{T_{\mathrm{rep}}} - 1.$$
In `main.tex:375` and `main.tex:385`, the factor $2/|P|$ is applied only to the first term,
producing $\frac{2}{|P|}\cdot\frac{T_2}{T_{\mathrm{rep}}} - \frac{|P|}{2}$ and converting a
linear participant capacity ($|P| < 2 T_2 / T_{\mathrm{rep}}$) into a square-root capacity
($|P| < 2\sqrt{T_2 / T_{\mathrm{rep}}}$).

- **Disproofs:** `Papers.arxiv_2301_02944.paper_L375_eq_true_iff` proves that the literal
  `main.tex:375` formula equals the true solution of `main.tex:371` iff $S_b = 0$ or $|P| = 2$;
  `Papers.arxiv_2301_02944.paper_L385_not_solution_of_L371` shows `main.tex:385` fails to
  satisfy `main.tex:371` for every $|P| > 0$ with $|P| \neq 2$; and
  `Papers.arxiv_2301_02944.paper_L385_melbourne_discrepancy` exhibits $|P| = 6$ on IBM Q 16
  Melbourne, where `capacityMaxNPaper 22400 2740 6 < 0` yet `1 < capacityMaxNTrue 22400 2740 6`
  and $3$ inputs with $b_k = 1, N_i = 1$ run in $16440\text{ ns} < 22400\text{ ns} = T_2$.
- **Sharp repair:** `Papers.arxiv_2301_02944.solve_L371_iff`,
  `Papers.arxiv_2301_02944.solve_L371_worstCase_iff`, and
  `Papers.arxiv_2301_02944.capacityMaxNTrue_pos_iff` prove the linear threshold
  $|P| < 2 T_2 / T_{\mathrm{rep}}$, supporting up to `16` participants on Melbourne
  (`T_rep = 2740` or `2730`; `9` under two-CCZ `T_rep = 4830`), `729` at $T_2 = 1\text{ ms}$,
  and `3649` at $T_2 = 5\text{ ms}$ (`capacityMaxNTrue_melbourne_thresholds`,
  `capacityMaxNTrue_future_thresholds`).
- **Paper numeric verification & index note:** Under the paper's literal `main.tex:385`
  expression, `Papers.arxiv_2301_02944.capacityMaxNPaper_pos_iff`,
  `capacityMaxNPaper_melbourne_threshold`, and `capacityMaxNPaper_future_thresholds` confirm
  the positive roots lie in `(5, 6)` on Melbourne (`main.tex:390, 410`) and `(85, 86)` at
  $T_2 = 5\text{ ms}$ (`main.tex:398, 410`; `(38, 39)` at $1\text{ ms}$). Additionally,
  `sum_range_succ_sub_sum_fin` records the off-by-one indexing difference between
  $\sum_{i=0}^{|P|/2}$ (`main.tex:346, 355, 380`, having $|P|/2 + 1$ terms) and the $|P|/2$
  terms used in `main.tex:342, 371, 380`.

### 4. Oracle Modeling Conventions, Minor Source Conventions, and Unbundled Figures

- **Oracle uncomputation (`main.tex:142, 169`):** For $B_{ki} = 0$ (`b = false`),
  `oracleU` (`Neuron.lean:198-199`) conjugates `oracleUCZ` by `inputFlipX`, restoring the input
  register so that `oracleU` is an involution (`oracleU_mul_self`) matching the pure phase-tagging
  description in `main.tex:169`. The un-uncomputed operator `oracleUCZ * inputFlipX` corresponding
  literally to `main.tex:142` (and the `0` or `6` $X$-gate count in `main.tex:241`) is
  formalized separately in `oracleU_raw_zero_eval_join_ket` (`Neuron.lean:278`).
- **Nonempty index-set guard (`main.tex:127`):** `oracleUCZ` (`Neuron.lean:146-151`) requires
  `idSet.Nonempty` so that $ID_{ki} = \emptyset$ acts as the identity rather than applying a
  vacuous global `-1` phase.
- **Eq. (2) single-weight and zero-standard-deviation guard (`main.tex:157, 162`):**
  When $l = 1$ (`weightZScore_fin_one`) or all weights coincide (`weightStdDev_eq_zero_iff`),
  $\sigma_k = 0$ and Eq. (2) is the indeterminate form $0 / 0$. Following `main.tex:157`
  (*"When there is only one weight and it is 1, then the operator should not be applied at
  all"*), `repetitionCount` explicitly returns `0` when $l = 1$ and $w_0 = 1$
  (`repetitionCount_fin_one_one`), and all public `weightZScore` theorems
  (`sum_weightZScore_eq_zero`, `sum_weightZScore_sq`, `weightZScore_le_iff`,
  `repetitionCount_mono`, `weightZScore_affine_invariant`, `weightZScore_sq_le_pred`,
  `abs_weightZScore_le_sqrt_pred`, `sum_bias_add_weightZScore`, `tAssoc_weightZScore_bounds`)
  require `0 < weightStdDev w` (which implies `2 ≤ l`, `two_le_of_weightStdDev_pos`).
- **Minor text conventions & unbundled figures:** In `main.tex`, the associative measuring
  neuron definition is numbered "Definition 2" (`main.tex:88`) with no preceding Definition 1,
  the $l = 6$ example in `main.tex:127` lists seven labels $a,b,c,d,e,f,g$, and the 10 referenced
  PNG figure files are absent from the arXiv source tarball. All Lean definitions and circuits are
  constructed directly from the paper's explicit equations and mathematical descriptions.
