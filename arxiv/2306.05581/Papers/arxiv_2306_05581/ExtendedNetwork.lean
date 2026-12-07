module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Qinshuang Wei, Zhenyu Gao, John-Paul Clarke, and Ufuk Topcu,
   "Risk-aware Urban Air Mobility Network Design with Overflow Redundancy",
   arXiv:2306.05581 (v2), https://arxiv.org/abs/2306.05581.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, statements, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2306_05581.ExtendedNetworkMatrices
public import Papers.arxiv_2306_05581.ThroughputDuality

import Mathlib.Tactic.Linarith

/-!
# Extended Air Transportation Network Model

Formalization of the reformulated link-disrupted and node-disrupted throughput linear programs,
primal–dual optimality characterization, large-`M` invariance, scenario-wise throughput
monotonicity, and concrete disruption-recovery witnesses from Section 3.3 of Wei, Gao, Clarke,
and Topcu (`arXiv:2306.05581v2`).

The underlying `BackupInfrastructure` and `extendedGraph` definitions live in
`Papers.arxiv_2306_05581.ExtendedNetworkModel`, and the reformulated incidence, adjacency,
and capacity-vector definitions live in `Papers.arxiv_2306_05581.ExtendedNetworkMatrices`.

## Main declarations

- **Extended throughput linear programs**:
  `Papers.arxiv_2306_05581.IsExtLinkLPFeasible`,
  `Papers.arxiv_2306_05581.extLinkThroughput`,
  `Papers.arxiv_2306_05581.IsExtLinkLPOptimal`,
  `Papers.arxiv_2306_05581.IsExtNodeLPFeasible`,
  `Papers.arxiv_2306_05581.extNodeThroughput`,
  `Papers.arxiv_2306_05581.IsExtNodeLPOptimal`.
- **Extended optimality, scenario throughput, and monotonicity**:
  `Papers.arxiv_2306_05581.isExtLinkLPOptimal_iff_exists_dual`,
  `Papers.arxiv_2306_05581.exists_extLinkOptimal_and_dual`,
  `Papers.arxiv_2306_05581.isExtNodeLPOptimal_iff_exists_dual`,
  `Papers.arxiv_2306_05581.exists_extNodeOptimal_and_dual`,
  `Papers.arxiv_2306_05581.extScenarioThroughput`,
  `Papers.arxiv_2306_05581.extScenarioThroughput_nonneg`,
  `Papers.arxiv_2306_05581.extScenarioThroughput_eq_of_largeM`,
  `Papers.arxiv_2306_05581.isExtLinkLPFeasible_padZeroRows_of_moment_link`,
  `Papers.arxiv_2306_05581.moment_link_throughput_le_ext`,
  `Papers.arxiv_2306_05581.isExtNodeLPFeasible_of_moment_node`,
  `Papers.arxiv_2306_05581.moment_node_throughput_le_ext`,
  `Papers.arxiv_2306_05581.moment_throughput_le_extScenarioThroughput`.
- **Non-vacuity and disruption-recovery witnesses**:
  `Papers.arxiv_2306_05581.twoNodeBackup`,
  `Papers.arxiv_2306_05581.isValidBackupInfrastructure_twoNodeBackup`,
  `Papers.arxiv_2306_05581.twoNodeBackup_detour_qualified`,
  `Papers.arxiv_2306_05581.twoNodeBackup_link_disrupted_strict_improvement`,
  `Papers.arxiv_2306_05581.not_isValidBackupInfrastructure_origToOrig`.

## Source correspondence

Corresponds to `main_TRB.tex`
(Section 3.3; see `Papers.arxiv_2306_05581.ExtendedNetworkModel`
for `BackupInfrastructure`, `extendedGraph`, `linkDisruptedIncidence`, `adjBackupMatrix`, and
capacity-vector definitions):

- `\label{def:extended_network}` and `\label{eq:tp_ext}`: `IsExtLinkLPFeasible`,
  `extLinkThroughput`, `IsExtLinkLPOptimal`, `IsExtNodeLPFeasible`, `extNodeThroughput`,
  `IsExtNodeLPOptimal`, `extScenarioThroughput`.
- `\label{thm:LP_sol_ext}`, `\label{eq:LP_ext}`–`\label{eq:zero_duality_gap2}`:
  `isExtLinkLPOptimal_iff_exists_dual`, `exists_extLinkOptimal_and_dual`,
  `isExtNodeLPOptimal_iff_exists_dual`, `exists_extNodeOptimal_and_dual`. Note that line 1126
  (`\label{thm:LP_sol_ext}` item 1) writes `\vec{h}'_1(ev,k) \in \mathbb{R}^{N_{\mathcal{E}^b}}`
  where `\eqref{eq:LP_ext}`, `\eqref{eq:zero_duality_gap2}`, and the block split on line 1294
  require `\vec{h}'_1(ev,k) \in \mathbb{R}^{N_{\mathcal{E}^t}}` (`Fin (N_E + N_Eb) → ℝ`).
- Scenario-wise monotonicity and concrete network verification:
  `moment_link_throughput_le_ext`, `moment_node_throughput_le_ext`,
  `moment_throughput_le_extScenarioThroughput`, `twoNodeBackup`,
  `twoNodeBackup_detour_qualified`, `twoNodeBackup_link_disrupted_strict_improvement`.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Extended throughput LP, optimality, and monotonicity -/

section ExtendedThroughputLP

/-- Primal feasibility predicate for the extended throughput LP when original link `e_a` is
disturbed (`\label{eq:tp_ext}`, link case). -/
def IsExtLinkLPFeasible {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (k : Fin (N.kE e_a)) (M : ℝ)
    (X' : Matrix (Fin (N_E + N_Eb)) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin (N_V + N_Vb)) (Fin N_S) ℝ) : Prop :=
  IsFlowLPFeasible (linkDisruptedIncidence N.graph B e_a)
    (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
    (extCapEOfLink N B cVb e_a k) (extCapVOfLink N cVb) M X' D₁' D₂'

lemma isExtLinkLPFeasible_def {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (k : Fin (N.kE e_a)) (M : ℝ)
    (X' : Matrix (Fin (N_E + N_Eb)) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin (N_V + N_Vb)) (Fin N_S) ℝ) :
    IsExtLinkLPFeasible N B cVb e_a k M X' D₁' D₂' =
      IsFlowLPFeasible (linkDisruptedIncidence N.graph B e_a)
        (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
        (extCapEOfLink N B cVb e_a k) (extCapVOfLink N cVb) M X' D₁' D₂' := rfl

lemma isExtLinkLPFeasible_iff {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (k : Fin (N.kE e_a)) (M : ℝ)
    (X' : Matrix (Fin (N_E + N_Eb)) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin (N_V + N_Vb)) (Fin N_S) ℝ) :
    IsExtLinkLPFeasible N B cVb e_a k M X' D₁' D₂' ↔
      IsFlowLPFeasible (linkDisruptedIncidence N.graph B e_a)
        (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
        (extCapEOfLink N B cVb e_a k) (extCapVOfLink N cVb) M X' D₁' D₂' := Iff.rfl

/-- Extended network throughput `S^*(\mathcal{N}^{ext}(e_a, k))` when link `e_a` is disturbed
(`\label{eq:tp_ext}`, link case). -/
noncomputable def extLinkThroughput {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (k : Fin (N.kE e_a)) (M : ℝ) : ℝ :=
  flowLPThroughput (linkDisruptedIncidence N.graph B e_a)
    (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
    (extCapEOfLink N B cVb e_a k) (extCapVOfLink N cVb) M

lemma extLinkThroughput_def {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (k : Fin (N.kE e_a)) (M : ℝ) :
    extLinkThroughput N B cVb e_a k M =
      flowLPThroughput (linkDisruptedIncidence N.graph B e_a)
        (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
        (extCapEOfLink N B cVb e_a k) (extCapVOfLink N cVb) M := rfl

/-- Primal optimality predicate for the extended throughput LP when original link `e_a` is
disturbed (`\label{eq:tp_ext}`, link case). -/
def IsExtLinkLPOptimal {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (k : Fin (N.kE e_a)) (M : ℝ)
    (X' : Matrix (Fin (N_E + N_Eb)) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin (N_V + N_Vb)) (Fin N_S) ℝ) : Prop :=
  IsFlowLPOptimal (linkDisruptedIncidence N.graph B e_a)
    (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
    (extCapEOfLink N B cVb e_a k) (extCapVOfLink N cVb) M X' D₁' D₂'

lemma isExtLinkLPOptimal_def {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (k : Fin (N.kE e_a)) (M : ℝ)
    (X' : Matrix (Fin (N_E + N_Eb)) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin (N_V + N_Vb)) (Fin N_S) ℝ) :
    IsExtLinkLPOptimal N B cVb e_a k M X' D₁' D₂' =
      IsFlowLPOptimal (linkDisruptedIncidence N.graph B e_a)
        (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
        (extCapEOfLink N B cVb e_a k) (extCapVOfLink N cVb) M X' D₁' D₂' := rfl

lemma isExtLinkLPOptimal_iff {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (k : Fin (N.kE e_a)) (M : ℝ)
    (X' : Matrix (Fin (N_E + N_Eb)) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin (N_V + N_Vb)) (Fin N_S) ℝ) :
    IsExtLinkLPOptimal N B cVb e_a k M X' D₁' D₂' ↔
      IsFlowLPOptimal (linkDisruptedIncidence N.graph B e_a)
        (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
        (extCapEOfLink N B cVb e_a k) (extCapVOfLink N cVb) M X' D₁' D₂' := Iff.rfl

/-- Primal feasibility predicate for the extended throughput LP when original node `v_a` is
disturbed (`\label{eq:tp_ext}`, node case). -/
def IsExtNodeLPFeasible {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) (k : Fin (N.kV v_a)) (M : ℝ)
    (X' : Matrix (Fin N_E) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin N_V) (Fin N_S) ℝ) : Prop :=
  IsFlowLPFeasible (incidenceMatrix N.graph) (destIndicator N.demands) (origIndicator N.demands)
    N.capE (extCapVOfNode N B cVb v_a k) M X' D₁' D₂'

lemma isExtNodeLPFeasible_def {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) (k : Fin (N.kV v_a)) (M : ℝ)
    (X' : Matrix (Fin N_E) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin N_V) (Fin N_S) ℝ) :
    IsExtNodeLPFeasible N B cVb v_a k M X' D₁' D₂' =
      IsFlowLPFeasible (incidenceMatrix N.graph) (destIndicator N.demands)
        (origIndicator N.demands) N.capE (extCapVOfNode N B cVb v_a k) M X' D₁' D₂' := rfl

lemma isExtNodeLPFeasible_iff {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) (k : Fin (N.kV v_a)) (M : ℝ)
    (X' : Matrix (Fin N_E) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin N_V) (Fin N_S) ℝ) :
    IsExtNodeLPFeasible N B cVb v_a k M X' D₁' D₂' ↔
      IsFlowLPFeasible (incidenceMatrix N.graph) (destIndicator N.demands)
        (origIndicator N.demands) N.capE (extCapVOfNode N B cVb v_a k) M X' D₁' D₂' := Iff.rfl

/-- Extended network throughput `S^*(\mathcal{N}^{ext}(v_a, k))` when node `v_a` is disturbed
(`\label{eq:tp_ext}`, node case). -/
noncomputable def extNodeThroughput {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) (k : Fin (N.kV v_a)) (M : ℝ) : ℝ :=
  flowLPThroughput (incidenceMatrix N.graph) (destIndicator N.demands) (origIndicator N.demands)
    N.capE (extCapVOfNode N B cVb v_a k) M

lemma extNodeThroughput_def {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) (k : Fin (N.kV v_a)) (M : ℝ) :
    extNodeThroughput N B cVb v_a k M =
      flowLPThroughput (incidenceMatrix N.graph) (destIndicator N.demands)
        (origIndicator N.demands) N.capE (extCapVOfNode N B cVb v_a k) M := rfl

/-- Primal optimality predicate for the extended throughput LP when original node `v_a` is
disturbed (`\label{eq:tp_ext}`, node case). -/
def IsExtNodeLPOptimal {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) (k : Fin (N.kV v_a)) (M : ℝ)
    (X' : Matrix (Fin N_E) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin N_V) (Fin N_S) ℝ) : Prop :=
  IsFlowLPOptimal (incidenceMatrix N.graph) (destIndicator N.demands) (origIndicator N.demands)
    N.capE (extCapVOfNode N B cVb v_a k) M X' D₁' D₂'

lemma isExtNodeLPOptimal_def {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) (k : Fin (N.kV v_a)) (M : ℝ)
    (X' : Matrix (Fin N_E) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin N_V) (Fin N_S) ℝ) :
    IsExtNodeLPOptimal N B cVb v_a k M X' D₁' D₂' =
      IsFlowLPOptimal (incidenceMatrix N.graph) (destIndicator N.demands)
        (origIndicator N.demands) N.capE (extCapVOfNode N B cVb v_a k) M X' D₁' D₂' := rfl

lemma isExtNodeLPOptimal_iff {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) (k : Fin (N.kV v_a)) (M : ℝ)
    (X' : Matrix (Fin N_E) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin N_V) (Fin N_S) ℝ) :
    IsExtNodeLPOptimal N B cVb v_a k M X' D₁' D₂' ↔
      IsFlowLPOptimal (incidenceMatrix N.graph) (destIndicator N.demands)
        (origIndicator N.demands) N.capE (extCapVOfNode N B cVb v_a k) M X' D₁' D₂' := Iff.rfl

/-- **Primal–dual optimality characterization for link disruption (`\label{thm:LP_sol_ext}` item
1)**: `(X', D₁', D₂')` is optimal for the link-disrupted extended LP if and only if it is
primal feasible and admits a zero-gap dual certificate `d : FlowLPDual (N_V + N_Vb)
(N_E + N_Eb) N_S`. -/
theorem isExtLinkLPOptimal_iff_exists_dual {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e_a : Fin N_E) (k : Fin (N.kE e_a)) (M : ℝ)
    (X' : Matrix (Fin (N_E + N_Eb)) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin (N_V + N_Vb)) (Fin N_S) ℝ) :
    IsExtLinkLPOptimal N B cVb e_a k M X' D₁' D₂' ↔
      IsExtLinkLPFeasible N B cVb e_a k M X' D₁' D₂' ∧
        ∃ d : FlowLPDual (N_V + N_Vb) (N_E + N_Eb) N_S,
          IsFlowLPDualFeasible (linkDisruptedIncidence N.graph B e_a) d ∧
          flowLPObj D₁' = flowLPDualObj (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
            (extCapEOfLink N B cVb e_a k) (extCapVOfLink N cVb) M d :=
  isFlowLPOptimal_iff_exists_dual (linkDisruptedIncidence N.graph B e_a)
    (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
    (extCapEOfLink N B cVb e_a k) (extCapVOfLink N cVb) M X' D₁' D₂'

/-- Simultaneous primal–dual attainment for the link-disrupted extended LP under valid
network/backup capacities and `0 ≤ M`. -/
theorem exists_extLinkOptimal_and_dual {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    (e_a : Fin N_E) (k : Fin (N.kE e_a)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ X' D₁' D₂' d, IsExtLinkLPOptimal N B cVb e_a k M X' D₁' D₂' ∧
      IsFlowLPDualFeasible (linkDisruptedIncidence N.graph B e_a) d ∧
      flowLPObj D₁' = flowLPDualObj (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
        (extCapEOfLink N B cVb e_a k) (extCapVOfLink N cVb) M d := by
  refine exists_isFlowLPOptimal_and_dual_of_feasible (linkDisruptedIncidence N.graph B e_a)
    (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
    (extCapEOfLink_nonneg hN B hcVb e_a k) (extCapVOfLink_nonneg hN hcVb)
    (fun i ℓ ↦ ?_) (fun i ℓ ↦ ?_)
  · rw [extDestIndicator_def, padZeroRows_apply]
    split_ifs
    · exact mul_nonneg (destIndicator_nonneg N.demands _ ℓ) hM
    · simp
  · rw [extOrigIndicator_def, padZeroRows_apply]
    split_ifs
    · exact mul_nonpos_of_nonpos_of_nonneg (origIndicator_nonpos N.demands _ ℓ) hM
    · simp

/-- **Primal–dual optimality characterization for node disruption (`\label{thm:LP_sol_ext}` item
2)**: `(X', D₁', D₂')` is optimal for the node-disrupted extended LP if and only if it is
primal feasible and admits a zero-gap dual certificate `d : FlowLPDual N_V N_E N_S`. -/
theorem isExtNodeLPOptimal_iff_exists_dual {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (v_a : Fin N_V) (k : Fin (N.kV v_a)) (M : ℝ)
    (X' : Matrix (Fin N_E) (Fin N_S) ℝ)
    (D₁' D₂' : Matrix (Fin N_V) (Fin N_S) ℝ) :
    IsExtNodeLPOptimal N B cVb v_a k M X' D₁' D₂' ↔
      IsExtNodeLPFeasible N B cVb v_a k M X' D₁' D₂' ∧
        ∃ d : FlowLPDual N_V N_E N_S,
          IsFlowLPDualFeasible (incidenceMatrix N.graph) d ∧
          flowLPObj D₁' = flowLPDualObj (destIndicator N.demands) (origIndicator N.demands)
            N.capE (extCapVOfNode N B cVb v_a k) M d :=
  isFlowLPOptimal_iff_exists_dual (incidenceMatrix N.graph)
    (destIndicator N.demands) (origIndicator N.demands)
    N.capE (extCapVOfNode N B cVb v_a k) M X' D₁' D₂'

/-- Simultaneous primal–dual attainment for the node-disrupted extended LP under valid
network/backup capacities and `0 ≤ M`. -/
theorem exists_extNodeOptimal_and_dual {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    (v_a : Fin N_V) (k : Fin (N.kV v_a)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ X' D₁' D₂' d, IsExtNodeLPOptimal N B cVb v_a k M X' D₁' D₂' ∧
      IsFlowLPDualFeasible (incidenceMatrix N.graph) d ∧
      flowLPObj D₁' = flowLPDualObj (destIndicator N.demands) (origIndicator N.demands)
        N.capE (extCapVOfNode N B cVb v_a k) M d :=
  exists_isFlowLPOptimal_and_dual_of_feasible (incidenceMatrix N.graph)
    (destIndicator N.demands) (origIndicator N.demands)
    (fun j ↦ (hN.capE_pos j).le) (extCapVOfNode_nonneg hN B hcVb v_a k)
    (fun i ℓ ↦ mul_nonneg (destIndicator_nonneg N.demands i ℓ) hM)
    (fun i ℓ ↦ mul_nonpos_of_nonpos_of_nonneg (origIndicator_nonpos N.demands i ℓ) hM)

/-- Unified extended network throughput `S^*(\mathcal{N}^{ext}(ev, k))` across all realization
scenarios `s : Scenario N.kE N.kV`, setting `S^*(\mathcal{N}^{ext}(0,0)) =
S^*(\mathcal{N}(0,0))`. -/
noncomputable def extScenarioThroughput {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) (s : Scenario N.kE N.kV) : ℝ :=
  match s with
  | .undisturbed => (N.moment .undisturbed).throughput N.demands M
  | .link e_a k => extLinkThroughput N B cVb e_a k M
  | .node v_a k => extNodeThroughput N B cVb v_a k M

lemma extScenarioThroughput_def {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) (s : Scenario N.kE N.kV) :
    extScenarioThroughput N B cVb M s =
      match s with
      | .undisturbed => (N.moment .undisturbed).throughput N.demands M
      | .link e_a k => extLinkThroughput N B cVb e_a k M
      | .node v_a k => extNodeThroughput N B cVb v_a k M := rfl

@[simp]
lemma extScenarioThroughput_undisturbed {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) :
    extScenarioThroughput N B cVb M .undisturbed =
      (N.moment .undisturbed).throughput N.demands M := rfl

@[simp]
lemma extScenarioThroughput_link {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) (e_a : Fin N_E) (k : Fin (N.kE e_a)) :
    extScenarioThroughput N B cVb M (.link e_a k) =
      extLinkThroughput N B cVb e_a k M := rfl

@[simp]
lemma extScenarioThroughput_node {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) (v_a : Fin N_V) (k : Fin (N.kV v_a)) :
    extScenarioThroughput N B cVb M (.node v_a k) =
      extNodeThroughput N B cVb v_a k M := rfl

/-- The extended scenario throughput `extScenarioThroughput` is nonnegative for every scenario
under valid network/backup capacities and `0 ≤ M`. -/
theorem extScenarioThroughput_nonneg {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    {M : ℝ} (hM : 0 ≤ M) (s : Scenario N.kE N.kV) :
    0 ≤ extScenarioThroughput N B cVb M s := by
  cases s with
  | undisturbed => exact N.moment_throughput_nonneg hN .undisturbed hM
  | link e_a k =>
    exact flowLPThroughput_nonneg (extCapEOfLink_nonneg hN B hcVb e_a k)
      (extCapVOfLink_nonneg hN hcVb)
      (fun i ℓ ↦ by
        rw [extDestIndicator_def, padZeroRows_apply]
        split_ifs
        · exact mul_nonneg (destIndicator_nonneg N.demands _ ℓ) hM
        · simp)
      (fun i ℓ ↦ by
        rw [extOrigIndicator_def, padZeroRows_apply]
        split_ifs
        · exact mul_nonpos_of_nonpos_of_nonneg (origIndicator_nonpos N.demands _ ℓ) hM
        · simp)
  | node v_a k =>
    exact flowLPThroughput_nonneg (fun j ↦ (hN.capE_pos j).le)
      (extCapVOfNode_nonneg hN B hcVb v_a k)
      (fun i ℓ ↦ mul_nonneg (destIndicator_nonneg N.demands i ℓ) hM)
      (fun i ℓ ↦ mul_nonpos_of_nonpos_of_nonneg (origIndicator_nonpos N.demands i ℓ) hM)

/-- Large-`M` invariance of `extScenarioThroughput`: whenever `N.demands.IsDistinct`, `cVb` is
nonnegative, and `M₁, M₂` dominate `N.capV i + ∑ b, cVb b` at every original node `i`, both
parameters yield the same extended throughput in every scenario. -/
theorem extScenarioThroughput_eq_of_largeM {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    {M₁ M₂ : ℝ} (hM₁ : ∀ i : Fin N_V, N.capV i + ∑ b, cVb b ≤ M₁)
    (hM₂ : ∀ i : Fin N_V, N.capV i + ∑ b, cVb b ≤ M₂) (s : Scenario N.kE N.kV) :
    extScenarioThroughput N B cVb M₁ s = extScenarioThroughput N B cVb M₂ s := by
  have hsum_nn : 0 ≤ ∑ b, cVb b := Finset.sum_nonneg fun b _ ↦ hcVb b
  cases s with
  | undisturbed =>
    rw [extScenarioThroughput_undisturbed, extScenarioThroughput_undisturbed,
      MomentaryNetwork.throughput_def, MomentaryNetwork.throughput_def]
    exact flowLPThroughput_eq_of_largeM _ hN.isDistinct _ _
      (fun i ↦ by simpa using (le_add_of_nonneg_right hsum_nn).trans (hM₁ i))
      (fun i ↦ by simpa using (le_add_of_nonneg_right hsum_nn).trans (hM₂ i))
  | link e_a k =>
    rw [extScenarioThroughput_link, extScenarioThroughput_link,
      extLinkThroughput_def, extLinkThroughput_def]
    exact flowLPThroughput_eq_of_largeM_padZeroRows _ hN.isDistinct _ _
      (fun i ↦ by simpa using (le_add_of_nonneg_right hsum_nn).trans (hM₁ i))
      (fun i ↦ by simpa using (le_add_of_nonneg_right hsum_nn).trans (hM₂ i))
  | node v_a k =>
    rw [extScenarioThroughput_node, extScenarioThroughput_node,
      extNodeThroughput_def, extNodeThroughput_def]
    have hcap_le : ∀ i : Fin N_V, extCapVOfNode N B cVb v_a k i ≤ N.capV i + ∑ b, cVb b := by
      intro i
      rw [extCapVOfNode_def, Pi.add_apply, nodeDisruptedAddCapV_apply, basisVec_apply]
      have hdist_le : N.disturbedCapV (.node v_a k) i ≤ N.capV i := by
        rw [OriginalNetwork.disturbedCapV_node_apply]
        split_ifs with h
        · subst h; exact (hN.distCapV_lt_capV i k).le
        · exact le_rfl
      have hadd_le : (if i = v_a then (1 : ℝ) else 0) * (adjBackupMatrix B *ᵥ cVb) i ≤
          ∑ b, cVb b := by
        split_ifs
        · rw [one_mul, Matrix.mulVec, dotProduct]
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [adjBackupMatrix_apply]
          split_ifs
          · simp
          · simpa using hcVb b
        · simp [hsum_nn]
      linarith
    exact flowLPThroughput_eq_of_largeM _ hN.isDistinct _ _
      (fun i ↦ (hcap_le i).trans (hM₁ i)) (fun i ↦ (hcap_le i).trans (hM₂ i))

/-- Any feasible flow `(X, D₁, D₂)` for a link-disrupted moment `(N.moment (.link e_a k))`
embeds via zero-padding into a feasible flow for the extended network when `cVb ≥ 0`. -/
theorem isExtLinkLPFeasible_padZeroRows_of_moment_link {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S}
    {B : BackupInfrastructure N_V N_Vb N_Eb} {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    {e_a : Fin N_E} {k : Fin (N.kE e_a)} {M : ℝ}
    {X : Matrix (Fin N_E) (Fin N_S) ℝ} {D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ}
    (h : (N.moment (.link e_a k)).IsFeasible N.demands M X D₁ D₂) :
    IsExtLinkLPFeasible N B cVb e_a k M
      (padZeroRows N_Eb X) (padZeroRows N_Vb D₁) (padZeroRows N_Vb D₂) := by
  rw [MomentaryNetwork.isFeasible_iff] at h
  have hfc : incidenceMatrix N.graph * X = D₁ + D₂ := h.flow_conservation
  rw [isExtLinkLPFeasible_iff, isFlowLPFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i ℓ
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    have hbot : ∑ l : Fin N_Eb,
        linkDisruptedIncidence N.graph B e_a i (Fin.natAdd N_E l) *
          padZeroRows N_Eb X (Fin.natAdd N_E l) ℓ = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [padZeroRows_natAdd, mul_zero]
    rw [hbot, add_zero]
    refine Fin.addCases (fun i₀ ↦ ?_) (fun b ↦ ?_) i
    · have htop : ∑ j₀ : Fin N_E,
          linkDisruptedIncidence N.graph B e_a (Fin.castAdd N_Vb i₀) (Fin.castAdd N_Eb j₀) *
            padZeroRows N_Eb X (Fin.castAdd N_Eb j₀) ℓ =
          (incidenceMatrix N.graph * X) i₀ ℓ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
        rw [linkDisruptedIncidence_castAdd_castAdd, padZeroRows_castAdd]
      have hfc_at : (incidenceMatrix N.graph * X) i₀ ℓ = D₁ i₀ ℓ + D₂ i₀ ℓ := by rw [hfc]; rfl
      have hpad : (padZeroRows N_Vb D₁ + padZeroRows N_Vb D₂) (Fin.castAdd N_Vb i₀) ℓ =
          D₁ i₀ ℓ + D₂ i₀ ℓ := by
        rw [Matrix.add_apply, padZeroRows_castAdd, padZeroRows_castAdd]
      rw [htop, hfc_at, hpad]
    · have hzero : ∑ j₀ : Fin N_E,
          linkDisruptedIncidence N.graph B e_a (Fin.natAdd N_V b) (Fin.castAdd N_Eb j₀) *
            padZeroRows N_Eb X (Fin.castAdd N_Eb j₀) ℓ = 0 := by
        refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
        rw [linkDisruptedIncidence_natAdd_castAdd, zero_mul]
      rw [hzero, Matrix.add_apply, padZeroRows_natAdd, padZeroRows_natAdd, add_zero]
  · intro j ℓ
    rw [padZeroRows_apply]
    split_ifs
    · exact h.flow_nonneg _ ℓ
    · exact le_rfl
  · intro j
    refine Fin.addCases (fun j₀ ↦ ?_) (fun l ↦ ?_) j
    · rw [UnitCommitment.rowSum_apply]
      have hsum : ∑ ℓ : Fin N_S, padZeroRows N_Eb X (Fin.castAdd N_Eb j₀) ℓ =
          UnitCommitment.rowSum X j₀ := by
        rw [UnitCommitment.rowSum_apply]
        exact Finset.sum_congr rfl fun ℓ _ ↦ padZeroRows_castAdd N_Eb X j₀ ℓ
      rw [hsum, extCapEOfLink_castAdd]
      exact h.link_cap j₀
    · rw [UnitCommitment.rowSum_apply]
      have hsum : ∑ ℓ : Fin N_S, padZeroRows N_Eb X (Fin.natAdd N_E l) ℓ = 0 :=
        Finset.sum_eq_zero fun ℓ _ ↦ padZeroRows_natAdd N_Eb X l ℓ
      rw [hsum, extCapEOfLink_natAdd]
      exact backupCapEForLink_nonneg N.graph B hcVb e_a l
  · intro i
    refine Fin.addCases (fun i₀ ↦ ?_) (fun b ↦ ?_) i
    · rw [UnitCommitment.rowSum_apply]
      have hsum : ∑ ℓ : Fin N_S,
          (entryAbs (linkDisruptedIncidence N.graph B e_a) * padZeroRows N_Eb X)
            (Fin.castAdd N_Vb i₀) ℓ =
          UnitCommitment.rowSum (entryAbs (incidenceMatrix N.graph) * X) i₀ := by
        rw [UnitCommitment.rowSum_apply]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
        have hbot : ∑ l : Fin N_Eb,
            entryAbs (linkDisruptedIncidence N.graph B e_a)
              (Fin.castAdd N_Vb i₀) (Fin.natAdd N_E l) *
              padZeroRows N_Eb X (Fin.natAdd N_E l) ℓ = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by rw [padZeroRows_natAdd, mul_zero]
        rw [hbot, add_zero]
        refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
        rw [entryAbs_apply, linkDisruptedIncidence_castAdd_castAdd, ← entryAbs_apply,
          padZeroRows_castAdd]
      rw [hsum, extCapVOfLink_castAdd]
      exact h.node_cap i₀
    · rw [UnitCommitment.rowSum_apply]
      have hsum : ∑ ℓ : Fin N_S,
          (entryAbs (linkDisruptedIncidence N.graph B e_a) * padZeroRows N_Eb X)
            (Fin.natAdd N_V b) ℓ = 0 := by
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        rw [Matrix.mul_apply, Fin.sum_univ_add]
        have h1 : ∑ j₀ : Fin N_E,
            entryAbs (linkDisruptedIncidence N.graph B e_a)
              (Fin.natAdd N_V b) (Fin.castAdd N_Eb j₀) *
              padZeroRows N_Eb X (Fin.castAdd N_Eb j₀) ℓ = 0 :=
          Finset.sum_eq_zero fun j₀ _ ↦ by
            rw [entryAbs_apply, linkDisruptedIncidence_natAdd_castAdd, abs_zero, zero_mul]
        have h2 : ∑ l : Fin N_Eb,
            entryAbs (linkDisruptedIncidence N.graph B e_a)
              (Fin.natAdd N_V b) (Fin.natAdd N_E l) *
              padZeroRows N_Eb X (Fin.natAdd N_E l) ℓ = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by rw [padZeroRows_natAdd, mul_zero]
        rw [h1, h2, add_zero]
      rw [hsum, extCapVOfLink_natAdd]
      exact hcVb b
  · ext ℓ
    rw [Pi.neg_apply, ← colSum_eq_transpose_mulVec_onesVec, ← colSum_eq_transpose_mulVec_onesVec,
      colSum_padZeroRows, colSum_padZeroRows, colSum_eq_transpose_mulVec_onesVec,
      colSum_eq_transpose_mulVec_onesVec]
    exact congr_fun h.demand_balance ℓ
  · intro i ℓ
    rw [extDestIndicator_def, padZeroRows_apply, padZeroRows_apply]
    split_ifs
    · exact h.dest_le _ ℓ
    · simp
  · intro i ℓ
    rw [extOrigIndicator_def, padZeroRows_apply, padZeroRows_apply]
    split_ifs
    · exact h.orig_le _ ℓ
    · simp
  · intro i ℓ
    rw [padZeroRows_apply]
    split_ifs
    · exact h.dest_nonneg _ ℓ
    · exact le_rfl
  · intro i ℓ
    rw [padZeroRows_apply]
    split_ifs
    · exact h.orig_nonpos _ ℓ
    · exact le_rfl

/-- Adding backup infrastructure with nonnegative capacities cannot decrease throughput in any
link-disruption scenario. -/
theorem moment_link_throughput_le_ext {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    (e_a : Fin N_E) (k : Fin (N.kE e_a)) {M : ℝ} (hM : 0 ≤ M) :
    (N.moment (.link e_a k)).throughput N.demands M ≤ extLinkThroughput N B cVb e_a k M := by
  rw [MomentaryNetwork.throughput_def, flowLPThroughput_def]
  refine csSup_le
    ⟨0, 0, 0, 0, (MomentaryNetwork.IsFeasible.zero (N.moment_capE_nonneg hN (.link e_a k))
      (N.moment_capV_nonneg hN (.link e_a k)) hM), flowLPObj_zero⟩ ?_
  rintro _ ⟨X, D₁, D₂, hfeas, rfl⟩
  have hfeas' := isExtLinkLPFeasible_padZeroRows_of_moment_link (B := B) hcVb hfeas
  have hle := IsFlowLPFeasible.flowLPObj_le_flowLPThroughput hfeas'
  rw [flowLPObj_def, grandSum_padZeroRows, ← flowLPObj_def] at hle
  exact hle

/-- Any feasible flow `(X, D₁, D₂)` for a node-disrupted moment `(N.moment (.node v_a k))`
remains feasible for the extended network when `cVb ≥ 0`. -/
theorem isExtNodeLPFeasible_of_moment_node {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S}
    {B : BackupInfrastructure N_V N_Vb N_Eb} {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    {v_a : Fin N_V} {k : Fin (N.kV v_a)} {M : ℝ}
    {X : Matrix (Fin N_E) (Fin N_S) ℝ} {D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ}
    (h : (N.moment (.node v_a k)).IsFeasible N.demands M X D₁ D₂) :
    IsExtNodeLPFeasible N B cVb v_a k M X D₁ D₂ := by
  rw [MomentaryNetwork.isFeasible_iff] at h
  rw [isExtNodeLPFeasible_iff]
  refine ⟨h.flow_conservation, h.flow_nonneg, h.link_cap, fun i ↦ ?_, h.demand_balance,
    h.dest_le, h.orig_le, h.dest_nonneg, h.orig_nonpos⟩
  rw [extCapVOfNode_def, Pi.add_apply]
  exact (h.node_cap i).trans (le_add_of_nonneg_right (nodeDisruptedAddCapV_nonneg B hcVb v_a i))

/-- Adding backup infrastructure with nonnegative capacities cannot decrease throughput in any
node-disruption scenario. -/
theorem moment_node_throughput_le_ext {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    (v_a : Fin N_V) (k : Fin (N.kV v_a)) {M : ℝ} (hM : 0 ≤ M) :
    (N.moment (.node v_a k)).throughput N.demands M ≤ extNodeThroughput N B cVb v_a k M := by
  rw [MomentaryNetwork.throughput_def, flowLPThroughput_def]
  refine csSup_le
    ⟨0, 0, 0, 0, (MomentaryNetwork.IsFeasible.zero (N.moment_capE_nonneg hN (.node v_a k))
      (N.moment_capV_nonneg hN (.node v_a k)) hM), flowLPObj_zero⟩ ?_
  rintro _ ⟨X, D₁, D₂, hfeas, rfl⟩
  exact IsFlowLPFeasible.flowLPObj_le_flowLPThroughput
    (isExtNodeLPFeasible_of_moment_node hcVb hfeas)

/-- Scenario-wise throughput monotonicity: for every realization scenario `s`, the extended
network throughput with `cVb ≥ 0` is at least the original momentary throughput. -/
theorem moment_throughput_le_extScenarioThroughput {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    {M : ℝ} (hM : 0 ≤ M) (s : Scenario N.kE N.kV) :
    (N.moment s).throughput N.demands M ≤ extScenarioThroughput N B cVb M s := by
  cases s with
  | undisturbed => exact le_rfl
  | link e_a k => exact moment_link_throughput_le_ext hN B hcVb e_a k hM
  | node v_a k => exact moment_node_throughput_le_ext hN B hcVb v_a k hM

end ExtendedThroughputLP

/-! ### Non-vacuity and disruption-recovery witnesses -/

section Witnesses

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y)

private lemma dist_pt2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [pt2, Fin.sum_univ_two, Real.dist_eq]

private lemma dist_pt2_zero_two : dist (pt2 0 0) (pt2 2 0) = 2 := by
  have hsq : dist (pt2 0 0) (pt2 2 0) ^ 2 = 2 ^ 2 := by
    rw [dist_pt2_sq]; norm_num
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq

private lemma dist_pt2_zero_one : dist (pt2 0 0) (pt2 1 1) = Real.sqrt 2 := by
  have hsq : dist (pt2 0 0) (pt2 1 1) ^ 2 = 2 := by
    rw [dist_pt2_sq]; norm_num
  calc
    dist (pt2 0 0) (pt2 1 1) = Real.sqrt (dist (pt2 0 0) (pt2 1 1) ^ 2) :=
      (Real.sqrt_sq dist_nonneg).symm
    _ = Real.sqrt 2 := by rw [hsq]

private lemma dist_pt2_one_two : dist (pt2 1 1) (pt2 2 0) = Real.sqrt 2 := by
  have hsq : dist (pt2 1 1) (pt2 2 0) ^ 2 = 2 := by
    rw [dist_pt2_sq]; norm_num
  calc
    dist (pt2 1 1) (pt2 2 0) = Real.sqrt (dist (pt2 1 1) (pt2 2 0) ^ 2) :=
      (Real.sqrt_sq dist_nonneg).symm
    _ = Real.sqrt 2 := by rw [hsq]

/-- Concrete backup infrastructure extending `twoNodeNetwork` with 1 backup vertiport at
`(1, 1)` (between `(0, 0)` and `(2, 0)`) and 4 symmetric backup links. -/
noncomputable def twoNodeBackup : BackupInfrastructure 2 1 4 :=
  let pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y)
  { backupTail := fun l ↦
      match l.val with
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨2, by omega⟩
      | 2 => ⟨2, by omega⟩
      | _ => ⟨1, by omega⟩
    backupHead := fun l ↦
      match l.val with
      | 0 => ⟨2, by omega⟩
      | 1 => ⟨0, by omega⟩
      | 2 => ⟨1, by omega⟩
      | _ => ⟨2, by omega⟩
    posV := fun i ↦ if i = 0 then pt 0 0 else pt 2 0
    posVb := fun _ ↦ pt 1 1
    detourLower := 102 / 100
    detourUpper := 15 / 10 }

/-- The concrete `twoNodeBackup` satisfies every condition of `IsValidBackupInfrastructure`. -/
theorem isValidBackupInfrastructure_twoNodeBackup :
    IsValidBackupInfrastructure twoNodeBackup := by
  refine ⟨by norm_num, by norm_num, fun b ↦ ?_, fun l ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases b
    exact ⟨0, ⟨⟨0, by omega⟩, rfl, rfl⟩, ⟨⟨1, by omega⟩, rfl, rfl⟩⟩
  · fin_cases l
    · exact ⟨⟨⟨1, by omega⟩, rfl, rfl⟩, Or.inl ⟨by simp [twoNodeBackup], by simp [twoNodeBackup]⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, rfl, rfl⟩, Or.inr ⟨by simp [twoNodeBackup], by simp [twoNodeBackup]⟩⟩
    · exact ⟨⟨⟨3, by omega⟩, rfl, rfl⟩, Or.inr ⟨by simp [twoNodeBackup], by simp [twoNodeBackup]⟩⟩
    · exact ⟨⟨⟨2, by omega⟩, rfl, rfl⟩, Or.inl ⟨by simp [twoNodeBackup], by simp [twoNodeBackup]⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      simp only [twoNodeBackup, Fin.zero_eta, ↓reduceIte] at hij
      have h0 : WithLp.ofLp (pt2 0 0) 0 = WithLp.ofLp (pt2 2 0) 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.ofLp v 0) hij
      simp [pt2] at h0
    · exfalso
      simp only [twoNodeBackup, Fin.mk_one, one_ne_zero, ↓reduceIte] at hij
      have h0 : WithLp.ofLp (pt2 2 0) 0 = WithLp.ofLp (pt2 0 0) 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.ofLp v 0) hij
      simp [pt2] at h0
    · rfl
  · norm_num [twoNodeBackup]
  · norm_num [twoNodeBackup]

/-- Backup node `0` in `twoNodeBackup` is detour-qualified for original link `0` with detour
ratio `\sqrt{2} \in [1.02, 1.5]`. -/
theorem twoNodeBackup_detour_qualified :
    IsDetourQualified twoNodeNetwork.graph twoNodeBackup 0 0 := by
  have hsrc : twoNodeNetwork.graph.src 0 = 0 := rfl
  have htgt : twoNodeNetwork.graph.tgt 0 = 1 := rfl
  have hpV0 : twoNodeBackup.posV 0 = pt2 0 0 := rfl
  have hpV1 : twoNodeBackup.posV 1 = pt2 2 0 := rfl
  have hpVb : twoNodeBackup.posVb 0 = pt2 1 1 := rfl
  have hlow : twoNodeBackup.detourLower = 102 / 100 := rfl
  have hupp : twoNodeBackup.detourUpper = 15 / 10 := rfl
  refine ⟨⟨⟨0, by omega⟩, rfl, rfl⟩, ⟨⟨2, by omega⟩, rfl, rfl⟩, ?_, ?_⟩
  · rw [detourRatio_def, hsrc, htgt, hpV0, hpV1, hpVb, hlow,
      dist_pt2_zero_one, dist_pt2_one_two, dist_pt2_zero_two, le_div_iff₀ (by norm_num)]
    have hsq : ((102 : ℝ) / 100 * 2) ^ 2 ≤ (Real.sqrt 2 + Real.sqrt 2) ^ 2 := by
      have h2 : (Real.sqrt 2 + Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
      rw [h2, Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  · rw [detourRatio_def, hsrc, htgt, hpV0, hpV1, hpVb, hupp,
      dist_pt2_zero_one, dist_pt2_one_two, dist_pt2_zero_two, div_le_iff₀ (by norm_num)]
    have hsq : (Real.sqrt 2 + Real.sqrt 2) ^ 2 ≤ ((15 : ℝ) / 10 * 2) ^ 2 := by
      have h2 : (Real.sqrt 2 + Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
      rw [h2, Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_of_sq_le_sq hsq (by positivity)

private lemma twoNode_src (j : Fin 2) : twoNodeNetwork.graph.src j = j := rfl

private lemma twoNode_tgt (j : Fin 2) :
    twoNodeNetwork.graph.tgt j = if j = 0 then 1 else 0 := rfl

private lemma twoNode_origin (ℓ : Fin 2) : twoNodeNetwork.demands.origin ℓ = ℓ := rfl

private lemma twoNode_dest (ℓ : Fin 2) :
    twoNodeNetwork.demands.dest ℓ = if ℓ = 0 then 1 else 0 := rfl

private lemma twoNode_capV (i : Fin 2) : twoNodeNetwork.capV i = 10 := rfl

private lemma twoNode_capE (j : Fin 2) : twoNodeNetwork.capE j = 4 := rfl

private lemma twoNode_distCapE (j : Fin 2) (k : Fin (twoNodeNetwork.kE j)) :
    twoNodeNetwork.distCapE j k = if k.val = 0 then 2 else 1 := rfl

private noncomputable def witnessX₀ : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun j ℓ ↦
    if (j = 0 ∧ ℓ = 0) ∨ (j = 1 ∧ ℓ = 1) ∨ (j = 2 ∧ ℓ = 0) ∨ (j = 4 ∧ ℓ = 0) then
      if j = 1 then 4 else 2
    else 0

private noncomputable def witnessD₁' : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i ℓ ↦ if (i = 1 ∧ ℓ = 0) ∨ (i = 0 ∧ ℓ = 1) then 4 else 0

private noncomputable def witnessD₂' : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i ℓ ↦ if (i = 0 ∧ ℓ = 0) ∨ (i = 1 ∧ ℓ = 1) then -4 else 0

/-- Strict disruption recovery witness: when link `0` of `twoNodeNetwork` drops to capacity `2`,
the original network throughput is at most `6`, whereas adding backup capacity `4` at the backup
node restores extended throughput to at least `8`. -/
theorem twoNodeBackup_link_disrupted_strict_improvement :
    let k₀ : Fin (twoNodeNetwork.kE 0) := ⟨0, by decide⟩
    let cVb : Fin 1 → ℝ := fun _ ↦ 4
    (twoNodeNetwork.moment (.link 0 k₀)).throughput twoNodeNetwork.demands 10 ≤ 6 ∧
      8 ≤ extLinkThroughput twoNodeNetwork twoNodeBackup cVb 0 k₀ 10 := by
  intro k₀ cVb
  have hcapE0 : (twoNodeNetwork.moment (.link 0 k₀)).capE 0 = 2 := by
    rw [OriginalNetwork.moment_capE, OriginalNetwork.disturbedCapE_link_apply]
    rfl
  have hcapE1 : (twoNodeNetwork.moment (.link 0 k₀)).capE 1 = 4 := by
    rw [OriginalNetwork.moment_capE, OriginalNetwork.disturbedCapE_link_apply]
    simp only [one_ne_zero, ↓reduceIte]
    rfl
  constructor
  · rw [MomentaryNetwork.throughput_def, flowLPThroughput_def]
    refine csSup_le
      ⟨0, 0, 0, 0, MomentaryNetwork.IsFeasible.zero
        (twoNodeNetwork.moment_capE_nonneg isValidDisturbedNetwork_twoNodeNetwork (.link 0 k₀))
        (twoNodeNetwork.moment_capV_nonneg isValidDisturbedNetwork_twoNodeNetwork (.link 0 k₀))
        (by norm_num), flowLPObj_zero⟩ ?_
    rintro _ ⟨X, D₁, D₂, hfeas, rfl⟩
    rw [isFlowLPFeasible_iff] at hfeas
    have hcons00 : (incidenceMatrix (twoNodeNetwork.moment (.link 0 k₀)).graph * X) 0 0 =
        (D₁ + D₂) 0 0 := by rw [hfeas.1]
    have hcons11 : (incidenceMatrix (twoNodeNetwork.moment (.link 0 k₀)).graph * X) 1 1 =
        (D₁ + D₂) 1 1 := by rw [hfeas.1]
    rw [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two] at hcons00 hcons11
    simp only [OriginalNetwork.moment_graph, incidenceMatrix_apply, twoNode_src, twoNode_tgt,
      zero_ne_one, one_ne_zero, ↓reduceIte, neg_one_mul, one_mul] at hcons00 hcons11
    have hd00 : destIndicator twoNodeNetwork.demands 0 0 * 10 = 0 := by
      simp [destIndicator_apply, twoNode_dest]
    have hd11 : destIndicator twoNodeNetwork.demands 1 1 * 10 = 0 := by
      simp [destIndicator_apply, twoNode_dest]
    have ho10 : -(origIndicator twoNodeNetwork.demands 1 0 * 10) = 0 := by
      simp [origIndicator_apply, twoNode_origin]
    have ho01 : -(origIndicator twoNodeNetwork.demands 0 1 * 10) = 0 := by
      simp [origIndicator_apply, twoNode_origin]
    have hD1_00 : D₁ 0 0 = 0 := by
      have hle := hfeas.2.2.2.2.2.1 0 0
      rw [hd00] at hle
      exact le_antisymm hle (hfeas.2.2.2.2.2.2.2.1 0 0)
    have hD1_11 : D₁ 1 1 = 0 := by
      have hle := hfeas.2.2.2.2.2.1 1 1
      rw [hd11] at hle
      exact le_antisymm hle (hfeas.2.2.2.2.2.2.2.1 1 1)
    have hD2_00 : D₂ 0 0 = -X 0 0 + X 1 0 := by linarith
    have hD2_11 : D₂ 1 1 = X 0 1 - X 1 1 := by linarith
    have hbal0 := congr_fun hfeas.2.2.2.2.1 0
    have hbal1 := congr_fun hfeas.2.2.2.2.1 1
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, onesVec_apply,
      Fin.sum_univ_two, mul_one, hD1_00, hD1_11, zero_add, add_zero] at hbal0 hbal1
    have hD2_10 : D₂ 1 0 = 0 := by
      have hge := hfeas.2.2.2.2.2.2.1 1 0
      rw [ho10] at hge
      exact le_antisymm (hfeas.2.2.2.2.2.2.2.2 1 0) (by linarith)
    have hD2_01 : D₂ 0 1 = 0 := by
      have hge := hfeas.2.2.2.2.2.2.1 0 1
      rw [ho01] at hge
      exact le_antisymm (hfeas.2.2.2.2.2.2.2.2 0 1) (by linarith)
    rw [hD2_10, hD2_00, add_zero] at hbal0
    rw [hD2_01, hD2_11, zero_add] at hbal1
    have hcap0 := hfeas.2.2.1 0
    have hcap1 := hfeas.2.2.1 1
    rw [UnitCommitment.rowSum_apply, Fin.sum_univ_two, hcapE0] at hcap0
    rw [UnitCommitment.rowSum_apply, Fin.sum_univ_two, hcapE1] at hcap1
    have hX10 : 0 ≤ X 1 0 := hfeas.2.1 1 0
    have hX01 : 0 ≤ X 0 1 := hfeas.2.1 0 1
    rw [flowLPObj_def, UnitCommitment.grandSum_def]
    simp only [Fin.sum_univ_two, hD1_00, hD1_11, zero_add, add_zero]
    linarith
  · have hfeas' :
        IsExtLinkLPFeasible twoNodeNetwork twoNodeBackup cVb 0 k₀ 10
          witnessX₀ witnessD₁' witnessD₂' := by
      rw [isExtLinkLPFeasible_iff, isFlowLPFeasible_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext i ℓ
        fin_cases i <;> fin_cases ℓ <;>
          simp [Matrix.mul_apply, Fin.sum_univ_six, linkDisruptedIncidence_apply,
            Fin.addCases, incidenceMatrix_apply, twoNode_src, twoNode_tgt, twoNodeBackup,
            witnessX₀, witnessD₁', witnessD₂'] <;> norm_num
      · intro j ℓ
        fin_cases j <;> fin_cases ℓ <;> simp [witnessX₀]
      · intro j
        refine Fin.addCases (fun j₀ ↦ ?_) (fun l ↦ ?_) j
        · simp only [extCapEOfLink_castAdd]
          fin_cases j₀
          · simp [UnitCommitment.rowSum_apply, witnessX₀, twoNode_distCapE]; norm_num
          · simp [UnitCommitment.rowSum_apply, witnessX₀, twoNode_capE]
        · simp only [extCapEOfLink_natAdd, backupCapEForLink_apply, linkDisruptedBackupBot_apply,
            twoNode_src, twoNode_tgt]
          fin_cases l <;>
            simp [UnitCommitment.rowSum_apply, witnessX₀, twoNodeBackup, cVb] <;> norm_num
      · intro i
        refine Fin.addCases (fun i₀ ↦ ?_) (fun b ↦ ?_) i
        · simp only [extCapVOfLink_castAdd, twoNode_capV]
          fin_cases i₀ <;>
            simp [UnitCommitment.rowSum_apply, Matrix.mul_apply, Fin.sum_univ_two,
              Fin.sum_univ_six, entryAbs_apply, linkDisruptedIncidence_apply, Fin.addCases,
              incidenceMatrix_apply, twoNode_src, twoNode_tgt, twoNodeBackup, witnessX₀] <;>
            norm_num
        · simp only [extCapVOfLink_natAdd]
          fin_cases b
          simp [UnitCommitment.rowSum_apply, Matrix.mul_apply, Fin.sum_univ_two,
            Fin.sum_univ_six, entryAbs_apply, linkDisruptedIncidence_apply, Fin.addCases,
            twoNode_src, twoNode_tgt, twoNodeBackup, witnessX₀, cVb]
          norm_num
      · ext ℓ
        rw [Pi.neg_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_three]
        fin_cases ℓ <;> simp [onesVec_apply, witnessD₁', witnessD₂']
      · intro i ℓ
        simp only [extDestIndicator_def, padZeroRows_apply, destIndicator_apply, twoNode_dest]
        fin_cases i <;> fin_cases ℓ <;> simp [witnessD₁'] <;> norm_num
      · intro i ℓ
        simp only [extOrigIndicator_def, padZeroRows_apply, origIndicator_apply, twoNode_origin]
        fin_cases i <;> fin_cases ℓ <;> simp [witnessD₂'] <;> norm_num
      · intro i ℓ
        fin_cases i <;> fin_cases ℓ <;> simp [witnessD₁']
      · intro i ℓ
        fin_cases i <;> fin_cases ℓ <;> simp [witnessD₂']
    have hobj : flowLPObj witnessD₁' = 8 := by
      rw [flowLPObj_def, UnitCommitment.grandSum_def]
      simp [witnessD₁', Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num
    have hle := IsFlowLPFeasible.flowLPObj_le_flowLPThroughput hfeas'
    rw [extLinkThroughput_def]
    linarith

/-- Negative separation witness: a backup link connecting two original nodes violates
`IsValidBackupInfrastructure`. -/
theorem not_isValidBackupInfrastructure_origToOrig :
    ¬ IsValidBackupInfrastructure (N_Eb := 4)
      { twoNodeBackup with
        backupTail := fun _ ↦ ⟨0, by omega⟩, backupHead := fun _ ↦ ⟨1, by omega⟩ } := by
  intro h
  rcases h.bipartite_link ⟨0, by omega⟩ with ⟨_, hge⟩ | ⟨hge, _⟩ <;> simp at hge

end Witnesses

end Papers.arxiv_2306_05581
