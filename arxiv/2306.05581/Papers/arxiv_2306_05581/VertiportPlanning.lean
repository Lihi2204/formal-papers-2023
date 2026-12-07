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

public import Papers.arxiv_2306_05581.ExtendedNetwork
public import Papers.arxiv_2306_05581.VertiportSelection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Backup Vertiport Planning: Bi-Level and Bilinear Formulations

Formalization of the bi-level and bilinear formulations and exact equivalence and attainment
theorems from Section 4.1 (`\label{sec:selection}`–`\label{sec:method}`) of Wei, Gao, Clarke, and
Topcu (`arXiv:2306.05581v2`). Candidate vertiport options, design matrices, and budget
constraints live in `Papers.arxiv_2306_05581.VertiportSelection`.

## Main declarations

- **Expected throughput and bi-level problem**:
  `Papers.arxiv_2306_05581.scenarioProb`,
  `Papers.arxiv_2306_05581.expectedOrigThroughput`,
  `Papers.arxiv_2306_05581.expectedExtThroughput`,
  `Papers.arxiv_2306_05581.expectedOrigThroughput_le_expectedExtThroughput`,
  `Papers.arxiv_2306_05581.expectedExtThroughput_eq_of_largeM`,
  `Papers.arxiv_2306_05581.expectedExtThroughput_zero`,
  `Papers.arxiv_2306_05581.bilevelObj`, `Papers.arxiv_2306_05581.IsBilevelFeasible`,
  `Papers.arxiv_2306_05581.IsBilevelOptimal`,
  `Papers.arxiv_2306_05581.exists_isBilevelOptimal`.
- **Bilinear reformulation**:
  `Papers.arxiv_2306_05581.ExtLinkSol`, `Papers.arxiv_2306_05581.ExtNodeSol`,
  `Papers.arxiv_2306_05581.BilinearSol`, `Papers.arxiv_2306_05581.IsBilinearFeasible`,
  `Papers.arxiv_2306_05581.bilinearObj`, `Papers.arxiv_2306_05581.IsBilinearOptimal`,
  `Papers.arxiv_2306_05581.isBilinearOptimal_iff_isBilevelOptimal`,
  `Papers.arxiv_2306_05581.isBilevelOptimal_iff_exists_bilinearOptimal`.

## Source correspondence

Corresponds to `main_TRB.tex` (Section 4.1):

- Section 4.1, `\label{eq:obj_exp}`–`\label{eq:obj_split}`:
  `expectedExtThroughput`, `bilevelObj`, `IsBilevelOptimal`, `ExtLinkSol`, `ExtNodeSol`,
  `BilinearSol`, `IsBilinearFeasible`, `bilinearObj`, `IsBilinearOptimal`,
  `isBilinearOptimal_iff_isBilevelOptimal`. Note that `\eqref{eq:budget}`, `\eqref{eq:obj}`, and
  `\eqref{eq:obj_split}` write `\mathbf{1}_{N_S}^T (Z \odot F) \mathbf{1}_{K_Z}` where dimension
  compatibility with `Z \odot F \in \mathbb{R}^{N_{\mathcal{V}^b} \times K_Z}` requires
  `\mathbf{1}_{N_{\mathcal{V}^b}}^T (Z \odot F) \mathbf{1}_{K_Z}` (`designConstructionCost`).

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Expected throughput and bi-level design optimization -/

section BilevelProblem

/-- Probability weight assigned to each realization scenario `s : Scenario N.kE N.kV`:
`1 - P_{\mathrm{dis}}` when undisturbed, `p_{e_i, k}` on link disruptions, and `p_{v_j, k}`
on node disruptions. -/
def scenarioProb {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (s : Scenario N.kE N.kV) : ℝ :=
  match s with
  | .undisturbed => undisturbedNetProb N
  | .link i k => N.probE i k
  | .node j k => N.probV j k

lemma scenarioProb_def {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (s : Scenario N.kE N.kV) :
    scenarioProb N s =
      match s with
      | .undisturbed => undisturbedNetProb N
      | .link i k => N.probE i k
      | .node j k => N.probV j k := rfl

@[simp]
lemma scenarioProb_undisturbed {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) :
    scenarioProb N .undisturbed = undisturbedNetProb N := rfl

@[simp]
lemma scenarioProb_link {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (i : Fin N_E) (k : Fin (N.kE i)) :
    scenarioProb N (.link i k) = N.probE i k := rfl

@[simp]
lemma scenarioProb_node {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (j : Fin N_V) (k : Fin (N.kV j)) :
    scenarioProb N (.node j k) = N.probV j k := rfl

theorem scenarioProb_nonneg {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (s : Scenario N.kE N.kV) :
    0 ≤ scenarioProb N s := by
  cases s with
  | undisturbed => exact undisturbedNetProb_nonneg hN
  | link i k => exact hN.probE_nonneg i k
  | node j k => exact hN.probV_nonneg j k

theorem sum_scenarioProb_eq_one {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) :
    ∑ s : Scenario N.kE N.kV, scenarioProb N s = 1 := by
  rw [sum_scenario]
  simp only [scenarioProb_undisturbed, scenarioProb_link, scenarioProb_node,
    undisturbedNetProb_def]
  linarith [hN.sum_prob_eq_probDis]

/-- Expected throughput `\mathbb{E}[S^*(\mathcal{N}(ev, k))]` of the original risk-aware
network across all undisturbed and single-element disruption scenarios. -/
noncomputable def expectedOrigThroughput {N_V N_E N_S : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (M : ℝ) : ℝ :=
  ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
      (N.moment (.link i k)).throughput N.demands M * N.probE i k +
    ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
      (N.moment (.node j k)).throughput N.demands M * N.probV j k +
    undisturbedNetProb N * (N.moment .undisturbed).throughput N.demands M

lemma expectedOrigThroughput_def {N_V N_E N_S : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (M : ℝ) :
    expectedOrigThroughput N M =
      ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
          (N.moment (.link i k)).throughput N.demands M * N.probE i k +
        ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
          (N.moment (.node j k)).throughput N.demands M * N.probV j k +
        undisturbedNetProb N * (N.moment .undisturbed).throughput N.demands M := rfl

theorem expectedOrigThroughput_eq_sum_scenario {N_V N_E N_S : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (M : ℝ) :
    expectedOrigThroughput N M =
      ∑ s : Scenario N.kE N.kV, (N.moment s).throughput N.demands M * scenarioProb N s := by
  rw [expectedOrigThroughput_def, sum_scenario]
  simp only [scenarioProb_undisturbed, scenarioProb_link, scenarioProb_node]
  ring

theorem expectedOrigThroughput_nonneg {N_V N_E N_S : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ expectedOrigThroughput N M := by
  rw [expectedOrigThroughput_eq_sum_scenario]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg (N.moment_throughput_nonneg hN s hM) (scenarioProb_nonneg hN s)

/-- Expected throughput `\mathbb{E}[S^*(\mathcal{N}^{ext}(ev, k))]` of the extended network
with backup node capacities `cVb`. -/
noncomputable def expectedExtThroughput {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) : ℝ :=
  ∑ i : Fin N_E, ∑ k : Fin (N.kE i), extLinkThroughput N B cVb i k M * N.probE i k +
    ∑ j : Fin N_V, ∑ k : Fin (N.kV j), extNodeThroughput N B cVb j k M * N.probV j k +
    undisturbedNetProb N * (N.moment .undisturbed).throughput N.demands M

lemma expectedExtThroughput_def {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) :
    expectedExtThroughput N B cVb M =
      ∑ i : Fin N_E, ∑ k : Fin (N.kE i), extLinkThroughput N B cVb i k M * N.probE i k +
        ∑ j : Fin N_V, ∑ k : Fin (N.kV j), extNodeThroughput N B cVb j k M * N.probV j k +
        undisturbedNetProb N * (N.moment .undisturbed).throughput N.demands M := rfl

theorem expectedExtThroughput_eq_sum_scenario {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) :
    expectedExtThroughput N B cVb M =
      ∑ s : Scenario N.kE N.kV, extScenarioThroughput N B cVb M s * scenarioProb N s := by
  rw [expectedExtThroughput_def, sum_scenario]
  simp only [extScenarioThroughput_undisturbed, extScenarioThroughput_link,
    extScenarioThroughput_node, scenarioProb_undisturbed, scenarioProb_link, scenarioProb_node]
  ring

theorem expectedExtThroughput_nonneg {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ expectedExtThroughput N B cVb M := by
  rw [expectedExtThroughput_eq_sum_scenario]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg (extScenarioThroughput_nonneg hN B hcVb hM s) (scenarioProb_nonneg hN s)

/-- Expected throughput monotonicity: adding backup vertiports with nonnegative capacities
never decreases expected network throughput. -/
theorem expectedOrigThroughput_le_expectedExtThroughput {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    {M : ℝ} (hM : 0 ≤ M) :
    expectedOrigThroughput N M ≤ expectedExtThroughput N B cVb M := by
  rw [expectedOrigThroughput_eq_sum_scenario, expectedExtThroughput_eq_sum_scenario]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
    (moment_throughput_le_extScenarioThroughput hN B hcVb hM s) (scenarioProb_nonneg hN s)

/-- Large-`M` invariance of `expectedExtThroughput` when `M₁, M₂` dominate `N.capV i + ∑ b, cVb b`
at every original node `i`. -/
theorem expectedExtThroughput_eq_of_largeM {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    {M₁ M₂ : ℝ} (hM₁ : ∀ i : Fin N_V, N.capV i + ∑ b, cVb b ≤ M₁)
    (hM₂ : ∀ i : Fin N_V, N.capV i + ∑ b, cVb b ≤ M₂) :
    expectedExtThroughput N B cVb M₁ = expectedExtThroughput N B cVb M₂ := by
  rw [expectedExtThroughput_eq_sum_scenario, expectedExtThroughput_eq_sum_scenario]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [extScenarioThroughput_eq_of_largeM hN B hcVb hM₁ hM₂ s]

/-- With zero backup capacity (`cVb = 0`), node-disrupted extended throughput equals the
original node-disrupted momentary throughput. -/
theorem extNodeThroughput_zero {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (v_a : Fin N_V) (k : Fin (N.kV v_a)) (M : ℝ) :
    extNodeThroughput N B 0 v_a k M = (N.moment (.node v_a k)).throughput N.demands M := by
  have hcapV : extCapVOfNode N B 0 v_a k = (N.moment (.node v_a k)).capV := by
    ext i
    rw [extCapVOfNode_def, Pi.add_apply, nodeDisruptedAddCapV_apply, Matrix.mulVec_zero,
      Pi.zero_apply, mul_zero, add_zero, OriginalNetwork.moment_capV]
  rw [extNodeThroughput_def, MomentaryNetwork.throughput_def, hcapV,
    OriginalNetwork.moment_graph, OriginalNetwork.moment_capE, OriginalNetwork.disturbedCapE_node]

/-- With zero backup capacity (`cVb = 0`), link-disrupted extended throughput equals the
original link-disrupted momentary throughput for `0 ≤ M`. -/
theorem extLinkThroughput_zero {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e_a : Fin N_E) (k : Fin (N.kE e_a)) {M : ℝ} (hM : 0 ≤ M) :
    extLinkThroughput N B 0 e_a k M = (N.moment (.link e_a k)).throughput N.demands M := by
  apply le_antisymm _ (moment_link_throughput_le_ext hN B (fun _ ↦ le_rfl) e_a k hM)
  rw [extLinkThroughput_def, flowLPThroughput_def]
  refine csSup_le
    ⟨0, 0, 0, 0, isFlowLPFeasible_zero (extCapEOfLink_nonneg hN B (fun _ ↦ le_rfl) e_a k)
      (extCapVOfLink_nonneg hN (fun _ ↦ le_rfl))
      (fun i ℓ ↦ by
        rw [extDestIndicator_def, padZeroRows_apply]
        split_ifs
        · exact mul_nonneg (destIndicator_nonneg N.demands _ ℓ) hM
        · simp)
      (fun i ℓ ↦ by
        rw [extOrigIndicator_def, padZeroRows_apply]
        split_ifs
        · exact mul_nonpos_of_nonpos_of_nonneg (origIndicator_nonpos N.demands _ ℓ) hM
        · simp), flowLPObj_zero⟩ ?_
  rintro _ ⟨X', D₁', D₂', hfeas, rfl⟩
  have hX'_bot : ∀ l : Fin N_Eb, ∀ ℓ : Fin N_S, X' (Fin.natAdd N_E l) ℓ = 0 := by
    intro l ℓ
    have hcap := hfeas.link_cap (Fin.natAdd N_E l)
    rw [extCapEOfLink_natAdd, backupCapEForLink_apply] at hcap
    have hsum0 : ∑ b : Fin N_Vb, |linkDisruptedBackupBot N.graph B e_a b l| * (0 : ℝ) =
        0 := by simp
    rw [hsum0, UnitCommitment.rowSum_apply] at hcap
    have hle : X' (Fin.natAdd N_E l) ℓ ≤ ∑ ℓ' : Fin N_S, X' (Fin.natAdd N_E l) ℓ' :=
      Finset.single_le_sum (fun ℓ' _ ↦ hfeas.flow_nonneg (Fin.natAdd N_E l) ℓ')
        (Finset.mem_univ ℓ)
    exact le_antisymm (hle.trans hcap) (hfeas.flow_nonneg (Fin.natAdd N_E l) ℓ)
  have hD₁'_bot : ∀ b : Fin N_Vb, ∀ ℓ : Fin N_S, D₁' (Fin.natAdd N_V b) ℓ = 0 := by
    intro b ℓ
    have hle := hfeas.dest_le (Fin.natAdd N_V b) ℓ
    rw [extDestIndicator_def, padZeroRows_natAdd, zero_mul] at hle
    exact le_antisymm hle (hfeas.dest_nonneg (Fin.natAdd N_V b) ℓ)
  have hD₂'_bot : ∀ b : Fin N_Vb, ∀ ℓ : Fin N_S, D₂' (Fin.natAdd N_V b) ℓ = 0 := by
    intro b ℓ
    have hge := hfeas.orig_le (Fin.natAdd N_V b) ℓ
    rw [extOrigIndicator_def, padZeroRows_natAdd, zero_mul, neg_zero] at hge
    exact le_antisymm (hfeas.orig_nonpos (Fin.natAdd N_V b) ℓ) (by linarith)
  let X₀ : Matrix (Fin N_E) (Fin N_S) ℝ := Matrix.of fun j₀ ℓ ↦ X' (Fin.castAdd N_Eb j₀) ℓ
  let D₁₀ : Matrix (Fin N_V) (Fin N_S) ℝ := Matrix.of fun i₀ ℓ ↦ D₁' (Fin.castAdd N_Vb i₀) ℓ
  let D₂₀ : Matrix (Fin N_V) (Fin N_S) ℝ := Matrix.of fun i₀ ℓ ↦ D₂' (Fin.castAdd N_Vb i₀) ℓ
  have hfeas₀ : (N.moment (.link e_a k)).IsFeasible N.demands M X₀ D₁₀ D₂₀ := by
    rw [MomentaryNetwork.isFeasible_iff, isFlowLPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i₀ ℓ
      have hfc_at : (linkDisruptedIncidence N.graph B e_a * X') (Fin.castAdd N_Vb i₀) ℓ =
          D₁' (Fin.castAdd N_Vb i₀) ℓ + D₂' (Fin.castAdd N_Vb i₀) ℓ := by
        rw [hfeas.flow_conservation]; rfl
      rw [OriginalNetwork.moment_graph, Matrix.mul_apply]
      rw [Matrix.mul_apply, Fin.sum_univ_add] at hfc_at
      have hbot : ∑ l : Fin N_Eb,
          linkDisruptedIncidence N.graph B e_a (Fin.castAdd N_Vb i₀) (Fin.natAdd N_E l) *
            X' (Fin.natAdd N_E l) ℓ = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [hX'_bot l ℓ, mul_zero]
      rw [hbot, add_zero] at hfc_at
      have htop : ∑ j₀ : Fin N_E,
          linkDisruptedIncidence N.graph B e_a (Fin.castAdd N_Vb i₀) (Fin.castAdd N_Eb j₀) *
            X' (Fin.castAdd N_Eb j₀) ℓ =
          ∑ j₀ : Fin N_E, incidenceMatrix N.graph i₀ j₀ * X₀ j₀ ℓ :=
        Finset.sum_congr rfl fun j₀ _ ↦ by
          rw [linkDisruptedIncidence_castAdd_castAdd]; rfl
      rw [← htop, hfc_at]; rfl
    · intro j₀ ℓ
      exact hfeas.flow_nonneg (Fin.castAdd N_Eb j₀) ℓ
    · intro j₀
      have hcap := hfeas.link_cap (Fin.castAdd N_Eb j₀)
      rw [extCapEOfLink_castAdd, ← OriginalNetwork.moment_capE N (.link e_a k)] at hcap
      simpa [UnitCommitment.rowSum_apply, X₀] using hcap
    · intro i₀
      have hcap := hfeas.node_cap (Fin.castAdd N_Vb i₀)
      rw [extCapVOfLink_castAdd, ← OriginalNetwork.disturbedCapV_link N e_a k,
        ← OriginalNetwork.moment_capV N (.link e_a k)] at hcap
      have hrow : UnitCommitment.rowSum
          (entryAbs (incidenceMatrix (N.moment (.link e_a k)).graph) * X₀) i₀ =
          UnitCommitment.rowSum (entryAbs (linkDisruptedIncidence N.graph B e_a) * X')
            (Fin.castAdd N_Vb i₀) := by
        simp only [UnitCommitment.rowSum_apply, Matrix.mul_apply, Fin.sum_univ_add]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hbot : ∑ l : Fin N_Eb,
            entryAbs (linkDisruptedIncidence N.graph B e_a)
              (Fin.castAdd N_Vb i₀) (Fin.natAdd N_E l) *
              X' (Fin.natAdd N_E l) ℓ = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by rw [hX'_bot l ℓ, mul_zero]
        rw [hbot, add_zero]
        refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
        rw [OriginalNetwork.moment_graph, entryAbs_apply, entryAbs_apply,
          linkDisruptedIncidence_castAdd_castAdd]; rfl
      rw [hrow]
      exact hcap
    · ext ℓ
      have hbal := congr_fun hfeas.demand_balance ℓ
      simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, onesVec_apply,
        mul_one, Fin.sum_univ_add] at hbal ⊢
      have hb1 : ∑ b : Fin N_Vb, D₁' (Fin.natAdd N_V b) ℓ = 0 :=
        Finset.sum_eq_zero fun b _ ↦ hD₁'_bot b ℓ
      have hb2 : ∑ b : Fin N_Vb, D₂' (Fin.natAdd N_V b) ℓ = 0 :=
        Finset.sum_eq_zero fun b _ ↦ hD₂'_bot b ℓ
      rw [hb1, hb2, add_zero, add_zero] at hbal
      exact hbal
    · intro i₀ ℓ
      have hle := hfeas.dest_le (Fin.castAdd N_Vb i₀) ℓ
      rw [extDestIndicator_def, padZeroRows_castAdd] at hle
      exact hle
    · intro i₀ ℓ
      have hle := hfeas.orig_le (Fin.castAdd N_Vb i₀) ℓ
      rw [extOrigIndicator_def, padZeroRows_castAdd] at hle
      exact hle
    · intro i₀ ℓ
      exact hfeas.dest_nonneg (Fin.castAdd N_Vb i₀) ℓ
    · intro i₀ ℓ
      exact hfeas.orig_nonpos (Fin.castAdd N_Vb i₀) ℓ
  have hobj_eq : flowLPObj D₁' = flowLPObj D₁₀ := by
    rw [flowLPObj_def, flowLPObj_def, UnitCommitment.grandSum_def, UnitCommitment.grandSum_def,
      Fin.sum_univ_add]
    have hb1 : ∑ b : Fin N_Vb, ∑ ℓ : Fin N_S, D₁' (Fin.natAdd N_V b) ℓ = 0 :=
      Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ hD₁'_bot b ℓ
    rw [hb1, add_zero]
    rfl
  rw [hobj_eq]
  exact IsFlowLPFeasible.flowLPObj_le_flowLPThroughput hfeas₀

/-- With zero backup capacity (`cVb = 0`), expected extended throughput equals expected
original throughput for `0 ≤ M`. -/
theorem expectedExtThroughput_zero {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {M : ℝ} (hM : 0 ≤ M) :
    expectedExtThroughput N B 0 M = expectedOrigThroughput N M := by
  rw [expectedExtThroughput_def, expectedOrigThroughput_def]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [extLinkThroughput_zero hN B i k hM]
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [extNodeThroughput_zero N B j k M]

/-- Bi-level backup vertiport planning objective `\mathbb{E}[S^*(\mathcal{N}^{ext}(ev, k))] -
w \mathbf{1}_{N_{\mathcal{V}^b}}^T (Z \odot F) \mathbf{1}_{K_Z}`. -/
noncomputable def bilevelObj {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w M : ℝ)
    (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) : ℝ :=
  expectedExtThroughput N B (selectedBackupCapV C_all Z) M -
    w * designConstructionCost Z F

lemma bilevelObj_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w M : ℝ)
    (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    bilevelObj N B C_all F w M Z =
      expectedExtThroughput N B (selectedBackupCapV C_all Z) M -
        w * designConstructionCost Z F := rfl

/-- Feasible design predicate for the bi-level vertiport planning problem. -/
def IsBilevelFeasible {N_Vb K_Z : ℕ}
    (F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget : ℝ)
    (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) : Prop :=
  IsValidDesignMatrix Z ∧ IsBudgetFeasible Z F budget

lemma isBilevelFeasible_def {N_Vb K_Z : ℕ}
    (F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget : ℝ)
    (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    IsBilevelFeasible F budget Z = (IsValidDesignMatrix Z ∧ IsBudgetFeasible Z F budget) := rfl

lemma isBilevelFeasible_iff {N_Vb K_Z : ℕ}
    (F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget : ℝ)
    (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    IsBilevelFeasible F budget Z ↔ IsValidDesignMatrix Z ∧ IsBudgetFeasible Z F budget := Iff.rfl

/-- Optimality predicate for a design matrix `Z` in the bi-level vertiport planning problem. -/
def IsBilevelOptimal {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w budget M : ℝ)
    (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) : Prop :=
  IsBilevelFeasible F budget Z ∧
    ∀ Z', IsBilevelFeasible F budget Z' →
      bilevelObj N B C_all F w M Z' ≤ bilevelObj N B C_all F w M Z

lemma isBilevelOptimal_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w budget M : ℝ)
    (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    IsBilevelOptimal N B C_all F w budget M Z =
      (IsBilevelFeasible F budget Z ∧
        ∀ Z', IsBilevelFeasible F budget Z' →
          bilevelObj N B C_all F w M Z' ≤ bilevelObj N B C_all F w M Z) := rfl

lemma isBilevelOptimal_iff {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w budget M : ℝ)
    (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    IsBilevelOptimal N B C_all F w budget M Z ↔
      IsBilevelFeasible F budget Z ∧
        ∀ Z', IsBilevelFeasible F budget Z' →
          bilevelObj N B C_all F w M Z' ≤ bilevelObj N B C_all F w M Z := Iff.rfl

/-- Existence of an optimal design matrix `Z^*` for the bi-level problem whenever options are
valid and `0 ≤ budget`. -/
theorem exists_isBilevelOptimal {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ} (hOpt : IsValidVertiportOptions C_all F)
    (w : ℝ) {budget : ℝ} (hbudget : 0 ≤ budget) (M : ℝ) :
    ∃ Z, IsBilevelOptimal N B C_all F w budget M Z :=
  UnitCommitment.exists_max_of_finite_binary
    (P := IsBilevelFeasible F budget) (fun _ h ↦ h.1.1)
    ⟨zeroOptionDesign N_Vb K_Z,
      zeroOptionDesign_isValidDesignMatrix N_Vb (Nat.zero_lt_of_lt hOpt.one_lt_options),
      isBudgetFeasible_zeroOptionDesign (fun b m hm ↦ (hOpt.zero_eq b m hm).2) hbudget⟩
    (bilevelObj N B C_all F w M)

end BilevelProblem

/-! ### Bilinear MIP reformulation -/

section BilinearReformulation

/-- Scenario primal–dual solution bundle `u(e, k)` for a link disruption. -/
@[ext]
structure ExtLinkSol (N_V N_E N_S N_Vb N_Eb : ℕ) where
  /-- Extended link flow matrix
  `X'(e, k) \in \mathbb{R}^{(N_{\mathcal{E}} + N_{\mathcal{E}^b}) \times N_S}`. -/
  flow : Matrix (Fin (N_E + N_Eb)) (Fin N_S) ℝ
  /-- Extended fulfilled demand matrix `D_1'(e, k)`. -/
  fulfilled : Matrix (Fin (N_V + N_Vb)) (Fin N_S) ℝ
  /-- Extended unfulfilled demand matrix `D_2'(e, k)`. -/
  unfulfilled : Matrix (Fin (N_V + N_Vb)) (Fin N_S) ℝ
  /-- Dual variables `(U_1', \dots, U_6', \vec{h}_1', \vec{h}_2', \vec{h}_3')`. -/
  dual : FlowLPDual (N_V + N_Vb) (N_E + N_Eb) N_S

/-- Scenario primal–dual solution bundle `u(v, k)` for a node disruption. -/
@[ext]
structure ExtNodeSol (N_V N_E N_S : ℕ) where
  /-- Link flow matrix `X'(v, k) \in \mathbb{R}^{N_{\mathcal{E}} \times N_S}`. -/
  flow : Matrix (Fin N_E) (Fin N_S) ℝ
  /-- Fulfilled demand matrix `D_1'(v, k)`. -/
  fulfilled : Matrix (Fin N_V) (Fin N_S) ℝ
  /-- Unfulfilled demand matrix `D_2'(v, k)`. -/
  unfulfilled : Matrix (Fin N_V) (Fin N_S) ℝ
  /-- Dual variables `(U_1', \dots, U_6', \vec{h}_1', \vec{h}_2', \vec{h}_3')`. -/
  dual : FlowLPDual N_V N_E N_S

/-- Full decision bundle `(Z, \mathcal{U})` for the bilinear program. -/
@[ext]
structure BilinearSol {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ)
    (N_S N_Vb N_Eb K_Z : ℕ) where
  /-- Capacity-selecting binary decision matrix `Z`. -/
  design : Matrix (Fin N_Vb) (Fin K_Z) ℝ
  /-- Primal–dual solutions `u(e_i, k)` for all link-disruption scenarios. -/
  linkSol : ∀ i : Fin N_E, Fin (kE i) → ExtLinkSol N_V N_E N_S N_Vb N_Eb
  /-- Primal–dual solutions `u(v_j, k)` for all node-disruption scenarios. -/
  nodeSol : ∀ j : Fin N_V, Fin (kV j) → ExtNodeSol N_V N_E N_S

/-- Feasibility predicate for the single-level bilinear program. -/
def IsBilinearFeasible {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget M : ℝ)
    (sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z) : Prop :=
  let cVb := selectedBackupCapV C_all sol.design
  IsValidDesignMatrix sol.design ∧
    IsBudgetFeasible sol.design F budget ∧
    (∀ i : Fin N_E, ∀ k : Fin (N.kE i),
      let u := sol.linkSol i k
      IsExtLinkLPFeasible N B cVb i k M u.flow u.fulfilled u.unfulfilled ∧
        IsFlowLPDualFeasible (linkDisruptedIncidence N.graph B i) u.dual ∧
        flowLPObj u.fulfilled =
          flowLPDualObj (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
            (extCapEOfLink N B cVb i k) (extCapVOfLink N cVb) M u.dual) ∧
    (∀ j : Fin N_V, ∀ k : Fin (N.kV j),
      let u := sol.nodeSol j k
      IsExtNodeLPFeasible N B cVb j k M u.flow u.fulfilled u.unfulfilled ∧
        IsFlowLPDualFeasible (incidenceMatrix N.graph) u.dual ∧
        flowLPObj u.fulfilled =
          flowLPDualObj (destIndicator N.demands) (origIndicator N.demands)
            N.capE (extCapVOfNode N B cVb j k) M u.dual)

lemma isBilinearFeasible_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget M : ℝ)
    (sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z) :
    IsBilinearFeasible N B C_all F budget M sol =
      (let cVb := selectedBackupCapV C_all sol.design
      IsValidDesignMatrix sol.design ∧
        IsBudgetFeasible sol.design F budget ∧
        (∀ i : Fin N_E, ∀ k : Fin (N.kE i),
          let u := sol.linkSol i k
          IsExtLinkLPFeasible N B cVb i k M u.flow u.fulfilled u.unfulfilled ∧
            IsFlowLPDualFeasible (linkDisruptedIncidence N.graph B i) u.dual ∧
            flowLPObj u.fulfilled =
              flowLPDualObj (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
                (extCapEOfLink N B cVb i k) (extCapVOfLink N cVb) M u.dual) ∧
        (∀ j : Fin N_V, ∀ k : Fin (N.kV j),
          let u := sol.nodeSol j k
          IsExtNodeLPFeasible N B cVb j k M u.flow u.fulfilled u.unfulfilled ∧
            IsFlowLPDualFeasible (incidenceMatrix N.graph) u.dual ∧
            flowLPObj u.fulfilled =
              flowLPDualObj (destIndicator N.demands) (origIndicator N.demands)
                N.capE (extCapVOfNode N B cVb j k) M u.dual)) := rfl

lemma isBilinearFeasible_iff {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget M : ℝ)
    (sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z) :
    IsBilinearFeasible N B C_all F budget M sol ↔
      let cVb := selectedBackupCapV C_all sol.design
      IsValidDesignMatrix sol.design ∧
        IsBudgetFeasible sol.design F budget ∧
        (∀ i : Fin N_E, ∀ k : Fin (N.kE i),
          let u := sol.linkSol i k
          IsExtLinkLPFeasible N B cVb i k M u.flow u.fulfilled u.unfulfilled ∧
            IsFlowLPDualFeasible (linkDisruptedIncidence N.graph B i) u.dual ∧
            flowLPObj u.fulfilled =
              flowLPDualObj (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
                (extCapEOfLink N B cVb i k) (extCapVOfLink N cVb) M u.dual) ∧
        (∀ j : Fin N_V, ∀ k : Fin (N.kV j),
          let u := sol.nodeSol j k
          IsExtNodeLPFeasible N B cVb j k M u.flow u.fulfilled u.unfulfilled ∧
            IsFlowLPDualFeasible (incidenceMatrix N.graph) u.dual ∧
            flowLPObj u.fulfilled =
              flowLPDualObj (destIndicator N.demands) (origIndicator N.demands)
                N.capE (extCapVOfNode N B cVb j k) M u.dual) := Iff.rfl

/-- Objective function of the bilinear formulation. -/
noncomputable def bilinearObj {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S)
    (F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w M : ℝ)
    (sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z) : ℝ :=
  undisturbedNetProb N * (N.moment .undisturbed).throughput N.demands M +
    ∑ i : Fin N_E, ∑ k : Fin (N.kE i), N.probE i k * flowLPObj (sol.linkSol i k).fulfilled +
    ∑ j : Fin N_V, ∑ k : Fin (N.kV j), N.probV j k * flowLPObj (sol.nodeSol j k).fulfilled -
    w * designConstructionCost sol.design F

lemma bilinearObj_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S)
    (F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w M : ℝ)
    (sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z) :
    bilinearObj N F w M sol =
      undisturbedNetProb N * (N.moment .undisturbed).throughput N.demands M +
        ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
          N.probE i k * flowLPObj (sol.linkSol i k).fulfilled +
        ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
          N.probV j k * flowLPObj (sol.nodeSol j k).fulfilled -
        w * designConstructionCost sol.design F := rfl

/-- Optimality predicate for the bilinear formulation. -/
def IsBilinearOptimal {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w budget M : ℝ)
    (sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z) : Prop :=
  IsBilinearFeasible N B C_all F budget M sol ∧
    ∀ sol', IsBilinearFeasible N B C_all F budget M sol' →
      bilinearObj N F w M sol' ≤ bilinearObj N F w M sol

lemma isBilinearOptimal_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w budget M : ℝ)
    (sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z) :
    IsBilinearOptimal N B C_all F w budget M sol =
      (IsBilinearFeasible N B C_all F budget M sol ∧
        ∀ sol', IsBilinearFeasible N B C_all F budget M sol' →
          bilinearObj N F w M sol' ≤ bilinearObj N F w M sol) := rfl

lemma isBilinearOptimal_iff {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w budget M : ℝ)
    (sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z) :
    IsBilinearOptimal N B C_all F w budget M sol ↔
      IsBilinearFeasible N B C_all F budget M sol ∧
        ∀ sol', IsBilinearFeasible N B C_all F budget M sol' →
          bilinearObj N F w M sol' ≤ bilinearObj N F w M sol := Iff.rfl

/-- Every feasible bilinear solution achieves the exact bi-level objective value at `sol.design`. -/
theorem bilinearObj_eq_bilevelObj {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {N : OriginalNetwork N_V N_E N_S} {B : BackupInfrastructure N_V N_Vb N_Eb}
    {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ} {budget M : ℝ}
    {sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z}
    (h : IsBilinearFeasible N B C_all F budget M sol) (w : ℝ) :
    bilinearObj N F w M sol = bilevelObj N B C_all F w M sol.design := by
  rcases h with ⟨_, _, hL, hV⟩
  rw [bilinearObj_def, bilevelObj_def, expectedExtThroughput_def]
  have hL_eq : ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
      N.probE i k * flowLPObj (sol.linkSol i k).fulfilled =
      ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
        extLinkThroughput N B (selectedBackupCapV C_all sol.design) i k M * N.probE i k := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨hp, hd, hgap⟩ := hL i k
    have hopt : IsExtLinkLPOptimal N B (selectedBackupCapV C_all sol.design) i k M
        (sol.linkSol i k).flow (sol.linkSol i k).fulfilled (sol.linkSol i k).unfulfilled :=
      (isExtLinkLPOptimal_iff_exists_dual N B _ i k M _ _ _).mpr ⟨hp, _, hd, hgap⟩
    rw [mul_comm, extLinkThroughput_def,
      ← (isExtLinkLPOptimal_iff N B _ i k M _ _ _ |>.mp hopt).flowLPObj_eq_flowLPThroughput]
  have hV_eq : ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
      N.probV j k * flowLPObj (sol.nodeSol j k).fulfilled =
      ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
        extNodeThroughput N B (selectedBackupCapV C_all sol.design) j k M * N.probV j k := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨hp, hd, hgap⟩ := hV j k
    have hopt : IsExtNodeLPOptimal N B (selectedBackupCapV C_all sol.design) j k M
        (sol.nodeSol j k).flow (sol.nodeSol j k).fulfilled (sol.nodeSol j k).unfulfilled :=
      (isExtNodeLPOptimal_iff_exists_dual N B _ j k M _ _ _).mpr ⟨hp, _, hd, hgap⟩
    rw [mul_comm, extNodeThroughput_def,
      ← (isExtNodeLPOptimal_iff N B _ j k M _ _ _ |>.mp hopt).flowLPObj_eq_flowLPThroughput]
  rw [hL_eq, hV_eq]
  ring

/-- Lifting any bi-level feasible design `Z` to a feasible bilinear solution `(Z, \mathcal{U})`. -/
theorem exists_bilinearSol_of_isBilevelFeasible {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb)
    {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ} (hOpt : IsValidVertiportOptions C_all F)
    {budget M : ℝ} (hM : 0 ≤ M) {Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ}
    (hZ : IsBilevelFeasible F budget Z) :
    ∃ sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z,
      sol.design = Z ∧ IsBilinearFeasible N B C_all F budget M sol := by
  have hcVb : ∀ b, 0 ≤ selectedBackupCapV C_all Z b :=
    selectedBackupCapV_nonneg_of_valid hOpt hZ.1
  choose X_L D1_L D2_L d_L hL using fun i k ↦ exists_extLinkOptimal_and_dual hN B hcVb i k hM
  choose X_V D1_V D2_V d_V hV using fun j k ↦ exists_extNodeOptimal_and_dual hN B hcVb j k hM
  refine ⟨⟨Z, fun i k ↦ ⟨X_L i k, D1_L i k, D2_L i k, d_L i k⟩,
    fun j k ↦ ⟨X_V j k, D1_V j k, D2_V j k, d_V j k⟩⟩, rfl, ?_⟩
  rw [isBilinearFeasible_iff]
  exact ⟨hZ.1, hZ.2,
    fun i k ↦ ⟨(hL i k).1.1, (hL i k).2.1, (hL i k).2.2⟩,
    fun j k ↦ ⟨(hV j k).1.1, (hV j k).2.1, (hV j k).2.2⟩⟩

/-- For any feasible bilinear solution `sol`, bilinear optimality is equivalent to bi-level
optimality of `sol.design`. -/
theorem isBilinearOptimal_iff_isBilevelOptimal {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb)
    {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ} (hOpt : IsValidVertiportOptions C_all F)
    (w budget : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z}
    (hfeas : IsBilinearFeasible N B C_all F budget M sol) :
    IsBilinearOptimal N B C_all F w budget M sol ↔
      IsBilevelOptimal N B C_all F w budget M sol.design := by
  constructor
  · intro ⟨_, hmax⟩
    refine ⟨⟨hfeas.1, hfeas.2.1⟩, fun Z' hZ' ↦ ?_⟩
    obtain ⟨sol', rfl, hfeas'⟩ := exists_bilinearSol_of_isBilevelFeasible hN B hOpt hM hZ'
    rw [← bilinearObj_eq_bilevelObj hfeas' w, ← bilinearObj_eq_bilevelObj hfeas w]
    exact hmax sol' hfeas'
  · intro ⟨_, hmax⟩
    refine ⟨hfeas, fun sol' hfeas' ↦ ?_⟩
    rw [bilinearObj_eq_bilevelObj hfeas' w, bilinearObj_eq_bilevelObj hfeas w]
    exact hmax sol'.design ⟨hfeas'.1, hfeas'.2.1⟩

/-- A design matrix `Z` is optimal for the bi-level problem if and only if it extends to an
optimal bilinear solution. -/
theorem isBilevelOptimal_iff_exists_bilinearOptimal {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb)
    {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ} (hOpt : IsValidVertiportOptions C_all F)
    (w budget : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    IsBilevelOptimal N B C_all F w budget M Z ↔
      ∃ sol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z,
        sol.design = Z ∧ IsBilinearOptimal N B C_all F w budget M sol := by
  constructor
  · intro hopt
    obtain ⟨sol, hdes, hfeas⟩ := exists_bilinearSol_of_isBilevelFeasible hN B hOpt hM hopt.1
    refine ⟨sol, hdes, (isBilinearOptimal_iff_isBilevelOptimal hN B hOpt w budget hM hfeas).mpr ?_⟩
    rwa [hdes]
  · rintro ⟨sol, rfl, hopt⟩
    exact (isBilinearOptimal_iff_isBilevelOptimal hN B hOpt w budget hM hopt.1).mp hopt

end BilinearReformulation

end Papers.arxiv_2306_05581
