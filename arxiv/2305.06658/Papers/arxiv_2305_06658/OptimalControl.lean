module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke S. Baker, Sachin Shivakumar, Dieter Armbruster, Rodrigo B. Platte, and Anatoly Zlotnik,
"Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks",
arXiv:2305.06658 (v6), https://arxiv.org/abs/2305.06658. Original paper copyright
(c) 2023-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_06658/README.md. -/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2305_06658.ModelPredictiveControl

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Full-Horizon Optimal Control, Complexity Scaling (Theorem 4), and Benchmark Verification

This module formalizes Section 8.2 and Section 9 of Baker, Shivakumar, Armbruster, Platte, and
Zlotnik, *Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks*
(`arXiv:2305.06658v6`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* Full-horizon optimal control, MPC suboptimality, decision-variable counting, and Theorem 4
  (`\eqref{eq:cumulative_energy}`): `GasNetwork.cumulativeNonlinearCost`,
  `GasNetwork.cumulativeLinearCost`, `GasNetwork.continuousOn_cumulativeNonlinearCost`,
  `GasNetwork.nonlinearOCFeasibleSet`, `GasNetwork.linearOCFeasibleSet`,
  `GasNetwork.IsNonlinearOCOptimal`, `GasNetwork.IsLinearOCOptimal`,
  `GasNetwork.convex_linearOCFeasibleSet`, `GasNetwork.isCompact_linearOCFeasibleSet`,
  `GasNetwork.isCompact_nonlinearOCFeasibleSet`, `GasNetwork.exists_isNonlinearOCOptimal`,
  `GasNetwork.exists_isLinearOCOptimal`, `GasNetwork.isLinearOCOptimal_of_isLocalMinOn`,
  `GasNetwork.IsNonlinearMPCTrajectory.mem_nonlinearOCFeasibleSet`,
  `GasNetwork.cumulativeNonlinearCost_oc_le_mpc`,
  `GasNetwork.admissibleCompressorSubtypeEquiv`, `GasNetwork.singleStepVarCount`,
  `GasNetwork.ocVarCount`, `GasNetwork.card_singleStepVarIndex`, `GasNetwork.card_ocVarIndex`,
  `GasNetwork.singleStepVarCount_pos`, `GasNetwork.lpWorstCaseScale`,
  `GasNetwork.linearOCScale`, `GasNetwork.linearMPCScale`, `GasNetwork.linearMPCScale_eq`,
  `GasNetwork.linearOCScale_eq`, `GasNetwork.linearOCScale_eq_mul_linearMPCScale`,
  `GasNetwork.linearOCScale_div_linearMPCScale`,
  `GasNetwork.isTheta_linearOCScale_mul_linearMPCScale`,
  `GasNetwork.isTheta_linearOCScale_of_isTheta_lpCost`,
  `GasNetwork.twentyFour_rpow_three_halves_gt_hundred`.
* Symmetric relative error metrics (Section 9 (autosam.tex:725-727)) and Section 9.1 / 9.2
  network benchmark verification: `GasNetwork.maxSymmetricRelError`,
  `GasNetwork.densityRelError`, `GasNetwork.fluxRelError`, `GasNetwork.compressorRelError`,
  `GasNetwork.maxSymmetricRelError_le_of_rel_bound`,
  `GasNetwork.card_compressorFinset_refineGasNetwork`,
  `GasNetwork.card_compressorFinset_fiveNodeCyclicNetwork`,
  `GasNetwork.card_compressorFinset_fiveNodeCyclicRefined`,
  `GasNetwork.singleStepVarCount_fiveNodeCyclicRefined`,
  `GasNetwork.ocVarCount_fiveNodeCyclicRefined_24`,
  `GasNetwork.fiveNodeCyclicRefined_isNonlinearMPCStepOptimal_equilibrium`,
  `GasNetwork.exists_isLinearMPCStepOptimal_fiveNodeCyclicRefined`,
  `GasNetwork.fiveNodeCyclicRefined_isNonlinearMPCTrajectory_equilibrium`,
  `GasNetwork.fiveNodeCyclicRefined_isLinearMPCTrajectory_equilibrium`,
  `GasNetwork.fiveNodeCyclicRefined_isNonlinearOCOptimal_equilibrium`,
  `GasNetwork.fiveNodeCyclicRefined_cumulativeNonlinearCost_oc_le_mpc`,
  `GasNetwork.refined_stateSpace_even_of_card_vw_eq_card_edge`,
  `GasNetwork.twentyFiveNodeTreeNetwork`,
  `GasNetwork.hasIncomingAtWithdrawals_twentyFiveNodeTreeNetwork`,
  `GasNetwork.posDef_massMatrix_twentyFiveNodeTreeNetwork`,
  `GasNetwork.card_compressorFinset_twentyFiveNodeTreeNetwork`,
  `GasNetwork.sum_length_twentyFiveNodeTreeNetwork`,
  `GasNetwork.twentyFiveNodeTreeRefined_parity_and_varCounts`.

## Source correspondence

* Section 8.2 (`eq:cumulative_energy`), Theorem 4: `GasNetwork.cumulativeNonlinearCost`,
  `GasNetwork.cumulativeLinearCost`, `GasNetwork.exists_isNonlinearOCOptimal`,
  `GasNetwork.exists_isLinearOCOptimal`, `GasNetwork.cumulativeNonlinearCost_oc_le_mpc`,
  `GasNetwork.singleStepVarCount`, `GasNetwork.ocVarCount`,
  `GasNetwork.linearOCScale_div_linearMPCScale`,
  `GasNetwork.twentyFour_rpow_three_halves_gt_hundred`.
* Section 9 (`sec:results`), Section 9 (autosam.tex:725-727), Section 9.1 (`fig:mpc_cyclic`,
  `tab:cyclic`), Section 9.2 (`fig:mpc_25_node`, `tab:25_node`):
  `GasNetwork.maxSymmetricRelError`, `GasNetwork.singleStepVarCount_fiveNodeCyclicRefined`,
  `GasNetwork.fiveNodeCyclicRefined_isNonlinearMPCStepOptimal_equilibrium`,
  `GasNetwork.fiveNodeCyclicRefined_isNonlinearMPCTrajectory_equilibrium`,
  `GasNetwork.fiveNodeCyclicRefined_isLinearMPCTrajectory_equilibrium`,
  `GasNetwork.fiveNodeCyclicRefined_isNonlinearOCOptimal_equilibrium`,
  `GasNetwork.fiveNodeCyclicRefined_cumulativeNonlinearCost_oc_le_mpc`,
  `GasNetwork.refined_stateSpace_even_of_card_vw_eq_card_edge`,
  `GasNetwork.twentyFiveNodeTreeNetwork`,
  `GasNetwork.card_compressorFinset_twentyFiveNodeTreeNetwork`,
  `GasNetwork.sum_length_twentyFiveNodeTreeNetwork`,
  `GasNetwork.twentyFiveNodeTreeRefined_parity_and_varCounts`.

## Formalization notes

* **25-node tree state-space parity discrepancy (`autosam.tex:833`)**: Section 9.2
  (`autosam.tex:833`) states that spatial discretization of the 24-edge, 25-node tree network
  (`fig:mpc_25_node`) produces a $137 \times 137$ state matrix $\overline{A}$. However, for any
  network satisfying $|V_w| = |E|$ (such as any single-supply tree, and in particular
  `GasNetwork.twentyFiveNodeTreeNetwork` with $|V_s| = 1$ and $|V_w| = |E| = 24$), every
  positive edge subdivision `subdiv : E → ℕ` yields
  $|\hat{V}_w| = |V_w| + \sum_k (\mathrm{subdiv}(k) - 1) = \sum_k \mathrm{subdiv}(k) =
  |\hat{\mathcal{E}}|$, so the joint density-flux state-space dimension
  $|\hat{V}_w| + |\hat{\mathcal{E}}| = 2|\hat{\mathcal{E}}|$ is necessarily even and therefore
  cannot equal `137` (`GasNetwork.refined_stateSpace_even_of_card_vw_eq_card_edge`,
  `GasNetwork.twentyFiveNodeTreeRefined_parity_and_varCounts`). Note also that
  `autosam.tex:770, 833` reports the 25-node tree topology, 5 compressor locations, total length
  `477 km`, diameter range `[0.6096, 0.9144] m`, friction factor `0.01`, and sound speed
  `377.964 m/s` without tabulating individual edge lengths or diameters;
  `GasNetwork.twentyFiveNodeTreeNetwork` models the exact directed tree and compressor set from
  Figure 6 (`fig:mpc_25_node`) with representative uniform length `477000 / 24 m` and diameter
  `0.762 m`.
-/

public section

namespace Papers.arxiv_2305_06658

open scoped Matrix

namespace GasNetwork

private lemma continuous_finsetSum {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finsetSum {α β : Type*} [TopologicalSpace α] {S : Set α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_trajStepProj {Vw E : Type*} {m_T : ℕ} (m : Fin m_T) :
    Continuous fun z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) ×
        (Fin m_T → E → ℝ) ↦
      (z.1 m.succ, z.2.1 m.succ, z.2.2 m) :=
  ((continuous_apply m.succ).comp continuous_fst).prodMk
    (((continuous_apply m.succ).comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_apply m).comp (continuous_snd.comp continuous_snd)))

/-! ### Part 3: Full-Horizon Optimal Control, MPC Suboptimality, and Theorem 4 -/

section CumulativeCosts
variable {Vs Vw E : Type*} [Fintype E]

/-- Cumulative nonlinear compressor energy expenditure $J = \sum_{m=1}^{m_T} \mathcal{J}(t_m)$
(`\eqref{eq:cumulative_energy}`). -/
noncomputable def cumulativeNonlinearCost {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ)
    (γExp : ℝ) (φ : Fin (m_T + 1) → E → ℝ) (μ : Fin m_T → E → ℝ) : ℝ :=
  ∑ m : Fin m_T, G.nonlinearStepCost c γExp (φ m.succ) (μ m)

lemma cumulativeNonlinearCost_def {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ)
    (γExp : ℝ) (φ : Fin (m_T + 1) → E → ℝ) (μ : Fin m_T → E → ℝ) :
    G.cumulativeNonlinearCost c γExp φ μ =
      ∑ m : Fin m_T, G.nonlinearStepCost c γExp (φ m.succ) (μ m) := by rfl

/-- Cumulative linearized compressor energy expenditure (`\eqref{eq:cumulative_energy}`,
`\eqref{Jlin}`). -/
noncomputable def cumulativeLinearCost {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ)
    (γExp : ℝ) (φBar μBar : E → ℝ) (φ : Fin (m_T + 1) → E → ℝ) (μ : Fin m_T → E → ℝ) : ℝ :=
  ∑ m : Fin m_T, G.linearStepCost c γExp φBar μBar (φ m.succ) (μ m)

lemma cumulativeLinearCost_def {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ)
    (γExp : ℝ) (φBar μBar : E → ℝ) (φ : Fin (m_T + 1) → E → ℝ) (μ : Fin m_T → E → ℝ) :
    G.cumulativeLinearCost c γExp φBar μBar φ μ =
      ∑ m : Fin m_T, G.linearStepCost c γExp φBar μBar (φ m.succ) (μ m) := by rfl

/-- `cumulativeNonlinearCost` is continuous in `(ρ, φ, μ)` on the locus of strictly positive
compressor ratios ($\mu_{m,k} > 0$ for all $m$ and $k \in \mathcal{C}$). -/
theorem continuousOn_cumulativeNonlinearCost {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ)
    (γExp : ℝ) :
    ContinuousOn
      (fun z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
        G.cumulativeNonlinearCost c γExp z.2.1 z.2.2)
      {z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) |
        ∀ (m : Fin m_T) (k : E), k ∈ G.compressors → 0 < z.2.2 m k} := by
  simp only [cumulativeNonlinearCost_def]
  refine continuousOn_finsetSum Finset.univ _ fun m _ ↦ ?_
  exact (G.continuousOn_nonlinearStepCost c γExp).comp
    (continuous_trajStepProj m).continuousOn fun z hz k hk ↦ hz m k hk

end CumulativeCosts

private lemma isCompact_ocOperationalBox {Vs Vw E : Type*} {m_T : ℕ}
    (G : GasNetwork Vs Vw E) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) :
    IsCompact ({z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) |
        z.1 0 = ρInit} ∩ {z | z.2.1 0 = φInit} ∩
      ⋂ m : Fin m_T,
        (fun z ↦ (z.1 m.succ, z.2.1 m.succ, z.2.2 m)) ⁻¹'
          {x | G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2}) := by
  let Z := (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ)
  let B : Set Z :=
    {ρ | ∀ m j, ρ m j ∈ Set.Icc (min (ρInit j) (ρMin j)) (max (ρInit j) (ρMax j))} ×ˢ
      ({φ | ∀ m k, φ m k ∈ Set.Icc (min (φInit k) (φMin k)) (max (φInit k) (φMax k))} ×ˢ
        {μ | ∀ m k, μ m k ∈ Set.Icc (1 : ℝ) (max 1 (μMax k))})
  have hB : IsCompact B :=
    (isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc).prod
      ((isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc).prod
        (isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc))
  have hsub : {z : Z | z.1 0 = ρInit} ∩ {z : Z | z.2.1 0 = φInit} ∩
      ⋂ m : Fin m_T,
        (fun z : Z ↦ (z.1 m.succ, z.2.1 m.succ, z.2.2 m)) ⁻¹'
          {x | G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2} ⊆ B := by
    intro z hz
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      inOperationalBounds_iff, isAdmissibleCompressor_iff] at hz
    refine ⟨fun m j ↦ ?_, fun m k ↦ ?_, fun m k ↦ ?_⟩
    · refine Fin.cases ?_ (fun m' ↦ ?_) m
      · rw [hz.1.1]; exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨(min_le_right _ _).trans ((hz.2 m').1 j).1,
          ((hz.2 m').1 j).2.trans (le_max_right _ _)⟩
    · refine Fin.cases ?_ (fun m' ↦ ?_) m
      · rw [hz.1.2]; exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨(min_le_right _ _).trans ((hz.2 m').2.1 k).1,
          ((hz.2 m').2.1 k).2.trans (le_max_right _ _)⟩
    · by_cases hk : k ∈ G.compressors
      · exact ⟨(hz.2 m).2.2.1.1 k hk, ((hz.2 m).2.2.2 k hk).trans (le_max_right 1 (μMax k))⟩
      · rw [(hz.2 m).2.2.1.2 k hk]; exact ⟨le_rfl, le_max_left 1 (μMax k)⟩
  have hpφ : Continuous (fun z : Z ↦ z.2.1) := continuous_fst.comp continuous_snd
  have hclosed : IsClosed ({z : Z | z.1 0 = ρInit} ∩ {z : Z | z.2.1 0 = φInit} ∩
      ⋂ m : Fin m_T,
        (fun z : Z ↦ (z.1 m.succ, z.2.1 m.succ, z.2.2 m)) ⁻¹'
          {x | G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2}) := by
    refine ((isClosed_eq ((continuous_apply 0).comp continuous_fst) continuous_const).inter
      (isClosed_eq ((continuous_apply 0).comp hpφ) continuous_const)).inter
      (isClosed_iInter fun m ↦ ?_)
    exact (G.isCompact_inOperationalBounds ρMin ρMax φMin φMax μMax).isClosed.preimage
      (continuous_trajStepProj m)
  exact hB.of_isClosed_subset hclosed hsub

private lemma isClosed_nonlinearOCStep {Vw E : Type*}
    {m_T : ℕ} (t : Fin (m_T + 1) → ℝ) (m : Fin m_T)
    (g : (Vw → ℝ) × (E → ℝ) × (E → ℝ) → Vw ⊕ E → ℝ)
    (hg : ContinuousOn g {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) | ∀ j : Vw, 0 < x.1 j})
    (K : Set ((Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ)))
    (hKclosed : IsClosed K) (hKpos : ∀ z ∈ K, ∀ j : Vw, 0 < z.1 m.succ j) :
    IsClosed (K ∩ (fun z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) ×
        (Fin m_T → E → ℝ) ↦
      Sum.elim (z.1 m.succ) (z.2.1 m.succ) -
        (Sum.elim (z.1 m.castSucc) (z.2.1 m.castSucc) +
          (t m.succ - t m.castSucc) •
            g (z.1 m.succ, z.2.1 m.succ, z.2.2 m))) ⁻¹' {0}) := by
  have hpφ : Continuous (fun z : (Fin (m_T + 1) → Vw → ℝ) ×
      (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦ z.2.1) :=
    continuous_fst.comp continuous_snd
  have hcontStepL : Continuous (fun z : (Fin (m_T + 1) → Vw → ℝ) ×
      (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
      Sum.elim (z.1 m.succ) (z.2.1 m.succ)) := by
    refine continuous_pi fun u ↦ ?_
    rcases u with j | k
    · exact (continuous_apply j).comp ((continuous_apply m.succ).comp continuous_fst)
    · exact (continuous_apply k).comp ((continuous_apply m.succ).comp hpφ)
  have hcontPrev : Continuous (fun z : (Fin (m_T + 1) → Vw → ℝ) ×
      (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
      Sum.elim (z.1 m.castSucc) (z.2.1 m.castSucc)) := by
    refine continuous_pi fun u ↦ ?_
    rcases u with j | k
    · exact (continuous_apply j).comp ((continuous_apply m.castSucc).comp continuous_fst)
    · exact (continuous_apply k).comp ((continuous_apply m.castSucc).comp hpφ)
  have hmaps : Set.MapsTo (fun z : (Fin (m_T + 1) → Vw → ℝ) ×
        (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦ (z.1 m.succ, z.2.1 m.succ, z.2.2 m)) K
      {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) | ∀ j : Vw, 0 < x.1 j} :=
    fun z hz j ↦ hKpos z hz j
  have hcontRhs : ContinuousOn (fun z : (Fin (m_T + 1) → Vw → ℝ) ×
      (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
      g (z.1 m.succ, z.2.1 m.succ, z.2.2 m)) K :=
    hg.comp (continuous_trajStepProj m).continuousOn hmaps
  have hcontDiff : ContinuousOn (fun z : (Fin (m_T + 1) → Vw → ℝ) ×
      (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
      Sum.elim (z.1 m.succ) (z.2.1 m.succ) -
        (Sum.elim (z.1 m.castSucc) (z.2.1 m.castSucc) +
          (t m.succ - t m.castSucc) •
            g (z.1 m.succ, z.2.1 m.succ, z.2.2 m))) K :=
    hcontStepL.continuousOn.sub
      (hcontPrev.continuousOn.add (hcontRhs.const_smul (t m.succ - t m.castSucc)))
  exact hcontDiff.preimage_isClosed_of_isClosed hKclosed isClosed_singleton

section OptimalControlTrajectories
variable {Vs Vw E : Type*} [Fintype Vs] [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]

/-- Full-horizon nonlinear optimal control feasible trajectory set. -/
def nonlinearOCFeasibleSet {m_T : ℕ} (G : GasNetwork Vs Vw E) (t : Fin (m_T + 1) → ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ) :
    Set ((Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ)) :=
  {z | z.1 0 = ρInit ∧ z.2.1 0 = φInit ∧ ∀ m : Fin m_T,
    G.InOperationalBounds ρMin ρMax φMin φMax μMax (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m) ∧
    G.IsNonlinearEulerStep (t m.succ - t m.castSucc) (z.1 m.castSucc) (z.2.1 m.castSucc)
      (s m) (w m) (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m)}

lemma nonlinearOCFeasibleSet_def {m_T : ℕ} (G : GasNetwork Vs Vw E) (t : Fin (m_T + 1) → ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ) :
    G.nonlinearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρInit φInit s w =
      {z | z.1 0 = ρInit ∧ z.2.1 0 = φInit ∧ ∀ m : Fin m_T,
        G.InOperationalBounds ρMin ρMax φMin φMax μMax (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m) ∧
        G.IsNonlinearEulerStep (t m.succ - t m.castSucc) (z.1 m.castSucc) (z.2.1 m.castSucc)
          (s m) (w m) (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m)} := by rfl

/-- Full-horizon linear optimal control feasible trajectory set under fixed nominal linearization
$(\overline{\bm{\rho}}, \overline{\varphi}, \overline{\mu}, \overline{\bm{s}})$. -/
def linearOCFeasibleSet {m_T : ℕ} (G : GasNetwork Vs Vw E) (t : Fin (m_T + 1) → ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ) :
    Set ((Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ)) :=
  {z | z.1 0 = ρInit ∧ z.2.1 0 = φInit ∧
    ∀ m : Fin m_T,
      G.InOperationalBounds ρMin ρMax φMin φMax μMax (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m) ∧
      G.IsLinearEulerStep (t m.succ - t m.castSucc) ρBar φBar μBar sBar
        (z.1 m.castSucc) (z.2.1 m.castSucc) (s m) (w m)
        (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m)}

lemma linearOCFeasibleSet_def {m_T : ℕ} (G : GasNetwork Vs Vw E) (t : Fin (m_T + 1) → ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ) :
    G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρBar φBar μBar sBar ρInit φInit s w =
      {z | z.1 0 = ρInit ∧ z.2.1 0 = φInit ∧ ∀ m : Fin m_T,
        G.InOperationalBounds ρMin ρMax φMin φMax μMax (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m) ∧
        G.IsLinearEulerStep (t m.succ - t m.castSucc) ρBar φBar μBar sBar
          (z.1 m.castSucc) (z.2.1 m.castSucc) (s m) (w m)
          (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m)} := by rfl

/-- Global optimality predicate for full-horizon nonlinear optimal control. -/
def IsNonlinearOCOptimal {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (ρStar : Fin (m_T + 1) → Vw → ℝ) (φStar : Fin (m_T + 1) → E → ℝ)
    (μStar : Fin m_T → E → ℝ) : Prop :=
  (ρStar, φStar, μStar) ∈
      G.nonlinearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρInit φInit s w ∧
    IsMinOn (fun z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
        G.cumulativeNonlinearCost c γExp z.2.1 z.2.2)
      (G.nonlinearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρInit φInit s w)
      (ρStar, φStar, μStar)

lemma isNonlinearOCOptimal_def {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (ρStar : Fin (m_T + 1) → Vw → ℝ) (φStar : Fin (m_T + 1) → E → ℝ)
    (μStar : Fin m_T → E → ℝ) :
    G.IsNonlinearOCOptimal c γExp t ρMin ρMax φMin φMax μMax
        ρInit φInit s w ρStar φStar μStar =
      ((ρStar, φStar, μStar) ∈
          G.nonlinearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρInit φInit s w ∧
        IsMinOn (fun z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
            G.cumulativeNonlinearCost c γExp z.2.1 z.2.2)
          (G.nonlinearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρInit φInit s w)
          (ρStar, φStar, μStar)) := by rfl

/-- Global optimality predicate for full-horizon linear optimal control. -/
def IsLinearOCOptimal {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (ρStar : Fin (m_T + 1) → Vw → ℝ) (φStar : Fin (m_T + 1) → E → ℝ)
    (μStar : Fin m_T → E → ℝ) : Prop :=
  (ρStar, φStar, μStar) ∈
      G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρBar φBar μBar sBar ρInit φInit s w ∧
    IsMinOn (fun z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
        G.cumulativeLinearCost c γExp φBar μBar z.2.1 z.2.2)
      (G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρBar φBar μBar sBar ρInit φInit s w)
      (ρStar, φStar, μStar)

lemma isLinearOCOptimal_def {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (ρStar : Fin (m_T + 1) → Vw → ℝ) (φStar : Fin (m_T + 1) → E → ℝ)
    (μStar : Fin m_T → E → ℝ) :
    G.IsLinearOCOptimal c γExp t ρMin ρMax φMin φMax μMax
        ρBar φBar μBar sBar ρInit φInit s w ρStar φStar μStar =
      ((ρStar, φStar, μStar) ∈
          G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρBar φBar μBar sBar ρInit φInit s w ∧
        IsMinOn (fun z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
            G.cumulativeLinearCost c γExp φBar μBar z.2.1 z.2.2)
          (G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρBar φBar μBar sBar ρInit φInit s w)
          (ρStar, φStar, μStar)) := by rfl

/-- The full-horizon linear optimal control feasible set is convex. -/
theorem convex_linearOCFeasibleSet {m_T : ℕ} (G : GasNetwork Vs Vw E) (t : Fin (m_T + 1) → ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ) :
    Convex ℝ (G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρInit φInit s w) := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, linearOCFeasibleSet_def] at hx hy ⊢
  refine ⟨?_, ?_, fun m ↦ ⟨?_, ?_⟩⟩
  · ext j
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hx.1, hy.1]
    calc a * ρInit j + b * ρInit j = (a + b) * ρInit j := by ring
      _ = 1 * ρInit j := by rw [hab]
      _ = ρInit j := one_mul _
  · ext k
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hx.2.1, hy.2.1]
    calc a * φInit k + b * φInit k = (a + b) * φInit k := by ring
      _ = 1 * φInit k := by rw [hab]
      _ = φInit k := one_mul _
  · exact G.convex_inOperationalBounds ρMin ρMax φMin φMax μMax
      (x := (x.1 m.succ, x.2.1 m.succ, x.2.2 m))
      (y := (y.1 m.succ, y.2.1 m.succ, y.2.2 m))
      (hx.2.2 m).1 (hy.2.2 m).1 ha hb hab
  · exact G.isLinearEulerStep_affineCombination (t m.succ - t m.castSucc) ρBar φBar μBar sBar
      (hx.2.2 m).2 (hy.2.2 m).2 hab

/-- The full-horizon linear optimal control feasible set is compact. -/
theorem isCompact_linearOCFeasibleSet {m_T : ℕ} (G : GasNetwork Vs Vw E) (t : Fin (m_T + 1) → ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ) :
    IsCompact (G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρInit φInit s w) := by
  let B : Set ((Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ)) :=
    {ρ | ∀ m j, ρ m j ∈ Set.Icc (min (ρInit j) (ρMin j)) (max (ρInit j) (ρMax j))} ×ˢ
      ({φ | ∀ m k, φ m k ∈ Set.Icc (min (φInit k) (φMin k)) (max (φInit k) (φMax k))} ×ˢ
        {μ | ∀ m k, μ m k ∈ Set.Icc (1 : ℝ) (max 1 (μMax k))})
  have hB : IsCompact B :=
    (isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc).prod
      ((isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc).prod
        (isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc))
  have hsub : G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρInit φInit s w ⊆ B := by
    intro z hz
    simp only [linearOCFeasibleSet_def, Set.mem_ofPred_eq, inOperationalBounds_iff,
      isAdmissibleCompressor_iff] at hz
    refine ⟨fun m j ↦ ?_, fun m k ↦ ?_, fun m k ↦ ?_⟩
    · refine Fin.cases ?_ (fun m' ↦ ?_) m
      · rw [hz.1]; exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨(min_le_right _ _).trans ((hz.2.2 m').1.1 j).1,
          ((hz.2.2 m').1.1 j).2.trans (le_max_right _ _)⟩
    · refine Fin.cases ?_ (fun m' ↦ ?_) m
      · rw [hz.2.1]; exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨(min_le_right _ _).trans ((hz.2.2 m').1.2.1 k).1,
          ((hz.2.2 m').1.2.1 k).2.trans (le_max_right _ _)⟩
    · by_cases hk : k ∈ G.compressors
      · exact ⟨(hz.2.2 m).1.2.2.1.1 k hk,
          ((hz.2.2 m).1.2.2.2 k hk).trans (le_max_right 1 (μMax k))⟩
      · rw [(hz.2.2 m).1.2.2.1.2 k hk]; exact ⟨le_rfl, le_max_left 1 (μMax k)⟩
  let Z := (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ)
  let pφ : Z → Fin (m_T + 1) → E → ℝ := fun z ↦ z.2.1
  let pμ : Z → Fin m_T → E → ℝ := fun z ↦ z.2.2
  have hpφ : Continuous pφ := continuous_fst.comp continuous_snd
  have hpμ : Continuous pμ := continuous_snd.comp continuous_snd
  have hclosed : IsClosed (G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρInit φInit s w) := by
    have heq : G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax
        ρBar φBar μBar sBar ρInit φInit s w =
        {z : Z | z.1 0 = ρInit} ∩ {z : Z | z.2.1 0 = φInit} ∩
          ⋂ m : Fin m_T,
            ((fun z : Z ↦ (z.1 m.succ, z.2.1 m.succ, z.2.2 m)) ⁻¹'
              {x | G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2}) ∩
            {z : Z | Sum.elim (z.1 m.succ) (z.2.1 m.succ) =
              Sum.elim (z.1 m.castSucc) (z.2.1 m.castSucc) +
                (t m.succ - t m.castSucc) •
                  G.linearStateRhs ρBar φBar μBar sBar
                    (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m) (s m) (w m)} := by
      ext z
      simp only [linearOCFeasibleSet_def, isLinearEulerStep_iff, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      tauto
    rw [heq]
    refine ((isClosed_eq ((continuous_apply 0).comp continuous_fst) continuous_const).inter
      (isClosed_eq ((continuous_apply 0).comp hpφ) continuous_const)).inter
      (isClosed_iInter fun m ↦ ?_)
    have hproj : Continuous fun z : Z ↦ (z.1 m.succ, z.2.1 m.succ, z.2.2 m) :=
      ((continuous_apply m.succ).comp continuous_fst).prodMk
        (((continuous_apply m.succ).comp hpφ).prodMk
          ((continuous_apply m).comp hpμ))
    have hcontStepL : Continuous fun z : Z ↦ Sum.elim (z.1 m.succ) (z.2.1 m.succ) := by
      refine continuous_pi fun u ↦ ?_
      rcases u with j | k
      · exact (continuous_apply j).comp ((continuous_apply m.succ).comp continuous_fst)
      · exact (continuous_apply k).comp ((continuous_apply m.succ).comp hpφ)
    have hcontPrev : Continuous fun z : Z ↦ Sum.elim (z.1 m.castSucc) (z.2.1 m.castSucc) := by
      refine continuous_pi fun u ↦ ?_
      rcases u with j | k
      · exact (continuous_apply j).comp ((continuous_apply m.castSucc).comp continuous_fst)
      · exact (continuous_apply k).comp ((continuous_apply m.castSucc).comp hpφ)
    have hcontStepR : Continuous fun z : Z ↦
        Sum.elim (z.1 m.castSucc) (z.2.1 m.castSucc) +
          (t m.succ - t m.castSucc) •
            G.linearStateRhs ρBar φBar μBar sBar
              (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m) (s m) (w m) :=
      hcontPrev.add
        (((G.continuous_linearStateRhs ρBar φBar μBar sBar (s m) (w m)).comp hproj).const_smul
          (t m.succ - t m.castSucc))
    exact ((G.isCompact_inOperationalBounds ρMin ρMax φMin φMax μMax).isClosed.preimage hproj).inter
      (isClosed_eq hcontStepL hcontStepR)
  exact hB.of_isClosed_subset hclosed hsub

/-- Under strictly positive density lower bounds, the full-horizon nonlinear optimal control
feasible set is compact. -/
theorem isCompact_nonlinearOCFeasibleSet {m_T : ℕ} (G : GasNetwork Vs Vw E)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (hρMin : ∀ j : Vw, 0 < ρMin j) :
    IsCompact (G.nonlinearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρInit φInit s w) := by
  let Z := (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ)
  let K : Set Z :=
    {z : Z | z.1 0 = ρInit} ∩ {z : Z | z.2.1 0 = φInit} ∩
      ⋂ m : Fin m_T,
        (fun z : Z ↦ (z.1 m.succ, z.2.1 m.succ, z.2.2 m)) ⁻¹'
          {x | G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2}
  have hK : IsCompact K := G.isCompact_ocOperationalBox ρMin ρMax φMin φMax μMax ρInit φInit
  have heq : G.nonlinearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρInit φInit s w =
      K ∩ ⋂ m : Fin m_T, (K ∩ (fun z : Z ↦
        Sum.elim (z.1 m.succ) (z.2.1 m.succ) -
          (Sum.elim (z.1 m.castSucc) (z.2.1 m.castSucc) +
            (t m.succ - t m.castSucc) •
              G.nonlinearStateRhs (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m) (s m) (w m))) ⁻¹' {0}) := by
    ext z
    simp only [nonlinearOCFeasibleSet_def, isNonlinearEulerStep_iff, K,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, sub_eq_zero]
    constructor
    · rintro ⟨h0, h1, hstep⟩
      have hKmem : (z.1 0 = ρInit ∧ z.2.1 0 = φInit) ∧
          ∀ m : Fin m_T,
            G.InOperationalBounds ρMin ρMax φMin φMax μMax (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m) :=
        ⟨⟨h0, h1⟩, fun m ↦ (hstep m).1⟩
      exact ⟨hKmem, fun m ↦ ⟨hKmem, (hstep m).2.2⟩⟩
    · rintro ⟨⟨⟨h0, h1⟩, hb⟩, hstep⟩
      exact ⟨h0, h1, fun m ↦
        ⟨hb m, fun j ↦ inOperationalBounds_rho_pos hρMin (hb m) j, (hstep m).2⟩⟩
  have hclosed : IsClosed (K ∩ ⋂ m : Fin m_T, (K ∩ (fun z : Z ↦
      Sum.elim (z.1 m.succ) (z.2.1 m.succ) -
        (Sum.elim (z.1 m.castSucc) (z.2.1 m.castSucc) +
          (t m.succ - t m.castSucc) •
            G.nonlinearStateRhs (z.1 m.succ) (z.2.1 m.succ) (z.2.2 m) (s m) (w m))) ⁻¹' {0})) := by
    refine hK.isClosed.inter (isClosed_iInter fun m ↦ ?_)
    refine isClosed_nonlinearOCStep t m
      (fun x ↦ G.nonlinearStateRhs x.1 x.2.1 x.2.2 (s m) (w m))
      (G.continuousOn_nonlinearStateRhs (s m) (w m)) K hK.isClosed fun z hz j ↦ ?_
    simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq] at hz
    exact inOperationalBounds_rho_pos hρMin (hz.2 m) j
  rw [heq]
  exact hK.of_isClosed_subset hclosed Set.inter_subset_left

/-- Under strictly positive density lower bounds, whenever the full-horizon nonlinear OC feasible
set is nonempty, a globally optimal trajectory exists by compactness and continuity. -/
theorem exists_isNonlinearOCOptimal {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (hρMin : ∀ j : Vw, 0 < ρMin j)
    (hne : (G.nonlinearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρInit φInit s w).Nonempty) :
    ∃ (ρStar : Fin (m_T + 1) → Vw → ℝ) (φStar : Fin (m_T + 1) → E → ℝ)
      (μStar : Fin m_T → E → ℝ),
      G.IsNonlinearOCOptimal c γExp t ρMin ρMax φMin φMax μMax
        ρInit φInit s w ρStar φStar μStar := by
  have hsub : G.nonlinearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρInit φInit s w ⊆
      {z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) |
        ∀ (m : Fin m_T) (k : E), k ∈ G.compressors → 0 < z.2.2 m k} := by
    intro z hz m k hk
    rw [nonlinearOCFeasibleSet_def] at hz
    have hm := (hz.2.2 m).1
    rw [inOperationalBounds_iff] at hm
    exact lt_of_lt_of_le zero_lt_one (hm.2.2.1.1 k hk)
  obtain ⟨⟨ρStar, φStar, μStar⟩, hmem, hmin⟩ :=
    (G.isCompact_nonlinearOCFeasibleSet t ρMin ρMax φMin φMax μMax
      ρInit φInit s w hρMin).exists_isMinOn hne
      ((G.continuousOn_cumulativeNonlinearCost c γExp).mono hsub)
  exact ⟨ρStar, φStar, μStar, hmem, hmin⟩

/-- Whenever the full-horizon linear OC feasible set is nonempty, a globally optimal trajectory
exists by compactness and continuity. -/
theorem exists_isLinearOCOptimal {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (hne : (G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρInit φInit s w).Nonempty) :
    ∃ (ρStar : Fin (m_T + 1) → Vw → ℝ) (φStar : Fin (m_T + 1) → E → ℝ)
      (μStar : Fin m_T → E → ℝ),
      G.IsLinearOCOptimal c γExp t ρMin ρMax φMin φMax μMax
        ρBar φBar μBar sBar ρInit φInit s w ρStar φStar μStar := by
  have hcont : Continuous fun z :
      (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
      G.cumulativeLinearCost c γExp φBar μBar z.2.1 z.2.2 := by
    simp only [cumulativeLinearCost_def]
    refine continuous_finsetSum Finset.univ _ fun m _ ↦
      (G.continuous_linearStepCost c γExp φBar μBar).comp (continuous_trajStepProj m)
  obtain ⟨⟨ρStar, φStar, μStar⟩, hmem, hmin⟩ :=
    (G.isCompact_linearOCFeasibleSet t ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρInit φInit s w).exists_isMinOn hne hcont.continuousOn
  exact ⟨ρStar, φStar, μStar, hmem, hmin⟩

/-- Convexity of full-horizon linear optimal control ensures every local minimizer on the
feasible trajectory set is globally optimal. -/
theorem isLinearOCOptimal_of_isLocalMinOn {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ)
    (γExp : ℝ) (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    {ρStar : Fin (m_T + 1) → Vw → ℝ} {φStar : Fin (m_T + 1) → E → ℝ}
    {μStar : Fin m_T → E → ℝ}
    (hmem : (ρStar, φStar, μStar) ∈
      G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρBar φBar μBar sBar ρInit φInit s w)
    (hloc : IsLocalMinOn
      (fun z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
        G.cumulativeLinearCost c γExp φBar μBar z.2.1 z.2.2)
      (G.linearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρBar φBar μBar sBar ρInit φInit s w)
      (ρStar, φStar, μStar)) :
    G.IsLinearOCOptimal c γExp t ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρInit φInit s w ρStar φStar μStar := by
  have hconv : ConvexOn ℝ Set.univ
      (fun z : (Fin (m_T + 1) → Vw → ℝ) × (Fin (m_T + 1) → E → ℝ) × (Fin m_T → E → ℝ) ↦
        G.cumulativeLinearCost c γExp φBar μBar z.2.1 z.2.2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [cumulativeLinearCost_def, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
      Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    exact (G.convexOn_linearStepCost c γExp φBar μBar).2
      (x := (x.1 m.succ, x.2.1 m.succ, x.2.2 m))
      (y := (y.1 m.succ, y.2.1 m.succ, y.2.2 m))
      trivial trivial ha hb hab
  refine ⟨hmem, IsMinOn.of_isLocalMinOn_of_convexOn hmem hloc ?_⟩
  exact hconv.subset (Set.subset_univ _)
    (G.convex_linearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρBar φBar μBar sBar ρInit φInit s w)

/-- Every recursive nonlinear MPC trajectory belongs to the full-horizon nonlinear OC feasible
trajectory set (`sec:MPC`). -/
theorem IsNonlinearMPCTrajectory.mem_nonlinearOCFeasibleSet {m_T : ℕ}
    {G : GasNetwork Vs Vw E} {c : E → ℝ} {γExp : ℝ} {t : Fin (m_T + 1) → ℝ}
    {ρMin ρMax : Vw → ℝ} {φMin φMax μMax : E → ℝ}
    {ρInit : Vw → ℝ} {φInit : E → ℝ} {s : Fin m_T → Vs → ℝ} {w : Fin m_T → Vw → ℝ}
    {ρ : Fin (m_T + 1) → Vw → ℝ} {φ : Fin (m_T + 1) → E → ℝ} {μ : Fin m_T → E → ℝ}
    (hmpc : G.IsNonlinearMPCTrajectory c γExp t ρMin ρMax φMin φMax μMax
      ρInit φInit s w ρ φ μ) :
    (ρ, φ, μ) ∈ G.nonlinearOCFeasibleSet t ρMin ρMax φMin φMax μMax ρInit φInit s w := by
  rw [isNonlinearMPCTrajectory_def] at hmpc
  rw [nonlinearOCFeasibleSet_def]
  refine ⟨hmpc.1, hmpc.2.1, fun m ↦ ?_⟩
  have hm := hmpc.2.2 m
  rw [isNonlinearMPCStepOptimal_def, nonlinearMPCStepFeasibleSet_def] at hm
  exact hm.1

/-- Suboptimality of recursive nonlinear MPC relative to full-horizon nonlinear optimal control
(`sec:MPC`, Section 8.2): the cumulative energy of an optimal full-horizon OC trajectory never
exceeds that of any recursive MPC trajectory. -/
theorem cumulativeNonlinearCost_oc_le_mpc {m_T : ℕ}
    {G : GasNetwork Vs Vw E} {c : E → ℝ} {γExp : ℝ} {t : Fin (m_T + 1) → ℝ}
    {ρMin ρMax : Vw → ℝ} {φMin φMax μMax : E → ℝ}
    {ρInit : Vw → ℝ} {φInit : E → ℝ} {s : Fin m_T → Vs → ℝ} {w : Fin m_T → Vw → ℝ}
    {ρOC : Fin (m_T + 1) → Vw → ℝ} {φOC : Fin (m_T + 1) → E → ℝ} {μOC : Fin m_T → E → ℝ}
    {ρMPC : Fin (m_T + 1) → Vw → ℝ} {φMPC : Fin (m_T + 1) → E → ℝ} {μMPC : Fin m_T → E → ℝ}
    (hoc : G.IsNonlinearOCOptimal c γExp t ρMin ρMax φMin φMax μMax
      ρInit φInit s w ρOC φOC μOC)
    (hmpc : G.IsNonlinearMPCTrajectory c γExp t ρMin ρMax φMin φMax μMax
      ρInit φInit s w ρMPC φMPC μMPC) :
    G.cumulativeNonlinearCost c γExp φOC μOC ≤ G.cumulativeNonlinearCost c γExp φMPC μMPC := by
  rw [isNonlinearOCOptimal_def] at hoc
  exact hoc.2 hmpc.mem_nonlinearOCFeasibleSet

end OptimalControlTrajectories

section ComplexityScaling
variable {Vs Vw E : Type*} [Fintype Vw] [Fintype E]

/-- Canonical bijection between compressor profiles constrained by $\mu_k = 1$ off $\mathcal{C}$
and unrestricted control vectors on `G.compressorFinset`. -/
noncomputable def admissibleCompressorSubtypeEquiv (G : GasNetwork Vs Vw E) :
    {μ : E → ℝ // ∀ k ∉ G.compressors, μ k = 1} ≃ (G.compressorFinset → ℝ) where
  toFun μ k := μ.1 k.1
  invFun u := by
    classical
    exact ⟨fun k ↦ if hk : k ∈ G.compressorFinset then u ⟨k, hk⟩ else 1,
      fun k hk ↦ dite_eq_right (by rwa [mem_compressorFinset_iff])⟩
  left_inv μ := by
    classical
    ext k; dsimp only
    split_ifs with hk
    · rfl
    · rw [mem_compressorFinset_iff] at hk; exact (μ.2 k hk).symm
  right_inv u := by
    classical
    ext ⟨k, hk⟩; exact dite_eq_left hk

/-- Number of active single-step optimization variables $n_{\mathrm{MPC}} = E + V_w + C$ in MPC
(Theorem 4 proof). -/
noncomputable def singleStepVarCount (G : GasNetwork Vs Vw E) : ℕ :=
  Fintype.card E + Fintype.card Vw + G.compressorFinset.card

lemma singleStepVarCount_def (G : GasNetwork Vs Vw E) :
    G.singleStepVarCount = Fintype.card E + Fintype.card Vw + G.compressorFinset.card := by rfl

/-- Total number of optimization variables $n_{\mathrm{OC}} = m_T (E + V_w + C)$ in full-horizon
optimal control over $m_T$ time segments (Theorem 4 proof). -/
noncomputable def ocVarCount (G : GasNetwork Vs Vw E) (m_T : ℕ) : ℕ := m_T * G.singleStepVarCount

lemma ocVarCount_def (G : GasNetwork Vs Vw E) (m_T : ℕ) :
    G.ocVarCount m_T = m_T * G.singleStepVarCount := by rfl

/-- The index set `E ⊕ Vw ⊕ G.compressorFinset` of active single-step variables has cardinality
`G.singleStepVarCount`. -/
theorem card_singleStepVarIndex (G : GasNetwork Vs Vw E) :
    Fintype.card (E ⊕ Vw ⊕ G.compressorFinset) = G.singleStepVarCount := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, singleStepVarCount_def, add_assoc]

/-- The index set `Fin m_T × (E ⊕ Vw ⊕ G.compressorFinset)` of active full-horizon OC variables
has cardinality `G.ocVarCount m_T`. -/
theorem card_ocVarIndex (G : GasNetwork Vs Vw E) (m_T : ℕ) :
    Fintype.card (Fin m_T × (E ⊕ Vw ⊕ G.compressorFinset)) = G.ocVarCount m_T := by
  rw [Fintype.card_prod, Fintype.card_fin, G.card_singleStepVarIndex, ocVarCount_def]

/-- Any connected gas network with nonempty supply and withdrawal node sets has strictly positive
single-step decision-variable dimension $E + V_w + C > 0$. -/
theorem singleStepVarCount_pos [Nonempty Vs] [Nonempty Vw] (G : GasNetwork Vs Vw E) :
    0 < G.singleStepVarCount := by
  have : Nonempty E := G.nonempty_edges
  rw [singleStepVarCount_def]
  have hE : 0 < Fintype.card E := Fintype.card_pos
  omega

/-- Vaidya's worst-case linear-program complexity scaling function $n^{2.5} = n^{5/2}$. -/
noncomputable def lpWorstCaseScale (n : ℕ) : ℝ := (n : ℝ) ^ (5 / 2 : ℝ)

lemma lpWorstCaseScale_def (n : ℕ) : lpWorstCaseScale n = (n : ℝ) ^ (5 / 2 : ℝ) := by rfl

/-- Worst-case linear OC computational complexity scaling $(m_T (E + V_w + C))^{2.5}$. -/
noncomputable def linearOCScale (G : GasNetwork Vs Vw E) (m_T : ℕ) : ℝ :=
  lpWorstCaseScale (G.ocVarCount m_T)

lemma linearOCScale_def (G : GasNetwork Vs Vw E) (m_T : ℕ) :
    G.linearOCScale m_T = lpWorstCaseScale (G.ocVarCount m_T) := by rfl

/-- Cumulative worst-case linear MPC computational complexity scaling
$\sum_{m=1}^{m_T} (E + V_w + C)^{2.5}$ across $m_T$ time segments. -/
noncomputable def linearMPCScale (G : GasNetwork Vs Vw E) (m_T : ℕ) : ℝ :=
  ∑ _ : Fin m_T, lpWorstCaseScale G.singleStepVarCount

lemma linearMPCScale_def (G : GasNetwork Vs Vw E) (m_T : ℕ) :
    G.linearMPCScale m_T = ∑ _ : Fin m_T, lpWorstCaseScale G.singleStepVarCount := by rfl

/-- Cumulative worst-case linear MPC cost scales linearly in $m_T$ as
$m_T (E + V_w + C)^{2.5}$. -/
theorem linearMPCScale_eq (G : GasNetwork Vs Vw E) (m_T : ℕ) :
    G.linearMPCScale m_T = (m_T : ℝ) * (G.singleStepVarCount : ℝ) ^ (5 / 2 : ℝ) := by
  rw [linearMPCScale_def, lpWorstCaseScale_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Worst-case linear OC cost scales as $m_T^{2.5} (E + V_w + C)^{2.5}$. -/
theorem linearOCScale_eq (G : GasNetwork Vs Vw E) (m_T : ℕ) :
    G.linearOCScale m_T = (m_T : ℝ) ^ (5 / 2 : ℝ) * (G.singleStepVarCount : ℝ) ^ (5 / 2 : ℝ) := by
  rw [linearOCScale_def, lpWorstCaseScale_def, ocVarCount_def, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m_T) (Nat.cast_nonneg _)]

/-- Multiplicative identity `linearOCScale m_T = m_T ^ (3/2) * linearMPCScale m_T`. -/
theorem linearOCScale_eq_mul_linearMPCScale (G : GasNetwork Vs Vw E) (m_T : ℕ) :
    G.linearOCScale m_T = (m_T : ℝ) ^ (3 / 2 : ℝ) * G.linearMPCScale m_T := by
  rw [G.linearOCScale_eq, G.linearMPCScale_eq]
  rcases Nat.eq_zero_or_pos m_T with rfl | hm
  · simp [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
  · have hm_pos : (0 : ℝ) < (m_T : ℝ) := Nat.cast_pos.mpr hm
    have hexp : (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 := by norm_num
    rw [hexp, Real.rpow_add hm_pos, Real.rpow_one]
    ring

/-- **Theorem 4 (`sec:MPC`)**: For any connected gas network with nonempty supply and withdrawal
node sets and any $m_T > 0$ time samples, the worst-case computational complexity of linear OC is
$m_T^{1.5} = m_T^{3/2}$ times larger than that of linear MPC. -/
theorem linearOCScale_div_linearMPCScale [Nonempty Vs] [Nonempty Vw]
    (G : GasNetwork Vs Vw E) {m_T : ℕ} (hm : 0 < m_T) :
    G.linearOCScale m_T / G.linearMPCScale m_T = (m_T : ℝ) ^ (3 / 2 : ℝ) := by
  rw [G.linearOCScale_eq_mul_linearMPCScale, mul_div_cancel_right₀]
  rw [G.linearMPCScale_eq]
  have hm_pos : (0 : ℝ) < (m_T : ℝ) := Nat.cast_pos.mpr hm
  have hv_pos : (0 : ℝ) < (G.singleStepVarCount : ℝ) := Nat.cast_pos.mpr G.singleStepVarCount_pos
  exact mul_ne_zero hm_pos.ne' (Real.rpow_pos_of_pos hv_pos _).ne'

/-- Asymptotic $\Theta$ formulation of Theorem 4 as $m_T \to \infty$. -/
theorem isTheta_linearOCScale_mul_linearMPCScale (G : GasNetwork Vs Vw E) :
    G.linearOCScale =Θ[Filter.atTop]
      fun m_T : ℕ ↦ (m_T : ℝ) ^ (3 / 2 : ℝ) * G.linearMPCScale m_T :=
  (Filter.EventuallyEq.of_eq (funext G.linearOCScale_eq_mul_linearMPCScale)).isTheta

/-- Asymptotic $\Theta$ transfer for any worst-case LP solver cost function
`cost =Θ[atTop] n^{5/2}`: full-horizon linear OC scales as
$\Theta(m_T^{5/2} (E + V_w + C)^{5/2})$. -/
theorem isTheta_linearOCScale_of_isTheta_lpCost [Nonempty Vs] [Nonempty Vw]
    (G : GasNetwork Vs Vw E) {cost : ℕ → ℝ} (hcost : cost =Θ[Filter.atTop] lpWorstCaseScale) :
    (fun m_T : ℕ ↦ cost (G.ocVarCount m_T)) =Θ[Filter.atTop]
      fun m_T : ℕ ↦ (m_T : ℝ) ^ (5 / 2 : ℝ) * (G.singleStepVarCount : ℝ) ^ (5 / 2 : ℝ) := by
  have htend : Filter.Tendsto (fun m_T : ℕ ↦ G.ocVarCount m_T) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨b, fun n hn ↦ ?_⟩; rw [ocVarCount_def]
    calc b ≤ n := hn
      _ = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * G.singleStepVarCount := Nat.mul_le_mul_left n G.singleStepVarCount_pos
  have hcomp := hcost.comp_tendsto htend
  exact ⟨hcomp.1.congr' Filter.EventuallyEq.rfl (Filter.Eventually.of_forall G.linearOCScale_eq),
    hcomp.2.congr' (Filter.Eventually.of_forall G.linearOCScale_eq) Filter.EventuallyEq.rfl⟩

/-- Hourly sampling over a 24-hour operational window ($m_T = 24$) yields a worst-case scaling
ratio $24^{1.5} > 100$, exceeding two orders of magnitude (Theorem 4 proof). -/
theorem twentyFour_rpow_three_halves_gt_hundred : (100 : ℝ) < (24 : ℝ) ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 100)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 24) _) (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24)]
  norm_num

end ComplexityScaling

/-! ### Part 4: Relative Error Metrics (Section 9 (autosam.tex:725-727)) and Benchmarks -/

section RelativeErrorAndBenchmarks

/-- Maximum symmetric percentage relative error across sample indices (Section 9
(autosam.tex:725-727)):
$2 \max_m \frac{\|u_{\mathrm{non}}(t_m) - u_{\mathrm{lin}}(t_m)\|}
{\|u_{\mathrm{non}}(t_m) + u_{\mathrm{lin}}(t_m)\|} \times 100\%$. -/
noncomputable def maxSymmetricRelError {ι : Type*} [Fintype ι] {m_T : ℕ} [NeZero m_T]
    (uNon uLin : Fin m_T → ι → ℝ) : ℝ :=
  2 * (Finset.univ.sup' Finset.univ_nonempty
    fun m ↦ ‖uNon m - uLin m‖ / ‖uNon m + uLin m‖) * 100

lemma maxSymmetricRelError_def {ι : Type*} [Fintype ι] {m_T : ℕ} [NeZero m_T]
    (uNon uLin : Fin m_T → ι → ℝ) :
    maxSymmetricRelError uNon uLin =
      2 * (Finset.univ.sup' Finset.univ_nonempty fun m ↦
        ‖uNon m - uLin m‖ / ‖uNon m + uLin m‖) * 100 := by rfl

/-- Maximum symmetric percentage relative density error $\bm{E}_{\bm{\rho}}$
(Section 9 (autosam.tex:725-727)). -/
noncomputable def densityRelError {Vw : Type*} [Fintype Vw] {m_T : ℕ} [NeZero m_T]
    (ρNon ρLin : Fin m_T → Vw → ℝ) : ℝ :=
  maxSymmetricRelError ρNon ρLin

lemma densityRelError_def {Vw : Type*} [Fintype Vw] {m_T : ℕ} [NeZero m_T]
    (ρNon ρLin : Fin m_T → Vw → ℝ) :
    densityRelError ρNon ρLin = maxSymmetricRelError ρNon ρLin := by rfl

/-- Maximum symmetric percentage relative mass-flux error $\bm{E}_{\varphi}$
(Section 9 (autosam.tex:725-727)). -/
noncomputable def fluxRelError {E : Type*} [Fintype E] {m_T : ℕ} [NeZero m_T]
    (φNon φLin : Fin m_T → E → ℝ) : ℝ :=
  maxSymmetricRelError φNon φLin

lemma fluxRelError_def {E : Type*} [Fintype E] {m_T : ℕ} [NeZero m_T]
    (φNon φLin : Fin m_T → E → ℝ) :
    fluxRelError φNon φLin = maxSymmetricRelError φNon φLin := by rfl

/-- Maximum symmetric percentage relative compressor-ratio error $\bm{E}_{\mu}$
(Section 9 (autosam.tex:725-727)). -/
noncomputable def compressorRelError {E : Type*} [Fintype E] {m_T : ℕ} [NeZero m_T]
    (μNon μLin : Fin m_T → E → ℝ) : ℝ :=
  maxSymmetricRelError μNon μLin

lemma compressorRelError_def {E : Type*} [Fintype E] {m_T : ℕ} [NeZero m_T]
    (μNon μLin : Fin m_T → E → ℝ) :
    compressorRelError μNon μLin = maxSymmetricRelError μNon μLin := by rfl

/-- `maxSymmetricRelError` is always nonnegative. -/
theorem maxSymmetricRelError_nonneg {ι : Type*} [Fintype ι] {m_T : ℕ} [NeZero m_T]
    (uNon uLin : Fin m_T → ι → ℝ) :
    0 ≤ maxSymmetricRelError uNon uLin := by
  rw [maxSymmetricRelError_def]
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      fun m ↦ ‖uNon m - uLin m‖ / ‖uNon m + uLin m‖ :=
    le_trans (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.le_sup' (fun m ↦ ‖uNon m - uLin m‖ / ‖uNon m + uLin m‖)
        (Finset.mem_univ (0 : Fin m_T)))
  linarith

/-- `maxSymmetricRelError` is symmetric in `uNon` and `uLin`. -/
theorem maxSymmetricRelError_comm {ι : Type*} [Fintype ι] {m_T : ℕ} [NeZero m_T]
    (uNon uLin : Fin m_T → ι → ℝ) :
    maxSymmetricRelError uNon uLin = maxSymmetricRelError uLin uNon := by
  simp only [maxSymmetricRelError_def, norm_sub_rev, add_comm]

/-- `maxSymmetricRelError` vanishes identically when the nonlinear and linear trajectories agree. -/
@[simp] theorem maxSymmetricRelError_self {ι : Type*} [Fintype ι] {m_T : ℕ} [NeZero m_T]
    (u : Fin m_T → ι → ℝ) :
    maxSymmetricRelError u u = 0 := by
  rw [maxSymmetricRelError_def]
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖u m - u m‖ / ‖u m + u m‖) = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (by simp)
  rw [hsup]; ring

/-- Under non-canceling trajectories `uNon m + uLin m ≠ 0`, `maxSymmetricRelError uNon uLin = 0`
if and only if `uNon = uLin`. -/
theorem maxSymmetricRelError_eq_zero_iff {ι : Type*} [Fintype ι] {m_T : ℕ} [NeZero m_T]
    {uNon uLin : Fin m_T → ι → ℝ} (hsum : ∀ m : Fin m_T, uNon m + uLin m ≠ 0) :
    maxSymmetricRelError uNon uLin = 0 ↔ uNon = uLin := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact maxSymmetricRelError_self uNon⟩
  rw [maxSymmetricRelError_def] at h
  have hsup0 : (Finset.univ.sup' Finset.univ_nonempty
      fun m ↦ ‖uNon m - uLin m‖ / ‖uNon m + uLin m‖) = 0 := by linarith
  funext m
  have hm_le : ‖uNon m - uLin m‖ / ‖uNon m + uLin m‖ ≤ 0 :=
    hsup0 ▸ Finset.le_sup' (fun m' ↦ ‖uNon m' - uLin m'‖ / ‖uNon m' + uLin m'‖)
      (Finset.mem_univ m)
  have hden : 0 < ‖uNon m + uLin m‖ := norm_pos_iff.mpr (hsum m)
  have hnum : ‖uNon m - uLin m‖ ≤ 0 := by
    have := (div_le_iff₀ hden).mp hm_le; linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnum)

/-- Quantitative upper bound on `maxSymmetricRelError`: if `‖uNon m - uLin m‖ ≤ κ ‖uNon m‖`
with `0 ≤ κ < 2` and `uNon m ≠ 0`, then `maxSymmetricRelError uNon uLin ≤ 200 * κ / (2 - κ)`. -/
theorem maxSymmetricRelError_le_of_rel_bound {ι : Type*} [Fintype ι] {m_T : ℕ} [NeZero m_T]
    {uNon uLin : Fin m_T → ι → ℝ} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ2 : κ < 2)
    (hu : ∀ m : Fin m_T, uNon m ≠ 0)
    (hrel : ∀ m : Fin m_T, ‖uNon m - uLin m‖ ≤ κ * ‖uNon m‖) :
    maxSymmetricRelError uNon uLin ≤ 200 * κ / (2 - κ) := by
  rw [maxSymmetricRelError_def]
  have h2κ : 0 < 2 - κ := sub_pos.mpr hκ2
  have hsup : (Finset.univ.sup' Finset.univ_nonempty
      fun m ↦ ‖uNon m - uLin m‖ / ‖uNon m + uLin m‖) ≤ κ / (2 - κ) := by
    refine Finset.sup'_le _ _ fun m _ ↦ ?_
    have hunorm : 0 < ‖uNon m‖ := norm_pos_iff.mpr (hu m)
    have hsplit : (2 : ℝ) • uNon m - (uNon m - uLin m) = uNon m + uLin m := by rw [two_smul]; abel
    have htri : 2 * ‖uNon m‖ - ‖uNon m - uLin m‖ ≤ ‖uNon m + uLin m‖ := by
      have h1 := norm_sub_norm_le ((2 : ℝ) • uNon m) (uNon m - uLin m)
      rwa [hsplit, norm_smul, Real.norm_ofNat] at h1
    have hden_ge : (2 - κ) * ‖uNon m‖ ≤ ‖uNon m + uLin m‖ := by have := hrel m; nlinarith
    have hden_pos : 0 < ‖uNon m + uLin m‖ := lt_of_lt_of_le (mul_pos h2κ hunorm) hden_ge
    rw [div_le_div_iff₀ hden_pos h2κ]
    calc ‖uNon m - uLin m‖ * (2 - κ) ≤ (κ * ‖uNon m‖) * (2 - κ) :=
          mul_le_mul_of_nonneg_right (hrel m) h2κ.le
      _ = κ * ((2 - κ) * ‖uNon m‖) := by ring
      _ ≤ κ * ‖uNon m + uLin m‖ := mul_le_mul_of_nonneg_left hden_ge hκ0
  calc 2 * (Finset.univ.sup' Finset.univ_nonempty
        fun m ↦ ‖uNon m - uLin m‖ / ‖uNon m + uLin m‖) * 100
      ≤ 2 * (κ / (2 - κ)) * 100 := by linarith
    _ = 200 * κ / (2 - κ) := by ring

/-- Spatial edge refinement preserves the number of compressor stations bijectively. -/
theorem card_compressorFinset_refineGasNetwork {Vs Vw E : Type*} [Fintype E]
    (G : GasNetwork Vs Vw E) (subdiv : E → ℕ) (hsub : ∀ k : E, 0 < subdiv k) :
    (G.refineGasNetwork subdiv hsub).compressorFinset.card = G.compressorFinset.card := by
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    rw [mem_compressorFinset_iff, mem_compressors_refineGasNetwork_iff] at he
    exact mem_compressorFinset_iff.mpr he.1
  · intro ⟨k₁, s₁⟩ he₁ ⟨k₂, s₂⟩ he₂ h
    dsimp only at h; subst h
    rw [mem_compressorFinset_iff, mem_compressors_refineGasNetwork_iff] at he₁ he₂
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (he₁.2.trans he₂.2.symm)))
  · intro k hk
    refine ⟨⟨k, ⟨0, hsub k⟩⟩, ?_, rfl⟩
    rw [mem_compressorFinset_iff, mem_compressors_refineGasNetwork_iff]
    exact ⟨mem_compressorFinset_iff.mp hk, rfl⟩

/-- The 5-node cyclic benchmark network `fiveNodeCyclicNetwork` has `3` compressor stations. -/
theorem card_compressorFinset_fiveNodeCyclicNetwork :
    fiveNodeCyclicNetwork.compressorFinset.card = 3 := by
  have heq : fiveNodeCyclicNetwork.compressorFinset = ({0, 1, 3} : Finset (Fin 5)) := by
    ext k; rw [mem_compressorFinset_iff, fiveNodeCyclicNetwork_compressors]
    fin_cases k <;> decide
  rw [heq]; decide

/-- The spatially refined 5-node cyclic network `fiveNodeCyclicRefined` has `3` compressor
segments (located at the inlet segments `(0, 0)`, `(1, 0)`, `(3, 0)`). -/
theorem card_compressorFinset_fiveNodeCyclicRefined :
    fiveNodeCyclicRefined.compressorFinset.card = 3 := by
  rw [fiveNodeCyclicRefined_def, card_compressorFinset_refineGasNetwork,
    card_compressorFinset_fiveNodeCyclicNetwork]

/-- The refined 5-node cyclic benchmark has `48 + 47 + 3 = 98` single-step MPC decision
variables (`sec:results`, Section 9.1). -/
theorem singleStepVarCount_fiveNodeCyclicRefined :
    fiveNodeCyclicRefined.singleStepVarCount = 98 := by
  rw [singleStepVarCount_def, card_fiveNodeCyclic_refinedEdge, card_fiveNodeCyclic_refinedVw,
    card_compressorFinset_fiveNodeCyclicRefined]

/-- Over a 24-hour window with hourly sampling ($m_T = 24$), full-horizon OC on the refined
5-node cyclic benchmark involves $24 \times 98 = 2352$ optimization variables, and the worst-case
linear OC to linear MPC complexity ratio exceeds `100`. -/
theorem ocVarCount_fiveNodeCyclicRefined_24 :
    fiveNodeCyclicRefined.ocVarCount 24 = 2352 ∧
      (100 : ℝ) < fiveNodeCyclicRefined.linearOCScale 24 /
        fiveNodeCyclicRefined.linearMPCScale 24 := by
  refine ⟨?_, ?_⟩
  · rw [ocVarCount_def, singleStepVarCount_fiveNodeCyclicRefined]
  · rw [fiveNodeCyclicRefined.linearOCScale_div_linearMPCScale (by decide)]
    exact twentyFour_rpow_three_halves_gt_hundred

private lemma fiveNodeCyclicRefined_equilibrium_bounds_and_steady :
    fiveNodeCyclicRefined.InOperationalBounds
        (fun _ ↦ 21) (fun _ ↦ 35) (fun _ ↦ 0) (fun _ ↦ 500) (fun _ ↦ 1.7)
        (fun _ ↦ 21) (fun _ ↦ 0) (fun _ ↦ 1) ∧
      fiveNodeCyclicRefined.nonlinearStateRhs
        (fun _ ↦ 21) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 21) (fun _ ↦ 0) = 0 := by
  refine ⟨by rw [inOperationalBounds_iff]; exact ⟨fun _ ↦ ⟨le_rfl, by norm_num⟩,
      fun _ ↦ ⟨le_rfl, by norm_num⟩, fiveNodeCyclicRefined.isAdmissibleCompressor_one,
      fun _ _ ↦ by norm_num⟩, ?_⟩
  ext u; rcases u with j | e
  · rw [nonlinearStateRhs_inl, nonlinearDensityRhs_def]
    change (fiveNodeCyclicRefined.massMatrix⁻¹ *ᵥ
      (((fiveNodeCyclicRefined.signedIncidenceᵀ * fiveNodeCyclicRefined.areaMatrix) *ᵥ 0) -
        0)) j = 0
    simp
  · rw [nonlinearStateRhs_inr, nonlinearFluxRhs_apply, Pi.zero_apply]
    have hsrc : Sum.elim (fun _ : Fin 1 ↦ (21 : ℝ))
        (fun _ : RefinedVw (Fin 4) (Fin 5) fiveNodeCyclicSubdiv ↦ (21 : ℝ))
        (fiveNodeCyclicRefined.src e) = 21 := by cases fiveNodeCyclicRefined.src e <;> rfl
    rw [hsrc]; ring

/-- Non-vacuity and equilibrium global optimality on `fiveNodeCyclicRefined` under the Section 9.1
operational bounds ($\bm{s}_{\mathrm{blue}} = 21$, $\bm{\rho}^{\min} = 21$,
$\bm{\rho}^{\max} = 35$, $\varphi^{\min} = 0$, $\varphi^{\max} = 500$, $\mu^{\max} = 1.7$):
the uniform stationary profile $(\bm{\rho}_0 \equiv 21, \varphi_0 \equiv 0, \mu_0 \equiv 1)$ is
feasible and globally optimal for single-step nonlinear MPC with zero compressor energy. -/
theorem fiveNodeCyclicRefined_isNonlinearMPCStepOptimal_equilibrium
    {c : RefinedEdge (Fin 5) fiveNodeCyclicSubdiv → ℝ}
    (hc : ∀ e ∈ fiveNodeCyclicRefined.compressors, 0 ≤ c e)
    {γExp : ℝ} (hγ : 1 < γExp) (Δt : ℝ) :
    fiveNodeCyclicRefined.IsNonlinearMPCStepOptimal c γExp Δt
      (fun _ ↦ 21) (fun _ ↦ 35) (fun _ ↦ 0) (fun _ ↦ 500) (fun _ ↦ 1.7)
      (fun _ ↦ 21) (fun _ ↦ 0) (fun _ ↦ 21) (fun _ ↦ 0)
      (fun _ ↦ 21) (fun _ ↦ 0) (fun _ ↦ 1) := by
  obtain ⟨hb, hsteady⟩ := fiveNodeCyclicRefined_equilibrium_bounds_and_steady
  have hstep := isNonlinearEulerStep_of_steady Δt (fun _ ↦ by norm_num) hsteady
  rw [isNonlinearMPCStepOptimal_def, nonlinearMPCStepFeasibleSet_def]
  refine ⟨⟨hb, hstep⟩, fun x hx ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, inOperationalBounds_iff] at hx
  dsimp only [Set.mem_ofPred_eq]
  rw [nonlinearStepCost_eq_zero_of_mu_eq_one c γExp (fun _ ↦ 0) (fun _ _ ↦ rfl)]
  exact nonlinearStepCost_nonneg hγ hc (fun e _ ↦ (hx.1.2.1 e).1) hx.1.2.2.1

/-- Existence of a globally optimal single-step linear MPC solution on `fiveNodeCyclicRefined`
under the Section 9.1 operational bounds at the uniform stationary operating point. -/
theorem exists_isLinearMPCStepOptimal_fiveNodeCyclicRefined
    (c : RefinedEdge (Fin 5) fiveNodeCyclicSubdiv → ℝ) (γExp Δt : ℝ) :
    ∃ (ρStar : RefinedVw (Fin 4) (Fin 5) fiveNodeCyclicSubdiv → ℝ)
      (φStar μStar : RefinedEdge (Fin 5) fiveNodeCyclicSubdiv → ℝ),
      fiveNodeCyclicRefined.IsLinearMPCStepOptimal c γExp Δt
        (fun _ ↦ 21) (fun _ ↦ 35) (fun _ ↦ 0) (fun _ ↦ 500) (fun _ ↦ 1.7)
        (fun _ ↦ 21) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 21)
        (fun _ ↦ 21) (fun _ ↦ 0) (fun _ ↦ 21) (fun _ ↦ 0)
        ρStar φStar μStar := by
  obtain ⟨hb, hsteady⟩ := fiveNodeCyclicRefined_equilibrium_bounds_and_steady
  have hlin := isLinearEulerStep_of_nonlinear_steady Δt (fun _ ↦ by norm_num) hsteady
  refine fiveNodeCyclicRefined.exists_isLinearMPCStepOptimal c γExp Δt
    (fun _ ↦ 21) (fun _ ↦ 35) (fun _ ↦ 0) (fun _ ↦ 500) (fun _ ↦ 1.7)
    (fun _ ↦ 21) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 21)
    (fun _ ↦ 21) (fun _ ↦ 0) (fun _ ↦ 21) (fun _ ↦ 0)
    ⟨(fun _ ↦ 21, fun _ ↦ 0, fun _ ↦ 1), ?_⟩
  rw [linearMPCStepFeasibleSet_def]
  exact ⟨hb, hlin⟩

/-- Multi-step nonlinear MPC trajectory witness on `fiveNodeCyclicRefined` over any horizon $m_T$
and sampling grid $t$: the uniform stationary profile $(\bm{\rho}_0 \equiv 21, \varphi_0 \equiv 0,
\mu_0 \equiv 1)$ is a recursive nonlinear MPC trajectory under Section 9.1 operational bounds. -/
theorem fiveNodeCyclicRefined_isNonlinearMPCTrajectory_equilibrium {m_T : ℕ}
    {c : RefinedEdge (Fin 5) fiveNodeCyclicSubdiv → ℝ}
    (hc : ∀ e ∈ fiveNodeCyclicRefined.compressors, 0 ≤ c e)
    {γExp : ℝ} (hγ : 1 < γExp) (t : Fin (m_T + 1) → ℝ) :
    fiveNodeCyclicRefined.IsNonlinearMPCTrajectory c γExp t
      (fun _ ↦ 21) (fun _ ↦ 35) (fun _ ↦ 0) (fun _ ↦ 500) (fun _ ↦ 1.7)
      (fun _ ↦ 21) (fun _ ↦ 0) (fun _ _ ↦ 21) (fun _ _ ↦ 0)
      (fun _ _ ↦ 21) (fun _ _ ↦ 0) (fun _ _ ↦ 1) := by
  obtain ⟨hb, hsteady⟩ := fiveNodeCyclicRefined_equilibrium_bounds_and_steady
  exact fiveNodeCyclicRefined.isNonlinearMPCTrajectory_of_steady c γExp t
    (fun _ ↦ 21) (fun _ ↦ 35) (fun _ ↦ 0) (fun _ ↦ 500) (fun _ ↦ 1.7)
    (fun _ ↦ 21) (fun _ ↦ 0) (fun _ _ ↦ 21) (fun _ _ ↦ 0)
    hγ hc (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) hb (fun _ ↦ hsteady)

/-- Multi-step adaptive linear MPC trajectory witness on `fiveNodeCyclicRefined` over any horizon
$m_T$ and sampling grid $t$ under Section 9.1 operational bounds at the uniform stationary
equilibrium. -/
theorem fiveNodeCyclicRefined_isLinearMPCTrajectory_equilibrium {m_T : ℕ}
    {c : RefinedEdge (Fin 5) fiveNodeCyclicSubdiv → ℝ}
    (hc : ∀ e ∈ fiveNodeCyclicRefined.compressors, 0 ≤ c e)
    {γExp : ℝ} (hγ : 1 < γExp) (t : Fin (m_T + 1) → ℝ) :
    fiveNodeCyclicRefined.IsLinearMPCTrajectory c γExp t
      (fun _ ↦ 21) (fun _ ↦ 35) (fun _ ↦ 0) (fun _ ↦ 500) (fun _ ↦ 1.7)
      (fun _ ↦ 21) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 21) (fun _ _ ↦ 21) (fun _ _ ↦ 0)
      (fun _ _ ↦ 21) (fun _ _ ↦ 0) (fun _ _ ↦ 1) := by
  obtain ⟨hb, hsteady⟩ := fiveNodeCyclicRefined_equilibrium_bounds_and_steady
  exact fiveNodeCyclicRefined.isLinearMPCTrajectory_of_steady c γExp t
    (fun _ ↦ 21) (fun _ ↦ 35) (fun _ ↦ 0) (fun _ ↦ 500) (fun _ ↦ 1.7)
    (fun _ ↦ 21) (fun _ ↦ 0) (fun _ ↦ 21) (fun _ ↦ 0)
    hγ hc (fun _ _ ↦ le_rfl) (fun _ ↦ by norm_num) hb hsteady

/-- Full-horizon nonlinear OC global optimality witness on `fiveNodeCyclicRefined` over any
horizon $m_T$ and sampling grid $t$: the uniform stationary profile $(\bm{\rho}_0 \equiv 21,
\varphi_0 \equiv 0, \mu_0 \equiv 1)$ achieves the global minimum zero cumulative compressor energy
over the full-horizon nonlinear OC feasible set. -/
theorem fiveNodeCyclicRefined_isNonlinearOCOptimal_equilibrium {m_T : ℕ}
    {c : RefinedEdge (Fin 5) fiveNodeCyclicSubdiv → ℝ}
    (hc : ∀ e ∈ fiveNodeCyclicRefined.compressors, 0 ≤ c e)
    {γExp : ℝ} (hγ : 1 < γExp) (t : Fin (m_T + 1) → ℝ) :
    fiveNodeCyclicRefined.IsNonlinearOCOptimal c γExp t
      (fun _ ↦ 21) (fun _ ↦ 35) (fun _ ↦ 0) (fun _ ↦ 500) (fun _ ↦ 1.7)
      (fun _ ↦ 21) (fun _ ↦ 0) (fun _ _ ↦ 21) (fun _ _ ↦ 0)
      (fun _ _ ↦ 21) (fun _ _ ↦ 0) (fun _ _ ↦ 1) := by
  have hmpc := fiveNodeCyclicRefined_isNonlinearMPCTrajectory_equilibrium hc hγ t
  rw [isNonlinearOCOptimal_def]
  refine ⟨hmpc.mem_nonlinearOCFeasibleSet, fun z hz ↦ ?_⟩
  rw [nonlinearOCFeasibleSet_def] at hz
  dsimp only [Set.mem_ofPred_eq]
  rw [cumulativeNonlinearCost_def, cumulativeNonlinearCost_def]
  have hzero : ∑ _ : Fin m_T,
      fiveNodeCyclicRefined.nonlinearStepCost c γExp (fun _ ↦ 0) (fun _ ↦ 1) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦
      nonlinearStepCost_eq_zero_of_mu_eq_one c γExp (fun _ ↦ 0) (fun _ _ ↦ rfl)
  rw [hzero]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  have hm := (hz.2.2 m).1
  rw [inOperationalBounds_iff] at hm
  exact nonlinearStepCost_nonneg hγ hc (fun e _ ↦ (hm.2.1 e).1) hm.2.2.1

/-- Concrete joint instantiation of `cumulativeNonlinearCost_oc_le_mpc` on
`fiveNodeCyclicRefined` over any horizon $m_T$ and sampling grid $t$, witnessing that both
`IsNonlinearOCOptimal` and `IsNonlinearMPCTrajectory` are jointly inhabited on the benchmark
network. -/
theorem fiveNodeCyclicRefined_cumulativeNonlinearCost_oc_le_mpc {m_T : ℕ}
    {c : RefinedEdge (Fin 5) fiveNodeCyclicSubdiv → ℝ}
    (hc : ∀ e ∈ fiveNodeCyclicRefined.compressors, 0 ≤ c e)
    {γExp : ℝ} (hγ : 1 < γExp) (t : Fin (m_T + 1) → ℝ) :
    ∃ (ρOC : Fin (m_T + 1) → RefinedVw (Fin 4) (Fin 5) fiveNodeCyclicSubdiv → ℝ)
      (φOC : Fin (m_T + 1) → RefinedEdge (Fin 5) fiveNodeCyclicSubdiv → ℝ)
      (μOC : Fin m_T → RefinedEdge (Fin 5) fiveNodeCyclicSubdiv → ℝ)
      (ρMPC : Fin (m_T + 1) → RefinedVw (Fin 4) (Fin 5) fiveNodeCyclicSubdiv → ℝ)
      (φMPC : Fin (m_T + 1) → RefinedEdge (Fin 5) fiveNodeCyclicSubdiv → ℝ)
      (μMPC : Fin m_T → RefinedEdge (Fin 5) fiveNodeCyclicSubdiv → ℝ),
      fiveNodeCyclicRefined.IsNonlinearOCOptimal c γExp t
          (fun _ ↦ 21) (fun _ ↦ 35) (fun _ ↦ 0) (fun _ ↦ 500) (fun _ ↦ 1.7)
          (fun _ ↦ 21) (fun _ ↦ 0) (fun _ _ ↦ 21) (fun _ _ ↦ 0) ρOC φOC μOC ∧
        fiveNodeCyclicRefined.IsNonlinearMPCTrajectory c γExp t
          (fun _ ↦ 21) (fun _ ↦ 35) (fun _ ↦ 0) (fun _ ↦ 500) (fun _ ↦ 1.7)
          (fun _ ↦ 21) (fun _ ↦ 0) (fun _ _ ↦ 21) (fun _ _ ↦ 0) ρMPC φMPC μMPC ∧
        fiveNodeCyclicRefined.cumulativeNonlinearCost c γExp φOC μOC ≤
          fiveNodeCyclicRefined.cumulativeNonlinearCost c γExp φMPC μMPC := by
  have hoc := fiveNodeCyclicRefined_isNonlinearOCOptimal_equilibrium hc hγ t
  have hmpc := fiveNodeCyclicRefined_isNonlinearMPCTrajectory_equilibrium hc hγ t
  exact ⟨fun _ _ ↦ 21, fun _ _ ↦ 0, fun _ _ ↦ 1,
    fun _ _ ↦ 21, fun _ _ ↦ 0, fun _ _ ↦ 1,
    hoc, hmpc, cumulativeNonlinearCost_oc_le_mpc hoc hmpc⟩

/-- For any gas network `G : GasNetwork Vs Vw E` with `|Vw| = |E|` (such as any single-supply
tree) and any strictly positive edge subdivision `subdiv : E → ℕ`, the refined network satisfies
`|\hat{V}_w| = |\hat{\mathcal{E}}|`, total state-space dimension `2|\hat{\mathcal{E}}|`, even
state-space dimension, and therefore `|\hat{V}_w| + |\hat{\mathcal{E}}| ≠ 137`. -/
theorem refined_stateSpace_even_of_card_vw_eq_card_edge {Vs Vw E : Type*}
    [Fintype Vw] [Fintype E] (_G : GasNetwork Vs Vw E)
    (hEq : Fintype.card Vw = Fintype.card E)
    (subdiv : E → ℕ) (hsub : ∀ k : E, 0 < subdiv k) :
    Fintype.card (RefinedVw Vw E subdiv) = Fintype.card (RefinedEdge E subdiv) ∧
      Fintype.card (RefinedVw Vw E subdiv ⊕ RefinedEdge E subdiv) =
        2 * Fintype.card (RefinedEdge E subdiv) ∧
      Even (Fintype.card (RefinedVw Vw E subdiv ⊕ RefinedEdge E subdiv)) ∧
      Fintype.card (RefinedVw Vw E subdiv ⊕ RefinedEdge E subdiv) ≠ 137 := by
  have hsum : (∑ k : E, (subdiv k - 1)) + Fintype.card E = ∑ k : E, subdiv k := by
    calc (∑ k : E, (subdiv k - 1)) + Fintype.card E
        = (∑ k : E, (subdiv k - 1)) + ∑ _k : E, 1 := by
          rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_univ, mul_one]
      _ = ∑ k : E, (subdiv k - 1 + 1) := by rw [← Finset.sum_add_distrib]
      _ = ∑ k : E, subdiv k := Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hsub k)
  have hvw : Fintype.card (RefinedVw Vw E subdiv) = Fintype.card (RefinedEdge E subdiv) := by
    rw [card_refinedVw, card_refinedEdge, hEq, add_comm, hsum]
  have htot : Fintype.card (RefinedVw Vw E subdiv ⊕ RefinedEdge E subdiv) =
      2 * Fintype.card (RefinedEdge E subdiv) := by
    rw [Fintype.card_sum, hvw]; omega
  have heven : Even (Fintype.card (RefinedVw Vw E subdiv ⊕ RefinedEdge E subdiv)) := by
    rw [htot]
    exact even_two_mul _
  exact ⟨hvw, htot, heven, by omega⟩

private lemma twentyFiveNodeTreeSrc_lt :
    ∀ k p : Fin 24,
      (![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 3,
        Sum.inr 5, Sum.inr 0, Sum.inr 7, Sum.inr 8, Sum.inr 9, Sum.inr 9,
        Sum.inr 8, Sum.inr 12, Sum.inr 13, Sum.inr 14, Sum.inr 15, Sum.inr 14,
        Sum.inr 13, Sum.inr 18, Sum.inr 19, Sum.inr 20, Sum.inr 21, Sum.inr 20] :
          Fin 24 → Fin 1 ⊕ Fin 24) k = Sum.inr p → (p : ℕ) < (k : ℕ) := by
  decide

/-- The 25-node tree benchmark gas transmission network of Figure 6 (`fig:mpc_25_node`,
Section 9.2, `autosam.tex:770, 833`), with 1 supply node (`Sum.inl 0`, node 1), 24 withdrawal
nodes (`Sum.inr k`, node `k + 2`), 24 directed pipes `k` entering `Sum.inr k` away from the root,
and 5 compressor stations `{0, 2, 7, 13, 19}` (`1→2`, `3→4`, `2→9`, `14→15`, `20→21`). Because
`autosam.tex:770, 833` reports total length `477 km`, diameter range `[0.6096, 0.9144] m`,
friction factor `0.01`, and sound speed `377.964 m/s` without tabulating individual edge lengths
or diameters, representative uniform values `length = 477000 / 24 m` and `diameter = 0.762 m` are
used; all topological and parity results depend only on the directed graph and compressor set. -/
noncomputable def twentyFiveNodeTreeNetwork : GasNetwork (Fin 1) (Fin 24) (Fin 24) where
  src :=
    ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 3,
      Sum.inr 5, Sum.inr 0, Sum.inr 7, Sum.inr 8, Sum.inr 9, Sum.inr 9,
      Sum.inr 8, Sum.inr 12, Sum.inr 13, Sum.inr 14, Sum.inr 15, Sum.inr 14,
      Sum.inr 13, Sum.inr 18, Sum.inr 19, Sum.inr 20, Sum.inr 21, Sum.inr 20]
  dst := fun k ↦ Sum.inr k
  compressors := {e : Fin 24 | e = 0 ∨ e = 2 ∨ e = 7 ∨ e = 13 ∨ e = 19}
  length := fun _ ↦ 477000 / 24
  diameter := fun _ ↦ 0.762
  friction := fun _ ↦ 0.01
  soundSpeed := 377.964
  loopless k h := Nat.lt_irrefl (k : ℕ) (twentyFiveNodeTreeSrc_lt k k h)
  supply_outgoing _ _ h := by cases h
  connected := (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨(Sum.inl 0 : Fin 1 ⊕ Fin 24), fun u ↦ by
      let srcVec : Fin 24 → Fin 1 ⊕ Fin 24 :=
        ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 3,
          Sum.inr 5, Sum.inr 0, Sum.inr 7, Sum.inr 8, Sum.inr 9, Sum.inr 9,
          Sum.inr 8, Sum.inr 12, Sum.inr 13, Sum.inr 14, Sum.inr 15, Sum.inr 14,
          Sum.inr 13, Sum.inr 18, Sum.inr 19, Sum.inr 20, Sum.inr 21, Sum.inr 20]
      let G₀ : SimpleGraph (Fin 1 ⊕ Fin 24) :=
        SimpleGraph.fromRel fun a b ↦ ∃ k : Fin 24, srcVec k = a ∧ Sum.inr k = b
      have hedge : ∀ k : Fin 24, G₀.Reachable (srcVec k) (Sum.inr k) := fun k ↦
        SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr
          ⟨fun h ↦ Nat.lt_irrefl (k : ℕ) (twentyFiveNodeTreeSrc_lt k k h),
            Or.inl ⟨k, rfl, rfl⟩⟩)
      have hreach_inr : ∀ n : ℕ, ∀ k : Fin 24, (k : ℕ) = n →
          G₀.Reachable (Sum.inl 0) (Sum.inr k) := by
        intro n
        refine Nat.strong_induction_on (motive := fun n ↦
          ∀ k : Fin 24, (k : ℕ) = n → G₀.Reachable (Sum.inl 0) (Sum.inr k)) n
          fun n ih k hk ↦ ?_
        rcases hsrc : srcVec k with i | p
        · rw [Fin.eq_zero i] at hsrc
          rw [← hsrc]
          exact hedge k
        · have hp : (p : ℕ) < n := by rw [← hk]; exact twentyFiveNodeTreeSrc_lt k p hsrc
          have h1 : G₀.Reachable (Sum.inl 0) (Sum.inr p) := ih (p : ℕ) hp p rfl
          have h2 : G₀.Reachable (Sum.inr p) (Sum.inr k) := by rw [← hsrc]; exact hedge k
          exact h1.trans h2
      rcases u with i | k
      · rw [Fin.eq_zero i]
      · exact hreach_inr (k : ℕ) k rfl⟩
  length_pos _ := by norm_num
  diameter_pos _ := by norm_num
  friction_pos _ := by norm_num
  soundSpeed_pos := by norm_num

@[simp, grind =] lemma twentyFiveNodeTreeNetwork_src (k : Fin 24) :
    twentyFiveNodeTreeNetwork.src k =
      ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 3,
        Sum.inr 5, Sum.inr 0, Sum.inr 7, Sum.inr 8, Sum.inr 9, Sum.inr 9,
        Sum.inr 8, Sum.inr 12, Sum.inr 13, Sum.inr 14, Sum.inr 15, Sum.inr 14,
        Sum.inr 13, Sum.inr 18, Sum.inr 19, Sum.inr 20, Sum.inr 21, Sum.inr 20] k := by rfl
lemma twentyFiveNodeTreeNetwork_dst (k : Fin 24) :
    twentyFiveNodeTreeNetwork.dst k = Sum.inr k := by rfl
@[simp, grind =] lemma twentyFiveNodeTreeNetwork_compressors :
    twentyFiveNodeTreeNetwork.compressors =
      {e : Fin 24 | e = 0 ∨ e = 2 ∨ e = 7 ∨ e = 13 ∨ e = 19} := by rfl
@[simp, grind =] lemma twentyFiveNodeTreeNetwork_length (k : Fin 24) :
    twentyFiveNodeTreeNetwork.length k = 477000 / 24 := by rfl
@[simp, grind =] lemma twentyFiveNodeTreeNetwork_diameter (k : Fin 24) :
    twentyFiveNodeTreeNetwork.diameter k = 0.762 := by rfl
@[simp, grind =] lemma twentyFiveNodeTreeNetwork_friction (k : Fin 24) :
    twentyFiveNodeTreeNetwork.friction k = 0.01 := by rfl
@[simp, grind =] lemma twentyFiveNodeTreeNetwork_soundSpeed :
    twentyFiveNodeTreeNetwork.soundSpeed = 377.964 := by rfl

/-- Every withdrawal node of `twentyFiveNodeTreeNetwork` has an incoming pipeline edge. -/
theorem hasIncomingAtWithdrawals_twentyFiveNodeTreeNetwork :
    twentyFiveNodeTreeNetwork.HasIncomingAtWithdrawals := by
  rw [hasIncomingAtWithdrawals_iff]
  exact fun j ↦ ⟨j, twentyFiveNodeTreeNetwork_dst j⟩

/-- The $24 \times 24$ lumped-element mass matrix of `twentyFiveNodeTreeNetwork` is positive
definite. -/
theorem posDef_massMatrix_twentyFiveNodeTreeNetwork :
    twentyFiveNodeTreeNetwork.massMatrix.PosDef :=
  twentyFiveNodeTreeNetwork.posDef_massMatrix_iff.mpr
    hasIncomingAtWithdrawals_twentyFiveNodeTreeNetwork

/-- The 25-node tree benchmark network `twentyFiveNodeTreeNetwork` has `5` compressor stations. -/
theorem card_compressorFinset_twentyFiveNodeTreeNetwork :
    twentyFiveNodeTreeNetwork.compressorFinset.card = 5 := by
  have heq :
      twentyFiveNodeTreeNetwork.compressorFinset = ({0, 2, 7, 13, 19} : Finset (Fin 24)) := by
    ext k
    rw [mem_compressorFinset_iff, twentyFiveNodeTreeNetwork_compressors, Set.mem_ofPred_eq,
      Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]
  rw [heq]; decide

/-- The total pipeline length of `twentyFiveNodeTreeNetwork` is $477\text{ km} = 477000\text{ m}$
(`autosam.tex:770`). -/
theorem sum_length_twentyFiveNodeTreeNetwork :
    ∑ k : Fin 24, twentyFiveNodeTreeNetwork.length k = 477000 := by
  simp only [twentyFiveNodeTreeNetwork_length, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Under any strictly positive edge subdivision `subdiv : Fin 24 → ℕ`, the refined 25-node tree
network satisfies `|V̂w| = |Ê|`, even state-space dimension `2 * |Ê| ≠ 137`, `5` compressor
segments, single-step MPC variable count `2 * |Ê| + 5`, and 24-sample OC variable count
`24 * (2 * |Ê| + 5)` (Section 9.2, `autosam.tex:833`). -/
theorem twentyFiveNodeTreeRefined_parity_and_varCounts (subdiv : Fin 24 → ℕ)
    (hsub : ∀ k : Fin 24, 0 < subdiv k) :
    Fintype.card (RefinedVw (Fin 24) (Fin 24) subdiv) =
        Fintype.card (RefinedEdge (Fin 24) subdiv) ∧
      Fintype.card (RefinedVw (Fin 24) (Fin 24) subdiv ⊕ RefinedEdge (Fin 24) subdiv) =
        2 * Fintype.card (RefinedEdge (Fin 24) subdiv) ∧
      Fintype.card (RefinedVw (Fin 24) (Fin 24) subdiv ⊕ RefinedEdge (Fin 24) subdiv) ≠ 137 ∧
      (twentyFiveNodeTreeNetwork.refineGasNetwork subdiv hsub).compressorFinset.card = 5 ∧
      (twentyFiveNodeTreeNetwork.refineGasNetwork subdiv hsub).singleStepVarCount =
        2 * Fintype.card (RefinedEdge (Fin 24) subdiv) + 5 ∧
      (twentyFiveNodeTreeNetwork.refineGasNetwork subdiv hsub).ocVarCount 24 =
        24 * (2 * Fintype.card (RefinedEdge (Fin 24) subdiv) + 5) := by
  obtain ⟨hvw, htot, _, hne⟩ :=
    twentyFiveNodeTreeNetwork.refined_stateSpace_even_of_card_vw_eq_card_edge
      rfl subdiv hsub
  have hcomp :
      (twentyFiveNodeTreeNetwork.refineGasNetwork subdiv hsub).compressorFinset.card = 5 := by
    rw [card_compressorFinset_refineGasNetwork, card_compressorFinset_twentyFiveNodeTreeNetwork]
  have hstep :
      (twentyFiveNodeTreeNetwork.refineGasNetwork subdiv hsub).singleStepVarCount =
        2 * Fintype.card (RefinedEdge (Fin 24) subdiv) + 5 := by
    rw [singleStepVarCount_def, hvw, hcomp]
    omega
  have hoc :
      (twentyFiveNodeTreeNetwork.refineGasNetwork subdiv hsub).ocVarCount 24 =
        24 * (2 * Fintype.card (RefinedEdge (Fin 24) subdiv) + 5) := by
    rw [ocVarCount_def, hstep]
  exact ⟨hvw, htot, hne, hcomp, hstep, hoc⟩

end RelativeErrorAndBenchmarks

end GasNetwork

end Papers.arxiv_2305_06658
