module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Janus, Bogumil Ulanicki, and
   Kegong Diao, "Optimal Scheduling of Variable Speed Pumps using Mixed Integer Linear
   Programming - Towards an Automated Approach", arXiv:2309.04715 (v1),
   https://arxiv.org/abs/2309.04715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_04715.PowerAndPipeLinearization

/-!
# Case-Study Network Topology, Nonlinear Hydraulic Solver, and Accuracy Analysis

This module formalizes Section 3 and Subsection 3.1 of Janus, Ulanicki, and Diao
(`arXiv:2309.04715v1`),
covering the concrete one-tank benchmark network topology, exact
nodal mass-balance and pipe headloss identities, existence and uniqueness of the nonlinear
hydraulic equilibrium for parallel variable-speed pumps, demand-node head-offset decomposition
between the MILP optimizer and nonlinear simulator, the `81 = 3^4` parametric design grid and
comparative-statics monotonicity laws, and the tank-level mean absolute error (`MAE`) accuracy
metric.

## Main declarations

- **Concrete one-tank network topology**:
  `caseStudyFromNode`, `caseStudyToNode`,
  `caseStudyConnIncidence`, `caseStudyFixedIncidence`,
  `caseStudyFlow`, `caseStudyDemand`,
  `caseStudy_massBalance_iff`, `isNodalMassBalance_caseStudy_iff`,
  `caseStudy_tankInflow_eq`, `isPipeHeadlossSingle_caseStudy_iff`.
- **Nonlinear hydraulic equilibrium solver and head-offset propagation**:
  `pumpHeadPoly_eq_singlePumpHead_mul`, `pumpHeadPoly_intercept_eq_zero`,
  `parallelPump_simulator_translation`, `strictAntiOn_pumpHeadPoly`,
  `monotone_pipeHeadlossChar`, `supplyBranchHead`,
  `tankBranchHead`, `equilibriumConnHead`,
  `IsNonlinearHydraulicEquilibrium`, `strictAntiOn_supplyBranchHead`,
  `strictMono_tankBranchHead`,
  `isNonlinearHydraulicEquilibrium_network_iff`,
  `isNonlinearHydraulicEquilibrium_iff_branch_eq`,
  `existsUnique_nonlinear_hydraulic_equilibrium`,
  `not_unique_nonlinear_hydraulic_equilibrium_of_B_pos`,
  `existsUnique_nonlinear_hydraulic_equilibrium_intercept`,
  `demandNode_head_offset_eq`, `abs_demandNode_head_offset_sub_branch_le`.
- **Parametric design grid (`81 = 3^4`) and comparative-statics monotonicity laws**:
  `CaseStudyDesign`, `defaultCaseStudyDesign`,
  `caseStudyElevations`, `caseStudyLevelDiffs`,
  `caseStudyAvgDemands`, `caseStudyDiameters`,
  `gridCaseStudyDesign`, `card_caseStudyParamGrid_eq_81`,
  `strictMono_and_center_caseStudyGrid`,
  `cylindricalTankArea_caseStudyDiameters_pos`, `cumulativePumpedFlow`,
  `sum_pumpedFlow_eq_cumulativePumpedFlow`,
  `cumulativePumpedFlow_strictMono_levelDiff`,
  `cumulativePumpedFlow_strictMono_demand`,
  `caseStudyFlowFeasibleSet`, `caseStudyScheduleCost`,
  `sInf_caseStudyScheduleCost_lt_of_levelDiff_lt`,
  `sInf_caseStudyScheduleCost_lt_of_demand_lt`,
  `tankElevation_strictMono_pumpHead_speed_power` (see also `CaseStudyMILP.lean`,
  `CaseStudyMILPMonotonicity.lean`, and `CaseStudyMILPWitness.lean` for comparative-statics
  monotonicity and concrete benchmark witnesses over the full coupled VSP MILP).
- **Tank-level mean absolute error (`MAE`)**:
  `tankLevelMAE`, `tankLevelMAE_self`,
  `tankLevelMAE_add_const`, `tankLevelMAE_nonneg`,
  `tankLevelMAE_symm`, `tankLevelMAE_eq_zero_iff`,
  `tankLevelMAE_triangle`, `abs_tankHead_sub_le_of_flow_diff`,
  `tankLevelMAE_le_of_flow_diff`,
  `caseStudy_tankLevelMAE_le_of_pumpedFlow_diff`,
  `caseStudy_section3_witness`.

## Source correspondence

Corresponds to `milp_scheduling_manuscript.tex`
(`arXiv:2309.04715v1`):
- Section 3 (`Case study`, lines 705–725) and Fig. 4:
  one-tank, two-parallel-VSP, four-pipe, single-demand-node network topology, default 24-hour
  parameters, and `81 = 3^4` parameter design grid.
- Subsection 3.1 (`Results`, lines 726–820), Figs. 5–12:
  simulator equal-speed parallel-pump schedule translation, nonlinear hydraulic equilibrium,
  demand-node head offset vs. tank-level preservation, reservoir-level MAE accuracy metric, and
  operating-cost comparative statics with respect to tank level difference, demand, and tank
  elevation.

## Formalization Notes

`existsUnique_nonlinear_hydraulic_equilibrium` includes the sign hypothesis `B ≤ 0` so the quadratic
pump head curve is monotone non-increasing on `[0, ∞)`;
`not_unique_nonlinear_hydraulic_equilibrium_of_B_pos` exhibits an explicit `B > 0` counterexample
with strictly positive pipe resistances where two distinct equilibria occur in `[0, qMax]`. Full
coupled VSP MILP comparative statics for Section 3 are formalized in `CaseStudyMILP.lean`,
`CaseStudyMILPMonotonicity.lean`, and `CaseStudyMILPWitness.lean`.
-/

public section

open Matrix

namespace Papers.arxiv_2309_04715

/-! ### 1. Concrete One-Tank Case-Study Network Topology -/

section CaseStudyTopology

/-- Upstream endpoint map `Fin 4 ⊕ Fin 2 → Fin 4 ⊕ Fin 2` of the one-tank case-study network.
Connection nodes `Sum.inl (v : Fin 4)` represent `0`: pump
suction node, `1`: pump discharge header (`h₃`), `2`: intermediate junction `n_c^{(3)}` branching
to tank and demand, and `3`: demand supply node (`h₆`). Fixed-head nodes `Sum.inr (f : Fin 2)`
represent `0`: fixed-head source reservoir and `1`: variable-head storage tank. Directed links
`Sum.inl (p : Fin 4)` represent the four pipes (`0_f → 0_c`, `1_c → 2_c`, `2_c → 1_f`,
`2_c → 3_c`), and `Sum.inr (j : Fin 2)` represent the two parallel VSPs (`0_c → 1_c`). -/
@[expose]
def caseStudyFromNode : Fin 4 ⊕ Fin 2 → Fin 4 ⊕ Fin 2
  | Sum.inl 0 => Sum.inr 0
  | Sum.inl 1 => Sum.inl 1
  | Sum.inl 2 => Sum.inl 2
  | Sum.inl 3 => Sum.inl 2
  | Sum.inr _ => Sum.inl 0

lemma caseStudyFromNode_def (e : Fin 4 ⊕ Fin 2) :
    caseStudyFromNode e = match e with
      | Sum.inl 0 => Sum.inr 0 | Sum.inl 1 => Sum.inl 1 | Sum.inl 2 => Sum.inl 2
      | Sum.inl 3 => Sum.inl 2 | Sum.inr _ => Sum.inl 0 := rfl
@[simp, grind =] lemma caseStudyFromNode_inl_zero : caseStudyFromNode (Sum.inl 0) = Sum.inr 0 := rfl
@[simp, grind =] lemma caseStudyFromNode_inl_one : caseStudyFromNode (Sum.inl 1) = Sum.inl 1 := rfl
@[simp, grind =] lemma caseStudyFromNode_inl_two : caseStudyFromNode (Sum.inl 2) = Sum.inl 2 := rfl
@[simp, grind =] lemma caseStudyFromNode_inl_three :
    caseStudyFromNode (Sum.inl 3) = Sum.inl 2 := rfl
@[simp, grind =] lemma caseStudyFromNode_inr (j : Fin 2) :
    caseStudyFromNode (Sum.inr j) = Sum.inl 0 := rfl

/-- Downstream endpoint map `Fin 4 ⊕ Fin 2 → Fin 4 ⊕ Fin 2` of the one-tank case-study network:
pipe `0` enters suction node `0_c`, pipe `1` enters branch node
`2_c`, pipe `2` enters storage tank `1_f`, pipe `3` enters demand node `3_c`, and both parallel
pumps enter discharge header `1_c`. -/
@[expose]
def caseStudyToNode : Fin 4 ⊕ Fin 2 → Fin 4 ⊕ Fin 2
  | Sum.inl 0 => Sum.inl 0
  | Sum.inl 1 => Sum.inl 2
  | Sum.inl 2 => Sum.inr 1
  | Sum.inl 3 => Sum.inl 3
  | Sum.inr _ => Sum.inl 1

lemma caseStudyToNode_def (e : Fin 4 ⊕ Fin 2) :
    caseStudyToNode e = match e with
      | Sum.inl 0 => Sum.inl 0 | Sum.inl 1 => Sum.inl 2 | Sum.inl 2 => Sum.inr 1
      | Sum.inl 3 => Sum.inl 3 | Sum.inr _ => Sum.inl 1 := rfl
@[simp, grind =] lemma caseStudyToNode_inl_zero : caseStudyToNode (Sum.inl 0) = Sum.inl 0 := rfl
@[simp, grind =] lemma caseStudyToNode_inl_one : caseStudyToNode (Sum.inl 1) = Sum.inl 2 := rfl
@[simp, grind =] lemma caseStudyToNode_inl_two : caseStudyToNode (Sum.inl 2) = Sum.inr 1 := rfl
@[simp, grind =] lemma caseStudyToNode_inl_three : caseStudyToNode (Sum.inl 3) = Sum.inl 3 := rfl
@[simp, grind =] lemma caseStudyToNode_inr (j : Fin 2) :
    caseStudyToNode (Sum.inr j) = Sum.inl 1 := rfl

/-- Connection-node incidence matrix `Λ_c ∈ ℝ^{4 × (4 ⊕ 2)}` of the one-tank case-study network. -/
@[expose]
def caseStudyConnIncidence : Matrix (Fin 4) (Fin 4 ⊕ Fin 2) ℝ :=
  connIncidence caseStudyFromNode caseStudyToNode

lemma caseStudyConnIncidence_def :
    caseStudyConnIncidence = connIncidence caseStudyFromNode caseStudyToNode := rfl
@[simp, grind =] lemma caseStudyConnIncidence_apply (v : Fin 4) (e : Fin 4 ⊕ Fin 2) :
    caseStudyConnIncidence v e = connIncidence caseStudyFromNode caseStudyToNode v e := rfl

/-- Fixed-head node incidence matrix `Λ_f ∈ ℝ^{2 × (4 ⊕ 2)}` of the one-tank case-study network. -/
@[expose]
def caseStudyFixedIncidence : Matrix (Fin 2) (Fin 4 ⊕ Fin 2) ℝ :=
  fixedIncidence caseStudyFromNode caseStudyToNode

lemma caseStudyFixedIncidence_def :
    caseStudyFixedIncidence = fixedIncidence caseStudyFromNode caseStudyToNode := rfl
@[simp, grind =] lemma caseStudyFixedIncidence_apply (v : Fin 2) (e : Fin 4 ⊕ Fin 2) :
    caseStudyFixedIncidence v e = fixedIncidence caseStudyFromNode caseStudyToNode v e := rfl

/-- Combined link-flow vector `Fin 4 ⊕ Fin 2 → ℝ` formed from the four pipe flows `qPipe` and two
parallel pump flows `qPump`. -/
@[expose]
def caseStudyFlow (qPipe : Fin 4 → ℝ) (qPump : Fin 2 → ℝ) : Fin 4 ⊕ Fin 2 → ℝ :=
  Sum.elim qPipe qPump

lemma caseStudyFlow_def (qPipe : Fin 4 → ℝ) (qPump : Fin 2 → ℝ) :
    caseStudyFlow qPipe qPump = Sum.elim qPipe qPump := rfl
@[simp, grind =] lemma caseStudyFlow_inl (qPipe : Fin 4 → ℝ) (qPump : Fin 2 → ℝ) (p : Fin 4) :
    caseStudyFlow qPipe qPump (Sum.inl p) = qPipe p := rfl
@[simp, grind =] lemma caseStudyFlow_inr (qPipe : Fin 4 → ℝ) (qPump : Fin 2 → ℝ) (j : Fin 2) :
    caseStudyFlow qPipe qPump (Sum.inr j) = qPump j := rfl

/-- Connection-node demand vector `![0, 0, 0, d]` placing water demand `d` at demand node `3` and
zero demand at internal junctions `0, 1, 2`. -/
@[expose]
def caseStudyDemand (d : ℝ) : Fin 4 → ℝ := ![0, 0, 0, d]

lemma caseStudyDemand_def (d : ℝ) : caseStudyDemand d = ![0, 0, 0, d] := rfl
@[simp, grind =] lemma caseStudyDemand_zero (d : ℝ) : caseStudyDemand d 0 = 0 := rfl
@[simp, grind =] lemma caseStudyDemand_one (d : ℝ) : caseStudyDemand d 1 = 0 := rfl
@[simp, grind =] lemma caseStudyDemand_two (d : ℝ) : caseStudyDemand d 2 = 0 := rfl
@[simp, grind =] lemma caseStudyDemand_three (d : ℝ) : caseStudyDemand d 3 = d := rfl

private lemma caseStudyConnIncidence_mulVec_eval (qPipe : Fin 4 → ℝ) (qPump : Fin 2 → ℝ) :
    (caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump) 0 = qPipe 0 - (qPump 0 + qPump 1) ∧
      (caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump) 1 = qPump 0 + qPump 1 - qPipe 1 ∧
      (caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump) 2 = qPipe 1 - (qPipe 2 + qPipe 3) ∧
      (caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump) 3 = qPipe 3 := by
  have heval : ∀ v : Fin 4, (caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump) v =
      (∑ p : Fin 4,
        ((if Sum.inl v = caseStudyToNode (Sum.inl p) then (1 : ℝ) else 0) -
          if Sum.inl v = caseStudyFromNode (Sum.inl p) then 1 else 0) * qPipe p) +
      ∑ j : Fin 2,
        ((if Sum.inl v = caseStudyToNode (Sum.inr j) then (1 : ℝ) else 0) -
          if Sum.inl v = caseStudyFromNode (Sum.inr j) then 1 else 0) * qPump j := fun v ↦ by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, caseStudyConnIncidence_apply,
      connIncidence_apply, ElectricalNetwork.directedIncidenceMatrix_apply,
      caseStudyFlow_inl, caseStudyFlow_inr]
  rw [heval 0, heval 1, heval 2, heval 3]
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, caseStudyFromNode_inl_zero,
    caseStudyFromNode_inl_one, caseStudyFromNode_inl_two, caseStudyFromNode_inl_three,
    caseStudyFromNode_inr, caseStudyToNode_inl_zero, caseStudyToNode_inl_one,
    caseStudyToNode_inl_two, caseStudyToNode_inl_three, caseStudyToNode_inr,
    Sum.inl.injEq, reduceCtorEq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma caseStudyFixedIncidence_mulVec_eval (qPipe : Fin 4 → ℝ) (qPump : Fin 2 → ℝ) :
    (caseStudyFixedIncidence *ᵥ caseStudyFlow qPipe qPump) 0 = -qPipe 0 ∧
      (caseStudyFixedIncidence *ᵥ caseStudyFlow qPipe qPump) 1 = qPipe 2 := by
  refine ⟨?_, ?_⟩ <;>
    (simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_two,
      caseStudyFixedIncidence_apply, fixedIncidence_apply,
      ElectricalNetwork.directedIncidenceMatrix_apply, caseStudyFlow_inl, caseStudyFlow_inr,
      caseStudyFromNode_inl_zero, caseStudyFromNode_inl_one, caseStudyFromNode_inl_two,
      caseStudyFromNode_inl_three, caseStudyFromNode_inr, caseStudyToNode_inl_zero,
      caseStudyToNode_inl_one, caseStudyToNode_inl_two, caseStudyToNode_inl_three,
      caseStudyToNode_inr, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]; norm_num)

/-- **Exact nodal mass-balance conservation on the one-tank network.** Connection-node continuity
`Λ_c *ᵥ q = caseStudyDemand d` holds if and only if:
1. suction node `0`: `qPipe 0 = qPump 0 + qPump 1` (pipe `0` carries total pumped flow);
2. discharge node `1`: `qPump 0 + qPump 1 = qPipe 1` (pipe `1` carries total pumped flow);
3. branch node `2`: `qPipe 1 = qPipe 2 + qPipe 3` (total flow splits into tank feed + demand); and
4. demand node `3`: `qPipe 3 = d` (demand supply pipe carries demand `d`). -/
theorem caseStudy_massBalance_iff (qPipe : Fin 4 → ℝ) (qPump : Fin 2 → ℝ) (d : ℝ) :
    caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump = caseStudyDemand d ↔
      qPipe 0 = qPump 0 + qPump 1 ∧
        qPump 0 + qPump 1 = qPipe 1 ∧
        qPipe 1 = qPipe 2 + qPipe 3 ∧
        qPipe 3 = d := by
  obtain ⟨h0, h1, h2, h3⟩ := caseStudyConnIncidence_mulVec_eval qPipe qPump
  constructor
  · intro heq
    have e0 := congrFun heq 0; have e1 := congrFun heq 1
    have e2 := congrFun heq 2; have e3 := congrFun heq 3
    rw [h0, caseStudyDemand_zero] at e0; rw [h1, caseStudyDemand_one] at e1
    rw [h2, caseStudyDemand_two] at e2; rw [h3, caseStudyDemand_three] at e3
    exact ⟨by linarith, by linarith, by linarith, e3⟩
  · rintro ⟨e0, e1, e2, e3⟩
    ext v; fin_cases v
    · change (caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump) 0 = caseStudyDemand d 0
      rw [h0, caseStudyDemand_zero]; linarith
    · change (caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump) 1 = caseStudyDemand d 1
      rw [h1, caseStudyDemand_one]; linarith
    · change (caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump) 2 = caseStudyDemand d 2
      rw [h2, caseStudyDemand_two]; linarith
    · change (caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump) 3 = caseStudyDemand d 3
      rw [h3, caseStudyDemand_three, e3]

/-- Time-indexed nodal mass-balance equivalence across horizon `T` for the one-tank network. -/
theorem isNodalMassBalance_caseStudy_iff {T : Type*}
    (qPipe : T → Fin 4 → ℝ) (qPump : T → Fin 2 → ℝ) (d : T → ℝ) :
    IsNodalMassBalance caseStudyConnIncidence
        (fun k ↦ caseStudyFlow (qPipe k) (qPump k))
        (fun k ↦ caseStudyDemand (d k)) ↔
      ∀ k : T,
        qPipe k 0 = qPump k 0 + qPump k 1 ∧
          qPump k 0 + qPump k 1 = qPipe k 1 ∧
          qPipe k 1 = qPipe k 2 + qPipe k 3 ∧
          qPipe k 3 = d k := by
  rw [caseStudyConnIncidence_def, isNodalMassBalance_iff]
  exact forall_congr' fun k ↦ caseStudy_massBalance_iff (qPipe k) (qPump k) (d k)

/-- **Tank net inflow and reservoir withdrawal identities.** Under connection-node mass balance on
the one-tank network, the net inflow into the storage tank `(Λ_f *ᵥ q) 1` equals `qPipe 2 =
(qPump 0 + qPump 1) - d`, and the net inflow at the source reservoir `(Λ_f *ᵥ q) 0` equals
`-(qPump 0 + qPump 1)`. -/
theorem caseStudy_tankInflow_eq {qPipe : Fin 4 → ℝ} {qPump : Fin 2 → ℝ} {d : ℝ}
    (hmb : caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump = caseStudyDemand d) :
    (caseStudyFixedIncidence *ᵥ caseStudyFlow qPipe qPump) 1 = qPipe 2 ∧
      qPipe 2 = (qPump 0 + qPump 1) - d ∧
      (caseStudyFixedIncidence *ᵥ caseStudyFlow qPipe qPump) 0 = -(qPump 0 + qPump 1) := by
  obtain ⟨e0, e1, e2, e3⟩ := (caseStudy_massBalance_iff qPipe qPump d).mp hmb
  obtain ⟨hf0, hf1⟩ := caseStudyFixedIncidence_mulVec_eval qPipe qPump
  exact ⟨hf1, by linarith, by linarith⟩

/-- **Pipe headloss equations across all four pipes of the one-tank network.** Evaluating
`IsPipeHeadlossSingle` on pipe links `Sum.inl j` (`j : Fin 4`) yields the four concrete head-drop
identities `hRes - h₀ = R₀ |q₀| q₀`, `h₁ - h₂ = R₁ |q₁| q₁`, `h₂ - hTank = R₂ |q₂| q₂`, and
`h₂ - h₃ = R₃ |q₃| q₃`. -/
theorem isPipeHeadlossSingle_caseStudy_iff
    (rPipe qPipe : Fin 4 → ℝ) (qPump : Fin 2 → ℝ) (hConn : Fin 4 → ℝ) (hRes hTank : ℝ) :
    (∀ j : Fin 4,
      IsPipeHeadlossSingle caseStudyConnIncidence caseStudyFixedIncidence
        (Sum.elim rPipe 0) (caseStudyFlow qPipe qPump) hConn ![hRes, hTank] (Sum.inl j)) ↔
      hRes - hConn 0 = pipeHeadlossChar (rPipe 0) (qPipe 0) ∧
        hConn 1 - hConn 2 = pipeHeadlossChar (rPipe 1) (qPipe 1) ∧
        hConn 2 - hTank = pipeHeadlossChar (rPipe 2) (qPipe 2) ∧
        hConn 2 - hConn 3 = pipeHeadlossChar (rPipe 3) (qPipe 3) := by
  have hiff : ∀ j : Fin 4,
      IsPipeHeadlossSingle caseStudyConnIncidence caseStudyFixedIncidence
        (Sum.elim rPipe 0) (caseStudyFlow qPipe qPump) hConn ![hRes, hTank] (Sum.inl j) ↔
      nodeHead hConn ![hRes, hTank] (caseStudyFromNode (Sum.inl j)) -
        nodeHead hConn ![hRes, hTank] (caseStudyToNode (Sum.inl j)) =
        pipeHeadlossChar (rPipe j) (qPipe j) := fun j ↦ by
    rw [caseStudyConnIncidence_def, caseStudyFixedIncidence_def,
      isPipeHeadlossSingle_incidence_iff]; rfl
  constructor
  · intro hall
    exact ⟨(hiff 0).mp (hall 0), (hiff 1).mp (hall 1), (hiff 2).mp (hall 2), (hiff 3).mp (hall 3)⟩
  · rintro ⟨p0, p1, p2, p3⟩ j
    fin_cases j
    · exact (hiff 0).mpr p0
    · exact (hiff 1).mpr p1
    · exact (hiff 2).mpr p2
    · exact (hiff 3).mpr p3

end CaseStudyTopology

/-! ### 2. Nonlinear Algebraic Network Solver & Head-Offset Propagation -/

section NonlinearSolver

/-- Parallel-group pump head polynomial `pumpHeadPoly A B C q n s` equals `singlePumpHead` evaluated
at effective scaled speed `n * s`. -/
theorem pumpHeadPoly_eq_singlePumpHead_mul (A B C q n s : ℝ) :
    pumpHeadPoly A B C q n s = singlePumpHead A B C q (n * s) := by
  rw [pumpHeadPoly_def, singlePumpHead_def]; ring

/-- **Parallel-group intercept flow.** For `A < 0` and `0 < C`, a group of `n` equal parallel pumps
at speed `s` reaches zero head gain (`pumpHeadPoly = 0`) at total group flow
`n * pumpInterceptFlow A B C s`. -/
theorem pumpHeadPoly_intercept_eq_zero {A B C : ℝ} (hA : A < 0) (hC : 0 < C) (n s : ℝ) :
    pumpHeadPoly A B C (n * pumpInterceptFlow A B C s) n s = 0 := by
  rw [pumpHeadPoly_eq_singlePumpHead_mul, ← pumpInterceptFlow_smul]
  exact singlePumpHead_pumpInterceptFlow hA hC (n * s)

/-- **Simulator equal-parallel-pump translation.** When `0 < nActive` identical parallel VSPs
operate at common speed
`0 < s` and split total group flow `qTotal` equally (`qTotal / nActive` per pump), group power
equals `nActive * singlePumpPower a₃ a₂ a₁ a₀ (qTotal / nActive) s`, and group head gain is
strictly positive throughout `[0, nActive * pumpInterceptFlow A B C s)` (when `A < 0`, `0 < C`). -/
theorem parallelPump_simulator_translation {A B C : ℝ} (a₃ a₂ a₁ a₀ : ℝ)
    (hA : A < 0) (hC : 0 < C) {nActive : ℕ} (hn : 0 < nActive) {s qTotal : ℝ} (hs : 0 < s)
    (hq0 : 0 ≤ qTotal) (hq1 : qTotal < (nActive : ℝ) * pumpInterceptFlow A B C s) :
    groupPumpPowerRatio a₃ a₂ a₁ a₀ qTotal (nActive : ℝ) s =
        (nActive : ℝ) * singlePumpPower a₃ a₂ a₁ a₀ (qTotal / (nActive : ℝ)) s ∧
      0 < pumpHeadPoly A B C qTotal (nActive : ℝ) s := by
  have hnR : (0 : ℝ) < nActive := Nat.cast_pos.mpr hn
  have hmul : (nActive : ℝ) * (qTotal / (nActive : ℝ)) = qTotal := mul_div_cancel₀ qTotal hnR.ne'
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← hmul]
    exact groupPumpPowerRatio_parallel_scaling a₃ a₂ a₁ a₀ (qTotal / (nActive : ℝ)) hnR.ne' hs.ne'
  · rw [pumpHeadPoly_eq_singlePumpHead_mul]
    rw [← pumpInterceptFlow_smul] at hq1
    exact singlePumpHead_pos_of_mem_Ico hA hC (mul_pos hnR hs) hq0 hq1

/-- For `A < 0`, `B ≤ 0`, `0 ≤ n`, and `0 ≤ s`, the pump-group head curve
`q ↦ pumpHeadPoly A B C q n s` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_pumpHeadPoly {A B C n s : ℝ}
    (hA : A < 0) (hB : B ≤ 0) (hn : 0 ≤ n) (hs : 0 ≤ s) :
    StrictAntiOn (fun q ↦ pumpHeadPoly A B C q n s) (Set.Ici 0) := by
  intro q₁ hq₁ q₂ _ hlt
  rw [Set.mem_Ici] at hq₁
  dsimp only
  rw [pumpHeadPoly_def, pumpHeadPoly_def]
  have hquad : A * (q₂ ^ 2 - q₁ ^ 2) < 0 := mul_neg_of_neg_of_pos hA (by nlinarith)
  have hprod : (B * (q₂ - q₁)) * (n * s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hB (sub_nonneg.mpr hlt.le)) (mul_nonneg hn hs)
  linarith

/-- For nonnegative hydraulic resistance `0 ≤ R`, `pipeHeadlossChar R` is monotone on `ℝ`. -/
theorem monotone_pipeHeadlossChar {R : ℝ} (hR : 0 ≤ R) : Monotone (pipeHeadlossChar R) := by
  rcases eq_or_lt_of_le hR with rfl | hpos
  · intro _ _ _; simp [pipeHeadlossChar_def]
  · exact (strictMono_pipeHeadlossChar hpos).monotone

/-- Supply-side hydraulic head arriving at branch junction `2_c` (`n_c^{(3)}`) from reservoir
`hRes` through suction pipe `0`, parallel pump group `(nActive, s)`, and main pipe `1` at total
pumped flow `qTotal`. -/
@[expose]
def supplyBranchHead (r₀ r₁ A B C hRes : ℝ) (nActive : ℕ) (s qTotal : ℝ) : ℝ :=
  hRes - pipeHeadlossChar r₀ qTotal +
    pumpHeadPoly A B C qTotal (nActive : ℝ) s - pipeHeadlossChar r₁ qTotal

lemma supplyBranchHead_def (r₀ r₁ A B C hRes : ℝ) (nActive : ℕ) (s qTotal : ℝ) :
    supplyBranchHead r₀ r₁ A B C hRes nActive s qTotal =
      hRes - pipeHeadlossChar r₀ qTotal +
        pumpHeadPoly A B C qTotal (nActive : ℝ) s - pipeHeadlossChar r₁ qTotal := rfl
@[simp, grind =] lemma supplyBranchHead_apply (r₀ r₁ A B C hRes : ℝ) (nActive : ℕ) (s qTotal : ℝ) :
    supplyBranchHead r₀ r₁ A B C hRes nActive s qTotal =
      hRes - pipeHeadlossChar r₀ qTotal +
        pumpHeadPoly A B C qTotal (nActive : ℝ) s - pipeHeadlossChar r₁ qTotal := rfl

/-- Tank-side hydraulic head required at branch junction `2_c` (`n_c^{(3)}`) to drive net flow
`qTotal - d` into storage tank `hTank` across tank feed pipe `2`. -/
@[expose]
def tankBranchHead (r₂ hTank d qTotal : ℝ) : ℝ :=
  hTank + pipeHeadlossChar r₂ (qTotal - d)

lemma tankBranchHead_def (r₂ hTank d qTotal : ℝ) :
    tankBranchHead r₂ hTank d qTotal = hTank + pipeHeadlossChar r₂ (qTotal - d) := rfl
@[simp, grind =] lemma tankBranchHead_apply (r₂ hTank d qTotal : ℝ) :
    tankBranchHead r₂ hTank d qTotal = hTank + pipeHeadlossChar r₂ (qTotal - d) := rfl

/-- Explicit connection-node head vector `Fin 4 → ℝ` determined along the supply-to-demand path by
total pumped flow `qTotal` and demand `d`. -/
@[expose]
def equilibriumConnHead (rPipe : Fin 4 → ℝ) (A B C hRes d : ℝ)
    (nActive : ℕ) (s qTotal : ℝ) : Fin 4 → ℝ :=
  ![hRes - pipeHeadlossChar (rPipe 0) qTotal,
    hRes - pipeHeadlossChar (rPipe 0) qTotal + pumpHeadPoly A B C qTotal (nActive : ℝ) s,
    supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s qTotal,
    supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s qTotal -
      pipeHeadlossChar (rPipe 3) d]

lemma equilibriumConnHead_def (rPipe : Fin 4 → ℝ) (A B C hRes d : ℝ)
    (nActive : ℕ) (s qTotal : ℝ) :
    equilibriumConnHead rPipe A B C hRes d nActive s qTotal =
      ![hRes - pipeHeadlossChar (rPipe 0) qTotal,
        hRes - pipeHeadlossChar (rPipe 0) qTotal + pumpHeadPoly A B C qTotal (nActive : ℝ) s,
        supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s qTotal,
        supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s qTotal -
          pipeHeadlossChar (rPipe 3) d] := rfl
@[simp, grind =] lemma equilibriumConnHead_zero (rPipe : Fin 4 → ℝ) (A B C hRes d : ℝ)
    (nActive : ℕ) (s qTotal : ℝ) :
    equilibriumConnHead rPipe A B C hRes d nActive s qTotal 0 =
      hRes - pipeHeadlossChar (rPipe 0) qTotal := rfl
@[simp, grind =] lemma equilibriumConnHead_one (rPipe : Fin 4 → ℝ) (A B C hRes d : ℝ)
    (nActive : ℕ) (s qTotal : ℝ) :
    equilibriumConnHead rPipe A B C hRes d nActive s qTotal 1 =
      hRes - pipeHeadlossChar (rPipe 0) qTotal + pumpHeadPoly A B C qTotal (nActive : ℝ) s := rfl
@[simp, grind =] lemma equilibriumConnHead_two (rPipe : Fin 4 → ℝ) (A B C hRes d : ℝ)
    (nActive : ℕ) (s qTotal : ℝ) :
    equilibriumConnHead rPipe A B C hRes d nActive s qTotal 2 =
      supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s qTotal := rfl
@[simp, grind =] lemma equilibriumConnHead_three (rPipe : Fin 4 → ℝ) (A B C hRes d : ℝ)
    (nActive : ℕ) (s qTotal : ℝ) :
    equilibriumConnHead rPipe A B C hRes d nActive s qTotal 3 =
      supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s qTotal -
        pipeHeadlossChar (rPipe 3) d := rfl

/-- Exact nonlinear hydraulic equilibrium system of the one-tank case-study network with `nActive`
equal parallel VSPs operating at common speed `s`, reservoir head `hRes`, tank head `hTank`, and
demand `d`. -/
@[expose]
def IsNonlinearHydraulicEquilibrium (rPipe : Fin 4 → ℝ) (A B C hRes hTank d : ℝ)
    (nActive : ℕ) (s qTotal : ℝ) (hConn : Fin 4 → ℝ) : Prop :=
  hConn 0 = hRes - pipeHeadlossChar (rPipe 0) qTotal ∧
    hConn 1 - hConn 0 = pumpHeadPoly A B C qTotal (nActive : ℝ) s ∧
    hConn 2 = hConn 1 - pipeHeadlossChar (rPipe 1) qTotal ∧
    hConn 2 - hTank = pipeHeadlossChar (rPipe 2) (qTotal - d) ∧
    hConn 3 = hConn 2 - pipeHeadlossChar (rPipe 3) d

lemma isNonlinearHydraulicEquilibrium_def (rPipe : Fin 4 → ℝ) (A B C hRes hTank d : ℝ)
    (nActive : ℕ) (s qTotal : ℝ) (hConn : Fin 4 → ℝ) :
    IsNonlinearHydraulicEquilibrium rPipe A B C hRes hTank d nActive s qTotal hConn =
      (hConn 0 = hRes - pipeHeadlossChar (rPipe 0) qTotal ∧
        hConn 1 - hConn 0 = pumpHeadPoly A B C qTotal (nActive : ℝ) s ∧
        hConn 2 = hConn 1 - pipeHeadlossChar (rPipe 1) qTotal ∧
        hConn 2 - hTank = pipeHeadlossChar (rPipe 2) (qTotal - d) ∧
        hConn 3 = hConn 2 - pipeHeadlossChar (rPipe 3) d) := rfl

@[simp, grind =] lemma isNonlinearHydraulicEquilibrium_iff
    (rPipe : Fin 4 → ℝ) (A B C hRes hTank d : ℝ)
    (nActive : ℕ) (s qTotal : ℝ) (hConn : Fin 4 → ℝ) :
    IsNonlinearHydraulicEquilibrium rPipe A B C hRes hTank d nActive s qTotal hConn ↔
      hConn 0 = hRes - pipeHeadlossChar (rPipe 0) qTotal ∧
        hConn 1 - hConn 0 = pumpHeadPoly A B C qTotal (nActive : ℝ) s ∧
        hConn 2 = hConn 1 - pipeHeadlossChar (rPipe 1) qTotal ∧
        hConn 2 - hTank = pipeHeadlossChar (rPipe 2) (qTotal - d) ∧
        hConn 3 = hConn 2 - pipeHeadlossChar (rPipe 3) d := Iff.rfl

/-- **Equivalence with the full partitioned-incidence network equations.** Under connection-node
mass balance `caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump = caseStudyDemand d` with total
pumped flow `qTotal = qPump 0 + qPump 1`, `IsNonlinearHydraulicEquilibrium` holds if and only if
all four pipe headloss equations `IsPipeHeadlossSingle` hold and the parallel pump head gain across
`0_c → 1_c` equals `pumpHeadPoly A B C qTotal nActive s`. -/
theorem isNonlinearHydraulicEquilibrium_network_iff
    {rPipe qPipe : Fin 4 → ℝ} {qPump : Fin 2 → ℝ} {A B C hRes hTank d : ℝ}
    {nActive : ℕ} {s : ℝ} {hConn : Fin 4 → ℝ}
    (hmb : caseStudyConnIncidence *ᵥ caseStudyFlow qPipe qPump = caseStudyDemand d) :
    IsNonlinearHydraulicEquilibrium rPipe A B C hRes hTank d nActive s
        (qPump 0 + qPump 1) hConn ↔
      (∀ j : Fin 4,
        IsPipeHeadlossSingle caseStudyConnIncidence caseStudyFixedIncidence
          (Sum.elim rPipe 0) (caseStudyFlow qPipe qPump) hConn ![hRes, hTank] (Sum.inl j)) ∧
      hConn 1 - hConn 0 = pumpHeadPoly A B C (qPump 0 + qPump 1) (nActive : ℝ) s := by
  obtain ⟨e0, e1, e2, e3⟩ := (caseStudy_massBalance_iff qPipe qPump d).mp hmb
  have hq1 : qPipe 1 = qPump 0 + qPump 1 := e1.symm
  have hq2 : qPipe 2 = (qPump 0 + qPump 1) - d := by linarith
  rw [isNonlinearHydraulicEquilibrium_iff, isPipeHeadlossSingle_caseStudy_iff, e0, hq1, hq2, e3]
  exact ⟨fun ⟨h0, hp, h2, ht, h3⟩ ↦ ⟨⟨by linarith, by linarith, ht, by linarith⟩, hp⟩,
    fun ⟨⟨p0, p1, p2, p3⟩, hp⟩ ↦ ⟨by linarith, hp, by linarith, p2, by linarith⟩⟩

/-- **Scalar reduction of `IsNonlinearHydraulicEquilibrium`.** A pair `(qTotal, hConn)` solves
`IsNonlinearHydraulicEquilibrium` if and only if `qTotal` solves the scalar branch-head balance
`supplyBranchHead = tankBranchHead` and `hConn = equilibriumConnHead`. -/
theorem isNonlinearHydraulicEquilibrium_iff_branch_eq
    (rPipe : Fin 4 → ℝ) (A B C hRes hTank d : ℝ)
    (nActive : ℕ) (s qTotal : ℝ) (hConn : Fin 4 → ℝ) :
    IsNonlinearHydraulicEquilibrium rPipe A B C hRes hTank d nActive s qTotal hConn ↔
      supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s qTotal =
          tankBranchHead (rPipe 2) hTank d qTotal ∧
        hConn = equilibriumConnHead rPipe A B C hRes d nActive s qTotal := by
  rw [isNonlinearHydraulicEquilibrium_iff]
  constructor
  · rintro ⟨h0, h1, h2, ht, h3⟩
    have hc1 : hConn 1 =
        hRes - pipeHeadlossChar (rPipe 0) qTotal + pumpHeadPoly A B C qTotal (nActive : ℝ) s := by
      linarith
    have hc2 : hConn 2 = supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s qTotal := by
      rw [supplyBranchHead_apply]; linarith
    refine ⟨by rw [← hc2, tankBranchHead_apply]; linarith, ?_⟩
    ext v; fin_cases v
    · exact h0
    · exact hc1
    · exact hc2
    · change hConn 3 = _ - _
      rw [← hc2]; exact h3
  · rintro ⟨hbr, rfl⟩
    rw [equilibriumConnHead_zero, equilibriumConnHead_one, equilibriumConnHead_two,
      equilibriumConnHead_three]
    refine ⟨rfl, by ring, ?_, ?_, rfl⟩
    · rw [supplyBranchHead_apply]
    · rw [hbr, tankBranchHead_apply]; ring

/-- `supplyBranchHead` is continuous in `qTotal` on `ℝ`. -/
theorem continuous_supplyBranchHead (r₀ r₁ A B C hRes : ℝ) (nActive : ℕ) (s : ℝ) :
    Continuous (supplyBranchHead r₀ r₁ A B C hRes nActive s) := by
  have hpump : Continuous (fun q : ℝ ↦ pumpHeadPoly A B C q (nActive : ℝ) s) := by
    have heq : (fun q : ℝ ↦ pumpHeadPoly A B C q (nActive : ℝ) s) =
        fun q : ℝ ↦ A * q ^ 2 + B * q * (nActive : ℝ) * s + C * (nActive : ℝ) ^ 2 * s ^ 2 :=
      funext fun q ↦ pumpHeadPoly_def A B C q (nActive : ℝ) s
    rw [heq]; fun_prop
  have hfn : supplyBranchHead r₀ r₁ A B C hRes nActive s =
      fun q ↦ hRes - pipeHeadlossChar r₀ q + pumpHeadPoly A B C q (nActive : ℝ) s -
        pipeHeadlossChar r₁ q := funext fun q ↦ supplyBranchHead_def r₀ r₁ A B C hRes nActive s q
  rw [hfn]
  exact ((continuous_const.sub (continuous_pipeHeadlossChar r₀)).add hpump).sub
    (continuous_pipeHeadlossChar r₁)

/-- `tankBranchHead` is continuous in `qTotal` on `ℝ`. -/
theorem continuous_tankBranchHead (r₂ hTank d : ℝ) :
    Continuous (tankBranchHead r₂ hTank d) := by
  have hfn : tankBranchHead r₂ hTank d = fun q ↦ hTank + pipeHeadlossChar r₂ (q - d) :=
    funext fun q ↦ tankBranchHead_def r₂ hTank d q
  rw [hfn]
  exact continuous_const.add ((continuous_pipeHeadlossChar r₂).comp (continuous_id.sub
    continuous_const))

/-- When `A < 0`, `B ≤ 0`, `0 ≤ s`, `0 ≤ r₀`, and `0 ≤ r₁`, `supplyBranchHead` is strictly
decreasing on `[0, ∞)`. -/
theorem strictAntiOn_supplyBranchHead {r₀ r₁ A B C : ℝ} (hRes : ℝ) (nActive : ℕ) {s : ℝ}
    (hA : A < 0) (hB : B ≤ 0) (hs : 0 ≤ s) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) :
    StrictAntiOn (supplyBranchHead r₀ r₁ A B C hRes nActive s) (Set.Ici 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  simp only [supplyBranchHead_apply]
  have hpump := strictAntiOn_pumpHeadPoly (C := C) hA hB (Nat.cast_nonneg nActive) hs hq₁ hq₂ hlt
  linarith [monotone_pipeHeadlossChar hr₀ hlt.le, monotone_pipeHeadlossChar hr₁ hlt.le]

/-- When `0 < r₂`, `tankBranchHead r₂ hTank d` is strictly increasing on all of `ℝ` (across both
tank-emptying `qTotal < d` and tank-filling `qTotal > d` regimes). -/
theorem strictMono_tankBranchHead {r₂ : ℝ} (hr₂ : 0 < r₂) (hTank d : ℝ) :
    StrictMono (tankBranchHead r₂ hTank d) := by
  intro q₁ q₂ hlt
  simp only [tankBranchHead_apply]
  linarith [strictMono_pipeHeadlossChar hr₂ (sub_lt_sub_right hlt d)]

/-- **Existence and uniqueness of the exact nonlinear hydraulic equilibrium.** Suppose `A < 0`,
`B ≤ 0`, `0 ≤ s`, `0 ≤ rPipe 0`, `0 ≤ rPipe 1`, `0 ≤ rPipe 2`, and `0 ≤ qMax`. If at shutoff
`tankBranchHead 0 ≤ supplyBranchHead 0` and at `qMax` `supplyBranchHead qMax ≤ tankBranchHead qMax`,
there exists a unique pair `(qTotal, hConn)` with `qTotal ∈ Set.Icc 0 qMax` solving
`IsNonlinearHydraulicEquilibrium`. -/
theorem existsUnique_nonlinear_hydraulic_equilibrium
    {rPipe : Fin 4 → ℝ} {A B C hRes hTank d : ℝ} {nActive : ℕ} {s qMax : ℝ}
    (hA : A < 0) (hB : B ≤ 0) (hs : 0 ≤ s)
    (hr0 : 0 ≤ rPipe 0) (hr1 : 0 ≤ rPipe 1) (hr2 : 0 ≤ rPipe 2)
    (hqMax : 0 ≤ qMax)
    (hlo : tankBranchHead (rPipe 2) hTank d 0 ≤
      supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s 0)
    (hhi : supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s qMax ≤
      tankBranchHead (rPipe 2) hTank d qMax) :
    ∃! p : ℝ × (Fin 4 → ℝ),
      p.1 ∈ Set.Icc 0 qMax ∧
        IsNonlinearHydraulicEquilibrium rPipe A B C hRes hTank d nActive s p.1 p.2 := by
  let g : ℝ → ℝ := fun q ↦
    supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s q -
      tankBranchHead (rPipe 2) hTank d q
  have hcont : Continuous g :=
    (continuous_supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s).sub
      (continuous_tankBranchHead (rPipe 2) hTank d)
  have hanti : StrictAntiOn g (Set.Ici 0) := by
    intro q₁ hq₁ q₂ hq₂ hlt
    have hs_lt := strictAntiOn_supplyBranchHead (C := C) hRes nActive hA hB hs hr0 hr1 hq₁ hq₂ hlt
    have ht_le : tankBranchHead (rPipe 2) hTank d q₁ ≤ tankBranchHead (rPipe 2) hTank d q₂ := by
      simp only [tankBranchHead_apply]
      linarith [monotone_pipeHeadlossChar hr2 (sub_le_sub_right hlt.le d)]
    dsimp only [g]; linarith
  obtain ⟨qStar, hqStar_mem, hqStar_eq⟩ : ∃ q ∈ Set.Icc 0 qMax, g q = 0 :=
    intermediate_value_Icc' hqMax hcont.continuousOn ⟨sub_nonpos.mpr hhi, sub_nonneg.mpr hlo⟩
  refine ⟨(qStar, equilibriumConnHead rPipe A B C hRes d nActive s qStar),
    ⟨hqStar_mem, (isNonlinearHydraulicEquilibrium_iff_branch_eq _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨sub_eq_zero.mp hqStar_eq, rfl⟩⟩, ?_⟩
  rintro ⟨q, hConn⟩ ⟨hq_mem, heq⟩
  dsimp only at hq_mem heq
  obtain ⟨hbr, hc_eq⟩ :=
    (isNonlinearHydraulicEquilibrium_iff_branch_eq _ _ _ _ _ _ _ _ _ _ _).mp heq
  have hq_eq : q = qStar :=
    hanti.injOn (Set.Icc_subset_Ici_self hq_mem) (Set.Icc_subset_Ici_self hqStar_mem)
      ((sub_eq_zero.mpr hbr).trans hqStar_eq.symm)
  subst hq_eq hc_eq
  rfl

/-- **Necessity of `B ≤ 0` in `existsUnique_nonlinear_hydraulic_equilibrium`.** Even with strictly
positive pipe resistances `rPipe = ![1 / 2, 1 / 2, 1, 1]`, positive `C = 10`, `nActive = 1`,
`s = 1`, and `qMax = 5`, setting `B = 4 > 0` yields two distinct equilibria `q = 0` and `q = 4 / 3`
in `[0, qMax]`, showing that `B ≤ 0` cannot be omitted without losing uniqueness. -/
theorem not_unique_nonlinear_hydraulic_equilibrium_of_B_pos :
    let rPipe : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1, 1]
    let A : ℝ := -1; let B : ℝ := 4; let C : ℝ := 10
    let hRes : ℝ := 0; let hTank : ℝ := 10; let d : ℝ := 0
    let nActive : ℕ := 1; let s : ℝ := 1; let qMax : ℝ := 5
    (A < 0 ∧ 0 < B ∧ 0 < C ∧ 0 ≤ s ∧ (∀ e, 0 < rPipe e) ∧ 0 ≤ qMax ∧
      tankBranchHead (rPipe 2) hTank d 0 ≤
        supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s 0 ∧
      supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s qMax ≤
        tankBranchHead (rPipe 2) hTank d qMax) ∧
      ∃ q₁ q₂ : ℝ, q₁ ≠ q₂ ∧ q₁ ∈ Set.Icc 0 qMax ∧ q₂ ∈ Set.Icc 0 qMax ∧
        IsNonlinearHydraulicEquilibrium rPipe A B C hRes hTank d nActive s q₁
          (equilibriumConnHead rPipe A B C hRes d nActive s q₁) ∧
        IsNonlinearHydraulicEquilibrium rPipe A B C hRes hTank d nActive s q₂
          (equilibriumConnHead rPipe A B C hRes d nActive s q₂) := by
  intro rPipe A B C hRes hTank d nActive s qMax
  have heq0 : tankBranchHead (rPipe 2) hTank d 0 =
      supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s 0 := by
    simp [rPipe, A, B, C, hRes, hTank, d, nActive, s, tankBranchHead_apply,
      supplyBranchHead_apply, pipeHeadlossChar_zero, pumpHeadPoly_def]
  have heq43 : supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s (4 / 3) =
      tankBranchHead (rPipe 2) hTank d (4 / 3) := by
    simp only [rPipe, A, B, C, hRes, hTank, d, nActive, s, supplyBranchHead_apply,
      tankBranchHead_apply, pumpHeadPoly_def, pipeHeadlossChar_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  refine ⟨⟨by norm_num [A], by norm_num [B], by norm_num [C], by norm_num [s],
      fun e ↦ by fin_cases e <;> norm_num [rPipe], by norm_num [qMax], heq0.le, ?_⟩,
      0, 4 / 3, by norm_num, by norm_num [qMax], by norm_num [qMax],
      (isNonlinearHydraulicEquilibrium_iff_branch_eq _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨heq0.symm, rfl⟩,
      (isNonlinearHydraulicEquilibrium_iff_branch_eq _ _ _ _ _ _ _ _ _ _ _).mpr ⟨heq43, rfl⟩⟩
  simp only [rPipe, A, B, C, hRes, hTank, d, nActive, s, qMax, supplyBranchHead_apply,
    tankBranchHead_apply, pumpHeadPoly_def, pipeHeadlossChar_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- **Existence and uniqueness on the physical parallel-pump interval
`[0, nActive * pumpInterceptFlow A B C s]`.** For `A < 0`, `B ≤ 0`, `0 < C`, `0 < nActive`,
`0 < s`, `0 ≤ rPipe 0`, `0 ≤ rPipe 1`, and `0 < rPipe 2`, whenever shutoff supply head covers
`tankBranchHead 0` and `hRes ≤ tankBranchHead (nActive * q_{int}(s))`, there exists a unique
nonlinear hydraulic equilibrium on `[0, nActive * pumpInterceptFlow A B C s]`. -/
theorem existsUnique_nonlinear_hydraulic_equilibrium_intercept
    {rPipe : Fin 4 → ℝ} {A B C hRes hTank d : ℝ} {nActive : ℕ} {s : ℝ}
    (hA : A < 0) (hB : B ≤ 0) (hC : 0 < C) (hn : 0 < nActive) (hs : 0 < s)
    (hr0 : 0 ≤ rPipe 0) (hr1 : 0 ≤ rPipe 1) (hr2 : 0 < rPipe 2)
    (hlo : hTank + pipeHeadlossChar (rPipe 2) (-d) ≤ hRes + C * (nActive : ℝ) ^ 2 * s ^ 2)
    (hhi : hRes ≤
      hTank + pipeHeadlossChar (rPipe 2) ((nActive : ℝ) * pumpInterceptFlow A B C s - d)) :
    let qMax := (nActive : ℝ) * pumpInterceptFlow A B C s
    ∃! p : ℝ × (Fin 4 → ℝ),
      p.1 ∈ Set.Icc 0 qMax ∧
        IsNonlinearHydraulicEquilibrium rPipe A B C hRes hTank d nActive s p.1 p.2 := by
  intro qMax
  have hqMax_pos : 0 < qMax := mul_pos (Nat.cast_pos.mpr hn) (pumpInterceptFlow_pos hA hC hs)
  have hlo' : tankBranchHead (rPipe 2) hTank d 0 ≤
      supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s 0 := by
    rw [tankBranchHead_apply, zero_sub, supplyBranchHead_apply, pipeHeadlossChar_zero,
      pipeHeadlossChar_zero, pumpHeadPoly_def]
    linarith
  have hhi' : supplyBranchHead (rPipe 0) (rPipe 1) A B C hRes nActive s qMax ≤
      tankBranchHead (rPipe 2) hTank d qMax := by
    rw [supplyBranchHead_apply, tankBranchHead_apply,
      pumpHeadPoly_intercept_eq_zero hA hC (nActive : ℝ) s,
      pipeHeadlossChar_of_nonneg (rPipe 0) hqMax_pos.le,
      pipeHeadlossChar_of_nonneg (rPipe 1) hqMax_pos.le]
    nlinarith [sq_nonneg qMax]
  exact existsUnique_nonlinear_hydraulic_equilibrium hA hB hs.le hr0 hr1 hr2.le
    hqMax_pos.le hlo' hhi'

/-- **Exact demand-node head-offset decomposition (`demandNode_head_offset_eq`, Subsection 3.1,
lines 753–760).** Because demand `d` at node `3` (`h₆`) is forced equally in both the MILP model
and the nonlinear simulator (`qPipe 3 = d`), when pipe `3` satisfies the 3-segment MILP constraint
`IsLinearizedPipeStep (rPipe 3) q₁ q₂ d (hMilp 2) (hMilp 3) ww bb` (`0 < q₁ < q₂`) and the
simulator satisfies `hSim 2 - hSim 3 = pipeHeadlossChar (rPipe 3) d`, the demand-node head
discrepancy `hMilp 3 - hSim 3` equals `hMilp 2 - hSim 2` plus the 3-segment pipe linearization
error `pipeHeadlossChar (rPipe 3) d - linPipeHeadloss (rPipe 3) q₁ q₂ d`. -/
theorem demandNode_head_offset_eq
    {rPipe : Fin 4 → ℝ} {q₁ q₂ d : ℝ} {hMilp hSim : Fin 4 → ℝ} {ww bb : Fin 3 → ℝ}
    (hq₁ : 0 < q₁) (hq₂ : q₁ < q₂)
    (hmilp : IsLinearizedPipeStep (rPipe 3) q₁ q₂ d (hMilp 2) (hMilp 3) ww bb)
    (hsim : hSim 2 - hSim 3 = pipeHeadlossChar (rPipe 3) d) :
    hMilp 3 - hSim 3 =
      (hMilp 2 - hSim 2) +
        (pipeHeadlossChar (rPipe 3) d - linPipeHeadloss (rPipe 3) q₁ q₂ d) := by
  obtain ⟨_, _, hlin⟩ :=
    (exists_isLinearizedPipeStep_iff_eq_linPipeHeadloss (rPipe 3) hq₁ hq₂ d
      (hMilp 2) (hMilp 3)).mp ⟨ww, bb, hmilp⟩
  linarith

/-- **Uniform `1 / 4` secant bound on the additional head offset along demand pipe `3`.** Under the
hypotheses of `demandNode_head_offset_eq` with `0 ≤ rPipe 3`, the difference between the demand-node
head discrepancy and the branch-node head discrepancy is bounded by
`rPipe 3 * max (q₁ ^ 2) ((q₂ - q₁) ^ 2) / 4`. -/
theorem abs_demandNode_head_offset_sub_branch_le
    {rPipe : Fin 4 → ℝ} {q₁ q₂ d : ℝ} {hMilp hSim : Fin 4 → ℝ} {ww bb : Fin 3 → ℝ}
    (hr3 : 0 ≤ rPipe 3) (hq₁ : 0 < q₁) (hq₂ : q₁ < q₂)
    (hmilp : IsLinearizedPipeStep (rPipe 3) q₁ q₂ d (hMilp 2) (hMilp 3) ww bb)
    (hsim : hSim 2 - hSim 3 = pipeHeadlossChar (rPipe 3) d) :
    |(hMilp 3 - hSim 3) - (hMilp 2 - hSim 2)| ≤
      rPipe 3 * max (q₁ ^ 2) ((q₂ - q₁) ^ 2) / 4 := by
  obtain ⟨hlo, hhi, _⟩ :=
    (exists_isLinearizedPipeStep_iff_eq_linPipeHeadloss (rPipe 3) hq₁ hq₂ d
      (hMilp 2) (hMilp 3)).mp ⟨ww, bb, hmilp⟩
  rw [demandNode_head_offset_eq hq₁ hq₂ hmilp hsim, add_sub_cancel_left, linPipeHeadloss_def]
  split_ifs with hlt hmid
  · have hb := abs_pipeHeadlossChar_sub_pipeSeg_zero_le hr3 hq₁.le hq₂ hlo hlt.le
    rw [pipeSegSlope_zero (rPipe 3) hq₁.le hq₂, pipeSegIntercept_zero (rPipe 3) hq₁.le hq₂] at hb
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hr3) (by norm_num))
  · have hb := abs_pipeHeadlossChar_sub_pipeSeg_one_le q₂ hr3 hq₁ (not_lt.mp hlt) hmid
    rw [pipeSegSlope_one (rPipe 3) hq₁ q₂, pipeSegIntercept_one, add_zero] at hb
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hr3) (by norm_num))
  · have hb := abs_pipeHeadlossChar_sub_pipeSeg_two_le hr3 hq₁.le hq₂ (not_le.mp hmid).le hhi
    rw [pipeSegSlope_two (rPipe 3) hq₁.le hq₂, pipeSegIntercept_two (rPipe 3) hq₁.le hq₂] at hb
    rw [show rPipe 3 * (q₂ + q₁) * d - rPipe 3 * q₁ * q₂ =
        rPipe 3 * (q₂ + q₁) * d + -rPipe 3 * q₁ * q₂ by ring]
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hr3) (by norm_num))

end NonlinearSolver

/-! ### 3. Parametric Design Grid (`81 = 3^4`) and Comparative-Statics Monotonicity Laws -/

section ParametricSensitivity

/-- Physical parameter specification of a one-tank case-study run:
tank base elevation `z_t` (m), initial water level `x_t^{init}` (m), final water level `x_t^{end}`
(m), time-averaged demand `\bar{d}` (L/s), and cylindrical tank diameter `D_t` (m). -/
@[ext]
structure CaseStudyDesign where
  /-- Tank base elevation `z_t` (m). -/
  tankElevation : ℝ
  /-- Initial tank water level `x_t^{init}` (m). -/
  initLevel : ℝ
  /-- Final tank water level `x_t^{end}` (m). -/
  endLevel : ℝ
  /-- Time-averaged water demand `\bar{d}` (L/s). -/
  avgDemand : ℝ
  /-- Cylindrical storage tank diameter `D_t` (m). -/
  tankDiameter : ℝ

namespace CaseStudyDesign

/-- Net required tank water level change `x_t^{end} - x_t^{init}`. -/
@[expose] def levelDiff (p : CaseStudyDesign) : ℝ := p.endLevel - p.initLevel
lemma levelDiff_def (p : CaseStudyDesign) : p.levelDiff = p.endLevel - p.initLevel := rfl
@[simp, grind =] lemma levelDiff_apply (p : CaseStudyDesign) :
    p.levelDiff = p.endLevel - p.initLevel := rfl

/-- Initial hydraulic tank head `z_t + x_t^{init}`. -/
@[expose] def initHead (p : CaseStudyDesign) : ℝ := p.tankElevation + p.initLevel
lemma initHead_def (p : CaseStudyDesign) : p.initHead = p.tankElevation + p.initLevel := rfl
@[simp, grind =] lemma initHead_apply (p : CaseStudyDesign) :
    p.initHead = p.tankElevation + p.initLevel := rfl

/-- Final hydraulic tank head `z_t + x_t^{end}`. -/
@[expose] def endHead (p : CaseStudyDesign) : ℝ := p.tankElevation + p.endLevel
lemma endHead_def (p : CaseStudyDesign) : p.endHead = p.tankElevation + p.endLevel := rfl
@[simp, grind =] lemma endHead_apply (p : CaseStudyDesign) :
    p.endHead = p.tankElevation + p.endLevel := rfl

/-- Cross-sectional tank surface area `π (D_t / 2)²`. -/
@[expose] noncomputable def tankArea (p : CaseStudyDesign) : ℝ := cylindricalTankArea p.tankDiameter
lemma tankArea_def (p : CaseStudyDesign) : p.tankArea = cylindricalTankArea p.tankDiameter := rfl
@[simp, grind =] lemma tankArea_apply (p : CaseStudyDesign) :
    p.tankArea = cylindricalTankArea p.tankDiameter := rfl

/-- Net tank hydraulic head change `endHead - initHead` equals `levelDiff` independently of
`tankElevation`. -/
theorem endHead_sub_initHead (p : CaseStudyDesign) : p.endHead - p.initHead = p.levelDiff := by
  rw [endHead_apply p, initHead_apply p, levelDiff_apply p]; ring

end CaseStudyDesign

/-- Default Section 3 case-study parameter configuration (`z_t = 230` m,
`x_t^{init} = x_t^{end} = 2.50` m, `\bar{d} = 42.7` L/s, `D_t = 15.00` m; line 719). -/
@[expose] noncomputable def defaultCaseStudyDesign : CaseStudyDesign where
  tankElevation := 230
  initLevel := 5 / 2
  endLevel := 5 / 2
  avgDemand := 427 / 10
  tankDiameter := 15

lemma defaultCaseStudyDesign_def :
    defaultCaseStudyDesign =
      { tankElevation := 230, initLevel := 5 / 2, endLevel := 5 / 2,
        avgDemand := 427 / 10, tankDiameter := 15 } := rfl

/-- Tank base elevation factor levels `![225, 230, 235]` (m) in the Section 3 batch study. -/
@[expose] def caseStudyElevations : Fin 3 → ℝ := ![225, 230, 235]
lemma caseStudyElevations_def : caseStudyElevations = ![225, 230, 235] := rfl
@[simp, grind =] lemma caseStudyElevations_zero : caseStudyElevations 0 = 225 := rfl
@[simp, grind =] lemma caseStudyElevations_one : caseStudyElevations 1 = 230 := rfl
@[simp, grind =] lemma caseStudyElevations_two : caseStudyElevations 2 = 235 := rfl

/-- Final-minus-initial tank level difference factor levels `![-1/2, 0, 1/2]` (m) in Section 3. -/
@[expose] noncomputable def caseStudyLevelDiffs : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]
lemma caseStudyLevelDiffs_def : caseStudyLevelDiffs = ![-1 / 2, 0, 1 / 2] := rfl
@[simp, grind =] lemma caseStudyLevelDiffs_zero : caseStudyLevelDiffs 0 = -1 / 2 := rfl
@[simp, grind =] lemma caseStudyLevelDiffs_one : caseStudyLevelDiffs 1 = 0 := rfl
@[simp, grind =] lemma caseStudyLevelDiffs_two : caseStudyLevelDiffs 2 = 1 / 2 := rfl

/-- Average demand factor levels `![3416/100, 427/10, 47]` (L/s) in the Section 3 batch study. -/
@[expose] noncomputable def caseStudyAvgDemands : Fin 3 → ℝ := ![3416 / 100, 427 / 10, 47]
lemma caseStudyAvgDemands_def : caseStudyAvgDemands = ![3416 / 100, 427 / 10, 47] := rfl
@[simp, grind =] lemma caseStudyAvgDemands_zero : caseStudyAvgDemands 0 = 3416 / 100 := rfl
@[simp, grind =] lemma caseStudyAvgDemands_one : caseStudyAvgDemands 1 = 427 / 10 := rfl
@[simp, grind =] lemma caseStudyAvgDemands_two : caseStudyAvgDemands 2 = 47 := rfl

/-- Cylindrical tank diameter factor levels `![51/4, 15, 69/4]` (m) in the Section 3 batch study. -/
@[expose] noncomputable def caseStudyDiameters : Fin 3 → ℝ := ![51 / 4, 15, 69 / 4]
lemma caseStudyDiameters_def : caseStudyDiameters = ![51 / 4, 15, 69 / 4] := rfl
@[simp, grind =] lemma caseStudyDiameters_zero : caseStudyDiameters 0 = 51 / 4 := rfl
@[simp, grind =] lemma caseStudyDiameters_one : caseStudyDiameters 1 = 15 := rfl
@[simp, grind =] lemma caseStudyDiameters_two : caseStudyDiameters 2 = 69 / 4 := rfl

/-- Full 4-factor parametric design map assigning each index tuple in
`Fin 3 × Fin 3 × Fin 3 × Fin 3` to its `CaseStudyDesign` configuration. -/
@[expose]
noncomputable def gridCaseStudyDesign (idx : Fin 3 × Fin 3 × Fin 3 × Fin 3) : CaseStudyDesign where
  tankElevation := caseStudyElevations idx.1
  initLevel := 5 / 2
  endLevel := 5 / 2 + caseStudyLevelDiffs idx.2.1
  avgDemand := caseStudyAvgDemands idx.2.2.1
  tankDiameter := caseStudyDiameters idx.2.2.2

lemma gridCaseStudyDesign_def (idx : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    gridCaseStudyDesign idx =
      { tankElevation := caseStudyElevations idx.1, initLevel := 5 / 2,
        endLevel := 5 / 2 + caseStudyLevelDiffs idx.2.1,
        avgDemand := caseStudyAvgDemands idx.2.2.1,
        tankDiameter := caseStudyDiameters idx.2.2.2 } := rfl

/-- **Exact `81 = 3^4` cardinality of the Section 3 parameter design grid (line 721).** -/
theorem card_caseStudyParamGrid_eq_81 : Fintype.card (Fin 3 × Fin 3 × Fin 3 × Fin 3) = 81 := by
  decide

/-- All four Section 3 factor arrays are strictly increasing, `(1, 1, 1, 1)` recovers
`defaultCaseStudyDesign`, and `gridCaseStudyDesign` is injective across all `81` grid points. -/
theorem strictMono_and_center_caseStudyGrid :
    StrictMono caseStudyElevations ∧
      StrictMono caseStudyLevelDiffs ∧
      StrictMono caseStudyAvgDemands ∧
      StrictMono caseStudyDiameters ∧
      gridCaseStudyDesign (1, 1, 1, 1) = defaultCaseStudyDesign ∧
      Function.Injective gridCaseStudyDesign := by
  have hE : StrictMono caseStudyElevations := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  have hL : StrictMono caseStudyLevelDiffs := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  have hD : StrictMono caseStudyAvgDemands := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  have hDia : StrictMono caseStudyDiameters := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  refine ⟨hE, hL, hD, hDia, ?_, ?_⟩
  · ext <;> norm_num [gridCaseStudyDesign_def, defaultCaseStudyDesign_def]
  · rintro ⟨i₁, j₁, k₁, l₁⟩ ⟨i₂, j₂, k₂, l₂⟩ heq
    rw [CaseStudyDesign.ext_iff] at heq
    rcases heq with ⟨he, _, hl, hd, hdia⟩
    dsimp only [gridCaseStudyDesign] at he hl hd hdia
    have hi : i₁ = i₂ := hE.injective he
    have hj : j₁ = j₂ := hL.injective (by linarith)
    have hk : k₁ = k₂ := hD.injective hd
    have hm : l₁ = l₂ := hDia.injective hdia
    subst hi hj hk hm; rfl

/-- Every tank diameter in `caseStudyDiameters` yields a strictly positive cylindrical tank area. -/
theorem cylindricalTankArea_caseStudyDiameters_pos (i : Fin 3) :
    0 < cylindricalTankArea (caseStudyDiameters i) := by
  refine cylindricalTankArea_pos ?_; fin_cases i <;> norm_num

/-- Required cumulative pumped flow `(∑ k, demand k) + levelDiff * aTank` across `K` time steps for
demand profile `demand : Fin K → ℝ`, net tank level change `levelDiff`, and tank area `aTank`. -/
@[expose] def cumulativePumpedFlow {K : ℕ} (demand : Fin K → ℝ) (levelDiff aTank : ℝ) : ℝ :=
  (∑ k : Fin K, demand k) + levelDiff * aTank

lemma cumulativePumpedFlow_def {K : ℕ} (demand : Fin K → ℝ) (levelDiff aTank : ℝ) :
    cumulativePumpedFlow demand levelDiff aTank = (∑ k : Fin K, demand k) + levelDiff * aTank :=
  rfl
@[simp, grind =] lemma cumulativePumpedFlow_apply {K : ℕ} (demand : Fin K → ℝ)
    (levelDiff aTank : ℝ) :
    cumulativePumpedFlow demand levelDiff aTank = (∑ k : Fin K, demand k) + levelDiff * aTank :=
  rfl

private lemma sum_fin_succ_sub_castSucc :
    ∀ {K : ℕ} (f : Fin (K + 1) → ℝ),
      (∑ k : Fin K, (f k.succ - f k.castSucc)) = f (Fin.last K) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_castSucc (fun m : Fin (n + 1) ↦ f m.castSucc)
    simp only [Fin.castSucc_zero] at ih
    change (∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc)) +
        (f (Fin.last (n + 1)) - f (Fin.last n).castSucc) = f (Fin.last (n + 1)) - f 0
    have hcomm : ∀ i : Fin n, f i.castSucc.succ = f i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hcomm]
    linarith

/-- **Exact cumulative pumped volume identity across `K` steps.** If at every step `k : Fin K` the
one-tank network satisfies connection-node mass balance with demand `demand k`, and the tank head
trajectory `hTank : Fin (K + 1) → ℝ` satisfies backward finite-difference tank conservation
`∀ k : Fin K, hTank k.succ - hTank k.castSucc = (1 / aTank) * qPipe k 2` (`aTank ≠ 0`), then total
cumulative pumped flow equals `(∑ k, demand k) + (hTank (Fin.last K) - hTank 0) * aTank`. -/
theorem sum_pumpedFlow_eq_cumulativePumpedFlow {K : ℕ}
    {qPipe : Fin K → Fin 4 → ℝ} {qPump : Fin K → Fin 2 → ℝ}
    {demand : Fin K → ℝ} {hTank : Fin (K + 1) → ℝ} {aTank : ℝ}
    (haTank : aTank ≠ 0)
    (hmb : IsNodalMassBalance caseStudyConnIncidence
      (fun k ↦ caseStudyFlow (qPipe k) (qPump k))
      (fun k ↦ caseStudyDemand (demand k)))
    (htank : ∀ k : Fin K, hTank k.succ - hTank k.castSucc = (1 / aTank) * qPipe k 2) :
    (∑ k : Fin K, (qPump k 0 + qPump k 1)) =
      cumulativePumpedFlow demand (hTank (Fin.last K) - hTank 0) aTank := by
  have hmb' := (isNodalMassBalance_caseStudy_iff qPipe qPump demand).mp hmb
  have hstep : ∀ k : Fin K, qPump k 0 + qPump k 1 =
      demand k + (hTank k.succ - hTank k.castSucc) * aTank := by
    intro k
    obtain ⟨_, e1, e2, e3⟩ := hmb' k
    have hk := htank k
    field_simp [haTank] at hk
    linarith
  calc
    (∑ k : Fin K, (qPump k 0 + qPump k 1)) =
        ∑ k : Fin K, (demand k + (hTank k.succ - hTank k.castSucc) * aTank) :=
      Finset.sum_congr rfl fun k _ ↦ hstep k
    _ = (∑ k : Fin K, demand k) + (∑ k : Fin K, (hTank k.succ - hTank k.castSucc)) * aTank := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = cumulativePumpedFlow demand (hTank (Fin.last K) - hTank 0) aTank := by
      rw [sum_fin_succ_sub_castSucc, cumulativePumpedFlow_apply]

/-- **Final tank level difference monotonicity (`cumulativePumpedFlow_strictMono_levelDiff`,
lines 802–803, Figs. 11–12).** For any positive tank area `0 < aTank` and fixed demand profile
`demand`, increasing the required net tank level gain from `Δx₁` to `Δx₂` (`Δx₁ < Δx₂`) strictly
increases required cumulative pumped flow by `aTank * (Δx₂ - Δx₁) > 0`. -/
theorem cumulativePumpedFlow_strictMono_levelDiff {K : ℕ} (demand : Fin K → ℝ)
    {aTank Δx₁ Δx₂ : ℝ} (haTank : 0 < aTank) (hΔx : Δx₁ < Δx₂) :
    cumulativePumpedFlow demand Δx₂ aTank - cumulativePumpedFlow demand Δx₁ aTank =
        aTank * (Δx₂ - Δx₁) ∧
      cumulativePumpedFlow demand Δx₁ aTank < cumulativePumpedFlow demand Δx₂ aTank := by
  have hdiff : cumulativePumpedFlow demand Δx₂ aTank - cumulativePumpedFlow demand Δx₁ aTank =
      aTank * (Δx₂ - Δx₁) := by simp only [cumulativePumpedFlow_apply]; ring
  exact ⟨hdiff, by linarith [mul_pos haTank (sub_pos.mpr hΔx)]⟩

/-- **Demand monotonicity (`cumulativePumpedFlow_strictMono_demand`, line 803).** If `demand₁ ≤
demand₂` pointwise across `Fin K` and `demand₁ k₀ < demand₂ k₀` at some step `k₀`, then required
cumulative pumped flow strictly increases for every tank level difference and tank area. -/
theorem cumulativePumpedFlow_strictMono_demand {K : ℕ} {demand₁ demand₂ : Fin K → ℝ}
    (levelDiff aTank : ℝ)
    (hle : ∀ k : Fin K, demand₁ k ≤ demand₂ k) (hlt : ∃ k₀ : Fin K, demand₁ k₀ < demand₂ k₀) :
    cumulativePumpedFlow demand₁ levelDiff aTank <
      cumulativePumpedFlow demand₂ levelDiff aTank := by
  rcases hlt with ⟨k₀, hk₀⟩
  simp only [cumulativePumpedFlow_apply]
  linarith [Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩]

/-- Box-bounded two-pump flow-schedule polytope on `Fin K × Fin 2` achieving cumulative pumped
flow `cumulativePumpedFlow demand levelDiff aTank` with per-pump capacity `qMax`. -/
@[expose] def caseStudyFlowFeasibleSet {K : ℕ} (qMax : ℝ) (demand : Fin K → ℝ)
    (levelDiff aTank : ℝ) : Set (Fin K → Fin 2 → ℝ) :=
  {qPump | (∀ k j, 0 ≤ qPump k j ∧ qPump k j ≤ qMax) ∧
    (∑ k : Fin K, (qPump k 0 + qPump k 1)) = cumulativePumpedFlow demand levelDiff aTank}

lemma caseStudyFlowFeasibleSet_def {K : ℕ} (qMax : ℝ) (demand : Fin K → ℝ) (levelDiff aTank : ℝ) :
    caseStudyFlowFeasibleSet qMax demand levelDiff aTank =
      {qPump | (∀ k j, 0 ≤ qPump k j ∧ qPump k j ≤ qMax) ∧
        (∑ k : Fin K, (qPump k 0 + qPump k 1)) =
          cumulativePumpedFlow demand levelDiff aTank} := rfl
@[simp, grind =] lemma mem_caseStudyFlowFeasibleSet_iff {K : ℕ} {qMax : ℝ}
    {demand : Fin K → ℝ} {levelDiff aTank : ℝ} {qPump : Fin K → Fin 2 → ℝ} :
    qPump ∈ caseStudyFlowFeasibleSet qMax demand levelDiff aTank ↔
      (∀ k j, 0 ≤ qPump k j ∧ qPump k j ≤ qMax) ∧
        (∑ k : Fin K, (qPump k 0 + qPump k 1)) =
          cumulativePumpedFlow demand levelDiff aTank := Iff.rfl

/-- Total pumping electricity cost `∑ k, ∑ j, unitPower (qPump k j) * tariff k * dt` across a
`K`-step horizon. -/
@[expose] def caseStudyScheduleCost {K : ℕ} (tariff : Fin K → ℝ) (dt : ℝ) (unitPower : ℝ → ℝ)
    (qPump : Fin K → Fin 2 → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ j : Fin 2, unitPower (qPump k j) * tariff k * dt

lemma caseStudyScheduleCost_def {K : ℕ} (tariff : Fin K → ℝ) (dt : ℝ) (unitPower : ℝ → ℝ)
    (qPump : Fin K → Fin 2 → ℝ) :
    caseStudyScheduleCost tariff dt unitPower qPump =
      ∑ k : Fin K, ∑ j : Fin 2, unitPower (qPump k j) * tariff k * dt := rfl
@[simp, grind =] lemma caseStudyScheduleCost_apply {K : ℕ} (tariff : Fin K → ℝ) (dt : ℝ)
    (unitPower : ℝ → ℝ) (qPump : Fin K → Fin 2 → ℝ) :
    caseStudyScheduleCost tariff dt unitPower qPump =
      ∑ k : Fin K, ∑ j : Fin 2, unitPower (qPump k j) * tariff k * dt := rfl

private lemma isCompact_caseStudyFlowFeasibleSet {K : ℕ} (qMax : ℝ) (demand : Fin K → ℝ)
    (levelDiff aTank : ℝ) :
    IsCompact (caseStudyFlowFeasibleSet qMax demand levelDiff aTank) := by
  let box : Set (Fin K → Fin 2 → ℝ) :=
    Set.pi Set.univ fun _ : Fin K ↦ Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc 0 qMax
  have hcomp_box : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_sum : Continuous (fun q : Fin K → Fin 2 → ℝ ↦ ∑ k : Fin K, (q k 0 + q k 1)) := by
    fun_prop
  have heq_set : caseStudyFlowFeasibleSet qMax demand levelDiff aTank =
      box ∩ (fun q : Fin K → Fin 2 → ℝ ↦ ∑ k : Fin K, (q k 0 + q k 1)) ⁻¹'
        {cumulativePumpedFlow demand levelDiff aTank} := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      mem_caseStudyFlowFeasibleSet_iff]
    exact and_congr_left' ⟨fun h k _ j _ ↦ h k j, fun h k j ↦ h k trivial j trivial⟩
  refine hcomp_box.of_isClosed_subset ?_ (fun q hq k _ j _ ↦ hq.1 k j)
  rw [heq_set]
  exact hcomp_box.isClosed.inter (isClosed_singleton.preimage hcont_sum)

private lemma sInf_caseStudyScheduleCost_lt_of_vol_lt {K : ℕ}
    {qMax dt : ℝ} {tariff : Fin K → ℝ} {unitPower : ℝ → ℝ}
    {d₁ d₂ : Fin K → ℝ} {Δx₁ Δx₂ aTank : ℝ}
    (hdt : 0 < dt) (htariff : ∀ k : Fin K, 0 < tariff k)
    (hcontP : Continuous unitPower) (hmonoP : StrictMonoOn unitPower (Set.Ici 0))
    (hV₁ : 0 ≤ cumulativePumpedFlow d₁ Δx₁ aTank)
    (hVlt : cumulativePumpedFlow d₁ Δx₁ aTank < cumulativePumpedFlow d₂ Δx₂ aTank)
    (hne₂ : (caseStudyFlowFeasibleSet qMax d₂ Δx₂ aTank).Nonempty) :
    sInf (caseStudyScheduleCost tariff dt unitPower ''
        caseStudyFlowFeasibleSet qMax d₁ Δx₁ aTank) <
      sInf (caseStudyScheduleCost tariff dt unitPower ''
        caseStudyFlowFeasibleSet qMax d₂ Δx₂ aTank) := by
  let V₁ := cumulativePumpedFlow d₁ Δx₁ aTank
  let V₂ := cumulativePumpedFlow d₂ Δx₂ aTank
  have hV₂_pos : 0 < V₂ := lt_of_le_of_lt hV₁ hVlt
  have hcont_cost : Continuous (caseStudyScheduleCost tariff dt unitPower) := by
    rw [show caseStudyScheduleCost tariff dt unitPower =
        fun q ↦ ∑ k : Fin K, ∑ j : Fin 2, unitPower (q k j) * tariff k * dt from rfl]
    fun_prop
  obtain ⟨q₂, hq₂_mem, hq₂_min⟩ :=
    (isCompact_caseStudyFlowFeasibleSet qMax d₂ Δx₂ aTank).exists_isMinOn
      hne₂ hcont_cost.continuousOn
  have hsInf₂ :
      sInf (caseStudyScheduleCost tariff dt unitPower ''
        caseStudyFlowFeasibleSet qMax d₂ Δx₂ aTank) =
      caseStudyScheduleCost tariff dt unitPower q₂ :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt (hne₂.image _)
      (by rintro _ ⟨q, hq, rfl⟩; exact hq₂_min hq) (fun w hw ↦ ⟨_, ⟨q₂, hq₂_mem, rfl⟩, hw⟩)
  let θ : ℝ := V₁ / V₂
  have hθ0 : 0 ≤ θ := div_nonneg hV₁ hV₂_pos.le
  have hθ1 : θ < 1 := (div_lt_one hV₂_pos).mpr hVlt
  let q₁ : Fin K → Fin 2 → ℝ := fun k j ↦ θ * q₂ k j
  obtain ⟨hbox₂, hsum₂⟩ := mem_caseStudyFlowFeasibleSet_iff.mp hq₂_mem
  have hq₁_mem : q₁ ∈ caseStudyFlowFeasibleSet qMax d₁ Δx₁ aTank := by
    rw [mem_caseStudyFlowFeasibleSet_iff]
    refine ⟨fun k j ↦ ⟨mul_nonneg hθ0 (hbox₂ k j).1, by nlinarith [(hbox₂ k j).1, (hbox₂ k j).2]⟩,
      ?_⟩
    have hpull : (∑ k : Fin K, (q₁ k 0 + q₁ k 1)) = θ * ∑ k : Fin K, (q₂ k 0 + q₂ k 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [q₁]; ring
    rw [hpull, hsum₂]; exact div_mul_cancel₀ V₁ hV₂_pos.ne'
  have hex_pos : ∃ k : Fin K, ∃ j : Fin 2, 0 < q₂ k j := by
    by_contra! hall
    have hsum0 : (∑ k : Fin K, (q₂ k 0 + q₂ k 1)) = 0 := Finset.sum_eq_zero fun k _ ↦ by
      linarith [hall k 0, (hbox₂ k 0).1, hall k 1, (hbox₂ k 1).1]
    linarith [hsum₂, hV₂_pos]
  rcases hex_pos with ⟨k₀, j₀, hpos₀⟩
  have hterm_le : ∀ k j,
      unitPower (q₁ k j) * tariff k * dt ≤ unitPower (q₂ k j) * tariff k * dt := fun k j ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hmonoP.monotoneOn (mul_nonneg hθ0 (hbox₂ k j).1) (hbox₂ k j).1
        (by change θ * q₂ k j ≤ q₂ k j; nlinarith [(hbox₂ k j).1]))
      (htariff k).le) hdt.le
  have hcost_lt :
      caseStudyScheduleCost tariff dt unitPower q₁ <
        caseStudyScheduleCost tariff dt unitPower q₂ := by
    simp only [caseStudyScheduleCost_apply]
    refine Finset.sum_lt_sum (fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le k j)
      ⟨k₀, Finset.mem_univ k₀, Finset.sum_lt_sum (fun j _ ↦ hterm_le k₀ j)
        ⟨j₀, Finset.mem_univ j₀, ?_⟩⟩
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (hmonoP (mul_nonneg hθ0 hpos₀.le) hpos₀.le
        (by change θ * q₂ k₀ j₀ < q₂ k₀ j₀; nlinarith))
      (htariff k₀)) hdt
  obtain ⟨q₁_min, _, hq₁_isMin⟩ :=
    (isCompact_caseStudyFlowFeasibleSet qMax d₁ Δx₁ aTank).exists_isMinOn
      ⟨q₁, hq₁_mem⟩ hcont_cost.continuousOn
  have hsInf₁_le :
      sInf (caseStudyScheduleCost tariff dt unitPower ''
        caseStudyFlowFeasibleSet qMax d₁ Δx₁ aTank) ≤
      caseStudyScheduleCost tariff dt unitPower q₁ :=
    csInf_le ⟨caseStudyScheduleCost tariff dt unitPower q₁_min,
      by rintro _ ⟨q, hq, rfl⟩; exact hq₁_isMin hq⟩ ⟨q₁, hq₁_mem, rfl⟩
  linarith

/-- **Optimal pumping cost strict monotonicity in final tank level difference (Figs. 11–12,
line 802).** Under positive electricity tariffs `0 < tariff k`, `0 < dt`, and any continuous
strictly increasing pumping power curve `unitPower` on `[0, ∞)` (including affine `m^q > 0` and
cubic `singlePumpPower`), increasing the required tank level gain `Δx₁ < Δx₂` strictly increases
the globally minimum feasible pumping cost. -/
theorem sInf_caseStudyScheduleCost_lt_of_levelDiff_lt {K : ℕ}
    {qMax dt aTank Δx₁ Δx₂ : ℝ} {tariff demand : Fin K → ℝ} {unitPower : ℝ → ℝ}
    (hdt : 0 < dt) (htariff : ∀ k : Fin K, 0 < tariff k)
    (haTank : 0 < aTank) (hΔx : Δx₁ < Δx₂)
    (hcontP : Continuous unitPower) (hmonoP : StrictMonoOn unitPower (Set.Ici 0))
    (hV₁ : 0 ≤ cumulativePumpedFlow demand Δx₁ aTank)
    (hne₂ : (caseStudyFlowFeasibleSet qMax demand Δx₂ aTank).Nonempty) :
    sInf (caseStudyScheduleCost tariff dt unitPower ''
        caseStudyFlowFeasibleSet qMax demand Δx₁ aTank) <
      sInf (caseStudyScheduleCost tariff dt unitPower ''
        caseStudyFlowFeasibleSet qMax demand Δx₂ aTank) :=
  sInf_caseStudyScheduleCost_lt_of_vol_lt hdt htariff hcontP hmonoP hV₁
    (cumulativePumpedFlow_strictMono_levelDiff demand haTank hΔx).2 hne₂

/-- **Optimal pumping cost strict monotonicity in water demand (Figs. 11–12, line 803).** Under
positive electricity tariffs and a continuous strictly increasing pumping power curve on `[0, ∞)`,
increasing the demand profile (`demand₁ ≤ demand₂`, strictly `<` at some step) strictly increases
the globally minimum feasible pumping cost. -/
theorem sInf_caseStudyScheduleCost_lt_of_demand_lt {K : ℕ}
    {qMax dt levelDiff aTank : ℝ} {tariff demand₁ demand₂ : Fin K → ℝ} {unitPower : ℝ → ℝ}
    (hdt : 0 < dt) (htariff : ∀ k : Fin K, 0 < tariff k)
    (hle : ∀ k : Fin K, demand₁ k ≤ demand₂ k) (hlt : ∃ k₀ : Fin K, demand₁ k₀ < demand₂ k₀)
    (hcontP : Continuous unitPower) (hmonoP : StrictMonoOn unitPower (Set.Ici 0))
    (hV₁ : 0 ≤ cumulativePumpedFlow demand₁ levelDiff aTank)
    (hne₂ : (caseStudyFlowFeasibleSet qMax demand₂ levelDiff aTank).Nonempty) :
    sInf (caseStudyScheduleCost tariff dt unitPower ''
        caseStudyFlowFeasibleSet qMax demand₁ levelDiff aTank) <
      sInf (caseStudyScheduleCost tariff dt unitPower ''
        caseStudyFlowFeasibleSet qMax demand₂ levelDiff aTank) :=
  sInf_caseStudyScheduleCost_lt_of_vol_lt hdt htariff hcontP hmonoP hV₁
    (cumulativePumpedFlow_strictMono_demand levelDiff aTank hle hlt) hne₂

/-- **Tank elevation monotonicity of tank head, pump head gain, pump speed, and power (line 803).**
Raising tank base elevation `z₁ < z₂` at fixed water level `x`, total flow `qTotal ≥ 0`, and demand
`d` in `IsNonlinearHydraulicEquilibrium` (`A ≤ 0`, `0 < C`, `0 < nActive`, `0 < s₁`, `0 < s₂`, with
nonnegative pump head gain `0 ≤ hConn₂ 1 - hConn₂ 0`) shifts tank head upward by `z₂ - z₁ > 0`,
increases required pump head gain by `z₂ - z₁ > 0`, forces strictly higher pump speed `s₁ < s₂`,
and strictly increases both linearized pump power (when `0 < m^s`) and exact cubic group power
(when `0 ≤ a₂, 0 ≤ a₁, 0 < a₀`). -/
theorem tankElevation_strictMono_pumpHead_speed_power
    {rPipe : Fin 4 → ℝ} {A B C hRes x d z₁ z₂ : ℝ}
    {nActive : ℕ} {s₁ s₂ qTotal : ℝ} {hConn₁ hConn₂ : Fin 4 → ℝ} {a₃ a₂ a₁ a₀ q₀ s₀ : ℝ}
    (hz : z₁ < z₂) (hA : A ≤ 0) (hC : 0 < C) (hn : 0 < nActive)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hq : 0 ≤ qTotal)
    (heq₁ : IsNonlinearHydraulicEquilibrium rPipe A B C hRes (z₁ + x) d nActive s₁ qTotal hConn₁)
    (heq₂ : IsNonlinearHydraulicEquilibrium rPipe A B C hRes (z₂ + x) d nActive s₂ qTotal hConn₂)
    (hdh₂ : 0 ≤ hConn₂ 1 - hConn₂ 0)
    (hms : 0 < linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀)
    (ha₂ : 0 ≤ a₂) (ha₁ : 0 ≤ a₁) (ha₀ : 0 < a₀) :
    (z₂ + x) - (z₁ + x) = z₂ - z₁ ∧
      (hConn₂ 1 - hConn₂ 0) - (hConn₁ 1 - hConn₁ 0) = z₂ - z₁ ∧
      hConn₁ 1 - hConn₁ 0 < hConn₂ 1 - hConn₂ 0 ∧
      s₁ < s₂ ∧
      linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ (qTotal / (nActive : ℝ)) s₁ <
        linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ (qTotal / (nActive : ℝ)) s₂ ∧
      groupPumpPowerRatio a₃ a₂ a₁ a₀ qTotal (nActive : ℝ) s₁ <
        groupPumpPowerRatio a₃ a₂ a₁ a₀ qTotal (nActive : ℝ) s₂ := by
  obtain ⟨h0₁, hp₁, h2₁, ht₁, _⟩ :=
    (isNonlinearHydraulicEquilibrium_iff rPipe A B C hRes (z₁ + x) d nActive s₁ qTotal hConn₁).mp
      heq₁
  obtain ⟨h0₂, hp₂, h2₂, ht₂, _⟩ :=
    (isNonlinearHydraulicEquilibrium_iff rPipe A B C hRes (z₂ + x) d nActive s₂ qTotal hConn₂).mp
      heq₂
  have hnR : (0 : ℝ) < nActive := Nat.cast_pos.mpr hn
  have hpoly_lt : pumpHeadPoly A B C qTotal (nActive : ℝ) s₁ <
      pumpHeadPoly A B C qTotal (nActive : ℝ) s₂ := by linarith
  have hpoly₂_nonneg : 0 ≤ pumpHeadPoly A B C qTotal (nActive : ℝ) s₂ := by linarith
  rw [pumpHeadPoly_def] at hpoly₂_nonneg
  have hAq_nonpos : A * qTotal ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA (sq_nonneg qTotal)
  have hBC_nonneg : 0 ≤ B * qTotal + C * (nActive : ℝ) * s₂ :=
    nonneg_of_mul_nonneg_right (by nlinarith) (mul_pos hnR hs₂)
  have hfac_pos : 0 < (nActive : ℝ) * (B * qTotal + C * (nActive : ℝ) * (s₂ + s₁)) :=
    mul_pos hnR (by linarith [mul_pos (mul_pos hC hnR) hs₁])
  have hpoly_diff :
      pumpHeadPoly A B C qTotal (nActive : ℝ) s₂ - pumpHeadPoly A B C qTotal (nActive : ℝ) s₁ =
        (s₂ - s₁) * ((nActive : ℝ) * (B * qTotal + C * (nActive : ℝ) * (s₂ + s₁))) := by
    rw [pumpHeadPoly_def, pumpHeadPoly_def]; ring
  have hs_lt : s₁ < s₂ := sub_pos.mp (pos_of_mul_pos_left (by linarith) hfac_pos.le)
  have hlin_lt :
      linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ (qTotal / (nActive : ℝ)) s₁ <
        linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ (qTotal / (nActive : ℝ)) s₂ := by
    rw [linPumpPowerAffine_def, linPumpPowerAffine_def]; nlinarith
  have hcub_lt :
      groupPumpPowerRatio a₃ a₂ a₁ a₀ qTotal (nActive : ℝ) s₁ <
        groupPumpPowerRatio a₃ a₂ a₁ a₀ qTotal (nActive : ℝ) s₂ := by
    let qEach := qTotal / (nActive : ℝ)
    have hqEach : 0 ≤ qEach := div_nonneg hq hnR.le
    have hmul_q : (nActive : ℝ) * qEach = qTotal := mul_div_cancel₀ qTotal hnR.ne'
    conv_lhs => rw [← hmul_q]
    conv_rhs => rw [← hmul_q]
    rw [groupPumpPowerRatio_parallel_scaling a₃ a₂ a₁ a₀ qEach hnR.ne' hs₁.ne',
      groupPumpPowerRatio_parallel_scaling a₃ a₂ a₁ a₀ qEach hnR.ne' hs₂.ne']
    refine mul_lt_mul_of_pos_left ?_ hnR
    rw [singlePumpPower_def, singlePumpPower_def]
    have hterm2 := mul_le_mul_of_nonneg_left hs_lt.le (mul_nonneg ha₂ (sq_nonneg qEach))
    have hterm1 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁.le hs_lt.le 2) (mul_nonneg ha₁ hqEach)
    have hterm0 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_lt hs₁.le (by decide : (3 : ℕ) ≠ 0)) ha₀
    linarith
  exact ⟨by ring, by linarith, by linarith, hs_lt, hlin_lt, hcub_lt⟩

end ParametricSensitivity

/-! ### 4. Reservoir Level Mean Absolute Error (`MAE`) -/

section TankLevelMAE

/-- Mean absolute error `(∑ k : Fin K, |xSim k - xMilp k|) / K` between simulated and MILP-computed
tank level time series (Fig. 10, Subsection 3.1 lines 776–779). -/
@[expose] noncomputable def tankLevelMAE {K : ℕ} (xSim xMilp : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, |xSim k - xMilp k|) / (K : ℝ)

lemma tankLevelMAE_def {K : ℕ} (xSim xMilp : Fin K → ℝ) :
    tankLevelMAE xSim xMilp = (∑ k : Fin K, |xSim k - xMilp k|) / (K : ℝ) := rfl
@[simp, grind =] lemma tankLevelMAE_apply {K : ℕ} (xSim xMilp : Fin K → ℝ) :
    tankLevelMAE xSim xMilp = (∑ k : Fin K, |xSim k - xMilp k|) / (K : ℝ) := rfl

/-- `tankLevelMAE` vanishes on identical trajectories. -/
theorem tankLevelMAE_self {K : ℕ} (x : Fin K → ℝ) : tankLevelMAE x x = 0 := by
  simp [tankLevelMAE_apply]

/-- Shift invariance of `tankLevelMAE`: adding constant tank elevation `z` to water levels `xSim`
and `xMilp` preserves `tankLevelMAE`. -/
theorem tankLevelMAE_add_const {K : ℕ} (z : ℝ) (xSim xMilp : Fin K → ℝ) :
    tankLevelMAE (fun k ↦ z + xSim k) (fun k ↦ z + xMilp k) = tankLevelMAE xSim xMilp := by
  simp only [tankLevelMAE_apply, add_sub_add_left_eq_sub]

/-- Nonnegativity of `tankLevelMAE` for all `K : ℕ` and trajectories `xSim, xMilp`. -/
theorem tankLevelMAE_nonneg {K : ℕ} (xSim xMilp : Fin K → ℝ) : 0 ≤ tankLevelMAE xSim xMilp := by
  rw [tankLevelMAE_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg K)

/-- Symmetry of `tankLevelMAE`. -/
theorem tankLevelMAE_symm {K : ℕ} (xSim xMilp : Fin K → ℝ) :
    tankLevelMAE xSim xMilp = tankLevelMAE xMilp xSim := by
  simp only [tankLevelMAE_apply, abs_sub_comm]

/-- **Definiteness of `tankLevelMAE` (`0 < K`).** For a nonempty time horizon `0 < K`,
`tankLevelMAE xSim xMilp = 0` if and only if `xSim = xMilp` at every time step. -/
theorem tankLevelMAE_eq_zero_iff {K : ℕ} (hK : 0 < K) (xSim xMilp : Fin K → ℝ) :
    tankLevelMAE xSim xMilp = 0 ↔ xSim = xMilp := by
  have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  rw [tankLevelMAE_apply, div_eq_zero_iff, or_iff_left hK_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero, funext_iff]

/-- **Triangle inequality for `tankLevelMAE`.** -/
theorem tankLevelMAE_triangle {K : ℕ} (x₁ x₂ x₃ : Fin K → ℝ) :
    tankLevelMAE x₁ x₃ ≤ tankLevelMAE x₁ x₂ + tankLevelMAE x₂ x₃ := by
  simp only [tankLevelMAE_apply, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg K)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ abs_sub_le (x₁ k) (x₂ k) (x₃ k)

/-- Pointwise tank-head discrepancy bound under `IsTankDynamics` (`0 < aTank`). -/
theorem abs_tankHead_sub_le_of_flow_diff {K : ℕ} {hK : 0 < K} {aTank hInit : ℝ}
    {hSim hMilp qSim qMilp : Fin K → ℝ}
    (haTank : 0 < aTank)
    (hdynSim : IsTankDynamics hK aTank hInit hSim qSim)
    (hdynMilp : IsTankDynamics hK aTank hInit hMilp qMilp) (k : Fin K) :
    |hSim k - hMilp k| ≤ (1 / aTank) * ∑ m : Fin K, |qSim m - qMilp m| := by
  have heqSim := (isTankDynamics_iff_eq_tankHeadTrajectory hK aTank hInit hSim qSim).mp hdynSim
  have heqMilp := (isTankDynamics_iff_eq_tankHeadTrajectory hK aTank hInit hMilp qMilp).mp hdynMilp
  rw [heqSim, heqMilp, tankHeadTrajectory_apply, tankHeadTrajectory_apply]
  let S := Finset.univ.filter (fun m : Fin K ↦ 0 < m.val ∧ m ≤ k)
  have hsub : (hInit + (1 / aTank) * ∑ m ∈ S, qSim m) -
      (hInit + (1 / aTank) * ∑ m ∈ S, qMilp m) =
      (1 / aTank) * ∑ m ∈ S, (qSim m - qMilp m) := by rw [Finset.sum_sub_distrib]; ring
  have hinv_pos : 0 < 1 / aTank := one_div_pos.mpr haTank
  rw [hsub, abs_mul, abs_of_pos hinv_pos]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_univ_sum_of_nonneg fun m ↦ abs_nonneg (qSim m - qMilp m)))
    hinv_pos.le

/-- **Flow-discrepancy propagation bound on `tankLevelMAE` (`tankLevelMAE_le_of_flow_diff`,
formalizing Subsection 3.1 line 759).** If both `hSim` and `hMilp` satisfy
`IsTankDynamics hK aTank hInit` (`0 < aTank`) with net tank flows `qSim` and `qMilp`, then
`tankLevelMAE hSim hMilp ≤ (1 / aTank) * ∑ m, |qSim m - qMilp m|`. -/
theorem tankLevelMAE_le_of_flow_diff {K : ℕ} {hK : 0 < K} {aTank hInit : ℝ}
    {hSim hMilp qSim qMilp : Fin K → ℝ}
    (haTank : 0 < aTank)
    (hdynSim : IsTankDynamics hK aTank hInit hSim qSim)
    (hdynMilp : IsTankDynamics hK aTank hInit hMilp qMilp) :
    tankLevelMAE hSim hMilp ≤ (1 / aTank) * ∑ m : Fin K, |qSim m - qMilp m| := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [tankLevelMAE_apply, div_le_iff₀ hK_pos]
  let B := (1 / aTank) * ∑ m : Fin K, |qSim m - qMilp m|
  calc
    (∑ k : Fin K, |hSim k - hMilp k|) ≤ ∑ _k : Fin K, B :=
      Finset.sum_le_sum fun k _ ↦ abs_tankHead_sub_le_of_flow_diff haTank hdynSim hdynMilp k
    _ = B * (K : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Forced-demand cancellation in `tankLevelMAE` on the one-tank network (line 759).** When both
simulator and MILP trajectories satisfy `caseStudyConnIncidence` mass balance under the same forced
demand profile `demand : Fin K → ℝ`, `qSimTank m - qMilpTank m` reduces to the total pumped-flow
difference `(qSimPump m 0 + qSimPump m 1) - (qMilpPump m 0 + qMilpPump m 1)`, bounding
`tankLevelMAE hSim hMilp` by `(1 / aTank)` times cumulative pumped-flow discrepancy. -/
theorem caseStudy_tankLevelMAE_le_of_pumpedFlow_diff {K : ℕ} {hK : 0 < K} {aTank hInit : ℝ}
    {qSimPipe qMilpPipe : Fin K → Fin 4 → ℝ} {qSimPump qMilpPump : Fin K → Fin 2 → ℝ}
    {demand hSim hMilp : Fin K → ℝ}
    (haTank : 0 < aTank)
    (hmbSim : IsNodalMassBalance caseStudyConnIncidence
      (fun k ↦ caseStudyFlow (qSimPipe k) (qSimPump k))
      (fun k ↦ caseStudyDemand (demand k)))
    (hmbMilp : IsNodalMassBalance caseStudyConnIncidence
      (fun k ↦ caseStudyFlow (qMilpPipe k) (qMilpPump k))
      (fun k ↦ caseStudyDemand (demand k)))
    (hdynSim : IsTankDynamics hK aTank hInit hSim (fun k ↦ qSimPipe k 2))
    (hdynMilp : IsTankDynamics hK aTank hInit hMilp (fun k ↦ qMilpPipe k 2)) :
    tankLevelMAE hSim hMilp ≤
      (1 / aTank) *
        ∑ m : Fin K, |(qSimPump m 0 + qSimPump m 1) - (qMilpPump m 0 + qMilpPump m 1)| := by
  have hSim' := (isNodalMassBalance_caseStudy_iff qSimPipe qSimPump demand).mp hmbSim
  have hMilp' := (isNodalMassBalance_caseStudy_iff qMilpPipe qMilpPump demand).mp hmbMilp
  refine (tankLevelMAE_le_of_flow_diff haTank hdynSim hdynMilp).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  obtain ⟨_, e1S, e2S, e3S⟩ := hSim' m
  obtain ⟨_, e1M, e2M, e3M⟩ := hMilp' m
  rw [show qSimPipe m 2 - qMilpPipe m 2 =
      (qSimPump m 0 + qSimPump m 1) - (qMilpPump m 0 + qMilpPump m 1) by linarith]

end TankLevelMAE

/-! ### 5. Intended-Domain Section 3 Benchmark Witness -/

section BenchmarkWitness

/-- **Intended-domain Section 3 benchmark witness.** Instantiates `defaultCaseStudyDesign`
(`z_t = 230` m, `x_t^{init} = 2.5` m, `hTank = 232.5` m, `\bar{d} = 42.7` L/s, `D_t = 15` m) at
the center `(1, 1, 1, 1)` of the `81`-point parameter grid, proves existence and uniqueness of the
nonlinear hydraulic equilibrium with `2` active parallel VSPs (`A = -1/100`, `B = 0`, `C = 25`,
`s = 1`, total group intercept flow `100` L/s) on the four-pipe Fig. 4 topology with positive
resistances `![1/1000, 1/1000, 1/500, 1/500]` and reservoir head `200` m, and verifies the
multi-step `IsTankDynamics` and `tankLevelMAE` flow-discrepancy bound. -/
theorem caseStudy_section3_witness :
    let design := defaultCaseStudyDesign
    let rPipe : Fin 4 → ℝ := ![1 / 1000, 1 / 1000, 1 / 500, 1 / 500]
    let A : ℝ := -1 / 100; let B : ℝ := 0; let C : ℝ := 25; let hRes : ℝ := 200
    let qSim : Fin 3 → ℝ := ![0, 10, -5]
    let qMilp : Fin 3 → ℝ := ![0, 9, -4]
    let hSim := tankHeadTrajectory design.tankArea design.initHead qSim
    let hMilp := tankHeadTrajectory design.tankArea design.initHead qMilp
    gridCaseStudyDesign (1, 1, 1, 1) = design ∧
      0 < design.tankArea ∧
      2 * pumpInterceptFlow A B C 1 = 100 ∧
      (∃! p : ℝ × (Fin 4 → ℝ),
        p.1 ∈ Set.Icc 0 (2 * pumpInterceptFlow A B C 1) ∧
          IsNonlinearHydraulicEquilibrium rPipe A B C hRes design.initHead design.avgDemand
            2 1 p.1 p.2) ∧
      0 < tankLevelMAE hSim hMilp ∧
      tankLevelMAE hSim hMilp ≤ (1 / design.tankArea) * ∑ m : Fin 3, |qSim m - qMilp m| := by
  intro design rPipe A B C hRes qSim qMilp hSim hMilp
  have harea : 0 < design.tankArea := by
    rw [CaseStudyDesign.tankArea_apply]
    exact cylindricalTankArea_pos (by norm_num [design, defaultCaseStudyDesign_def])
  have hqint : pumpInterceptFlow A B C 1 = 50 := by
    rw [pumpInterceptFlow_def]; dsimp only [A, B, C]
    rw [show (0 : ℝ) ^ 2 - 4 * (-1 / 100) * 25 = (1 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hqMax : (2 : ℝ) * pumpInterceptFlow A B C 1 = 100 := by linarith
  have heq_unique :
      ∃! p : ℝ × (Fin 4 → ℝ),
        p.1 ∈ Set.Icc 0 ((2 : ℕ) * pumpInterceptFlow A B C 1) ∧
          IsNonlinearHydraulicEquilibrium rPipe A B C hRes design.initHead design.avgDemand
            2 1 p.1 p.2 := by
    refine existsUnique_nonlinear_hydraulic_equilibrium_intercept
      (by norm_num [A]) (by norm_num [B]) (by norm_num [C]) (by decide) (by norm_num)
      (by norm_num [rPipe]) (by norm_num [rPipe]) (by norm_num [rPipe]) ?_ ?_
    · rw [pipeHeadlossChar_of_nonpos]
      · norm_num [design, defaultCaseStudyDesign_def, rPipe, hRes, C]
      · norm_num [design, defaultCaseStudyDesign_def]
    · rw [Nat.cast_ofNat, hqMax, pipeHeadlossChar_of_nonneg]
      · norm_num [design, defaultCaseStudyDesign_def, rPipe, hRes]
      · norm_num [design, defaultCaseStudyDesign_def]
  have hdynSim : IsTankDynamics (by decide : 0 < 3) design.tankArea design.initHead hSim qSim :=
    isTankDynamics_tankHeadTrajectory (by decide) design.tankArea design.initHead qSim
  have hdynMilp : IsTankDynamics (by decide : 0 < 3) design.tankArea design.initHead hMilp qMilp :=
    isTankDynamics_tankHeadTrajectory (by decide) design.tankArea design.initHead qMilp
  have hne : hSim ≠ hMilp := by
    intro heq
    have h1 := congrFun heq 1
    dsimp only [hSim, hMilp] at h1
    rw [tankHeadTrajectory_apply, tankHeadTrajectory_apply] at h1
    have hS1 : Finset.univ.filter (fun m : Fin 3 ↦ 0 < m.val ∧ m ≤ 1) = {1} := by
      ext m; fin_cases m <;> simp
    rw [hS1, Finset.sum_singleton, Finset.sum_singleton] at h1
    have hq1 : qSim 1 = qMilp 1 := mul_left_cancel₀ (one_div_ne_zero harea.ne') (by linarith)
    norm_num [qSim, qMilp] at hq1
  have hmae_pos : 0 < tankLevelMAE hSim hMilp :=
    lt_of_le_of_ne (tankLevelMAE_nonneg hSim hMilp)
      (fun h0 ↦ hne ((tankLevelMAE_eq_zero_iff (by decide) hSim hMilp).mp h0.symm))
  exact ⟨strictMono_and_center_caseStudyGrid.2.2.2.2.1, harea, hqMax,
    by simpa only [Nat.cast_ofNat] using heq_unique, hmae_pos,
    tankLevelMAE_le_of_flow_diff harea hdynSim hdynMilp⟩

end BenchmarkWitness

end Papers.arxiv_2309_04715
