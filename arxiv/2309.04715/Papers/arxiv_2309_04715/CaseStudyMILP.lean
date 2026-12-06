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

public import Papers.arxiv_2309_04715.NetworkMILPAssembly
public import Papers.arxiv_2309_04715.CaseStudyHydraulics

/-!
# Coupled Case-Study VSP MILP Configuration and Section 3 Cost Monotonicity

This module formalizes the coupled Section 3 (`milp_scheduling_manuscript.tex:705–820`, Figs. 4,
11, 12, lines 802–803) variable-speed pump (VSP) mixed-integer linear program
(`WaterNetworkMILPConfig.IsFeasible`) for the one-tank, two-parallel-VSP, four-pipe,
single-demand-node benchmark network, together with weak level-difference monotonicity and strict
tank-elevation monotonicity (see `CaseStudyMILPMonotonicity.lean` for strict level-difference and
demand monotonicity, and `CaseStudyMILPWitness.lean` for the unconditional concrete Section 3
benchmark witness).

## Main declarations

- **Full coupled Section 3 MILP configuration and minimum terminal level enforcement**:
  `caseStudyMILPFromNode`, `caseStudyMILPToNode`, `caseStudyMILPConfig`,
  `caseStudyMILPFeasibleWithMinLevel`, `exists_isMinOn_caseStudyMILPFeasibleWithMinLevel`,
  `sum_pumpedFlow_postInit_eq_of_isFeasible`.
- **Comparative-statics cost monotonicity on the full coupled VSP MILP**:
  `sInf_caseStudyMILP_cost_le_of_levelDiff_le`,
  `sInf_caseStudyMILP_cost_lt_of_elevation_lt`
  (with `sInf_caseStudyMILP_cost_lt_of_levelDiff_lt` and
  `sInf_caseStudyMILP_cost_lt_of_demand_lt` in `CaseStudyMILPMonotonicity.lean`, and the
  unconditional concrete Section 3 witness `caseStudyMILP_section3_witness` in
  `CaseStudyMILPWitness.lean`).

## Source correspondence

Corresponds to `milp_scheduling_manuscript.tex` (`arXiv:2309.04715v1`):
- Section 2.3.2 (`Enforcing tank levels`, Eq. (33), lines 622–625) and Section 3 (lines 722,
  802–803, Figs. 4, 11, 12).

## Formalization Notes

1. **Terminal tank-level inequality direction (`Eq. (33)` vs. Section 3 target level)**:
   Literal Eq. (33) (`IsFinalTankLevelEnforced`) imposes an upper bound
   `h_t(K - 1) - h_t(0) ≤ δ`, whereas the prose of Section 2.3.2 (line 622) and the Section 3
   batch runs (`x_t^{end} - x_t^{init} ∈ {-0.5, 0, +0.5}`, lines 722, 802) require the tank not
   to empty below a minimum target difference `Δx ≤ h_t(K - 1) - h_t(0)`.
   `caseStudyMILPFeasibleWithMinLevel` enforces this lower bound alongside `cfg.IsFeasible`.
2. **Weak vs. strict monotonicity in discrete coupled VSP MILPs**: Weak cost monotonicity in
   `Δx₁ ≤ Δx₂` holds unconditionally on `caseStudyMILPFeasibleWithMinLevel`
   (`sInf_caseStudyMILP_cost_le_of_levelDiff_le`). Strict monotonicity under discrete ON/OFF
   binaries, facet selectors, and pipe segments holds whenever an optimal schedule admits interior
   perturbation slack (`sInf_caseStudyMILP_cost_lt_of_elevation_lt`,
   `sInf_caseStudyMILP_cost_lt_of_levelDiff_lt`, `sInf_caseStudyMILP_cost_lt_of_demand_lt`), and
   is verified unconditionally on concrete benchmark instances in `caseStudyMILP_section3_witness`
   (`CaseStudyMILPWitness.lean`).
-/

public section

open Matrix

namespace Papers.arxiv_2309_04715

/-! ### 1. Coupled Case-Study MILP Configuration and Tank-Level Enforcement -/

section CaseStudyMILPConfig

/-- Upstream endpoint map `Fin 4 ⊕ Fin 2 → Fin 4 ⊕ (Fin 1 ⊕ Fin 1)` of the Section 3 one-tank
network, splitting fixed-head nodes `Fin 2` into reservoir `Sum.inl 0` and tank `Sum.inr 0`. -/
@[expose]
def caseStudyMILPFromNode : Fin 4 ⊕ Fin 2 → Fin 4 ⊕ (Fin 1 ⊕ Fin 1)
  | Sum.inl 0 => Sum.inr (Sum.inl 0)
  | Sum.inl 1 => Sum.inl 1
  | Sum.inl 2 => Sum.inl 2
  | Sum.inl 3 => Sum.inl 2
  | Sum.inr _ => Sum.inl 0

@[simp, grind =]
lemma caseStudyMILPFromNode_inl_zero :
    caseStudyMILPFromNode (Sum.inl 0) = Sum.inr (Sum.inl 0) := rfl
@[simp, grind =]
lemma caseStudyMILPFromNode_inl_one : caseStudyMILPFromNode (Sum.inl 1) = Sum.inl 1 := rfl
@[simp, grind =]
lemma caseStudyMILPFromNode_inl_two : caseStudyMILPFromNode (Sum.inl 2) = Sum.inl 2 := rfl
@[simp, grind =]
lemma caseStudyMILPFromNode_inl_three : caseStudyMILPFromNode (Sum.inl 3) = Sum.inl 2 := rfl
@[simp, grind =]
lemma caseStudyMILPFromNode_inr (j : Fin 2) : caseStudyMILPFromNode (Sum.inr j) = Sum.inl 0 := rfl

/-- Downstream endpoint map `Fin 4 ⊕ Fin 2 → Fin 4 ⊕ (Fin 1 ⊕ Fin 1)` of the Section 3 one-tank
network. -/
@[expose]
def caseStudyMILPToNode : Fin 4 ⊕ Fin 2 → Fin 4 ⊕ (Fin 1 ⊕ Fin 1)
  | Sum.inl 0 => Sum.inl 0
  | Sum.inl 1 => Sum.inl 2
  | Sum.inl 2 => Sum.inr (Sum.inr 0)
  | Sum.inl 3 => Sum.inl 3
  | Sum.inr _ => Sum.inl 1

@[simp, grind =]
lemma caseStudyMILPToNode_inl_zero : caseStudyMILPToNode (Sum.inl 0) = Sum.inl 0 := rfl
@[simp, grind =]
lemma caseStudyMILPToNode_inl_one : caseStudyMILPToNode (Sum.inl 1) = Sum.inl 2 := rfl
@[simp, grind =]
lemma caseStudyMILPToNode_inl_two :
    caseStudyMILPToNode (Sum.inl 2) = Sum.inr (Sum.inr 0) := rfl
@[simp, grind =]
lemma caseStudyMILPToNode_inl_three : caseStudyMILPToNode (Sum.inl 3) = Sum.inl 3 := rfl
@[simp, grind =]
lemma caseStudyMILPToNode_inr (j : Fin 2) : caseStudyMILPToNode (Sum.inr j) = Sum.inl 1 := rfl

/-- Complete coupled `WaterNetworkMILPConfig` instantiation for the Section 3 one-reservoir,
one-tank, two-parallel-VSP, four-pipe benchmark network. -/
@[expose]
noncomputable def caseStudyMILPConfig {K : ℕ} (hK : 0 < K) (design : CaseStudyDesign)
    (hRes : ℝ) (rPipe : Fin 4 → ℝ) (bpPipe : Fin 4 → PipeBreakpoints) (vspGeom : VSPGeometry)
    (uPump uPower a3 a2 a1 a0 q0 s0 : ℝ) (hTankMin hTankMax : Fin K → ℝ) (deltaTank : ℝ)
    (demand tariff : Fin K → ℝ) (dt : ℝ) :
    WaterNetworkMILPConfig K (Fin 4) (Fin 1) (Fin 1) (Fin 4) (Fin 2) where
  hK := hK
  fromNode := caseStudyMILPFromNode
  toNode := caseStudyMILPToNode
  hRes := fun _ _ ↦ hRes
  rPipe := rPipe
  bpPipe := bpPipe
  vspGeom := fun _ ↦ vspGeom
  uPump := fun _ ↦ uPump
  uPower := fun _ ↦ uPower
  a3 := fun _ ↦ a3
  a2 := fun _ ↦ a2
  a1 := fun _ ↦ a1
  a0 := fun _ ↦ a0
  q0 := fun _ ↦ q0
  s0 := fun _ ↦ s0
  aTank := fun _ ↦ design.tankArea
  hTankInit := fun _ ↦ design.initHead
  hTankMin := fun k _ ↦ hTankMin k
  hTankMax := fun k _ ↦ hTankMax k
  deltaTank := fun _ ↦ deltaTank
  demand := fun k ↦ caseStudyDemand (demand k)
  tariff := tariff
  dt := dt

section ConfigAPI

variable {K : ℕ} {hK : 0 < K} {design : CaseStudyDesign} {hRes : ℝ} {rPipe : Fin 4 → ℝ}
  {bpPipe : Fin 4 → PipeBreakpoints} {vspGeom : VSPGeometry}
  {uPump uPower a3 a2 a1 a0 q0 s0 : ℝ} {hTankMin hTankMax : Fin K → ℝ}
  {deltaTank : ℝ} {demand tariff : Fin K → ℝ} {dt : ℝ}

@[simp, grind =] lemma caseStudyMILPConfig_fromNode :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).fromNode = caseStudyMILPFromNode := rfl
@[simp, grind =] lemma caseStudyMILPConfig_toNode :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).toNode = caseStudyMILPToNode := rfl
@[simp, grind =] lemma caseStudyMILPConfig_hRes :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).hRes = fun _ _ ↦ hRes := rfl
@[simp, grind =] lemma caseStudyMILPConfig_rPipe :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).rPipe = rPipe := rfl
@[simp, grind =] lemma caseStudyMILPConfig_bpPipe :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).bpPipe = bpPipe := rfl
@[simp, grind =] lemma caseStudyMILPConfig_vspGeom :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).vspGeom = fun _ ↦ vspGeom := rfl
@[simp, grind =] lemma caseStudyMILPConfig_uPump :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).uPump = fun _ ↦ uPump := rfl
@[simp, grind =] lemma caseStudyMILPConfig_uPower :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).uPower = fun _ ↦ uPower := rfl
@[simp, grind =] lemma caseStudyMILPConfig_a3 :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).a3 = fun _ ↦ a3 := rfl
@[simp, grind =] lemma caseStudyMILPConfig_a2 :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).a2 = fun _ ↦ a2 := rfl
@[simp, grind =] lemma caseStudyMILPConfig_a1 :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).a1 = fun _ ↦ a1 := rfl
@[simp, grind =] lemma caseStudyMILPConfig_a0 :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).a0 = fun _ ↦ a0 := rfl
@[simp, grind =] lemma caseStudyMILPConfig_q0 :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).q0 = fun _ ↦ q0 := rfl
@[simp, grind =] lemma caseStudyMILPConfig_s0 :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).s0 = fun _ ↦ s0 := rfl
@[simp, grind =] lemma caseStudyMILPConfig_aTank :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).aTank = fun _ ↦ design.tankArea := rfl
@[simp, grind =] lemma caseStudyMILPConfig_hTankInit :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).hTankInit = fun _ ↦ design.initHead := rfl
@[simp, grind =] lemma caseStudyMILPConfig_hTankMin :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).hTankMin = fun k _ ↦ hTankMin k := rfl
@[simp, grind =] lemma caseStudyMILPConfig_hTankMax :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).hTankMax = fun k _ ↦ hTankMax k := rfl
@[simp, grind =] lemma caseStudyMILPConfig_deltaTank :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).deltaTank = fun _ ↦ deltaTank := rfl
@[simp, grind =] lemma caseStudyMILPConfig_demand :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).demand =
      fun k ↦ caseStudyDemand (demand k) := rfl
@[simp, grind =] lemma caseStudyMILPConfig_tariff :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).tariff = tariff := rfl
@[simp, grind =] lemma caseStudyMILPConfig_dt :
    (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).dt = dt := rfl

end ConfigAPI

lemma connIncidence_caseStudyMILP :
    connIncidence caseStudyMILPFromNode caseStudyMILPToNode = caseStudyConnIncidence := by
  ext v e
  rcases e with p | j
  · fin_cases p <;> fin_cases v <;>
      simp [connIncidence_apply, caseStudyConnIncidence_apply,
        ElectricalNetwork.directedIncidenceMatrix_apply, caseStudyMILPFromNode,
        caseStudyMILPToNode]
  · fin_cases j <;> fin_cases v <;>
      simp [connIncidence_apply, caseStudyConnIncidence_apply,
        ElectricalNetwork.directedIncidenceMatrix_apply, caseStudyMILPFromNode,
        caseStudyMILPToNode]

lemma fixedIncidence_caseStudyMILP_tank_mulVec (qPipe : Fin 4 → ℝ) (qPump : Fin 2 → ℝ) :
    (fixedIncidence caseStudyMILPFromNode caseStudyMILPToNode *ᵥ Sum.elim qPipe qPump)
      (Sum.inr 0) = qPipe 2 := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_two,
    fixedIncidence_apply, ElectricalNetwork.directedIncidenceMatrix_apply,
    caseStudyMILPFromNode, caseStudyMILPToNode, Sum.elim_inl, Sum.elim_inr,
    Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  norm_num

/-- Exact post-initial cumulative pumped flow identity for any MILP-feasible state of
`caseStudyMILPConfig` (`0 < K`, `design.tankArea ≠ 0`). -/
theorem sum_pumpedFlow_postInit_eq_of_isFeasible {K : ℕ} {hK : 0 < K}
    {design : CaseStudyDesign} {hRes : ℝ} {rPipe : Fin 4 → ℝ} {bpPipe : Fin 4 → PipeBreakpoints}
    {vspGeom : VSPGeometry} {uPump uPower a3 a2 a1 a0 q0 s0 : ℝ}
    {hTankMin hTankMax : Fin K → ℝ} {deltaTank : ℝ} {demand tariff : Fin K → ℝ} {dt : ℝ}
    {st : WaterNetworkMILPState K (Fin 4) (Fin 1) (Fin 4) (Fin 2)}
    (haTank : design.tankArea ≠ 0)
    (hst : (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
      hTankMin hTankMax deltaTank demand tariff dt).IsFeasible st) :
    (∑ k ∈ Finset.univ.filter (fun m : Fin K ↦ 0 < m.val), (st.qPump k 0 + st.qPump k 1)) =
      (∑ k ∈ Finset.univ.filter (fun m : Fin K ↦ 0 < m.val), demand k) +
        (st.hTank ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ 0 - st.hTank ⟨0, hK⟩ 0) *
          design.tankArea := by
  have hmb : IsNodalMassBalance caseStudyConnIncidence
      (fun k ↦ caseStudyFlow (st.qPipe k) (st.qPump k))
      (fun k ↦ caseStudyDemand (demand k)) := by
    simpa only [caseStudyMILPConfig, connIncidence_caseStudyMILP, caseStudyFlow_def] using hst.1
  have hmb' := (isNodalMassBalance_caseStudy_iff st.qPipe st.qPump demand).mp hmb
  have hdyn : IsTankDynamics hK design.tankArea design.initHead
      (fun k ↦ st.hTank k 0) (fun k ↦ st.qPipe k 2) := by
    simpa only [caseStudyMILPConfig, fixedIncidence_caseStudyMILP_tank_mulVec] using hst.2.1 0
  have hlast := hdyn.last_sub_first
  have hsum_q2 :
      ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ 0 < m.val), st.qPipe m 2 =
        (st.hTank ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ 0 - st.hTank ⟨0, hK⟩ 0) *
          design.tankArea := by
    rw [hlast]
    field_simp [haTank]
  rw [← hsum_q2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨_, e1, e2, e3⟩ := hmb' k
  linarith

/-- Full coupled MILP feasible set for a Section 3 network configuration together with the minimum
required terminal tank level gain `levelDiff ≤ hTank (K - 1) 0 - hTank 0 0`. -/
@[expose]
def caseStudyMILPFeasibleWithMinLevel {K : ℕ}
    (cfg : WaterNetworkMILPConfig K (Fin 4) (Fin 1) (Fin 1) (Fin 4) (Fin 2))
    (levelDiff : ℝ) :
    Set (WaterNetworkMILPState K (Fin 4) (Fin 1) (Fin 4) (Fin 2)) :=
  {st | cfg.IsFeasible st ∧
    levelDiff ≤ st.hTank ⟨K - 1, Nat.sub_lt cfg.hK Nat.one_pos⟩ 0 - st.hTank ⟨0, cfg.hK⟩ 0}

private noncomputable def cfgWithMinLevel {K : ℕ}
    (cfg : WaterNetworkMILPConfig K (Fin 4) (Fin 1) (Fin 1) (Fin 4) (Fin 2))
    (levelDiff : ℝ) :
    WaterNetworkMILPConfig K (Fin 4) (Fin 1) (Fin 1) (Fin 4) (Fin 2) where
  hK := cfg.hK
  fromNode := cfg.fromNode
  toNode := cfg.toNode
  hRes := cfg.hRes
  rPipe := cfg.rPipe
  bpPipe := cfg.bpPipe
  vspGeom := cfg.vspGeom
  uPump := cfg.uPump
  uPower := cfg.uPower
  a3 := cfg.a3
  a2 := cfg.a2
  a1 := cfg.a1
  a0 := cfg.a0
  q0 := cfg.q0
  s0 := cfg.s0
  aTank := cfg.aTank
  hTankInit := cfg.hTankInit
  hTankMin := fun k v ↦
    if k = ⟨K - 1, Nat.sub_lt cfg.hK Nat.one_pos⟩ then
      max (cfg.hTankMin k v) (cfg.hTankInit v + levelDiff)
    else cfg.hTankMin k v
  hTankMax := cfg.hTankMax
  deltaTank := cfg.deltaTank
  demand := cfg.demand
  tariff := cfg.tariff
  dt := cfg.dt

private lemma cfgWithMinLevel_isFeasible_iff {K : ℕ}
    (cfg : WaterNetworkMILPConfig K (Fin 4) (Fin 1) (Fin 1) (Fin 4) (Fin 2))
    (levelDiff : ℝ) (st : WaterNetworkMILPState K (Fin 4) (Fin 1) (Fin 4) (Fin 2)) :
    (cfgWithMinLevel cfg levelDiff).IsFeasible st ↔
      st ∈ caseStudyMILPFeasibleWithMinLevel cfg levelDiff := by
  let kLast : Fin K := ⟨K - 1, Nat.sub_lt cfg.hK Nat.one_pos⟩
  constructor
  · rintro ⟨hmb, hdyn, hpipe, hpump, hpow, hhb, hfin⟩
    have h0 : st.hTank ⟨0, cfg.hK⟩ 0 = cfg.hTankInit 0 :=
      ((isTankDynamics_iff cfg.hK _ _ _ _).mp (hdyn 0)).1
    have hhb' : IsTankHeadBounded cfg.hTankMin cfg.hTankMax st.hTank := by
      rw [isTankHeadBounded_iff] at hhb ⊢
      intro k v
      obtain ⟨hlo, hhi⟩ := hhb k v
      dsimp only [cfgWithMinLevel] at hlo hhi
      split_ifs at hlo
      · exact ⟨(le_max_left _ _).trans hlo, hhi⟩
      · exact ⟨hlo, hhi⟩
    have hlast_lo :
        max (cfg.hTankMin kLast 0) (cfg.hTankInit 0 + levelDiff) ≤ st.hTank kLast 0 := by
      simpa [cfgWithMinLevel, kLast] using (hhb kLast 0).1
    have hmin : levelDiff ≤ st.hTank kLast 0 - st.hTank ⟨0, cfg.hK⟩ 0 := by
      linarith [le_max_right (cfg.hTankMin kLast 0) (cfg.hTankInit 0 + levelDiff)]
    exact ⟨⟨hmb, hdyn, hpipe, hpump, hpow, hhb', hfin⟩, hmin⟩
  · rintro ⟨⟨hmb, hdyn, hpipe, hpump, hpow, hhb, hfin⟩, hmin⟩
    have h0 : st.hTank ⟨0, cfg.hK⟩ 0 = cfg.hTankInit 0 :=
      ((isTankDynamics_iff cfg.hK _ _ _ _).mp (hdyn 0)).1
    refine ⟨hmb, hdyn, hpipe, hpump, hpow, ?_, hfin⟩
    rw [isTankHeadBounded_iff] at hhb ⊢
    intro k v
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    obtain ⟨hlo, hhi⟩ := hhb k 0
    dsimp only [cfgWithMinLevel]
    split_ifs with hk
    · subst hk
      exact ⟨max_le hlo (by linarith), hhi⟩
    · exact ⟨hlo, hhi⟩

/-- **Global minimum attainment on the full coupled Section 3 case-study MILP.** Whenever
`caseStudyMILPFeasibleWithMinLevel cfg levelDiff` is nonempty, `cfg.objective` attains its global
minimum on it. -/
theorem exists_isMinOn_caseStudyMILPFeasibleWithMinLevel {K : ℕ}
    (cfg : WaterNetworkMILPConfig K (Fin 4) (Fin 1) (Fin 1) (Fin 4) (Fin 2))
    (levelDiff : ℝ)
    (hne : (caseStudyMILPFeasibleWithMinLevel cfg levelDiff).Nonempty) :
    ∃ st_star ∈ caseStudyMILPFeasibleWithMinLevel cfg levelDiff,
      IsMinOn cfg.objective (caseStudyMILPFeasibleWithMinLevel cfg levelDiff) st_star := by
  have hset : {st | (cfgWithMinLevel cfg levelDiff).IsFeasible st} =
      caseStudyMILPFeasibleWithMinLevel cfg levelDiff := by
    ext st; exact cfgWithMinLevel_isFeasible_iff cfg levelDiff st
  have hne' : {st | (cfgWithMinLevel cfg levelDiff).IsFeasible st}.Nonempty := by rwa [hset]
  obtain ⟨st_star, hmem, hmin⟩ := (cfgWithMinLevel cfg levelDiff).exists_isMinOn hne'
  rw [hset] at hmem hmin
  exact ⟨st_star, hmem, hmin⟩

end CaseStudyMILPConfig

/-! ### 2. Comparative-Statics Cost Monotonicity on the Full Coupled VSP MILP -/

section CoupledMonotonicity

lemma sInf_lt_of_isMinOn {α : Type*} {S₁ S₂ : Set α} {f₁ f₂ : α → ℝ}
    {x₁ x₂ : α} (hx₁ : x₁ ∈ S₁) (hmin₁ : IsMinOn f₁ S₁ x₁)
    (hx₂ : x₂ ∈ S₂) (hmin₂ : IsMinOn f₂ S₂ x₂) (hlt : f₁ x₁ < f₂ x₂) :
    sInf (f₁ '' S₁) < sInf (f₂ '' S₂) := by
  have hs₁ : sInf (f₁ '' S₁) = f₁ x₁ :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨f₁ x₁, x₁, hx₁, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hmin₁ hx) (fun w hw ↦ ⟨f₁ x₁, ⟨x₁, hx₁, rfl⟩, hw⟩)
  have hs₂ : sInf (f₂ '' S₂) = f₂ x₂ :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨f₂ x₂, x₂, hx₂, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hmin₂ hx) (fun w hw ↦ ⟨f₂ x₂, ⟨x₂, hx₂, rfl⟩, hw⟩)
  linarith

/-- **Unconditional weak cost monotonicity in final tank level difference on the full coupled VSP
MILP (Section 3, line 802).** Increasing the required minimum terminal level gain `Δx₁ ≤ Δx₂`
shrinks the coupled MILP feasible set and therefore cannot reduce the global minimum pumping
cost. -/
theorem sInf_caseStudyMILP_cost_le_of_levelDiff_le {K : ℕ}
    (cfg : WaterNetworkMILPConfig K (Fin 4) (Fin 1) (Fin 1) (Fin 4) (Fin 2))
    {Δx₁ Δx₂ : ℝ} (hΔx : Δx₁ ≤ Δx₂)
    (hne₂ : (caseStudyMILPFeasibleWithMinLevel cfg Δx₂).Nonempty) :
    sInf (cfg.objective '' caseStudyMILPFeasibleWithMinLevel cfg Δx₁) ≤
      sInf (cfg.objective '' caseStudyMILPFeasibleWithMinLevel cfg Δx₂) := by
  have hsub : caseStudyMILPFeasibleWithMinLevel cfg Δx₂ ⊆
      caseStudyMILPFeasibleWithMinLevel cfg Δx₁ :=
    fun _ ⟨hf, hmin⟩ ↦ ⟨hf, hΔx.trans hmin⟩
  obtain ⟨st₁, hst₁, hmin₁⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel cfg Δx₁ (hne₂.mono hsub)
  obtain ⟨st₂, hst₂, hmin₂⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel cfg Δx₂ hne₂
  have hs₁ : sInf (cfg.objective '' caseStudyMILPFeasibleWithMinLevel cfg Δx₁) =
      cfg.objective st₁ :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨cfg.objective st₁, st₁, hst₁, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hmin₁ hx)
      (fun w hw ↦ ⟨cfg.objective st₁, ⟨st₁, hst₁, rfl⟩, hw⟩)
  have hs₂ : sInf (cfg.objective '' caseStudyMILPFeasibleWithMinLevel cfg Δx₂) =
      cfg.objective st₂ :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨cfg.objective st₂, st₂, hst₂, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hmin₂ hx)
      (fun w hw ↦ ⟨cfg.objective st₂, ⟨st₂, hst₂, rfl⟩, hw⟩)
  rw [hs₁, hs₂]
  exact hmin₁ (hsub hst₂)

/-- **Strict cost monotonicity in tank elevation on the full coupled VSP MILP (Section 3, line
803).** Comparing two full coupled Section 3 MILPs at tank base elevations `z₁ < z₂` (same water
level `initLevel`, relative tank level bounds `[xMin, xMax]`, reservoir head `hRes`, demand, and
tariffs), whenever an optimal schedule `st₂` at `z₂` has an active pump at some positive-tariff step
and shifting tank/downstream heads by `-(z₂ - z₁)` keeps inactive pumps within `|dh| ≤ uPump` and
active pumps inside their VSP facets and `[0, uPower]`, the global minimum MILP cost at `z₁` is
strictly smaller than at `z₂`. -/
theorem sInf_caseStudyMILP_cost_lt_of_elevation_lt {K : ℕ} {hK : 0 < K}
    {design : CaseStudyDesign} {z₁ z₂ hRes : ℝ} {rPipe : Fin 4 → ℝ}
    {bpPipe : Fin 4 → PipeBreakpoints} {vspGeom : VSPGeometry}
    {uPump uPower a3 a2 a1 a0 q0 s0 : ℝ} {xMin xMax : Fin K → ℝ}
    {deltaTank levelDiff : ℝ} {demand tariff : Fin K → ℝ} {dt : ℝ}
    (hz : z₁ < z₂) (hdt : 0 < dt) (htariff : ∀ k : Fin K, 0 < tariff k)
    (hms : 0 < linPumpPowerSpeedCoeff a2 a1 a0 q0 s0)
    (hg : vspGeom.IsWellFormed)
    (hne₂ : (caseStudyMILPFeasibleWithMinLevel
      (caseStudyMILPConfig hK { design with tankElevation := z₂ } hRes rPipe bpPipe vspGeom uPump
        uPower a3 a2 a1 a0 q0 s0 (fun k ↦ z₂ + xMin k) (fun k ↦ z₂ + xMax k) deltaTank
        demand tariff dt) levelDiff).Nonempty)
    (hslack : ∀ st₂,
      st₂ ∈ caseStudyMILPFeasibleWithMinLevel
        (caseStudyMILPConfig hK { design with tankElevation := z₂ } hRes rPipe bpPipe vspGeom uPump
          uPower a3 a2 a1 a0 q0 s0 (fun k ↦ z₂ + xMin k) (fun k ↦ z₂ + xMax k) deltaTank
          demand tariff dt) levelDiff →
      IsMinOn
        (caseStudyMILPConfig hK { design with tankElevation := z₂ } hRes rPipe bpPipe vspGeom uPump
          uPower a3 a2 a1 a0 q0 s0 (fun k ↦ z₂ + xMin k) (fun k ↦ z₂ + xMax k) deltaTank
          demand tariff dt).objective
        (caseStudyMILPFeasibleWithMinLevel
          (caseStudyMILPConfig hK { design with tankElevation := z₂ } hRes rPipe bpPipe vspGeom
            uPump uPower a3 a2 a1 a0 q0 s0 (fun k ↦ z₂ + xMin k) (fun k ↦ z₂ + xMax k)
            deltaTank demand tariff dt) levelDiff) st₂ →
      (∃ k₀ : Fin K, ∃ j₀ : Fin 2, st₂.nPump k₀ j₀ = 1) ∧
      (∀ k j, st₂.nPump k j = 0 →
        |(st₂.hConn k 1 - (z₂ - z₁)) - st₂.hConn k 0| ≤ uPump) ∧
      (∀ k j i, st₂.aaPump k j i = 1 →
        0 < vspPlaneSpeedCoeff vspGeom i ∧
        ![st₂.qPump k j, st₂.sPump k j - (z₂ - z₁) / vspPlaneSpeedCoeff vspGeom i] ∈
          convexHull ℝ {vspNomProj vspGeom, vspBoundaryProj vspGeom i,
            vspBoundaryProj vspGeom (nextSeg i)} ∧
        0 ≤ st₂.pPump k j - linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 *
          ((z₂ - z₁) / vspPlaneSpeedCoeff vspGeom i))) :
    let cfg₁ := caseStudyMILPConfig hK { design with tankElevation := z₁ } hRes rPipe bpPipe vspGeom
      uPump uPower a3 a2 a1 a0 q0 s0 (fun k ↦ z₁ + xMin k) (fun k ↦ z₁ + xMax k) deltaTank
      demand tariff dt
    let cfg₂ := caseStudyMILPConfig hK { design with tankElevation := z₂ } hRes rPipe bpPipe vspGeom
      uPump uPower a3 a2 a1 a0 q0 s0 (fun k ↦ z₂ + xMin k) (fun k ↦ z₂ + xMax k) deltaTank
      demand tariff dt
    sInf (cfg₁.objective '' caseStudyMILPFeasibleWithMinLevel cfg₁ levelDiff) <
      sInf (cfg₂.objective '' caseStudyMILPFeasibleWithMinLevel cfg₂ levelDiff) := by
  intro cfg₁ cfg₂
  let Δz : ℝ := z₂ - z₁
  have hΔz : 0 < Δz := sub_pos.mpr hz
  obtain ⟨st₂, hst₂_mem, hmin₂⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel cfg₂ levelDiff hne₂
  obtain ⟨⟨k₀, j₀, hact₀⟩, hoff_u, hfacet⟩ := hslack st₂ hst₂_mem hmin₂
  have hst₂_mem' := hst₂_mem
  obtain ⟨⟨hmb₂, hdyn₂, hpipe₂, hpump₂, hpow₂, hhb₂, hfin₂⟩, hminLvl₂⟩ := hst₂_mem
  let sPump₁ : Fin K → Fin 2 → ℝ := fun k j ↦
    ∑ i : Fin 4,
      if st₂.aaPump k j i = 1 then st₂.ssPump k j i - Δz / vspPlaneSpeedCoeff vspGeom i else 0
  let pPump₁ : Fin K → Fin 2 → ℝ := fun k j ↦
    st₂.pPump k j - linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * (st₂.sPump k j - sPump₁ k j)
  let st₁ : WaterNetworkMILPState K (Fin 4) (Fin 1) (Fin 4) (Fin 2) :=
    { qPipe := st₂.qPipe
      qPump := st₂.qPump
      hConn := fun k v ↦ if v = 0 then st₂.hConn k 0 else st₂.hConn k v - Δz
      hTank := fun k v ↦ st₂.hTank k v - Δz
      pPump := pPump₁
      nPump := st₂.nPump
      sPump := sPump₁
      wwPipe := st₂.wwPipe
      bbPipe := st₂.bbPipe
      aaPump := st₂.aaPump
      ssPump := fun k j i ↦
        if st₂.aaPump k j i = 1 then st₂.ssPump k j i - Δz / vspPlaneSpeedCoeff vspGeom i else 0
      qqPump := st₂.qqPump }
  have hpump_eq : ∀ k j,
      (st₂.nPump k j = 0 → sPump₁ k j = 0 ∧ pPump₁ k j = 0 ∧
        ∀ i : Fin 4, st₁.ssPump k j i = 0) ∧
      (st₂.nPump k j = 1 →
        ∃ i₀ : Fin 4, st₂.aaPump k j i₀ = 1 ∧ (∀ i ≠ i₀, st₂.aaPump k j i = 0) ∧
          st₁.sPump k j = st₂.sPump k j - Δz / vspPlaneSpeedCoeff vspGeom i₀ ∧
          st₁.ssPump k j i₀ = st₂.sPump k j - Δz / vspPlaneSpeedCoeff vspGeom i₀ ∧
          (∀ i ≠ i₀, st₁.ssPump k j i = 0) ∧
          st₁.pPump k j = st₂.pPump k j -
            linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * (Δz / vspPlaneSpeedCoeff vspGeom i₀)) := by
    intro k j
    have hstep₂ := hpump₂ k j
    rw [isLinearizedVSPStep_iff] at hstep₂
    have hMC := (isVSPSegmentBox_iff_isMultipleChoiceBox _ _ _ _ _ _ _).mp hstep₂.1
    constructor
    · intro hn0
      have hzero : ∀ i : Fin 4, st₂.aaPump k j i = 0 := fun i ↦ by
        have hsum : (∑ i : Fin 4, st₂.aaPump k j i) = 0 := by
          have := hstep₂.1.2.2.2.2.1; linarith
        have hnn : ∀ i : Fin 4, 0 ≤ st₂.aaPump k j i := fun i ↦ (hstep₂.1.2.1 i).nonneg
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnn i)).mp hsum i (Finset.mem_univ i)
      have hs0 : sPump₁ k j = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hzero i]
      have hs₂0 : st₂.sPump k j = 0 := by
        have hMC0 : Optimization.IsMultipleChoiceBox 0
            (fun _ ↦ ![0, (cfg₂.vspGeom j).sMin])
            (fun _ ↦ ![(cfg₂.vspGeom j).qMax, (cfg₂.vspGeom j).sMax])
            (st₂.aaPump k j) (fun i ↦ ![st₂.qqPump k j i, st₂.ssPump k j i])
            ![st₂.qPump k j, st₂.sPump k j] := by simpa [hn0] using hMC
        have hqs := (hMC0.eq_zero_of_gate_zero (fun _ ↦ 0) (fun _ ↦ 0)).2.2.1
        simpa using congr_fun hqs 1
      have hp0 : st₂.pPump k j = 0 := by
        have hp := hpow₂ k j
        rw [hn0, isPumpPowerBigU_iff] at hp
        linarith [hp.2.2.2.1, hp.2.2.2.2]
      refine ⟨hs0, by simp [pPump₁, hs0, hs₂0, hp0], fun i ↦ by simp [st₁, hzero i]⟩
    · intro hn1
      have hMC1 : Optimization.IsMultipleChoiceBox 1
          (fun _ ↦ ![0, (cfg₂.vspGeom j).sMin])
          (fun _ ↦ ![(cfg₂.vspGeom j).qMax, (cfg₂.vspGeom j).sMax]) (st₂.aaPump k j)
          (fun i ↦ ![st₂.qqPump k j i, st₂.ssPump k j i])
          ![st₂.qPump k j, st₂.sPump k j] := by simpa [hn1] using hMC
      obtain ⟨i₀, ⟨hi₀, _, hoth_pair, _⟩, _⟩ := hMC1.existsUnique_active_of_gate_one
      have hoth : ∀ i ≠ i₀, st₂.aaPump k j i = 0 := fun i hi ↦ (hoth_pair i hi).1
      have hss_oth : ∀ i ≠ i₀, st₂.ssPump k j i = 0 := fun i hi ↦ by
        have hb := hstep₂.1.2.2.2.2.2.1 i
        rw [hoth i hi, zero_mul] at hb
        linarith [hb.1, hb.2]
      have hss_i0 : st₂.ssPump k j i₀ = st₂.sPump k j := by
        have hsum := hstep₂.1.2.2.1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum
        have hzero_rest : ∑ x ∈ Finset.univ.erase i₀, st₂.ssPump k j x = 0 :=
          Finset.sum_eq_zero fun i hi ↦ hss_oth i (Finset.ne_of_mem_erase hi)
        linarith
      have hs1_eq : sPump₁ k j = st₂.sPump k j - Δz / vspPlaneSpeedCoeff vspGeom i₀ := by
        dsimp only [sPump₁]
        rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [hoth i hne])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        simp only [hi₀, ↓reduceIte, hss_i0]
      refine ⟨i₀, hi₀, hoth, hs1_eq, by simp [st₁, hi₀, hss_i0],
        fun i hi ↦ by simp [st₁, hoth i hi], ?_⟩
      dsimp only [st₁, pPump₁]
      rw [hs1_eq]
      ring
  have hst₁_mem : st₁ ∈ caseStudyMILPFeasibleWithMinLevel cfg₁ levelDiff := by
    refine ⟨⟨hmb₂, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro v
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      have hdyn := hdyn₂ 0
      rw [isTankDynamics_iff] at hdyn ⊢
      refine ⟨?_, fun k hk ↦ ?_⟩
      · have h0 := hdyn.1
        simp only [cfg₁, cfg₂, caseStudyMILPConfig, CaseStudyDesign.initHead_apply, st₁] at h0 ⊢
        linarith
      · have hk := hdyn.2 k hk
        simp only [cfg₁, cfg₂, caseStudyMILPConfig, CaseStudyDesign.tankArea_apply, st₁] at hk ⊢
        linarith
    · intro k e
      have hp := hpipe₂ k e
      rw [isLinearizedPipeStep_iff] at hp ⊢
      refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_⟩
      have hlin := hp.2.2.2.2
      fin_cases e
      · simpa [cfg₁, cfg₂, caseStudyMILPConfig, caseStudyMILPFromNode, caseStudyMILPToNode,
          st₁] using hlin
      · simp only [cfg₁, cfg₂, caseStudyMILPConfig, caseStudyMILPFromNode, caseStudyMILPToNode,
          st₁, nodeHead_inl, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hlin ⊢
        linarith
      · simp only [cfg₁, cfg₂, caseStudyMILPConfig, caseStudyMILPFromNode, caseStudyMILPToNode,
          st₁, nodeHead_inl, nodeHead_inr, Sum.elim_inr, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          at hlin ⊢
        linarith
      · simp only [cfg₁, cfg₂, caseStudyMILPConfig, caseStudyMILPFromNode, caseStudyMILPToNode,
          st₁, nodeHead_inl, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hlin ⊢
        linarith
    · intro k j
      have hstep₂ := hpump₂ k j
      have hbin : st₂.nPump k j = 0 ∨ st₂.nPump k j = 1 :=
        (Optimization.isBinary_iff (st₂.nPump k j)).mp hstep₂.1.1
      rcases hbin with hn0 | hn1
      · obtain ⟨hs0, _, hss0⟩ := (hpump_eq k j).1 hn0
        rw [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff,
          isHomogenizedVSPDomain_iff]
        have hq0 : st₂.qPump k j = 0 := by
          have h := (exists_isLinearizedVSPStep_iff hg uPump (st₂.nPump k j) (st₂.sPump k j)
            (st₂.qPump k j) _).mp ⟨st₂.aaPump k j, st₂.ssPump k j, st₂.qqPump k j, hpump₂ k j⟩
          rcases h with ⟨_, _, hq, _⟩ | ⟨h1, _⟩
          · exact hq
          · linarith
        have haa0 : ∀ i : Fin 4, st₂.aaPump k j i = 0 := fun i ↦ by
          have hsum := (hpump₂ k j).1.2.2.2.2.1
          have hnn : ∀ i, 0 ≤ st₂.aaPump k j i := fun i ↦ ((hpump₂ k j).1.2.1 i).nonneg
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnn i)).mp (by linarith) i
            (Finset.mem_univ i)
        have hqq0 : ∀ i : Fin 4, st₂.qqPump k j i = 0 := fun i ↦ by
          have hb := (hpump₂ k j).1.2.2.2.2.2.2 i
          rw [haa0 i, zero_mul] at hb; linarith [hb.1, hb.2]
        refine ⟨⟨(hpump₂ k j).1.1, (hpump₂ k j).1.2.1, ?_, ?_, (hpump₂ k j).1.2.2.2.2.1,
            fun i ↦ ?_, fun i ↦ ?_⟩, ?_, fun i r ↦ ?_⟩
        · simp [st₁, sPump₁]
        · simpa [st₁, hq0] using (hpump₂ k j).1.2.2.2.1
        · simp [st₁, haa0 i]
        · exact (hpump₂ k j).1.2.2.2.2.2.2 i
        · have hbig : |(st₂.hConn k 1 - Δz) - st₂.hConn k 0| ≤ uPump := hoff_u k j hn0
          have hsum0 : (∑ i : Fin 4,
              (vspPlaneSpeedCoeff vspGeom i * st₁.ssPump k j i +
                vspPlaneFlowCoeff vspGeom i * st₁.qqPump k j i +
                vspPlaneInterceptCoeff vspGeom i * st₁.aaPump k j i)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by simp [st₁, hqq0 i, haa0 i]
          simp only [cfg₁, caseStudyMILPConfig, caseStudyMILPFromNode, caseStudyMILPToNode,
            nodeHead_inl, st₁, hn0, sub_zero, one_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [hsum0, sub_zero]
          simpa [one_mul, neg_mul] using abs_le.mp hbig
        · have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
          simp [st₁, hqq0 i, haa0 i, hv0]
      · obtain ⟨i₀, hi₀, hoth, hs1, hss_i0, hss_oth, _⟩ := (hpump_eq k j).2 hn1
        obtain ⟨hdd_pos, hmem_tri, _⟩ := hfacet k j i₀ hi₀
        have hbox_tri := vspTriDomain_subset_box hg i₀ hmem_tri
        have hstep₂' := (isLinearizedVSPStep_iff.mp (hpump₂ k j))
        have hhead₂ := (isVSPHeadBigM_iff.mp hstep₂'.2.1)
        have hss_other : ∀ i ≠ i₀, st₂.ssPump k j i = 0 := fun i hi ↦ by
          have hb := hstep₂'.1.2.2.2.2.2.1 i
          rw [hoth i hi, zero_mul] at hb; linarith [hb.1, hb.2]
        have hqq_other : ∀ i ≠ i₀, st₂.qqPump k j i = 0 := fun i hi ↦ by
          have hb := hstep₂'.1.2.2.2.2.2.2 i
          rw [hoth i hi, zero_mul] at hb; linarith [hb.1, hb.2]
        have hss_i : st₂.ssPump k j i₀ = st₂.sPump k j := by
          have := hstep₂'.1.2.2.1
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at this
          have hz : ∑ x ∈ Finset.univ.erase i₀, st₂.ssPump k j x = 0 :=
            Finset.sum_eq_zero fun x hx ↦ hss_other x (Finset.ne_of_mem_erase hx)
          linarith
        have hqq_i : st₂.qqPump k j i₀ = st₂.qPump k j := by
          have := hstep₂'.1.2.2.2.1
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at this
          have hz : ∑ x ∈ Finset.univ.erase i₀, st₂.qqPump k j x = 0 :=
            Finset.sum_eq_zero fun x hx ↦ hqq_other x (Finset.ne_of_mem_erase hx)
          linarith
        have hsum₂_eq : (∑ i : Fin 4,
            (vspPlaneSpeedCoeff vspGeom i * st₂.ssPump k j i +
              vspPlaneFlowCoeff vspGeom i * st₂.qqPump k j i +
              vspPlaneInterceptCoeff vspGeom i * st₂.aaPump k j i)) =
            vspPlaneSpeedCoeff vspGeom i₀ * st₂.sPump k j +
              vspPlaneFlowCoeff vspGeom i₀ * st₂.qPump k j +
              vspPlaneInterceptCoeff vspGeom i₀ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, hss_i, hqq_i,
            Finset.sum_eq_zero (fun i hi ↦ by
              have hne := Finset.ne_of_mem_erase hi
              simp [hoth i hne, hss_other i hne, hqq_other i hne]),
            add_zero, mul_one]
        have hdh₂ : st₂.hConn k 1 - st₂.hConn k 0 =
            vspPlaneSpeedCoeff vspGeom i₀ * st₂.sPump k j +
              vspPlaneFlowCoeff vspGeom i₀ * st₂.qPump k j +
              vspPlaneInterceptCoeff vspGeom i₀ := by
          simp only [cfg₂, caseStudyMILPConfig, caseStudyMILPFromNode, caseStudyMILPToNode,
            nodeHead_inl, hn1, sub_self, zero_mul, neg_zero] at hhead₂
          linarith [hhead₂.1, hhead₂.2, hsum₂_eq]
        rw [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff,
          isHomogenizedVSPDomain_iff]
        have hss₁_i : st₁.ssPump k j i₀ = st₁.sPump k j := by rw [hs1, hss_i0]
        refine ⟨⟨hstep₂'.1.1, hstep₂'.1.2.1, ?_, hstep₂'.1.2.2.2.1, hstep₂'.1.2.2.2.2.1,
            fun i ↦ ?_, hstep₂'.1.2.2.2.2.2.2⟩, ?_, fun i r ↦ ?_⟩
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hss₁_i,
            Finset.sum_eq_zero (fun i hi ↦ hss_oth i (Finset.ne_of_mem_erase hi)), add_zero,
            sub_self]
        · by_cases hi : i = i₀
          · subst i
            dsimp only [cfg₁]
            simp only [caseStudyMILPConfig_vspGeom]
            rw [hi₀, one_mul, hss_i0]
            exact ⟨hbox_tri.2.2.1, by simpa using hbox_tri.2.2.2⟩
          · rw [hoth i hi, zero_mul, hss_oth i hi]; simp
        · have hsum₁_eq : (∑ i : Fin 4,
              (vspPlaneSpeedCoeff vspGeom i * st₁.ssPump k j i +
                vspPlaneFlowCoeff vspGeom i * st₁.qqPump k j i +
                vspPlaneInterceptCoeff vspGeom i * st₁.aaPump k j i)) =
              vspPlaneSpeedCoeff vspGeom i₀ * st₁.sPump k j +
                vspPlaneFlowCoeff vspGeom i₀ * st₂.qPump k j +
                vspPlaneInterceptCoeff vspGeom i₀ := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
            have hzero : ∑ x ∈ Finset.univ.erase i₀,
                (vspPlaneSpeedCoeff vspGeom x * st₁.ssPump k j x +
                  vspPlaneFlowCoeff vspGeom x * st₁.qqPump k j x +
                  vspPlaneInterceptCoeff vspGeom x * st₁.aaPump k j x) = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by
                have hne := Finset.ne_of_mem_erase hx
                simp [st₁, hoth x hne, hqq_other x hne]
            rw [hzero, add_zero, hss₁_i]
            simp [st₁, hi₀, hqq_i]
          have hdh₁ : (st₁.hConn k 1 - st₁.hConn k 0) -
              ∑ i : Fin 4,
                (vspPlaneSpeedCoeff vspGeom i * st₁.ssPump k j i +
                  vspPlaneFlowCoeff vspGeom i * st₁.qqPump k j i +
                  vspPlaneInterceptCoeff vspGeom i * st₁.aaPump k j i) = 0 := by
            rw [hsum₁_eq]
            simp only [st₁, Fin.isValue, Fin.reduceEq, ↓reduceIte]
            rw [show sPump₁ k j = st₁.sPump k j from rfl, hs1,
              show st₂.hConn k 1 - Δz - st₂.hConn k 0 = (st₂.hConn k 1 - st₂.hConn k 0) - Δz
                by ring, hdh₂]
            field_simp [hdd_pos.ne']
            ring
          dsimp only [cfg₁]
          simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
            caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump,
            caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl]
          rw [show st₁.nPump k j = 1 from hn1, sub_self, zero_mul, neg_zero]
          refine ⟨by linarith [hdh₁], by linarith [hdh₁]⟩
        · by_cases hi : i = i₀
          · subst i
            have hpoly := (vspTriDomainMat_mulVec_add_offset_le_zero_iff hg i₀
              ![st₂.qPump k j, st₁.sPump k j]).mpr (by simpa [hs1] using hmem_tri) r
            dsimp only [cfg₁]
            rw [caseStudyMILPConfig_vspGeom,
              show st₁.qqPump k j i₀ = st₂.qPump k j from hqq_i, hss₁_i,
              show st₁.aaPump k j i₀ = 1 from hi₀, one_mul]
            exact hpoly
          · have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
            simp [st₁, hoth i hi, hqq_other i hi, hv0]
    · intro k j
      have hp₂ := hpow₂ k j
      rw [isPumpPowerBigU_iff] at hp₂ ⊢
      have hbin := hp₂.1
      rcases (Optimization.isBinary_iff (st₂.nPump k j)).mp hbin with hn0 | hn1
      · obtain ⟨hs0, hp0, _⟩ := (hpump_eq k j).1 hn0
        have hp₂0 : st₂.pPump k j = 0 := by
          have h := hp₂; rw [hn0] at h; linarith [h.2.2.2.1, h.2.2.2.2]
        have hs₂0 : st₂.sPump k j = 0 := by
          have h := (exists_isLinearizedVSPStep_iff hg uPump (st₂.nPump k j) (st₂.sPump k j)
            (st₂.qPump k j) _).mp ⟨st₂.aaPump k j, st₂.ssPump k j, st₂.qqPump k j, hpump₂ k j⟩
          rcases h with ⟨_, hs, _, _⟩ | ⟨h1, _⟩
          · exact hs
          · linarith
        dsimp only [cfg₁, cfg₂] at hp₂ ⊢
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0] at hp₂ ⊢
        rw [hs₂0, hp₂0] at hp₂
        simpa [st₁, hs0, hp0] using hp₂
      · obtain ⟨i₀, hi₀, _, hs1, _, _, hp1⟩ := (hpump_eq k j).2 hn1
        obtain ⟨hdd_pos, _, hp1_nonneg⟩ := hfacet k j i₀ hi₀
        have hlin_diff :
            (linPumpPowerFlowCoeff a3 a2 a1 q0 s0 * st₁.qPump k j +
              linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * st₁.sPump k j +
              linPumpPowerIntercept a3 a2 a1 a0 q0 s0 - st₁.pPump k j) =
            (linPumpPowerFlowCoeff a3 a2 a1 q0 s0 * st₂.qPump k j +
              linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * st₂.sPump k j +
              linPumpPowerIntercept a3 a2 a1 a0 q0 s0 - st₂.pPump k j) := by
          rw [show st₁.qPump k j = st₂.qPump k j from rfl, hs1, hp1]
          ring
        have hshift_nonneg : 0 ≤ linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 *
            (Δz / vspPlaneSpeedCoeff vspGeom i₀) :=
          mul_nonneg hms.le (div_nonneg hΔz.le hdd_pos.le)
        refine ⟨hbin, ?_, ?_, ?_, ?_⟩
        · dsimp only [cfg₁, cfg₂, caseStudyMILPConfig, st₁] at hp₂ hlin_diff ⊢
          linarith [hp₂.2.1]
        · dsimp only [cfg₁, cfg₂, caseStudyMILPConfig, st₁] at hp₂ hlin_diff ⊢
          linarith [hp₂.2.2.1]
        · exact hp1.symm ▸ hp1_nonneg
        · dsimp only [cfg₁, cfg₂, caseStudyMILPConfig] at hp₂ ⊢
          rw [hp1]; linarith [hp₂.2.2.2.2]
    · rw [isTankHeadBounded_iff] at hhb₂ ⊢
      intro k v
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      obtain ⟨hlo, hhi⟩ := hhb₂ k 0
      dsimp only [cfg₁, cfg₂, caseStudyMILPConfig, st₁] at hlo hhi ⊢
      exact ⟨by linarith, by linarith⟩
    · rw [isFinalTankLevelEnforced_iff] at hfin₂ ⊢
      intro v
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      have hf := hfin₂ 0
      dsimp only [cfg₁, cfg₂, caseStudyMILPConfig, st₁] at hf ⊢
      linarith
    · dsimp only [st₁]
      linarith
  have hobj_lt : cfg₁.objective st₁ < cfg₂.objective st₂ := by
    simp only [WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply,
      cfg₁, cfg₂, caseStudyMILPConfig]
    have hterm_le : ∀ k j, st₁.pPump k j * tariff k * dt ≤ st₂.pPump k j * tariff k * dt := by
      intro k j
      rcases (Optimization.isBinary_iff (st₂.nPump k j)).mp (hpump₂ k j).1.1 with hn0 | hn1
      · obtain ⟨_, hp0, _⟩ := (hpump_eq k j).1 hn0
        have hp₂0 : st₂.pPump k j = 0 := by
          have hp := hpow₂ k j; rw [hn0, isPumpPowerBigU_iff] at hp
          linarith [hp.2.2.2.1, hp.2.2.2.2]
        rw [show st₁.pPump k j = pPump₁ k j from rfl, hp0, hp₂0]
      · obtain ⟨i₀, hi₀, _, _, _, _, hp1⟩ := (hpump_eq k j).2 hn1
        obtain ⟨hdd_pos, _, _⟩ := hfacet k j i₀ hi₀
        have hp_le : st₁.pPump k j ≤ st₂.pPump k j := by
          rw [hp1]
          linarith [mul_nonneg hms.le (div_nonneg hΔz.le hdd_pos.le)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp_le (htariff k).le) hdt.le
    refine Finset.sum_lt_sum (fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le k j)
      ⟨k₀, Finset.mem_univ k₀, Finset.sum_lt_sum (fun j _ ↦ hterm_le k₀ j)
        ⟨j₀, Finset.mem_univ j₀, ?_⟩⟩
    obtain ⟨i₀, hi₀, _, _, _, _, hp1⟩ := (hpump_eq k₀ j₀).2 hact₀
    obtain ⟨hdd_pos, _, _⟩ := hfacet k₀ j₀ i₀ hi₀
    have hp_lt : st₁.pPump k₀ j₀ < st₂.pPump k₀ j₀ := by
      rw [hp1]
      linarith [mul_pos hms (div_pos hΔz hdd_pos)]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hp_lt (htariff k₀)) hdt
  obtain ⟨st₁_min, hst₁_min, hmin₁⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel cfg₁ levelDiff ⟨st₁, hst₁_mem⟩
  exact sInf_lt_of_isMinOn hst₁_min hmin₁ hst₂_mem' hmin₂
    (lt_of_le_of_lt (hmin₁ hst₁_mem) hobj_lt)

end CoupledMonotonicity

section NonVacuity

private noncomputable def nvDesign : CaseStudyDesign :=
  { tankElevation := 260, initLevel := 0, endLevel := 0, avgDemand := 1, tankDiameter := 4 }

private noncomputable def nvRPipe : Fin 4 → ℝ := ![1 / 1000, 1 / 1000, 1 / 500, 1 / 500]
private def nvBpPipe : Fin 4 → PipeBreakpoints := fun _ ↦ { q1 := 5, q2 := 10 }
private def nvTariff : Fin 2 → ℝ := ![1, 1]

private lemma nvArea_pos : 0 < nvDesign.tankArea := by
  simp only [nvDesign, CaseStudyDesign.tankArea_apply, cylindricalTankArea_def]
  positivity

private lemma nvMem_tri0 {q s : ℝ} (hq0 : 0 ≤ q) (_hq5 : q ≤ 5)
    (hs1 : 1 / 2 + q / 10 ≤ s) (hs2 : s ≤ 6 / 5 - q / 25) :
    ![q, s] ∈ convexHull ℝ
      {vspNomProj ulanickiVSPBenchmark, vspBoundaryProj ulanickiVSPBenchmark 0,
        vspBoundaryProj ulanickiVSPBenchmark (nextSeg 0)} := by
  obtain ⟨hv_nom, hv0_pt, hv1_pt, _, _⟩ := ulanickiVSPBenchmark_vertices
  rw [nextSeg_zero, hv_nom, hv0_pt, hv1_pt]
  let w₀ : ℝ := q / 5
  let w₁ : ℝ := (10 / 7) * (6 / 5 - q / 25 - s)
  let w₂ : ℝ := (10 / 7) * (s - 1 / 2 - q / 10)
  refine mem_convexHull_of_exists_fintype ![w₀, w₁, w₂] ![![5, 1], ![0, 1 / 2], ![0, 6 / 5]]
    (fun r ↦ by fin_cases r <;> dsimp [w₀, w₁, w₂] <;> linarith)
    (by rw [Fin.sum_univ_three]; dsimp [w₀, w₁, w₂]; ring)
    (fun r ↦ by fin_cases r <;> simp) ?_
  rw [Fin.sum_univ_three]
  ext c; fin_cases c
  · dsimp; simp [w₀, w₁, w₂]
  · dsimp; simp [w₀, w₁, w₂]; ring

private lemma nvLinear_ge_of_mem_convexHull_three {v₀ v₁ v₂ x : Fin 2 → ℝ} {a b c : ℝ}
    (hx : x ∈ convexHull ℝ {v₀, v₁, v₂})
    (h0 : c ≤ a * v₀ 0 + b * v₀ 1)
    (h1 : c ≤ a * v₁ 0 + b * v₁ 1)
    (h2 : c ≤ a * v₂ 0 + b * v₂ 1) :
    c ≤ a * x 0 + b * x 1 := by
  have hconv : Convex ℝ {y : Fin 2 → ℝ | c ≤ a * y 0 + b * y 1} := by
    intro y hy z hz u v hu hv huv
    change c ≤ a * (u • y + v • z) 0 + b * (u • y + v • z) 1
    have hy' : u * c ≤ u * (a * y 0 + b * y 1) := mul_le_mul_of_nonneg_left hy hu
    have hz' : v * c ≤ v * (a * z 0 + b * z 1) := mul_le_mul_of_nonneg_left hz hv
    have hcu : c = u * c + v * c := by
      calc c = (u + v) * c := by rw [huv, one_mul]
        _ = u * c + v * c := by ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  exact convexHull_min (by rintro y (rfl | rfl | rfl) <;> assumption) hconv hx

private lemma nvFacet_idx_eq_zero {s q : ℝ} {i : Fin 4} (_hq0 : 0 ≤ q) (hq2 : q ≤ 2)
    (htri : ![q, s] ∈ convexHull ℝ
      {vspNomProj ulanickiVSPBenchmark, vspBoundaryProj ulanickiVSPBenchmark i,
        vspBoundaryProj ulanickiVSPBenchmark (nextSeg i)})
    (hdh : 10002 / 100 = vspPlaneSpeedCoeff ulanickiVSPBenchmark i * s +
      vspPlaneFlowCoeff ulanickiVSPBenchmark i * q +
      vspPlaneInterceptCoeff ulanickiVSPBenchmark i) :
    i = 0 := by
  obtain ⟨hv_nom, hv0, hv1, hv2, hv3⟩ := ulanickiVSPBenchmark_vertices
  obtain ⟨_, hcs, hcq, hcc⟩ := ulanickiVSPBenchmark_plane_coeffs
  rw [hcs i, hcq i, hcc i] at hdh
  fin_cases i <;> dsimp at htri hdh
  · rfl
  · rw [hv_nom, hv1, hv2] at htri
    have hs1 : (1 : ℝ) ≤ s := by
      simpa using nvLinear_ge_of_mem_convexHull_three (a := 0) (b := 1) (c := 1) htri
        (by norm_num) (by norm_num) (by norm_num)
    linarith
  · rw [hv_nom, hv2, hv3] at htri
    have hq5 : (5 : ℝ) ≤ q := by
      simpa using nvLinear_ge_of_mem_convexHull_three (a := 1) (b := 0) (c := 5) htri
        (by norm_num) (by norm_num) (by norm_num)
    linarith
  · rw [hv_nom, hv3, hv0] at htri
    have hs_le : (-1 / 2 : ℝ) ≤ (1 / 10) * q + (-1) * s := by
      simpa using nvLinear_ge_of_mem_convexHull_three (a := 1 / 10) (b := -1) (c := -1 / 2) htri
        (by norm_num) (by norm_num) (by norm_num)
    linarith

private lemma nvPipe_mid_unique {r q ho hd : ℝ} {ww bb : Fin 3 → ℝ}
    (hstep : IsLinearizedPipeStep r 5 10 q ho hd ww bb) (hq1 : -5 < q) (hq2 : q < 5) :
    bb 1 = 1 ∧ ww 1 = q ∧ ho - hd = 5 * r * q := by
  obtain ⟨hbin, hbox, hsumw, hsumb, hdh⟩ := hstep
  have h1 := hbin 0; have h2 := hbin 1; have h3 := hbin 2
  have hb0 := hbox 0; have hb1 := hbox 1; have hb2 := hbox 2
  simp only [pipeSegLower_zero, pipeSegLower_one, pipeSegLower_two, pipeSegUpper_zero,
    pipeSegUpper_one, pipeSegUpper_two] at hb0 hb1 hb2
  simp only [Fin.sum_univ_three] at hsumw hsumb hdh
  have hbb1 : bb 1 = 1 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> linarith
  have hbb0 : bb 0 = 0 := by rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> linarith
  have hbb2 : bb 2 = 0 := by rcases h3 with h3 | h3 <;> linarith
  have hww0 : ww 0 = 0 := by linarith
  have hww2 : ww 2 = 0 := by linarith
  have hww1 : ww 1 = q := by linarith
  have hsl := pipeSegSlope_one r (by norm_num : (0 : ℝ) < 5) 10
  have hin := pipeSegIntercept_one r 5 10
  refine ⟨hbb1, hww1, ?_⟩
  rw [hbb0, hbb1, hbb2, hww0, hww1, hww2, hsl, hin] at hdh
  linarith

private lemma nvActive_vsp_facet0 {s q : ℝ} {aa ss qq : Fin 4 → ℝ}
    (hvsp : IsLinearizedVSPStep ulanickiVSPBenchmark 200 1 s q (10002 / 100) aa ss qq)
    (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    aa 0 = 1 ∧ s = (16002 / 100 + 7 * q) / 170 := by
  have ⟨_, hcs, hcq, hcc⟩ := ulanickiVSPBenchmark_plane_coeffs
  have hmem := (exists_isLinearizedVSPStep_iff isWellFormed_ulanickiVSPBenchmark 200 1 s q
    (10002 / 100)).mp ⟨aa, ss, qq, hvsp⟩
  rcases hmem with ⟨h0, _⟩ | ⟨_, i, htri, hdh⟩
  · norm_num at h0
  · have hi0 : i = 0 := nvFacet_idx_eq_zero hq0 hq2 htri hdh
    subst hi0
    rw [hcs 0, hcq 0, hcc 0] at hdh
    have hs_eq : s = (16002 / 100 + 7 * q) / 170 := by simp at hdh; linarith
    obtain ⟨hbox, hbigm, hdom⟩ := (isLinearizedVSPStep_iff).mp hvsp
    obtain ⟨_, haabin, hsums, hsumq, hsumaa, hboxs, hboxq⟩ := (isVSPSegmentBox_iff).mp hbox
    rw [isVSPHeadBigM_iff] at hbigm
    rw [isHomogenizedVSPDomain_iff] at hdom
    have haa0 : aa 0 = 1 := by
      rcases haabin 0 with ha0 | ha1
      · exfalso
        have hdom_i : ∃ j : Fin 4, aa j = 1 := by
          by_contra hnone; push Not at hnone
          have hz : ∀ j : Fin 4, aa j = 0 := fun j ↦ (haabin j).eq_zero_of_ne_one (hnone j)
          have hsum0 : ∑ j : Fin 4, aa j = 0 := Finset.sum_eq_zero fun j _ ↦ hz j
          linarith
        obtain ⟨j, hj⟩ := hdom_i
        have hj_ne : j ≠ 0 := by intro heq; rw [heq, ha0] at hj; norm_num at hj
        have hoth : ∀ l ≠ j, aa l = 0 := fun l hl ↦ by
          rcases haabin l with h | h
          · exact h
          · exfalso
            have hle := Finset.add_le_sum (f := aa) (fun m _ ↦ (haabin m).nonneg)
              (Finset.mem_univ j) (Finset.mem_univ l) hl.symm
            linarith
        have hss_j : ss j = s := by
          have hz : ∀ l ≠ j, ss l = 0 := fun l hl ↦ by
            have hb := hboxs l; rw [hoth l hl, zero_mul] at hb; linarith [hb.1, hb.2]
          have hsum := Finset.sum_eq_single j (fun l _ hl ↦ hz l hl)
            (fun h ↦ absurd (Finset.mem_univ j) h)
          linarith
        have hqq_j : qq j = q := by
          have hz : ∀ l ≠ j, qq l = 0 := fun l hl ↦ by
            have hb := hboxq l; rw [hoth l hl, zero_mul] at hb; linarith [hb.1, hb.2]
          have hsum := Finset.sum_eq_single j (fun l _ hl ↦ hz l hl)
            (fun h ↦ absurd (Finset.mem_univ j) h)
          linarith
        have htri_j : ![q, s] ∈ convexHull ℝ
            {vspNomProj ulanickiVSPBenchmark, vspBoundaryProj ulanickiVSPBenchmark j,
              vspBoundaryProj ulanickiVSPBenchmark (nextSeg j)} := by
          rw [← vspTriDomainMat_mulVec_add_offset_le_zero_iff isWellFormed_ulanickiVSPBenchmark j]
          intro r
          have hdomr := hdom j r
          rwa [hj, hss_j, hqq_j, one_mul] at hdomr
        have hdh_j : 10002 / 100 = vspPlaneSpeedCoeff ulanickiVSPBenchmark j * s +
            vspPlaneFlowCoeff ulanickiVSPBenchmark j * q +
            vspPlaneInterceptCoeff ulanickiVSPBenchmark j := by
          have hzsum : ∑ l : Fin 4, (vspPlaneSpeedCoeff ulanickiVSPBenchmark l * ss l +
              vspPlaneFlowCoeff ulanickiVSPBenchmark l * qq l +
              vspPlaneInterceptCoeff ulanickiVSPBenchmark l * aa l) =
            vspPlaneSpeedCoeff ulanickiVSPBenchmark j * s +
              vspPlaneFlowCoeff ulanickiVSPBenchmark j * q +
              vspPlaneInterceptCoeff ulanickiVSPBenchmark j := by
            rw [Finset.sum_eq_single j]
            · rw [hj, hss_j, hqq_j]; ring
            · intro l _ hl
              have hs0 : ss l = 0 := by
                have hb := hboxs l; rw [hoth l hl, zero_mul] at hb; linarith [hb.1, hb.2]
              have hq0' : qq l = 0 := by
                have hb := hboxq l; rw [hoth l hl, zero_mul] at hb; linarith [hb.1, hb.2]
              rw [hoth l hl, hs0, hq0']; ring
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hzsum] at hbigm
          linarith [hbigm.1, hbigm.2]
        exact hj_ne (nvFacet_idx_eq_zero hq0 hq2 htri_j hdh_j)
      · exact ha1
    exact ⟨haa0, hs_eq⟩

private noncomputable def nvState2 : WaterNetworkMILPState 2 (Fin 4) (Fin 1) (Fin 4) (Fin 2) where
  qPipe := ![0, ![2, 2, 0, 2]]
  qPump := ![0, ![2, 0]]
  hConn := ![![160, 260, 260, 260], ![160 - 1 / 100, 260 + 1 / 100, 260, 260 - 2 / 100]]
  hTank := fun _ _ ↦ 260
  pPump := ![0, ![(5 / 2) * 2 + (43 / 4) * ((16002 / 100 + 14) / 170) - 21 / 4, 0]]
  nPump := ![0, ![1, 0]]
  sPump := ![0, ![(16002 / 100 + 14) / 170, 0]]
  wwPipe := ![fun _ ↦ 0, ![![0, 2, 0], ![0, 2, 0], ![0, 0, 0], ![0, 2, 0]]]
  bbPipe := fun _ _ ↦ ![0, 1, 0]
  aaPump := ![0, ![![1, 0, 0, 0], 0]]
  ssPump := ![0, ![![(16002 / 100 + 14) / 170, 0, 0, 0], 0]]
  qqPump := ![0, ![![2, 0, 0, 0], 0]]

private lemma nvState2_feasible :
    nvState2 ∈ caseStudyMILPFeasibleWithMinLevel
      (caseStudyMILPConfig (by decide : 0 < 2) nvDesign 160 nvRPipe nvBpPipe
        ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
        (fun _ ↦ 260) (fun _ ↦ 260) 0 ![0, 2] nvTariff 1) 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change IsNodalMassBalance (connIncidence caseStudyMILPFromNode caseStudyMILPToNode)
      (fun k ↦ caseStudyFlow (nvState2.qPipe k) (nvState2.qPump k))
      (fun k ↦ caseStudyDemand ((![0, 2] : Fin 2 → ℝ) k))
    rw [connIncidence_caseStudyMILP, isNodalMassBalance_caseStudy_iff]
    intro k; fin_cases k <;> norm_num [nvState2]
  · intro v
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    rw [isTankDynamics_iff]
    refine ⟨by norm_num [nvState2, nvDesign, CaseStudyDesign.initHead_apply], fun k hk ↦ ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1
    simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
      fixedIncidence_caseStudyMILP_tank_mulVec, caseStudyMILPConfig_aTank]
    norm_num [nvState2]
  · intro k e
    have hs1 : ∀ r : ℝ, pipeSegSlope r 5 10 1 = r * 5 := fun r ↦ pipeSegSlope_one r (by norm_num) 10
    have hi1 : ∀ r : ℝ, pipeSegIntercept r 5 10 1 = 0 := fun r ↦ pipeSegIntercept_one r 5 10
    simp only [caseStudyMILPConfig_rPipe, caseStudyMILPConfig_bpPipe,
      caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode, caseStudyMILPConfig_hRes,
      nvRPipe, nvBpPipe, isLinearizedPipeStep_iff]
    fin_cases k <;> fin_cases e
    all_goals
      dsimp only [nvState2]
      refine ⟨fun i ↦ by fin_cases i <;> simp [Optimization.IsBinary],
        fun i ↦ by fin_cases i <;> norm_num [pipeSegLower_zero, pipeSegLower_one, pipeSegLower_two,
          pipeSegUpper_zero, pipeSegUpper_one, pipeSegUpper_two],
        by solve | simp | simp [Fin.sum_univ_three],
        by simp [Fin.sum_univ_three], ?_⟩
      solve
      | simp [Fin.sum_univ_three, hi1]
      | (simp [Fin.sum_univ_three, hs1, hi1]; norm_num)
  · intro k j
    simp only [caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump,
      caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode, caseStudyMILPConfig_hRes,
      caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl]
    have ⟨hqMax, hcs, hcq, hcc⟩ := ulanickiVSPBenchmark_plane_coeffs
    have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
    rw [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff, isHomogenizedVSPDomain_iff]
    fin_cases k <;> fin_cases j
    · refine ⟨⟨Optimization.isBinary_zero, Optimization.isBinaryVec_zero,
        by simp [nvState2], by simp [nvState2], by simp [nvState2],
        fun _ ↦ by simp [nvState2], fun _ ↦ by simp [nvState2]⟩,
        by simp [nvState2]; norm_num,
        fun _ _ ↦ by simp [nvState2, hv0]⟩
    · refine ⟨⟨Optimization.isBinary_zero, Optimization.isBinaryVec_zero,
        by simp [nvState2], by simp [nvState2], by simp [nvState2],
        fun _ ↦ by simp [nvState2], fun _ ↦ by simp [nvState2]⟩,
        by simp [nvState2]; norm_num,
        fun _ _ ↦ by simp [nvState2, hv0]⟩
    · have htri : ![2, (16002 / 100 + 14) / 170] ∈ convexHull ℝ
          {vspNomProj ulanickiVSPBenchmark, vspBoundaryProj ulanickiVSPBenchmark 0,
            vspBoundaryProj ulanickiVSPBenchmark (nextSeg 0)} :=
        nvMem_tri0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hdom := (vspTriDomainMat_mulVec_add_offset_le_zero_iff
        isWellFormed_ulanickiVSPBenchmark 0 _).2 htri
      refine ⟨⟨Optimization.isBinary_one,
        by rw [Optimization.isBinaryVec_iff]; intro i; fin_cases i <;> simp [nvState2],
        by simp [Fin.sum_univ_four, nvState2], by simp [Fin.sum_univ_four, nvState2],
        by simp [Fin.sum_univ_four, nvState2],
        fun i ↦ by
          fin_cases i
          · norm_num [nvState2, VSPGeometry.sMin, VSPGeometry.sMax]
          · norm_num [nvState2, VSPGeometry.sMin, VSPGeometry.sMax]
          · norm_num [nvState2, VSPGeometry.sMin, VSPGeometry.sMax]
          · norm_num [nvState2, VSPGeometry.sMin, VSPGeometry.sMax],
        fun i ↦ by
          rw [hqMax]
          fin_cases i <;> norm_num [nvState2]⟩,
        by simp only [Fin.sum_univ_four, hcs, hcq, hcc, nvState2, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]; norm_num,
        fun i r ↦ by
          fin_cases i
          · simpa [nvState2, Matrix.mulVec] using hdom r
          · simp [nvState2, Matrix.mulVec, dotProduct]
          · simp [nvState2, Matrix.mulVec, dotProduct]
          · simp [nvState2, Matrix.mulVec, dotProduct]⟩
    · refine ⟨⟨Optimization.isBinary_zero, Optimization.isBinaryVec_zero,
        by simp [nvState2], by simp [nvState2], by simp [nvState2],
        fun _ ↦ by simp [nvState2], fun _ ↦ by simp [nvState2]⟩,
        by simp [nvState2]; norm_num,
        fun _ _ ↦ by simp [nvState2, hv0]⟩
  · intro k j
    simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
      caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
      caseStudyMILPConfig_s0]
    rw [isPumpPowerBigU_iff, linPumpPowerFlowCoeff_apply, linPumpPowerSpeedCoeff_apply,
      linPumpPowerIntercept_apply]
    fin_cases k <;> fin_cases j <;>
    · dsimp only [nvState2]
      first
      | exact ⟨Or.inl rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | exact ⟨Or.inr rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro _ v; fin_cases v; simp [nvState2]
  · intro v; fin_cases v; norm_num [nvState2]
  · norm_num [nvState2]

/-- Joint non-vacuity witness invoking `sInf_caseStudyMILP_cost_lt_of_elevation_lt`
(`z₁ = 259 < 260 = z₂`) on the coupled Section 3 case-study VSP MILP. -/
example :
    let cfg₁ := caseStudyMILPConfig (by decide : 0 < 2) { nvDesign with tankElevation := 259 }
      160 nvRPipe nvBpPipe ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
      (fun _ ↦ 259 + 0) (fun _ ↦ 259 + 0) 0 ![0, 2] nvTariff 1
    let cfg₂ := caseStudyMILPConfig (by decide : 0 < 2) { nvDesign with tankElevation := 260 }
      160 nvRPipe nvBpPipe ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
      (fun _ ↦ 260 + 0) (fun _ ↦ 260 + 0) 0 ![0, 2] nvTariff 1
    sInf (cfg₁.objective '' caseStudyMILPFeasibleWithMinLevel cfg₁ 0) <
      sInf (cfg₂.objective '' caseStudyMILPFeasibleWithMinLevel cfg₂ 0) := by
  have hne₂ : (caseStudyMILPFeasibleWithMinLevel
      (caseStudyMILPConfig (by decide : 0 < 2) { nvDesign with tankElevation := 260 }
        160 nvRPipe nvBpPipe ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
        (fun _ ↦ 260 + 0) (fun _ ↦ 260 + 0) 0 ![0, 2] nvTariff 1) 0).Nonempty :=
    ⟨nvState2, by simpa [nvDesign] using nvState2_feasible⟩
  have ⟨_, hcs, _, _⟩ := ulanickiVSPBenchmark_plane_coeffs
  have hms_val : linPumpPowerSpeedCoeff 0 10 1 1 (1 / 2) = 43 / 4 := by
    rw [linPumpPowerSpeedCoeff_apply]; norm_num
  refine sInf_caseStudyMILP_cost_lt_of_elevation_lt (hK := (by decide : 0 < 2))
    (design := nvDesign) (xMin := fun _ ↦ 0) (xMax := fun _ ↦ 0)
    (by norm_num : (259 : ℝ) < 260) (by norm_num)
    (fun k ↦ by fin_cases k <;> norm_num [nvTariff])
    (by rw [hms_val]; norm_num)
    isWellFormed_ulanickiVSPBenchmark hne₂ ?_
  intro st₂ hst₂ hmin₂
  have hst₂' : st₂ ∈ caseStudyMILPFeasibleWithMinLevel
      (caseStudyMILPConfig (by decide : 0 < 2) nvDesign 160 nvRPipe nvBpPipe
        ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
        (fun _ ↦ 260) (fun _ ↦ 260) 0 ![0, 2] nvTariff 1) 0 := by
    simpa [nvDesign] using hst₂
  obtain ⟨⟨hmb, hdyn, hpipe, hvsp, hpow, htb, _⟩, hml⟩ := hst₂'
  have hdyn_0 := (isTankDynamics_iff _ _ _ _ _).mp (hdyn 0)
  have hT0 : st₂.hTank 0 0 = 260 := by
    have h0 := hdyn_0.1
    change st₂.hTank 0 0 = _ at h0
    simp only [caseStudyMILPConfig_hTankInit, nvDesign, CaseStudyDesign.initHead_apply] at h0
    linarith
  have hT1 : st₂.hTank 1 0 = 260 := le_antisymm (htb 1 0).2 (by simp at hml; linarith)
  have hq2 : st₂.qPipe 1 2 = 0 := by
    have h1 := hdyn_0.2 1 (by decide)
    have h0_eq : (⟨(1 : Fin 2).val - 1, by omega⟩ : Fin 2) = 0 := rfl
    simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
      fixedIncidence_caseStudyMILP_tank_mulVec, caseStudyMILPConfig_aTank] at h1
    rw [h0_eq, hT1, hT0] at h1
    have hmul : (1 / nvDesign.tankArea) * st₂.qPipe 1 2 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (one_div_ne_zero nvArea_pos.ne')
  change IsNodalMassBalance (connIncidence caseStudyMILPFromNode caseStudyMILPToNode)
    (fun k ↦ caseStudyFlow (st₂.qPipe k) (st₂.qPump k))
    (fun k ↦ caseStudyDemand ((![0, 2] : Fin 2 → ℝ) k)) at hmb
  rw [connIncidence_caseStudyMILP, isNodalMassBalance_caseStudy_iff] at hmb
  obtain ⟨hq0_1, hq1_1, hq123_1, hq3_1⟩ := hmb 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hq3_1
  have hqtot : st₂.qPump 1 0 + st₂.qPump 1 1 = 2 := by linarith
  have hqnn : ∀ j : Fin 2, 0 ≤ st₂.qPump 1 j := fun j ↦ by
    obtain ⟨hbox, _, _⟩ := (isLinearizedVSPStep_iff).mp (hvsp 1 j)
    obtain ⟨_, _, _, hsumq, _, _, hboxq⟩ := (isVSPSegmentBox_iff).mp hbox
    have hsum_nn : 0 ≤ ∑ i : Fin 4, st₂.qqPump 1 j i := Finset.sum_nonneg fun i _ ↦ (hboxq i).1
    linarith
  have hqb : ∀ j : Fin 2, 0 ≤ st₂.qPump 1 j ∧ st₂.qPump 1 j ≤ 2 := fun j ↦ by
    have h0 := hqnn 0; have h1 := hqnn 1
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hp0 := nvPipe_mid_unique (hpipe 1 0) (by linarith) (by linarith)
  have hp1 := nvPipe_mid_unique (hpipe 1 1) (by linarith) (by linarith)
  have hp2 := nvPipe_mid_unique (hpipe 1 2) (by linarith) (by linarith)
  simp only [caseStudyMILPConfig_rPipe, caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
    caseStudyMILPConfig_hRes, caseStudyMILPFromNode_inl_zero, caseStudyMILPFromNode_inl_one,
    caseStudyMILPFromNode_inl_two, caseStudyMILPToNode_inl_zero, caseStudyMILPToNode_inl_one,
    caseStudyMILPToNode_inl_two, nvRPipe, nodeHead_inl, nodeHead_inr, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hp0 hp1 hp2
  rw [hq2, mul_zero] at hp2
  have hC0 : st₂.hConn 1 0 = 15999 / 100 := by linarith [hp0.2.2]
  have hC2 : st₂.hConn 1 2 = 260 := by linarith [hp2.2.2]
  have hC1 : st₂.hConn 1 1 = 26001 / 100 := by linarith [hp1.2.2]
  have hact : ∀ j : Fin 2, st₂.nPump 1 j = 1 →
      st₂.aaPump 1 j 0 = 1 ∧ st₂.sPump 1 j = (16002 / 100 + 7 * st₂.qPump 1 j) / 170 ∧
      st₂.pPump 1 j = (5 / 2) * st₂.qPump 1 j + (43 / 4) * st₂.sPump 1 j - 21 / 4 := by
    intro j hnj
    have hvj := hvsp 1 j
    simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
      caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl, hnj, hC1, hC0] at hvj
    rw [show (26001 / 100 : ℝ) - 15999 / 100 = 10002 / 100 by norm_num] at hvj
    obtain ⟨haa0, hs⟩ := nvActive_vsp_facet0 hvj (hqb j).1 (hqb j).2
    have hpj := hpow 1 j
    rw [hnj, isPumpPowerBigU_one_iff] at hpj
    have hp_eq := hpj.1
    rw [linPumpPowerFlowCoeff_apply, linPumpPowerSpeedCoeff_apply,
      linPumpPowerIntercept_apply] at hp_eq
    simp only [caseStudyMILPConfig_a3, caseStudyMILPConfig_a2, caseStudyMILPConfig_a1,
      caseStudyMILPConfig_a0, caseStudyMILPConfig_q0, caseStudyMILPConfig_s0] at hp_eq
    norm_num at hp_eq
    exact ⟨haa0, hs, hp_eq⟩
  let st0Off : WaterNetworkMILPState 2 (Fin 4) (Fin 1) (Fin 4) (Fin 2) := {
    qPipe := fun k ↦ if k = 0 then 0 else st₂.qPipe k
    qPump := fun k ↦ if k = 0 then 0 else st₂.qPump k
    hConn := fun k ↦ if k = 0 then ![160, 260, 260, 260] else st₂.hConn k
    hTank := st₂.hTank
    pPump := fun k ↦ if k = 0 then 0 else st₂.pPump k
    nPump := fun k ↦ if k = 0 then 0 else st₂.nPump k
    sPump := fun k ↦ if k = 0 then 0 else st₂.sPump k
    wwPipe := fun k ↦ if k = 0 then (fun _ ↦ 0) else st₂.wwPipe k
    bbPipe := fun k ↦ if k = 0 then (fun _ ↦ ![0, 1, 0]) else st₂.bbPipe k
    aaPump := fun k ↦ if k = 0 then 0 else st₂.aaPump k
    ssPump := fun k ↦ if k = 0 then 0 else st₂.ssPump k
    qqPump := fun k ↦ if k = 0 then 0 else st₂.qqPump k }
  have h0off_feas : st0Off ∈ caseStudyMILPFeasibleWithMinLevel
      (caseStudyMILPConfig (by decide : 0 < 2) { nvDesign with tankElevation := 260 }
        160 nvRPipe nvBpPipe ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
        (fun _ ↦ 260 + 0) (fun _ ↦ 260 + 0) 0 ![0, 2] nvTariff 1) 0 := by
    obtain ⟨⟨hmb0, hdyn0, hpipe0, hvsp0, hpow0, htb0, hfin0⟩, hml0⟩ := hst₂
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, htb0, hfin0⟩, hml0⟩
    · rw [isNodalMassBalance_iff] at hmb0 ⊢
      intro k
      have hk0 : k = 0 ∨ k = 1 := by omega
      rcases hk0 with rfl | rfl
      · change connIncidence caseStudyMILPFromNode caseStudyMILPToNode *ᵥ
          caseStudyFlow (st0Off.qPipe 0) (st0Off.qPump 0) =
            caseStudyDemand ((![0, 2] : Fin 2 → ℝ) 0)
        ext v; fin_cases v <;> simp [caseStudyFlow_def, st0Off, mulVec, dotProduct]
      · simpa [st0Off] using hmb0 1
    · intro v
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      have hdyn0' := (isTankDynamics_iff _ _ _ _ _).mp (hdyn0 0)
      rw [isTankDynamics_iff]
      refine ⟨hdyn0'.1, fun k hk ↦ ?_⟩
      have hk1 : k = 1 := by omega
      subst hk1
      simpa [st0Off] using hdyn0'.2 1 hk
    · intro k e
      have hk0 : k = 0 ∨ k = 1 := by omega
      rcases hk0 with rfl | rfl
      · have hi1 : ∀ r : ℝ, pipeSegIntercept r 5 10 1 = 0 := fun r ↦ pipeSegIntercept_one r 5 10
        simp only [caseStudyMILPConfig_rPipe, caseStudyMILPConfig_bpPipe,
          caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode, caseStudyMILPConfig_hRes,
          nvRPipe, nvBpPipe, isLinearizedPipeStep_iff]
        fin_cases e
        all_goals
          dsimp only [st0Off]
          simp only [↓reduceIte, Pi.zero_apply]
          refine ⟨fun i ↦ by fin_cases i <;> simp [Optimization.IsBinary],
            fun i ↦ by fin_cases i <;> norm_num [pipeSegLower_zero, pipeSegLower_one,
              pipeSegLower_two, pipeSegUpper_zero, pipeSegUpper_one, pipeSegUpper_two],
            by simp, by simp [Fin.sum_univ_three], ?_⟩
          solve
          | simp [Fin.sum_univ_three, hi1]
          | simp [Fin.sum_univ_three, hT0, hi1]
      · simpa [st0Off] using hpipe0 1 e
    · intro k j
      have hk0 : k = 0 ∨ k = 1 := by omega
      rcases hk0 with rfl | rfl
      · simp only [caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump,
          caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode, caseStudyMILPConfig_hRes,
          caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl]
        have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
        rw [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff,
          isHomogenizedVSPDomain_iff]
        refine ⟨⟨Optimization.isBinary_zero, Optimization.isBinaryVec_zero,
          by simp [st0Off], by simp [st0Off], by simp [st0Off],
          fun _ ↦ by simp [st0Off], fun _ ↦ by simp [st0Off]⟩,
          by simp [st0Off]; norm_num, fun _ _ ↦ by simp [st0Off, hv0]⟩
      · simpa [st0Off] using hvsp0 1 j
    · intro k j
      have hk0 : k = 0 ∨ k = 1 := by omega
      rcases hk0 with rfl | rfl
      · simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0]
        rw [isPumpPowerBigU_iff, linPumpPowerFlowCoeff_apply, linPumpPowerSpeedCoeff_apply,
          linPumpPowerIntercept_apply]
        dsimp only [st0Off]
        simp only [↓reduceIte, Pi.zero_apply]
        exact ⟨Or.inl rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · simpa [st0Off] using hpow0 1 j
  have hobj_le := hmin₂ h0off_feas
  simp only [Set.mem_ofPred_eq, WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply,
    caseStudyMILPConfig_tariff, caseStudyMILPConfig_dt, Fin.sum_univ_two, nvTariff,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, st0Off, ↓reduceIte, add_zero] at hobj_le
  have hobj_le' : st₂.pPump 0 0 + st₂.pPump 0 1 + (st₂.pPump 1 0 + st₂.pPump 1 1) ≤
      st₂.pPump 1 0 + st₂.pPump 1 1 := by
    simpa [show ((1 : Fin 2) ≠ 0) by decide] using hobj_le
  have hp0_zero : ∀ j : Fin 2, st₂.pPump 0 j = 0 := fun j ↦ by
    have h0 := (hpow 0 0).nonneg; have h1 := (hpow 0 1).nonneg
    have hp00 : st₂.pPump 0 0 = 0 := by linarith
    have hp01 : st₂.pPump 0 1 = 0 := by linarith
    have hj0 : j = 0 ∨ j = 1 := by omega
    rcases hj0 with rfl | rfl <;> assumption
  have hn0_zero : ∀ j : Fin 2, st₂.nPump 0 j = 0 := fun j ↦ by
    obtain ⟨hbox, _, _⟩ := (isLinearizedVSPStep_iff).mp (hvsp 0 j)
    obtain ⟨hnbin, _, hsums, hsumq, hsumaa, hboxs, hboxq⟩ := (isVSPSegmentBox_iff).mp hbox
    rcases hnbin with hn0 | hn1
    · exact hn0
    · exfalso
      have hq_nn : 0 ≤ st₂.qPump 0 j := by
        have hsum_nn : 0 ≤ ∑ i : Fin 4, st₂.qqPump 0 j i := Finset.sum_nonneg fun i _ ↦ (hboxq i).1
        linarith
      have hs_ge : 1 / 2 ≤ st₂.sPump 0 j := by
        have h1 : ∑ i : Fin 4, st₂.aaPump 0 j i * (1 / 2 : ℝ) ≤ ∑ i : Fin 4, st₂.ssPump 0 j i :=
          Finset.sum_le_sum fun i _ ↦ (hboxs i).1
        rw [← Finset.sum_mul] at h1
        linarith
      have hpj := hpow 0 j
      rw [hn1, isPumpPowerBigU_one_iff] at hpj
      have hpv := hpj.1
      rw [linPumpPowerFlowCoeff_apply, linPumpPowerSpeedCoeff_apply,
        linPumpPowerIntercept_apply] at hpv
      simp only [caseStudyMILPConfig_a3, caseStudyMILPConfig_a2, caseStudyMILPConfig_a1,
        caseStudyMILPConfig_a0, caseStudyMILPConfig_q0, caseStudyMILPConfig_s0] at hpv
      norm_num at hpv; linarith [hp0_zero j]
  have hq0_zero : ∀ j : Fin 2, st₂.qPump 0 j = 0 := fun j ↦ by
    obtain ⟨hbox, _, _⟩ := (isLinearizedVSPStep_iff).mp (hvsp 0 j)
    obtain ⟨_, haabin, _, hsumq, hsumaa, _, hboxq⟩ := (isVSPSegmentBox_iff).mp hbox
    rw [hn0_zero j] at hsumaa
    have ha0 : ∀ i : Fin 4, st₂.aaPump 0 j i = 0 := fun i ↦ by
      by_contra hne
      have h1 : st₂.aaPump 0 j i = 1 := (haabin i).eq_one_of_ne_zero hne
      have hle := Finset.single_le_sum (f := st₂.aaPump 0 j) (fun l _ ↦ (haabin l).nonneg)
        (Finset.mem_univ i)
      linarith
    have hzq : ∀ i : Fin 4, st₂.qqPump 0 j i = 0 := fun i ↦ by
      have hb := hboxq i; rw [ha0 i] at hb; linarith
    have hsum0 := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hzq i
    linarith
  have hC0_step0 : st₂.hConn 0 0 = 160 ∧ st₂.hConn 0 1 = 260 := by
    obtain ⟨hq0_0, hq1_0, _, hq3_0⟩ := hmb 0
    simp only [Matrix.cons_val_zero] at hq3_0
    have hqp0 : st₂.qPipe 0 0 = 0 := by linarith [hq0_zero 0, hq0_zero 1]
    have hqp1 : st₂.qPipe 0 1 = 0 := by linarith [hq0_zero 0, hq0_zero 1]
    have hqp2 : st₂.qPipe 0 2 = 0 := by linarith
    have hp0_0 := nvPipe_mid_unique (hpipe 0 0) (by linarith) (by linarith)
    have hp1_0 := nvPipe_mid_unique (hpipe 0 1) (by linarith) (by linarith)
    have hp2_0 := nvPipe_mid_unique (hpipe 0 2) (by linarith) (by linarith)
    simp only [caseStudyMILPConfig_rPipe, caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
      caseStudyMILPConfig_hRes, caseStudyMILPFromNode_inl_zero, caseStudyMILPFromNode_inl_one,
      caseStudyMILPFromNode_inl_two, caseStudyMILPToNode_inl_zero, caseStudyMILPToNode_inl_one,
      caseStudyMILPToNode_inl_two, nvRPipe, nodeHead_inl, nodeHead_inr, Sum.elim_inl, Sum.elim_inr,
      hqp0, hqp1, hqp2, hT0, mul_zero] at hp0_0 hp1_0 hp2_0
    exact ⟨by linarith [hp0_0.2.2], by linarith [hp1_0.2.2, hp2_0.2.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · have hex_j : ∃ j₀ : Fin 2, 1 ≤ st₂.qPump 1 j₀ := by
      by_contra hall; push Not at hall; linarith [hall 0, hall 1]
    obtain ⟨j₀, hj₀⟩ := hex_j
    refine ⟨1, j₀, ?_⟩
    obtain ⟨hbox, _, _⟩ := (isLinearizedVSPStep_iff).mp (hvsp 1 j₀)
    obtain ⟨hnbin, haabin, _, hsumq, hsumaa, _, hboxq⟩ := (isVSPSegmentBox_iff).mp hbox
    rcases hnbin with hn0 | hn1
    · exfalso
      have ha0 : ∀ i : Fin 4, st₂.aaPump 1 j₀ i = 0 := fun i ↦ by
        by_contra hne
        have h1 : st₂.aaPump 1 j₀ i = 1 := (haabin i).eq_one_of_ne_zero hne
        have hle := Finset.single_le_sum (f := st₂.aaPump 1 j₀) (fun l _ ↦ (haabin l).nonneg)
          (Finset.mem_univ i)
        linarith
      have hzq : ∀ i : Fin 4, st₂.qqPump 1 j₀ i = 0 := fun i ↦ by
        have hb := hboxq i; rw [ha0 i] at hb; linarith
      have hsum0 := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hzq i
      linarith
    · exact hn1
  · intro k j _
    have hk0 : k = 0 ∨ k = 1 := by omega
    rcases hk0 with rfl | rfl
    · rw [hC0_step0.1, hC0_step0.2]; norm_num
    · rw [hC0, hC1]; norm_num
  · intro k j i haai
    have hk0 : k = 0 ∨ k = 1 := by omega
    rcases hk0 with rfl | rfl
    · exfalso
      obtain ⟨hbox, _, _⟩ := (isLinearizedVSPStep_iff).mp (hvsp 0 j)
      obtain ⟨_, haabin, _, _, hsumaa, _, _⟩ := (isVSPSegmentBox_iff).mp hbox
      rw [hn0_zero j] at hsumaa
      have hle := Finset.single_le_sum (f := st₂.aaPump 0 j) (fun l _ ↦ (haabin l).nonneg)
        (Finset.mem_univ i)
      linarith
    · have hnj : st₂.nPump 1 j = 1 := by
        obtain ⟨hbox, _, _⟩ := (isLinearizedVSPStep_iff).mp (hvsp 1 j)
        obtain ⟨hnbin, haabin, _, _, hsumaa, _, _⟩ := (isVSPSegmentBox_iff).mp hbox
        rcases hnbin with hn0 | hn1
        · exfalso
          have hle := Finset.single_le_sum (f := st₂.aaPump 1 j) (fun l _ ↦ (haabin l).nonneg)
            (Finset.mem_univ i)
          linarith
        · exact hn1
      obtain ⟨haa0, hs, hp⟩ := hact j hnj
      have hi0 : i = 0 := by
        by_contra hne
        obtain ⟨hbox, _, _⟩ := (isLinearizedVSPStep_iff).mp (hvsp 1 j)
        obtain ⟨_, haabin, _, _, hsumaa, _, _⟩ := (isVSPSegmentBox_iff).mp hbox
        have hle := Finset.add_le_sum (f := st₂.aaPump 1 j) (fun l _ ↦ (haabin l).nonneg)
          (Finset.mem_univ i) (Finset.mem_univ 0) hne
        linarith
      subst hi0
      have hdd0 : vspPlaneSpeedCoeff ulanickiVSPBenchmark 0 = 170 := hcs 0
      have hqb_j := hqb j
      rw [hdd0, hms_val]
      refine ⟨by norm_num, ?_, ?_⟩
      · exact nvMem_tri0 hqb_j.1 (by linarith) (by linarith) (by linarith)
      · linarith

end NonVacuity

end Papers.arxiv_2309_04715
