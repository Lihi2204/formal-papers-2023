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

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Standard MILP Formulation and Water Distribution Network Hydraulics

This module formalizes Section 2 (the standard mixed-integer linear programming formulation) and
Section 2.1 (`\label{subsec:network_equations}`,
Subsections 2.1.1–2.1.5) of Janus, Ulanicki, and Diao (`arXiv:2309.04715v1`), establishing the
mathematical properties of the exact nonlinear hydraulic and dynamic equations of a water
distribution network with variable-speed pumps (VSPs) and storage tanks.

## Main declarations

- **Standard MILP formulation**:
  - `StandardMILP`: mixed-integer linear program minimizing `c ⬝ᵥ x` subject to
    `ineqMat *ᵥ x ≤ ineqRhs`, `eqMat *ᵥ x = eqRhs`, box bounds `l ≤ x ≤ u`, and coordinate
    integrality on `intVars`.
  - `StandardMILP.objective`, `StandardMILP.IsLPFeasible`,
    `StandardMILP.IsMILPFeasible`, `StandardMILP.lpFeasibleSet`,
    `StandardMILP.milpFeasibleSet`.
  - `isClosed_mixedIntPoints`,
    `StandardMILP.convex_lpFeasibleSet`,
    `StandardMILP.isClosed_lpFeasibleSet`,
    `StandardMILP.isCompact_lpFeasibleSet`,
    `StandardMILP.isCompact_milpFeasibleSet`,
    `StandardMILP.exists_isMinOn_milpFeasibleSet`,
    `StandardMILP.lp_objective_le_milp_objective`,
    `intCast_and_mem_Icc_zero_one_iff_isBinary`.
- **Pipe headloss equations and nodal mass balance**:
  - `pipeHeadlossChar`, `strictMono_pipeHeadlossChar`,
    `continuous_pipeHeadlossChar`, `hasDerivAt_pipeHeadlossChar`.
  - `connIncidence`, `fixedIncidence`, `nodeHead`,
    `connIncidence_transpose_add_fixedIncidence_transpose_apply`.
  - `IsPipeHeadlossVec`, `IsPipeHeadlossSingle`,
    `isPipeHeadlossVec_iff_forall_single`,
    `isPipeHeadlossSingle_incidence_iff`.
  - `IsNodalMassBalance`,
    `sum_fixedIncidence_mulVec_add_sum_demand_eq_zero`.
- **Ulanicki cubic pump power consumption**:
  - `unitSpeedPumpPower`, `groupPumpPowerRatio`,
    `singlePumpPower`,
    `groupPumpPowerRatio_one_eq_singlePumpPower`,
    `groupPumpPowerRatio_parallel_scaling`,
    `singlePumpPower_smul`.
- **Ulanicki quadratic pump hydraulics**:
  - `pumpHeadPoly`, `singlePumpHead`,
    `pumpHead_div_eq_iff_pumpHeadPoly`, `singlePumpHead_smul`,
    `strictConcaveOn_singlePumpHead`, `pumpInterceptFlow`,
    `pumpInterceptFlow_pos`, `singlePumpHead_pumpInterceptFlow`,
    `pumpInterceptFlow_smul`, `singlePumpHead_pos_of_mem_Ico`,
    `singlePumpHead_eq_zero_iff_eq_pumpInterceptFlow`.
- **Discrete-time tank mass-balance model**:
  - `IsTankDynamics`, `tankHeadTrajectory`,
    `isTankDynamics_tankHeadTrajectory`,
    `isTankDynamics_iff_eq_tankHeadTrajectory`,
    `IsTankDynamics.last_sub_first`,
    `cylindricalTankArea`, `cylindricalTankArea_pos`.

## Source correspondence

Corresponds to `milp_scheduling_manuscript.tex`:
- Section 2, Eq. (1), and Section 2.3.3
  (`\label{subsubsec:lower_upper_bounds}`, binary integrality box bounds).
- Section 2.1.1 (`\label{subsubsec:pipe_headlosses}`, Eqs. (2)–(3)).
- Section 2.1.2 (`\label{subsubsec:mass_balance_nodes}`, Eq. (4) `\label{eq:mass_balance_nodes}`).
- Section 2.1.3 (`\label{subsubsec:pump_power_consumption}`, Eqs. (5)–(6)
  `\label{eq:pump_power_consumption_1}`).
- Section 2.1.4 (`\label{subsubsec:pump_hydraulics}`, Eqs. (7)–(8)
  `\label{eq:pump_head_n_s}`).
- Section 2.1.5 (`\label{subsubsec:tank_model}`, Eqs. (9)–(10)
  `\label{eq:tank_mass_balance}`).

## Formalization Notes

None. Note that in Section 2.1.1 (line 295), for a directed link `j` from upstream node `fromNode j`
to downstream node `toNode j` under the standard node-element incidence convention matching
`\label{eq:mass_balance_nodes}` (`+1` at `toNode j`, `-1` at `fromNode j`), the combined transpose
action `(Λ_cᵀ *ᵥ h_c + Λ_fᵀ *ᵥ h_f) j` equals `h(toNode j) - h(fromNode j)` (downstream head minus
upstream head), so Eq. (3) expresses `h(fromNode j) - h(toNode j) = R_j |q_j| q_j`
(`isPipeHeadlossSingle_incidence_iff`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2309_04715

/-! ### 1. Standard MILP Formulation -/

/-- Standard mixed-integer linear programming (MILP) problem:
minimize `c ⬝ᵥ x` over `x : n → ℝ` subject to inequality constraints `ineqMat *ᵥ x ≤ ineqRhs`,
equality constraints `eqMat *ᵥ x = eqRhs`, coordinatewise box bounds `l ≤ x ≤ u`, and integrality
`x i ∈ ℤ` on `i ∈ intVars`. -/
@[ext]
structure StandardMILP (m_ineq m_eq n : Type*) where
  /-- Linear objective cost vector `c`. -/
  c : n → ℝ
  /-- Inequality constraint matrix `A_{ineq}`. -/
  ineqMat : Matrix m_ineq n ℝ
  /-- Inequality constraint right-hand side vector `b_{ineq}`. -/
  ineqRhs : m_ineq → ℝ
  /-- Equality constraint matrix `A_{eq}`. -/
  eqMat : Matrix m_eq n ℝ
  /-- Equality constraint right-hand side vector `b_{eq}`. -/
  eqRhs : m_eq → ℝ
  /-- Coordinatewise lower bound vector `l`. -/
  l : n → ℝ
  /-- Coordinatewise upper bound vector `u`. -/
  u : n → ℝ
  /-- Set `Υ` of variable indices constrained to take integer values. -/
  intVars : Set n

/-- The image of `ℤ` in `ℝ` is closed in the standard Euclidean topology on `ℝ`. -/
private lemma isClosed_range_intCast : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hne_floor : (⌊x⌋ : ℝ) ≠ x := fun heq ↦ hx ⟨⌊x⌋, heq⟩
  have hlt_floor : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) hne_floor
  have hlt_succ : x < ((⌊x⌋ + 1 : ℤ) : ℝ) := by
    simpa only [Int.cast_add, Int.cast_one] using Int.lt_floor_add_one x
  refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hlt_floor, hlt_succ⟩) ?_
  rintro y ⟨hy1, hy2⟩ ⟨z, rfl⟩
  have hz1 : ⌊x⌋ < z := Int.cast_lt.mp hy1
  have hz2 : z < ⌊x⌋ + 1 := Int.cast_lt.mp hy2
  omega

/-- For any subset `S : Set n` of integer-constrained coordinates, `mixedIntPoints S` is closed in
the product topology on `n → ℝ`. -/
theorem isClosed_mixedIntPoints {n : Type*} (S : Set n) :
    IsClosed (mixedIntPoints S) := by
  have heq : mixedIntPoints S =
      ⋂ i : n, ⋂ (_ : i ∈ S), (fun x : n → ℝ ↦ x i) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x
    simp [mem_mixedIntPoints_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_range_intCast.preimage (continuous_apply i)

/-- **Binary integrality characterization (`Eq. (1)` and `Eq. (30)`).** A real variable `x` lies in
the integer lattice image and satisfies `0 ≤ x ≤ 1` if and only if `Optimization.IsBinary x`
(`x = 0 ∨ x = 1`). -/
theorem intCast_and_mem_Icc_zero_one_iff_isBinary {x : ℝ} :
    (∃ z : ℤ, (z : ℝ) = x) ∧ 0 ≤ x ∧ x ≤ 1 ↔ Optimization.IsBinary x := by
  constructor
  · rintro ⟨⟨z, rfl⟩, h0, h1⟩
    have hz0 : 0 ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ 1 := by exact_mod_cast h1
    have hor : z = 0 ∨ z = 1 := by omega
    rcases hor with rfl | rfl
    · rw [Int.cast_zero]; exact Optimization.isBinary_zero
    · rw [Int.cast_one]; exact Optimization.isBinary_one
  · intro hx
    rcases (Optimization.isBinary_iff x).mp hx with rfl | rfl
    · exact ⟨⟨0, Int.cast_zero⟩, le_rfl, zero_le_one⟩
    · exact ⟨⟨1, Int.cast_one⟩, zero_le_one, le_rfl⟩

namespace StandardMILP

section FeasibleAndOptimal

variable {m_ineq m_eq n : Type*} [Fintype n]

/-- Linear objective functional `c ⬝ᵥ x` of a `StandardMILP`. -/
def objective (P : StandardMILP m_ineq m_eq n) (x : n → ℝ) : ℝ :=
  P.c ⬝ᵥ x

/-- Definitional equality for `StandardMILP.objective`. -/
lemma objective_def (P : StandardMILP m_ineq m_eq n) :
    P.objective = fun x ↦ P.c ⬝ᵥ x :=
  rfl

@[simp, grind =]
lemma objective_apply (P : StandardMILP m_ineq m_eq n) (x : n → ℝ) :
    P.objective x = P.c ⬝ᵥ x :=
  rfl

/-- The linear objective of `P` is continuous on `n → ℝ`. -/
theorem continuous_objective (P : StandardMILP m_ineq m_eq n) :
    Continuous P.objective := by
  let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, P.c j • ContinuousLinearMap.proj j
  have hℓ : P.objective = ℓ := by
    ext x
    simp [ℓ, objective_apply, dotProduct]
  exact hℓ ▸ ℓ.continuous

/-- Continuous LP-relaxation feasibility predicate for `P`: `ineqMat *ᵥ x ≤ ineqRhs`,
`eqMat *ᵥ x = eqRhs`, `l ≤ x`, and `x ≤ u`. -/
def IsLPFeasible (P : StandardMILP m_ineq m_eq n) (x : n → ℝ) : Prop :=
  P.ineqMat *ᵥ x ≤ P.ineqRhs ∧ P.eqMat *ᵥ x = P.eqRhs ∧ P.l ≤ x ∧ x ≤ P.u

/-- Definitional equality for `StandardMILP.IsLPFeasible`. -/
lemma isLPFeasible_def (P : StandardMILP m_ineq m_eq n) (x : n → ℝ) :
    P.IsLPFeasible x =
      (P.ineqMat *ᵥ x ≤ P.ineqRhs ∧ P.eqMat *ᵥ x = P.eqRhs ∧ P.l ≤ x ∧ x ≤ P.u) :=
  rfl

@[simp, grind =]
lemma isLPFeasible_iff (P : StandardMILP m_ineq m_eq n) (x : n → ℝ) :
    P.IsLPFeasible x ↔
      P.ineqMat *ᵥ x ≤ P.ineqRhs ∧ P.eqMat *ᵥ x = P.eqRhs ∧ P.l ≤ x ∧ x ≤ P.u :=
  Iff.rfl

/-- Mixed-integer feasibility predicate for `P`: continuous LP
feasibility together with `x ∈ mixedIntPoints P.intVars`. -/
def IsMILPFeasible (P : StandardMILP m_ineq m_eq n) (x : n → ℝ) : Prop :=
  P.IsLPFeasible x ∧ x ∈ mixedIntPoints P.intVars

/-- Definitional equality for `StandardMILP.IsMILPFeasible`. -/
lemma isMILPFeasible_def (P : StandardMILP m_ineq m_eq n) (x : n → ℝ) :
    P.IsMILPFeasible x = (P.IsLPFeasible x ∧ x ∈ mixedIntPoints P.intVars) :=
  rfl

@[simp, grind =]
lemma isMILPFeasible_iff (P : StandardMILP m_ineq m_eq n) (x : n → ℝ) :
    P.IsMILPFeasible x ↔ P.IsLPFeasible x ∧ x ∈ mixedIntPoints P.intVars :=
  Iff.rfl

/-- Coordinatewise integrality characterization of `StandardMILP.IsMILPFeasible`. -/
theorem isMILPFeasible_iff_forall_intVars (P : StandardMILP m_ineq m_eq n) (x : n → ℝ) :
    P.IsMILPFeasible x ↔
      P.IsLPFeasible x ∧ ∀ i ∈ P.intVars, ∃ z : ℤ, (z : ℝ) = x i := by
  rw [isMILPFeasible_iff, mem_mixedIntPoints_iff]

/-- Every MILP-feasible vector is LP-feasible. -/
theorem IsMILPFeasible.isLPFeasible {P : StandardMILP m_ineq m_eq n} {x : n → ℝ}
    (hx : P.IsMILPFeasible x) : P.IsLPFeasible x :=
  hx.1

/-- Any integer-constrained coordinate `i ∈ P.intVars` with `0 ≤ P.l i` and `P.u i ≤ 1` takes a
binary value `Optimization.IsBinary (x i)` at every MILP-feasible vector `x`. -/
theorem IsMILPFeasible.isBinary_of_bounds {P : StandardMILP m_ineq m_eq n} {x : n → ℝ}
    (hx : P.IsMILPFeasible x) {i : n} (hi : i ∈ P.intVars)
    (hl : 0 ≤ P.l i) (hu : P.u i ≤ 1) :
    Optimization.IsBinary (x i) :=
  intCast_and_mem_Icc_zero_one_iff_isBinary.mp
    ⟨(mem_mixedIntPoints_iff.mp hx.2) i hi, hl.trans (hx.1.2.2.1 i), (hx.1.2.2.2 i).trans hu⟩

/-- The LP-relaxation feasible region `{x | P.IsLPFeasible x}`. -/
def lpFeasibleSet (P : StandardMILP m_ineq m_eq n) : Set (n → ℝ) :=
  {x | P.IsLPFeasible x}

/-- Definitional equality for `StandardMILP.lpFeasibleSet`. -/
lemma lpFeasibleSet_def (P : StandardMILP m_ineq m_eq n) :
    P.lpFeasibleSet = {x | P.IsLPFeasible x} :=
  rfl

@[simp, grind =]
lemma mem_lpFeasibleSet_iff (P : StandardMILP m_ineq m_eq n) {x : n → ℝ} :
    x ∈ P.lpFeasibleSet ↔ P.IsLPFeasible x :=
  Iff.rfl

/-- The MILP feasible region `{x | P.IsMILPFeasible x}`. -/
def milpFeasibleSet (P : StandardMILP m_ineq m_eq n) : Set (n → ℝ) :=
  {x | P.IsMILPFeasible x}

/-- Definitional equality for `StandardMILP.milpFeasibleSet`. -/
lemma milpFeasibleSet_def (P : StandardMILP m_ineq m_eq n) :
    P.milpFeasibleSet = {x | P.IsMILPFeasible x} :=
  rfl

@[simp, grind =]
lemma mem_milpFeasibleSet_iff (P : StandardMILP m_ineq m_eq n) {x : n → ℝ} :
    x ∈ P.milpFeasibleSet ↔ P.IsMILPFeasible x :=
  Iff.rfl

/-- `P.milpFeasibleSet` equals `P.lpFeasibleSet ∩ mixedIntPoints P.intVars`. -/
theorem milpFeasibleSet_eq_inter (P : StandardMILP m_ineq m_eq n) :
    P.milpFeasibleSet = P.lpFeasibleSet ∩ mixedIntPoints P.intVars :=
  rfl

/-- Every MILP-feasible solution belongs to the LP-relaxation feasible region. -/
theorem milpFeasibleSet_subset_lpFeasibleSet (P : StandardMILP m_ineq m_eq n) :
    P.milpFeasibleSet ⊆ P.lpFeasibleSet :=
  fun _ hx ↦ hx.1

/-- Decomposition of `P.lpFeasibleSet` as an intersection of matrix half-space polyhedra
(`Matrix.halfspacePolyhedron`) and the coordinate box `Set.Icc P.l P.u`. -/
theorem lpFeasibleSet_eq_inter_halfspacePolyhedron (P : StandardMILP m_ineq m_eq n) :
    P.lpFeasibleSet =
      P.ineqMat.halfspacePolyhedron P.ineqRhs ∩
        P.eqMat.halfspacePolyhedron P.eqRhs ∩
        (-P.eqMat).halfspacePolyhedron (-P.eqRhs) ∩
        Set.Icc P.l P.u := by
  ext x
  simp only [mem_lpFeasibleSet_iff, isLPFeasible_iff, Set.mem_inter_iff,
    Matrix.mem_halfspacePolyhedron_iff, Matrix.neg_mulVec, neg_le_neg_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hineq, heq, hl, hu⟩
    exact ⟨⟨⟨hineq, heq.le⟩, heq.ge⟩, hl, hu⟩
  · rintro ⟨⟨⟨hineq, hle⟩, hge⟩, hl, hu⟩
    exact ⟨hineq, le_antisymm hle hge, hl, hu⟩

/-- Every LP-feasible vector lies in the coordinate box `Set.Icc P.l P.u`. -/
theorem lpFeasibleSet_subset_Icc (P : StandardMILP m_ineq m_eq n) :
    P.lpFeasibleSet ⊆ Set.Icc P.l P.u :=
  fun _ hx ↦ ⟨hx.2.2.1, hx.2.2.2⟩

/-- The LP-relaxation feasible set `P.lpFeasibleSet` is convex. -/
theorem convex_lpFeasibleSet (P : StandardMILP m_ineq m_eq n) :
    Convex ℝ P.lpFeasibleSet := by
  rw [P.lpFeasibleSet_eq_inter_halfspacePolyhedron]
  exact (((P.ineqMat.convex_halfspacePolyhedron P.ineqRhs).inter
    (P.eqMat.convex_halfspacePolyhedron P.eqRhs)).inter
      ((-P.eqMat).convex_halfspacePolyhedron (-P.eqRhs))).inter (convex_Icc P.l P.u)

/-- The LP-relaxation feasible set `P.lpFeasibleSet` is closed in `n → ℝ`. -/
theorem isClosed_lpFeasibleSet (P : StandardMILP m_ineq m_eq n) :
    IsClosed P.lpFeasibleSet := by
  rw [P.lpFeasibleSet_eq_inter_halfspacePolyhedron]
  exact (((P.ineqMat.isClosed_halfspacePolyhedron P.ineqRhs).inter
    (P.eqMat.isClosed_halfspacePolyhedron P.eqRhs)).inter
      ((-P.eqMat).isClosed_halfspacePolyhedron (-P.eqRhs))).inter isClosed_Icc

/-- Because `Set.Icc P.l P.u` is compact in `n → ℝ`, the closed subset `P.lpFeasibleSet` is
compact. -/
theorem isCompact_lpFeasibleSet (P : StandardMILP m_ineq m_eq n) :
    IsCompact P.lpFeasibleSet := by
  have hbox : Set.Icc P.l P.u = Set.pi Set.univ fun i : n ↦ Set.Icc (P.l i) (P.u i) := by
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  have hcomp : IsCompact (Set.Icc P.l P.u) := by
    rw [hbox]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hcomp.of_isClosed_subset P.isClosed_lpFeasibleSet P.lpFeasibleSet_subset_Icc

/-- The MILP feasible set `P.milpFeasibleSet` is closed in `n → ℝ`. -/
theorem isClosed_milpFeasibleSet (P : StandardMILP m_ineq m_eq n) :
    IsClosed P.milpFeasibleSet :=
  P.isClosed_lpFeasibleSet.inter (isClosed_mixedIntPoints P.intVars)

/-- Because `P.milpFeasibleSet` is a closed subset of the compact LP feasible region
`P.lpFeasibleSet`, `P.milpFeasibleSet` is compact. -/
theorem isCompact_milpFeasibleSet (P : StandardMILP m_ineq m_eq n) :
    IsCompact P.milpFeasibleSet :=
  P.isCompact_lpFeasibleSet.of_isClosed_subset P.isClosed_milpFeasibleSet
    P.milpFeasibleSet_subset_lpFeasibleSet

/-- **Existence of a global LP-relaxation optimum.** Whenever `P.lpFeasibleSet` is nonempty, the
continuous linear objective `P.objective` attains its global minimum on `P.lpFeasibleSet`. -/
theorem exists_isMinOn_lpFeasibleSet (P : StandardMILP m_ineq m_eq n)
    (hne : P.lpFeasibleSet.Nonempty) :
    ∃ x_star ∈ P.lpFeasibleSet, IsMinOn P.objective P.lpFeasibleSet x_star :=
  P.isCompact_lpFeasibleSet.exists_isMinOn hne P.continuous_objective.continuousOn

/-- **Existence of a global MILP optimum.** Whenever
`P.milpFeasibleSet` is nonempty, `P.objective` attains its global minimum on `P.milpFeasibleSet`
because `P.milpFeasibleSet` is a nonempty compact subset of `n → ℝ` (enforced by the finite box
bounds `l ≤ x ≤ u` and closedness of `mixedIntPoints P.intVars`). -/
theorem exists_isMinOn_milpFeasibleSet (P : StandardMILP m_ineq m_eq n)
    (hne : P.milpFeasibleSet.Nonempty) :
    ∃ x_star ∈ P.milpFeasibleSet, IsMinOn P.objective P.milpFeasibleSet x_star :=
  P.isCompact_milpFeasibleSet.exists_isMinOn hne P.continuous_objective.continuousOn

/-- **LP relaxation lower bound.** Any LP-optimal solution `x_lp` on `P.lpFeasibleSet` achieves an
objective value less than or equal to the objective value of every MILP-feasible vector
`x_milp ∈ P.milpFeasibleSet`. -/
theorem lp_objective_le_milp_objective (P : StandardMILP m_ineq m_eq n)
    {x_lp x_milp : n → ℝ} (hx_lp : IsMinOn P.objective P.lpFeasibleSet x_lp)
    (hx_milp : x_milp ∈ P.milpFeasibleSet) :
    P.objective x_lp ≤ P.objective x_milp :=
  hx_lp (P.milpFeasibleSet_subset_lpFeasibleSet hx_milp)

end FeasibleAndOptimal

end StandardMILP

/-! ### 2. Pipe Headloss Equations and Nodal Mass Balance (Subsections 2.1.1–2.1.2) -/

section PipeAndMassBalance

/-- Signed quadratic Darcy–Weisbach pipe headloss characteristic `R * |q| * q`
(`\label{subsubsec:pipe_headlosses}`, Eq. (3)). -/
def pipeHeadlossChar (R q : ℝ) : ℝ :=
  R * |q| * q

/-- Definitional equality for `pipeHeadlossChar`. -/
lemma pipeHeadlossChar_def (R q : ℝ) :
    pipeHeadlossChar R q = R * |q| * q :=
  rfl

@[simp, grind =]
lemma pipeHeadlossChar_zero (R : ℝ) :
    pipeHeadlossChar R 0 = 0 := by
  simp [pipeHeadlossChar_def]

/-- Odd symmetry of the pipe headloss characteristic around the origin:
`pipeHeadlossChar R (-q) = -pipeHeadlossChar R q`. -/
@[simp, grind =]
theorem pipeHeadlossChar_neg (R q : ℝ) :
    pipeHeadlossChar R (-q) = -pipeHeadlossChar R q := by
  simp only [pipeHeadlossChar_def, abs_neg]
  ring

/-- For nonnegative flow `0 ≤ q`, `pipeHeadlossChar R q = R * q ^ 2`. -/
theorem pipeHeadlossChar_of_nonneg (R : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    pipeHeadlossChar R q = R * q ^ 2 := by
  rw [pipeHeadlossChar_def, abs_of_nonneg hq]
  ring

/-- For nonpositive flow `q ≤ 0`, `pipeHeadlossChar R q = -R * q ^ 2`. -/
theorem pipeHeadlossChar_of_nonpos (R : ℝ) {q : ℝ} (hq : q ≤ 0) :
    pipeHeadlossChar R q = -R * q ^ 2 := by
  rw [pipeHeadlossChar_def, abs_of_nonpos hq]
  ring

/-- For positive hydraulic resistance `0 < R`, `pipeHeadlossChar R` is strictly increasing on
`ℝ`. -/
theorem strictMono_pipeHeadlossChar {R : ℝ} (hR : 0 < R) :
    StrictMono (pipeHeadlossChar R) := by
  intro q₁ q₂ hlt
  simp only [pipeHeadlossChar_def]
  have hmul : |q₁| * q₁ < |q₂| * q₂ := by
    rcases le_or_gt 0 q₁ with h1 | h1 <;> rcases le_or_gt 0 q₂ with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]
      nlinarith
    · linarith
    · rw [abs_of_neg h1, abs_of_nonneg h2]
      nlinarith
    · rw [abs_of_neg h1, abs_of_neg h2]
      nlinarith
  nlinarith

/-- `pipeHeadlossChar R` is continuous on `ℝ`. -/
theorem continuous_pipeHeadlossChar (R : ℝ) :
    Continuous (pipeHeadlossChar R) := by
  unfold pipeHeadlossChar
  exact (continuous_const.mul continuous_abs).mul continuous_id

/-- Everywhere differentiability of `pipeHeadlossChar R`: at every flow `q : ℝ` (including `q = 0`),
`pipeHeadlossChar R` has derivative `2 * R * |q|`. -/
theorem hasDerivAt_pipeHeadlossChar (R q : ℝ) :
    HasDerivAt (pipeHeadlossChar R) (2 * R * |q|) q := by
  rcases lt_trichotomy q 0 with hneg | rfl | hpos
  · have hquad : HasDerivAt (fun x : ℝ ↦ -R * x ^ 2) (2 * R * |q|) q := by
      convert (hasDerivAt_pow 2 q).const_mul (-R) using 1
      rw [abs_of_neg hneg]
      ring
    refine hquad.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hneg] with x hx
    exact pipeHeadlossChar_of_nonpos R (le_of_lt hx)
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hsl : ∀ t : ℝ, t ≠ 0 →
        t⁻¹ • (pipeHeadlossChar R (0 + t) - pipeHeadlossChar R 0) = R * |t| := by
      intro t ht
      rw [zero_add, pipeHeadlossChar_zero, sub_zero, pipeHeadlossChar_def, smul_eq_mul]
      field_simp
    have hcont : Filter.Tendsto (fun t : ℝ ↦ R * |t|) (nhds 0) (nhds 0) := by
      have hc : Continuous (fun t : ℝ ↦ R * |t|) := continuous_const.mul continuous_abs
      simpa using hc.tendsto 0
    exact (hcont.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hsl t ht).symm)
  · have hquad : HasDerivAt (fun x : ℝ ↦ R * x ^ 2) (2 * R * |q|) q := by
      convert (hasDerivAt_pow 2 q).const_mul R using 1
      rw [abs_of_pos hpos]
      ring
    refine hquad.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hpos] with x hx
    exact pipeHeadlossChar_of_nonneg R (le_of_lt hx)

/-- Connection-node incidence submatrix `Λ_c ∈ ℝ^{V_c × E}` extracted from the full directed
node-element incidence matrix on `V_c ⊕ V_f`. -/
def connIncidence {V_c V_f E : Type*} [DecidableEq V_c] [DecidableEq V_f]
    (fromNode toNode : E → V_c ⊕ V_f) : Matrix V_c E ℝ :=
  Matrix.of fun v e ↦ ElectricalNetwork.directedIncidenceMatrix fromNode toNode (Sum.inl v) e

/-- Definitional equality for `connIncidence`. -/
lemma connIncidence_def {V_c V_f E : Type*} [DecidableEq V_c] [DecidableEq V_f]
    (fromNode toNode : E → V_c ⊕ V_f) :
    connIncidence fromNode toNode =
      Matrix.of fun v e ↦
        ElectricalNetwork.directedIncidenceMatrix fromNode toNode (Sum.inl v) e :=
  rfl

@[simp, grind =]
lemma connIncidence_apply {V_c V_f E : Type*} [DecidableEq V_c] [DecidableEq V_f]
    (fromNode toNode : E → V_c ⊕ V_f) (v : V_c) (e : E) :
    connIncidence fromNode toNode v e =
      ElectricalNetwork.directedIncidenceMatrix fromNode toNode (Sum.inl v) e :=
  rfl

/-- Fixed-head node incidence submatrix `Λ_f ∈ ℝ^{V_f × E}` (for tanks and reservoirs) extracted
from the full directed node-element incidence matrix on `V_c ⊕ V_f`. -/
def fixedIncidence {V_c V_f E : Type*} [DecidableEq V_c] [DecidableEq V_f]
    (fromNode toNode : E → V_c ⊕ V_f) : Matrix V_f E ℝ :=
  Matrix.of fun v e ↦ ElectricalNetwork.directedIncidenceMatrix fromNode toNode (Sum.inr v) e

/-- Definitional equality for `fixedIncidence`. -/
lemma fixedIncidence_def {V_c V_f E : Type*} [DecidableEq V_c] [DecidableEq V_f]
    (fromNode toNode : E → V_c ⊕ V_f) :
    fixedIncidence fromNode toNode =
      Matrix.of fun v e ↦
        ElectricalNetwork.directedIncidenceMatrix fromNode toNode (Sum.inr v) e :=
  rfl

@[simp, grind =]
lemma fixedIncidence_apply {V_c V_f E : Type*} [DecidableEq V_c] [DecidableEq V_f]
    (fromNode toNode : E → V_c ⊕ V_f) (v : V_f) (e : E) :
    fixedIncidence fromNode toNode v e =
      ElectricalNetwork.directedIncidenceMatrix fromNode toNode (Sum.inr v) e :=
  rfl

/-- Combined nodal head vector `V_c ⊕ V_f → ℝ` formed from connection-node heads `h_c : V_c → ℝ`
and fixed-node heads `h_f : V_f → ℝ`. -/
def nodeHead {V_c V_f : Type*} (h_c : V_c → ℝ) (h_f : V_f → ℝ) : V_c ⊕ V_f → ℝ :=
  Sum.elim h_c h_f

/-- Definitional equality for `nodeHead`. -/
lemma nodeHead_def {V_c V_f : Type*} (h_c : V_c → ℝ) (h_f : V_f → ℝ) :
    nodeHead h_c h_f = Sum.elim h_c h_f :=
  rfl

@[simp, grind =]
lemma nodeHead_inl {V_c V_f : Type*} (h_c : V_c → ℝ) (h_f : V_f → ℝ) (v : V_c) :
    nodeHead h_c h_f (Sum.inl v) = h_c v :=
  rfl

@[simp, grind =]
lemma nodeHead_inr {V_c V_f : Type*} (h_c : V_c → ℝ) (h_f : V_f → ℝ) (v : V_f) :
    nodeHead h_c h_f (Sum.inr v) = h_f v :=
  rfl

/-- **Partitioned transpose incidence identity.** Summing the transpose actions of `connIncidence`
on `h_c` and `fixedIncidence` on `h_f` computes the downstream-minus-upstream head difference
`nodeHead h_c h_f (toNode e) - nodeHead h_c h_f (fromNode e)` across every link `e`. -/
theorem connIncidence_transpose_add_fixedIncidence_transpose_apply
    {V_c V_f E : Type*} [DecidableEq V_c] [DecidableEq V_f] [Fintype V_c] [Fintype V_f]
    (fromNode toNode : E → V_c ⊕ V_f) (h_c : V_c → ℝ) (h_f : V_f → ℝ) (e : E) :
    ((connIncidence fromNode toNode)ᵀ *ᵥ h_c +
      (fixedIncidence fromNode toNode)ᵀ *ᵥ h_f) e =
      nodeHead h_c h_f (toNode e) - nodeHead h_c h_f (fromNode e) := by
  rw [← ElectricalNetwork.directedIncidenceMatrix_transpose_mulVec_apply
    fromNode toNode (nodeHead h_c h_f) e]
  simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type,
    connIncidence_apply, fixedIncidence_apply, nodeHead_inl, nodeHead_inr]

/-- Vector pipe headloss equation:
`(fun j ↦ pipeHeadlossChar (R j) (q j)) + Λ_cᵀ *ᵥ h_c + Λ_fᵀ *ᵥ h_f = 0`. -/
def IsPipeHeadlossVec {V_c V_f E : Type*} [Fintype V_c] [Fintype V_f]
    (Λ_c : Matrix V_c E ℝ) (Λ_f : Matrix V_f E ℝ)
    (R q : E → ℝ) (h_c : V_c → ℝ) (h_f : V_f → ℝ) : Prop :=
  (fun j ↦ pipeHeadlossChar (R j) (q j)) + Λ_cᵀ *ᵥ h_c + Λ_fᵀ *ᵥ h_f = 0

/-- Definitional equality for `IsPipeHeadlossVec`. -/
lemma isPipeHeadlossVec_def {V_c V_f E : Type*} [Fintype V_c] [Fintype V_f]
    (Λ_c : Matrix V_c E ℝ) (Λ_f : Matrix V_f E ℝ)
    (R q : E → ℝ) (h_c : V_c → ℝ) (h_f : V_f → ℝ) :
    IsPipeHeadlossVec Λ_c Λ_f R q h_c h_f =
      ((fun j ↦ pipeHeadlossChar (R j) (q j)) + Λ_cᵀ *ᵥ h_c + Λ_fᵀ *ᵥ h_f = 0) :=
  rfl

@[simp, grind =]
lemma isPipeHeadlossVec_iff {V_c V_f E : Type*} [Fintype V_c] [Fintype V_f]
    (Λ_c : Matrix V_c E ℝ) (Λ_f : Matrix V_f E ℝ)
    (R q : E → ℝ) (h_c : V_c → ℝ) (h_f : V_f → ℝ) :
    IsPipeHeadlossVec Λ_c Λ_f R q h_c h_f ↔
      (fun j ↦ pipeHeadlossChar (R j) (q j)) + Λ_cᵀ *ᵥ h_c + Λ_fᵀ *ᵥ h_f = 0 :=
  Iff.rfl

/-- Single-pipe headloss equation for pipe `j : E`:
`pipeHeadlossChar (R j) (q j) + (Λ_cᵀ *ᵥ h_c) j + (Λ_fᵀ *ᵥ h_f) j = 0`. -/
def IsPipeHeadlossSingle {V_c V_f E : Type*} [Fintype V_c] [Fintype V_f]
    (Λ_c : Matrix V_c E ℝ) (Λ_f : Matrix V_f E ℝ)
    (R q : E → ℝ) (h_c : V_c → ℝ) (h_f : V_f → ℝ) (j : E) : Prop :=
  pipeHeadlossChar (R j) (q j) + (Λ_cᵀ *ᵥ h_c) j + (Λ_fᵀ *ᵥ h_f) j = 0

/-- Definitional equality for `IsPipeHeadlossSingle`. -/
lemma isPipeHeadlossSingle_def {V_c V_f E : Type*} [Fintype V_c] [Fintype V_f]
    (Λ_c : Matrix V_c E ℝ) (Λ_f : Matrix V_f E ℝ)
    (R q : E → ℝ) (h_c : V_c → ℝ) (h_f : V_f → ℝ) (j : E) :
    IsPipeHeadlossSingle Λ_c Λ_f R q h_c h_f j =
      (pipeHeadlossChar (R j) (q j) + (Λ_cᵀ *ᵥ h_c) j + (Λ_fᵀ *ᵥ h_f) j = 0) :=
  rfl

@[simp, grind =]
lemma isPipeHeadlossSingle_iff {V_c V_f E : Type*} [Fintype V_c] [Fintype V_f]
    (Λ_c : Matrix V_c E ℝ) (Λ_f : Matrix V_f E ℝ)
    (R q : E → ℝ) (h_c : V_c → ℝ) (h_f : V_f → ℝ) (j : E) :
    IsPipeHeadlossSingle Λ_c Λ_f R q h_c h_f j ↔
      pipeHeadlossChar (R j) (q j) + (Λ_cᵀ *ᵥ h_c) j + (Λ_fᵀ *ᵥ h_f) j = 0 :=
  Iff.rfl

/-- Equivalence between `IsPipeHeadlossVec` and the coordinatewise family `IsPipeHeadlossSingle`
across all pipes `j : E`. -/
theorem isPipeHeadlossVec_iff_forall_single {V_c V_f E : Type*} [Fintype V_c] [Fintype V_f]
    (Λ_c : Matrix V_c E ℝ) (Λ_f : Matrix V_f E ℝ)
    (R q : E → ℝ) (h_c : V_c → ℝ) (h_f : V_f → ℝ) :
    IsPipeHeadlossVec Λ_c Λ_f R q h_c h_f ↔
      ∀ j : E, IsPipeHeadlossSingle Λ_c Λ_f R q h_c h_f j := by
  simp [isPipeHeadlossVec_iff, isPipeHeadlossSingle_iff, funext_iff]

/-- **Physical head-drop equivalence for a single pipe.** When `Λ_c` and `Λ_f` are the
partitioned directed incidence matrices of `(fromNode, toNode)`, the single-pipe headloss equation
holds for pipe `j` if and only if upstream head minus downstream head equals `R_j |q_j| q_j`:
`nodeHead h_c h_f (fromNode j) - nodeHead h_c h_f (toNode j) = pipeHeadlossChar (R j) (q j)`. -/
theorem isPipeHeadlossSingle_incidence_iff
    {V_c V_f E : Type*} [DecidableEq V_c] [DecidableEq V_f] [Fintype V_c] [Fintype V_f]
    (fromNode toNode : E → V_c ⊕ V_f) (R q : E → ℝ)
    (h_c : V_c → ℝ) (h_f : V_f → ℝ) (j : E) :
    IsPipeHeadlossSingle (connIncidence fromNode toNode) (fixedIncidence fromNode toNode)
        R q h_c h_f j ↔
      nodeHead h_c h_f (fromNode j) - nodeHead h_c h_f (toNode j) =
        pipeHeadlossChar (R j) (q j) := by
  rw [isPipeHeadlossSingle_iff, add_assoc]
  have htr :=
    connIncidence_transpose_add_fixedIncidence_transpose_apply fromNode toNode h_c h_f j
  rw [Pi.add_apply] at htr
  rw [htr]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Vector pipe headloss characterization on partitioned incidence matrices: `IsPipeHeadlossVec`
holds if and only if upstream-minus-downstream head equals `R_j |q_j| q_j` on every pipe
`j : E`. -/
theorem isPipeHeadlossVec_incidence_iff
    {V_c V_f E : Type*} [DecidableEq V_c] [DecidableEq V_f] [Fintype V_c] [Fintype V_f]
    (fromNode toNode : E → V_c ⊕ V_f) (R q : E → ℝ)
    (h_c : V_c → ℝ) (h_f : V_f → ℝ) :
    IsPipeHeadlossVec (connIncidence fromNode toNode) (fixedIncidence fromNode toNode)
        R q h_c h_f ↔
      ∀ j : E, nodeHead h_c h_f (fromNode j) - nodeHead h_c h_f (toNode j) =
        pipeHeadlossChar (R j) (q j) := by
  rw [isPipeHeadlossVec_iff_forall_single]
  exact forall_congr' fun j ↦
    isPipeHeadlossSingle_incidence_iff fromNode toNode R q h_c h_f j

/-- Nodal mass-balance continuity equation across all time steps:
`∀ k, Λ_c *ᵥ q k - d k = 0`. -/
def IsNodalMassBalance {T V_c E : Type*} [Fintype E]
    (Λ_c : Matrix V_c E ℝ) (q : T → E → ℝ) (d : T → V_c → ℝ) : Prop :=
  ∀ k : T, Λ_c *ᵥ q k - d k = 0

/-- Definitional equality for `IsNodalMassBalance`. -/
lemma isNodalMassBalance_def {T V_c E : Type*} [Fintype E]
    (Λ_c : Matrix V_c E ℝ) (q : T → E → ℝ) (d : T → V_c → ℝ) :
    IsNodalMassBalance Λ_c q d = ∀ k : T, Λ_c *ᵥ q k - d k = 0 :=
  rfl

@[simp, grind =]
lemma isNodalMassBalance_iff {T V_c E : Type*} [Fintype E]
    (Λ_c : Matrix V_c E ℝ) (q : T → E → ℝ) (d : T → V_c → ℝ) :
    IsNodalMassBalance Λ_c q d ↔ ∀ k : T, Λ_c *ᵥ q k = d k :=
  forall_congr' fun _ ↦ sub_eq_zero

/-- **Global network flow conservation across `V_c ⊕ V_f`.** When connection-node mass balance
`IsNodalMassBalance (connIncidence fromNode toNode) q d` holds, at each time step `k` the total net
inflow into fixed-head nodes (tanks and reservoirs) plus total connection-node demand vanishes:
`(∑ v : V_f, (fixedIncidence fromNode toNode *ᵥ q k) v) + (∑ v : V_c, d k v) = 0`. -/
theorem sum_fixedIncidence_mulVec_add_sum_demand_eq_zero
    {T V_c V_f E : Type*} [DecidableEq V_c] [DecidableEq V_f]
    [Fintype V_c] [Fintype V_f] [Fintype E]
    {fromNode toNode : E → V_c ⊕ V_f} {q : T → E → ℝ} {d : T → V_c → ℝ}
    (hmb : IsNodalMassBalance (connIncidence fromNode toNode) q d) (k : T) :
    (∑ v : V_f, (fixedIncidence fromNode toNode *ᵥ q k) v) + (∑ v : V_c, d k v) = 0 := by
  have hglob := ElectricalNetwork.sum_directedIncidenceMatrix_mulVec fromNode toNode (q k)
  rw [Fintype.sum_sum_type] at hglob
  have hconn : ∀ v : V_c,
      (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ q k) (Sum.inl v) = d k v := by
    intro v
    have hdk := congrFun ((isNodalMassBalance_iff _ _ _).mp hmb k) v
    simpa only [mulVec, dotProduct, connIncidence_apply] using hdk
  have hfixed : ∀ v : V_f,
      (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ q k) (Sum.inr v) =
        (fixedIncidence fromNode toNode *ᵥ q k) v := by
    intro v
    simp [mulVec, dotProduct]
  simp only [hconn, hfixed] at hglob
  linarith

end PipeAndMassBalance

/-! ### 3. Ulanicki Cubic Pump Power Consumption (Subsection 2.1.3) -/

section PumpPower

/-- Unit-speed cubic pump power polynomial:
`P(u) = a₃ u³ + a₂ u² + a₁ u + a₀` evaluated at reduced flow `u = q / (n s)`. -/
def unitSpeedPumpPower (a₃ a₂ a₁ a₀ u : ℝ) : ℝ :=
  a₃ * u ^ 3 + a₂ * u ^ 2 + a₁ * u + a₀

/-- Definitional equality for `unitSpeedPumpPower`. -/
lemma unitSpeedPumpPower_def (a₃ a₂ a₁ a₀ u : ℝ) :
    unitSpeedPumpPower a₃ a₂ a₁ a₀ u = a₃ * u ^ 3 + a₂ * u ^ 2 + a₁ * u + a₀ :=
  rfl

@[simp, grind =]
lemma unitSpeedPumpPower_zero (a₃ a₂ a₁ a₀ : ℝ) :
    unitSpeedPumpPower a₃ a₂ a₁ a₀ 0 = a₀ := by
  rw [unitSpeedPumpPower_def]
  ring

/-- Pump-group power consumption scaling law for `n`
identical parallel pumps operating at speed `s` with total group flow `q`:
`P(q, n, s) = n s³ P(q / (n s))`. -/
noncomputable def groupPumpPowerRatio (a₃ a₂ a₁ a₀ q n s : ℝ) : ℝ :=
  n * s ^ 3 * unitSpeedPumpPower a₃ a₂ a₁ a₀ (q / (n * s))

/-- Definitional equality for `groupPumpPowerRatio`. -/
lemma groupPumpPowerRatio_def (a₃ a₂ a₁ a₀ q n s : ℝ) :
    groupPumpPowerRatio a₃ a₂ a₁ a₀ q n s =
      n * s ^ 3 * unitSpeedPumpPower a₃ a₂ a₁ a₀ (q / (n * s)) :=
  rfl

/-- Homogeneous degree-3 bivariate polynomial for a single variable-speed pump (`n = 1` in
`\label{eq:pump_power_consumption_1}`–`\label{eq:pump_power_consumption_2}`):
`P(q, s) = a₃ q³ + a₂ q² s + a₁ q s² + a₀ s³`. -/
def singlePumpPower (a₃ a₂ a₁ a₀ q s : ℝ) : ℝ :=
  a₃ * q ^ 3 + a₂ * q ^ 2 * s + a₁ * q * s ^ 2 + a₀ * s ^ 3

/-- Definitional equality for `singlePumpPower`. -/
lemma singlePumpPower_def (a₃ a₂ a₁ a₀ q s : ℝ) :
    singlePumpPower a₃ a₂ a₁ a₀ q s =
      a₃ * q ^ 3 + a₂ * q ^ 2 * s + a₁ * q * s ^ 2 + a₀ * s ^ 3 :=
  rfl

/-- At zero flow and zero speed, `singlePumpPower` vanishes identically. -/
@[simp, grind =]
theorem singlePumpPower_zero_zero (a₃ a₂ a₁ a₀ : ℝ) :
    singlePumpPower a₃ a₂ a₁ a₀ 0 0 = 0 := by
  rw [singlePumpPower_def]
  ring

/-- At nominal unit speed `s = 1`, `singlePumpPower` reduces to `unitSpeedPumpPower`. -/
@[simp, grind =]
theorem singlePumpPower_one_right (a₃ a₂ a₁ a₀ q : ℝ) :
    singlePumpPower a₃ a₂ a₁ a₀ q 1 = unitSpeedPumpPower a₃ a₂ a₁ a₀ q := by
  rw [singlePumpPower_def, unitSpeedPumpPower_def]
  ring

/-- For a single active pump (`n = 1`) at nonzero speed `s ≠ 0`, `groupPumpPowerRatio` coincides
with the bivariate cubic polynomial `singlePumpPower`. -/
theorem groupPumpPowerRatio_one_eq_singlePumpPower (a₃ a₂ a₁ a₀ q : ℝ) {s : ℝ} (hs : s ≠ 0) :
    groupPumpPowerRatio a₃ a₂ a₁ a₀ q 1 s = singlePumpPower a₃ a₂ a₁ a₀ q s := by
  rw [groupPumpPowerRatio_def, unitSpeedPumpPower_def, singlePumpPower_def]
  field_simp

/-- **Parallel pump power additivity.** For `n ≠ 0`
identical parallel pumps at speed `s ≠ 0`, each carrying individual flow `q₁` (total group flow
`n * q₁`), the group power consumption equals `n` times `singlePumpPower` at `(q₁, s)`. -/
theorem groupPumpPowerRatio_parallel_scaling (a₃ a₂ a₁ a₀ q₁ : ℝ) {n s : ℝ}
    (hn : n ≠ 0) (hs : s ≠ 0) :
    groupPumpPowerRatio a₃ a₂ a₁ a₀ (n * q₁) n s =
      n * singlePumpPower a₃ a₂ a₁ a₀ q₁ s := by
  rw [groupPumpPowerRatio_def, unitSpeedPumpPower_def, singlePumpPower_def]
  field_simp

/-- **Affinity scaling (degree-3 homogeneity) of `singlePumpPower`.** Scaling both flow `q` and
speed `s` by `t` scales pump power consumption by `t ^ 3`. -/
theorem singlePumpPower_smul (a₃ a₂ a₁ a₀ t q s : ℝ) :
    singlePumpPower a₃ a₂ a₁ a₀ (t * q) (t * s) =
      t ^ 3 * singlePumpPower a₃ a₂ a₁ a₀ q s := by
  rw [singlePumpPower_def, singlePumpPower_def]
  ring

/-- Partial derivative of `singlePumpPower` with respect to pump flow `q` at `(q₀, s₀)`. -/
theorem hasDerivAt_singlePumpPower_flow (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    HasDerivAt (fun q : ℝ ↦ singlePumpPower a₃ a₂ a₁ a₀ q s₀)
      (3 * a₃ * q₀ ^ 2 + 2 * a₂ * q₀ * s₀ + a₁ * s₀ ^ 2) q₀ := by
  have h1 : HasDerivAt (fun q : ℝ ↦ a₃ * q ^ 3) (a₃ * (3 * q₀ ^ 2)) q₀ := by
    simpa using (hasDerivAt_pow 3 q₀).const_mul a₃
  have h2 : HasDerivAt (fun q : ℝ ↦ a₂ * s₀ * q ^ 2) (a₂ * s₀ * (2 * q₀ ^ 1)) q₀ :=
    (hasDerivAt_pow 2 q₀).const_mul (a₂ * s₀)
  have h3 : HasDerivAt (fun q : ℝ ↦ a₁ * s₀ ^ 2 * q) (a₁ * s₀ ^ 2 * 1) q₀ :=
    (hasDerivAt_id q₀).const_mul (a₁ * s₀ ^ 2)
  have hsum := ((h1.add h2).add h3).add (hasDerivAt_const q₀ (a₀ * s₀ ^ 3))
  convert hsum using 1
  · ext q; simp only [singlePumpPower_def, Pi.add_apply]; ring
  · ring

/-- Partial derivative of `singlePumpPower` with respect to pump speed `s` at `(q₀, s₀)`. -/
theorem hasDerivAt_singlePumpPower_speed (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ singlePumpPower a₃ a₂ a₁ a₀ q₀ s)
      (a₂ * q₀ ^ 2 + 2 * a₁ * q₀ * s₀ + 3 * a₀ * s₀ ^ 2) s₀ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a₂ * q₀ ^ 2 * s) (a₂ * q₀ ^ 2 * 1) s₀ :=
    (hasDerivAt_id s₀).const_mul (a₂ * q₀ ^ 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ a₁ * q₀ * s ^ 2) (a₁ * q₀ * (2 * s₀ ^ 1)) s₀ :=
    (hasDerivAt_pow 2 s₀).const_mul (a₁ * q₀)
  have h3 : HasDerivAt (fun s : ℝ ↦ a₀ * s ^ 3) (a₀ * (3 * s₀ ^ 2)) s₀ := by
    simpa using (hasDerivAt_pow 3 s₀).const_mul a₀
  have hsum := (((hasDerivAt_const s₀ (a₃ * q₀ ^ 3)).add h1).add h2).add h3
  convert hsum using 1
  · ext s; simp only [singlePumpPower_def, Pi.add_apply]
  · ring

end PumpPower

/-! ### 4. Ulanicki Quadratic Pump Hydraulics (Subsection 2.1.4) -/

section PumpHydraulics

/-- Expanded quadratic pump-group head-gain polynomial:
`H(q, n, s) = A q² + B q n s + C n² s²`. -/
def pumpHeadPoly (A B C q n s : ℝ) : ℝ :=
  A * q ^ 2 + B * q * n * s + C * n ^ 2 * s ^ 2

/-- Definitional equality for `pumpHeadPoly`. -/
lemma pumpHeadPoly_def (A B C q n s : ℝ) :
    pumpHeadPoly A B C q n s = A * q ^ 2 + B * q * n * s + C * n ^ 2 * s ^ 2 :=
  rfl

/-- Single-pump quadratic head characteristic (`n = 1`):
`H(q, s) = A q² + B q s + C s²`. -/
def singlePumpHead (A B C q s : ℝ) : ℝ :=
  A * q ^ 2 + B * q * s + C * s ^ 2

/-- Definitional equality for `singlePumpHead`. -/
lemma singlePumpHead_def (A B C q s : ℝ) :
    singlePumpHead A B C q s = A * q ^ 2 + B * q * s + C * s ^ 2 :=
  rfl

/-- Exact algebraic equivalence between the normalized pump head equation and the polynomial form
whenever `n ≠ 0` and `s ≠ 0`. -/
theorem pumpHead_div_eq_iff_pumpHeadPoly (A B C H q : ℝ) {n s : ℝ}
    (hn : n ≠ 0) (hs : s ≠ 0) :
    H / (n ^ 2 * s ^ 2) = A * (q / (n * s)) ^ 2 + B * (q / (n * s)) + C ↔
      H = pumpHeadPoly A B C q n s := by
  have hns : n ^ 2 * s ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 2 hs)
  rw [div_eq_iff hns, pumpHeadPoly_def]
  have hrhs : (A * (q / (n * s)) ^ 2 + B * (q / (n * s)) + C) * (n ^ 2 * s ^ 2) =
      A * q ^ 2 + B * q * n * s + C * n ^ 2 * s ^ 2 := by
    field_simp
  rw [hrhs]

/-- Specializing `pumpHeadPoly` to a single pump (`n = 1`) yields `singlePumpHead`. -/
@[simp, grind =]
theorem pumpHeadPoly_one (A B C q s : ℝ) :
    pumpHeadPoly A B C q 1 s = singlePumpHead A B C q s := by
  rw [pumpHeadPoly_def, singlePumpHead_def]
  ring

/-- **Affinity scaling (degree-2 homogeneity) of `singlePumpHead`.** Scaling both flow `q` and
speed `s` by `t` scales pump head gain by `t ^ 2`. -/
theorem singlePumpHead_smul (A B C t q s : ℝ) :
    singlePumpHead A B C (t * q) (t * s) = t ^ 2 * singlePumpHead A B C q s := by
  rw [singlePumpHead_def, singlePumpHead_def]
  ring

/-- Shutoff head at zero flow (`q = 0`): `singlePumpHead A B C 0 s = C * s ^ 2`. -/
@[simp, grind =]
theorem singlePumpHead_zero_left (A B C s : ℝ) :
    singlePumpHead A B C 0 s = C * s ^ 2 := by
  rw [singlePumpHead_def]
  ring

/-- For negative leading curvature `A < 0`, the single-pump head characteristic
`q ↦ singlePumpHead A B C q s` is strictly concave on `ℝ`. -/
theorem strictConcaveOn_singlePumpHead {A : ℝ} (hA : A < 0) (B C s : ℝ) :
    StrictConcaveOn ℝ Set.univ (fun q : ℝ ↦ singlePumpHead A B C q s) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [singlePumpHead_def, smul_eq_mul]
  have hdiff :
      A * (a * x + b * y) ^ 2 + B * (a * x + b * y) * s + C * s ^ 2 -
          (a * (A * x ^ 2 + B * x * s + C * s ^ 2) +
            b * (A * y ^ 2 + B * y * s + C * s ^ 2)) =
        (-A) * a * b * (x - y) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  have hpos : 0 < (-A) * a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos (mul_pos (neg_pos.mpr hA) ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith

/-- Positive intercept flow `q_{int}(s)` at which `singlePumpHead A B C q s = 0` for `A < 0`,
`0 < C`, and `0 < s`: `s * (-B - √(B² - 4 A C)) / (2 A)`. -/
noncomputable def pumpInterceptFlow (A B C s : ℝ) : ℝ :=
  s * (-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)

/-- Definitional equality for `pumpInterceptFlow`. -/
lemma pumpInterceptFlow_def (A B C s : ℝ) :
    pumpInterceptFlow A B C s = s * (-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) :=
  rfl

@[simp, grind =]
lemma pumpInterceptFlow_zero (A B C : ℝ) :
    pumpInterceptFlow A B C 0 = 0 := by
  simp [pumpInterceptFlow_def]

/-- When `A < 0` and `0 < C`, `|B| < √(B² - 4 A C)`. -/
private lemma abs_lt_sqrt_discriminant {A C : ℝ} (hA : A < 0) (hC : 0 < C) (B : ℝ) :
    |B| < Real.sqrt (B ^ 2 - 4 * A * C) := by
  rw [← Real.sqrt_sq_eq_abs B]
  exact Real.sqrt_lt_sqrt (sq_nonneg B) (by nlinarith)

/-- For `A < 0`, `0 < C`, and positive speed `0 < s`, the intercept flow `pumpInterceptFlow A B C s`
is strictly positive. -/
theorem pumpInterceptFlow_pos {A B C s : ℝ} (hA : A < 0) (hC : 0 < C) (hs : 0 < s) :
    0 < pumpInterceptFlow A B C s := by
  rw [pumpInterceptFlow_def]
  have hsqrt : |B| < Real.sqrt (B ^ 2 - 4 * A * C) := abs_lt_sqrt_discriminant hA hC B
  have hnum : s * (-B - Real.sqrt (B ^ 2 - 4 * A * C)) < 0 :=
    mul_neg_of_pos_of_neg hs (by linarith [neg_le_abs B])
  exact div_pos_of_neg_of_neg hnum (by linarith)

/-- Exact root factorization of `singlePumpHead A B C q s` when `A ≠ 0` and `0 ≤ B² - 4 A C`. -/
private lemma singlePumpHead_eq_mul_roots {A B C : ℝ} (hA : A ≠ 0)
    (hdisc : 0 ≤ B ^ 2 - 4 * A * C) (q s : ℝ) :
    singlePumpHead A B C q s =
      A * (q - s * (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)) *
        (q - pumpInterceptFlow A B C s) := by
  rw [singlePumpHead_def, pumpInterceptFlow_def]
  set r := Real.sqrt (B ^ 2 - 4 * A * C)
  have hr : (-B + r) * (-B - r) = 4 * A * C := by
    linear_combination -(Real.sq_sqrt hdisc)
  let u : ℝ := s * (-B + r) / (2 * A)
  let v : ℝ := s * (-B - r) / (2 * A)
  have hsum : B * s = -(A * (u + v)) := by
    dsimp only [u, v]
    field_simp
    ring
  have hprod : C * s ^ 2 = A * (u * v) := by
    symm
    calc
      A * (u * v) = s ^ 2 * ((-B + r) * (-B - r)) / (4 * A) := by
        dsimp only [u, v]
        field_simp
        ring
      _ = s ^ 2 * (4 * A * C) / (4 * A) := by rw [hr]
      _ = C * s ^ 2 := by field_simp
  calc
    A * q ^ 2 + B * q * s + C * s ^ 2 =
        A * q ^ 2 + (B * s) * q + C * s ^ 2 := by ring
    _ = A * q ^ 2 + -(A * (u + v)) * q + A * (u * v) := by rw [hsum, hprod]
    _ = A * (q - u) * (q - v) := by ring

/-- Evaluating `singlePumpHead` at `pumpInterceptFlow A B C s` yields zero head gain (`H = 0`). -/
theorem singlePumpHead_pumpInterceptFlow {A B C : ℝ} (hA : A < 0) (hC : 0 < C) (s : ℝ) :
    singlePumpHead A B C (pumpInterceptFlow A B C s) s = 0 := by
  rw [singlePumpHead_eq_mul_roots hA.ne (by nlinarith [sq_nonneg B]), sub_self, mul_zero]

/-- Linear scaling of the intercept flow with pump speed `s`:
`pumpInterceptFlow A B C (t * s) = t * pumpInterceptFlow A B C s`. -/
theorem pumpInterceptFlow_smul (A B C t s : ℝ) :
    pumpInterceptFlow A B C (t * s) = t * pumpInterceptFlow A B C s := by
  rw [pumpInterceptFlow_def, pumpInterceptFlow_def]
  ring

/-- Throughout the operating flow interval `q ∈ [0, pumpInterceptFlow A B C s)` at positive speed
`0 < s` (with `A < 0` and `0 < C`), the pump head gain `singlePumpHead A B C q s` is strictly
positive. -/
theorem singlePumpHead_pos_of_mem_Ico {A B C q s : ℝ}
    (hA : A < 0) (hC : 0 < C) (hs : 0 < s) (hq0 : 0 ≤ q)
    (hq1 : q < pumpInterceptFlow A B C s) :
    0 < singlePumpHead A B C q s := by
  rw [singlePumpHead_eq_mul_roots hA.ne (by nlinarith [sq_nonneg B])]
  have hsqrt : |B| < Real.sqrt (B ^ 2 - 4 * A * C) := abs_lt_sqrt_discriminant hA hC B
  have hr₁_neg : s * (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) < 0 :=
    div_neg_of_pos_of_neg (mul_pos hs (by linarith [le_abs_self B])) (by linarith)
  have hfac₁ : 0 < q - s * (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by linarith
  have hfac₂ : q - pumpInterceptFlow A B C s < 0 := sub_neg.mpr hq1
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hA hfac₁) hfac₂

/-- **Uniqueness of the nonnegative intercept flow.** When `A < 0`, `0 < C`, and `0 < s`, a
nonnegative flow `0 ≤ q` satisfies `singlePumpHead A B C q s = 0` if and only if
`q = pumpInterceptFlow A B C s`. -/
theorem singlePumpHead_eq_zero_iff_eq_pumpInterceptFlow {A B C q s : ℝ}
    (hA : A < 0) (hC : 0 < C) (hs : 0 < s) (hq0 : 0 ≤ q) :
    singlePumpHead A B C q s = 0 ↔ q = pumpInterceptFlow A B C s := by
  rw [singlePumpHead_eq_mul_roots hA.ne (by nlinarith [sq_nonneg B])]
  have hsqrt : |B| < Real.sqrt (B ^ 2 - 4 * A * C) := abs_lt_sqrt_discriminant hA hC B
  have hr₁_neg : s * (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) < 0 :=
    div_neg_of_pos_of_neg (mul_pos hs (by linarith [le_abs_self B])) (by linarith)
  have hne₁ : A * (q - s * (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)) ≠ 0 :=
    mul_ne_zero hA.ne (by linarith)
  rw [mul_eq_zero, or_iff_right hne₁, sub_eq_zero]

end PumpHydraulics

/-! ### 5. Discrete-Time Tank Mass-Balance Model (Subsection 2.1.5) -/

section TankDynamics

/-- Discrete-time backward finite-difference tank mass-balance and initial-condition system over a
horizon of `K > 0` steps:
`h_t ⟨0, hK⟩ - h_init = 0` and
`h_t k - h_t ⟨k.val - 1, _⟩ - (1 / A_t) * q_t k = 0` for all `k : Fin K` with `0 < k.val`. -/
def IsTankDynamics {K : ℕ} (hK : 0 < K) (A_t h_init : ℝ) (h_t q_t : Fin K → ℝ) : Prop :=
  (h_t ⟨0, hK⟩ - h_init = 0) ∧
    ∀ (k : Fin K) (hk : 0 < k.val),
      h_t k - h_t ⟨k.val - 1, by omega⟩ - (1 / A_t) * q_t k = 0

/-- Definitional equality for `IsTankDynamics`. -/
lemma isTankDynamics_def {K : ℕ} (hK : 0 < K) (A_t h_init : ℝ) (h_t q_t : Fin K → ℝ) :
    IsTankDynamics hK A_t h_init h_t q_t =
      ((h_t ⟨0, hK⟩ - h_init = 0) ∧
        ∀ (k : Fin K) (hk : 0 < k.val),
          h_t k - h_t ⟨k.val - 1, by omega⟩ - (1 / A_t) * q_t k = 0) :=
  rfl

@[simp, grind =]
lemma isTankDynamics_iff {K : ℕ} (hK : 0 < K) (A_t h_init : ℝ) (h_t q_t : Fin K → ℝ) :
    IsTankDynamics hK A_t h_init h_t q_t ↔
      h_t ⟨0, hK⟩ = h_init ∧
        ∀ (k : Fin K) (hk : 0 < k.val),
          h_t k = h_t ⟨k.val - 1, by omega⟩ + (1 / A_t) * q_t k := by
  rw [isTankDynamics_def, sub_eq_zero]
  refine and_congr_right' (forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_)
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit cumulative-inflow solution trajectory for tank head over `Fin K`:
`h_init + (1 / A_t) * ∑ m ∈ {m | 0 < m.val ∧ m ≤ k}, q_t m`. -/
noncomputable def tankHeadTrajectory {K : ℕ} (A_t h_init : ℝ) (q_t : Fin K → ℝ) (k : Fin K) : ℝ :=
  h_init + (1 / A_t) * ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ 0 < m.val ∧ m ≤ k), q_t m

/-- Definitional equality for `tankHeadTrajectory`. -/
lemma tankHeadTrajectory_def {K : ℕ} (A_t h_init : ℝ) (q_t : Fin K → ℝ) :
    tankHeadTrajectory A_t h_init q_t = fun k ↦
      h_init + (1 / A_t) * ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ 0 < m.val ∧ m ≤ k), q_t m :=
  rfl

@[simp, grind =]
lemma tankHeadTrajectory_apply {K : ℕ} (A_t h_init : ℝ) (q_t : Fin K → ℝ) (k : Fin K) :
    tankHeadTrajectory A_t h_init q_t k =
      h_init + (1 / A_t) * ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ 0 < m.val ∧ m ≤ k), q_t m :=
  rfl

/-- `tankHeadTrajectory A_t h_init q_t` satisfies the discrete-time tank mass-balance equations
`IsTankDynamics hK A_t h_init` for every horizon `K > 0` and net flow profile `q_t`. -/
theorem isTankDynamics_tankHeadTrajectory {K : ℕ} (hK : 0 < K) (A_t h_init : ℝ)
    (q_t : Fin K → ℝ) :
    IsTankDynamics hK A_t h_init (tankHeadTrajectory A_t h_init q_t) q_t := by
  rw [isTankDynamics_iff]
  constructor
  · have hemp :
        Finset.univ.filter (fun m : Fin K ↦ 0 < m.val ∧ m ≤ ⟨0, hK⟩) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Finset.notMem_empty,
        iff_false]
      omega
    simp [hemp]
  · intro k hk
    let k_prev : Fin K := ⟨k.val - 1, by omega⟩
    have hnotMem :
        k ∉ Finset.univ.filter (fun m : Fin K ↦ 0 < m.val ∧ m ≤ k_prev) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, k_prev]
      omega
    have hins :
        Finset.univ.filter (fun m : Fin K ↦ 0 < m.val ∧ m ≤ k) =
          insert k (Finset.univ.filter (fun m : Fin K ↦ 0 < m.val ∧ m ≤ k_prev)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.le_def, k_prev]
      omega
    simp only [tankHeadTrajectory_apply]
    change h_init + (1 / A_t) *
        ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ 0 < m.val ∧ m ≤ k), q_t m =
      (h_init + (1 / A_t) *
        ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ 0 < m.val ∧ m ≤ k_prev), q_t m) +
        (1 / A_t) * q_t k
    rw [hins, Finset.sum_insert hnotMem]
    ring

/-- **Existence and uniqueness of discrete-time tank head trajectories.** A head profile
`h_t : Fin K → ℝ` satisfies `IsTankDynamics hK A_t h_init h_t q_t` if and only if
`h_t = tankHeadTrajectory A_t h_init q_t`. -/
theorem isTankDynamics_iff_eq_tankHeadTrajectory {K : ℕ} (hK : 0 < K) (A_t h_init : ℝ)
    (h_t q_t : Fin K → ℝ) :
    IsTankDynamics hK A_t h_init h_t q_t ↔ h_t = tankHeadTrajectory A_t h_init q_t := by
  refine ⟨fun hdyn ↦ ?_, fun h ↦ h ▸ isTankDynamics_tankHeadTrajectory hK A_t h_init q_t⟩
  have htraj := (isTankDynamics_iff hK A_t h_init _ q_t).mp
    (isTankDynamics_tankHeadTrajectory hK A_t h_init q_t)
  obtain ⟨h0, hstep⟩ := (isTankDynamics_iff hK A_t h_init h_t q_t).mp hdyn
  have hind : ∀ (n : ℕ) (hn : n < K),
      h_t ⟨n, hn⟩ = tankHeadTrajectory A_t h_init q_t ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact h0.trans htraj.1.symm
    | succ m ih =>
      intro hm
      have hpos : 0 < (⟨m + 1, hm⟩ : Fin K).val := Nat.succ_pos m
      have hprev : (⟨(⟨m + 1, hm⟩ : Fin K).val - 1, by omega⟩ : Fin K) = ⟨m, by omega⟩ := rfl
      rw [hstep ⟨m + 1, hm⟩ hpos, htraj.2 ⟨m + 1, hm⟩ hpos, hprev, ih (by omega)]
  ext ⟨n, hn⟩
  exact hind n hn

/-- **Terminal-minus-initial tank head identity.** Under `IsTankDynamics`, the net tank level change
between the initial step `0` and the terminal step `K - 1` equals `(1 / A_t)` times the cumulative
inflow across steps `1, …, K - 1`. -/
theorem IsTankDynamics.last_sub_first {K : ℕ} {hK : 0 < K} {A_t h_init : ℝ}
    {h_t q_t : Fin K → ℝ} (hdyn : IsTankDynamics hK A_t h_init h_t q_t) :
    h_t ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - h_t ⟨0, hK⟩ =
      (1 / A_t) * ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ 0 < m.val), q_t m := by
  have heq := (isTankDynamics_iff_eq_tankHeadTrajectory hK A_t h_init h_t q_t).mp hdyn
  have h0 : h_t ⟨0, hK⟩ = h_init := ((isTankDynamics_iff hK A_t h_init h_t q_t).mp hdyn).1
  rw [h0, heq, tankHeadTrajectory_apply]
  have hfin :
      Finset.univ.filter (fun m : Fin K ↦ 0 < m.val ∧ m ≤ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩) =
        Finset.univ.filter (fun m : Fin K ↦ 0 < m.val) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    have hm : m.val < K := m.isLt
    omega
  rw [hfin]
  ring

/-- Cross-sectional surface area `π (D_t / 2)²` of a cylindrical storage tank of diameter `D_t`
(`\label{subsubsec:tank_model}` and Section 3). -/
noncomputable def cylindricalTankArea (D_t : ℝ) : ℝ :=
  Real.pi * (D_t / 2) ^ 2

/-- Definitional equality for `cylindricalTankArea`. -/
lemma cylindricalTankArea_def (D_t : ℝ) :
    cylindricalTankArea D_t = Real.pi * (D_t / 2) ^ 2 :=
  rfl

@[simp, grind =]
lemma cylindricalTankArea_zero :
    cylindricalTankArea 0 = 0 := by
  simp [cylindricalTankArea_def]

/-- Every cylindrical tank with positive diameter `0 < D_t` has strictly positive cross-sectional
area `0 < cylindricalTankArea D_t`. -/
theorem cylindricalTankArea_pos {D_t : ℝ} (hD : 0 < D_t) :
    0 < cylindricalTankArea D_t := by
  rw [cylindricalTankArea_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

end TankDynamics

/-! ### 6. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete binary `StandardMILP` witness (`n = Fin 2`, continuous flow `x 0` and binary pump
status `x 1`) with nonempty `milpFeasibleSet`, attaining its global minimum at `![1, 1]` with
strictly smaller LP-relaxation minimum at `![1, 1 / 2]`. -/
theorem standardMILP_binary_witness :
    let P : StandardMILP (Fin 1) (Fin 1) (Fin 2) :=
      { c := ![1, 2]
        ineqMat := Matrix.of fun _ ↦ ![1, -2]
        ineqRhs := ![0]
        eqMat := Matrix.of fun _ ↦ ![1, 0]
        eqRhs := ![1]
        l := ![0, 0]
        u := ![2, 1]
        intVars := {1} }
    ![1, 1] ∈ P.milpFeasibleSet ∧
      IsMinOn P.objective P.milpFeasibleSet ![1, 1] ∧
      ![1, 1 / 2] ∈ P.lpFeasibleSet ∧
      P.objective ![1, 1 / 2] < P.objective ![1, 1] := by
  intro P
  have hmem_milp : (![1, 1] : Fin 2 → ℝ) ∈ P.milpFeasibleSet := by
    rw [StandardMILP.mem_milpFeasibleSet_iff, StandardMILP.isMILPFeasible_iff_forall_intVars,
      StandardMILP.isLPFeasible_iff]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i; fin_cases i; simp [P, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i; simp [P, mulVec, dotProduct, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [P]
    · intro i; fin_cases i <;> norm_num [P]
    · intro i hi
      rw [Set.mem_singleton_iff] at hi
      subst hi
      exact ⟨1, by simp⟩
  have hmin : IsMinOn P.objective P.milpFeasibleSet ![1, 1] := by
    intro x hx
    rw [StandardMILP.mem_milpFeasibleSet_iff] at hx
    have hbin : Optimization.IsBinary (x 1) :=
      hx.isBinary_of_bounds (Set.mem_singleton 1) (by simp [P]) (by simp [P])
    have hx0 : x 0 = 1 := by
      have heq := congrFun hx.1.2.1 0
      simpa [P, mulVec, dotProduct, Fin.sum_univ_two] using heq
    have hineq : x 0 - 2 * x 1 ≤ 0 := by
      have hi := hx.1.1 0
      simpa [P, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using hi
    rcases (Optimization.isBinary_iff (x 1)).mp hbin with hx1 | hx1
    · linarith
    · simp [P, StandardMILP.objective_apply, dotProduct, Fin.sum_univ_two, hx0, hx1]
  have hmem_lp : (![1, 1 / 2] : Fin 2 → ℝ) ∈ P.lpFeasibleSet := by
    rw [StandardMILP.mem_lpFeasibleSet_iff, StandardMILP.isLPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i; simp [P, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i; simp [P, mulVec, dotProduct, Fin.sum_univ_two]
    · intro i; fin_cases i <;> norm_num [P]
    · intro i; fin_cases i <;> norm_num [P]
  have hgap : P.objective ![1, 1 / 2] < P.objective ![1, 1] := by
    simp [P, StandardMILP.objective_apply, dotProduct, Fin.sum_univ_two]
  exact ⟨hmem_milp, hmin, hmem_lp, hgap⟩

/-- Concrete single-junction, reservoir-and-tank hydraulic witness (`V_c = Fin 1`, `V_f = Fin 2`,
`E = Fin 2`, `K = 3`) simultaneously instantiating partitioned incidence matrices,
`IsPipeHeadlossVec`, `IsNodalMassBalance`, global flow conservation, positive Ulanicki pump head on
`[0, q_int)`, positive cylindrical tank area, and `IsTankDynamics`. -/
theorem oneTankNetwork_hydraulics_witness :
    let fromNode : Fin 2 → Fin 1 ⊕ Fin 2 := ![Sum.inr 0, Sum.inl 0]
    let toNode : Fin 2 → Fin 1 ⊕ Fin 2 := ![Sum.inl 0, Sum.inr 1]
    let R : Fin 2 → ℝ := ![2, 3]
    let q : Fin 3 → Fin 2 → ℝ := fun _ ↦ ![2, 1]
    let d : Fin 3 → Fin 1 → ℝ := fun _ ↦ ![1]
    let h_c : Fin 1 → ℝ := ![12]
    let h_f : Fin 2 → ℝ := ![20, 9]
    let A_t : ℝ := cylindricalTankArea 15
    let q_t : Fin 3 → ℝ := fun k ↦ (fixedIncidence fromNode toNode *ᵥ q k) 1
    let h_t : Fin 3 → ℝ := tankHeadTrajectory A_t 230 q_t
    IsPipeHeadlossVec (connIncidence fromNode toNode) (fixedIncidence fromNode toNode)
        R (q 0) h_c h_f ∧
      IsNodalMassBalance (connIncidence fromNode toNode) q d ∧
      0 < A_t ∧
      IsTankDynamics (by decide : 0 < 3) A_t 230 h_t q_t ∧
      0 < singlePumpHead (-1) 0 25 3 1 ∧
      (3 : ℝ) < pumpInterceptFlow (-1) 0 25 1 := by
  intro fromNode toNode R q d h_c h_f A_t q_t h_t
  have hpipe : IsPipeHeadlossVec (connIncidence fromNode toNode) (fixedIncidence fromNode toNode)
      R (q 0) h_c h_f := by
    rw [isPipeHeadlossVec_incidence_iff]
    intro j
    fin_cases j <;>
      simp [fromNode, toNode, R, q, h_c, h_f, pipeHeadlossChar_def] <;> norm_num
  have hmb : IsNodalMassBalance (connIncidence fromNode toNode) q d := by
    rw [isNodalMassBalance_iff]
    intro k
    ext v
    fin_cases v
    simp [mulVec, dotProduct, Fin.sum_univ_two, fromNode, toNode, q, d]
    norm_num
  have hAt : 0 < A_t := cylindricalTankArea_pos (by norm_num : (0 : ℝ) < 15)
  have hqint : pumpInterceptFlow (-1) 0 25 1 = 5 := by
    rw [pumpInterceptFlow_def,
      show (0 : ℝ) ^ 2 - 4 * (-1) * 25 = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hlt : (3 : ℝ) < pumpInterceptFlow (-1) 0 25 1 := by linarith
  have hhead : 0 < singlePumpHead (-1) 0 25 3 1 :=
    singlePumpHead_pos_of_mem_Ico (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlt
  exact ⟨hpipe, hmb, hAt, isTankDynamics_tankHeadTrajectory (by decide) A_t 230 q_t, hhead, hlt⟩

end Witnesses

end Papers.arxiv_2309_04715
