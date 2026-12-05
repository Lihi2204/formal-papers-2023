module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadan Kulturel-Konak, Abdullah Konak,
   "Designing Facilities to Improve Flexibility: Zone-based Dynamic Facility Layout with
   Embedded Input/Output Points", arXiv:2309.02453, https://arxiv.org/abs/2309.02453. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02453.RectanglePacking
public import Papers.arxiv_2309_02453.HyperbolicAreaEnvelope
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zone-based Dynamic Facility Layout Problem (ZDFLP) MIP Formulation

Formalization of the mixed-integer programming (MIP) formulation for the unequal-area Zone-based
Dynamic Facility Layout Problem with embedded input/output (I/O) points, flexible zones, and
polyhedral hyperbolic-area outer approximation.

## Main declarations

- **Coordinate indices**: `Axis`, `CardinalDir`, `prevPeriod`.
- **Instance and decision-variable structures**: `ZDFLPInstance`, `IsWellFormedInstance`,
  `bigMLowerBoundSufficient`, `ZDFLPSolution`.
- **Objective components**: `materialHandlingCost`, `fixedDeptRelayoutCost`,
  `varDeptRelayoutCost`, `zoneRelayoutCost`, `totalCost`.
- **MIP constraint predicates**: `IsBinaryVars`, `ZoneNonOverlap`, `DeptZoneAssignAndOrder`,
  `DeptInZoneBounds`, `ZoneRelocTrack`, `DeptShapeBounds`, `IORectilinearDistAndPos`,
  `DeptRelocTrack`, `DeptAreaOuterApprox`, `IsFeasible`, `IsFeasibleExactArea`.
- **Geometric and optimization theorems**:
  - `ZoneNonOverlap.isAxisParallelRectPacking` and `isAxisParallelRectPacking_to_zoneNonOverlap`:
    exact connection between zone non-overlap constraints and
    `EuclideanGeometry.IsAxisParallelRectPacking`.
  - `existsUnique_deptZone`, `assignedZone`, `sameZone_dept_separated`,
    `diffZone_dept_separated`, `IsFeasible.deptRectPacking`, `IsFeasible.sum_deptArea_le`, and
    `IsFeasibleExactArea.sum_minArea_le`: unique department-to-zone assignment, intra- and
    inter-zone non-overlap, full department packing inside `[0, L^x] × [0, L^y]`, and total
    area bounds.
  - `ioCoord_center_of_xZone`, `ioCoord_center_of_yZone`, `ioCoord_mem_deptBox`: centerline and
    box-containment properties of embedded I/O coordinates.
  - `ZoneRelocTrack.eq_prev_of_zero`, `DeptRelocTrack.center_eq_prev_of_zero`,
    `DeptRelocTrack.halfLen_eq_prev_of_zero`, `bigMLowerBoundSufficient_zoneReloc`,
    `bigMLowerBoundSufficient_deptReloc`, `deptInZoneBounds_sufficient`, and
    `ioCenterline_bigM_sufficient`: Big-$M$ relocation exactness and sufficiency bounds.
  - `IsFeasibleExactArea.isFeasible`, `IsFeasible.geomGrid_area_bound`,
    `IsFeasible.unifGrid_area_bound`, `IsWellFormedInstance.totalCost_nonneg`, and
    `IsWellFormedInstance.totalCost_lower_bound`: hyperbolic area bridge, quantitative error
    guarantees, and cost lower bounds.
- **Concrete non-vacuity and remark witnesses**: `witnessInstance`, `witnessSolution`,
  `witness_isWellFormed_and_isFeasibleExactArea`, and `witness_ioCoord_strict_interior`.

## Source correspondence

Corresponds to Section 3 (`Modelling Approach`, Figure 2) of
`27_Kulturel-Konak.tex`:
- Objective (Eqs. 1–3): `materialHandlingCost`, `fixedDeptRelayoutCost`,
  `varDeptRelayoutCost`, `zoneRelayoutCost`, `totalCost`.
- Zone non-overlap (Eqs. 4–12): `ZoneNonOverlap`.
- Department-to-zone assignment and separation (Eqs. 13–18): `DeptZoneAssignAndOrder`.
- Department-in-zone containment (Eqs. 19–22): `DeptInZoneBounds`.
- Zone relocation tracking (Eq. 23): `ZoneRelocTrack`.
- Department shape bounds (Eq. 24): `DeptShapeBounds`.
- I/O distances and placement (Eqs. 25–28): `IORectilinearDistAndPos`.
- Department relocation tracking (Eqs. 29–31): `DeptRelocTrack`.
- Polyhedral area outer approximation (Eq. 32): `DeptAreaOuterApprox`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_02453

/-! ### 1. Coordinate directions and planning-period indexing -/

section Directions

/-- Axis directions `R = {x, y}` for the planar facility layout. -/
inductive Axis : Type
  | x
  | y
  deriving DecidableEq, Repr

/-- Canonical `Fintype` instance for `Axis`. -/
instance instFintypeAxis : Fintype Axis where
  elems := {.x, .y}
  complete r := by cases r <;> simp

/-- Sum over `Axis` expands to the `x` and `y` summands. -/
@[simp]
theorem sum_axis (f : Axis → ℝ) : ∑ r : Axis, f r = f .x + f .y := by
  change Finset.sum {.x, .y} f = f .x + f .y
  rw [Finset.sum_pair (by decide)]

/-- Cardinal boundary directions `S = {e, w, s, n}` for zone boundaries. -/
inductive CardinalDir : Type
  | east
  | west
  | south
  | north
  deriving DecidableEq, Repr

/-- Canonical `Fintype` instance for `CardinalDir`. -/
instance instFintypeCardinalDir : Fintype CardinalDir where
  elems := {.east, .west, .south, .north}
  complete r := by cases r <;> simp

/-- Sum over `CardinalDir` expands to the four cardinal boundary summands. -/
@[simp]
theorem sum_cardinalDir (f : CardinalDir → ℝ) :
    ∑ r : CardinalDir, f r = f .east + f .west + f .south + f .north := by
  change Finset.sum {.east, .west, .south, .north} f =
    f .east + f .west + f .south + f .north
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Preceding planning period index `t - 1` inside `Fin T`. Intended for `0 < t.val`. -/
def prevPeriod {T : ℕ} (t : Fin T) : Fin T :=
  ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩

lemma prevPeriod_val {T : ℕ} (t : Fin T) : (prevPeriod t).val = t.val - 1 := rfl

lemma prevPeriod_lt {T : ℕ} {t : Fin T} (ht : 0 < t.val) : prevPeriod t < t :=
  Nat.sub_lt ht Nat.one_pos

end Directions

/-! ### 2. Problem instance, decision variables, and objective function -/

section InstanceAndObjective

/-- Instance parameters of the Zone-based Dynamic Facility Layout Problem (`ZDFLP`) over
`T` periods, `K` zones, `D` master departments, and `Δ` tangential support points. -/
@[ext]
structure ZDFLPInstance (T K D Δ : ℕ) : Type where
  /-- Active departments `Ω_t` in each planning period `t`. -/
  activeDepts : Fin T → Finset (Fin D)
  /-- Ordered material-flow department pairs `P_t` in period `t`. -/
  flowPairs : Fin T → Finset (Fin D × Fin D)
  /-- Material flow `f_{ijt}` between departments `i` and `j` in period `t`. -/
  flow : Fin T → Fin D → Fin D → ℝ
  /-- Unit distance material movement cost `C_{ijt}` in period `t`. -/
  unitMoveCost : Fin T → Fin D → Fin D → ℝ
  /-- Facility side length `L^r` along axis `r`. -/
  facilityLen : Axis → ℝ
  /-- Minimum area requirement `a_{it}` of department `i` in period `t`. -/
  minArea : Fin T → Fin D → ℝ
  /-- Minimum allowed full side length `\underline{l}_{it}^r` along axis `r`. -/
  minSideLen : Fin T → Fin D → Axis → ℝ
  /-- Maximum allowed full side length `\bar{l}_{it}^r` along axis `r`. -/
  maxSideLen : Fin T → Fin D → Axis → ℝ
  /-- Fixed rearrangement cost `R_{it}` of department `i` between `t - 1` and `t`. -/
  fixedRelayoutCost : Fin T → Fin D → ℝ
  /-- Unit-distance rearrangement cost `Q_{it}` of department `i` between `t - 1` and `t`. -/
  varRelayoutCost : Fin T → Fin D → ℝ
  /-- Fixed cost `B_{kt}` of relocating each boundary of zone `k` between `t - 1` and `t`. -/
  zoneMoveCost : Fin T → Fin K → ℝ
  /-- Tangential support abscissae `\bar{x}_{ipt}` for outer approximation of department area. -/
  supportPts : Fin T → Fin D → Fin Δ → ℝ
  /-- Big-$M$ constant used in relocation indicator constraints. -/
  bigM : ℝ

/-- Standard nonnegativity, side-bound consistency, and flow-pair well-formedness conditions for
a `ZDFLPInstance`. -/
def IsWellFormedInstance {T K D Δ : ℕ} (inst : ZDFLPInstance T K D Δ) : Prop :=
  (∀ r : Axis, 0 ≤ inst.facilityLen r) ∧
  (∀ t : Fin T, ∀ i j : Fin D, 0 ≤ inst.flow t i j) ∧
  (∀ t : Fin T, ∀ i j : Fin D, 0 ≤ inst.unitMoveCost t i j) ∧
  (∀ t : Fin T, ∀ i : Fin D, 0 ≤ inst.minArea t i) ∧
  (∀ t : Fin T, ∀ i : Fin D, ∀ r : Axis,
    0 ≤ inst.minSideLen t i r ∧ inst.minSideLen t i r ≤ inst.maxSideLen t i r) ∧
  (∀ t : Fin T, ∀ i : Fin D,
    0 ≤ inst.fixedRelayoutCost t i ∧ 0 ≤ inst.varRelayoutCost t i) ∧
  (∀ t : Fin T, ∀ k : Fin K, 0 ≤ inst.zoneMoveCost t k) ∧
  (∀ t : Fin T, ∀ p ∈ inst.flowPairs t,
    p.1 ∈ inst.activeDepts t ∧ p.2 ∈ inst.activeDepts t ∧ p.1 ≠ p.2) ∧
  0 ≤ inst.bigM

/-- Sufficiency threshold ensuring `inst.bigM` dominates all facility side lengths and maximum
department half-side lengths. -/
def bigMLowerBoundSufficient {T K D Δ : ℕ} (inst : ZDFLPInstance T K D Δ) : Prop :=
  max (inst.facilityLen .x) (inst.facilityLen .y) ≤ inst.bigM ∧
    ∀ t : Fin T, ∀ i : Fin D, ∀ r : Axis, inst.maxSideLen t i r / 2 ≤ inst.bigM

lemma bigMLowerBoundSufficient_def {T K D Δ : ℕ} (inst : ZDFLPInstance T K D Δ) :
    bigMLowerBoundSufficient inst =
      (max (inst.facilityLen .x) (inst.facilityLen .y) ≤ inst.bigM ∧
        ∀ t : Fin T, ∀ i : Fin D, ∀ r : Axis, inst.maxSideLen t i r / 2 ≤ inst.bigM) := rfl

@[simp, grind =]
lemma bigMLowerBoundSufficient_iff {T K D Δ : ℕ} (inst : ZDFLPInstance T K D Δ) :
    bigMLowerBoundSufficient inst ↔
      max (inst.facilityLen .x) (inst.facilityLen .y) ≤ inst.bigM ∧
        ∀ t : Fin T, ∀ i : Fin D, ∀ r : Axis, inst.maxSideLen t i r / 2 ≤ inst.bigM := Iff.rfl

/-- Decision variables of a `ZDFLP` solution over `T` periods, `K` zones, and `D` departments. -/
@[ext]
structure ZDFLPSolution (T K D : ℕ) : Type where
  /-- Zone orientation `β_k`: `0` for `x`-axis alignment and `1` for `y`-axis alignment. -/
  zoneOrient : Fin K → ℝ
  /-- Department precedence `z_{ijt}^r` (`1` if department `i` precedes `j` along axis `r`). -/
  deptPrec : Fin T → Fin D → Fin D → Axis → ℝ
  /-- Zone precedence `γ_{kht}^r` (`1` if zone `k` precedes `h` along axis `r`). -/
  zonePrec : Fin T → Fin K → Fin K → Axis → ℝ
  /-- Department-to-zone assignment `b_{ikt}` (`1` if department `i` is in zone `k`). -/
  deptZone : Fin T → Fin D → Fin K → ℝ
  /-- Half side length `l_{it}^r` of department `i` in period `t` along axis `r`. -/
  halfLen : Fin T → Fin D → Axis → ℝ
  /-- Center coordinate `c_{it}^r` of department `i` in period `t` along axis `r`. -/
  center : Fin T → Fin D → Axis → ℝ
  /-- Center displacement `u_{it}^r` of department `i` between periods `t - 1` and `t`. -/
  centerShift : Fin T → Fin D → Axis → ℝ
  /-- Embedded I/O point coordinate `g_{it}^r` of department `i` in period `t`. -/
  ioCoord : Fin T → Fin D → Axis → ℝ
  /-- Rectilinear distance component `d_{ijt}^r` between I/O points of `i` and `j`. -/
  ioDist : Fin T → Fin D → Fin D → Axis → ℝ
  /-- Binary indicator `v_{it}` equal to `1` if department `i` relocates or resizes. -/
  deptReloc : Fin T → Fin D → ℝ
  /-- Boundary coordinate `q_{kt}^r` of zone `k` in period `t` along cardinal direction `r`. -/
  zoneBound : Fin T → Fin K → CardinalDir → ℝ
  /-- Binary indicator `o_{kt}^r` equal to `1` if boundary `r` of zone `k` moves. -/
  zoneBoundReloc : Fin T → Fin K → CardinalDir → ℝ

/-- Total rectilinear material-handling cost across all planning periods and flow pairs. -/
def materialHandlingCost {T K D Δ : ℕ} (inst : ZDFLPInstance T K D Δ)
    (sol : ZDFLPSolution T K D) : ℝ :=
  ∑ t : Fin T, ∑ p ∈ inst.flowPairs t, ∑ r : Axis,
    inst.unitMoveCost t p.1 p.2 * inst.flow t p.1 p.2 * sol.ioDist t p.1 p.2 r

/-- Total fixed department relayout cost across all transition periods `t > 0`. -/
def fixedDeptRelayoutCost {T K D Δ : ℕ} (inst : ZDFLPInstance T K D Δ)
    (sol : ZDFLPSolution T K D) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 0 < t.val), ∑ i ∈ inst.activeDepts t,
    inst.fixedRelayoutCost t i * sol.deptReloc t i

/-- Total variable distance-based department relayout cost across all transition periods `t > 0`.
-/
def varDeptRelayoutCost {T K D Δ : ℕ} (inst : ZDFLPInstance T K D Δ)
    (sol : ZDFLPSolution T K D) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 0 < t.val), ∑ i ∈ inst.activeDepts t,
    ∑ r : Axis, inst.varRelayoutCost t i * sol.centerShift t i r

/-- Total zone-boundary relocation cost across all transition periods `t > 0`. -/
def zoneRelayoutCost {T K D Δ : ℕ} (inst : ZDFLPInstance T K D Δ)
    (sol : ZDFLPSolution T K D) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 0 < t.val), ∑ k : Fin K, ∑ r : CardinalDir,
    inst.zoneMoveCost t k * sol.zoneBoundReloc t k r

/-- Total objective cost `TC` combining material handling, fixed and variable department
relayout, and zone-boundary relocation costs. -/
def totalCost {T K D Δ : ℕ} (inst : ZDFLPInstance T K D Δ)
    (sol : ZDFLPSolution T K D) : ℝ :=
  materialHandlingCost inst sol + fixedDeptRelayoutCost inst sol +
    varDeptRelayoutCost inst sol + zoneRelayoutCost inst sol

lemma totalCost_def {T K D Δ : ℕ} (inst : ZDFLPInstance T K D Δ)
    (sol : ZDFLPSolution T K D) :
    totalCost inst sol =
      materialHandlingCost inst sol + fixedDeptRelayoutCost inst sol +
        varDeptRelayoutCost inst sol + zoneRelayoutCost inst sol := rfl

end InstanceAndObjective

/-! ### 3. MIP constraint predicates -/

section Constraints

variable {T K D Δ : ℕ}

/-- Integrality constraints forcing all binary indicator fields of `ZDFLPSolution` to lie in
`{0, 1}`. -/
def IsBinaryVars (sol : ZDFLPSolution T K D) : Prop :=
  (∀ k : Fin K, Optimization.IsBinary (sol.zoneOrient k)) ∧
  (∀ t : Fin T, ∀ i j : Fin D, ∀ r : Axis, Optimization.IsBinary (sol.deptPrec t i j r)) ∧
  (∀ t : Fin T, ∀ k h : Fin K, ∀ r : Axis, Optimization.IsBinary (sol.zonePrec t k h r)) ∧
  (∀ t : Fin T, ∀ i : Fin D, ∀ k : Fin K, Optimization.IsBinary (sol.deptZone t i k)) ∧
  (∀ t : Fin T, ∀ i : Fin D, Optimization.IsBinary (sol.deptReloc t i)) ∧
  (∀ t : Fin T, ∀ k : Fin K, ∀ r : CardinalDir,
    Optimization.IsBinary (sol.zoneBoundReloc t k r))

/-- Zone non-overlap and facility-containment constraints across all periods and zone pairs. -/
def ZoneNonOverlap (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) : Prop :=
  (∀ t : Fin T, ∀ k h : Fin K, k < h →
    sol.zonePrec t k h .x + sol.zonePrec t h k .x +
      sol.zonePrec t k h .y + sol.zonePrec t h k .y = 1) ∧
  (∀ t : Fin T, ∀ k : Fin K, sol.zoneBound t k .west ≤ sol.zoneBound t k .east) ∧
  (∀ t : Fin T, ∀ k h : Fin K, k ≠ h →
    sol.zoneBound t k .east ≤
      sol.zoneBound t h .west + inst.facilityLen .x * (1 - sol.zonePrec t k h .x)) ∧
  (∀ t : Fin T, ∀ k : Fin K, sol.zoneBound t k .south ≤ sol.zoneBound t k .north) ∧
  (∀ t : Fin T, ∀ k h : Fin K, k ≠ h →
    sol.zoneBound t k .north ≤
      sol.zoneBound t h .south + inst.facilityLen .y * (1 - sol.zonePrec t k h .y)) ∧
  (∀ t : Fin T, ∀ k : Fin K, sol.zoneBound t k .east ≤ inst.facilityLen .x) ∧
  (∀ t : Fin T, ∀ k : Fin K, sol.zoneBound t k .north ≤ inst.facilityLen .y) ∧
  (∀ t : Fin T, ∀ k : Fin K, 0 ≤ sol.zoneBound t k .west) ∧
  (∀ t : Fin T, ∀ k : Fin K, 0 ≤ sol.zoneBound t k .south)

/-- Department-to-zone assignment and intra-zone directional non-overlap constraints. -/
def DeptZoneAssignAndOrder (inst : ZDFLPInstance T K D Δ)
    (sol : ZDFLPSolution T K D) : Prop :=
  (∀ t : Fin T, ∀ k : Fin K, ∀ i j : Fin D,
    i ∈ inst.activeDepts t → j ∈ inst.activeDepts t → i < j →
    sol.deptPrec t i j .x + sol.deptPrec t j i .x ≥
      sol.deptZone t i k + sol.deptZone t j k - 1 - sol.zoneOrient k) ∧
  (∀ t : Fin T, ∀ k : Fin K, ∀ i j : Fin D,
    i ∈ inst.activeDepts t → j ∈ inst.activeDepts t → i < j →
    sol.deptPrec t i j .y + sol.deptPrec t j i .y ≥
      sol.deptZone t i k + sol.deptZone t j k - 2 + sol.zoneOrient k) ∧
  (∀ t : Fin T, ∀ r : Axis, ∀ i j : Fin D,
    i ∈ inst.activeDepts t → j ∈ inst.activeDepts t → i < j →
    sol.deptPrec t i j r + sol.deptPrec t j i r ≤ 1) ∧
  (∀ t : Fin T, ∀ i j : Fin D, ∀ r : Axis,
    i ∈ inst.activeDepts t → j ∈ inst.activeDepts t → i ≠ j →
    sol.center t i r + sol.halfLen t i r ≤
      sol.center t j r - sol.halfLen t j r + inst.facilityLen r * (1 - sol.deptPrec t i j r)) ∧
  (∀ t : Fin T, ∀ i : Fin D, i ∈ inst.activeDepts t →
    ∑ k : Fin K, sol.deptZone t i k = 1) ∧
  (∀ t : Fin T, ∀ k : Fin K, ∑ i ∈ inst.activeDepts t, sol.deptZone t i k ≥ 1)

/-- Containment constraints ensuring each active department lies within its assigned zone's
four boundaries. -/
def DeptInZoneBounds (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) : Prop :=
  ∀ t : Fin T, ∀ k : Fin K, ∀ i : Fin D, i ∈ inst.activeDepts t →
    sol.center t i .x + sol.halfLen t i .x ≤
      sol.zoneBound t k .east + inst.facilityLen .x * (1 - sol.deptZone t i k) ∧
    sol.center t i .x - sol.halfLen t i .x ≥
      sol.zoneBound t k .west - inst.facilityLen .x * (1 - sol.deptZone t i k) ∧
    sol.center t i .y + sol.halfLen t i .y ≤
      sol.zoneBound t k .north + inst.facilityLen .y * (1 - sol.deptZone t i k) ∧
    sol.center t i .y - sol.halfLen t i .y ≥
      sol.zoneBound t k .south - inst.facilityLen .y * (1 - sol.deptZone t i k)

/-- Big-$M$ tracking constraints detecting whether zone boundary `q_{kt}^r` changes between
consecutive periods. -/
def ZoneRelocTrack (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) : Prop :=
  ∀ t : Fin T, 0 < t.val → ∀ k : Fin K, ∀ r : CardinalDir,
    inst.bigM * sol.zoneBoundReloc t k r ≥
      |sol.zoneBound t k r - sol.zoneBound (prevPeriod t) k r|

lemma zoneRelocTrack_def (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) :
    ZoneRelocTrack inst sol =
      (∀ t : Fin T, 0 < t.val → ∀ k : Fin K, ∀ r : CardinalDir,
        inst.bigM * sol.zoneBoundReloc t k r ≥
          |sol.zoneBound t k r - sol.zoneBound (prevPeriod t) k r|) := rfl

/-- Minimum and maximum side-length bounds for active departments in each period and axis. -/
def DeptShapeBounds (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) : Prop :=
  ∀ t : Fin T, ∀ i : Fin D, i ∈ inst.activeDepts t → ∀ r : Axis,
    inst.minSideLen t i r ≤ 2 * sol.halfLen t i r ∧ 2 * sol.halfLen t i r ≤ inst.maxSideLen t i r

lemma deptShapeBounds_def (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) :
    DeptShapeBounds inst sol =
      (∀ t : Fin T, ∀ i : Fin D, i ∈ inst.activeDepts t → ∀ r : Axis,
        inst.minSideLen t i r ≤ 2 * sol.halfLen t i r ∧
          2 * sol.halfLen t i r ≤ inst.maxSideLen t i r) := rfl

/-- Embedded I/O point containment, zone-orientation centerline alignment, and rectilinear I/O
distance constraints. -/
def IORectilinearDistAndPos (inst : ZDFLPInstance T K D Δ)
    (sol : ZDFLPSolution T K D) : Prop :=
  (∀ t : Fin T, ∀ i j : Fin D, ∀ r : Axis,
    i ∈ inst.activeDepts t → j ∈ inst.activeDepts t → i ≠ j →
    sol.ioDist t i j r ≥ |sol.ioCoord t i r - sol.ioCoord t j r|) ∧
  (∀ t : Fin T, ∀ i : Fin D, i ∈ inst.activeDepts t → ∀ r : Axis,
    sol.center t i r - sol.halfLen t i r ≤ sol.ioCoord t i r ∧
      sol.ioCoord t i r ≤ sol.center t i r + sol.halfLen t i r) ∧
  (∀ t : Fin T, ∀ k : Fin K, ∀ i : Fin D, i ∈ inst.activeDepts t →
    sol.center t i .x - inst.facilityLen .x * (1 - sol.deptZone t i k + sol.zoneOrient k) ≤
        sol.ioCoord t i .x ∧
      sol.ioCoord t i .x ≤
        sol.center t i .x +
          inst.facilityLen .x * (1 - sol.deptZone t i k + sol.zoneOrient k)) ∧
  (∀ t : Fin T, ∀ k : Fin K, ∀ i : Fin D, i ∈ inst.activeDepts t →
    sol.center t i .y - inst.facilityLen .y * (2 - sol.deptZone t i k - sol.zoneOrient k) ≤
        sol.ioCoord t i .y ∧
      sol.ioCoord t i .y ≤
        sol.center t i .y +
          inst.facilityLen .y * (2 - sol.deptZone t i k - sol.zoneOrient k))

/-- Department relocation and center-displacement tracking constraints across consecutive
periods. -/
def DeptRelocTrack (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) : Prop :=
  (∀ t : Fin T, 0 < t.val → ∀ i : Fin D, i ∈ inst.activeDepts t → ∀ r : Axis,
    inst.bigM * sol.deptReloc t i ≥ |sol.center t i r - sol.center (prevPeriod t) i r|) ∧
  (∀ t : Fin T, 0 < t.val → ∀ i : Fin D, i ∈ inst.activeDepts t → ∀ r : Axis,
    inst.bigM * sol.deptReloc t i ≥ |sol.halfLen t i r - sol.halfLen (prevPeriod t) i r|) ∧
  (∀ t : Fin T, 0 < t.val → ∀ i : Fin D, i ∈ inst.activeDepts t → ∀ r : Axis,
    sol.centerShift t i r ≥ |sol.center t i r - sol.center (prevPeriod t) i r|)

/-- Polyhedral tangent outer approximation of department area requirements via
`Optimization.HyperbolicArea.IsAreaOuterApprox`. -/
def DeptAreaOuterApprox (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) : Prop :=
  ∀ t : Fin T, ∀ i : Fin D, i ∈ inst.activeDepts t →
    Optimization.HyperbolicArea.IsAreaOuterApprox
      (inst.minArea t i) (inst.supportPts t i) (sol.halfLen t i .x) (sol.halfLen t i .y)

lemma deptAreaOuterApprox_def (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) :
    DeptAreaOuterApprox inst sol =
      (∀ t : Fin T, ∀ i : Fin D, i ∈ inst.activeDepts t →
        Optimization.HyperbolicArea.IsAreaOuterApprox
          (inst.minArea t i) (inst.supportPts t i) (sol.halfLen t i .x) (sol.halfLen t i .y)) :=
  rfl

/-- Equivalence between `DeptAreaOuterApprox` and the explicit Sherali–Fraticelli–Meller
tangent cuts when active half-side lengths are nonnegative. -/
theorem deptAreaOuterApprox_iff_tangentCuts (inst : ZDFLPInstance T K D Δ)
    (sol : ZDFLPSolution T K D)
    (hnonneg : ∀ t : Fin T, ∀ i : Fin D, i ∈ inst.activeDepts t → ∀ r : Axis,
      0 ≤ sol.halfLen t i r) :
    DeptAreaOuterApprox inst sol ↔
      ∀ t : Fin T, ∀ i : Fin D, i ∈ inst.activeDepts t → ∀ p : Fin Δ,
        inst.minArea t i * sol.halfLen t i .x +
          4 * inst.supportPts t i p ^ 2 * sol.halfLen t i .y ≥
            2 * inst.minArea t i * inst.supportPts t i p := by
  simp only [deptAreaOuterApprox_def, Optimization.HyperbolicArea.isAreaOuterApprox_iff,
    Optimization.HyperbolicArea.areaTangentCut_iff]
  constructor
  · intro h t i hi p
    exact (h t i hi).2.2 p
  · intro h t i hi
    exact ⟨hnonneg t i hi .x, hnonneg t i hi .y, fun p ↦ h t i hi p⟩

/-- Full MIP feasibility predicate for the outer-approximated `ZDFLP`. -/
def IsFeasible (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) : Prop :=
  IsBinaryVars sol ∧
  ZoneNonOverlap inst sol ∧
  DeptZoneAssignAndOrder inst sol ∧
  DeptInZoneBounds inst sol ∧
  ZoneRelocTrack inst sol ∧
  DeptShapeBounds inst sol ∧
  IORectilinearDistAndPos inst sol ∧
  DeptRelocTrack inst sol ∧
  DeptAreaOuterApprox inst sol

/-- Exact nonlinear feasibility predicate replacing the polyhedral outer approximation with exact
hyperbolic area `Optimization.HyperbolicArea.IsHyperbolicArea`. -/
def IsFeasibleExactArea (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) : Prop :=
  IsBinaryVars sol ∧
  ZoneNonOverlap inst sol ∧
  DeptZoneAssignAndOrder inst sol ∧
  DeptInZoneBounds inst sol ∧
  ZoneRelocTrack inst sol ∧
  DeptShapeBounds inst sol ∧
  IORectilinearDistAndPos inst sol ∧
  DeptRelocTrack inst sol ∧
  (∀ t : Fin T, ∀ i : Fin D, i ∈ inst.activeDepts t →
    Optimization.HyperbolicArea.IsHyperbolicArea
      (inst.minArea t i) (sol.halfLen t i .x) (sol.halfLen t i .y))

end Constraints

/-! ### 4. Zone rectangle packing equivalence -/

section ZonePacking

variable {T K D Δ : ℕ}

/-- Width `q_{kt}^e - q_{kt}^w` of zone `k` in period `t`. -/
def zoneWidth (sol : ZDFLPSolution T K D) (t : Fin T) (k : Fin K) : ℝ :=
  sol.zoneBound t k .east - sol.zoneBound t k .west

/-- Height `q_{kt}^n - q_{kt}^s` of zone `k` in period `t`. -/
def zoneHeight (sol : ZDFLPSolution T K D) (t : Fin T) (k : Fin K) : ℝ :=
  sol.zoneBound t k .north - sol.zoneBound t k .south

lemma zoneWidth_def (sol : ZDFLPSolution T K D) (t : Fin T) (k : Fin K) :
    zoneWidth sol t k = sol.zoneBound t k .east - sol.zoneBound t k .west := rfl

lemma zoneHeight_def (sol : ZDFLPSolution T K D) (t : Fin T) (k : Fin K) :
    zoneHeight sol t k = sol.zoneBound t k .north - sol.zoneBound t k .south := rfl

private lemma four_binary_sum_eq_one {a b c d : ℝ}
    (ha : Optimization.IsBinary a) (hb : Optimization.IsBinary b)
    (hc : Optimization.IsBinary c) (hd : Optimization.IsBinary d)
    (hsum : a + b + c + d = 1) :
    a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp_all

/-- When `K > 0`, `ZoneNonOverlap` entails nonnegativity of both facility side lengths. -/
theorem ZoneNonOverlap.facilityLen_nonneg_of_pos {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (hT : 0 < T) (hK : 0 < K) (hz : ZoneNonOverlap inst sol) :
    0 ≤ inst.facilityLen .x ∧ 0 ≤ inst.facilityLen .y := by
  let t0 : Fin T := ⟨0, hT⟩
  let k0 : Fin K := ⟨0, hK⟩
  have h1 := hz.2.1 t0 k0
  have h2 := hz.2.2.2.1 t0 k0
  have h3 := hz.2.2.2.2.2.1 t0 k0
  have h4 := hz.2.2.2.2.2.2.1 t0 k0
  have h5 := hz.2.2.2.2.2.2.2.1 t0 k0
  have h6 := hz.2.2.2.2.2.2.2.2 t0 k0
  exact ⟨by linarith, by linarith⟩

/-- Any two distinct zones satisfying binary integrality and `ZoneNonOverlap` are separated either
horizontally or vertically. -/
theorem ZoneNonOverlap.zone_separated {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (hbin : IsBinaryVars sol) (hz : ZoneNonOverlap inst sol)
    {t : Fin T} {k h : Fin K} (hkh : k ≠ h) :
    sol.zoneBound t k .east ≤ sol.zoneBound t h .west ∨
      sol.zoneBound t h .east ≤ sol.zoneBound t k .west ∨
      sol.zoneBound t k .north ≤ sol.zoneBound t h .south ∨
      sol.zoneBound t h .north ≤ sol.zoneBound t k .south := by
  rcases lt_or_gt_of_ne hkh with hlt | hlt
  · have hsum := hz.1 t k h hlt
    rcases four_binary_sum_eq_one (hbin.2.2.1 t k h .x) (hbin.2.2.1 t h k .x)
        (hbin.2.2.1 t k h .y) (hbin.2.2.1 t h k .y) hsum with heq | heq | heq | heq
    · left; have hsep := hz.2.2.1 t k h hkh; rw [heq] at hsep; linarith
    · right; left; have hsep := hz.2.2.1 t h k hkh.symm; rw [heq] at hsep; linarith
    · right; right; left; have hsep := hz.2.2.2.2.1 t k h hkh; rw [heq] at hsep; linarith
    · right; right; right; have hsep := hz.2.2.2.2.1 t h k hkh.symm; rw [heq] at hsep; linarith
  · have hsum := hz.1 t h k hlt
    rcases four_binary_sum_eq_one (hbin.2.2.1 t h k .x) (hbin.2.2.1 t k h .x)
        (hbin.2.2.1 t h k .y) (hbin.2.2.1 t k h .y) hsum with heq | heq | heq | heq
    · right; left; have hsep := hz.2.2.1 t h k hkh.symm; rw [heq] at hsep; linarith
    · left; have hsep := hz.2.2.1 t k h hkh; rw [heq] at hsep; linarith
    · right; right; right; have hsep := hz.2.2.2.2.1 t h k hkh.symm; rw [heq] at hsep; linarith
    · right; right; left; have hsep := hz.2.2.2.2.1 t k h hkh; rw [heq] at hsep; linarith

/-- Forward packing theorem: under binary integrality and `ZoneNonOverlap`, the zones in each
period `t` form an axis-parallel rectangle packing inside `[0, L^x] × [0, L^y]`. -/
theorem ZoneNonOverlap.isAxisParallelRectPacking {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (hbin : IsBinaryVars sol) (hz : ZoneNonOverlap inst sol)
    (hLx : 0 ≤ inst.facilityLen .x) (hLy : 0 ≤ inst.facilityLen .y) (t : Fin T) :
    EuclideanGeometry.IsAxisParallelRectPacking (zoneWidth sol t) (zoneHeight sol t)
      (inst.facilityLen .x) (inst.facilityLen .y)
      (fun k ↦ sol.zoneBound t k .west) (fun k ↦ sol.zoneBound t k .south) := by
  refine ⟨hLx, hLy, fun k _ ↦ ?_, fun k h hkh _ _ ↦ ?_⟩
  · refine ⟨hz.2.2.2.2.2.2.2.1 t k, ?_, hz.2.2.2.2.2.2.2.2 t k, ?_⟩
    · dsimp [zoneWidth]; linarith [hz.2.2.2.2.2.1 t k]
    · dsimp [zoneHeight]; linarith [hz.2.2.2.2.2.2.1 t k]
  · simpa only [zoneWidth_def, zoneHeight_def, add_sub_cancel] using hz.zone_separated hbin hkh

/-- Total area of zones in period `t` cannot exceed the facility area `L^x * L^y`. -/
theorem ZoneNonOverlap.sum_zoneArea_le {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (hbin : IsBinaryVars sol) (hz : ZoneNonOverlap inst sol)
    (hLx : 0 ≤ inst.facilityLen .x) (hLy : 0 ≤ inst.facilityLen .y) (t : Fin T) :
    ∑ k : Fin K, zoneWidth sol t k * zoneHeight sol t k ≤
      inst.facilityLen .x * inst.facilityLen .y :=
  EuclideanGeometry.sum_mul_le_mul_of_isAxisParallelRectPacking
    (hz.isAxisParallelRectPacking hbin hLx hLy t) Finset.univ fun k _ ↦
      ⟨sub_nonneg.mpr (hz.2.1 t k), sub_nonneg.mpr (hz.2.2.2.1 t k)⟩

/-- Converse packing theorem: any family of positive-dimension axis-parallel rectangle packings
in `[0, L^x] × [0, L^y]` across `T` periods induces zone bounds and binary zone-precedence
variables satisfying `ZoneNonOverlap`. -/
theorem isAxisParallelRectPacking_to_zoneNonOverlap (inst : ZDFLPInstance T K D Δ)
    (w h x y : Fin T → Fin K → ℝ)
    (hpos : ∀ t : Fin T, ∀ k : Fin K, 0 < w t k ∧ 0 < h t k)
    (hpack : ∀ t : Fin T, EuclideanGeometry.IsAxisParallelRectPacking (w t) (h t)
      (inst.facilityLen .x) (inst.facilityLen .y) (x t) (y t)) :
    ∃ (q : Fin T → Fin K → CardinalDir → ℝ) (γ : Fin T → Fin K → Fin K → Axis → ℝ),
      (∀ t k h r, Optimization.IsBinary (γ t k h r)) ∧
      (∀ t k, q t k .west = x t k ∧ q t k .east = x t k + w t k ∧
        q t k .south = y t k ∧ q t k .north = y t k + h t k) ∧
      ((∀ t k h, k < h → γ t k h .x + γ t h k .x + γ t k h .y + γ t h k .y = 1) ∧
       (∀ t k, q t k .west ≤ q t k .east) ∧
       (∀ t k h, k ≠ h → q t k .east ≤ q t h .west + inst.facilityLen .x * (1 - γ t k h .x)) ∧
       (∀ t k, q t k .south ≤ q t k .north) ∧
       (∀ t k h, k ≠ h → q t k .north ≤ q t h .south + inst.facilityLen .y * (1 - γ t k h .y)) ∧
       (∀ t k, q t k .east ≤ inst.facilityLen .x) ∧
       (∀ t k, q t k .north ≤ inst.facilityLen .y) ∧
       (∀ t k, 0 ≤ q t k .west) ∧
       (∀ t k, 0 ≤ q t k .south)) := by
  classical
  let q : Fin T → Fin K → CardinalDir → ℝ := fun t k r ↦
    match r with
    | .west => x t k
    | .east => x t k + w t k
    | .south => y t k
    | .north => y t k + h t k
  let γ : Fin T → Fin K → Fin K → Axis → ℝ := fun t k h_ r ↦
    if k < h_ then
      match r with
      | .x => if x t k + w t k ≤ x t h_ then 1 else 0
      | .y => if ¬(x t k + w t k ≤ x t h_) ∧ ¬(x t h_ + w t h_ ≤ x t k) ∧
          y t k + h t k ≤ y t h_ then 1 else 0
    else if h_ < k then
      match r with
      | .x => if ¬(x t h_ + w t h_ ≤ x t k) ∧ x t k + w t k ≤ x t h_ then 1 else 0
      | .y => if ¬(x t h_ + w t h_ ≤ x t k) ∧ ¬(x t k + w t k ≤ x t h_) ∧
          ¬(y t h_ + h t h_ ≤ y t k) then 1 else 0
    else 0
  refine ⟨q, γ, fun t k h_ r ↦ ?_, fun t k ↦ ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · dsimp only [γ]
    split_ifs <;> cases r <;> first
      | exact Optimization.isBinary_zero
      | exact Optimization.isBinary_one
  · refine ⟨fun t k h_ hlt ↦ ?_, fun t k ↦ ?_, fun t k h_ hne ↦ ?_, fun t k ↦ ?_,
      fun t k h_ hne ↦ ?_, fun t k ↦ ?_, fun t k ↦ ?_, fun t k ↦ ?_, fun t k ↦ ?_⟩
    · have hnot : ¬(h_ < k) := not_lt.mpr hlt.le
      dsimp only [γ]
      simp only [hlt, ↓reduceIte, hnot]
      by_cases h1 : x t k + w t k ≤ x t h_ <;>
        by_cases h2 : x t h_ + w t h_ ≤ x t k <;>
        by_cases h3 : y t k + h t k ≤ y t h_ <;>
        simp [h1, h2, h3]
    · exact le_add_of_nonneg_right (hpos t k).1.le
    · have hLx : 0 ≤ inst.facilityLen .x := (hpack t).1
      have hk := (hpack t).2.2.1 k (hpos t k)
      have hh := (hpack t).2.2.1 h_ (hpos t h_)
      dsimp only [q, γ]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · simp only [hlt, ↓reduceIte]
        split_ifs <;> linarith
      · have hnot : ¬(k < h_) := not_lt.mpr hlt.le
        simp only [hnot, ↓reduceIte, hlt]
        split_ifs <;> linarith
    · exact le_add_of_nonneg_right (hpos t k).2.le
    · have hLy : 0 ≤ inst.facilityLen .y := (hpack t).2.1
      have hk := (hpack t).2.2.1 k (hpos t k)
      have hh := (hpack t).2.2.1 h_ (hpos t h_)
      have hsep := (hpack t).2.2.2 k h_ hne (hpos t k) (hpos t h_)
      dsimp only [q, γ]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · simp only [hlt, ↓reduceIte]
        split_ifs <;> linarith
      · have hnot : ¬(k < h_) := not_lt.mpr hlt.le
        simp only [hnot, ↓reduceIte, hlt]
        split_ifs with hcond
        · rcases hsep with ha | hb | hc | hd
          · exact absurd ha hcond.2.1
          · exact absurd hb hcond.1
          · linarith
          · exact absurd hd hcond.2.2
        · linarith
    · exact ((hpack t).2.2.1 k (hpos t k)).2.1
    · exact ((hpack t).2.2.1 k (hpos t k)).2.2.2
    · exact ((hpack t).2.2.1 k (hpos t k)).1
    · exact ((hpack t).2.2.1 k (hpos t k)).2.2.1

end ZonePacking

/-! ### 5. Department assignment, intra- and inter-zone separation, and packing -/

section DeptPacking

variable {T K D Δ : ℕ}

private lemma existsUnique_eq_one_of_sum_binary_eq_one {α : Type*} (s : Finset α)
    {f : α → ℝ} (hbin : ∀ a ∈ s, Optimization.IsBinary (f a)) (hsum : ∑ a ∈ s, f a = 1) :
    ∃! a, a ∈ s ∧ f a = 1 := by
  classical
  have hnn : ∀ a ∈ s, 0 ≤ f a := fun a ha ↦ (hbin a ha).nonneg
  have hex : ∃ a ∈ s, f a = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ a ∈ s, f a = 0 := fun a ha ↦ (hbin a ha).eq_zero_of_ne_one (hnone a ha)
    have hsum0 : ∑ a ∈ s, f a = 0 := Finset.sum_eq_zero hzero
    linarith
  rcases hex with ⟨a, ha, hfa⟩
  refine ⟨a, ⟨ha, hfa⟩, fun b ⟨hb, hfb⟩ ↦ ?_⟩
  by_contra hne
  have hsub : ({a, b} : Finset α) ⊆ s := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  have hle : ∑ c ∈ ({a, b} : Finset α), f c ≤ ∑ c ∈ s, f c :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun c hc _ ↦ hnn c hc
  rw [Finset.sum_pair (Ne.symm hne), hfa, hfb, hsum] at hle
  linarith

private lemma exists_eq_one_of_sum_binary_ge_one {α : Type*} (s : Finset α)
    {f : α → ℝ} (hbin : ∀ a ∈ s, Optimization.IsBinary (f a)) (hsum : 1 ≤ ∑ a ∈ s, f a) :
    ∃ a ∈ s, f a = 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ a ∈ s, f a = 0 := fun a ha ↦ (hbin a ha).eq_zero_of_ne_one (hnone a ha)
  have hsum0 : ∑ a ∈ s, f a = 0 := Finset.sum_eq_zero hzero
  linarith

/-- Every active department `i ∈ Ω_t` is assigned to a unique zone `k : Fin K`. -/
theorem existsUnique_deptZone {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hbin : IsBinaryVars sol) (hdept : DeptZoneAssignAndOrder inst sol)
    {t : Fin T} {i : Fin D} (hi : i ∈ inst.activeDepts t) :
    ∃! k : Fin K, sol.deptZone t i k = 1 := by
  obtain ⟨k, ⟨_, hk⟩, hunk⟩ := existsUnique_eq_one_of_sum_binary_eq_one Finset.univ
    (fun k _ ↦ hbin.2.2.2.1 t i k) (hdept.2.2.2.2.1 t i hi)
  exact ⟨k, hk, fun k' hk' ↦ hunk k' ⟨Finset.mem_univ k', hk'⟩⟩

/-- Every zone `k : Fin K` contains at least one assigned active department in period `t`. -/
theorem zone_nonempty_assigned {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hbin : IsBinaryVars sol) (hdept : DeptZoneAssignAndOrder inst sol)
    (t : Fin T) (k : Fin K) :
    ∃ i ∈ inst.activeDepts t, sol.deptZone t i k = 1 :=
  exists_eq_one_of_sum_binary_ge_one (inst.activeDepts t)
    (fun i _ ↦ hbin.2.2.2.1 t i k) (hdept.2.2.2.2.2 t k)

/-- Unique assigned zone of an active department `i ∈ Ω_t` in period `t`. -/
noncomputable def assignedZone {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hbin : IsBinaryVars sol) (hdept : DeptZoneAssignAndOrder inst sol)
    (t : Fin T) {i : Fin D} (hi : i ∈ inst.activeDepts t) : Fin K :=
  Classical.choose (existsUnique_deptZone hbin hdept hi).exists

/-- The assigned zone indicator `b_{i, assignedZone, t}` equals `1`. -/
theorem assignedZone_spec {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hbin : IsBinaryVars sol) (hdept : DeptZoneAssignAndOrder inst sol)
    (t : Fin T) {i : Fin D} (hi : i ∈ inst.activeDepts t) :
    sol.deptZone t i (assignedZone hbin hdept t hi) = 1 :=
  Classical.choose_spec (existsUnique_deptZone hbin hdept hi).exists

/-- Characterization of `assignedZone` via `b_{ikt} = 1`. -/
theorem assignedZone_eq_iff {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hbin : IsBinaryVars sol) (hdept : DeptZoneAssignAndOrder inst sol)
    (t : Fin T) {i : Fin D} (hi : i ∈ inst.activeDepts t) (k : Fin K) :
    assignedZone hbin hdept t hi = k ↔ sol.deptZone t i k = 1 := by
  constructor
  · rintro rfl; exact assignedZone_spec hbin hdept t hi
  · intro hk
    exact (existsUnique_deptZone hbin hdept hi).unique
      (assignedZone_spec hbin hdept t hi) hk

/-- Distinct active departments assigned to the same zone `k` do not overlap along the zone's
active orientation axis (`x` when `β_k = 0`, `y` when `β_k = 1`). -/
theorem sameZone_dept_separated {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hbin : IsBinaryVars sol) (hdept : DeptZoneAssignAndOrder inst sol)
    {t : Fin T} {k : Fin K} {i j : Fin D}
    (hi : i ∈ inst.activeDepts t) (hj : j ∈ inst.activeDepts t) (hij : i ≠ j)
    (hbi : sol.deptZone t i k = 1) (hbj : sol.deptZone t j k = 1) :
    (sol.zoneOrient k = 0 →
      sol.center t i .x + sol.halfLen t i .x ≤ sol.center t j .x - sol.halfLen t j .x ∨
      sol.center t j .x + sol.halfLen t j .x ≤ sol.center t i .x - sol.halfLen t i .x) ∧
    (sol.zoneOrient k = 1 →
      sol.center t i .y + sol.halfLen t i .y ≤ sol.center t j .y - sol.halfLen t j .y ∨
      sol.center t j .y + sol.halfLen t j .y ≤ sol.center t i .y - sol.halfLen t i .y) := by
  have sep_axis : ∀ (r : Axis) (i0 j0 : Fin D),
      i0 ∈ inst.activeDepts t → j0 ∈ inst.activeDepts t → i0 ≠ j0 →
      sol.deptPrec t i0 j0 r + sol.deptPrec t j0 i0 r ≥ 1 →
      sol.center t i0 r + sol.halfLen t i0 r ≤ sol.center t j0 r - sol.halfLen t j0 r ∨
      sol.center t j0 r + sol.halfLen t j0 r ≤ sol.center t i0 r - sol.halfLen t i0 r := by
    intro r i0 j0 hi0 hj0 hne hge
    rcases hbin.2.1 t i0 j0 r with h1 | h1 <;> rcases hbin.2.1 t j0 i0 r with h2 | h2
    · linarith
    · right; have h := hdept.2.2.2.1 t j0 i0 r hj0 hi0 hne.symm; rw [h2] at h; linarith
    · left; have h := hdept.2.2.2.1 t i0 j0 r hi0 hj0 hne; rw [h1] at h; linarith
    · left; have h := hdept.2.2.2.1 t i0 j0 r hi0 hj0 hne; rw [h1] at h; linarith
  constructor
  · intro hβ
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hge := hdept.1 t k i j hi hj hlt
      rw [hbi, hbj, hβ] at hge
      exact sep_axis .x i j hi hj hij (by linarith)
    · have hge := hdept.1 t k j i hj hi hlt
      rw [hbi, hbj, hβ] at hge
      rw [or_comm]
      exact sep_axis .x j i hj hi hij.symm (by linarith)
  · intro hβ
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hge := hdept.2.1 t k i j hi hj hlt
      rw [hbi, hbj, hβ] at hge
      exact sep_axis .y i j hi hj hij (by linarith)
    · have hge := hdept.2.1 t k j i hj hi hlt
      rw [hbi, hbj, hβ] at hge
      rw [or_comm]
      exact sep_axis .y j i hj hi hij.symm (by linarith)

/-- Every active department rectangle lies inside the rectangle of its assigned zone `k`
and inside the facility `[0, L^x] × [0, L^y]`. -/
theorem deptInAssignedZone {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hz : ZoneNonOverlap inst sol) (hdz : DeptInZoneBounds inst sol)
    {t : Fin T} {k : Fin K} {i : Fin D} (hi : i ∈ inst.activeDepts t)
    (hbi : sol.deptZone t i k = 1) :
    sol.zoneBound t k .west ≤ sol.center t i .x - sol.halfLen t i .x ∧
    sol.center t i .x + sol.halfLen t i .x ≤ sol.zoneBound t k .east ∧
    sol.zoneBound t k .south ≤ sol.center t i .y - sol.halfLen t i .y ∧
    sol.center t i .y + sol.halfLen t i .y ≤ sol.zoneBound t k .north ∧
    0 ≤ sol.center t i .x - sol.halfLen t i .x ∧
    sol.center t i .x + sol.halfLen t i .x ≤ inst.facilityLen .x ∧
    0 ≤ sol.center t i .y - sol.halfLen t i .y ∧
    sol.center t i .y + sol.halfLen t i .y ≤ inst.facilityLen .y := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hdz t k i hi
  rw [hbi, sub_self, mul_zero] at hx1 hx2 hy1 hy2
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith [hz.2.2.2.2.2.2.2.1 t k],
    by linarith [hz.2.2.2.2.2.1 t k],
    by linarith [hz.2.2.2.2.2.2.2.2 t k],
    by linarith [hz.2.2.2.2.2.2.1 t k]⟩

/-- Distinct active departments assigned to distinct zones are separated horizontally or
vertically as a consequence of zone non-overlap and zone containment. -/
theorem diffZone_dept_separated {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hbin : IsBinaryVars sol) (hz : ZoneNonOverlap inst sol) (hdz : DeptInZoneBounds inst sol)
    {t : Fin T} {k h : Fin K} {i j : Fin D}
    (hi : i ∈ inst.activeDepts t) (hj : j ∈ inst.activeDepts t) (hkh : k ≠ h)
    (hbi : sol.deptZone t i k = 1) (hbj : sol.deptZone t j h = 1) :
    sol.center t i .x + sol.halfLen t i .x ≤ sol.center t j .x - sol.halfLen t j .x ∨
    sol.center t j .x + sol.halfLen t j .x ≤ sol.center t i .x - sol.halfLen t i .x ∨
    sol.center t i .y + sol.halfLen t i .y ≤ sol.center t j .y - sol.halfLen t j .y ∨
    sol.center t j .y + sol.halfLen t j .y ≤ sol.center t i .y - sol.halfLen t i .y := by
  have hiB := deptInAssignedZone hz hdz hi hbi
  have hjB := deptInAssignedZone hz hdz hj hbj
  rcases hz.zone_separated hbin hkh with hsep | hsep | hsep | hsep
  · left; linarith [hiB.2.1, hjB.1]
  · right; left; linarith [hjB.2.1, hiB.1]
  · right; right; left; linarith [hiB.2.2.2.1, hjB.2.2.1]
  · right; right; right; linarith [hjB.2.2.2.1, hiB.2.2.1]

/-- Full width of department `i` in period `t` (zero when inactive). -/
def deptWidth (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D)
    (t : Fin T) (i : Fin D) : ℝ :=
  if i ∈ inst.activeDepts t then 2 * sol.halfLen t i .x else 0

/-- Full height of department `i` in period `t` (zero when inactive). -/
def deptHeight (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D)
    (t : Fin T) (i : Fin D) : ℝ :=
  if i ∈ inst.activeDepts t then 2 * sol.halfLen t i .y else 0

lemma deptWidth_of_mem {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    {t : Fin T} {i : Fin D} (hi : i ∈ inst.activeDepts t) :
    deptWidth inst sol t i = 2 * sol.halfLen t i .x := by simp [deptWidth, hi]

lemma deptHeight_of_mem {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    {t : Fin T} {i : Fin D} (hi : i ∈ inst.activeDepts t) :
    deptHeight inst sol t i = 2 * sol.halfLen t i .y := by simp [deptHeight, hi]

/-- Active departments in period `t` form an axis-parallel rectangle packing inside
`[0, L^x] × [0, L^y]`. -/
theorem deptRectPacking {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hbin : IsBinaryVars sol) (hz : ZoneNonOverlap inst sol)
    (hdept : DeptZoneAssignAndOrder inst sol) (hdz : DeptInZoneBounds inst sol)
    (hLx : 0 ≤ inst.facilityLen .x) (hLy : 0 ≤ inst.facilityLen .y) (t : Fin T) :
    EuclideanGeometry.IsAxisParallelRectPacking (deptWidth inst sol t) (deptHeight inst sol t)
      (inst.facilityLen .x) (inst.facilityLen .y)
      (fun i ↦ sol.center t i .x - sol.halfLen t i .x)
      (fun i ↦ sol.center t i .y - sol.halfLen t i .y) := by
  have mem_of_pos : ∀ {i : Fin D},
      0 < deptWidth inst sol t i ∧ 0 < deptHeight inst sol t i → i ∈ inst.activeDepts t := by
    intro i ⟨hw, _⟩
    by_contra hnot
    simp only [deptWidth, hnot, ↓reduceIte] at hw
    linarith
  refine ⟨hLx, hLy, fun i hiPos ↦ ?_, fun i j hij hiPos hjPos ↦ ?_⟩
  · have hi := mem_of_pos hiPos
    let k := assignedZone hbin hdept t hi
    have hk := assignedZone_spec hbin hdept t hi
    have hbox := deptInAssignedZone hz hdz hi hk
    rw [deptWidth_of_mem hi, deptHeight_of_mem hi]
    exact ⟨hbox.2.2.2.2.1, by linarith [hbox.2.2.2.2.2.1],
      hbox.2.2.2.2.2.2.1, by linarith [hbox.2.2.2.2.2.2.2]⟩
  · have hi := mem_of_pos hiPos
    have hj := mem_of_pos hjPos
    let k := assignedZone hbin hdept t hi
    let h := assignedZone hbin hdept t hj
    have hbi := assignedZone_spec hbin hdept t hi
    have hbj := assignedZone_spec hbin hdept t hj
    rw [deptWidth_of_mem hi, deptWidth_of_mem hj, deptHeight_of_mem hi, deptHeight_of_mem hj]
    by_cases hkh : k = h
    · have hbj' : sol.deptZone t j k = 1 := hkh ▸ hbj
      have hsep := sameZone_dept_separated hbin hdept hi hj hij hbi hbj'
      rcases hbin.1 k with hβ | hβ
      · rcases hsep.1 hβ with h1 | h2
        · left; linarith
        · right; left; linarith
      · rcases hsep.2 hβ with h1 | h2
        · right; right; left; linarith
        · right; right; right; linarith
    · rcases diffZone_dept_separated hbin hz hdz hi hj hkh hbi hbj with h1 | h2 | h3 | h4
      · left; linarith
      · right; left; linarith
      · right; right; left; linarith
      · right; right; right; linarith

/-- Every feasible `ZDFLP` solution yields an axis-parallel rectangle packing of active
departments inside `[0, L^x] × [0, L^y]` in every period `t`. -/
theorem IsFeasible.deptRectPacking {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hwf : IsWellFormedInstance inst) (hfeas : IsFeasible inst sol) (t : Fin T) :
    EuclideanGeometry.IsAxisParallelRectPacking (deptWidth inst sol t) (deptHeight inst sol t)
      (inst.facilityLen .x) (inst.facilityLen .y)
      (fun i ↦ sol.center t i .x - sol.halfLen t i .x)
      (fun i ↦ sol.center t i .y - sol.halfLen t i .y) :=
  Papers.arxiv_2309_02453.deptRectPacking hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1
    (hwf.1 .x) (hwf.1 .y) t

/-- Sum of realized active department areas in period `t` cannot exceed `L^x * L^y`. -/
theorem IsFeasible.sum_deptArea_le {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hwf : IsWellFormedInstance inst) (hfeas : IsFeasible inst sol) (t : Fin T) :
    ∑ i ∈ inst.activeDepts t, (2 * sol.halfLen t i .x) * (2 * sol.halfLen t i .y) ≤
      inst.facilityLen .x * inst.facilityLen .y := by
  have hpack := hfeas.deptRectPacking hwf t
  have hsum := EuclideanGeometry.sum_mul_le_mul_of_isAxisParallelRectPacking hpack
    (inst.activeDepts t) fun i hi ↦ by
      have ha := hfeas.2.2.2.2.2.2.2.2 t i hi
      rw [deptWidth_of_mem hi, deptHeight_of_mem hi]
      exact ⟨by linarith [ha.1], by linarith [ha.2.1]⟩
  have hcongr : ∑ i ∈ inst.activeDepts t, deptWidth inst sol t i * deptHeight inst sol t i =
      ∑ i ∈ inst.activeDepts t, (2 * sol.halfLen t i .x) * (2 * sol.halfLen t i .y) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [deptWidth_of_mem hi, deptHeight_of_mem hi]
  linarith

/-- Under exact hyperbolic area feasibility, the sum of required minimum areas `a_{it}` in
period `t` cannot exceed the facility area `L^x * L^y`. -/
theorem IsFeasibleExactArea.sum_minArea_le {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (hwf : IsWellFormedInstance inst)
    (hexact : IsFeasibleExactArea inst sol) (t : Fin T) :
    ∑ i ∈ inst.activeDepts t, inst.minArea t i ≤ inst.facilityLen .x * inst.facilityLen .y := by
  have hpack := Papers.arxiv_2309_02453.deptRectPacking hexact.1 hexact.2.1 hexact.2.2.1
    hexact.2.2.2.1 (hwf.1 .x) (hwf.1 .y) t
  have hsum := EuclideanGeometry.sum_mul_le_mul_of_isAxisParallelRectPacking hpack
    (inst.activeDepts t) fun i hi ↦ by
      have ha := hexact.2.2.2.2.2.2.2.2 t i hi
      rw [deptWidth_of_mem hi, deptHeight_of_mem hi]
      exact ⟨by linarith [ha.1], by linarith [ha.2.1]⟩
  have hle : ∑ i ∈ inst.activeDepts t, inst.minArea t i ≤
      ∑ i ∈ inst.activeDepts t, deptWidth inst sol t i * deptHeight inst sol t i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [deptWidth_of_mem hi, deptHeight_of_mem hi]
    have ha := (hexact.2.2.2.2.2.2.2.2 t i hi).2.2
    linarith
  exact hle.trans hsum

end DeptPacking

/-! ### 6. I/O placement, Big-$M$ tracking, area outer approximation, and cost bounds -/

section IOBigMAreaAndCost

variable {T K D Δ : ℕ}

/-- Every active department's I/O point lies within the closed rectangle of that department. -/
theorem ioCoord_mem_deptBox {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hio : IORectilinearDistAndPos inst sol) {t : Fin T} {i : Fin D}
    (hi : i ∈ inst.activeDepts t) :
    sol.ioCoord t i .x ∈
        Set.Icc (sol.center t i .x - sol.halfLen t i .x)
          (sol.center t i .x + sol.halfLen t i .x) ∧
      sol.ioCoord t i .y ∈
        Set.Icc (sol.center t i .y - sol.halfLen t i .y)
          (sol.center t i .y + sol.halfLen t i .y) :=
  ⟨hio.2.1 t i hi .x, hio.2.1 t i hi .y⟩

/-- For an active department assigned to an `x`-oriented zone (`β_k = 0`), the `x`-coordinate
of its I/O point equals its center `c_{it}^x`. -/
theorem ioCoord_center_of_xZone {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hio : IORectilinearDistAndPos inst sol) {t : Fin T} {k : Fin K} {i : Fin D}
    (hi : i ∈ inst.activeDepts t) (hbi : sol.deptZone t i k = 1) (hβ : sol.zoneOrient k = 0) :
    sol.ioCoord t i .x = sol.center t i .x := by
  have hx := hio.2.2.1 t k i hi
  rw [hbi, hβ, sub_self, add_zero, mul_zero, sub_zero, add_zero] at hx
  exact le_antisymm hx.2 hx.1

/-- For an active department assigned to a `y`-oriented zone (`β_k = 1`), the `y`-coordinate
of its I/O point equals its center `c_{it}^y`. -/
theorem ioCoord_center_of_yZone {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hio : IORectilinearDistAndPos inst sol) {t : Fin T} {k : Fin K} {i : Fin D}
    (hi : i ∈ inst.activeDepts t) (hbi : sol.deptZone t i k = 1) (hβ : sol.zoneOrient k = 1) :
    sol.ioCoord t i .y = sol.center t i .y := by
  have hy := hio.2.2.2 t k i hi
  rw [hbi, hβ] at hy
  linarith [hy.1, hy.2]

/-- If a zone boundary relocation indicator vanishes (`o_{kt}^r = 0`), then that zone boundary
is unchanged from period `t - 1`. -/
theorem ZoneRelocTrack.eq_prev_of_zero {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hzr : ZoneRelocTrack inst sol) {t : Fin T} (ht : 0 < t.val) {k : Fin K} {r : CardinalDir}
    (h0 : sol.zoneBoundReloc t k r = 0) :
    sol.zoneBound t k r = sol.zoneBound (prevPeriod t) k r := by
  have h := hzr t ht k r
  rw [h0, mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- If a department relocation indicator vanishes (`v_{it} = 0`), then the department center is
unchanged from period `t - 1` along both axes. -/
theorem DeptRelocTrack.center_eq_prev_of_zero {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (hdr : DeptRelocTrack inst sol) {t : Fin T} (ht : 0 < t.val)
    {i : Fin D} (hi : i ∈ inst.activeDepts t) (r : Axis) (h0 : sol.deptReloc t i = 0) :
    sol.center t i r = sol.center (prevPeriod t) i r := by
  have h := hdr.1 t ht i hi r
  rw [h0, mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- If a department relocation indicator vanishes (`v_{it} = 0`), then the department half-side
lengths are unchanged from period `t - 1` along both axes. -/
theorem DeptRelocTrack.halfLen_eq_prev_of_zero {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (hdr : DeptRelocTrack inst sol) {t : Fin T} (ht : 0 < t.val)
    {i : Fin D} (hi : i ∈ inst.activeDepts t) (r : Axis) (h0 : sol.deptReloc t i = 0) :
    sol.halfLen t i r = sol.halfLen (prevPeriod t) i r := by
  have h := hdr.2.1 t ht i hi r
  rw [h0, mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Under `ZoneNonOverlap` and `bigMLowerBoundSufficient`, every zone-boundary shift across
consecutive periods is bounded by `inst.bigM`. -/
theorem bigMLowerBoundSufficient_zoneReloc {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (hM : bigMLowerBoundSufficient inst)
    (hz : ZoneNonOverlap inst sol) (t : Fin T) (k : Fin K) (r : CardinalDir) :
    |sol.zoneBound t k r - sol.zoneBound (prevPeriod t) k r| ≤ inst.bigM := by
  have bound_le : ∀ t' : Fin T,
      (r = .east ∨ r = .west → 0 ≤ sol.zoneBound t' k r ∧
        sol.zoneBound t' k r ≤ inst.facilityLen .x) ∧
      (r = .north ∨ r = .south → 0 ≤ sol.zoneBound t' k r ∧
        sol.zoneBound t' k r ≤ inst.facilityLen .y) := by
    intro t'
    constructor
    · rintro (rfl | rfl)
      · exact ⟨(hz.2.2.2.2.2.2.2.1 t' k).trans (hz.2.1 t' k), hz.2.2.2.2.2.1 t' k⟩
      · exact ⟨hz.2.2.2.2.2.2.2.1 t' k,
          (hz.2.1 t' k).trans (hz.2.2.2.2.2.1 t' k)⟩
    · rintro (rfl | rfl)
      · exact ⟨(hz.2.2.2.2.2.2.2.2 t' k).trans (hz.2.2.2.1 t' k), hz.2.2.2.2.2.2.1 t' k⟩
      · exact ⟨hz.2.2.2.2.2.2.2.2 t' k,
          (hz.2.2.2.1 t' k).trans (hz.2.2.2.2.2.2.1 t' k)⟩
  cases r
  · have hMx : inst.facilityLen .x ≤ inst.bigM := (le_max_left _ _).trans hM.1
    obtain ⟨h1a, h1b⟩ := (bound_le t).1 (Or.inl rfl)
    obtain ⟨h2a, h2b⟩ := (bound_le (prevPeriod t)).1 (Or.inl rfl)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · have hMx : inst.facilityLen .x ≤ inst.bigM := (le_max_left _ _).trans hM.1
    obtain ⟨h1a, h1b⟩ := (bound_le t).1 (Or.inr rfl)
    obtain ⟨h2a, h2b⟩ := (bound_le (prevPeriod t)).1 (Or.inr rfl)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · have hMy : inst.facilityLen .y ≤ inst.bigM := (le_max_right _ _).trans hM.1
    obtain ⟨h1a, h1b⟩ := (bound_le t).2 (Or.inr rfl)
    obtain ⟨h2a, h2b⟩ := (bound_le (prevPeriod t)).2 (Or.inr rfl)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · have hMy : inst.facilityLen .y ≤ inst.bigM := (le_max_right _ _).trans hM.1
    obtain ⟨h1a, h1b⟩ := (bound_le t).2 (Or.inl rfl)
    obtain ⟨h2a, h2b⟩ := (bound_le (prevPeriod t)).2 (Or.inl rfl)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Under `bigMLowerBoundSufficient`, any department centers inside `[0, L^r]` and nonnegative
half-lengths bounded by `maxSideLen / 2` have inter-period differences at most `inst.bigM`. -/
theorem bigMLowerBoundSufficient_deptReloc {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (hM : bigMLowerBoundSufficient inst)
    {t : Fin T} {i : Fin D} {r : Axis}
    (hc1 : 0 ≤ sol.center t i r ∧ sol.center t i r ≤ inst.facilityLen r)
    (hc2 : 0 ≤ sol.center (prevPeriod t) i r ∧
      sol.center (prevPeriod t) i r ≤ inst.facilityLen r)
    (hl1 : 0 ≤ sol.halfLen t i r ∧ 2 * sol.halfLen t i r ≤ inst.maxSideLen t i r)
    (hl2 : 0 ≤ sol.halfLen (prevPeriod t) i r ∧
      2 * sol.halfLen (prevPeriod t) i r ≤ inst.maxSideLen (prevPeriod t) i r) :
    |sol.center t i r - sol.center (prevPeriod t) i r| ≤ inst.bigM ∧
      |sol.halfLen t i r - sol.halfLen (prevPeriod t) i r| ≤ inst.bigM := by
  have hLr : inst.facilityLen r ≤ inst.bigM := by
    cases r
    · exact (le_max_left _ _).trans hM.1
    · exact (le_max_right _ _).trans hM.1
  have hL1 : sol.halfLen t i r ≤ inst.bigM := by
    have := hM.2 t i r; linarith [hl1.2]
  have hL2 : sol.halfLen (prevPeriod t) i r ≤ inst.bigM := by
    have := hM.2 (prevPeriod t) i r; linarith [hl2.2]
  rw [abs_le, abs_le]
  exact ⟨⟨by linarith [hc1.1, hc2.2], by linarith [hc1.2, hc2.1]⟩,
    ⟨by linarith [hl1.1], by linarith [hl2.1]⟩⟩

/-- Sufficiency of `facilityLen` as the big-$M$ constant in department-to-zone containment
constraints whenever `b_{ikt} = 0`, department boxes lie in `[0, L^x] × [0, L^y]`, and zones
satisfy `ZoneNonOverlap`. -/
theorem deptInZoneBounds_sufficient {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hz : ZoneNonOverlap inst sol) {t : Fin T} {k : Fin K} {i : Fin D}
    (hb0 : sol.deptZone t i k = 0)
    (hdx0 : 0 ≤ sol.center t i .x - sol.halfLen t i .x)
    (hdx1 : sol.center t i .x + sol.halfLen t i .x ≤ inst.facilityLen .x)
    (hdy0 : 0 ≤ sol.center t i .y - sol.halfLen t i .y)
    (hdy1 : sol.center t i .y + sol.halfLen t i .y ≤ inst.facilityLen .y) :
    sol.center t i .x + sol.halfLen t i .x ≤
      sol.zoneBound t k .east + inst.facilityLen .x * (1 - sol.deptZone t i k) ∧
    sol.center t i .x - sol.halfLen t i .x ≥
      sol.zoneBound t k .west - inst.facilityLen .x * (1 - sol.deptZone t i k) ∧
    sol.center t i .y + sol.halfLen t i .y ≤
      sol.zoneBound t k .north + inst.facilityLen .y * (1 - sol.deptZone t i k) ∧
    sol.center t i .y - sol.halfLen t i .y ≥
      sol.zoneBound t k .south - inst.facilityLen .y * (1 - sol.deptZone t i k) := by
  rw [hb0, sub_zero, mul_one]
  have hqwe := hz.2.1 t k
  have hqsn := hz.2.2.2.1 t k
  have hqe := hz.2.2.2.2.2.1 t k
  have hqn := hz.2.2.2.2.2.2.1 t k
  have hqw := hz.2.2.2.2.2.2.2.1 t k
  have hqs := hz.2.2.2.2.2.2.2.2 t k
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Sufficiency of `facilityLen` in the I/O centerline constraints when the active indicator
coefficient `1 - b_{ikt} + β_k` (for `x`) or `2 - b_{ikt} - β_k` (for `y`) is at least `1`. -/
theorem ioCenterline_bigM_sufficient {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    {t : Fin T} {k : Fin K} {i : Fin D}
    (hcx0 : 0 ≤ sol.center t i .x) (hcxL : sol.center t i .x ≤ inst.facilityLen .x)
    (hgx0 : 0 ≤ sol.ioCoord t i .x) (hgxL : sol.ioCoord t i .x ≤ inst.facilityLen .x)
    (hcy0 : 0 ≤ sol.center t i .y) (hcyL : sol.center t i .y ≤ inst.facilityLen .y)
    (hgy0 : 0 ≤ sol.ioCoord t i .y) (hgyL : sol.ioCoord t i .y ≤ inst.facilityLen .y) :
    (1 ≤ 1 - sol.deptZone t i k + sol.zoneOrient k →
      sol.center t i .x -
          inst.facilityLen .x * (1 - sol.deptZone t i k + sol.zoneOrient k) ≤
        sol.ioCoord t i .x ∧
      sol.ioCoord t i .x ≤
        sol.center t i .x +
          inst.facilityLen .x * (1 - sol.deptZone t i k + sol.zoneOrient k)) ∧
    (1 ≤ 2 - sol.deptZone t i k - sol.zoneOrient k →
      sol.center t i .y -
          inst.facilityLen .y * (2 - sol.deptZone t i k - sol.zoneOrient k) ≤
        sol.ioCoord t i .y ∧
      sol.ioCoord t i .y ≤
        sol.center t i .y +
          inst.facilityLen .y * (2 - sol.deptZone t i k - sol.zoneOrient k)) := by
  refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
  · have hMx := le_mul_of_one_le_right (hcx0.trans hcxL) hx
    exact ⟨by linarith, by linarith⟩
  · have hMy := le_mul_of_one_le_right (hcy0.trans hcyL) hy
    exact ⟨by linarith, by linarith⟩

/-- Exact hyperbolic area feasibility implies polyhedral outer-approximation feasibility under
nonnegative minimum area parameters. -/
theorem IsFeasibleExactArea.isFeasible {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (ha : ∀ t : Fin T, ∀ i : Fin D, 0 ≤ inst.minArea t i)
    (hexact : IsFeasibleExactArea inst sol) :
    IsFeasible inst sol :=
  ⟨hexact.1, hexact.2.1, hexact.2.2.1, hexact.2.2.2.1, hexact.2.2.2.2.1, hexact.2.2.2.2.2.1,
    hexact.2.2.2.2.2.2.1, hexact.2.2.2.2.2.2.2.1,
    fun t i hi ↦ (hexact.2.2.2.2.2.2.2.2 t i hi).isAreaOuterApprox (ha t i)⟩

/-- Quantitative geometric-grid area guarantee inherited by any outer-approximate feasible `ZDFLP`
solution whose support points form a geometric progression `geomSupportGrid lMin r k`. -/
theorem IsFeasible.geomGrid_area_bound {k : ℕ} {inst : ZDFLPInstance T K D (k + 1)}
    {sol : ZDFLPSolution T K D} (hwf : IsWellFormedInstance inst)
    (hfeas : IsFeasible inst sol) {t : Fin T} {i : Fin D} (hi : i ∈ inst.activeDepts t)
    {lMin r : ℝ} (hlMin : 0 < lMin) (hr : 1 ≤ r)
    (hgrid : inst.supportPts t i = Optimization.HyperbolicArea.geomSupportGrid lMin r k)
    (hxMin : lMin ≤ sol.halfLen t i .x) (hxMax : sol.halfLen t i .x ≤ lMin * r ^ k) :
    (4 * r / (1 + r) ^ 2) * inst.minArea t i ≤
      4 * sol.halfLen t i .x * sol.halfLen t i .y := by
  have happrox := hfeas.2.2.2.2.2.2.2.2 t i hi
  rw [hgrid] at happrox
  exact Optimization.HyperbolicArea.isAreaOuterApprox_geomSupportGrid_area_bound
    (hwf.2.2.2.1 t i) hlMin hr hxMin hxMax happrox

/-- Quantitative uniform-grid area guarantee inherited by any outer-approximate feasible `ZDFLP`
solution whose support points form a uniform progression `unifSupportGrid lMin lMax k`. -/
theorem IsFeasible.unifGrid_area_bound {k : ℕ} {inst : ZDFLPInstance T K D (k + 1)}
    {sol : ZDFLPSolution T K D} (hwf : IsWellFormedInstance inst)
    (hfeas : IsFeasible inst sol) {t : Fin T} {i : Fin D} (hi : i ∈ inst.activeDepts t)
    {lMin lMax : ℝ} (hlMin : 0 < lMin) (hl : lMin ≤ lMax) (hk : 0 < k)
    (hgrid : inst.supportPts t i = Optimization.HyperbolicArea.unifSupportGrid lMin lMax k)
    (hxMin : lMin ≤ sol.halfLen t i .x) (hxMax : sol.halfLen t i .x ≤ lMax) :
    (4 * lMin * (lMin + (lMax - lMin) / (k : ℝ)) /
        (2 * lMin + (lMax - lMin) / (k : ℝ)) ^ 2) * inst.minArea t i ≤
      4 * sol.halfLen t i .x * sol.halfLen t i .y := by
  have happrox := hfeas.2.2.2.2.2.2.2.2 t i hi
  rw [hgrid] at happrox
  exact Optimization.HyperbolicArea.isAreaOuterApprox_unifSupportGrid_area_bound
    (hwf.2.2.2.1 t i) hlMin hl hk hxMin hxMax happrox

/-- Every feasible `ZDFLP` solution on a well-formed instance has nonnegative total cost. -/
theorem IsWellFormedInstance.totalCost_nonneg {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (hwf : IsWellFormedInstance inst) (hfeas : IsFeasible inst sol) :
    0 ≤ totalCost inst sol := by
  have hmh : 0 ≤ materialHandlingCost inst sol := by
    refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun r _ ↦ ?_
    obtain ⟨hp1, hp2, hpne⟩ := hwf.2.2.2.2.2.2.2.1 t p hp
    have hd : 0 ≤ sol.ioDist t p.1 p.2 r :=
      (abs_nonneg _).trans (hfeas.2.2.2.2.2.2.1.1 t p.1 p.2 r hp1 hp2 hpne)
    exact mul_nonneg (mul_nonneg (hwf.2.2.1 t p.1 p.2) (hwf.2.1 t p.1 p.2)) hd
  have hfix : 0 ≤ fixedDeptRelayoutCost inst sol :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hwf.2.2.2.2.2.1 t i).1 (hfeas.1.2.2.2.2.1 t i).nonneg
  have hvar : 0 ≤ varDeptRelayoutCost inst sol := by
    refine Finset.sum_nonneg fun t ht ↦ Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun r _ ↦ ?_
    have htpos : 0 < t.val := (Finset.mem_filter.mp ht).2
    have hu : 0 ≤ sol.centerShift t i r :=
      (abs_nonneg _).trans (hfeas.2.2.2.2.2.2.2.1.2.2 t htpos i hi r)
    exact mul_nonneg (hwf.2.2.2.2.2.1 t i).2 hu
  have hzone : 0 ≤ zoneRelayoutCost inst sol :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hwf.2.2.2.2.2.2.1 t k) (hfeas.1.2.2.2.2.2 t k r).nonneg
  rw [totalCost_def]
  linarith

/-- Lower bound on `totalCost` in terms of exact rectilinear I/O point distances and absolute
inter-period department center displacements. -/
theorem IsWellFormedInstance.totalCost_lower_bound {inst : ZDFLPInstance T K D Δ}
    {sol : ZDFLPSolution T K D} (hwf : IsWellFormedInstance inst) (hfeas : IsFeasible inst sol) :
    (∑ t : Fin T, ∑ p ∈ inst.flowPairs t,
        inst.unitMoveCost t p.1 p.2 * inst.flow t p.1 p.2 *
          ∑ r : Axis, |sol.ioCoord t p.1 r - sol.ioCoord t p.2 r|) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 0 < t.val), ∑ i ∈ inst.activeDepts t,
        inst.varRelayoutCost t i *
          ∑ r : Axis, |sol.center t i r - sol.center (prevPeriod t) i r|) ≤
      totalCost inst sol := by
  have hmh_le : (∑ t : Fin T, ∑ p ∈ inst.flowPairs t,
      inst.unitMoveCost t p.1 p.2 * inst.flow t p.1 p.2 *
        ∑ r : Axis, |sol.ioCoord t p.1 r - sol.ioCoord t p.2 r|) ≤
      materialHandlingCost inst sol := by
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    obtain ⟨hp1, hp2, hpne⟩ := hwf.2.2.2.2.2.2.2.1 t p hp
    have hd := hfeas.2.2.2.2.2.2.1.1 t p.1 p.2 r hp1 hp2 hpne
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg (hwf.2.2.1 t p.1 p.2) (hwf.2.1 t p.1 p.2))
  have hvar_le : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 0 < t.val),
      ∑ i ∈ inst.activeDepts t, inst.varRelayoutCost t i *
        ∑ r : Axis, |sol.center t i r - sol.center (prevPeriod t) i r|) ≤
      varDeptRelayoutCost inst sol := by
    refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have htpos : 0 < t.val := (Finset.mem_filter.mp ht).2
    have hu := hfeas.2.2.2.2.2.2.2.1.2.2 t htpos i hi r
    exact mul_le_mul_of_nonneg_left hu (hwf.2.2.2.2.2.1 t i).2
  have hfix : 0 ≤ fixedDeptRelayoutCost inst sol :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hwf.2.2.2.2.2.1 t i).1 (hfeas.1.2.2.2.2.1 t i).nonneg
  have hzone : 0 ≤ zoneRelayoutCost inst sol :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hwf.2.2.2.2.2.2.1 t k) (hfeas.1.2.2.2.2.2 t k r).nonneg
  rw [totalCost_def]
  linarith

end IOBigMAreaAndCost

/-! ### 7. Concrete multi-period non-vacuity and I/O-interior witnesses -/

section Witnesses

/-- Explicit 2-period, 2-zone, 3-department `ZDFLPInstance` with geometric support grid
`geomSupportGrid 1 2 2`, positive flows, and positive department and zone relocation costs. -/
def witnessInstance : ZDFLPInstance 2 2 3 3 where
  activeDepts _ := Finset.univ
  flowPairs _ := {(0, 1), (1, 2), (0, 2)}
  flow _ i j := if i = j then 0 else 5
  unitMoveCost _ i j := if i = j then 0 else 2
  facilityLen
    | .x => 10
    | .y => 12
  minArea
    | 0, 0 => 8 | 0, 1 => 4 | 0, 2 => 8
    | 1, 0 => 8 | 1, 1 => 6 | 1, 2 => 6
  minSideLen _ _ _ := 2
  maxSideLen _ _ _ := 8
  fixedRelayoutCost _ _ := 10
  varRelayoutCost _ _ := 2
  zoneMoveCost _ _ := 20
  supportPts _ _ := Optimization.HyperbolicArea.geomSupportGrid 1 2 2
  bigM := 12

/-- Explicit feasible solution for `witnessInstance` featuring an `x`-oriented zone (`β₀ = 0`),
a `y`-oriented zone (`β₁ = 1`), zone-boundary and department relocations between periods `0` and
`1`, and a stationary department (`v_{0,1} = 0`) alongside relocating departments (`v_{1,1} = 1`,
`v_{2,1} = 1`). -/
def witnessSolution : ZDFLPSolution 2 2 3 where
  zoneOrient := ![0, 1]
  deptPrec
    | 0, 0, 1, .x => 1 | 0, 0, 2, .x => 1 | 0, 1, 2, .x => 1
    | 1, 0, 1, .x => 1 | 1, 0, 2, .x => 1 | 1, 2, 1, .y => 1
    | _, _, _, _ => 0
  zonePrec
    | _, 0, 1, .x => 1
    | _, _, _, _ => 0
  deptZone
    | 0, 0, 0 => 1 | 0, 1, 0 => 1 | 0, 2, 1 => 1
    | 1, 0, 0 => 1 | 1, 1, 1 => 1 | 1, 2, 1 => 1
    | _, _, _ => 0
  halfLen
    | 0, 0, .x => 1 | 0, 0, .y => 3 | 0, 1, .x => 1 | 0, 1, .y => 2
    | 0, 2, .x => 2 | 0, 2, .y => 2 | 1, 0, .x => 1 | 1, 0, .y => 3
    | 1, 1, .x => 2 | 1, 1, .y => 1 | 1, 2, .x => 2 | 1, 2, .y => 1
  center
    | 0, 0, .x => 1 | 0, 0, .y => 3 | 0, 1, .x => 3 | 0, 1, .y => 2
    | 0, 2, .x => 8 | 0, 2, .y => 2 | 1, 0, .x => 1 | 1, 0, .y => 3
    | 1, 1, .x => 6 | 1, 1, .y => 7 | 1, 2, .x => 6 | 1, 2, .y => 1
  centerShift
    | 1, 1, .x => 3 | 1, 1, .y => 5
    | 1, 2, .x => 2 | 1, 2, .y => 1
    | _, _, _ => 0
  ioCoord
    | 0, 0, .x => 1 | 0, 0, .y => 4 | 0, 1, .x => 3 | 0, 1, .y => 4
    | 0, 2, .x => 6 | 0, 2, .y => 2 | 1, 0, .x => 1 | 1, 0, .y => 3
    | 1, 1, .x => 4 | 1, 1, .y => 7 | 1, 2, .x => 4 | 1, 2, .y => 1
  ioDist t i j r :=
    let g : Fin 2 → Fin 3 → Axis → ℝ
      | 0, 0, .x => 1 | 0, 0, .y => 4 | 0, 1, .x => 3 | 0, 1, .y => 4
      | 0, 2, .x => 6 | 0, 2, .y => 2 | 1, 0, .x => 1 | 1, 0, .y => 3
      | 1, 1, .x => 4 | 1, 1, .y => 7 | 1, 2, .x => 4 | 1, 2, .y => 1
    |g t i r - g t j r|
  deptReloc
    | 1, 1 => 1 | 1, 2 => 1
    | _, _ => 0
  zoneBound
    | 0, 0, .west => 0 | 0, 0, .east => 4 | 0, 0, .south => 0 | 0, 0, .north => 6
    | 0, 1, .west => 6 | 0, 1, .east => 10 | 0, 1, .south => 0 | 0, 1, .north => 4
    | 1, 0, .west => 0 | 1, 0, .east => 2 | 1, 0, .south => 0 | 1, 0, .north => 6
    | 1, 1, .west => 4 | 1, 1, .east => 8 | 1, 1, .south => 0 | 1, 1, .north => 8
  zoneBoundReloc
    | 1, 0, .east => 1
    | 1, 1, .west => 1 | 1, 1, .east => 1 | 1, 1, .north => 1
    | _, _, _ => 0

private lemma witness_hwf : IsWellFormedInstance witnessInstance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by dsimp only [witnessInstance]; norm_num⟩
  · intro r; cases r <;> dsimp only [witnessInstance] <;> norm_num
  · intro t i j; dsimp only [witnessInstance]; split_ifs <;> norm_num
  · intro t i j; dsimp only [witnessInstance]; split_ifs <;> norm_num
  · intro t i; fin_cases t <;> fin_cases i <;> dsimp only [witnessInstance] <;> norm_num
  · intro t i r; dsimp only [witnessInstance]; norm_num
  · intro t i; dsimp only [witnessInstance]; norm_num
  · intro t k; dsimp only [witnessInstance]; norm_num
  · intro t p hp; fin_cases t <;> dsimp only [witnessInstance] at hp ⊢ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp <;>
      rcases hp with rfl | rfl | rfl <;> decide

private lemma witness_hbin : IsBinaryVars witnessSolution := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> dsimp only [witnessSolution] <;> simp [Optimization.isBinary_iff]
  · intro t i j r; fin_cases t <;> fin_cases i <;> fin_cases j <;> cases r <;>
      dsimp only [witnessSolution] <;> simp [Optimization.isBinary_iff]
  · intro t k h r; fin_cases t <;> fin_cases k <;> fin_cases h <;> cases r <;>
      dsimp only [witnessSolution] <;> simp [Optimization.isBinary_iff]
  · intro t i k; fin_cases t <;> fin_cases i <;> fin_cases k <;>
      dsimp only [witnessSolution] <;> simp [Optimization.isBinary_iff]
  · intro t i; fin_cases t <;> fin_cases i <;>
      dsimp only [witnessSolution] <;> simp [Optimization.isBinary_iff]
  · intro t k r; fin_cases t <;> fin_cases k <;> cases r <;>
      dsimp only [witnessSolution] <;> simp [Optimization.isBinary_iff]

private lemma witness_hz : ZoneNonOverlap witnessInstance witnessSolution := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t k h hlt; fin_cases t <;> fin_cases k <;> fin_cases h <;>
      first | exact absurd hlt (by decide) | (dsimp only [witnessSolution]; norm_num)
  · intro t k; fin_cases t <;> fin_cases k <;> dsimp only [witnessSolution] <;> norm_num
  · intro t k h hne; fin_cases t <;> fin_cases k <;> fin_cases h <;>
      first | exact absurd rfl hne | (dsimp only [witnessSolution, witnessInstance]; norm_num)
  · intro t k; fin_cases t <;> fin_cases k <;> dsimp only [witnessSolution] <;> norm_num
  · intro t k h hne; fin_cases t <;> fin_cases k <;> fin_cases h <;>
      first | exact absurd rfl hne | (dsimp only [witnessSolution, witnessInstance]; norm_num)
  · intro t k; fin_cases t <;> fin_cases k <;>
      dsimp only [witnessSolution, witnessInstance] <;> norm_num
  · intro t k; fin_cases t <;> fin_cases k <;>
      dsimp only [witnessSolution, witnessInstance] <;> norm_num
  · intro t k; fin_cases t <;> fin_cases k <;> dsimp only [witnessSolution] <;> norm_num
  · intro t k; fin_cases t <;> fin_cases k <;> dsimp only [witnessSolution] <;> norm_num

private lemma witness_hdept : DeptZoneAssignAndOrder witnessInstance witnessSolution := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t k i j _ _ hij; fin_cases t <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp only [witnessSolution]; norm_num)
  · intro t k i j _ _ hij; fin_cases t <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp only [witnessSolution]; norm_num)
  · intro t r i j _ _ hij; fin_cases t <;> cases r <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp only [witnessSolution]; norm_num)
  · intro t i j r _ _ hij; fin_cases t <;> fin_cases i <;> fin_cases j <;> cases r <;>
      first | exact absurd rfl hij | (dsimp only [witnessSolution, witnessInstance]; norm_num)
  · intro t i _; fin_cases t <;> fin_cases i <;>
      (dsimp only [witnessSolution]; rw [Fin.sum_univ_two]; norm_num)
  · intro t k; fin_cases t <;> fin_cases k <;>
      (dsimp only [witnessInstance, witnessSolution]; rw [Fin.sum_univ_three]; norm_num)

private lemma witness_hdz : DeptInZoneBounds witnessInstance witnessSolution := by
  intro t k i _; fin_cases t <;> fin_cases k <;> fin_cases i <;>
    dsimp only [witnessSolution, witnessInstance] <;> norm_num

private lemma witness_hio : IORectilinearDistAndPos witnessInstance witnessSolution := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t i j r _ _ _; dsimp only [witnessSolution]; exact le_rfl
  · intro t i _ r; fin_cases t <;> fin_cases i <;> cases r <;>
      dsimp only [witnessSolution] <;> norm_num
  · intro t k i _; fin_cases t <;> fin_cases k <;> fin_cases i <;>
      dsimp only [witnessSolution, witnessInstance] <;> norm_num
  · intro t k i _; fin_cases t <;> fin_cases k <;> fin_cases i <;>
      dsimp only [witnessSolution, witnessInstance] <;> norm_num

private lemma witness_hdr : DeptRelocTrack witnessInstance witnessSolution := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht i _ r; fin_cases t
    · exact absurd ht (by decide)
    · fin_cases i <;> cases r <;>
        dsimp only [witnessSolution, witnessInstance, prevPeriod] <;> norm_num
  · intro t ht i _ r; fin_cases t
    · exact absurd ht (by decide)
    · fin_cases i <;> cases r <;>
        dsimp only [witnessSolution, witnessInstance, prevPeriod] <;> norm_num
  · intro t ht i _ r; fin_cases t
    · exact absurd ht (by decide)
    · fin_cases i <;> cases r <;>
        dsimp only [witnessSolution, prevPeriod] <;> norm_num

/-- Joint intended-domain non-vacuity: `witnessInstance` is well-formed with sufficient big-$M$,
and `witnessSolution` satisfies exact hyperbolic area feasibility (`IsFeasibleExactArea`) and
hence polyhedral outer-approximation feasibility (`IsFeasible`), with strictly positive total
cost. -/
theorem witness_isWellFormed_and_isFeasibleExactArea :
    IsWellFormedInstance witnessInstance ∧
      bigMLowerBoundSufficient witnessInstance ∧
      IsFeasibleExactArea witnessInstance witnessSolution ∧
      IsFeasible witnessInstance witnessSolution ∧
      0 < totalCost witnessInstance witnessSolution := by
  have hM : bigMLowerBoundSufficient witnessInstance :=
    ⟨by dsimp only [witnessInstance]; norm_num,
     fun t i r ↦ by dsimp only [witnessInstance]; norm_num⟩
  have hzr : ZoneRelocTrack witnessInstance witnessSolution := by
    intro t ht k r; fin_cases t
    · exact absurd ht (by decide)
    · fin_cases k <;> cases r <;>
        dsimp only [witnessSolution, witnessInstance, prevPeriod] <;> norm_num
  have hshape : DeptShapeBounds witnessInstance witnessSolution := by
    intro t i _ r; fin_cases t <;> fin_cases i <;> cases r <;>
      dsimp only [witnessSolution, witnessInstance] <;> norm_num
  have harea : ∀ t : Fin 2, ∀ i : Fin 3, i ∈ witnessInstance.activeDepts t →
      Optimization.HyperbolicArea.IsHyperbolicArea
        (witnessInstance.minArea t i)
        (witnessSolution.halfLen t i .x) (witnessSolution.halfLen t i .y) := by
    intro t i _; fin_cases t <;> fin_cases i <;>
      dsimp only [witnessInstance, witnessSolution] <;>
      rw [Optimization.HyperbolicArea.isHyperbolicArea_iff] <;> norm_num
  have hexact : IsFeasibleExactArea witnessInstance witnessSolution :=
    ⟨witness_hbin, witness_hz, witness_hdept, witness_hdz, hzr, hshape,
      witness_hio, witness_hdr, harea⟩
  have hfeas : IsFeasible witnessInstance witnessSolution :=
    hexact.isFeasible witness_hwf.2.2.2.1
  have hpos : 0 < totalCost witnessInstance witnessSolution := by
    have hterm_pos :
        0 < witnessInstance.unitMoveCost 0 0 1 * witnessInstance.flow 0 0 1 *
          witnessSolution.ioDist 0 0 1 .x := by
      dsimp only [witnessInstance, witnessSolution]; norm_num
    have hnn_term : ∀ t : Fin 2, ∀ p ∈ witnessInstance.flowPairs t, ∀ r : Axis,
        0 ≤ witnessInstance.unitMoveCost t p.1 p.2 * witnessInstance.flow t p.1 p.2 *
          witnessSolution.ioDist t p.1 p.2 r := by
      intro t p hp r
      obtain ⟨hp1, hp2, hpne⟩ := witness_hwf.2.2.2.2.2.2.2.1 t p hp
      have hd : 0 ≤ witnessSolution.ioDist t p.1 p.2 r :=
        (abs_nonneg _).trans (witness_hio.1 t p.1 p.2 r hp1 hp2 hpne)
      exact mul_nonneg (mul_nonneg (witness_hwf.2.2.1 t p.1 p.2) (witness_hwf.2.1 t p.1 p.2)) hd
    have hinner :
        witnessInstance.unitMoveCost 0 0 1 * witnessInstance.flow 0 0 1 *
            witnessSolution.ioDist 0 0 1 .x ≤
          ∑ p ∈ witnessInstance.flowPairs 0, ∑ r : Axis,
            witnessInstance.unitMoveCost 0 p.1 p.2 * witnessInstance.flow 0 p.1 p.2 *
              witnessSolution.ioDist 0 p.1 p.2 r := by
      refine le_trans (Finset.single_le_sum (f := fun r ↦
          witnessInstance.unitMoveCost 0 0 1 * witnessInstance.flow 0 0 1 *
            witnessSolution.ioDist 0 0 1 r)
          (fun r _ ↦ hnn_term 0 (0, 1) (by decide) r) (Finset.mem_univ Axis.x)) ?_
      exact Finset.single_le_sum (f := fun p : Fin 3 × Fin 3 ↦ ∑ r : Axis,
          witnessInstance.unitMoveCost 0 p.1 p.2 * witnessInstance.flow 0 p.1 p.2 *
            witnessSolution.ioDist 0 p.1 p.2 r)
        (fun p hp ↦ Finset.sum_nonneg fun r _ ↦ hnn_term 0 p hp r)
        (by decide : ((0 : Fin 3), (1 : Fin 3)) ∈ witnessInstance.flowPairs 0)
    have hmh_pos : 0 < materialHandlingCost witnessInstance witnessSolution :=
      lt_of_lt_of_le (hterm_pos.trans_le hinner)
        (Finset.single_le_sum (f := fun t : Fin 2 ↦
            ∑ p ∈ witnessInstance.flowPairs t, ∑ r : Axis,
              witnessInstance.unitMoveCost t p.1 p.2 * witnessInstance.flow t p.1 p.2 *
                witnessSolution.ioDist t p.1 p.2 r)
          (fun t _ ↦ Finset.sum_nonneg fun p hp ↦
            Finset.sum_nonneg fun r _ ↦ hnn_term t p hp r)
          (Finset.mem_univ 0))
    have hfix : 0 ≤ fixedDeptRelayoutCost witnessInstance witnessSolution :=
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (witness_hwf.2.2.2.2.2.1 t i).1 (witness_hbin.2.2.2.2.1 t i).nonneg
    have hvar : 0 ≤ varDeptRelayoutCost witnessInstance witnessSolution := by
      refine Finset.sum_nonneg fun t ht ↦ Finset.sum_nonneg fun i hi ↦
        Finset.sum_nonneg fun r _ ↦ ?_
      exact mul_nonneg (witness_hwf.2.2.2.2.2.1 t i).2
        ((abs_nonneg _).trans (witness_hdr.2.2 t (Finset.mem_filter.mp ht).2 i hi r))
    have hzone : 0 ≤ zoneRelayoutCost witnessInstance witnessSolution :=
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦
        mul_nonneg (witness_hwf.2.2.2.2.2.2.1 t k) (witness_hbin.2.2.2.2.2 t k r).nonneg
    rw [totalCost_def]
    linarith
  exact ⟨witness_hwf, hM, hexact, hfeas, hpos⟩

/-- Remark witness validating the paper's observation that the MIP I/O constraints allow an
active department's I/O point to lie strictly in the interior of both its department box and
its assigned zone (department `0` in period `1` at `(1, 3)` inside `[0, 2] × [0, 6]`). -/
theorem witness_ioCoord_strict_interior :
    IsFeasibleExactArea witnessInstance witnessSolution ∧
      witnessSolution.zoneBound 1 0 .west < witnessSolution.ioCoord 1 0 .x ∧
      witnessSolution.ioCoord 1 0 .x < witnessSolution.zoneBound 1 0 .east ∧
      witnessSolution.zoneBound 1 0 .south < witnessSolution.ioCoord 1 0 .y ∧
      witnessSolution.ioCoord 1 0 .y < witnessSolution.zoneBound 1 0 .north := by
  refine ⟨witness_isWellFormed_and_isFeasibleExactArea.2.2.1, ?_⟩
  dsimp only [witnessSolution]; norm_num

end Witnesses

end Papers.arxiv_2309_02453
