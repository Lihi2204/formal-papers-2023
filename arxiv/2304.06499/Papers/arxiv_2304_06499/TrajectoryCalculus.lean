module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Segal, Aharon Bar-Gill, Nahum
   Shimkin, "Altitude-Loss Optimal Glides in Engine Failure Emergencies -- Accounting for Ground
   Obstacles and Wind", arXiv:2304.06499 (v1), https://arxiv.org/abs/2304.06499v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06499.FreeSpaceGlide

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Local Obstacle Map, Direct Reachability, and Trajectory Calculus (`arXiv:2304.06499v1`)

This module formalizes Section III.A, Definitions 1–3 of Section III.B, and the trajectory
calculus and Bellman optimality machinery of Segal, Bar-Gill, and Shimkin (`arXiv:2304.06499v1`),
proved under standard Lean axioms:

* **Section III.A (Definition 1)**: local obstacle function `LO(X, Y; P_A, Z_A)`, free space
  `FREE`, local obstacles set `OBST`, and single connected obstacles.
* **Section III.B (Definitions 2–3)**: convex combinations from `P_A`, direct reachability
  (bridged to `EuclideanGeometry.visibleIn` and `EuclideanGeometry.visPolygon`), and the
  potentially reachable set.
* **Trajectory calculus & Bellman optimality**: prefix, suffix, and concatenation operations for
  both `FreeSpaceTrajectory` and `FeasibleTrajectory`, altitude weakening, prefix replacement,
  feasibility bridge (`pos_mem_freeSpace`), straight-line optimality for directly reachable
  targets, and Bellman optimality (`IsALOTrajectory.prefix_isALO`, `IsALOTrajectory.suffix_isALO`).
-/

public section

namespace Papers.arxiv_2304_06499

open Real MeasureTheory
open scoped Topology

/-! ### 1. Local Obstacle Function and Definition 1 (Section III.A) -/

/-- Local obstacle function `LO(P; P_A, Z_A) = -Z_A - M(P - P_A) - DTM(P)` giving the elevation
above ground level after an ALO straight glide from `(P_A, Z_A)` to `P`
(Section III.A, Eq. `eq:LO`). -/
noncomputable def AircraftParams.localObstacleFn (p : AircraftParams)
    (W : EuclideanSpace ℝ (Fin 2)) (DTM : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Z_A - p.aloManifold W (P - P_A) - DTM P

/-- Definitional unfolding of `AircraftParams.localObstacleFn`. -/
theorem AircraftParams.localObstacleFn_def (p : AircraftParams)
    (W : EuclideanSpace ℝ (Fin 2)) (DTM : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) (P : EuclideanSpace ℝ (Fin 2)) :
    p.localObstacleFn W DTM P_A Z_A P = -Z_A - p.aloManifold W (P - P_A) - DTM P := by rfl

/-- The local obstacle function is continuous when `‖W‖ < V_{max}` and `DTM` is continuous. -/
theorem AircraftParams.continuous_localObstacleFn (p : AircraftParams)
    {W : EuclideanSpace ℝ (Fin 2)} {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ‖W‖ < p.V_max) (hDTM : Continuous DTM) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) :
    Continuous (p.localObstacleFn W DTM P_A Z_A) := by
  have hfn : p.localObstacleFn W DTM P_A Z_A =
      fun P => -Z_A - p.aloManifold W (P - P_A) - DTM P := rfl
  rw [hfn]
  have halo : Continuous (fun P : EuclideanSpace ℝ (Fin 2) => p.aloManifold W (P - P_A)) :=
    (p.continuous_aloManifold hW).comp (continuous_id.sub continuous_const)
  exact (continuous_const.sub halo).sub hDTM

/-- Local free space `FREE = {P | LO(P; P_A, Z_A) ≥ 0}` from `(P_A, Z_A)`
(Section III.A, Definition 1(a)). -/
def AircraftParams.freeSpace (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | 0 ≤ p.localObstacleFn W DTM P_A Z_A P}

/-- Definitional unfolding of `AircraftParams.freeSpace`. -/
theorem AircraftParams.freeSpace_def (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) :
    p.freeSpace W DTM P_A Z_A = {P | 0 ≤ p.localObstacleFn W DTM P_A Z_A P} := by rfl

/-- Membership characterization of `AircraftParams.freeSpace`. -/
@[simp]
theorem AircraftParams.mem_freeSpace_iff (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ p.freeSpace W DTM P_A Z_A ↔ 0 ≤ p.localObstacleFn W DTM P_A Z_A P := by rfl

/-- `FREE` is closed when `‖W‖ < V_{max}` and `DTM` is continuous. -/
theorem AircraftParams.isClosed_freeSpace (p : AircraftParams)
    {W : EuclideanSpace ℝ (Fin 2)} {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ‖W‖ < p.V_max) (hDTM : Continuous DTM) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) :
    IsClosed (p.freeSpace W DTM P_A Z_A) :=
  isClosed_le continuous_const (p.continuous_localObstacleFn hW hDTM P_A Z_A)

/-- Local obstacles set `OBST = {P | LO(P; P_A, Z_A) < 0}` from `(P_A, Z_A)`
(Section III.A, Definition 1(b)). -/
def AircraftParams.localObstaclesSet (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | p.localObstacleFn W DTM P_A Z_A P < 0}

/-- Definitional unfolding of `AircraftParams.localObstaclesSet`. -/
theorem AircraftParams.localObstaclesSet_def (p : AircraftParams)
    (W : EuclideanSpace ℝ (Fin 2)) (DTM : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) :
    p.localObstaclesSet W DTM P_A Z_A = {P | p.localObstacleFn W DTM P_A Z_A P < 0} := by rfl

/-- Membership characterization of `AircraftParams.localObstaclesSet`. -/
@[simp]
theorem AircraftParams.mem_localObstaclesSet_iff (p : AircraftParams)
    (W : EuclideanSpace ℝ (Fin 2)) (DTM : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ p.localObstaclesSet W DTM P_A Z_A ↔ p.localObstacleFn W DTM P_A Z_A P < 0 := by rfl

/-- The local obstacles set `OBST` is the complement of `FREE`. -/
theorem AircraftParams.localObstaclesSet_eq_compl_freeSpace (p : AircraftParams)
    (W : EuclideanSpace ℝ (Fin 2)) (DTM : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) :
    p.localObstaclesSet W DTM P_A Z_A = (p.freeSpace W DTM P_A Z_A)ᶜ := by
  ext P; simp [not_le]

/-- `OBST` is open when `‖W‖ < V_{max}` and `DTM` is continuous. -/
theorem AircraftParams.isOpen_localObstaclesSet (p : AircraftParams)
    {W : EuclideanSpace ℝ (Fin 2)} {DTM : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ‖W‖ < p.V_max) (hDTM : Continuous DTM) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) :
    IsOpen (p.localObstaclesSet W DTM P_A Z_A) := by
  rw [p.localObstaclesSet_eq_compl_freeSpace]
  exact (p.isClosed_freeSpace hW hDTM P_A Z_A).isOpen_compl

/-- A single obstacle is a connected subset of the local obstacles set `OBST`
(Section III.A, Definition 1(c)). -/
def AircraftParams.IsSingleObstacle (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (DTM : EuclideanSpace ℝ (Fin 2) → ℝ) (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ)
    (O : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  O ⊆ p.localObstaclesSet W DTM P_A Z_A ∧ IsConnected O

/-- Definitional unfolding of `AircraftParams.IsSingleObstacle`. -/
theorem AircraftParams.isSingleObstacle_def (p : AircraftParams)
    (W : EuclideanSpace ℝ (Fin 2)) (DTM : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) (O : Set (EuclideanSpace ℝ (Fin 2))) :
    p.IsSingleObstacle W DTM P_A Z_A O =
      (O ⊆ p.localObstaclesSet W DTM P_A Z_A ∧ IsConnected O) := by rfl

/-! ### 2. Convex Combination and Direct Reachability (Definitions 2–3, Section III.B) -/

/-- Affine/convex combination `P(t) = (1 - t) P_A + t P` relative to `P_A`
(Section III.B, Definition 2 `def:CCP`). -/
def convexCombFrom (P_A P : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • P_A + t • P

/-- Definitional unfolding of `convexCombFrom`. -/
theorem convexCombFrom_def (P_A P : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    convexCombFrom P_A P t = (1 - t) • P_A + t • P := by rfl

/-- At parameter `0`, `convexCombFrom P_A P 0 = P_A`. -/
@[simp]
theorem convexCombFrom_zero (P_A P : EuclideanSpace ℝ (Fin 2)) :
    convexCombFrom P_A P 0 = P_A := by simp [convexCombFrom_def]

/-- At parameter `1`, `convexCombFrom P_A P 1 = P`. -/
@[simp]
theorem convexCombFrom_one (P_A P : EuclideanSpace ℝ (Fin 2)) :
    convexCombFrom P_A P 1 = P := by simp [convexCombFrom_def]

/-- Displacement form `convexCombFrom P_A P t = P_A + t • (P - P_A)`. -/
theorem convexCombFrom_eq_add_smul (P_A P : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    convexCombFrom P_A P t = P_A + t • (P - P_A) := by
  rw [convexCombFrom_def, sub_smul, one_smul, smul_sub]; abel

/-- Composition law
`convexCombFrom P_A (convexCombFrom P_A P s) t = convexCombFrom P_A P (t * s)`. -/
theorem convexCombFrom_comp (P_A P : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    convexCombFrom P_A (convexCombFrom P_A P s) t = convexCombFrom P_A P (t * s) := by
  rw [convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul,
    add_sub_cancel_left, smul_smul]

/-- Characterization of closed-segment membership via `convexCombFrom`. -/
theorem mem_segment_iff_convexCombFrom {P_A P q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ segment ℝ P_A P ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, convexCombFrom P_A P t = q := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨b, ⟨hb, by linarith⟩, by rw [convexCombFrom_def, show 1 - b = a by linarith]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩

/-- Direct reachability from `P_A` to `P` in `FREE`: every point `convexCombFrom P_A P t`
for `t ∈ [0, 1]` lies in `FREE` (Section III.B, Definition 3 `def:DirectReach`). -/
def DirectlyReachable (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, convexCombFrom P_A P t ∈ FREE

/-- Definitional unfolding of `DirectlyReachable`. -/
theorem directlyReachable_def (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A P : EuclideanSpace ℝ (Fin 2)) :
    DirectlyReachable FREE P_A P =
      (∀ t ∈ Set.Icc (0 : ℝ) 1, convexCombFrom P_A P t ∈ FREE) := by rfl

/-- Direct reachability coincides with canonical `EuclideanGeometry.visibleIn`. -/
theorem directlyReachable_iff_visibleIn {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P : EuclideanSpace ℝ (Fin 2)} :
    DirectlyReachable FREE P_A P ↔ EuclideanGeometry.visibleIn FREE P_A P := by
  rw [EuclideanGeometry.visibleIn_iff_segment_subset, directlyReachable_def]
  constructor
  · intro h q hq
    obtain ⟨t, ht, rfl⟩ := mem_segment_iff_convexCombFrom.mp hq
    exact h t ht
  · intro h t ht
    exact h (mem_segment_iff_convexCombFrom.mpr ⟨t, ht, rfl⟩)

/-- A point is directly reachable from itself iff it belongs to `FREE`. -/
theorem directlyReachable_self_iff {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A : EuclideanSpace ℝ (Fin 2)} :
    DirectlyReachable FREE P_A P_A ↔ P_A ∈ FREE := by
  rw [directlyReachable_iff_visibleIn, EuclideanGeometry.visibleIn_self_iff]

/-- Any point on the segment `[P_A, P]` to a directly reachable point `P` is directly reachable. -/
theorem directlyReachable_of_mem_segment {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P Q : EuclideanSpace ℝ (Fin 2)} (hreach : DirectlyReachable FREE P_A P)
    (hQ : Q ∈ segment ℝ P_A P) :
    DirectlyReachable FREE P_A Q := by
  rw [directlyReachable_iff_visibleIn, EuclideanGeometry.visibleIn_iff_segment_subset] at hreach ⊢
  exact ((convex_segment P_A P).segment_subset (left_mem_segment ℝ P_A P) hQ).trans hreach

/-- The set `F_1` of all points directly reachable from `P_A` in `FREE`. -/
def directlyReachableSet (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | DirectlyReachable FREE P_A P}

/-- Definitional unfolding of `directlyReachableSet`. -/
theorem directlyReachableSet_def (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A : EuclideanSpace ℝ (Fin 2)) :
    directlyReachableSet FREE P_A = {P | DirectlyReachable FREE P_A P} := by rfl

/-- Membership characterization of `directlyReachableSet`. -/
@[simp]
theorem mem_directlyReachableSet_iff {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ directlyReachableSet FREE P_A ↔ DirectlyReachable FREE P_A P := by rfl

/-- `directlyReachableSet` coincides with `EuclideanGeometry.visPolygon`. -/
theorem directlyReachableSet_eq_visPolygon (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A : EuclideanSpace ℝ (Fin 2)) :
    directlyReachableSet FREE P_A = EuclideanGeometry.visPolygon FREE P_A := by
  ext P
  rw [mem_directlyReachableSet_iff, directlyReachable_iff_visibleIn,
    EuclideanGeometry.mem_visPolygon_iff_visibleIn]

/-- When `FREE` is closed, `directlyReachableSet FREE P_A` is closed. -/
theorem isClosed_directlyReachableSet {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsClosed FREE) (P_A : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (directlyReachableSet FREE P_A) := by
  rw [directlyReachableSet_eq_visPolygon]
  exact EuclideanGeometry.isClosed_visPolygon hF P_A

/-- The set `F_2 = FREE \ F_1` of potentially reachable points (points in `FREE` not directly
reachable from `P_A`, Section III.B). -/
def potentiallyReachableSet (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  FREE \ directlyReachableSet FREE P_A

/-- Definitional unfolding of `potentiallyReachableSet`. -/
theorem potentiallyReachableSet_def (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (P_A : EuclideanSpace ℝ (Fin 2)) :
    potentiallyReachableSet FREE P_A = FREE \ directlyReachableSet FREE P_A := by rfl

/-- Membership characterization of `potentiallyReachableSet`. -/
@[simp]
theorem mem_potentiallyReachableSet_iff {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ potentiallyReachableSet FREE P_A ↔ P ∈ FREE ∧ ¬ DirectlyReachable FREE P_A P := by rfl

/-! ### 3. Trajectory Operations, Feasibility Bridge, and Bellman Optimality -/

section TrajectoryOps

variable {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
variable {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {P_A P_M P_B : EuclideanSpace ℝ (Fin 2)}
variable {Z_A Z₁ Z₂ : ℝ}

/-- Horizontal position of any free-space trajectory is continuous on `[0, t_f]`. -/
theorem FreeSpaceTrajectory.continuousOn_pos (γ : FreeSpaceTrajectory p W P_A P_B) :
    ContinuousOn γ.pos (Set.Icc 0 γ.t_f) := by
  have hint : IntegrableOn (fun s => γ.V s • headingVec (γ.ψ s) + W)
      (Set.uIcc 0 γ.t_f) volume := by
    rw [Set.uIcc_of_le γ.ht_f]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le γ.ht_f).mp γ.hvel_int
  have hcont := intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le γ.ht_f] at hcont
  exact (continuousOn_const.add hcont).congr (fun t ht => γ.hpos_eq t ht)

/-- Prefix restriction of a free-space trajectory to `[0, t₀]`. -/
noncomputable def FreeSpaceTrajectory.prefix (γ : FreeSpaceTrajectory p W P_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) : FreeSpaceTrajectory p W P_A (γ.pos t₀) where
  t_f := t₀
  ht_f := ht₀.1
  V := γ.V
  ψ := γ.ψ
  pos := γ.pos
  hV_mem := fun t ht => γ.hV_mem t ⟨ht.1, le_trans ht.2 ht₀.2⟩
  hV_int := γ.hV_int.mono_set (by
    rw [Set.uIcc_of_le ht₀.1, Set.uIcc_of_le γ.ht_f]
    exact Set.Icc_subset_Icc_right ht₀.2)
  hvel_int := γ.hvel_int.mono_set (by
    rw [Set.uIcc_of_le ht₀.1, Set.uIcc_of_le γ.ht_f]
    exact Set.Icc_subset_Icc_right ht₀.2)
  hsink_int := γ.hsink_int.mono_set (by
    rw [Set.uIcc_of_le ht₀.1, Set.uIcc_of_le γ.ht_f]
    exact Set.Icc_subset_Icc_right ht₀.2)
  hpos_eq := fun t ht => γ.hpos_eq t ⟨ht.1, le_trans ht.2 ht₀.2⟩
  hpos_end := rfl

/-- Terminal time of a free-space trajectory prefix. -/
@[simp]
theorem FreeSpaceTrajectory.prefix_t_f (γ : FreeSpaceTrajectory p W P_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) : (γ.prefix ht₀).t_f = t₀ := by rfl

/-- Airspeed control of a free-space trajectory prefix. -/
@[simp]
theorem FreeSpaceTrajectory.prefix_V (γ : FreeSpaceTrajectory p W P_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) : (γ.prefix ht₀).V = γ.V := by rfl

/-- Heading control of a free-space trajectory prefix. -/
@[simp]
theorem FreeSpaceTrajectory.prefix_ψ (γ : FreeSpaceTrajectory p W P_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) : (γ.prefix ht₀).ψ = γ.ψ := by rfl

/-- Position map of a free-space trajectory prefix. -/
@[simp]
theorem FreeSpaceTrajectory.prefix_pos (γ : FreeSpaceTrajectory p W P_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) : (γ.prefix ht₀).pos = γ.pos := by rfl

/-- Cumulative altitude loss of a free-space trajectory prefix. -/
@[simp]
theorem FreeSpaceTrajectory.prefix_altLossAt (γ : FreeSpaceTrajectory p W P_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) (t : ℝ) :
    (γ.prefix ht₀).altLossAt t = γ.altLossAt t := by
  rw [FreeSpaceTrajectory.altLossAt_def, FreeSpaceTrajectory.altLossAt_def, prefix_V]

/-- Total altitude loss of a free-space trajectory prefix. -/
@[simp]
theorem FreeSpaceTrajectory.prefix_cost (γ : FreeSpaceTrajectory p W P_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) : (γ.prefix ht₀).cost = γ.altLossAt t₀ := by
  rw [FreeSpaceTrajectory.cost_def, FreeSpaceTrajectory.altLossAt_def, prefix_t_f, prefix_V]

/-- Every point along a feasible trajectory lies in the local free space `FREE` from
`(P_A, Z_A)`. -/
theorem FeasibleTrajectory.pos_mem_freeSpace (hW : ‖W‖ < p.V_max)
    (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) {t : ℝ} (ht : t ∈ Set.Icc 0 γ.t_f) :
    γ.pos t ∈ p.freeSpace W DTM P_A Z_A := by
  have hlb := theorem1_freeSpace_lower_bound hW (γ.toFreeSpaceTrajectory.prefix ht)
  rw [FreeSpaceTrajectory.prefix_cost] at hlb
  have hclr := γ.hclear t ht
  rw [p.mem_freeSpace_iff, p.localObstacleFn_def]
  linarith

/-- Straight-line constant-airspeed feasible trajectory when `P_B` is directly reachable from
`P_A` in `FREE`. -/
noncomputable def straightFeasibleTrajectory (hW : ‖W‖ < p.V_max)
    (hreach : DirectlyReachable (p.freeSpace W DTM P_A Z_A) P_A P_B) :
    FeasibleTrajectory p W DTM P_A Z_A P_B where
  toFreeSpaceTrajectory := straightGlideTrajectory hW P_A P_B
  hclear := fun t ht => by
    have hmem_seg := straightGlideTrajectory_pos_mem_segment hW P_A P_B ht
    have hmem_free :
        (straightGlideTrajectory hW P_A P_B).pos t ∈ p.freeSpace W DTM P_A Z_A :=
      (directlyReachable_iff_visibleIn.mp hreach).segment_subset hmem_seg
    rw [p.mem_freeSpace_iff, p.localObstacleFn_def] at hmem_free
    rw [straightGlideTrajectory_altLossAt hW P_A P_B ht]
    linarith

/-- Cost of `straightFeasibleTrajectory` equals the ALO manifold value. -/
@[simp]
theorem straightFeasibleTrajectory_cost (hW : ‖W‖ < p.V_max)
    (hreach : DirectlyReachable (p.freeSpace W DTM P_A Z_A) P_A P_B) :
    (straightFeasibleTrajectory hW hreach).cost = p.aloManifold W (P_B - P_A) :=
  straightGlideTrajectory_cost hW P_A P_B

/-- When `P_B` is directly reachable from `P_A`, the straight glide trajectory is ALO and every
ALO feasible trajectory achieves altitude loss `p.aloManifold W (P_B - P_A)`. -/
theorem theorem1_directlyReachable_alo (hW : ‖W‖ < p.V_max)
    (hreach : DirectlyReachable (p.freeSpace W DTM P_A Z_A) P_A P_B) :
    IsALOTrajectory (straightFeasibleTrajectory hW hreach) ∧
      ∀ γ : FeasibleTrajectory p W DTM P_A Z_A P_B,
        IsALOTrajectory γ → γ.cost = p.aloManifold W (P_B - P_A) := by
  have halo : IsALOTrajectory (straightFeasibleTrajectory hW hreach) := by
    rw [isALOTrajectory_def]
    intro γ'
    rw [straightFeasibleTrajectory_cost]
    exact theorem1_freeSpace_lower_bound hW γ'.toFreeSpaceTrajectory
  refine ⟨halo, fun γ hγ => le_antisymm ?_
      (theorem1_freeSpace_lower_bound hW γ.toFreeSpaceTrajectory)⟩
  rw [isALOTrajectory_def] at hγ
  calc γ.cost ≤ (straightFeasibleTrajectory hW hreach).cost := hγ _
    _ = p.aloManifold W (P_B - P_A) := straightFeasibleTrajectory_cost hW hreach

/-- Prefix restriction of a feasible trajectory to `[0, t₀]`. -/
noncomputable def FeasibleTrajectory.prefix (γ : FeasibleTrajectory p W DTM P_A Z_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) :
    FeasibleTrajectory p W DTM P_A Z_A (γ.pos t₀) where
  toFreeSpaceTrajectory := γ.toFreeSpaceTrajectory.prefix ht₀
  hclear := fun t ht => by
    rw [FreeSpaceTrajectory.prefix_pos, FreeSpaceTrajectory.prefix_altLossAt]
    exact γ.hclear t ⟨ht.1, le_trans ht.2 ht₀.2⟩

/-- Cost of a feasible trajectory prefix equals cumulative altitude loss at `t₀`. -/
@[simp]
theorem FeasibleTrajectory.prefix_cost (γ : FeasibleTrajectory p W DTM P_A Z_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) :
    (γ.prefix ht₀).cost = γ.altLossAt t₀ := by
  exact γ.toFreeSpaceTrajectory.prefix_cost ht₀

/-- Terminal time of a feasible trajectory prefix. -/
@[simp]
theorem FeasibleTrajectory.prefix_t_f (γ : FeasibleTrajectory p W DTM P_A Z_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) :
    (γ.prefix ht₀).t_f = t₀ := by rfl

private lemma intervalIntegrable_comp_add_left_shift {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ t_f : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 t_f)
    (hf : IntervalIntegrable f volume 0 t_f) :
    IntervalIntegrable (fun s => f (t₀ + s)) volume 0 (t_f - t₀) := by
  have hsub : IntervalIntegrable f volume t₀ t_f := hf.mono_set (by
    rw [Set.uIcc_of_le ht₀.2, Set.uIcc_of_le (le_trans ht₀.1 ht₀.2)]
    exact Set.Icc_subset_Icc_left ht₀.1)
  simpa [add_zero, add_sub_cancel] using hsub.comp_add_left t₀

private lemma integral_shift_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t₀ t_f s : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 t_f)
    (hs : s ∈ Set.Icc 0 (t_f - t₀)) (hf : IntervalIntegrable f volume 0 t_f) :
    ∫ u in (0 : ℝ)..s, f (t₀ + u) =
      (∫ u in (0 : ℝ)..(t₀ + s), f u) - ∫ u in (0 : ℝ)..t₀, f u := by
  have h1 : IntervalIntegrable f volume 0 t₀ := hf.mono_set (by
    rw [Set.uIcc_of_le ht₀.1, Set.uIcc_of_le (le_trans ht₀.1 ht₀.2)]
    exact Set.Icc_subset_Icc_right ht₀.2)
  have h2 : IntervalIntegrable f volume t₀ (t₀ + s) := hf.mono_set (by
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hs.1), Set.uIcc_of_le (le_trans ht₀.1 ht₀.2)]
    exact Set.Icc_subset_Icc ht₀.1 (by linarith [hs.2]))
  rw [intervalIntegral.integral_comp_add_left (f := f) t₀, add_zero]
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)

/-- Suffix restriction of a free-space trajectory to `[t₀, t_f]`, reparametrized on `[0, t_f - t₀]`
starting at `γ.pos t₀`. -/
noncomputable def FreeSpaceTrajectory.suffix (γ : FreeSpaceTrajectory p W P_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) :
    FreeSpaceTrajectory p W (γ.pos t₀) P_B where
  t_f := γ.t_f - t₀
  ht_f := sub_nonneg.mpr ht₀.2
  V := fun s => γ.V (t₀ + s)
  ψ := fun s => γ.ψ (t₀ + s)
  pos := fun s => γ.pos (t₀ + s)
  hV_mem := fun s hs => γ.hV_mem (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
  hV_int := intervalIntegrable_comp_add_left_shift ht₀ γ.hV_int
  hvel_int := intervalIntegrable_comp_add_left_shift ht₀ γ.hvel_int
  hsink_int := intervalIntegrable_comp_add_left_shift ht₀ γ.hsink_int
  hpos_eq := fun s hs => by
    rw [integral_shift_add_left ht₀ hs γ.hvel_int,
      γ.hpos_eq t₀ ht₀,
      γ.hpos_eq (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩]
    abel
  hpos_end := by rw [add_sub_cancel]; exact γ.hpos_end

/-- Terminal time of a free-space trajectory suffix. -/
@[simp]
theorem FreeSpaceTrajectory.suffix_t_f (γ : FreeSpaceTrajectory p W P_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) :
    (γ.suffix ht₀).t_f = γ.t_f - t₀ := by rfl

/-- Position map of a free-space trajectory suffix. -/
@[simp]
theorem FreeSpaceTrajectory.suffix_pos (γ : FreeSpaceTrajectory p W P_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) (s : ℝ) :
    (γ.suffix ht₀).pos s = γ.pos (t₀ + s) := by rfl

/-- Cost of a free-space trajectory suffix equals `γ.cost - γ.altLossAt t₀`. -/
@[simp]
theorem FreeSpaceTrajectory.suffix_cost (γ : FreeSpaceTrajectory p W P_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) :
    (γ.suffix ht₀).cost = γ.cost - γ.altLossAt t₀ := by
  rw [FreeSpaceTrajectory.cost_def, suffix_t_f]
  change (∫ u in (0 : ℝ)..(γ.t_f - t₀), p.sinkRate (γ.V (t₀ + u)) 0) = γ.cost - γ.altLossAt t₀
  rw [integral_shift_add_left ht₀ ⟨sub_nonneg.mpr ht₀.2, le_rfl⟩ γ.hsink_int, add_sub_cancel,
    ← γ.cost_def, ← γ.altLossAt_def]

/-- Suffix restriction of a feasible trajectory to `[t₀, t_f]`, reparametrized on `[0, t_f - t₀]`
starting at `(γ.pos t₀, Z_A + γ.altLossAt t₀)`. -/
noncomputable def FeasibleTrajectory.suffix (γ : FeasibleTrajectory p W DTM P_A Z_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) :
    FeasibleTrajectory p W DTM (γ.pos t₀) (Z_A + γ.altLossAt t₀) P_B where
  t_f := γ.t_f - t₀
  ht_f := sub_nonneg.mpr ht₀.2
  V := fun s => γ.V (t₀ + s)
  ψ := fun s => γ.ψ (t₀ + s)
  pos := fun s => γ.pos (t₀ + s)
  hV_mem := fun s hs => γ.hV_mem (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
  hV_int := intervalIntegrable_comp_add_left_shift ht₀ γ.hV_int
  hvel_int := intervalIntegrable_comp_add_left_shift ht₀ γ.hvel_int
  hsink_int := intervalIntegrable_comp_add_left_shift ht₀ γ.hsink_int
  hpos_eq := fun s hs => by
    rw [integral_shift_add_left ht₀ hs γ.hvel_int,
      γ.hpos_eq t₀ ht₀,
      γ.hpos_eq (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩]
    abel
  hpos_end := by rw [add_sub_cancel]; exact γ.hpos_end
  hclear := fun s hs => by
    simp_rw [FreeSpaceTrajectory.altLossAt_def]
    have hshift := integral_shift_add_left ht₀ hs γ.hsink_int
    have hclr := γ.hclear (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
    rw [FreeSpaceTrajectory.altLossAt_def] at hclr
    linarith

/-- Terminal time of a feasible trajectory suffix. -/
@[simp]
theorem FeasibleTrajectory.suffix_t_f (γ : FeasibleTrajectory p W DTM P_A Z_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) :
    (γ.suffix ht₀).t_f = γ.t_f - t₀ := by rfl

/-- Cost of a feasible trajectory suffix equals `γ.cost - γ.altLossAt t₀`. -/
@[simp]
theorem FeasibleTrajectory.suffix_cost (γ : FeasibleTrajectory p W DTM P_A Z_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) :
    (γ.suffix ht₀).cost = γ.cost - γ.altLossAt t₀ := by
  rw [FreeSpaceTrajectory.cost_def, suffix_t_f]
  change (∫ u in (0 : ℝ)..(γ.t_f - t₀), p.sinkRate (γ.V (t₀ + u)) 0) = γ.cost - γ.altLossAt t₀
  rw [integral_shift_add_left ht₀ ⟨sub_nonneg.mpr ht₀.2, le_rfl⟩ γ.hsink_int, add_sub_cancel,
    ← γ.cost_def, ← γ.altLossAt_def]

private lemma intervalIntegrable_piecewise {E : Type*} [NormedAddCommGroup E]
    {f₁ f₂ : ℝ → E} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hf₁ : IntervalIntegrable f₁ volume 0 t₁) (hf₂ : IntervalIntegrable f₂ volume 0 t₂) :
    IntervalIntegrable (fun t => if t ≤ t₁ then f₁ t else f₂ (t - t₁)) volume 0 (t₁ + t₂) := by
  have h1 : IntervalIntegrable (fun t => if t ≤ t₁ then f₁ t else f₂ (t - t₁)) volume 0 t₁ := by
    refine hf₁.congr fun t ht => ?_
    rw [Set.uIoc_of_le ht₁] at ht
    exact (ite_eq_left_iff.mpr fun h => (h ht.2).elim).symm
  have h2_shift : IntervalIntegrable (fun t => f₂ (t - t₁)) volume t₁ (t₁ + t₂) := by
    simpa [zero_add, add_comm t₂ t₁] using hf₂.comp_sub_right t₁
  have h2 : IntervalIntegrable (fun t => if t ≤ t₁ then f₁ t else f₂ (t - t₁))
      volume t₁ (t₁ + t₂) := by
    refine h2_shift.congr fun t ht => ?_
    rw [Set.uIoc_of_le (le_add_of_nonneg_right ht₂)] at ht
    exact (ite_eq_right_iff.mpr fun h => (not_le.mpr ht.1 h).elim).symm
  exact h1.trans h2

private lemma integral_piecewise_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ g : ℝ → E} {t₁ t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t₁) :
    ∫ s in (0 : ℝ)..t, (if s ≤ t₁ then f₁ s else g s) = ∫ s in (0 : ℝ)..t, f₁ s := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht0] at hs
  exact ite_eq_left_iff.mpr fun h => (h (le_trans hs.2 ht)).elim

private lemma integral_piecewise_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : ℝ → E} {t₁ t₂ t : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hlt : t₁ < t) (hle : t ≤ t₁ + t₂)
    (hf₁ : IntervalIntegrable f₁ volume 0 t₁) (hf₂ : IntervalIntegrable f₂ volume 0 t₂) :
    ∫ s in (0 : ℝ)..t, (if s ≤ t₁ then f₁ s else f₂ (s - t₁)) =
      (∫ s in (0 : ℝ)..t₁, f₁ s) + ∫ s in (0 : ℝ)..(t - t₁), f₂ s := by
  have htot := add_nonneg ht₁ ht₂
  have hint := intervalIntegrable_piecewise ht₁ ht₂ hf₁ hf₂
  have h1 : IntervalIntegrable (fun s => if s ≤ t₁ then f₁ s else f₂ (s - t₁)) volume 0 t₁ :=
    hint.mono_set (by
      rw [Set.uIcc_of_le ht₁, Set.uIcc_of_le htot]
      exact Set.Icc_subset_Icc_right (le_add_of_nonneg_right ht₂))
  have h2 : IntervalIntegrable (fun s => if s ≤ t₁ then f₁ s else f₂ (s - t₁)) volume t₁ t :=
    hint.mono_set (by
      rw [Set.uIcc_of_le (le_of_lt hlt), Set.uIcc_of_le htot]
      exact Set.Icc_subset_Icc ht₁ hle)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    integral_piecewise_le ht₁ le_rfl]
  congr 1
  have hcongr : ∫ s in t₁..t, (if s ≤ t₁ then f₁ s else f₂ (s - t₁)) =
      ∫ s in t₁..t, f₂ (s - t₁) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    rw [Set.uIoc_of_le (le_of_lt hlt)] at hs
    exact ite_eq_right_iff.mpr fun h => (not_le.mpr hs.1 h).elim
  rw [hcongr, intervalIntegral.integral_comp_sub_right (f := f₂) t₁, sub_self]

/-- Concatenation of two free-space trajectories `γ₁ : P_A → P_M` and `γ₂ : P_M → P_B`. -/
noncomputable def FreeSpaceTrajectory.append (γ₁ : FreeSpaceTrajectory p W P_A P_M)
    (γ₂ : FreeSpaceTrajectory p W P_M P_B) : FreeSpaceTrajectory p W P_A P_B where
  t_f := γ₁.t_f + γ₂.t_f
  ht_f := add_nonneg γ₁.ht_f γ₂.ht_f
  V := fun t => if t ≤ γ₁.t_f then γ₁.V t else γ₂.V (t - γ₁.t_f)
  ψ := fun t => if t ≤ γ₁.t_f then γ₁.ψ t else γ₂.ψ (t - γ₁.t_f)
  pos := fun t => if t ≤ γ₁.t_f then γ₁.pos t else γ₂.pos (t - γ₁.t_f)
  hV_mem := fun t ht => by
    split_ifs with hle
    · exact γ₁.hV_mem t ⟨ht.1, hle⟩
    · exact γ₂.hV_mem (t - γ₁.t_f) ⟨by linarith, by linarith [ht.2]⟩
  hV_int := intervalIntegrable_piecewise γ₁.ht_f γ₂.ht_f γ₁.hV_int γ₂.hV_int
  hvel_int := by
    have hfn : (fun t => (if t ≤ γ₁.t_f then γ₁.V t else γ₂.V (t - γ₁.t_f)) •
          headingVec (if t ≤ γ₁.t_f then γ₁.ψ t else γ₂.ψ (t - γ₁.t_f)) + W) =
        fun t => if t ≤ γ₁.t_f then γ₁.V t • headingVec (γ₁.ψ t) + W
          else γ₂.V (t - γ₁.t_f) • headingVec (γ₂.ψ (t - γ₁.t_f)) + W := by
      ext t; split_ifs <;> rfl
    rw [hfn]
    exact intervalIntegrable_piecewise γ₁.ht_f γ₂.ht_f γ₁.hvel_int γ₂.hvel_int
  hsink_int := by
    have hfn : (fun t => p.sinkRate (if t ≤ γ₁.t_f then γ₁.V t else γ₂.V (t - γ₁.t_f)) 0) =
        fun t => if t ≤ γ₁.t_f then p.sinkRate (γ₁.V t) 0
          else p.sinkRate (γ₂.V (t - γ₁.t_f)) 0 := by
      ext t; split_ifs <;> rfl
    rw [hfn]
    exact intervalIntegrable_piecewise γ₁.ht_f γ₂.ht_f γ₁.hsink_int γ₂.hsink_int
  hpos_eq := fun t ht => by
    have hfn : (fun s => (if s ≤ γ₁.t_f then γ₁.V s else γ₂.V (s - γ₁.t_f)) •
          headingVec (if s ≤ γ₁.t_f then γ₁.ψ s else γ₂.ψ (s - γ₁.t_f)) + W) =
        fun s => if s ≤ γ₁.t_f then γ₁.V s • headingVec (γ₁.ψ s) + W
          else γ₂.V (s - γ₁.t_f) • headingVec (γ₂.ψ (s - γ₁.t_f)) + W := by
      ext s; split_ifs <;> rfl
    rw [hfn]
    split_ifs with hle
    · rw [integral_piecewise_le ht.1 hle]
      exact γ₁.hpos_eq t ⟨ht.1, hle⟩
    · push Not at hle
      rw [integral_piecewise_gt γ₁.ht_f γ₂.ht_f hle ht.2 γ₁.hvel_int γ₂.hvel_int, ← add_assoc]
      have h1 := γ₁.hpos_eq γ₁.t_f ⟨γ₁.ht_f, le_rfl⟩
      rw [γ₁.hpos_end] at h1
      rw [← h1]
      exact γ₂.hpos_eq (t - γ₁.t_f) ⟨by linarith, by linarith [ht.2]⟩
  hpos_end := by
    split_ifs with hle
    · have ht2 : γ₂.t_f = 0 := le_antisymm (by linarith) γ₂.ht_f
      have hPM : P_M = P_B := by rw [← γ₂.pos_zero, ← ht2, γ₂.hpos_end]
      rw [ht2, add_zero, γ₁.hpos_end, hPM]
    · rw [add_sub_cancel_left]; exact γ₂.hpos_end

/-- Terminal time of concatenated free-space trajectories. -/
@[simp]
theorem FreeSpaceTrajectory.append_t_f (γ₁ : FreeSpaceTrajectory p W P_A P_M)
    (γ₂ : FreeSpaceTrajectory p W P_M P_B) :
    (γ₁.append γ₂).t_f = γ₁.t_f + γ₂.t_f := by rfl

/-- Position map of concatenated free-space trajectories. -/
@[simp]
theorem FreeSpaceTrajectory.append_pos (γ₁ : FreeSpaceTrajectory p W P_A P_M)
    (γ₂ : FreeSpaceTrajectory p W P_M P_B) (t : ℝ) :
    (γ₁.append γ₂).pos t = if t ≤ γ₁.t_f then γ₁.pos t else γ₂.pos (t - γ₁.t_f) := by rfl

/-- Cost of concatenated free-space trajectories equals the sum of their costs. -/
@[simp]
theorem FreeSpaceTrajectory.append_cost (γ₁ : FreeSpaceTrajectory p W P_A P_M)
    (γ₂ : FreeSpaceTrajectory p W P_M P_B) :
    (γ₁.append γ₂).cost = γ₁.cost + γ₂.cost := by
  rw [FreeSpaceTrajectory.cost_def, append_t_f]
  change (∫ s in (0 : ℝ)..(γ₁.t_f + γ₂.t_f), p.sinkRate
    (if s ≤ γ₁.t_f then γ₁.V s else γ₂.V (s - γ₁.t_f)) 0) = γ₁.cost + γ₂.cost
  have hfn : (fun s => p.sinkRate (if s ≤ γ₁.t_f then γ₁.V s else γ₂.V (s - γ₁.t_f)) 0) =
      fun s => if s ≤ γ₁.t_f then p.sinkRate (γ₁.V s) 0
        else p.sinkRate (γ₂.V (s - γ₁.t_f)) 0 := by
    ext s; split_ifs <;> rfl
  rw [hfn]
  rcases eq_or_lt_of_le γ₂.ht_f with ht20 | ht2pos
  · rw [← ht20, add_zero, integral_piecewise_le γ₁.ht_f le_rfl, ← γ₁.cost_def,
      γ₂.cost_def, ← ht20, intervalIntegral.integral_same, add_zero]
  · rw [integral_piecewise_gt γ₁.ht_f γ₂.ht_f (by linarith) le_rfl γ₁.hsink_int γ₂.hsink_int,
      add_sub_cancel_left, ← γ₁.cost_def, ← γ₂.cost_def]

/-- Concatenation of two compatible feasible trajectories `γ₁ : (P_A, Z_A) → P_M` and
`γ₂ : (P_M, Z_A + γ₁.cost) → P_B`. -/
noncomputable def FeasibleTrajectory.append (γ₁ : FeasibleTrajectory p W DTM P_A Z_A P_M)
    (γ₂ : FeasibleTrajectory p W DTM P_M (Z_A + γ₁.cost) P_B) :
    FeasibleTrajectory p W DTM P_A Z_A P_B where
  t_f := γ₁.t_f + γ₂.t_f
  ht_f := add_nonneg γ₁.ht_f γ₂.ht_f
  V := fun t => if t ≤ γ₁.t_f then γ₁.V t else γ₂.V (t - γ₁.t_f)
  ψ := fun t => if t ≤ γ₁.t_f then γ₁.ψ t else γ₂.ψ (t - γ₁.t_f)
  pos := fun t => if t ≤ γ₁.t_f then γ₁.pos t else γ₂.pos (t - γ₁.t_f)
  hV_mem := fun t ht => by
    split_ifs with hle
    · exact γ₁.hV_mem t ⟨ht.1, hle⟩
    · exact γ₂.hV_mem (t - γ₁.t_f) ⟨by linarith, by linarith [ht.2]⟩
  hV_int := intervalIntegrable_piecewise γ₁.ht_f γ₂.ht_f γ₁.hV_int γ₂.hV_int
  hvel_int := by
    have hfn : (fun t => (if t ≤ γ₁.t_f then γ₁.V t else γ₂.V (t - γ₁.t_f)) •
          headingVec (if t ≤ γ₁.t_f then γ₁.ψ t else γ₂.ψ (t - γ₁.t_f)) + W) =
        fun t => if t ≤ γ₁.t_f then γ₁.V t • headingVec (γ₁.ψ t) + W
          else γ₂.V (t - γ₁.t_f) • headingVec (γ₂.ψ (t - γ₁.t_f)) + W := by
      ext t; split_ifs <;> rfl
    rw [hfn]
    exact intervalIntegrable_piecewise γ₁.ht_f γ₂.ht_f γ₁.hvel_int γ₂.hvel_int
  hsink_int := by
    have hfn : (fun t => p.sinkRate (if t ≤ γ₁.t_f then γ₁.V t else γ₂.V (t - γ₁.t_f)) 0) =
        fun t => if t ≤ γ₁.t_f then p.sinkRate (γ₁.V t) 0
          else p.sinkRate (γ₂.V (t - γ₁.t_f)) 0 := by
      ext t; split_ifs <;> rfl
    rw [hfn]
    exact intervalIntegrable_piecewise γ₁.ht_f γ₂.ht_f γ₁.hsink_int γ₂.hsink_int
  hpos_eq := fun t ht => by
    have hfn : (fun s => (if s ≤ γ₁.t_f then γ₁.V s else γ₂.V (s - γ₁.t_f)) •
          headingVec (if s ≤ γ₁.t_f then γ₁.ψ s else γ₂.ψ (s - γ₁.t_f)) + W) =
        fun s => if s ≤ γ₁.t_f then γ₁.V s • headingVec (γ₁.ψ s) + W
          else γ₂.V (s - γ₁.t_f) • headingVec (γ₂.ψ (s - γ₁.t_f)) + W := by
      ext s; split_ifs <;> rfl
    rw [hfn]
    split_ifs with hle
    · rw [integral_piecewise_le ht.1 hle]
      exact γ₁.hpos_eq t ⟨ht.1, hle⟩
    · push Not at hle
      rw [integral_piecewise_gt γ₁.ht_f γ₂.ht_f hle ht.2 γ₁.hvel_int γ₂.hvel_int, ← add_assoc]
      have h1 := γ₁.hpos_eq γ₁.t_f ⟨γ₁.ht_f, le_rfl⟩
      rw [γ₁.hpos_end] at h1
      rw [← h1]
      exact γ₂.hpos_eq (t - γ₁.t_f) ⟨by linarith, by linarith [ht.2]⟩
  hpos_end := by
    split_ifs with hle
    · have ht2 : γ₂.t_f = 0 := le_antisymm (by linarith) γ₂.ht_f
      have hPM : P_M = P_B := by rw [← γ₂.pos_zero, ← ht2, γ₂.hpos_end]
      rw [ht2, add_zero, γ₁.hpos_end, hPM]
    · rw [add_sub_cancel_left]; exact γ₂.hpos_end
  hclear := fun t ht => by
    rw [FreeSpaceTrajectory.altLossAt_def]
    dsimp only
    have hfn : (fun s => p.sinkRate (if s ≤ γ₁.t_f then γ₁.V s else γ₂.V (s - γ₁.t_f)) 0) =
        fun s => if s ≤ γ₁.t_f then p.sinkRate (γ₁.V s) 0
          else p.sinkRate (γ₂.V (s - γ₁.t_f)) 0 := by
      ext s; split_ifs <;> rfl
    rw [hfn]
    split_ifs with hle
    · rw [integral_piecewise_le ht.1 hle, ← γ₁.altLossAt_def]
      exact γ₁.hclear t ⟨ht.1, hle⟩
    · push Not at hle
      rw [integral_piecewise_gt γ₁.ht_f γ₂.ht_f hle ht.2 γ₁.hsink_int γ₂.hsink_int,
        ← γ₁.cost_def, ← γ₂.altLossAt_def, ← add_assoc]
      exact γ₂.hclear (t - γ₁.t_f) ⟨by linarith, by linarith [ht.2]⟩

/-- Terminal time of concatenated feasible trajectories. -/
@[simp]
theorem FeasibleTrajectory.append_t_f (γ₁ : FeasibleTrajectory p W DTM P_A Z_A P_M)
    (γ₂ : FeasibleTrajectory p W DTM P_M (Z_A + γ₁.cost) P_B) :
    (γ₁.append γ₂).t_f = γ₁.t_f + γ₂.t_f := by rfl

/-- Cost of concatenated feasible trajectories equals the sum of their costs. -/
@[simp]
theorem FeasibleTrajectory.append_cost (γ₁ : FeasibleTrajectory p W DTM P_A Z_A P_M)
    (γ₂ : FeasibleTrajectory p W DTM P_M (Z_A + γ₁.cost) P_B) :
    (γ₁.append γ₂).cost = γ₁.cost + γ₂.cost := by
  rw [FreeSpaceTrajectory.cost_def, append_t_f]
  change (∫ s in (0 : ℝ)..(γ₁.t_f + γ₂.t_f), p.sinkRate
    (if s ≤ γ₁.t_f then γ₁.V s else γ₂.V (s - γ₁.t_f)) 0) = γ₁.cost + γ₂.cost
  have hfn : (fun s => p.sinkRate (if s ≤ γ₁.t_f then γ₁.V s else γ₂.V (s - γ₁.t_f)) 0) =
      fun s => if s ≤ γ₁.t_f then p.sinkRate (γ₁.V s) 0
        else p.sinkRate (γ₂.V (s - γ₁.t_f)) 0 := by
    ext s; split_ifs <;> rfl
  rw [hfn]
  rcases eq_or_lt_of_le γ₂.ht_f with ht20 | ht2pos
  · rw [← ht20, add_zero, integral_piecewise_le γ₁.ht_f le_rfl, ← γ₁.cost_def,
      γ₂.cost_def, ← ht20, intervalIntegral.integral_same, add_zero]
  · rw [integral_piecewise_gt γ₁.ht_f γ₂.ht_f (by linarith) le_rfl γ₁.hsink_int γ₂.hsink_int,
      add_sub_cancel_left, ← γ₁.cost_def, ← γ₂.cost_def]

/-- Lowering the NED starting coordinate `Z₂ ≤ Z₁` (i.e., starting at a higher altitude) preserves
terrain clearance with identical trajectory and cost. -/
noncomputable def FeasibleTrajectory.weakenAlt (γ : FeasibleTrajectory p W DTM P_A Z₁ P_B)
    (hZ : Z₂ ≤ Z₁) : FeasibleTrajectory p W DTM P_A Z₂ P_B where
  toFreeSpaceTrajectory := γ.toFreeSpaceTrajectory
  hclear := fun t ht => by linarith [γ.hclear t ht, hZ]

/-- Altitude weakening leaves trajectory cost unchanged. -/
@[simp]
theorem FeasibleTrajectory.weakenAlt_cost (γ : FeasibleTrajectory p W DTM P_A Z₁ P_B)
    (hZ : Z₂ ≤ Z₁) : (γ.weakenAlt hZ).cost = γ.cost := by
  rw [FreeSpaceTrajectory.cost_def, FreeSpaceTrajectory.cost_def]; rfl

/-- Replacing the prefix `[0, t₀]` of `γ` by any feasible trajectory `γ₁` to `γ.pos t₀` of no
greater altitude loss yields a feasible trajectory to `P_B` of cost
`γ₁.cost + (γ.cost - γ.altLossAt t₀)`. -/
noncomputable def FeasibleTrajectory.replacePrefix (γ : FeasibleTrajectory p W DTM P_A Z_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f)
    (γ₁ : FeasibleTrajectory p W DTM P_A Z_A (γ.pos t₀)) (hcost : γ₁.cost ≤ γ.altLossAt t₀) :
    FeasibleTrajectory p W DTM P_A Z_A P_B :=
  γ₁.append ((γ.suffix ht₀).weakenAlt (by linarith))

/-- Cost of prefix replacement. -/
@[simp]
theorem FeasibleTrajectory.replacePrefix_cost (γ : FeasibleTrajectory p W DTM P_A Z_A P_B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f)
    (γ₁ : FeasibleTrajectory p W DTM P_A Z_A (γ.pos t₀)) (hcost : γ₁.cost ≤ γ.altLossAt t₀) :
    (γ.replacePrefix ht₀ γ₁ hcost).cost = γ₁.cost + (γ.cost - γ.altLossAt t₀) := by
  simp [FeasibleTrajectory.replacePrefix]

/-- Bellman principle of optimality (prefix): every prefix of an ALO trajectory is ALO. -/
theorem IsALOTrajectory.prefix_isALO {γ : FeasibleTrajectory p W DTM P_A Z_A P_B}
    (hALO : IsALOTrajectory γ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) :
    IsALOTrajectory (γ.prefix ht₀) := by
  rw [isALOTrajectory_def] at hALO ⊢
  intro γ₁
  rw [FeasibleTrajectory.prefix_cost]
  by_contra hlt
  push Not at hlt
  have hcomp := hALO (γ.replacePrefix ht₀ γ₁ (le_of_lt hlt))
  rw [FeasibleTrajectory.replacePrefix_cost] at hcomp
  linarith

/-- Bellman principle of optimality (suffix): every suffix of an ALO trajectory is ALO. -/
theorem IsALOTrajectory.suffix_isALO {γ : FeasibleTrajectory p W DTM P_A Z_A P_B}
    (hALO : IsALOTrajectory γ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 γ.t_f) :
    IsALOTrajectory (γ.suffix ht₀) := by
  rw [isALOTrajectory_def] at hALO ⊢
  intro γ₂
  rw [FeasibleTrajectory.suffix_cost]
  have hcomp := hALO ((γ.prefix ht₀).append
    ((γ₂.weakenAlt (by rw [FeasibleTrajectory.prefix_cost]))))
  rw [FeasibleTrajectory.append_cost, FeasibleTrajectory.weakenAlt_cost,
    FeasibleTrajectory.prefix_cost] at hcomp
  linarith

end TrajectoryOps

/-! ### 4. Planar Segment Geometry, First Exit, and Fixed-Heading Segments -/

/-- Continuity of `convexCombFrom P_A q`. -/
theorem continuous_convexCombFrom (P_A q : EuclideanSpace ℝ (Fin 2)) :
    Continuous (convexCombFrom P_A q) := by
  have hfn : convexCombFrom P_A q = fun t => (1 - t) • P_A + t • q := by
    funext t; exact convexCombFrom_def P_A q t
  rw [hfn]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

/-- Evaluation lemma for `DirectlyReachable`. -/
theorem directlyReachable_apply {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A q : EuclideanSpace ℝ (Fin 2)} (h : DirectlyReachable FREE P_A q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : convexCombFrom P_A q t ∈ FREE := by
  rw [directlyReachable_def] at h; exact h t ht

/-- Distance bound along convex combinations from a common anchor `P_A`. -/
theorem dist_convexCombFrom_le {P_A q y : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (convexCombFrom P_A y t) (convexCombFrom P_A q t) ≤ dist y q := by
  have hsub : convexCombFrom P_A y t - convexCombFrom P_A q t = t • (y - q) := by
    rw [convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul,
      add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht.1]
  nlinarith [ht.2, norm_nonneg (y - q)]

/-- Subsegment membership for `convexCombFrom P_A y`. -/
theorem mem_segment_convexCombFrom_Icc {P_A y : EuclideanSpace ℝ (Fin 2)} {s₁ s₂ t : ℝ}
    (hs : s₁ < s₂) (ht : t ∈ Set.Icc s₁ s₂) :
    convexCombFrom P_A y t ∈ segment ℝ (convexCombFrom P_A y s₁) (convexCombFrom P_A y s₂) := by
  rw [mem_segment_iff_convexCombFrom]
  have hdiff : 0 < s₂ - s₁ := sub_pos.mpr hs
  refine ⟨(t - s₁) / (s₂ - s₁),
    ⟨div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hdiff),
      (div_le_one hdiff).mpr (by linarith [ht.2])⟩, ?_⟩
  rw [convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul,
    convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul]
  have hsub : (P_A + s₂ • (y - P_A)) - (P_A + s₁ • (y - P_A)) = (s₂ - s₁) • (y - P_A) := by module
  rw [hsub, smul_smul, div_mul_cancel₀ _ (ne_of_gt hdiff), add_assoc, ← add_smul, add_sub_cancel]

/-- Compact tube around a closed subsegment `convexCombFrom P_A q '' [s₁, s₂]` inside an open
set `U`. -/
theorem exists_tube_of_compact_Icc {P_A q : EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) {s₁ s₂ : ℝ}
    (hsub : ∀ t ∈ Set.Icc s₁ s₂, convexCombFrom P_A q t ∈ U) :
    ∃ δ > 0, ∀ t ∈ Set.Icc s₁ s₂, ∀ x, dist x (convexCombFrom P_A q t) < δ → x ∈ U := by
  have hK_comp : IsCompact (convexCombFrom P_A q '' Set.Icc s₁ s₂) :=
    isCompact_Icc.image (continuous_convexCombFrom P_A q)
  obtain ⟨δ, hδ, hthick⟩ :=
    hK_comp.exists_thickening_subset_open hU (by rintro _ ⟨t, ht, rfl⟩; exact hsub t ht)
  refine ⟨δ, hδ, fun t ht x hx => ?_⟩
  have hmem : convexCombFrom P_A q t ∈ convexCombFrom P_A q '' Set.Icc s₁ s₂ := ⟨t, ht, rfl⟩
  exact hthick (Metric.ball_subset_thickening hmem δ (Metric.mem_ball.mpr hx))

/-- If a ball around `x` intersected with `FREE` is directly reachable from `P_A`, then `x` does
not lie in `closure (potentiallyReachableSet FREE P_A)`. -/
theorem not_mem_closure_potentiallyReachable_of_ball
    {FREE : Set (EuclideanSpace ℝ (Fin 2))} {P_A x : EuclideanSpace ℝ (Fin 2)}
    (hball : ∃ r > 0, Metric.ball x r ∩ FREE ⊆ directlyReachableSet FREE P_A) :
    x ∉ closure (potentiallyReachableSet FREE P_A) := by
  obtain ⟨r, hr, hsub⟩ := hball; intro hcl
  obtain ⟨y, hy_pot, hy_ball⟩ := Metric.mem_closure_iff.mp hcl r hr
  have hy_p := mem_potentiallyReachableSet_iff.mp hy_pot
  exact hy_p.2 (mem_directlyReachableSet_iff.mp
    (hsub ⟨by rwa [Metric.mem_ball, dist_comm], hy_p.1⟩))

/-- Direct reachability of the initial subsegment `[0, t₁]` from a ball around `P_A`. -/
theorem initial_segment_mem_free {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A q y : EuclideanSpace ℝ (Fin 2)} {r_A t₁ : ℝ}
    (hball_A : Metric.ball P_A r_A ∩ FREE ⊆ directlyReachableSet FREE P_A)
    (ht₁_pos : 0 < t₁) (ht₁_le : t₁ ≤ 1)
    (hφ_dist : dist (convexCombFrom P_A q t₁) P_A < r_A / 2)
    (hy_dist : dist y q < r_A / 2) (hz₁_free : convexCombFrom P_A y t₁ ∈ FREE) :
    ∀ t ∈ Set.Icc (0 : ℝ) t₁, convexCombFrom P_A y t ∈ FREE := by
  have hz₁_ball : convexCombFrom P_A y t₁ ∈ Metric.ball P_A r_A := by
    rw [Metric.mem_ball]
    have hd1 : dist (convexCombFrom P_A y t₁) (convexCombFrom P_A q t₁) < r_A / 2 :=
      lt_of_le_of_lt (dist_convexCombFrom_le ⟨le_of_lt ht₁_pos, ht₁_le⟩) hy_dist
    linarith [dist_triangle (convexCombFrom P_A y t₁) (convexCombFrom P_A q t₁) P_A]
  have hz₁_dir := mem_directlyReachableSet_iff.mp (hball_A ⟨hz₁_ball, hz₁_free⟩)
  intro t ht
  rw [show convexCombFrom P_A y t = convexCombFrom P_A (convexCombFrom P_A y t₁) (t / t₁) by
    rw [convexCombFrom_comp, div_mul_cancel₀ t (ne_of_gt ht₁_pos)]]
  exact directlyReachable_apply hz₁_dir
    ⟨div_nonneg ht.1 (le_of_lt ht₁_pos), (div_le_one ht₁_pos).mpr ht.2⟩

/-- Direct reachability of the final subsegment `[t₂, 1]` inside a locally convex ball at `q`. -/
theorem final_segment_mem_free_of_convex {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A q y : EuclideanSpace ℝ (Fin 2)} {r_q t₂ : ℝ}
    (hconv_q : Convex ℝ (Metric.ball q r_q ∩ FREE)) (hy_rq : y ∈ Metric.ball q r_q ∩ FREE)
    (ht₂_ge : 0 ≤ t₂) (ht₂_lt : t₂ < 1)
    (hφ_dist : dist (convexCombFrom P_A q t₂) q < r_q / 2)
    (hy_dist : dist y q < r_q / 2) (hz₂_free : convexCombFrom P_A y t₂ ∈ FREE) :
    ∀ t ∈ Set.Icc t₂ 1, convexCombFrom P_A y t ∈ FREE := by
  have hz₂_ball : convexCombFrom P_A y t₂ ∈ Metric.ball q r_q ∩ FREE := by
    refine ⟨?_, hz₂_free⟩
    rw [Metric.mem_ball]
    have hd1 : dist (convexCombFrom P_A y t₂) (convexCombFrom P_A q t₂) < r_q / 2 :=
      lt_of_le_of_lt (dist_convexCombFrom_le ⟨ht₂_ge, le_of_lt ht₂_lt⟩) hy_dist
    linarith [dist_triangle (convexCombFrom P_A y t₂) (convexCombFrom P_A q t₂) q]
  intro t ht
  have hmem := mem_segment_convexCombFrom_Icc (P_A := P_A) (y := y) ht₂_lt ht
  rw [convexCombFrom_one] at hmem
  exact (hconv_q.segment_subset hz₂_ball hy_rq hmem).2

private lemma inner_fin2 (u w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

/-- Quarter-turn counterclockwise perpendicular vector `(-v₁, v₀)` in `ℝ²`. -/
noncomputable def perpVec (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-v 1, v 0]

/-- `perpVec v` is orthogonal to `v`. -/
theorem inner_perpVec_self (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ (perpVec v) v = 0 := by
  rw [inner_fin2]; change (-v 1) * v 0 + v 0 * v 1 = 0; ring

/-- `perpVec v` preserves the Euclidean norm. -/
theorem norm_perpVec (v : EuclideanSpace ℝ (Fin 2)) : ‖perpVec v‖ = ‖v‖ := by
  have hsq : ‖perpVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_fin2, norm_sq_fin2]; change (-v 1) ^ 2 + (v 0) ^ 2 = v 0 ^ 2 + v 1 ^ 2; ring
  nlinarith [norm_nonneg (perpVec v), norm_nonneg v]

/-- Orthogonal basis decomposition of any vector `w ∈ ℝ²` along two nonzero orthogonal vectors. -/
theorem ortho_decomp_fin2 {v e : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (he : e ≠ 0)
    (horth : inner ℝ e v = 0) (w : EuclideanSpace ℝ (Fin 2)) :
    w = (inner ℝ v w / ‖v‖ ^ 2) • v + (inner ℝ e w / ‖e‖ ^ 2) • e := by
  have hv2 : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_fin2]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have he2 : e 0 ^ 2 + e 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_fin2]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  have horth' : e 0 * v 0 + e 1 * v 1 = 0 := by rwa [inner_fin2] at horth
  ext i; fin_cases i
  · change w 0 = (inner ℝ v w / ‖v‖ ^ 2) * v 0 + (inner ℝ e w / ‖e‖ ^ 2) * e 0
    rw [inner_fin2, inner_fin2, norm_sq_fin2, norm_sq_fin2]; field_simp [hv2, he2]
    have hp : (v 0 * w 0 + v 1 * w 1) * v 0 * (e 0 ^ 2 + e 1 ^ 2) +
        (e 0 * w 0 + e 1 * w 1) * e 0 * (v 0 ^ 2 + v 1 ^ 2) -
        w 0 * ((v 0 ^ 2 + v 1 ^ 2) * (e 0 ^ 2 + e 1 ^ 2)) =
        (e 0 * v 0 + e 1 * v 1) *
          (w 0 * (e 0 * v 0 - e 1 * v 1) + w 1 * (v 1 * e 0 + v 0 * e 1)) := by ring
    rw [horth', zero_mul] at hp; linarith
  · change w 1 = (inner ℝ v w / ‖v‖ ^ 2) * v 1 + (inner ℝ e w / ‖e‖ ^ 2) * e 1
    rw [inner_fin2, inner_fin2, norm_sq_fin2, norm_sq_fin2]; field_simp [hv2, he2]
    have hp : (v 0 * w 0 + v 1 * w 1) * v 1 * (e 0 ^ 2 + e 1 ^ 2) +
        (e 0 * w 0 + e 1 * w 1) * e 1 * (v 0 ^ 2 + v 1 ^ 2) -
        w 1 * ((v 0 ^ 2 + v 1 ^ 2) * (e 0 ^ 2 + e 1 ^ 2)) =
        (e 0 * v 0 + e 1 * v 1) *
          (w 1 * (e 1 * v 1 - e 0 * v 0) + w 0 * (v 0 * e 1 + v 1 * e 0)) := by ring
    rw [horth', zero_mul] at hp; linarith

/-- Any vector orthogonal to `v ≠ 0` in `ℝ²` is a scalar multiple of any nonzero `e ⊥ v`. -/
theorem eq_smul_of_inner_eq_zero {v e n : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (he : e ≠ 0) (he_orth : inner ℝ e v = 0) (hn_orth : inner ℝ n v = 0) :
    n = (inner ℝ e n / ‖e‖ ^ 2) • e := by
  have h := ortho_decomp_fin2 hv he he_orth n
  rw [real_inner_comm n v, hn_orth, zero_div, zero_smul, zero_add] at h; exact h

/-- Limit inequality: if `0 < ⟪n, -c • v + η • e⟫` for all small `η > 0`, then `⟪n, v⟫ ≤ 0`. -/
theorem inner_nonpos_of_pos_eps {v e n : EuclideanSpace ℝ (Fin 2)} {c η_max : ℝ}
    (hc : 0 < c) (hη_max : 0 < η_max)
    (hn : ∀ η ∈ Set.Ioo (0 : ℝ) η_max, 0 < inner ℝ n ((-c) • v + η • e)) :
    inner ℝ n v ≤ 0 := by
  by_contra hgt; push Not at hgt
  set C := c * inner ℝ n v
  have hC_pos : 0 < C := mul_pos hc hgt
  set η := min (η_max / 2) (C / (2 * (|inner ℝ n e| + 1)))
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  have hpos := hn η ⟨hη_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right] at hpos
  have h1 : η ≤ C / (2 * (|inner ℝ n e| + 1)) := min_le_right _ _
  have hbd : η * |inner ℝ n e| ≤ C / 2 := by
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|inner ℝ n e| + 1))).mp h1
    nlinarith [hη_pos]
  have h4 : η * inner ℝ n e ≤ η * |inner ℝ n e| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hη_pos)
  linarith

/-- For `a < 1`, `r > 0`, and `q ≠ P_A`, there exists `t₀ ∈ (a, 1)` with `φ t₀ ∈ B(q, r)`. -/
theorem exists_t0_near_right {P_A q : EuclideanSpace ℝ (Fin 2)} {a r : ℝ}
    (ha1 : a < 1) (hr : 0 < r) (hv : q - P_A ≠ 0) :
    ∃ t₀ ∈ Set.Ioo a 1, convexCombFrom P_A q t₀ ∈ Metric.ball q r := by
  have hv_pos : 0 < ‖q - P_A‖ := norm_pos_iff.mpr hv
  set t₀ := max ((a + 1) / 2) (1 - r / (2 * ‖q - P_A‖))
  have ht₀_lt : t₀ < 1 := max_lt (by linarith) (by linarith [div_pos hr (mul_pos two_pos hv_pos)])
  refine ⟨t₀, ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), ht₀_lt⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, show convexCombFrom P_A q t₀ - q = -(1 - t₀) • (q - P_A) by
    rw [convexCombFrom_eq_add_smul]; module,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  have h1 : 1 - t₀ ≤ r / (2 * ‖q - P_A‖) := by
    have := le_max_right ((a + 1) / 2) (1 - r / (2 * ‖q - P_A‖)); linarith
  have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖q - P_A‖)).mp h1; linarith

/-- A convex subset of `B(c, r)` containing an open segment through `c` along `v` and one point on
the negative side of `e ⊥ v` contains a half-ball on the negative side of `e`. -/
theorem halfplane_convex_of_seg_and_point
    {FREE : Set (EuclideanSpace ℝ (Fin 2))} {c v e p : EuclideanSpace ℝ (Fin 2)} {r ε : ℝ}
    (hε : 0 < ε) (hv : v ≠ 0) (he : e ≠ 0) (horth : inner ℝ e v = 0)
    (hconv : Convex ℝ (Metric.ball c r ∩ FREE))
    (hseg : ∀ s ∈ Set.Ioo (-ε) ε, c + s • v ∈ Metric.ball c r ∩ FREE)
    (hp : p ∈ Metric.ball c r ∩ FREE) (hp_neg : inner ℝ e (p - c) < 0) :
    ∃ ρ > 0, Metric.ball c ρ ∩ {x | inner ℝ e (x - c) ≤ 0} ⊆ FREE := by
  set α := inner ℝ v (p - c) / ‖v‖ ^ 2
  set β := inner ℝ e (p - c) / ‖e‖ ^ 2
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hβ_neg : β < 0 := div_neg_of_neg_of_pos hp_neg (pow_pos he_pos 2)
  have hnegβ_pos : 0 < -β := neg_pos.mpr hβ_neg
  have hp_decomp : p - c = α • v + β • e := ortho_decomp_fin2 hv he horth (p - c)
  set ρ := min ((-β) * ‖e‖ / 2) (min (ε * ‖v‖ / 4) (ε * ‖e‖ * (-β) / (4 * (|α| + 1))))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ρ, hρ_pos, fun x hx => ?_⟩
  have hx_norm : ‖x - c‖ < ρ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hx.1
  have hx_le : inner ℝ e (x - c) ≤ 0 := hx.2
  set u := inner ℝ v (x - c) / ‖v‖ ^ 2
  set w := inner ℝ e (x - c) / ‖e‖ ^ 2
  have hx_decomp : x - c = u • v + w • e := ortho_decomp_fin2 hv he horth (x - c)
  have hw_le : w ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx_le (by positivity)
  have hu_abs : |u| < ρ / ‖v‖ := by
    have hcs := abs_real_inner_le_norm v (x - c)
    rw [abs_div, abs_of_pos (pow_pos hv_pos 2), div_lt_div_iff₀ (pow_pos hv_pos 2) hv_pos]
    have : |inner ℝ v (x - c)| < ‖v‖ * ρ := by nlinarith [norm_nonneg (x - c)]
    nlinarith
  have hw_abs : -w < ρ / ‖e‖ := by
    have hcs := abs_real_inner_le_norm e (x - c)
    have hnegw : -w = |inner ℝ e (x - c)| / ‖e‖ ^ 2 := by rw [abs_of_nonpos hx_le]; ring
    rw [hnegw, div_lt_div_iff₀ (pow_pos he_pos 2) he_pos]
    have : |inner ℝ e (x - c)| < ‖e‖ * ρ := by nlinarith [norm_nonneg (x - c)]
    nlinarith
  set t := w / β
  have ht_nonneg : 0 ≤ t := div_nonneg_of_nonpos hw_le (le_of_lt hβ_neg)
  have ht_lt_half : t < 1 / 2 := by
    have hρ1 : ρ ≤ (-β) * ‖e‖ / 2 := min_le_left _ _
    have htw : t = (-w) / (-β) := by dsimp [t]; ring
    rw [htw, div_lt_iff₀ hnegβ_pos]
    have h1 : ρ / ‖e‖ ≤ (-β) / 2 := by rw [div_le_iff₀ he_pos]; linarith
    linarith
  set s := (u - t * α) / (1 - t)
  have hs_abs : |s| < ε := by
    have hρ2 : ρ ≤ ε * ‖v‖ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hρ3 : ρ ≤ ε * ‖e‖ * (-β) / (4 * (|α| + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hterm1 : |u| < ε / 4 := by
      have : ρ / ‖v‖ ≤ ε / 4 := by rw [div_le_iff₀ hv_pos]; linarith
      linarith
    have hterm2 : t * |α| < ε / 4 := by
      have ht_bd : t < ρ / (‖e‖ * (-β)) := by
        have htw : t = (-w) / (-β) := by dsimp [t]; ring
        rw [htw, lt_div_iff₀ (mul_pos he_pos hnegβ_pos)]
        have h1 := (lt_div_iff₀ he_pos).mp hw_abs
        have hmul : (-w) / (-β) * (‖e‖ * (-β)) = (-w) * ‖e‖ := by
          rw [mul_comm ‖e‖ (-β), ← mul_assoc, div_mul_cancel₀ (-w) (ne_of_gt hnegβ_pos), mul_comm]
        linarith
      have hα_bd : ρ * |α| ≤ ε * ‖e‖ * (-β) / 4 := by
        have h3' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (|α| + 1))).mp hρ3
        nlinarith [hρ_pos]
      have hmul_bd : ρ / (‖e‖ * (-β)) * |α| ≤ ε / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos he_pos hnegβ_pos)]; linarith
      rcases eq_or_lt_of_le (abs_nonneg α) with hα0 | hαpos
      · rw [← hα0, mul_zero]; linarith
      · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ht_bd hαpos) hmul_bd
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 - t), div_lt_iff₀ (by linarith : 0 < 1 - t)]
    have htri : |u - t * α| ≤ |u| + t * |α| := by
      calc |u - t * α| ≤ |u| + |t * α| := abs_sub _ _
        _ = |u| + t * |α| := by rw [abs_mul, abs_of_nonneg ht_nonneg]
    nlinarith [hε, ht_lt_half]
  have hx_eq : x = (1 - t) • (c + s • v) + t • p := by
    have hp_eq : p = c + α • v + β • e := by have := eq_add_of_sub_eq' hp_decomp; rw [this]; abel
    have hx_eq' : x = c + u • v + w • e := by have := eq_add_of_sub_eq' hx_decomp; rw [this]; abel
    have hcoeff_v : (1 - t) * s + t * α = u := by
      dsimp [s]; field_simp [show 1 - t ≠ 0 by linarith]; ring
    have hcoeff_e : t * β = w := div_mul_cancel₀ w (ne_of_lt hβ_neg)
    rw [hx_eq', hp_eq]
    calc c + u • v + w • e
        = ((1 - t) + t) • c + ((1 - t) * s + t * α) • v + (t * β) • e := by
            rw [sub_add_cancel, one_smul, hcoeff_v, hcoeff_e]
      _ = (1 - t) • (c + s • v) + t • (c + α • v + β • e) := by
            simp only [add_smul, smul_add, smul_smul]; abel
  have hmem := hconv (hseg s (abs_lt.mp hs_abs)) hp (by linarith) ht_nonneg (sub_add_cancel 1 t)
  rw [← hx_eq] at hmem; exact hmem.2

/-- Openness of the set of parameters `t` where `B(φ t, r)` satisfies a pair of subset
inclusions. -/
theorem isOpen_ball_inter_pair {P_A q : EuclideanSpace ℝ (Fin 2)} (hq_ne : q ≠ P_A)
    (P Q R₁ R₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    IsOpen {t : ℝ | ∃ r > 0,
      Metric.ball (convexCombFrom P_A q t) r ∩ P ⊆ R₁ ∧
      Metric.ball (convexCombFrom P_A q t) r ∩ Q ⊆ R₂} := by
  have hv_pos : 0 < ‖q - P_A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq_ne)
  rw [Metric.isOpen_iff]; rintro t ⟨r, hr, hP, hQ⟩
  refine ⟨r / (2 * ‖q - P_A‖), by positivity, fun t' ht' => ?_⟩
  have hsub_ball : Metric.ball (convexCombFrom P_A q t') (r / 2) ⊆
      Metric.ball (convexCombFrom P_A q t) r := fun x hx => by
    have hd : dist (convexCombFrom P_A q t') (convexCombFrom P_A q t) < r / 2 := by
      rw [dist_eq_norm, show convexCombFrom P_A q t' - convexCombFrom P_A q t =
        (t' - t) • (q - P_A) by
          rw [convexCombFrom_eq_add_smul, convexCombFrom_eq_add_smul]; module,
        norm_smul, Real.norm_eq_abs]
      rw [Metric.mem_ball, Real.dist_eq] at ht'
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖q - P_A‖)).mp ht'; linarith
    rw [Metric.mem_ball] at hx ⊢
    linarith [dist_triangle x (convexCombFrom P_A q t') (convexCombFrom P_A q t)]
  exact ⟨r / 2, by linarith, fun x hx => hP ⟨hsub_ball hx.1, hx.2⟩,
    fun x hx => hQ ⟨hsub_ball hx.1, hx.2⟩⟩

/-- Connectedness helper on `(a, 1)`: if two open sets cover `(a, 1)`, are disjoint on `(a, 1)`,
and the first contains the midpoint `(a + 1) / 2`, then it contains all of `(a, 1)`. -/
theorem preconnected_subset_of_disjoint_open {a : ℝ} (ha1 : a < 1) {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : Set.Ioo a 1 ⊆ U ∪ V)
    (hdisj : Set.Ioo a 1 ∩ (U ∩ V) = ∅) (hmid : (a + 1) / 2 ∈ U) :
    Set.Ioo a 1 ⊆ U := by
  by_contra hnot; rw [Set.not_subset] at hnot; obtain ⟨t', ht', ht'_not⟩ := hnot
  obtain ⟨x, hx⟩ := isPreconnected_Ioo (a := a) (b := 1) U V hU hV hcov
    ⟨(a + 1) / 2, ⟨by linarith, by linarith⟩, hmid⟩ ⟨t', ht', (hcov ht').resolve_left ht'_not⟩
  rw [← Set.mem_empty_iff_false x, ← hdisj]; exact hx

section FixedHeadingAndExit

variable {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
variable {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {P_A P_B P_T : EuclideanSpace ℝ (Fin 2)}
variable {Z_A : ℝ}

/-- Predicate asserting that a feasible trajectory `γ` begins with a fixed-heading,
constant-optimal-speed ALO glide segment from `P_A` to `P_T`. -/
def HasFixedHeadingSegmentTo (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {P_A : EuclideanSpace ℝ (Fin 2)} {Z_A : ℝ}
    {P_B : EuclideanSpace ℝ (Fin 2)} (γ : FeasibleTrajectory p W DTM P_A Z_A P_B)
    (P_T : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ t_T ∈ Set.Icc 0 γ.t_f,
    γ.pos t_T = P_T ∧
    γ.altLossAt t_T = p.aloManifold W (P_T - P_A) ∧
    (∀ t ∈ Set.Icc 0 t_T, γ.pos t = P_A + (t / t_T) • (P_T - P_A)) ∧
    (γ.V =ᵐ[volume.restrict (Set.Ioc 0 t_T)] fun _ =>
      p.vOpt (inPlaneWind W (groundHeading (P_T - P_A)))
        (crosswind W (groundHeading (P_T - P_A)))) ∧
    (∃ ψ_c : ℝ, (fun t => headingVec (γ.ψ t)) =ᵐ[volume.restrict (Set.Ioc 0 t_T)]
      fun _ => headingVec ψ_c)

/-- Definitional unfolding of `HasFixedHeadingSegmentTo`. -/
theorem hasFixedHeadingSegmentTo_def (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    {DTM : EuclideanSpace ℝ (Fin 2) → ℝ} {P_A : EuclideanSpace ℝ (Fin 2)} {Z_A : ℝ}
    {P_B : EuclideanSpace ℝ (Fin 2)} (γ : FeasibleTrajectory p W DTM P_A Z_A P_B)
    (P_T : EuclideanSpace ℝ (Fin 2)) :
    HasFixedHeadingSegmentTo p W γ P_T =
      (∃ t_T ∈ Set.Icc 0 γ.t_f,
        γ.pos t_T = P_T ∧
        γ.altLossAt t_T = p.aloManifold W (P_T - P_A) ∧
        (∀ t ∈ Set.Icc 0 t_T, γ.pos t = P_A + (t / t_T) • (P_T - P_A)) ∧
        (γ.V =ᵐ[volume.restrict (Set.Ioc 0 t_T)] fun _ =>
          p.vOpt (inPlaneWind W (groundHeading (P_T - P_A)))
            (crosswind W (groundHeading (P_T - P_A)))) ∧
        (∃ ψ_c : ℝ, (fun t => headingVec (γ.ψ t)) =ᵐ[volume.restrict (Set.Ioc 0 t_T)]
          fun _ => headingVec ψ_c)) := by rfl

/-- Predicate asserting that a free-space trajectory `γ` begins with a fixed-heading,
constant-optimal-speed ALO glide segment from `P_A` to `P_T`. -/
def HasFixedHeadingFreeSpaceSegmentTo (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    {P_A P_B : EuclideanSpace ℝ (Fin 2)} (γ : FreeSpaceTrajectory p W P_A P_B)
    (P_T : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ t_T ∈ Set.Icc 0 γ.t_f,
    γ.pos t_T = P_T ∧
    γ.altLossAt t_T = p.aloManifold W (P_T - P_A) ∧
    (∀ t ∈ Set.Icc 0 t_T, γ.pos t = P_A + (t / t_T) • (P_T - P_A)) ∧
    (γ.V =ᵐ[volume.restrict (Set.Ioc 0 t_T)] fun _ =>
      p.vOpt (inPlaneWind W (groundHeading (P_T - P_A)))
        (crosswind W (groundHeading (P_T - P_A)))) ∧
    (∃ ψ_c : ℝ, (fun t => headingVec (γ.ψ t)) =ᵐ[volume.restrict (Set.Ioc 0 t_T)]
      fun _ => headingVec ψ_c)

/-- Definitional unfolding of `HasFixedHeadingFreeSpaceSegmentTo`. -/
theorem hasFixedHeadingFreeSpaceSegmentTo_def (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    {P_A P_B : EuclideanSpace ℝ (Fin 2)} (γ : FreeSpaceTrajectory p W P_A P_B)
    (P_T : EuclideanSpace ℝ (Fin 2)) :
    HasFixedHeadingFreeSpaceSegmentTo p W γ P_T =
      (∃ t_T ∈ Set.Icc 0 γ.t_f,
        γ.pos t_T = P_T ∧
        γ.altLossAt t_T = p.aloManifold W (P_T - P_A) ∧
        (∀ t ∈ Set.Icc 0 t_T, γ.pos t = P_A + (t / t_T) • (P_T - P_A)) ∧
        (γ.V =ᵐ[volume.restrict (Set.Ioc 0 t_T)] fun _ =>
          p.vOpt (inPlaneWind W (groundHeading (P_T - P_A)))
            (crosswind W (groundHeading (P_T - P_A)))) ∧
        (∃ ψ_c : ℝ, (fun t => headingVec (γ.ψ t)) =ᵐ[volume.restrict (Set.Ioc 0 t_T)]
          fun _ => headingVec ψ_c)) := by rfl

private lemma groundHeading_smul_pos {c : ℝ} (hc : 0 < c) (dp : EuclideanSpace ℝ (Fin 2)) :
    groundHeading (c • dp) = groundHeading dp := by
  rw [groundHeading_def, groundHeading_def, Real.arctan2_def, Real.arctan2_def]
  change Complex.arg ((c * dp 0 : ℝ) + (c * dp 1 : ℝ) * Complex.I) = _
  rw [show ((c * dp 0 : ℝ) : ℂ) + ((c * dp 1 : ℝ) : ℂ) * Complex.I =
      (c : ℂ) * (((dp 0 : ℝ) : ℂ) + ((dp 1 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.arg_real_mul _ hc

/-- If a free-space trajectory with prefix ALO optimality on directly reachable points crosses the
chord extension of `P_T ≠ P_A` from `P_A` in `FREE`, then it includes a fixed-heading ALO glide
segment from `P_A` to `P_T`. -/
theorem freeSpace_fixedHeading_of_crosses_chordExtension
    {FREE : Set (EuclideanSpace ℝ (Fin 2))} (hW : ‖W‖ < p.V_max)
    (γ : FreeSpaceTrajectory p W P_A P_B) (hPT : P_T ≠ P_A)
    (hprefix_opt : ∀ {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 γ.t_f),
      DirectlyReachable FREE P_A (γ.pos t₁) →
      (γ.prefix ht₁).cost = p.aloManifold W (γ.pos t₁ - P_A))
    (hcross : ∃ t_s ∈ Set.Icc 0 γ.t_f,
      γ.pos t_s ∈ EuclideanGeometry.chordExtension FREE P_T P_A) :
    HasFixedHeadingFreeSpaceSegmentTo p W γ P_T := by
  obtain ⟨t_s, ht_s, hchord⟩ := hcross
  rw [EuclideanGeometry.mem_chordExtension_iff] at hchord
  obtain ⟨hPT_seg, hseg_sub⟩ := hchord
  set Q := γ.pos t_s
  have hQ_ne : Q ≠ P_A := fun hEq => by
    rw [hEq, segment_same, Set.mem_singleton_iff] at hPT_seg; exact hPT hPT_seg
  have ht_s_pos : 0 < t_s := lt_of_le_of_ne ht_s.1 fun h0 =>
    hQ_ne (by dsimp [Q]; rw [← h0, γ.pos_zero])
  have hreachQ : DirectlyReachable FREE P_A Q :=
    directlyReachable_iff_visibleIn.mpr
      (EuclideanGeometry.visibleIn_iff_segment_subset.mpr hseg_sub)
  obtain ⟨hV_ae, ⟨ψ_c, hψ_ae⟩, hpos_lin⟩ :=
    theorem1_freeSpace_unique_optimal hW hQ_ne (γ.prefix ht_s) (hprefix_opt ht_s hreachQ)
  rw [FreeSpaceTrajectory.prefix_t_f, FreeSpaceTrajectory.prefix_V] at hV_ae
  rw [FreeSpaceTrajectory.prefix_t_f, FreeSpaceTrajectory.prefix_ψ] at hψ_ae
  rw [FreeSpaceTrajectory.prefix_t_f, FreeSpaceTrajectory.prefix_pos] at hpos_lin
  obtain ⟨s, hs, hs_eq⟩ := mem_segment_iff_convexCombFrom.mp hPT_seg
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 => by
    rw [← h0, convexCombFrom_zero] at hs_eq; exact hPT hs_eq.symm
  have hPT_sub : P_T - P_A = s • (Q - P_A) := by
    rw [← hs_eq, convexCombFrom_eq_add_smul, add_sub_cancel_left]
  set t_T := s * t_s
  have ht_T_pos : 0 < t_T := mul_pos hs_pos ht_s_pos
  have ht_T_le_s : t_T ≤ t_s := by nlinarith [hs.2, ht_s_pos]
  have ht_T_mem : t_T ∈ Set.Icc 0 γ.t_f := ⟨le_of_lt ht_T_pos, le_trans ht_T_le_s ht_s.2⟩
  have hpos_tT : γ.pos t_T = P_T := by
    rw [hpos_lin t_T ⟨le_of_lt ht_T_pos, ht_T_le_s⟩, ← hs_eq, convexCombFrom_eq_add_smul]
    dsimp [t_T]; rw [mul_div_cancel_right₀ s (ne_of_gt ht_s_pos)]
  have halt_tT : γ.altLossAt t_T = p.aloManifold W (P_T - P_A) := by
    have h := hprefix_opt ht_T_mem
      (by rw [hpos_tT]; exact directlyReachable_of_mem_segment hreachQ hPT_seg)
    rwa [FreeSpaceTrajectory.prefix_cost, hpos_tT] at h
  refine ⟨t_T, ht_T_mem, hpos_tT, halt_tT, ?_, ?_, ⟨ψ_c, ?_⟩⟩
  · intro t ht
    rw [hpos_lin t ⟨ht.1, le_trans ht.2 ht_T_le_s⟩, hPT_sub, smul_smul]
    congr 2; dsimp [t_T]; field_simp [ne_of_gt hs_pos, ne_of_gt ht_s_pos]
  · rw [show groundHeading (P_T - P_A) = groundHeading (Q - P_A) by
      rw [hPT_sub]; exact groundHeading_smul_pos hs_pos (Q - P_A)]
    exact ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht_T_le_s) hV_ae
  · exact ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht_T_le_s) hψ_ae

/-- If an ALO trajectory crosses the chord extension of `P_T ≠ P_A` from `P_A` in `FREE`, then
it includes a fixed-heading ALO glide segment from `P_A` to `P_T`. -/
theorem theorem2_of_crosses_chordExtension (hW : ‖W‖ < p.V_max)
    (γ : FeasibleTrajectory p W DTM P_A Z_A P_B) (hALO : IsALOTrajectory γ) (hPT : P_T ≠ P_A)
    (hcross : ∃ t_s ∈ Set.Icc 0 γ.t_f,
      γ.pos t_s ∈ EuclideanGeometry.chordExtension (p.freeSpace W DTM P_A Z_A) P_T P_A) :
    HasFixedHeadingSegmentTo p W γ P_T :=
  freeSpace_fixedHeading_of_crosses_chordExtension hW γ.toFreeSpaceTrajectory hPT
    (fun ht₁ hreach₁ => by
      rw [FreeSpaceTrajectory.prefix_cost, ← FeasibleTrajectory.prefix_cost γ ht₁]
      exact (theorem1_directlyReachable_alo hW hreach₁).2 (γ.prefix ht₁) (hALO.prefix_isALO ht₁))
    hcross

/-- Any free-space trajectory inside a closed set `FREE` from `P_A ∈ FREE` to a point `P_B`
not directly reachable from `P_A` has a first exit time `t₀ ∈ [0, t_f]` where
`γ.pos t₀ ∈ directlyReachableSet FREE P_A ∩ closure (potentiallyReachableSet FREE P_A)`. -/
theorem exists_first_exit_from_directlyReachable {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsClosed FREE) (γ : FreeSpaceTrajectory p W P_A P_B)
    (hγF : ∀ t ∈ Set.Icc 0 γ.t_f, γ.pos t ∈ FREE) (hPA : P_A ∈ FREE)
    (hnot : ¬ DirectlyReachable FREE P_A P_B) :
    ∃ t₀ ∈ Set.Icc 0 γ.t_f,
      γ.pos t₀ ∈ directlyReachableSet FREE P_A ∧
      γ.pos t₀ ∈ closure (potentiallyReachableSet FREE P_A) := by
  let E : Set ℝ := {t ∈ Set.Icc 0 γ.t_f | γ.pos t ∉ directlyReachableSet FREE P_A}
  have htf_mem : γ.t_f ∈ E :=
    ⟨⟨γ.ht_f, le_rfl⟩, by rw [γ.hpos_end, mem_directlyReachableSet_iff]; exact hnot⟩
  have hE_ne : E.Nonempty := ⟨γ.t_f, htf_mem⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ ht => ht.1.1⟩
  set t₀ := sInf E
  have ht₀_ge : 0 ≤ t₀ := le_csInf hE_ne fun _ ht => ht.1.1
  have ht₀_le : t₀ ≤ γ.t_f := csInf_le hE_bdd htf_mem
  have ht₀_mem : t₀ ∈ Set.Icc 0 γ.t_f := ⟨ht₀_ge, ht₀_le⟩
  have hdir : γ.pos t₀ ∈ directlyReachableSet FREE P_A := by
    rcases eq_or_lt_of_le ht₀_ge with h0 | ht₀_pos
    · rw [← h0, γ.pos_zero, mem_directlyReachableSet_iff, directlyReachable_self_iff]; exact hPA
    · let u : ℕ → ℝ := fun n => t₀ * (1 - 1 / ((n : ℝ) + 2))
      have hu_mem : ∀ n, u n ∈ Set.Icc 0 γ.t_f := fun n => by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
        have hdiv : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hpos
        exact ⟨le_of_lt (mul_pos ht₀_pos (sub_pos.mpr hlt1)), le_trans (by nlinarith) ht₀_le⟩
      have hu_lt : ∀ n, u n < t₀ := fun n => by
        have hdiv : 0 < 1 / ((n : ℝ) + 2) := by positivity
        dsimp [u]; nlinarith
      have hu_dir : ∀ n, γ.pos (u n) ∈ directlyReachableSet FREE P_A := fun n => by
        by_contra hnot_dir; linarith [csInf_le hE_bdd ⟨hu_mem n, hnot_dir⟩, hu_lt n]
      have hu_tend : Filter.Tendsto u Filter.atTop (𝓝 t₀) := by
        have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (Filter.tendsto_add_atTop_nat 1)).congr fun n => by
              dsimp only [Function.comp_apply]; push_cast; ring
        have hsub : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2))
            Filter.atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hinv
        simpa [u] using hsub.const_mul t₀
      have hpos_tend : Filter.Tendsto (fun n => γ.pos (u n)) Filter.atTop (𝓝 (γ.pos t₀)) :=
        (γ.continuousOn_pos t₀ ht₀_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Filter.Eventually.of_forall hu_mem))
      exact (isClosed_directlyReachableSet hF P_A).mem_of_tendsto hpos_tend
        (Filter.Eventually.of_forall hu_dir)
  have hcl : γ.pos t₀ ∈ closure (potentiallyReachableSet FREE P_A) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_map⟩ :=
      (Metric.continuousWithinAt_iff.mp (γ.continuousOn_pos t₀ ht₀_mem)) ε hε
    obtain ⟨t, htE, ht_lt⟩ := exists_lt_of_csInf_lt hE_ne (by linarith : t₀ < t₀ + δ)
    have hdist_t : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hE_bdd htE))]; linarith
    exact ⟨γ.pos t, mem_potentiallyReachableSet_iff.mpr
      ⟨hγF t htE.1, fun h => htE.2 (mem_directlyReachableSet_iff.mpr h)⟩,
      by rw [dist_comm]; exact hδ_map htE.1 hdist_t⟩
  exact ⟨t₀, ht₀_mem, hdir, hcl⟩

end FixedHeadingAndExit

section PlanarSeparationHelpers

/-- Perturbing a point `φ t₀ ∈ B(c, r_c)` along an orthogonal direction `e ⊥ (q - P_A)` into an
excluded half-space `B(φ t₀, ρ) ∩ {⟪e, x - P_A⟫ > 0} ⊆ FREEᶜ` stays inside `B(c, r_c) ∩ FREEᶜ`
for sufficiently small positive steps. -/
theorem wedge_perturb_out {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A q e c : EuclideanSpace ℝ (Fin 2)} {t₀ r_c ρ : ℝ}
    (he : e ≠ 0) (he_orth : inner ℝ e (q - P_A) = 0)
    (hρ : 0 < ρ) (hball : convexCombFrom P_A q t₀ ∈ Metric.ball c r_c)
    (hout : Metric.ball (convexCombFrom P_A q t₀) ρ ∩ {x | 0 < inner ℝ e (x - P_A)} ⊆ FREEᶜ) :
    ∃ η_max > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η_max,
      convexCombFrom P_A q t₀ + η • e ∈ Metric.ball c r_c ∩ FREEᶜ := by
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hgap : 0 < r_c - dist (convexCombFrom P_A q t₀) c := sub_pos.mpr (Metric.mem_ball.mp hball)
  set η_max := min ρ (r_c - dist (convexCombFrom P_A q t₀) c) / (2 * ‖e‖)
  refine ⟨η_max, by positivity, fun η hη => ?_⟩
  set x := convexCombFrom P_A q t₀ + η • e
  have hd : dist x (convexCombFrom P_A q t₀) = η * ‖e‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hη.1)]
  have hbd1 : η * ‖e‖ < ρ := by
    have h1 : η_max ≤ ρ / (2 * ‖e‖) :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖e‖)).mp (lt_of_lt_of_le hη.2 h1); linarith
  have hbd2 : η * ‖e‖ < r_c - dist (convexCombFrom P_A q t₀) c := by
    have h1 : η_max ≤ (r_c - dist (convexCombFrom P_A q t₀) c) / (2 * ‖e‖) :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖e‖)).mp (lt_of_lt_of_le hη.2 h1); linarith
  have hx_in : 0 < inner ℝ e (x - P_A) := by
    have hsub : x - P_A = t₀ • (q - P_A) + η • e := by
      dsimp [x]; rw [convexCombFrom_eq_add_smul]; abel
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, he_orth, mul_zero, zero_add,
      real_inner_self_eq_norm_sq]
    exact mul_pos hη.1 (pow_pos he_pos 2)
  exact ⟨by rw [Metric.mem_ball]; linarith [dist_triangle x (convexCombFrom P_A q t₀) c],
    hout ⟨by rw [Metric.mem_ball, hd]; exact hbd1, hx_in⟩⟩

/-- If `B(P_A, r_A) ∩ FREE ⊆ F_1` and for every `y ∈ B(q, r') ∩ FREE` the tail `[t₁, 1]` of
`[P_A, y]` lies in `FREE` with `t₁ ≤ r_A / (4 ‖q - P_A‖)`, then `q ∉ closure F_2`. -/
theorem not_mem_closure_of_tail_free {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A q : EuclideanSpace ℝ (Fin 2)} {r_A r' t₁ : ℝ}
    (hv : q - P_A ≠ 0) (hr' : 0 < r') (hr'_rA2 : r' ≤ r_A / 2)
    (ht₁_pos : 0 < t₁) (ht₁_le1 : t₁ ≤ 1) (ht₁_bd : t₁ ≤ r_A / (4 * ‖q - P_A‖))
    (hball_A : Metric.ball P_A r_A ∩ FREE ⊆ directlyReachableSet FREE P_A)
    (htail : ∀ y ∈ Metric.ball q r' ∩ FREE, ∀ t ∈ Set.Icc t₁ 1, convexCombFrom P_A y t ∈ FREE) :
    q ∉ closure (potentiallyReachableSet FREE P_A) := by
  have hv_pos : 0 < ‖q - P_A‖ := norm_pos_iff.mpr hv
  have hφ1 : dist (convexCombFrom P_A q t₁) P_A < r_A / 2 := by
    rw [dist_eq_norm, convexCombFrom_eq_add_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (le_of_lt ht₁_pos)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ‖q - P_A‖)).mp ht₁_bd; linarith
  refine not_mem_closure_potentiallyReachable_of_ball ⟨r', hr', fun y hy => ?_⟩
  have hinit := initial_segment_mem_free hball_A ht₁_pos ht₁_le1 hφ1
    (lt_of_lt_of_le (Metric.mem_ball.mp hy.1) hr'_rA2) (htail y hy t₁ ⟨le_rfl, ht₁_le1⟩)
  rw [mem_directlyReachableSet_iff, directlyReachable_def]; intro t ht
  by_cases h1 : t ≤ t₁
  · exact hinit t ⟨ht.1, h1⟩
  · exact htail y hy t ⟨le_of_not_ge h1, ht.2⟩

/-- Combining `B(P_A, r_A) ∩ FREE ⊆ F_1`, local convexity of `B(q, r_q) ∩ FREE`, and a middle
segment hypothesis on `[t₁, t₂]` shows `q ∉ closure F_2`. -/
theorem not_mem_closure_of_mid_and_convex_end {FREE : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A q : EuclideanSpace ℝ (Fin 2)} {r_A r_q r' t₁ t₂ : ℝ}
    (hv : q - P_A ≠ 0) (hr' : 0 < r') (hr'_rq : r' ≤ r_q) (hr'_rA2 : r' ≤ r_A / 2)
    (hr'_rq2 : r' ≤ r_q / 2) (ht₁_pos : 0 < t₁) (ht₁_lt : t₁ < t₂) (ht₂_lt : t₂ < 1)
    (ht₁_bd : t₁ ≤ r_A / (4 * ‖q - P_A‖)) (ht₂_bd : 1 - t₂ ≤ r_q / (4 * ‖q - P_A‖))
    (hball_A : Metric.ball P_A r_A ∩ FREE ⊆ directlyReachableSet FREE P_A)
    (hconv_q : Convex ℝ (Metric.ball q r_q ∩ FREE))
    (hmid : ∀ y ∈ Metric.ball q r' ∩ FREE, ∀ t ∈ Set.Icc t₁ t₂, convexCombFrom P_A y t ∈ FREE) :
    q ∉ closure (potentiallyReachableSet FREE P_A) := by
  have hv_pos : 0 < ‖q - P_A‖ := norm_pos_iff.mpr hv
  have hφ2 : dist (convexCombFrom P_A q t₂) q < r_q / 2 := by
    rw [dist_eq_norm, show convexCombFrom P_A q t₂ - q = -(1 - t₂) • (q - P_A) by
      rw [convexCombFrom_eq_add_smul]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ‖q - P_A‖)).mp ht₂_bd; linarith
  refine not_mem_closure_of_tail_free hv hr' hr'_rA2 ht₁_pos (by linarith) ht₁_bd hball_A
    fun y hy t ht => ?_
  by_cases h2 : t ≤ t₂
  · exact hmid y hy t ⟨ht.1, h2⟩
  · exact final_segment_mem_free_of_convex hconv_q ⟨Metric.ball_subset_ball hr'_rq hy.1, hy.2⟩
      (by linarith) ht₂_lt hφ2 (lt_of_lt_of_le (Metric.mem_ball.mp hy.1) hr'_rq2)
      (hmid y hy t₂ ⟨le_of_lt ht₁_lt, le_rfl⟩) t ⟨le_of_not_ge h2, ht.2⟩

end PlanarSeparationHelpers

end Papers.arxiv_2304_06499
