module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoriya Nikitina, Sergejs Rogovs,
   Matthias Gerdts, "Piecewise linear value function approximations in nonlinear dynamic
   scheduling problems with VTOLs", arXiv:2303.03351, https://arxiv.org/abs/2303.03351. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Integral.DirectionalProjection
public import PaperLib.Optimization.DynamicProgramming.EvolutionaryEikonal
public import PaperLib.Optimization.Scheduling.TimeWindow

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Dynamic VTOL Scheduling and Lower-Level Shortest-Path Problem

Formalization of the mixed-integer bilevel optimal control and scheduling problem for a fleet of
autonomous vertical take-off and landing vehicles (VTOLs) from Section 3 of
`manuscript.tex` (`arXiv:2303.03351`, `2023-03-06`):

1. **Fleet domain and standing assumptions (`VTOLFleet`, `VTOLFleet.IsPartitionedAt`,
   `VTOLFleet.IsStaticAfterTStar`, `VTOLFleet.IsWellPosed`)**: time-dependent obstacle,
   free-space, ambient, and static target regions in `EuclideanSpace ℝ (Fin n_x)`, constant
   flight speed, scheduling windows, obstacle stationarity after `tStar`, and reachability.
2. **Lower-level shortest-path optimal control (`vtolControlSet`, `sphericalUnitVec`,
   `IsVTOLStateAdmissible`, `IsVTOLPathAdmissible`, `vtolPathLength`, `vtolShortestPathLen`,
   `vtolFlightDuration`, `vtolValueFun`)**: state-dependent unit-sphere control sets (including 2D
   polar parametrization via canonical `polarUnitVec` and 3D `sphericalUnitVec`), admissible
   Carathéodory trajectories, path-length integral cost, shortest-path value function, and
   equivalence via time-shift with `Dynamics.nonautonomousCtsValueFun` on `WithLp 2 (E × ℝ)`
   (`vtolValueFun_eq_sInf_stateAdmissible`, `vtolShortestPathLen_eq_vtolValueFun`,
   `vtolShortestPathLen_eq_nonautonomousCtsValueFun`).
3. **Upper-level scheduling (`IsVTOLScheduleFeasible`, `vtolScheduleObj`)**: Big-M disjunctive
   non-overlap constraints, equivalence with pairwise disjoint flight intervals
   (`vtolSchedule_disjoint_flights`, `exists_binary_wij_of_disjoint_flights`), and strictly
   ordered VTOL sequence extraction (`vtolSchedule_sorted_chain`).
4. **Evolutionary Eikonal PDE for `vtolValueFun` (`vtol_evolutionaryEikonal_of_hasGradientAt`,
   `vtol_staticEikonal_of_timeIndep`)**: genuine derivation of `-∂_t V_h + ‖∇_x V_h‖ = 1` for
   `vtolValueFun fleet` at interior free-space points via
   `Dynamics.evolutionaryHJB_of_nonautonomousValue`, plus its locally `t`-independent
   specialization `‖∇_x V_h‖ = 1`.
5. **Non-vacuity witness (`twoVTOL_oneObstacle_wellPosed`)**: concrete two-VTOL,
   one-moving-obstacle 2D fleet satisfying `IsWellPosed`, exact shortest-path and duration
   evaluations, spacetime-closed safe region, and an explicit feasible schedule `(t, w)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_03351`:

- `VTOLFleet`, `VTOLFleet.obstaclesUnion`, `VTOLFleet.IsPartitionedAt`,
  `VTOLFleet.IsStaticAfterTStar`, `VTOLFleet.IsWellPosed`.
- `range_polarUnitVec_Ico`, `sphericalUnitVec`, `sphericalUnitVec_def`, `sphericalUnitVec_apply`,
  `sphericalUnitVec_mem_sphere`, `range_sphericalUnitVec_Ico_Icc`.
- `vtolControlSet`, `vtolControlSet_polar_eq`, `vtolControlSet_spherical_eq`,
  `IsVTOLStateAdmissible`, `IsVTOLPathAdmissible`, `vtolPathLength`, `vtolShortestPathLen`,
  `vtolFlightDuration`, `vtolValueFun`, `vtolValueFun_le_of_stateAdmissible`,
  `vtolValueFun_eq_sInf_stateAdmissible`, `vtolShortestPathLen_eq_vtolValueFun`,
  `isVTOLPathAdmissible_iff_nonautonomous`, `vtolShortestPathLen_eq_nonautonomousCtsValueFun`.
- `IsVTOLScheduleFeasible`, `vtolScheduleObj`, `vtolSchedule_disjoint_flights`,
  `exists_binary_wij_of_disjoint_flights`, `vtolSchedule_sorted_chain`.
- `vtol_evolutionaryEikonal_of_hasGradientAt`, `vtol_staticEikonal_of_timeIndep`,
  `twoVTOL_oneObstacle_wellPosed`.

## Source correspondence

In `manuscript.tex`:
- `\label{sec:math_problem}`,
  `\label{ass:t*}`: `VTOLFleet`, `VTOLFleet.obstaclesUnion`, `VTOLFleet.IsPartitionedAt`,
  `VTOLFleet.IsStaticAfterTStar`, `VTOLFleet.IsWellPosed`, `vtolFlightDuration`.
- `\label{prob:SP}`,
  `\label{constr:wij}`: `IsVTOLScheduleFeasible`, `vtolScheduleObj`,
  `vtolSchedule_disjoint_flights`, `exists_binary_wij_of_disjoint_flights`,
  `vtolSchedule_sorted_chain`.
- `\label{prob:OCP}`,
  `\label{constr:OCP_4}`: `vtolControlSet`, `range_polarUnitVec_Ico`, `sphericalUnitVec`,
  `range_sphericalUnitVec_Ico_Icc`, `vtolControlSet_polar_eq`, `vtolControlSet_spherical_eq`,
  `IsVTOLStateAdmissible`, `IsVTOLPathAdmissible`, `vtolPathLength`, `vtolShortestPathLen`,
  `vtolValueFun`, `vtolShortestPathLen_eq_vtolValueFun`.
- `\label{eq:Eikonal}`: `vtol_evolutionaryEikonal_of_hasGradientAt`,
  `vtol_staticEikonal_of_timeIndep`.

## Formalization Notes

- `\label{eq:Eikonal}` in `manuscript.tex` (`arXiv:2303.03351`)
  writes `\|\nabla V_h(x_i)\| = 1` for `x_i \in \Omega_S(t)`, omitting `-\partial_t V_h` and the
  time argument in `V_h`. The static PDE `\|\nabla_x V_h\| = 1` holds under local `t`-independence
  (`vtol_staticEikonal_of_timeIndep`), whereas the general PDE for `vtolValueFun` is
  `-\partial_t V_h + \|\nabla_x V_h\| = 1` (`vtol_evolutionaryEikonal_of_hasGradientAt`).
-/

@[expose] public section

namespace Papers.arxiv_2303_03351

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### Fleet configuration, domain decomposition, and standing assumptions -/

section FleetDomain

/-- Bilevel VTOL scheduling and trajectory-planning configuration with `N` vehicles, `P` moving
obstacles, and ambient dimension `n_x` over `EuclideanSpace ℝ (Fin n_x)`. -/
@[ext]
structure VTOLFleet (n_x N P : ℕ) where
  /-- Static target region `Ω_T`. -/
  target : Set (EuclideanSpace ℝ (Fin n_x))
  /-- Moving obstacle regions `Ω_{O,p}(t)` indexed by `p : Fin P` and time `t : ℝ`. -/
  obstacle : Fin P → ℝ → Set (EuclideanSpace ℝ (Fin n_x))
  /-- Time-dependent flyable free space `Ω_S(t)`. -/
  freeSpace : ℝ → Set (EuclideanSpace ℝ (Fin n_x))
  /-- Time-dependent ambient domain `Ω(t)`. -/
  ambient : ℝ → Set (EuclideanSpace ℝ (Fin n_x))
  /-- Initial position `\overline{x}_i` of each VTOL `i : Fin N`. -/
  initPos : Fin N → EuclideanSpace ℝ (Fin n_x)
  /-- Constant flight velocity `v` shared by all VTOLs. -/
  velocity : ℝ
  /-- Earliest allowable start time `t_{i,\mathrm{min}}` for each VTOL `i : Fin N`. -/
  tMin : Fin N → ℝ
  /-- Latest allowable start time `t_{i,\mathrm{max}}` for each VTOL `i : Fin N`. -/
  tMax : Fin N → ℝ
  /-- Flight-duration penalty weight `α` in the upper-level scheduling objective. -/
  alpha : ℝ
  /-- Big-M constant `M` in the disjunctive non-overlap scheduling constraints. -/
  bigM : ℝ
  /-- Terminal time `t^⋆` after which all obstacles remain stationary. -/
  tStar : ℝ

/-- Union of all obstacle regions `Ω_O(t) = ⋃ p, Ω_{O,p}(t)` at time `t`. -/
def VTOLFleet.obstaclesUnion {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n_x)) := ⋃ p : Fin P, fleet.obstacle p t

/-- Definitional unfolding of `VTOLFleet.obstaclesUnion`. -/
theorem VTOLFleet.obstaclesUnion_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : ℝ) :
    fleet.obstaclesUnion t = ⋃ p : Fin P, fleet.obstacle p t := rfl

/-- Pointwise evaluation of `VTOLFleet.obstaclesUnion`. -/
@[simp, grind =]
lemma VTOLFleet.obstaclesUnion_apply {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : ℝ) :
    fleet.obstaclesUnion t = ⋃ p : Fin P, fleet.obstacle p t := rfl

/-- Partition condition at time `t`: `Ω(t) = Ω_T ∪ Ω_O(t) ∪ Ω_S(t)` with pairwise disjoint
target, obstacle union, and free space. -/
def VTOLFleet.IsPartitionedAt {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : ℝ) : Prop :=
  fleet.ambient t = fleet.target ∪ fleet.obstaclesUnion t ∪ fleet.freeSpace t ∧
    Disjoint fleet.target (fleet.obstaclesUnion t) ∧ Disjoint fleet.target (fleet.freeSpace t) ∧
    Disjoint (fleet.obstaclesUnion t) (fleet.freeSpace t)

/-- Definitional unfolding of `VTOLFleet.IsPartitionedAt`. -/
theorem VTOLFleet.isPartitionedAt_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : ℝ) :
    fleet.IsPartitionedAt t =
      (fleet.ambient t = fleet.target ∪ fleet.obstaclesUnion t ∪ fleet.freeSpace t ∧
        Disjoint fleet.target (fleet.obstaclesUnion t) ∧ Disjoint fleet.target (fleet.freeSpace t) ∧
        Disjoint (fleet.obstaclesUnion t) (fleet.freeSpace t)) := rfl

/-- Equivalence characterization of `VTOLFleet.IsPartitionedAt`. -/
@[simp, grind =]
lemma VTOLFleet.isPartitionedAt_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : ℝ) :
    fleet.IsPartitionedAt t ↔
      fleet.ambient t = fleet.target ∪ fleet.obstaclesUnion t ∪ fleet.freeSpace t ∧
        Disjoint fleet.target (fleet.obstaclesUnion t) ∧ Disjoint fleet.target (fleet.freeSpace t) ∧
        Disjoint (fleet.obstaclesUnion t) (fleet.freeSpace t) := Iff.rfl

/-- Under `IsPartitionedAt`, any point in `target` lies outside `freeSpace t`. -/
theorem VTOLFleet.IsPartitionedAt.not_mem_freeSpace_of_mem_target {n_x N P : ℕ}
    {fleet : VTOLFleet n_x N P} {t : ℝ} (hp : fleet.IsPartitionedAt t)
    {x : EuclideanSpace ℝ (Fin n_x)} (hx : x ∈ fleet.target) : x ∉ fleet.freeSpace t :=
  Set.disjoint_left.mp hp.2.2.1 hx

/-- Stationarity of all obstacles and free space from `fleet.tStar` onward. -/
def VTOLFleet.IsStaticAfterTStar {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) : Prop :=
  (∀ (p : Fin P) (t : ℝ), fleet.tStar ≤ t → fleet.obstacle p t = fleet.obstacle p fleet.tStar) ∧
    ∀ t : ℝ, fleet.tStar ≤ t → fleet.freeSpace t = fleet.freeSpace fleet.tStar

/-- Definitional unfolding of `VTOLFleet.IsStaticAfterTStar`. -/
theorem VTOLFleet.isStaticAfterTStar_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) :
    fleet.IsStaticAfterTStar =
      ((∀ (p : Fin P) (t : ℝ),
          fleet.tStar ≤ t → fleet.obstacle p t = fleet.obstacle p fleet.tStar) ∧
        ∀ t : ℝ, fleet.tStar ≤ t → fleet.freeSpace t = fleet.freeSpace fleet.tStar) := rfl

/-- Equivalence characterization of `VTOLFleet.IsStaticAfterTStar`. -/
@[simp, grind =]
lemma VTOLFleet.isStaticAfterTStar_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) :
    fleet.IsStaticAfterTStar ↔
      (∀ (p : Fin P) (t : ℝ),
          fleet.tStar ≤ t → fleet.obstacle p t = fleet.obstacle p fleet.tStar) ∧
        ∀ t : ℝ, fleet.tStar ≤ t → fleet.freeSpace t = fleet.freeSpace fleet.tStar := Iff.rfl

/-- Under `IsStaticAfterTStar`, the obstacle union is constant for all `t ≥ fleet.tStar`. -/
theorem VTOLFleet.IsStaticAfterTStar.obstaclesUnion_eq {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    (hs : fleet.IsStaticAfterTStar) {t : ℝ} (ht : fleet.tStar ≤ t) :
    fleet.obstaclesUnion t = fleet.obstaclesUnion fleet.tStar := by
  simp only [VTOLFleet.obstaclesUnion_apply]; exact Set.iUnion_congr fun p ↦ hs.1 p t ht

end FleetDomain

/-! ### Lower-level shortest-path optimal control problem -/

section LowerLevelOCP

/-- State- and time-dependent VTOL control constraint set `U_i(x)`: the unit sphere
`Metric.sphere 0 1` on `fleet.freeSpace t`, `{0}` on `fleet.target` outside `fleet.freeSpace t`,
and `∅` elsewhere. -/
noncomputable def vtolControlSet {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) : Set (EuclideanSpace ℝ (Fin n_x)) := by
  classical exact if x ∈ fleet.freeSpace t then Metric.sphere 0 1
    else if x ∈ fleet.target then {0} else ∅

/-- Definitional unfolding of `vtolControlSet`. -/
theorem vtolControlSet_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) :
    vtolControlSet fleet t x = by
      classical exact if x ∈ fleet.freeSpace t then Metric.sphere 0 1
        else if x ∈ fleet.target then {0} else ∅ := rfl

/-- On the free space `fleet.freeSpace t`, `vtolControlSet` equals `Metric.sphere 0 1`. -/
@[simp, grind =]
lemma vtolControlSet_of_mem_freeSpace {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} (hx : x ∈ fleet.freeSpace t) :
    vtolControlSet fleet t x = Metric.sphere 0 1 := by
  classical rw [vtolControlSet_def, ite_eq_left hx]

/-- On `fleet.target \ fleet.freeSpace t`, `vtolControlSet` equals `{0}`. -/
@[simp, grind =]
lemma vtolControlSet_of_mem_target {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} (hxS : x ∉ fleet.freeSpace t) (hxT : x ∈ fleet.target) :
    vtolControlSet fleet t x = {0} := by
  classical rw [vtolControlSet_def, ite_eq_right hxS, ite_eq_left hxT]

/-- Outside `fleet.freeSpace t ∪ fleet.target`, `vtolControlSet` is empty. -/
@[simp, grind =]
lemma vtolControlSet_of_notMem {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} (hxS : x ∉ fleet.freeSpace t) (hxT : x ∉ fleet.target) :
    vtolControlSet fleet t x = ∅ := by
  classical rw [vtolControlSet_def, ite_eq_right hxS, ite_eq_right hxT]

/-- Under `IsPartitionedAt`, `vtolControlSet` equals `{0}` on `fleet.target`. -/
theorem vtolControlSet_of_mem_target_of_partitioned {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    {t : ℝ} (hp : fleet.IsPartitionedAt t) {x : EuclideanSpace ℝ (Fin n_x)}
    (hx : x ∈ fleet.target) : vtolControlSet fleet t x = {0} :=
  vtolControlSet_of_mem_target (hp.not_mem_freeSpace_of_mem_target hx) hx

/-- Every control in `vtolControlSet` has norm at most `1`, and implies `x ∈ freeSpace t ∪ target`.
-/
theorem mem_vtolControlSet_imp {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {t : ℝ}
    {x u : EuclideanSpace ℝ (Fin n_x)} (hu : u ∈ vtolControlSet fleet t x) :
    (x ∈ fleet.freeSpace t ∪ fleet.target) ∧ ‖u‖ ≤ 1 := by
  by_cases hxS : x ∈ fleet.freeSpace t
  · rw [vtolControlSet_of_mem_freeSpace hxS, mem_sphere_zero_iff_norm] at hu
    exact ⟨Or.inl hxS, hu.le⟩
  · by_cases hxT : x ∈ fleet.target
    · rw [vtolControlSet_of_mem_target hxS hxT, mem_singleton_iff] at hu
      exact ⟨Or.inr hxT, by rw [hu, norm_zero]; exact zero_le_one⟩
    · rw [vtolControlSet_of_notMem hxS hxT] at hu; exact False.elim hu

/-- Surjectivity of canonical `polarUnitVec` on `[0, 2π)` onto
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem range_polarUnitVec_Ico :
    polarUnitVec '' Ico 0 (2 * Real.pi) = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine Subset.antisymm (fun _ ⟨α, _, hα⟩ ↦ hα ▸ polarUnitVec_mem_sphere α) fun v hv ↦ ?_
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have hv' : WithLp.toLp 2 (WithLp.ofLp v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := hv
    rw [EuclideanSpace.toLp_mem_sphere_zero_one_iff] at hv'
    simpa [dotProduct, Fin.sum_univ_two, ← sq] using hv'
  have hv0_bd : -1 ≤ v 0 ∧ v 0 ≤ 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by linarith [sq_nonneg (v 1)]))
  let θ := Real.arccos (v 0)
  have hθ_cos : Real.cos θ = v 0 := Real.cos_arccos hv0_bd.1 hv0_bd.2
  have hθ_sin : Real.sin θ = |v 1| := by
    rw [Real.sin_arccos, show 1 - v 0 ^ 2 = v 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 (v 1) with hv1_nn | hv1_neg
  · refine ⟨θ, ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩,
      by ext i; fin_cases i <;> simp [hθ_cos, hθ_sin, abs_of_nonneg hv1_nn]⟩
  · have hθ_pos : 0 < θ := Real.arccos_pos.mpr
      (by by_contra hge; push Not at hge; nlinarith [sq_pos_of_neg hv1_neg])
    refine ⟨2 * Real.pi - θ, ⟨by linarith [Real.arccos_le_pi (v 0)], by linarith⟩, ?_⟩
    ext i; fin_cases i
    · simp [Real.cos_two_pi_sub, hθ_cos]
    · simp [Real.sin_two_pi_sub, hθ_sin, abs_of_neg hv1_neg]

/-- 3D unit sphere parametrization
`(α, β) ↦ WithLp.toLp 2 ![Real.cos α * Real.sin β, Real.sin α * Real.sin β, Real.cos β]`. -/
noncomputable def sphericalUnitVec (α β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos α * Real.sin β, Real.sin α * Real.sin β, Real.cos β]

/-- Definitional identity for `sphericalUnitVec`. -/
theorem sphericalUnitVec_def (α β : ℝ) :
    sphericalUnitVec α β =
      WithLp.toLp 2 ![Real.cos α * Real.sin β, Real.sin α * Real.sin β, Real.cos β] := rfl

/-- Pointwise evaluation of `sphericalUnitVec`. -/
@[simp, grind =]
lemma sphericalUnitVec_apply (α β : ℝ) (i : Fin 3) :
    sphericalUnitVec α β i = ![Real.cos α * Real.sin β, Real.sin α * Real.sin β, Real.cos β] i :=
  rfl

/-- Every `sphericalUnitVec α β` lies on the unit sphere in `EuclideanSpace ℝ (Fin 3)`. -/
theorem sphericalUnitVec_mem_sphere (α β : ℝ) :
    sphericalUnitVec α β ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [sphericalUnitVec_def, EuclideanSpace.toLp_mem_sphere_zero_one_iff]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  nlinarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β]

/-- Surjectivity of `sphericalUnitVec` on `[0, 2π) × [0, π]` onto
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem range_sphericalUnitVec_Ico_Icc :
    (fun p : ℝ × ℝ ↦ sphericalUnitVec p.1 p.2) '' (Ico 0 (2 * Real.pi) ×ˢ Icc 0 Real.pi) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  refine Subset.antisymm (fun _ ⟨p, _, hp⟩ ↦ hp ▸ sphericalUnitVec_mem_sphere p.1 p.2)
    fun v hv ↦ ?_
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have hv' : WithLp.toLp 2 (WithLp.ofLp v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := hv
    rw [EuclideanSpace.toLp_mem_sphere_zero_one_iff] at hv'
    simpa [dotProduct, Fin.sum_univ_three, ← sq] using hv'
  have hv2_bd : -1 ≤ v 2 ∧ v 2 ≤ 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]))
  let β := Real.arccos (v 2)
  have hβ_mem : β ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hβ_cos : Real.cos β = v 2 := Real.cos_arccos hv2_bd.1 hv2_bd.2
  let r := Real.sqrt (1 - v 2 ^ 2)
  have hβ_sin : Real.sin β = r := Real.sin_arccos (v 2)
  have hr_sq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [Real.sq_sqrt (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])]; linarith
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - v 2 ^ 2)) with hr0 | hr_pos
  · have hr_z : r = 0 := hr0.symm
    have h01 : v 0 ^ 2 + v 1 ^ 2 = 0 := by rw [← hr_sq, hr_z]; ring
    refine ⟨(0, β), ⟨⟨le_rfl, by positivity⟩, hβ_mem⟩, ?_⟩
    ext i; fin_cases i <;>
      simp [hβ_sin, hr_z, hβ_cos, show v 0 = 0 by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
        show v 1 = 0 by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]]
  · have hw : WithLp.toLp 2 ![v 0 / r, v 1 / r] ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [EuclideanSpace.toLp_mem_sphere_zero_one_iff]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hrn : r ≠ 0 := hr_pos.ne'; field_simp [hrn]; exact hr_sq.symm
    obtain ⟨α, hα_mem, hα_eq⟩ := range_polarUnitVec_Ico.symm ▸ hw
    have hcos : Real.cos α = v 0 / r := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hα_eq
    have hsin : Real.sin α = v 1 / r := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hα_eq
    refine ⟨(α, β), ⟨hα_mem, hβ_mem⟩, ?_⟩
    ext i; fin_cases i
    · simpa [hcos, hβ_sin] using div_mul_cancel₀ (v 0) hr_pos.ne'
    · simpa [hsin, hβ_sin] using div_mul_cancel₀ (v 1) hr_pos.ne'
    · simp [hβ_cos]

/-- Planar polar-coordinate parametrization of `vtolControlSet` on `fleet.freeSpace t` in dimension
`n_x = 2`. -/
theorem vtolControlSet_polar_eq {N P : ℕ} {fleet : VTOLFleet 2 N P} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fleet.freeSpace t) :
    polarUnitVec '' Ico 0 (2 * Real.pi) = vtolControlSet fleet t x := by
  rw [vtolControlSet_of_mem_freeSpace hx, range_polarUnitVec_Ico]

/-- 3D spherical-coordinate parametrization of `vtolControlSet` on `fleet.freeSpace t` in
dimension `n_x = 3`. -/
theorem vtolControlSet_spherical_eq {N P : ℕ} {fleet : VTOLFleet 3 N P} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ fleet.freeSpace t) :
    (fun p : ℝ × ℝ ↦ sphericalUnitVec p.1 p.2) '' (Ico 0 (2 * Real.pi) ×ˢ Icc 0 Real.pi) =
      vtolControlSet fleet t x := by
  rw [vtolControlSet_of_mem_freeSpace hx, range_sphericalUnitVec_Ico_Icc]

/-- Admissibility of a lower-level trajectory-control pair `(x, u)` starting from an arbitrary
state `x₀` at time `t₀`: initial condition `x t₀ = x₀`, continuity on `[t₀, ∞)`, safe-or-target
state containment `x t ∈ fleet.freeSpace t ∪ fleet.target`, a.e. control constraint
`u t ∈ vtolControlSet fleet t (x t)`, Carathéodory integral equation `x t = x₀ + ∫_{t₀}^t u`, and
integrability of the free-space running cost over `(t₀, ∞)`. -/
def IsVTOLStateAdmissible {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) : Prop :=
  x t₀ = x₀ ∧ ContinuousOn x (Ici t₀) ∧
    (∀ t ≥ t₀, x t ∈ fleet.freeSpace t ∪ fleet.target) ∧
    (∀ᵐ t ∂volume.restrict (Ici t₀), u t ∈ vtolControlSet fleet t (x t)) ∧
    (∀ t ≥ t₀, IntervalIntegrable u volume t₀ t ∧ x t = x₀ + ∫ s in t₀..t, u s) ∧
    IntegrableOn (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t))
      (Ioi t₀) volume

/-- Definitional unfolding of `IsVTOLStateAdmissible`. -/
theorem isVTOLStateAdmissible_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsVTOLStateAdmissible fleet t₀ x₀ x u =
      (x t₀ = x₀ ∧ ContinuousOn x (Ici t₀) ∧
        (∀ t ≥ t₀, x t ∈ fleet.freeSpace t ∪ fleet.target) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀), u t ∈ vtolControlSet fleet t (x t)) ∧
        (∀ t ≥ t₀, IntervalIntegrable u volume t₀ t ∧ x t = x₀ + ∫ s in t₀..t, u s) ∧
        IntegrableOn (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t))
          (Ioi t₀) volume) := rfl

/-- Equivalence characterization of `IsVTOLStateAdmissible`. -/
@[simp, grind =]
lemma isVTOLStateAdmissible_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsVTOLStateAdmissible fleet t₀ x₀ x u ↔
      x t₀ = x₀ ∧ ContinuousOn x (Ici t₀) ∧
        (∀ t ≥ t₀, x t ∈ fleet.freeSpace t ∪ fleet.target) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀), u t ∈ vtolControlSet fleet t (x t)) ∧
        (∀ t ≥ t₀, IntervalIntegrable u volume t₀ t ∧ x t = x₀ + ∫ s in t₀..t, u s) ∧
        IntegrableOn (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t))
          (Ioi t₀) volume := Iff.rfl

/-- Admissibility of a lower-level trajectory-control pair `(x, u)` for VTOL `i` starting at time
`t_i` from `fleet.initPos i`. -/
def IsVTOLPathAdmissible {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N) (t_i : ℝ)
    (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) : Prop :=
  IsVTOLStateAdmissible fleet t_i (fleet.initPos i) x u

/-- Definitional unfolding of `IsVTOLPathAdmissible`. -/
theorem isVTOLPathAdmissible_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N) (t_i : ℝ)
    (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsVTOLPathAdmissible fleet i t_i x u =
      (x t_i = fleet.initPos i ∧ ContinuousOn x (Ici t_i) ∧
        (∀ t ≥ t_i, x t ∈ fleet.freeSpace t ∪ fleet.target) ∧
        (∀ᵐ t ∂volume.restrict (Ici t_i), u t ∈ vtolControlSet fleet t (x t)) ∧
        (∀ t ≥ t_i, IntervalIntegrable u volume t_i t ∧
          x t = fleet.initPos i + ∫ s in t_i..t, u s) ∧
        IntegrableOn (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t))
          (Ioi t_i) volume) := rfl

/-- Equivalence characterization of `IsVTOLPathAdmissible`. -/
@[simp, grind =]
lemma isVTOLPathAdmissible_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N) (t_i : ℝ)
    (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsVTOLPathAdmissible fleet i t_i x u ↔
      x t_i = fleet.initPos i ∧ ContinuousOn x (Ici t_i) ∧
        (∀ t ≥ t_i, x t ∈ fleet.freeSpace t ∪ fleet.target) ∧
        (∀ᵐ t ∂volume.restrict (Ici t_i), u t ∈ vtolControlSet fleet t (x t)) ∧
        (∀ t ≥ t_i, IntervalIntegrable u volume t_i t ∧
          x t = fleet.initPos i + ∫ s in t_i..t, u s) ∧
        IntegrableOn (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t))
          (Ioi t_i) volume := Iff.rfl

/-- Total path length `∫_{t_i}^∞ χ_{Ω_S(t)}(x(t)) dt` of trajectory `x` starting at `t_i`. -/
noncomputable def vtolPathLength {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (t_i : ℝ) : ℝ :=
  ∫ t in Ioi t_i, Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t)

/-- Definitional unfolding of `vtolPathLength`. -/
theorem vtolPathLength_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (t_i : ℝ) :
    vtolPathLength fleet x t_i =
      ∫ t in Ioi t_i, Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t) := rfl

/-- Pointwise evaluation of `vtolPathLength`. -/
@[simp, grind =]
lemma vtolPathLength_apply {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (t_i : ℝ) :
    vtolPathLength fleet x t_i =
      ∫ t in Ioi t_i, Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t) := rfl

/-- Every `vtolPathLength` is nonnegative. -/
theorem vtolPathLength_nonneg {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (t_i : ℝ) :
    0 ≤ vtolPathLength fleet x t_i := by
  rw [vtolPathLength_apply]
  exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Lower-level shortest path length `d_i(t_i)` from `fleet.initPos i` starting at time `t_i`. -/
noncomputable def vtolShortestPathLen {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (t_i : ℝ) : ℝ :=
  sInf { v | ∃ x u, IsVTOLPathAdmissible fleet i t_i x u ∧ v = vtolPathLength fleet x t_i }

/-- Definitional unfolding of `vtolShortestPathLen`. -/
theorem vtolShortestPathLen_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N) (t_i : ℝ) :
    vtolShortestPathLen fleet i t_i =
      sInf { v | ∃ x u, IsVTOLPathAdmissible fleet i t_i x u ∧ v = vtolPathLength fleet x t_i } :=
  rfl

/-- Pointwise evaluation of `vtolShortestPathLen`. -/
@[simp, grind =]
lemma vtolShortestPathLen_apply {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N) (t_i : ℝ) :
    vtolShortestPathLen fleet i t_i =
      sInf { v | ∃ x u, IsVTOLPathAdmissible fleet i t_i x u ∧ v = vtolPathLength fleet x t_i } :=
  rfl

/-- Lower-bound `0 ≤ vtolShortestPathLen fleet i t_i`. -/
theorem vtolShortestPathLen_nonneg {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (t_i : ℝ) : 0 ≤ vtolShortestPathLen fleet i t_i := by
  rw [vtolShortestPathLen_apply]
  exact Real.sInf_nonneg fun _ ⟨x, _, _, hv⟩ ↦ hv ▸ vtolPathLength_nonneg fleet x t_i

/-- Every admissible pair `(x, u)` bounds `vtolShortestPathLen fleet i t_i` from above. -/
theorem vtolShortestPathLen_le {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {i : Fin N} {t_i : ℝ}
    {x u : ℝ → EuclideanSpace ℝ (Fin n_x)} (hadm : IsVTOLPathAdmissible fleet i t_i x u) :
    vtolShortestPathLen fleet i t_i ≤ vtolPathLength fleet x t_i := by
  rw [vtolShortestPathLen_apply]
  exact csInf_le ⟨0, fun _ ⟨x', _, _, hv⟩ ↦ hv ▸ vtolPathLength_nonneg fleet x' t_i⟩
    ⟨x, u, hadm, rfl⟩

/-- Lower-bound introduction for `vtolShortestPathLen` when an admissible path exists. -/
theorem le_vtolShortestPathLen {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {i : Fin N} {t_i : ℝ}
    (hne : ∃ x u, IsVTOLPathAdmissible fleet i t_i x u) {a : ℝ}
    (ha : ∀ x u, IsVTOLPathAdmissible fleet i t_i x u → a ≤ vtolPathLength fleet x t_i) :
    a ≤ vtolShortestPathLen fleet i t_i := by
  rw [vtolShortestPathLen_apply]; obtain ⟨x₀, u₀, h₀⟩ := hne
  exact le_csInf ⟨vtolPathLength fleet x₀ t_i, x₀, u₀, h₀, rfl⟩ fun _ ⟨x, u, h, hv⟩ ↦ hv ▸ ha x u h

/-- Flight duration `D_i(t_i) = d_i(t_i) / v` of VTOL `i` starting at `t_i`. -/
noncomputable def vtolFlightDuration {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (t_i : ℝ) : ℝ :=
  vtolShortestPathLen fleet i t_i / fleet.velocity

/-- Definitional unfolding of `vtolFlightDuration`. -/
theorem vtolFlightDuration_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (t_i : ℝ) :
    vtolFlightDuration fleet i t_i = vtolShortestPathLen fleet i t_i / fleet.velocity := rfl

/-- Pointwise evaluation of `vtolFlightDuration`. -/
@[simp, grind =]
lemma vtolFlightDuration_apply {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (i : Fin N)
    (t_i : ℝ) :
    vtolFlightDuration fleet i t_i = vtolShortestPathLen fleet i t_i / fleet.velocity := rfl

/-- Nonnegativity of `vtolFlightDuration` under positive velocity `0 < fleet.velocity`. -/
theorem vtolFlightDuration_nonneg {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    (hv : 0 < fleet.velocity) (i : Fin N) (t_i : ℝ) :
    0 ≤ vtolFlightDuration fleet i t_i :=
  div_nonneg (vtolShortestPathLen_nonneg fleet i t_i) hv.le

/-! ### Bridge to `Dynamics.nonautonomousCtsValueFun` via time shift -/

private lemma mp_add_left_Ici (t_i : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ t_i + s) (volume.restrict (Ici 0)) (volume.restrict (Ici t_i)) :=
  (show (fun s : ℝ ↦ t_i + s) ⁻¹' Ici t_i = Ici 0 by ext s; simp) ▸
    (measurePreserving_add_left volume t_i).restrict_preimage (s := Ici t_i) measurableSet_Ici

private lemma mp_add_left_Ioi (t_i : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ t_i + s) (volume.restrict (Ioi 0)) (volume.restrict (Ioi t_i)) :=
  (show (fun s : ℝ ↦ t_i + s) ⁻¹' Ioi t_i = Ioi 0 by ext s; simp) ▸
    (measurePreserving_add_left volume t_i).restrict_preimage (s := Ioi t_i) measurableSet_Ioi

private lemma mp_sub_right_Ici (t_i : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t - t_i) (volume.restrict (Ici t_i)) (volume.restrict (Ici 0)) :=
  (show (fun t : ℝ ↦ t - t_i) ⁻¹' Ici 0 = Ici t_i by ext t; simp) ▸
    (measurePreserving_sub_right volume t_i).restrict_preimage (s := Ici 0) measurableSet_Ici

private lemma isVTOLStateAdmissible_shift_core {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    (x t₀ = x₀ ∧ ContinuousOn x (Ici t₀) ∧
      (∀ᵐ t ∂volume.restrict (Ici t₀), u t ∈ vtolControlSet fleet t (x t)) ∧
      (∀ t ≥ t₀, IntervalIntegrable u volume t₀ t ∧ x t = x₀ + ∫ s in t₀..t, u s) ∧
      IntegrableOn (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t))
        (Ioi t₀) volume) ↔
    ((fun s ↦ x (t₀ + s)) 0 = x₀ ∧ ContinuousOn (fun s ↦ x (t₀ + s)) (Ici 0) ∧
      (∀ᵐ s ∂volume.restrict (Ici 0),
        u (t₀ + s) ∈ vtolControlSet fleet (t₀ + s) (x (t₀ + s))) ∧
      (∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun r ↦ u (t₀ + r)) volume 0 s ∧
        x (t₀ + s) = x₀ + ∫ r in (0 : ℝ)..s, u (t₀ + r)) ∧
      IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * s) *
          Set.indicator (fleet.freeSpace (t₀ + s)) (fun _ ↦ (1 : ℝ)) (x (t₀ + s)))
        (Ioi 0) volume) := by
  have h0 : x t₀ = x₀ ↔ x (t₀ + 0) = x₀ := by rw [add_zero]
  have hcont : ContinuousOn x (Ici t₀) ↔ ContinuousOn (fun s ↦ x (t₀ + s)) (Ici 0) :=
    ⟨fun hx ↦ hx.comp (continuous_const.add continuous_id).continuousOn
      (fun _ hs ↦ le_add_of_nonneg_right hs), fun hy ↦ (hy.comp
        (continuous_id.sub continuous_const).continuousOn
        (fun _ ht ↦ sub_nonneg.mpr ht)).congr fun _ _ ↦ by simp⟩
  have hae : (∀ᵐ t ∂volume.restrict (Ici t₀), u t ∈ vtolControlSet fleet t (x t)) ↔
      (∀ᵐ s ∂volume.restrict (Ici 0),
        u (t₀ + s) ∈ vtolControlSet fleet (t₀ + s) (x (t₀ + s))) := by
    refine ⟨fun h ↦ (mp_add_left_Ici t₀).quasiMeasurePreserving.ae h, fun h ↦ ?_⟩
    filter_upwards [(mp_sub_right_Ici t₀).quasiMeasurePreserving.ae h] with t ht
    simpa only [add_sub_cancel] using ht
  have hint_eq : (∀ t ≥ t₀, IntervalIntegrable u volume t₀ t ∧ x t = x₀ + ∫ s in t₀..t, u s) ↔
      (∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun r ↦ u (t₀ + r)) volume 0 s ∧
        x (t₀ + s) = x₀ + ∫ r in (0 : ℝ)..s, u (t₀ + r)) := by
    refine ⟨fun h s hs ↦ ?_, fun h t ht ↦ ?_⟩
    · obtain ⟨hi, hx⟩ := h (t₀ + s) (le_add_of_nonneg_right hs)
      have hcomm : IntervalIntegrable (fun r ↦ u (r + t₀)) volume 0 s := by
        simpa only [sub_self, add_sub_cancel_left] using hi.comp_add_right t₀
      exact ⟨by simpa only [add_comm t₀] using hcomm,
        by rw [hx, intervalIntegral.integral_comp_add_left u t₀, add_zero]⟩
    · obtain ⟨hi, hx⟩ := h (t - t₀) (sub_nonneg.mpr ht)
      have hsub : IntervalIntegrable (fun r ↦ u (r + t₀)) volume 0 (t - t₀) := by
        simpa only [add_comm t₀] using hi
      rw [add_sub_cancel] at hx
      exact ⟨by simpa only [zero_add, sub_add_cancel] using hsub.comp_sub_right t₀,
        by rw [hx, intervalIntegral.integral_comp_add_left u t₀, add_zero, add_sub_cancel]⟩
  have hint_cost : IntegrableOn
        (fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t)) (Ioi t₀) volume ↔
      IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * s) *
          Set.indicator (fleet.freeSpace (t₀ + s)) (fun _ ↦ (1 : ℝ)) (x (t₀ + s)))
        (Ioi 0) volume := by
    have heq_fun : (fun s ↦ Real.exp (-(0 : ℝ) * s) *
          Set.indicator (fleet.freeSpace (t₀ + s)) (fun _ ↦ (1 : ℝ)) (x (t₀ + s))) =
        fun s ↦ Set.indicator (fleet.freeSpace (t₀ + s)) (fun _ ↦ (1 : ℝ)) (x (t₀ + s)) := by
      ext s; simp
    rw [heq_fun, IntegrableOn, IntegrableOn]
    exact ((mp_add_left_Ioi t₀).integrable_comp_emb (measurableEmbedding_addLeft t₀)).symm
  simp only [h0, hcont, hae, hint_eq, hint_cost]

private lemma safe_mem_of_ae_continuous {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {t_i : ℝ}
    (hsafe : IsClosed { p : ℝ × EuclideanSpace ℝ (Fin n_x) |
      p.2 ∈ fleet.freeSpace p.1 ∪ fleet.target })
    {x u : ℝ → EuclideanSpace ℝ (Fin n_x)} (hxc : ContinuousOn x (Ici t_i))
    (hae : ∀ᵐ t ∂volume.restrict (Ici t_i), u t ∈ vtolControlSet fleet t (x t)) :
    ∀ t ≥ t_i, x t ∈ fleet.freeSpace t ∪ fleet.target := by
  intro t ht
  have hae_mem : ∀ᵐ s ∂volume.restrict (Ici t_i), x s ∈ fleet.freeSpace s ∪ fleet.target :=
    hae.mono fun _ hs ↦ (mem_vtolControlSet_imp hs).1
  have hseq : ∀ n : ℕ, ∃ s ∈ Ioo t (t + 1 / (n + 1 : ℝ)),
      x s ∈ fleet.freeSpace s ∪ fleet.target := fun n ↦ by
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hmid_lt : t + 1 / (2 * (n + 1 : ℝ)) < t + 1 / (n + 1 : ℝ) := by
      linarith [div_lt_div_of_pos_left zero_lt_one hn
        (by linarith [hn] : (n + 1 : ℝ) < 2 * (n + 1))]
    have hpos : 0 < volume (Ioo t (t + 1 / (n + 1 : ℝ))) :=
      isOpen_Ioo.measure_pos volume ⟨t + 1 / (2 * (n + 1 : ℝ)),
        ⟨by linarith [show (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) by positivity], hmid_lt⟩⟩
    have hpos_res : 0 < (volume.restrict (Ici t_i)) (Ioo t (t + 1 / (n + 1 : ℝ))) := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left
        (fun _ (hs : _ ∈ Ioo _ _) ↦ ht.trans hs.1.le)]; exact hpos
    by_contra hnone; push Not at hnone
    have hsub' : Ioo t (t + 1 / (n + 1 : ℝ)) ⊆ { s | x s ∉ fleet.freeSpace s ∪ fleet.target } :=
      fun s hs ↦ hnone s hs
    have hle := measure_mono (μ := volume.restrict (Ici t_i)) hsub'
    rw [ae_iff.mp hae_mem] at hle; exact (not_le_of_gt hpos_res) hle
  choose s hs_mem hs_safe using hseq
  have hs_tend : Tendsto s atTop (𝓝 t) := by
    have hadd : Tendsto (fun n : ℕ ↦ t + (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 t) := by
      simpa only [add_zero, one_div] using
        (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
      (fun n ↦ (hs_mem n).1.le) (fun n ↦ (hs_mem n).2.le)
  have hx_tend : Tendsto (fun n ↦ (s n, x (s n))) atTop (𝓝 (t, x t)) :=
    hs_tend.prodMk_nhds ((hxc t ht).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
        (Eventually.of_forall fun n ↦ ht.trans (hs_mem n).1.le)))
  exact hsafe.mem_of_tendsto hx_tend (Eventually.of_forall fun n ↦ hs_safe n)

/-- Unconditional forward direction: any `IsVTOLStateAdmissible` pair `(x, u)` from `(t₀, x₀)`
shifts to a finite-admissible pair `(x (t₀ + ·), u (t₀ + ·))` with equal cost. -/
theorem isVTOLStateAdmissible_to_nonautonomous {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {x u : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hadm : IsVTOLStateAdmissible fleet t₀ x₀ x u) :
    ((fun s ↦ x (t₀ + s)) 0 = x₀ ∧ ContinuousOn (fun s ↦ x (t₀ + s)) (Ici 0) ∧
      (∀ᵐ s ∂volume.restrict (Ici 0),
        u (t₀ + s) ∈ vtolControlSet fleet (t₀ + s) (x (t₀ + s))) ∧
      (∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun r ↦ u (t₀ + r)) volume 0 s ∧
        x (t₀ + s) = x₀ + ∫ r in (0 : ℝ)..s, u (t₀ + r)) ∧
      IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * s) *
          Set.indicator (fleet.freeSpace (t₀ + s)) (fun _ ↦ (1 : ℝ)) (x (t₀ + s)))
        (Ioi 0) volume) ∧
    Dynamics.nonautonomousCtsCost
        (fun t y _ ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) y)
        0 t₀ (fun s ↦ x (t₀ + s)) (fun s ↦ u (t₀ + s)) =
      vtolPathLength fleet x t₀ := by
  refine ⟨(isVTOLStateAdmissible_shift_core fleet t₀ x₀ x u).mp
    ⟨hadm.1, hadm.2.1, hadm.2.2.2.1, hadm.2.2.2.2.1, hadm.2.2.2.2.2⟩, ?_⟩
  rw [Dynamics.nonautonomousCtsCost_apply, vtolPathLength_apply]
  have heq : (fun s : ℝ ↦ Real.exp (-(0 : ℝ) * s) *
        Set.indicator (fleet.freeSpace (t₀ + s)) (fun _ ↦ (1 : ℝ)) (x (t₀ + s))) =
      fun s ↦ Set.indicator (fleet.freeSpace (t₀ + s)) (fun _ ↦ (1 : ℝ)) (x (t₀ + s)) := by
    ext s; simp
  rw [heq]
  exact (mp_add_left_Ioi t₀).integral_comp (measurableEmbedding_addLeft t₀)
    (g := fun t ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t))

/-- **State-level time-shift admissibility equivalence** when the spacetime safe-or-target region
`{ (t, y) | y ∈ fleet.freeSpace t ∪ fleet.target }` is closed. -/
theorem isVTOLStateAdmissible_iff_nonautonomous {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (hsafe : IsClosed { p : ℝ × EuclideanSpace ℝ (Fin n_x) |
      p.2 ∈ fleet.freeSpace p.1 ∪ fleet.target })
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsVTOLStateAdmissible fleet t₀ x₀ x u ↔
      ((fun s ↦ x (t₀ + s)) 0 = x₀ ∧ ContinuousOn (fun s ↦ x (t₀ + s)) (Ici 0) ∧
        (∀ᵐ s ∂volume.restrict (Ici 0),
          u (t₀ + s) ∈ vtolControlSet fleet (t₀ + s) (x (t₀ + s))) ∧
        (∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun r ↦ u (t₀ + r)) volume 0 s ∧
          x (t₀ + s) = x₀ + ∫ r in (0 : ℝ)..s, u (t₀ + r)) ∧
        IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * s) *
            Set.indicator (fleet.freeSpace (t₀ + s)) (fun _ ↦ (1 : ℝ)) (x (t₀ + s)))
          (Ioi 0) volume) := by
  rw [isVTOLStateAdmissible_iff]
  refine ⟨fun ⟨hx0, hxc, _, huae, hxint, hcost⟩ ↦
    (isVTOLStateAdmissible_shift_core fleet t₀ x₀ x u).mp ⟨hx0, hxc, huae, hxint, hcost⟩,
    fun h ↦ ?_⟩
  obtain ⟨hx0, hxc, huae, hxint, hcost⟩ :=
    (isVTOLStateAdmissible_shift_core fleet t₀ x₀ x u).mpr h
  exact ⟨hx0, hxc, safe_mem_of_ae_continuous hsafe hxc huae, huae, hxint, hcost⟩

/-- **Time-shift admissibility equivalence** for `IsVTOLPathAdmissible` when the spacetime
safe-or-target region `{ (t, y) | y ∈ fleet.freeSpace t ∪ fleet.target }` is closed. -/
theorem isVTOLPathAdmissible_iff_nonautonomous {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (hsafe : IsClosed { p : ℝ × EuclideanSpace ℝ (Fin n_x) |
      p.2 ∈ fleet.freeSpace p.1 ∪ fleet.target })
    (i : Fin N) (t_i : ℝ) (x u : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsVTOLPathAdmissible fleet i t_i x u ↔
      ((fun s ↦ x (t_i + s)) 0 = fleet.initPos i ∧
        ContinuousOn (fun s ↦ x (t_i + s)) (Ici 0) ∧
        (∀ᵐ s ∂volume.restrict (Ici 0),
          u (t_i + s) ∈ vtolControlSet fleet (t_i + s) (x (t_i + s))) ∧
        (∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun r ↦ u (t_i + r)) volume 0 s ∧
          x (t_i + s) = fleet.initPos i + ∫ r in (0 : ℝ)..s, u (t_i + r)) ∧
        IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * s) *
            Set.indicator (fleet.freeSpace (t_i + s)) (fun _ ↦ (1 : ℝ)) (x (t_i + s)))
          (Ioi 0) volume) :=
  isVTOLStateAdmissible_iff_nonautonomous fleet hsafe t_i (fleet.initPos i) x u

/-- Unified lower-level value function `V_h(t₀, x₀)` over `EuclideanSpace ℝ (Fin n_x)`. -/
noncomputable def vtolValueFun {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) : ℝ :=
  Dynamics.nonautonomousCtsValueFun
    (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin n_x)) w ↦ w)
    (fun t y _ ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) y)
    (vtolControlSet fleet) 0 t₀ x₀

/-- Definitional unfolding of `vtolValueFun`. -/
theorem vtolValueFun_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    vtolValueFun fleet t₀ x₀ =
      Dynamics.nonautonomousCtsValueFun
        (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin n_x)) w ↦ w)
        (fun t y _ ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) y)
        (vtolControlSet fleet) 0 t₀ x₀ := rfl

/-- Pointwise evaluation of `vtolValueFun`. -/
@[simp, grind =]
lemma vtolValueFun_apply {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    vtolValueFun fleet t₀ x₀ =
      Dynamics.nonautonomousCtsValueFun
        (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin n_x)) w ↦ w)
        (fun t y _ ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) y)
        (vtolControlSet fleet) 0 t₀ x₀ := rfl

/-- Any `IsVTOLStateAdmissible` pair `(x, u)` from `(t₀, x₀)` upper-bounds `vtolValueFun`. -/
theorem vtolValueFun_le_of_stateAdmissible {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {x u : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hadm : IsVTOLStateAdmissible fleet t₀ x₀ x u) :
    vtolValueFun fleet t₀ x₀ ≤ vtolPathLength fleet x t₀ := by
  rw [vtolValueFun_apply, Dynamics.nonautonomousCtsValueFun_apply]
  obtain ⟨hadm', hcost⟩ := isVTOLStateAdmissible_to_nonautonomous hadm
  refine csInf_le ⟨0, ?_⟩ ⟨fun s ↦ x (t₀ + s), fun s ↦ u (t₀ + s), hadm', hcost.symm⟩
  rintro _ ⟨_, _, _, rfl⟩; rw [Dynamics.nonautonomousCtsCost_apply]
  exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- **State-level value function characterization**: when `{ (t, y) | y ∈ freeSpace t ∪ target }`
is closed, `vtolValueFun fleet t₀ x₀` equals the infimum of `vtolPathLength fleet x t₀` over all
`IsVTOLStateAdmissible fleet t₀ x₀ x u` pairs. -/
theorem vtolValueFun_eq_sInf_stateAdmissible {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (hsafe : IsClosed { p : ℝ × EuclideanSpace ℝ (Fin n_x) |
      p.2 ∈ fleet.freeSpace p.1 ∪ fleet.target })
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    vtolValueFun fleet t₀ x₀ = sInf { v | ∃ x u, IsVTOLStateAdmissible fleet t₀ x₀ x u ∧
      v = vtolPathLength fleet x t₀ } := by
  rw [vtolValueFun_apply, Dynamics.nonautonomousCtsValueFun_apply]
  congr 1; ext v; simp only [Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨x', u', hadm', rfl⟩
    let x : ℝ → EuclideanSpace ℝ (Fin n_x) := fun t ↦ x' (t - t₀)
    let u : ℝ → EuclideanSpace ℝ (Fin n_x) := fun t ↦ u' (t - t₀)
    have hx_pt : ∀ s, x (t₀ + s) = x' s := fun s ↦ by dsimp only [x]; rw [add_sub_cancel_left]
    have hu_pt : ∀ s, u (t₀ + s) = u' s := fun s ↦ by dsimp only [u]; rw [add_sub_cancel_left]
    have hadm : IsVTOLStateAdmissible fleet t₀ x₀ x u :=
      (isVTOLStateAdmissible_iff_nonautonomous fleet hsafe t₀ x₀ x u).mpr
        (by simp_rw [hx_pt, hu_pt]; exact hadm')
    have hcost := (isVTOLStateAdmissible_to_nonautonomous hadm).2
    rw [funext hx_pt, funext hu_pt] at hcost; exact ⟨x, u, hadm, hcost⟩
  · rintro ⟨x, u, hadm, rfl⟩
    obtain ⟨hadm', hcost⟩ := isVTOLStateAdmissible_to_nonautonomous hadm
    exact ⟨fun s ↦ x (t₀ + s), fun s ↦ u (t₀ + s), hadm', hcost.symm⟩

/-- **Lower-level value function bridge theorem**: when `{ (t, y) | y ∈ freeSpace t ∪ target }` is
closed, `vtolShortestPathLen fleet i t_i` equals `Dynamics.nonautonomousCtsValueFun`. -/
theorem vtolShortestPathLen_eq_nonautonomousCtsValueFun {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (hsafe : IsClosed { p : ℝ × EuclideanSpace ℝ (Fin n_x) |
      p.2 ∈ fleet.freeSpace p.1 ∪ fleet.target })
    (i : Fin N) (t_i : ℝ) :
    vtolShortestPathLen fleet i t_i =
      Dynamics.nonautonomousCtsValueFun (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin n_x)) w ↦ w)
        (fun t y _ ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) y)
        (vtolControlSet fleet) 0 t_i (fleet.initPos i) :=
  (vtolValueFun_eq_sInf_stateAdmissible fleet hsafe t_i (fleet.initPos i)).symm

/-- Identification `vtolShortestPathLen fleet i t_i = vtolValueFun fleet t_i (fleet.initPos i)`
when `{ (t, y) | y ∈ fleet.freeSpace t ∪ target }` is closed. -/
theorem vtolShortestPathLen_eq_vtolValueFun {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (hsafe : IsClosed { p : ℝ × EuclideanSpace ℝ (Fin n_x) |
      p.2 ∈ fleet.freeSpace p.1 ∪ fleet.target })
    (i : Fin N) (t_i : ℝ) :
    vtolShortestPathLen fleet i t_i = vtolValueFun fleet t_i (fleet.initPos i) :=
  vtolShortestPathLen_eq_nonautonomousCtsValueFun fleet hsafe i t_i

/-- Standing well-posedness assumptions for a `VTOLFleet`: nonempty fleet (`0 < N`), strictly
positive constant velocity (`0 < fleet.velocity`), nonempty scheduling windows (`tMin ≤ tMax`),
domain partitioning on `[0, ∞)`, finite-cost admissible path existence from every `t_i ≥ 0`, and
obstacle/free-space stationarity after `tStar`. -/
def VTOLFleet.IsWellPosed {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) : Prop :=
  0 < N ∧ 0 < fleet.velocity ∧ (∀ i : Fin N, fleet.tMin i ≤ fleet.tMax i) ∧
    (∀ t ≥ 0, fleet.IsPartitionedAt t) ∧
    (∀ (i : Fin N) (t_i : ℝ), 0 ≤ t_i → ∃ x u, IsVTOLPathAdmissible fleet i t_i x u) ∧
    fleet.IsStaticAfterTStar

/-- Definitional unfolding of `VTOLFleet.IsWellPosed`. -/
theorem VTOLFleet.isWellPosed_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) :
    fleet.IsWellPosed =
      (0 < N ∧ 0 < fleet.velocity ∧ (∀ i : Fin N, fleet.tMin i ≤ fleet.tMax i) ∧
        (∀ t ≥ 0, fleet.IsPartitionedAt t) ∧
        (∀ (i : Fin N) (t_i : ℝ), 0 ≤ t_i → ∃ x u, IsVTOLPathAdmissible fleet i t_i x u) ∧
        fleet.IsStaticAfterTStar) := rfl

/-- Equivalence characterization of `VTOLFleet.IsWellPosed`. -/
@[simp, grind =]
lemma VTOLFleet.isWellPosed_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) :
    fleet.IsWellPosed ↔
      0 < N ∧ 0 < fleet.velocity ∧ (∀ i : Fin N, fleet.tMin i ≤ fleet.tMax i) ∧
        (∀ t ≥ 0, fleet.IsPartitionedAt t) ∧
        (∀ (i : Fin N) (t_i : ℝ), 0 ≤ t_i → ∃ x u, IsVTOLPathAdmissible fleet i t_i x u) ∧
        fleet.IsStaticAfterTStar := Iff.rfl

end LowerLevelOCP

/-! ### Upper-level scheduling constraints, Big-M equivalence, and sorted chain -/

section UpperLevelScheduling

/-- Upper-level mixed-integer scheduling feasibility for start times `t : Fin N → ℝ` and binary
precedence variables `w : Fin N → Fin N → ℝ`: window containment `t i ∈ [tMin i, tMax i]`, binary
constraints `w i j ∈ {0, 1}`, and Big-M disjunctive non-overlap for `i < j`. -/
def IsVTOLScheduleFeasible {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : Fin N → ℝ)
    (w : Fin N → Fin N → ℝ) : Prop :=
  (∀ i : Fin N, t i ∈ Icc (fleet.tMin i) (fleet.tMax i)) ∧
    ∀ i j : Fin N, i < j → Optimization.IsBinary (w i j) ∧
      t i + vtolFlightDuration fleet i (t i) - t j ≤ fleet.bigM * (1 - w i j) ∧
      t j + vtolFlightDuration fleet j (t j) - t i ≤ fleet.bigM * w i j

/-- Definitional unfolding of `IsVTOLScheduleFeasible`. -/
theorem isVTOLScheduleFeasible_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : Fin N → ℝ)
    (w : Fin N → Fin N → ℝ) :
    IsVTOLScheduleFeasible fleet t w =
      ((∀ i : Fin N, t i ∈ Icc (fleet.tMin i) (fleet.tMax i)) ∧
        ∀ i j : Fin N, i < j → Optimization.IsBinary (w i j) ∧
          t i + vtolFlightDuration fleet i (t i) - t j ≤ fleet.bigM * (1 - w i j) ∧
          t j + vtolFlightDuration fleet j (t j) - t i ≤ fleet.bigM * w i j) := rfl

/-- Equivalence characterization of `IsVTOLScheduleFeasible`. -/
@[simp, grind =]
lemma isVTOLScheduleFeasible_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : Fin N → ℝ)
    (w : Fin N → Fin N → ℝ) :
    IsVTOLScheduleFeasible fleet t w ↔
      (∀ i : Fin N, t i ∈ Icc (fleet.tMin i) (fleet.tMax i)) ∧
        ∀ i j : Fin N, i < j → Optimization.IsBinary (w i j) ∧
          t i + vtolFlightDuration fleet i (t i) - t j ≤ fleet.bigM * (1 - w i j) ∧
          t j + vtolFlightDuration fleet j (t j) - t i ≤ fleet.bigM * w i j := Iff.rfl

/-- Upper-level scheduling objective `∑ i, (t i + α * D_i(t i))`. -/
noncomputable def vtolScheduleObj {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (t i + fleet.alpha * vtolFlightDuration fleet i (t i))

/-- Definitional unfolding of `vtolScheduleObj`. -/
theorem vtolScheduleObj_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : Fin N → ℝ) :
    vtolScheduleObj fleet t = ∑ i : Fin N, (t i + fleet.alpha * vtolFlightDuration fleet i (t i)) :=
  rfl

/-- Pointwise evaluation of `vtolScheduleObj`. -/
@[simp, grind =]
lemma vtolScheduleObj_apply {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (t : Fin N → ℝ) :
    vtolScheduleObj fleet t = ∑ i : Fin N, (t i + fleet.alpha * vtolFlightDuration fleet i (t i)) :=
  rfl

/-- Soundness of the Big-M scheduling constraints: every feasible `(t, w)` yields mutually disjoint
flight intervals `(w i j = 1 ∧ t i + D_i(t i) ≤ t j) ∨ (w i j = 0 ∧ t j + D_j(t j) ≤ t i)` for
all `i < j`. -/
theorem vtolSchedule_disjoint_flights {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {t : Fin N → ℝ}
    {w : Fin N → Fin N → ℝ} (hfeas : IsVTOLScheduleFeasible fleet t w) :
    ∀ i j : Fin N, i < j →
      (w i j = 1 ∧ t i + vtolFlightDuration fleet i (t i) ≤ t j) ∨
        (w i j = 0 ∧ t j + vtolFlightDuration fleet j (t j) ≤ t i) := by
  intro i j hij; obtain ⟨hbin, h1, h2⟩ := hfeas.2 i j hij
  rcases (Optimization.isBinary_iff (w i j)).mp hbin with hw0 | hw1
  · right; rw [hw0, mul_zero] at h2; exact ⟨hw0, by linarith⟩
  · left; rw [hw1, sub_self, mul_zero] at h1; exact ⟨hw1, by linarith⟩

/-- Completeness of the Big-M scheduling constraints: given start times `t i ∈ [tMin i, tMax i]`
with pairwise disjoint flight intervals and `tMax i + D_i(t i) - tMin j ≤ bigM` (`i ≠ j`), there
exists a binary matrix `w` such that `IsVTOLScheduleFeasible fleet t w`. -/
theorem exists_binary_wij_of_disjoint_flights {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    {t : Fin N → ℝ} (hwin : ∀ i : Fin N, t i ∈ Icc (fleet.tMin i) (fleet.tMax i))
    (hdisj : ∀ i j : Fin N, i < j →
      t i + vtolFlightDuration fleet i (t i) ≤ t j ∨ t j + vtolFlightDuration fleet j (t j) ≤ t i)
    (hM : ∀ i j : Fin N, i ≠ j →
      fleet.tMax i + vtolFlightDuration fleet i (t i) - fleet.tMin j ≤ fleet.bigM) :
    ∃ w : Fin N → Fin N → ℝ, IsVTOLScheduleFeasible fleet t w := by
  classical
  let w : Fin N → Fin N → ℝ := fun i j ↦
    if t i + vtolFlightDuration fleet i (t i) ≤ t j then 1 else 0
  refine ⟨w, hwin, fun i j hij ↦ ⟨by dsimp only [w]; split_ifs <;> simp, ?_, ?_⟩⟩
  · dsimp only [w]; split_ifs with hle
    · rw [sub_self, mul_zero]; linarith
    · rw [sub_zero, mul_one]; linarith [(hwin i).2, (hwin j).1, hM i j hij.ne]
  · dsimp only [w]; split_ifs with hle
    · rw [mul_one]; linarith [(hwin j).2, (hwin i).1, hM j i hij.ne.symm]
    · rw [mul_zero]; linarith [(hdisj i j hij).resolve_left hle]

/-- Sorted execution-chain extraction: if `(t, w)` satisfies `IsVTOLScheduleFeasible fleet t w` and
`0 < D_i(t i)`, there exists a duplicate-free list `L : List (Fin N)` of length `N` covering
`Finset.univ`, ordered by strictly increasing `t` and sequential non-overlap. -/
theorem vtolSchedule_sorted_chain {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {t : Fin N → ℝ}
    {w : Fin N → Fin N → ℝ} (hfeas : IsVTOLScheduleFeasible fleet t w)
    (hdur : ∀ i : Fin N, 0 < vtolFlightDuration fleet i (t i)) :
    ∃ L : List (Fin N), L.Nodup ∧ L.length = N ∧ L.toFinset = Finset.univ ∧
      L.Pairwise (fun a b ↦ t a < t b) ∧
      L.Pairwise (fun a b ↦ t a + vtolFlightDuration fleet a (t a) ≤ t b) ∧
      ∀ (k : ℕ) (hk : k + 1 < L.length),
        t L[k] + vtolFlightDuration fleet L[k] (t L[k]) ≤ t L[k + 1] := by
  let owe : Fin N → ℝ := fun i ↦ t i + vtolFlightDuration fleet i (t i)
  let trans : Fin N → Fin N → ℝ := fun _ _ ↦ 0
  have hpos : ∀ a ∈ (Finset.univ : Finset (Fin N)), ∀ b ∈ (Finset.univ : Finset (Fin N)),
      a ≠ b → 0 < (owe a - t a) + trans a b := fun a _ _ _ _ ↦ by simpa [owe, trans] using hdur a
  have hpair : ∀ a ∈ (Finset.univ : Finset (Fin N)), ∀ b ∈ (Finset.univ : Finset (Fin N)),
      a ≠ b → Scheduling.IsPairwiseTransitionFeasible t owe trans a b := by
    intro a _ b _ hab
    rw [Scheduling.isPairwiseTransitionFeasible_iff, Scheduling.isCompatibleOrder_iff,
      Scheduling.isCompatibleOrder_iff]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (vtolSchedule_disjoint_flights hfeas a b hlt).imp
        (fun ⟨_, h1⟩ ↦ by simpa [owe, trans] using h1)
        (fun ⟨_, h2⟩ ↦ by simpa [owe, trans] using h2)
    · exact ((vtolSchedule_disjoint_flights hfeas b a hgt).imp
        (fun ⟨_, h1⟩ ↦ by simpa [owe, trans] using h1)
        (fun ⟨_, h2⟩ ↦ by simpa [owe, trans] using h2)).symm
  obtain ⟨L, hnodup, htoFinset, hstrict, hcompat, hconsec⟩ :=
    Scheduling.exists_sorted_chain_of_pairwiseTransitionFeasible hpos hpair
  have hlen : L.length = N := by
    rw [← List.toFinset_card_of_nodup hnodup, htoFinset, Finset.card_univ, Fintype.card_fin]
  refine ⟨L, hnodup, hlen, htoFinset, hstrict,
    hcompat.imp fun h ↦ by rw [Scheduling.isCompatibleOrder_iff] at h; simpa [owe, trans] using h,
    fun k hk ↦ ?_⟩
  have hk' := hconsec k hk; rw [Scheduling.isCompatibleOrder_iff] at hk'
  simpa [owe, trans] using hk'

end UpperLevelScheduling

/-! ### Evolutionary and static Eikonal PDEs -/

section EvolutionaryEikonalPDE

private lemma intervalIntegral_const_of_eqOn_uIoo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u : ℝ → E} {a b : ℝ} (hab : a ≤ b) {c : E}
    (h : EqOn u (fun _ ↦ c) (uIoo a b)) :
    IntervalIntegrable u volume a b ∧ ∫ s in a..b, u s = (b - a) • c := by
  have hae : ∀ᵐ s ∂volume.restrict (uIoc a b), u s = c := by
    rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ h (by rwa [uIoo_of_le hab])
  refine ⟨intervalIntegrable_const.congr_uIoo h.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae),
    intervalIntegral.integral_const]

/-- **Evolutionary Eikonal PDE for `vtolValueFun`**: in any positive dimension `0 < n_x`, if the
spacetime free space `{ p | p.1 ∈ fleet.freeSpace p.2 }` contains a neighborhood of `(x₀, t₀)`,
states near `(x₀, t₀)` admit finite-cost admissible paths (`IsVTOLStateAdmissible`), and
`p ↦ vtolValueFun fleet p.2 p.1` has joint `WithLp 2` gradient `WithLp.toLp 2 (gx, vt)` at
`WithLp.toLp 2 (x₀, t₀)`, then `HasGradientAt (vtolValueFun fleet t₀) gx x₀`,
`HasDerivAt (fun t ↦ vtolValueFun fleet t x₀) vt t₀`, and `-vt + ‖gx‖ = 1`. -/
theorem vtol_evolutionaryEikonal_of_hasGradientAt {n_x N P : ℕ} (hnx : 0 < n_x)
    {fleet : VTOLFleet n_x N P} {t₀ : ℝ} {x₀ gx : EuclideanSpace ℝ (Fin n_x)} {vt : ℝ}
    (hfree : { p : WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ) |
      (WithLp.ofLp p).1 ∈ fleet.freeSpace (WithLp.ofLp p).2 } ∈ 𝓝 (WithLp.toLp 2 (x₀, t₀)))
    (hreach : ∀ᶠ p : WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ) in 𝓝 (WithLp.toLp 2 (x₀, t₀)),
      ∃ x u, IsVTOLStateAdmissible fleet (WithLp.ofLp p).2 (WithLp.ofLp p).1 x u)
    (hgrad : HasGradientAt
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ) ↦
        vtolValueFun fleet (WithLp.ofLp p).2 (WithLp.ofLp p).1)
      (WithLp.toLp 2 (gx, vt)) (WithLp.toLp 2 (x₀, t₀))) :
    HasGradientAt (vtolValueFun fleet t₀) gx x₀ ∧
      HasDerivAt (fun t ↦ vtolValueFun fleet t x₀) vt t₀ ∧ -vt + ‖gx‖ = 1 := by
  obtain ⟨hgx, hvt⟩ := Dynamics.hasGradientAt_prodL2_fst_snd hgrad
  refine ⟨hgx, hvt, ?_⟩
  have : NeZero n_x := ⟨hnx.ne'⟩
  let e₀ : EuclideanSpace ℝ (Fin n_x) := EuclideanSpace.basisFun (Fin n_x) ℝ 0
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1 := by
    rw [mem_sphere_zero_iff_norm]; simp [e₀]
  have : Nontrivial (EuclideanSpace ℝ (Fin n_x)) :=
    ⟨⟨0, e₀, fun h ↦ by simpa [e₀] using congrArg norm h⟩⟩
  let F : ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) →
      EuclideanSpace ℝ (Fin n_x) := fun _ _ w ↦ w
  let C : ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → ℝ :=
    fun t y _ ↦ Set.indicator (fleet.freeSpace t) (fun _ ↦ (1 : ℝ)) y
  let p₀ : WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ) := WithLp.toLp 2 (x₀, t₀)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hfree hreach)
  have hx₀ : x₀ ∈ fleet.freeSpace t₀ := (hball (Metric.mem_ball_self hr₀)).1
  have hne_ctrl : (vtolControlSet fleet t₀ x₀).Nonempty := by
    rw [vtolControlSet_of_mem_freeSpace hx₀]; exact ⟨e₀, he₀⟩
  have hnorm_sq : ∀ (v : EuclideanSpace ℝ (Fin n_x)) (s : ℝ),
      ‖WithLp.toLp 2 (v, s)‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 := fun v s ↦ by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]; simp [sq]
  have hy_free : ∀ y, ‖y - p₀‖ < r₀ →
      (WithLp.ofLp y).1 ∈ fleet.freeSpace (WithLp.ofLp y).2 := fun y hy ↦
    (hball (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))).1
  have hctrl_y : ∀ y, ‖y - p₀‖ < r₀ →
      Dynamics.augmentedCtsCtrlSet (vtolControlSet fleet) y = Metric.sphere 0 1 := fun y hy ↦ by
    rw [Dynamics.augmentedCtsCtrlSet_apply, vtolControlSet_of_mem_freeSpace (hy_free y hy)]
  have hcost_y : ∀ y, ‖y - p₀‖ < r₀ → ∀ w, Dynamics.augmentedCtsCost C y w = 1 := fun y hy w ↦ by
    rw [Dynamics.augmentedCtsCost_apply]; exact Set.indicator_of_mem (hy_free y hy) _
  have hp₀_lt : ‖p₀ - p₀‖ < r₀ := by simpa only [sub_self, norm_zero] using hr₀
  have hext : ∀ u₀ ∈ Dynamics.augmentedCtsCtrlSet (vtolControlSet fleet) p₀,
      ∃ (x : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ))
        (u : ℝ → EuclideanSpace ℝ (Fin n_x)) (δ : ℝ), 0 < δ ∧
        Dynamics.IsFiniteAdmissibleCtsCtrl (Dynamics.augmentedCtsField F)
          (Dynamics.augmentedCtsCost C) (Dynamics.augmentedCtsCtrlSet (vtolControlSet fleet))
          0 p₀ x u ∧ (∀ s ∈ Icc 0 δ, u s = u₀) ∧
        ContinuousAt (fun y ↦ Dynamics.augmentedCtsField F y u₀) p₀ ∧
        ContinuousAt (fun y ↦ Dynamics.augmentedCtsCost C y u₀) p₀ := by
    intro u₀ hu₀_aug
    have hu₀_sph : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1 := by
      rwa [hctrl_y p₀ hp₀_lt] at hu₀_aug
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_sph
    set τ : ℝ := r₀ / 4 with hτ_def
    set δ : ℝ := r₀ / 8 with hδ_def
    have hτ_pos : 0 < τ := by positivity
    have hps_lt : ∀ s ∈ Icc 0 τ,
        ‖WithLp.toLp 2 (x₀ + s • u₀, t₀ + s) - p₀‖ < r₀ := fun s hs ↦ by
      have hsub : WithLp.toLp 2 (x₀ + s • u₀, t₀ + s) - p₀ = WithLp.toLp 2 (s • u₀, s) := by
        apply WithLp.ofLp_injective; ext <;> simp [p₀]
      rw [hsub]; have hsq := hnorm_sq (s • u₀) s
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hu₀_norm, mul_one] at hsq
      have hlt_sq : ‖WithLp.toLp 2 (s • u₀, s)‖ ^ 2 < r₀ ^ 2 := by
        nlinarith [hs.1, hs.2, hr₀, hτ_def]
      nlinarith [norm_nonneg (WithLp.toLp 2 (s • u₀, s)), hr₀]
    have hx_seg : ∀ s ∈ Icc 0 τ, x₀ + s • u₀ ∈ fleet.freeSpace (t₀ + s) := fun s hs ↦
      hy_free (WithLp.toLp 2 (x₀ + s • u₀, t₀ + s)) (hps_lt s hs)
    obtain ⟨x_d, u_d, hadm_d⟩ :
        ∃ x_d u_d, IsVTOLStateAdmissible fleet (t₀ + τ) (x₀ + τ • u₀) x_d u_d :=
      (hball (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hps_lt τ ⟨hτ_pos.le, le_rfl⟩))).2
    let x_cat : ℝ → EuclideanSpace ℝ (Fin n_x) :=
      fun t ↦ if t ≤ t₀ + τ then x₀ + (t - t₀) • u₀ else x_d t
    let u_cat : ℝ → EuclideanSpace ℝ (Fin n_x) := fun t ↦ if t < t₀ + τ then u₀ else u_d t
    have hadm_cat : IsVTOLStateAdmissible fleet t₀ x₀ x_cat u_cat := by
      refine ⟨by dsimp only [x_cat]; rw [ite_eq_left (by linarith : t₀ ≤ t₀ + τ), sub_self,
        zero_smul, add_zero], ?_, ?_, ?_, ?_, ?_⟩
      · have hIci : Ici t₀ = Icc t₀ (t₀ + τ) ∪ Ici (t₀ + τ) := by
          ext t; simp only [mem_Ici, mem_union, mem_Icc]
          exact ⟨fun ht ↦ (le_total t (t₀ + τ)).imp (fun h ↦ ⟨ht, h⟩) id,
            fun h ↦ h.elim And.left fun h2 ↦ by linarith⟩
        rw [hIci]; refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
        · exact (continuous_const.add ((continuous_id.sub continuous_const).smul
            continuous_const)).continuousOn.congr fun t ht ↦ by
            dsimp only [x_cat]; exact ite_eq_left ht.2
        · exact hadm_d.2.1.congr fun t ht ↦ by
            dsimp only [x_cat]; split_ifs with h
            · rw [le_antisymm h ht, add_sub_cancel_left, hadm_d.1]
            · rfl
      · intro t ht; by_cases hle : t ≤ t₀ + τ
        · dsimp only [x_cat]; rw [ite_eq_left hle]
          have hmem := hx_seg (t - t₀) ⟨sub_nonneg.mpr ht, by linarith⟩
          rw [add_sub_cancel] at hmem; exact Or.inl hmem
        · dsimp only [x_cat]; rw [ite_eq_right hle]; exact hadm_d.2.2.1 t (by linarith)
      · rw [ae_restrict_iff' measurableSet_Ici]
        have hae_d := (ae_restrict_iff' measurableSet_Ici).mp hadm_d.2.2.2.1
        have hne_τ : ∀ᵐ t ∂volume, t ≠ t₀ + τ := ae_iff.mpr (by simp [measure_singleton])
        filter_upwards [hae_d, hne_τ] with t ht_d ht_ne ht₀
        by_cases hlt : t < t₀ + τ
        · have hmem := hx_seg (t - t₀) ⟨sub_nonneg.mpr ht₀, by linarith⟩
          rw [add_sub_cancel] at hmem; dsimp only [u_cat, x_cat]
          rw [ite_eq_left hlt, ite_eq_left hlt.le, vtolControlSet_of_mem_freeSpace hmem]
          exact hu₀_sph
        · have hgt : t₀ + τ < t := lt_of_le_of_ne (not_lt.mp hlt) ht_ne.symm
          dsimp only [u_cat, x_cat]; rw [ite_eq_right hlt, ite_eq_right (not_le.mpr hgt)]
          exact ht_d hgt.le
      · intro t ht; by_cases hle : t ≤ t₀ + τ
        · obtain ⟨hi, hint⟩ := intervalIntegral_const_of_eqOn_uIoo (u := u_cat) ht (c := u₀)
            fun s hs ↦ by
              rw [uIoo_of_le ht] at hs; dsimp only [u_cat]; exact ite_eq_left (hs.2.trans_le hle)
          refine ⟨hi, ?_⟩; dsimp only [x_cat]; rw [ite_eq_left hle, hint]
        · have hgt : t₀ + τ < t := not_le.mp hle
          have hm : t₀ ≤ t₀ + τ := by linarith
          obtain ⟨hi1, hint1⟩ := intervalIntegral_const_of_eqOn_uIoo (u := u_cat) hm (c := u₀)
            fun s hs ↦ by rw [uIoo_of_le hm] at hs; dsimp only [u_cat]; exact ite_eq_left hs.2
          have hEq2 : EqOn u_cat u_d (uIoo (t₀ + τ) t) := fun s hs ↦ by
            rw [uIoo_of_le hgt.le] at hs; dsimp only [u_cat]
            exact ite_eq_right (not_lt.mpr hs.1.le)
          obtain ⟨hi_d, hint_d⟩ := hadm_d.2.2.2.2.1 t hgt.le
          have hi2 : IntervalIntegrable u_cat volume (t₀ + τ) t := hi_d.congr_uIoo hEq2.symm
          have hae2 : ∀ᵐ s ∂volume.restrict (uIoc (t₀ + τ) t), u_cat s = u_d s := by
            rw [uIoc_of_le hgt.le, ← restrict_Ioo_eq_restrict_Ioc]
            exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
              hEq2 (by rwa [uIoo_of_le hgt.le])
          refine ⟨hi1.trans hi2, ?_⟩; dsimp only [x_cat]
          rw [ite_eq_right hle, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            hint1, add_sub_cancel_left,
            intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae2), ← add_assoc, ← hint_d]
      · rw [← Ioc_union_Ioi_eq_Ioi (by linarith : t₀ ≤ t₀ + τ)]
        refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
          (fun t ht ↦ ?_) measurableSet_Ioc).union
          (hadm_d.2.2.2.2.2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi)
        · have hmem := hx_seg (t - t₀) ⟨sub_nonneg.mpr ht.1.le, by linarith [ht.2]⟩
          rw [add_sub_cancel] at hmem
          dsimp only [x_cat]; rw [ite_eq_left ht.2, Set.indicator_of_mem hmem]
        · dsimp only [x_cat]; rw [ite_eq_right (not_le.mpr ht.out)]
    obtain ⟨⟨hx0_s, hxc_s, huae_s, hxint_s, hcost_s⟩, _⟩ :=
      isVTOLStateAdmissible_to_nonautonomous hadm_cat
    refine ⟨fun s ↦ WithLp.toLp 2 (x_cat (t₀ + s), t₀ + s), fun s ↦ u_cat (t₀ + s), δ,
      by positivity,
      ⟨(Dynamics.augmentedCtsTraj_iff F (vtolControlSet fleet) x₀ t₀
        (fun s ↦ x_cat (t₀ + s)) (fun s ↦ u_cat (t₀ + s))).mpr ⟨hx0_s, hxc_s, huae_s, hxint_s⟩,
        by simpa only [Dynamics.augmentedCtsCost_apply] using hcost_s⟩,
      fun s hs ↦ ?_, continuousAt_const, ?_⟩
    · dsimp only [u_cat]; exact ite_eq_left (by linarith [hs.2, hr₀, hτ_def, hδ_def])
    · refine (continuousAt_const : ContinuousAt (fun _ ↦ (1 : ℝ)) p₀).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds p₀ hr₀] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy; exact hcost_y y hy u₀
  have hb : BddBelow { v | ∃ x u, Dynamics.IsFiniteAdmissibleCtsCtrl
      (Dynamics.augmentedCtsField F) (Dynamics.augmentedCtsCost C)
      (Dynamics.augmentedCtsCtrlSet (vtolControlSet fleet)) 0 p₀ x u ∧
      v = Dynamics.ctsCost (Dynamics.augmentedCtsCost C) 0 x u } := by
    refine ⟨0, ?_⟩; rintro _ ⟨_, _, _, rfl⟩; rw [Dynamics.ctsCost_apply]
    refine setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ mul_nonneg (Real.exp_pos _).le ?_
    rw [Dynamics.augmentedCtsCost_apply]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hF_bd : ∃ r₁ > 0, ∃ M_F : ℝ, ∀ y, ‖y - p₀‖ < r₁ →
      ∀ w ∈ Dynamics.augmentedCtsCtrlSet (vtolControlSet fleet) y,
        ‖Dynamics.augmentedCtsField F y w‖ ≤ M_F := by
    refine ⟨r₀, hr₀, 2, fun y hy w hw ↦ ?_⟩
    rw [hctrl_y y hy, mem_sphere_zero_iff_norm] at hw; rw [Dynamics.augmentedCtsField_apply]
    have hsq := hnorm_sq w 1; rw [hw] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (w, (1 : ℝ)))]
  have hC_bd : ∃ M_C : ℝ, ∀ w ∈ Dynamics.augmentedCtsCtrlSet (vtolControlSet fleet) p₀,
      |Dynamics.augmentedCtsCost C p₀ w| ≤ M_C :=
    ⟨1, fun w _ ↦ by rw [hcost_y p₀ hp₀_lt w, abs_one]⟩
  have hFC_cont : ∀ η > 0, ∃ r > 0, ∀ y, ‖y - p₀‖ < r →
      ∀ w ∈ Dynamics.augmentedCtsCtrlSet (vtolControlSet fleet) y,
        ∃ w₀ ∈ Dynamics.augmentedCtsCtrlSet (vtolControlSet fleet) p₀,
          ‖Dynamics.augmentedCtsField F y w - Dynamics.augmentedCtsField F p₀ w₀‖ ≤ η ∧
          |Dynamics.augmentedCtsCost C y w - Dynamics.augmentedCtsCost C p₀ w₀| ≤ η :=
    fun η hη ↦ ⟨r₀, hr₀, fun y hy w hw ↦ ⟨w, by rwa [hctrl_y p₀ hp₀_lt, ← hctrl_y y hy],
      by dsimp only [F]; rw [Dynamics.augmentedCtsField_apply, Dynamics.augmentedCtsField_apply,
        sub_self, norm_zero]; exact hη.le,
      by rw [hcost_y y hy w, hcost_y p₀ hp₀_lt w, sub_self, abs_zero]; exact hη.le⟩⟩
  have hbdd : BddAbove { r : ℝ | ∃ u ∈ vtolControlSet fleet t₀ x₀,
      r = -⟪gx, F t₀ x₀ u⟫_ℝ - C t₀ x₀ u } := by
    refine ⟨‖gx‖ - 1, fun _ ⟨u, hu, hr⟩ ↦ hr ▸ ?_⟩
    rw [vtolControlSet_of_mem_freeSpace hx₀, mem_sphere_zero_iff_norm] at hu
    dsimp only [F, C]; rw [Set.indicator_of_mem hx₀]
    have hin : -⟪gx, u⟫_ℝ ≤ ‖gx‖ := by
      simpa only [hu, mul_one] using (neg_le_abs _).trans (abs_real_inner_le_norm gx u)
    linarith
  have hV_eq : Dynamics.ctsValueFun (Dynamics.augmentedCtsField F) (Dynamics.augmentedCtsCost C)
        (Dynamics.augmentedCtsCtrlSet (vtolControlSet fleet)) 0 =
      fun p : WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ) ↦
        vtolValueFun fleet (WithLp.ofLp p).2 (WithLp.ofLp p).1 := by
    ext p; have hp : p = WithLp.toLp 2 ((WithLp.ofLp p).1, (WithLp.ofLp p).2) := rfl
    conv_lhs => rw [hp]
    rw [Dynamics.augmentedCtsValueFun_eq, vtolValueFun_apply]
  have hev := Dynamics.evolutionaryHJB_of_nonautonomousValue hne_ctrl hext hb hF_bd hC_bd
    hFC_cont hbdd (hV_eq.symm ▸ hgrad)
  dsimp only [F, C] at hev
  rw [vtolControlSet_of_mem_freeSpace hx₀, Set.indicator_of_mem hx₀, zero_mul] at hev
  exact Dynamics.evolutionaryEikonal_of_hasGradientAt gx vt hev

/-- **Static Eikonal specialization** when `vtolValueFun fleet` is locally independent of `t` near
`t₀`: under the hypotheses of `vtol_evolutionaryEikonal_of_hasGradientAt` together with
`∀ᶠ t in 𝓝 t₀, vtolValueFun fleet t x₀ = vtolValueFun fleet t₀ x₀`, the time derivative vanishes
(`vt = 0`) and the spatial gradient satisfies `HasGradientAt (vtolValueFun fleet t₀) gx x₀` with
`‖gx‖ = 1`. -/
theorem vtol_staticEikonal_of_timeIndep {n_x N P : ℕ} (hnx : 0 < n_x)
    {fleet : VTOLFleet n_x N P} {t₀ : ℝ} {x₀ gx : EuclideanSpace ℝ (Fin n_x)} {vt : ℝ}
    (hfree : { p : WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ) |
      (WithLp.ofLp p).1 ∈ fleet.freeSpace (WithLp.ofLp p).2 } ∈ 𝓝 (WithLp.toLp 2 (x₀, t₀)))
    (hreach : ∀ᶠ p : WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ) in 𝓝 (WithLp.toLp 2 (x₀, t₀)),
      ∃ x u, IsVTOLStateAdmissible fleet (WithLp.ofLp p).2 (WithLp.ofLp p).1 x u)
    (hgrad : HasGradientAt
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ) ↦
        vtolValueFun fleet (WithLp.ofLp p).2 (WithLp.ofLp p).1)
      (WithLp.toLp 2 (gx, vt)) (WithLp.toLp 2 (x₀, t₀)))
    (ht_indep : ∀ᶠ t in 𝓝 t₀, vtolValueFun fleet t x₀ = vtolValueFun fleet t₀ x₀) :
    HasGradientAt (vtolValueFun fleet t₀) gx x₀ ∧ vt = 0 ∧ ‖gx‖ = 1 := by
  obtain ⟨hgx, hvt_deriv, heik⟩ :=
    vtol_evolutionaryEikonal_of_hasGradientAt hnx hfree hreach hgrad
  have hvt0 : vt = 0 := hvt_deriv.unique
    ((hasDerivAt_const t₀ (vtolValueFun fleet t₀ x₀)).congr_of_eventuallyEq ht_indep)
  exact ⟨hgx, hvt0, Dynamics.staticEikonal_of_timeIndep heik hvt0⟩

end EvolutionaryEikonalPDE

/-! ### Non-vacuity 2D two-VTOL one-obstacle witness -/

section Witness

private noncomputable def witnessObsCenter (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-3 - min (max t 0) 10, -3]

private noncomputable def witnessFleet : VTOLFleet 2 2 1 where
  target := Metric.closedBall 0 1
  obstacle _ t := Metric.ball (witnessObsCenter t) (1 / 2)
  freeSpace t :=
    Metric.closedBall 0 20 \ (Metric.closedBall 0 1 ∪ Metric.ball (witnessObsCenter t) (1 / 2))
  ambient _ := Metric.closedBall 0 20
  initPos := ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![0, 3]]
  velocity := 2
  tMin := fun _ ↦ 0
  tMax := fun _ ↦ 8
  alpha := 1
  bigM := 10
  tStar := 10

private lemma witnessObsCenter_mem_closedBall (t : ℝ) :
    Metric.ball (witnessObsCenter t) (1 / 2) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 20 := by
  intro y hy
  have hclamp : 0 ≤ min (max t 0) 10 ∧ min (max t 0) 10 ≤ 10 :=
    ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
  have hnorm_c : ‖witnessObsCenter t‖ ≤ 15 := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [Fin.sum_univ_two, witnessObsCenter, Real.norm_eq_abs, sq_abs]
    change ![-3 - min (max t 0) 10, -3] 0 ^ 2 + ![-3 - min (max t 0) 10, -3] 1 ^ 2 ≤ 15 ^ 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hclamp.1, hclamp.2]
  rw [Metric.mem_ball, dist_eq_norm] at hy; rw [Metric.mem_closedBall, dist_zero_right]
  have htri : ‖y‖ ≤ ‖y - witnessObsCenter t‖ + ‖witnessObsCenter t‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y - witnessObsCenter t) (witnessObsCenter t)
  linarith

private lemma witnessObs_snd_lt {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ Metric.ball (witnessObsCenter t) (1 / 2)) : y 1 < -(5 / 2 : ℝ) := by
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hcoord : |y 1 - (-3 : ℝ)| ≤ ‖y - witnessObsCenter t‖ := by
    simpa [witnessObsCenter] using PiLp.norm_apply_le (y - witnessObsCenter t) 1
  linarith [(abs_lt.mp (hcoord.trans_lt hy)).2]

private lemma witnessFleet_disjoint_target_obs (t : ℝ) :
    Disjoint witnessFleet.target (Metric.ball (witnessObsCenter t) (1 / 2)) := by
  rw [Set.disjoint_left]; intro y hyT hyO
  have h1 : ‖y‖ ≤ 1 := by simpa [witnessFleet] using hyT
  linarith [(abs_le.mp ((PiLp.norm_apply_le y 1).trans h1)).1, witnessObs_snd_lt hyO]

private lemma witnessFleet_isPartitionedAt (t : ℝ) : witnessFleet.IsPartitionedAt t := by
  rw [VTOLFleet.isPartitionedAt_iff, VTOLFleet.obstaclesUnion_apply]
  have hobs_eq :
      (⋃ p : Fin 1, witnessFleet.obstacle p t) = Metric.ball (witnessObsCenter t) (1 / 2) := by
    ext y; simp [witnessFleet]
  rw [hobs_eq]
  refine ⟨?_, witnessFleet_disjoint_target_obs t,
    Set.disjoint_left.mpr fun _ hyT hyS ↦ hyS.2 (Or.inl hyT),
    Set.disjoint_left.mpr fun _ hyO hyS ↦ hyS.2 (Or.inr hyO)⟩
  ext y; change y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 20 ↔ _
  refine ⟨fun hy ↦ ?_, ?_⟩
  · by_cases hyTO : y ∈ witnessFleet.target ∪ Metric.ball (witnessObsCenter t) (1 / 2)
    · exact Or.inl hyTO
    · exact Or.inr ⟨hy, hyTO⟩
  · rintro ((hyT | hyO) | ⟨hy, _⟩)
    · exact (Metric.mem_closedBall.mp hyT).trans (by norm_num)
    · exact witnessObsCenter_mem_closedBall t hyO
    · exact hy

private lemma witnessFleet_isClosed_safe :
    IsClosed { p : ℝ × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ witnessFleet.freeSpace p.1 ∪ witnessFleet.target } := by
  have heq : { p : ℝ × EuclideanSpace ℝ (Fin 2) |
        p.2 ∈ witnessFleet.freeSpace p.1 ∪ witnessFleet.target } =
      { p : ℝ × EuclideanSpace ℝ (Fin 2) | p.2 ∈ Metric.closedBall 0 20 } ∩
        { p : ℝ × EuclideanSpace ℝ (Fin 2) |
          p.2 ∈ Metric.ball (witnessObsCenter p.1) (1 / 2) }ᶜ := by
    ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_union, witnessFleet,
      Set.mem_sdiff]
    refine ⟨?_, fun ⟨h20, hnot⟩ ↦ ?_⟩
    · rintro (⟨h20, hnot⟩ | h1)
      · exact ⟨h20, fun hball ↦ hnot (Or.inr hball)⟩
      · exact ⟨(Metric.mem_closedBall.mp h1).trans (by norm_num),
          Set.disjoint_left.mp (witnessFleet_disjoint_target_obs p.1) h1⟩
    · by_cases h1 : p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      · exact Or.inr h1
      · exact Or.inl ⟨h20, fun hmem ↦ hmem.elim h1 hnot⟩
  rw [heq]
  have hc_obs : Continuous witnessObsCenter := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    fin_cases k
    · exact continuous_const.sub ((continuous_id.max continuous_const).min continuous_const)
    · exact continuous_const
  exact (Metric.isClosed_closedBall.preimage continuous_snd).inter
    ((isOpen_Iio.preimage (continuous_snd.dist (hc_obs.comp continuous_fst))).isClosed_compl)

private noncomputable def witnessRadialPath (x₀ : EuclideanSpace ℝ (Fin 2)) (t_i t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := (max (1 : ℝ) (3 - (t - t_i)) / 3) • x₀

private noncomputable def witnessRadialCtrl (x₀ : EuclideanSpace ℝ (Fin 2)) (t_i t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := if t - t_i < 2 then (-(1 / 3 : ℝ)) • x₀ else 0

private lemma witnessInitPos_norm (i : Fin 2) : ‖witnessFleet.initPos i‖ = 3 := by
  have hsq : ∀ j : Fin 2, ‖witnessFleet.initPos j‖ = √9 := fun j ↦ by
    fin_cases j <;>
    · simp only [witnessFleet, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      norm_num
  rw [hsq i, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma witnessRadialPath_admissible (i : Fin 2) (t_i : ℝ) :
    IsVTOLPathAdmissible witnessFleet i t_i
      (witnessRadialPath (witnessFleet.initPos i) t_i)
      (witnessRadialCtrl (witnessFleet.initPos i) t_i) ∧
    vtolPathLength witnessFleet (witnessRadialPath (witnessFleet.initPos i) t_i) t_i = 2 := by
  let x₀ := witnessFleet.initPos i
  let x := witnessRadialPath x₀ t_i
  let u := witnessRadialCtrl x₀ t_i
  have hx₀_norm : ‖x₀‖ = 3 := witnessInitPos_norm i
  have hx₀_nn : ∀ k : Fin 2, 0 ≤ x₀ k := by
    fin_cases i <;> intro k <;> fin_cases k <;> simp [x₀, witnessFleet]
  have hx_nonneg_coord : ∀ t (k : Fin 2), 0 ≤ x t k := fun t k ↦ by
    simp only [x, witnessRadialPath, PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg (le_trans zero_le_one (le_max_left _ _)) (by norm_num))
      (hx₀_nn k)
  have hx_norm : ∀ t, ‖x t‖ = max (1 : ℝ) (3 - (t - t_i)) := fun t ↦ by
    dsimp only [x, witnessRadialPath]
    have hpos : 0 ≤ max (1 : ℝ) (3 - (t - t_i)) / 3 :=
      div_nonneg (le_trans zero_le_one (le_max_left _ _)) (by norm_num)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, hx₀_norm]; ring
  have hx_free : ∀ t, t_i ≤ t → t - t_i < 2 → x t ∈ witnessFleet.freeSpace t := fun t ht hlt ↦ by
    have hn : ‖x t‖ = 3 - (t - t_i) := by rw [hx_norm, max_eq_right (by linarith)]
    refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, hn]; linarith, ?_⟩
    rintro (hyT | hyO)
    · rw [Metric.mem_closedBall, dist_zero_right, hn] at hyT; linarith
    · exact (not_lt_of_ge (hx_nonneg_coord t 1)) (lt_trans (witnessObs_snd_lt hyO) (by norm_num))
  have hx_target : ∀ t, 2 ≤ t - t_i → x t ∈ witnessFleet.target := fun t hge ↦ by
    rw [witnessFleet, Metric.mem_closedBall, dist_zero_right, hx_norm, max_eq_left (by linarith)]
  let v₀ : EuclideanSpace ℝ (Fin 2) := (-(1 / 3 : ℝ)) • x₀
  have hv₀_sphere : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, hx₀_norm]; norm_num
  have hCostEqOn : EqOn
      (fun t ↦ Set.indicator (witnessFleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t))
      (Set.indicator (Ioo t_i (t_i + 2)) (fun _ ↦ (1 : ℝ))) (Ioi t_i) := fun t ht ↦ by
    dsimp only; rcases lt_or_ge t (t_i + 2) with hlt | hge
    · rw [Set.indicator_of_mem (hx_free t ht.le (by linarith)),
        Set.indicator_of_mem (⟨ht, hlt⟩ : t ∈ Ioo t_i (t_i + 2))]
    · rw [Set.indicator_of_notMem ((witnessFleet_isPartitionedAt t).not_mem_freeSpace_of_mem_target
          (hx_target t (by linarith))),
        Set.indicator_of_notMem (fun hmem : t ∈ Ioo t_i (t_i + 2) ↦ not_lt_of_ge hge hmem.2)]
  have hadm : IsVTOLPathAdmissible witnessFleet i t_i x u := by
    refine ⟨by dsimp only [x, witnessRadialPath]; simp [x₀],
      (((continuous_const.max (continuous_const.sub
        (continuous_id.sub continuous_const))).div_const 3).smul continuous_const).continuousOn,
      fun t ht ↦ if hlt : t - t_i < 2 then Or.inl (hx_free t ht hlt)
        else Or.inr (hx_target t (not_lt.mp hlt)), ?_, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      by_cases hlt : t - t_i < 2
      · rw [vtolControlSet_of_mem_freeSpace (hx_free t ht hlt)]
        dsimp only [u, witnessRadialCtrl]; rw [ite_eq_left hlt]; exact hv₀_sphere
      · rw [vtolControlSet_of_mem_target_of_partitioned (witnessFleet_isPartitionedAt t)
          (hx_target t (not_lt.mp hlt)), mem_singleton_iff]
        dsimp only [u, witnessRadialCtrl]; rw [ite_eq_right hlt]
    · intro t ht
      rcases le_or_gt t (t_i + 2) with hle | hgt
      · obtain ⟨hi, hint⟩ := intervalIntegral_const_of_eqOn_uIoo (u := u) ht (c := v₀) fun s hs ↦ by
          rw [uIoo_of_le ht] at hs; dsimp only [u, witnessRadialCtrl]
          exact ite_eq_left (by linarith [hs.2])
        refine ⟨hi, ?_⟩
        rw [hint]; dsimp only [x, witnessRadialPath, v₀, x₀]; rw [max_eq_right (by linarith)]
        ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · have hm : t_i ≤ t_i + 2 := by linarith
        obtain ⟨hi1, hint1⟩ := intervalIntegral_const_of_eqOn_uIoo (u := u) hm (c := v₀)
          fun s hs ↦ by
            rw [uIoo_of_le hm] at hs; dsimp only [u, witnessRadialCtrl]
            exact ite_eq_left (by linarith [hs.2])
        obtain ⟨hi2, hint2⟩ := intervalIntegral_const_of_eqOn_uIoo (u := u) hgt.le
          (c := (0 : EuclideanSpace ℝ (Fin 2))) fun s hs ↦ by
            rw [uIoo_of_le hgt.le] at hs; dsimp only [u, witnessRadialCtrl]
            exact ite_eq_right (by linarith [hs.1])
        refine ⟨hi1.trans hi2, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2, smul_zero,
          add_zero]
        dsimp only [x, witnessRadialPath, v₀, x₀]; rw [max_eq_left (by linarith)]
        ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · have hint_ind : IntegrableOn (Set.indicator (Ioo t_i (t_i + 2)) (fun _ ↦ (1 : ℝ)))
          (Ioi t_i) volume := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
        exact integrableOn_const (C := (1 : ℝ)) (hs := by
          rw [Measure.restrict_apply measurableSet_Ioo,
            inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
          exact measure_Ioo_lt_top.ne)
      exact hint_ind.congr_fun hCostEqOn.symm measurableSet_Ioi
  refine ⟨hadm, ?_⟩
  rw [vtolPathLength_apply, setIntegral_congr_fun measurableSet_Ioi hCostEqOn,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith)]
  ring

private lemma witnessFleet_shortestPathLen_eq (i : Fin 2) (t_i : ℝ) :
    vtolShortestPathLen witnessFleet i t_i = 2 := by
  obtain ⟨hadm₀, hlen₀⟩ := witnessRadialPath_admissible i t_i
  refine le_antisymm ((vtolShortestPathLen_le hadm₀).trans_eq hlen₀) ?_
  refine le_vtolShortestPathLen ⟨_, _, hadm₀⟩ fun x u hadm ↦ ?_
  have hfree : ∀ t ∈ Ioo t_i (t_i + 2), x t ∈ witnessFleet.freeSpace t := fun t ht ↦ by
    have hae_bd : ∀ᵐ s ∂volume, s ∈ uIoc t_i t → ‖u s‖ ≤ (1 : ℝ) := by
      have hsub : uIoc t_i t ⊆ Ici t_i := by rw [uIoc_of_le ht.1.le]; exact fun _ hs ↦ hs.1.le
      rw [← ae_restrict_iff' measurableSet_uIoc]
      exact (ae_restrict_of_ae_restrict_of_subset hsub hadm.2.2.2.1).mono
        fun _ hs ↦ (mem_vtolControlSet_imp hs).2
    have hnorm_diff : ‖x t - witnessFleet.initPos i‖ < 2 := by
      rw [(hadm.2.2.2.2.1 t ht.1.le).2, add_sub_cancel_left]
      calc ‖∫ s in t_i..t, u s‖ ≤ 1 * |t - t_i| :=
            intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_bd
        _ = t - t_i := by rw [one_mul, abs_of_pos (sub_pos.mpr ht.1)]
        _ < 2 := by linarith [ht.2]
    have htri : ‖witnessFleet.initPos i‖ ≤ ‖witnessFleet.initPos i - x t‖ + ‖x t‖ := by
      simpa [sub_add_cancel] using norm_add_le (witnessFleet.initPos i - x t) (x t)
    rw [witnessInitPos_norm i, norm_sub_rev] at htri
    exact (hadm.2.2.1 t ht.1.le).resolve_right fun hT ↦ by
      have hle : ‖x t‖ ≤ 1 := by simpa [witnessFleet] using hT
      linarith
  have h1_eq : (2 : ℝ) = ∫ t in Ioo t_i (t_i + 2),
      Set.indicator (witnessFleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t) := by
    have hcon : EqOn (fun _ ↦ (1 : ℝ))
        (fun t ↦ Set.indicator (witnessFleet.freeSpace t) (fun _ ↦ (1 : ℝ)) (x t))
        (Ioo t_i (t_i + 2)) := fun t ht ↦
      (Set.indicator_of_mem (hfree t ht) (fun _ ↦ (1 : ℝ))).symm
    rw [← setIntegral_congr_fun measurableSet_Ioo hcon, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith)]; ring
  rw [vtolPathLength_apply, h1_eq]
  exact setIntegral_mono_set hadm.2.2.2.2.2
    (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    Ioo_subset_Ioi_self.eventuallySubset

/-- **Non-vacuity 2D two-VTOL, one-obstacle witness**: constructs a concrete `VTOLFleet 2 2 1`
with `target = Metric.closedBall 0 1`, `velocity = 2`, `tStar = 10`, distinct initial positions
`(3, 0)` and `(0, 3)`, and one moving obstacle whose position strictly changes before stopping at
`tStar`, proving `IsWellPosed`, spacetime-closed safe region, exact path lengths `d_i(t_i) = 2`
and flight durations `D_i(t_i) = 1`, and an explicit feasible schedule `(t, w)` with
`vtolScheduleObj fleet t = 3`. -/
theorem twoVTOL_oneObstacle_wellPosed :
    ∃ (fleet : VTOLFleet 2 2 1) (t : Fin 2 → ℝ) (w : Fin 2 → Fin 2 → ℝ),
      fleet.target = Metric.closedBall 0 1 ∧ fleet.velocity = 2 ∧ fleet.tStar = 10 ∧
      fleet.initPos 0 = WithLp.toLp 2 ![3, 0] ∧ fleet.initPos 1 = WithLp.toLp 2 ![0, 3] ∧
      fleet.initPos 0 ≠ fleet.initPos 1 ∧ fleet.obstacle 0 0 ≠ fleet.obstacle 0 10 ∧
      fleet.IsWellPosed ∧
      IsClosed { p : ℝ × EuclideanSpace ℝ (Fin 2) |
        p.2 ∈ fleet.freeSpace p.1 ∪ fleet.target } ∧
      (∀ (i : Fin 2) (t_i : ℝ), 0 ≤ t_i →
        vtolShortestPathLen fleet i t_i = 2 ∧ vtolFlightDuration fleet i t_i = 1) ∧
      IsVTOLScheduleFeasible fleet t w ∧ vtolScheduleObj fleet t = 3 := by
  let t : Fin 2 → ℝ := ![0, 1]
  let w : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i < j then 1 else 0
  have hobs_ne : witnessFleet.obstacle 0 0 ≠ witnessFleet.obstacle 0 10 := fun heq ↦ by
    have hmem0 : witnessObsCenter 0 ∈ witnessFleet.obstacle 0 10 := heq ▸ by simp [witnessFleet]
    have hdist : dist (witnessObsCenter 0) (witnessObsCenter 10) < 1 / 2 := by
      simpa [witnessFleet] using hmem0
    have hcoord : |witnessObsCenter 0 0 - witnessObsCenter 10 0| ≤
        dist (witnessObsCenter 0) (witnessObsCenter 10) := by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (witnessObsCenter 0 - witnessObsCenter 10) 0
    linarith [show |witnessObsCenter 0 0 - witnessObsCenter 10 0| = 10 by simp [witnessObsCenter]]
  have hinit_ne : witnessFleet.initPos 0 ≠ witnessFleet.initPos 1 := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp [witnessFleet] at h0
  have hstatic : witnessFleet.IsStaticAfterTStar := by
    rw [VTOLFleet.isStaticAfterTStar_iff]
    have hc_eq : ∀ τ, 10 ≤ τ → witnessObsCenter τ = witnessObsCenter 10 := fun τ hτ ↦ by
      simp only [witnessObsCenter, min_eq_right (le_max_of_le_left hτ),
        min_eq_right (le_max_of_le_left (le_rfl : (10 : ℝ) ≤ 10))]
    exact ⟨fun _ τ hτ ↦ by simp only [witnessFleet, hc_eq τ hτ],
      fun τ hτ ↦ by simp only [witnessFleet, hc_eq τ hτ]⟩
  have hwp : witnessFleet.IsWellPosed := (VTOLFleet.isWellPosed_iff _).mpr
    ⟨by norm_num, by simp [witnessFleet], fun _ ↦ by simp [witnessFleet],
      fun τ _ ↦ witnessFleet_isPartitionedAt τ,
      fun i t_i _ ↦ ⟨_, _, (witnessRadialPath_admissible i t_i).1⟩, hstatic⟩
  have hdur : ∀ (i : Fin 2) (t_i : ℝ), 0 ≤ t_i →
      vtolShortestPathLen witnessFleet i t_i = 2 ∧ vtolFlightDuration witnessFleet i t_i = 1 :=
    fun i t_i _ ↦ ⟨witnessFleet_shortestPathLen_eq i t_i, by
      rw [vtolFlightDuration_apply, witnessFleet_shortestPathLen_eq i t_i,
        show witnessFleet.velocity = 2 from rfl]; norm_num⟩
  have hfeas : IsVTOLScheduleFeasible witnessFleet t w := by
    rw [isVTOLScheduleFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [t, witnessFleet], fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · have hw01 : w 0 1 = 1 := ite_eq_left (by decide : (0 : Fin 2) < 1)
      change Optimization.IsBinary (w 0 1) ∧
        t 0 + vtolFlightDuration witnessFleet 0 (t 0) - t 1 ≤ witnessFleet.bigM * (1 - w 0 1) ∧
        t 1 + vtolFlightDuration witnessFleet 1 (t 1) - t 0 ≤ witnessFleet.bigM * w 0 1
      rw [hw01, (hdur 0 (t 0) (by simp [t])).2, (hdur 1 (t 1) (by simp [t])).2,
        show witnessFleet.bigM = 10 from rfl]
      exact ⟨Optimization.isBinary_one, by simp [t], by simp [t]; norm_num⟩
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have hobj : vtolScheduleObj witnessFleet t = 3 := by
    rw [vtolScheduleObj_apply, Fin.sum_univ_two, (hdur 0 (t 0) (by simp [t])).2,
      (hdur 1 (t 1) (by simp [t])).2, show witnessFleet.alpha = 1 from rfl]; simp [t]; norm_num
  exact ⟨witnessFleet, t, w, rfl, rfl, rfl, rfl, rfl, hinit_ne, hobs_ne, hwp,
    witnessFleet_isClosed_safe, hdur, hfeas, hobj⟩

end Witness

end Papers.arxiv_2303_03351
