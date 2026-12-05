module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nonthaphat Wongwattanakij, Nattawut
   Phetmak, Chaiporn Jaikaeo, Jittat Fakcharoenphol, "An Improved PTAS for Covering Targets with
   Mobile Sensors", arXiv:2305.03946, https://arxiv.org/abs/2305.03946. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the $k$-Sink Minimum Movement Target Coverage Problem

This module defines the Euclidean plane model for the $k$-Sink Minimum Movement Target Coverage
Problem ($k$-MMTC) from Wongwattanakij, Phetmak, Jaikaeo, and Fakcharoenphol
(`arXiv:2305.03946`, Section 3), together with detection cycles, minimal subareas (Phase 1 of
EEMA), optimal solutions, and the existence and equivalence of continuous and combinatorial
optima.

## Main definitions

- `Point2`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `MMTCInstance`: an instance `(T, P, r)` with finite targets `T`, finite nonempty stations `P`,
  and positive sensing radius `r`.
- `stationDist`: distance from a sensor location to its nearest station in `P`.
- `CoversTarget`, `IsFeasible`, `totalCost`, `IsOptimal`: coverage, movement cost, and optimality.
- `minimalSubareas`, `subareaLocus`, `subareaWeight`: minimal subareas defined by intersections
  of detection cycles and their minimum movement costs.
- `closedSquare`, `halfOpenSquare`, `gridCell`, `verticalStrip`: geometric regions used in the
  partitioning, dynamic programming, and sensor-bound analyses.

## Main results

- `exists_subarea_minimizer`: the minimum movement distance into each minimal subarea is attained.
- `exists_optimal_solution`: every $k$-MMTC instance admits an optimal finite sensor placement.
- `optimal_cost_eq_min_subarea_cost`: equivalence between continuous sensor placement and the
  combinatorial minimal-subarea cover problem (Section 3.3.2).
-/

public section

namespace Papers.arxiv_2305_03946

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev Point2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in the Euclidean plane from its two coordinates. -/
@[expose] noncomputable def mkPoint (x y : ℝ) : Point2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] theorem mkPoint_zero (x y : ℝ) : mkPoint x y 0 = x := rfl

@[simp] theorem mkPoint_one (x y : ℝ) : mkPoint x y 1 = y := rfl

/-- Squared norm of a point in the Euclidean plane. -/
theorem norm_sq_eq (p : Point2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

/-- Squared Euclidean distance between two points in the plane. -/
theorem dist_sq_eq (p q : Point2) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl

/-- Distance inequality in terms of squared coordinates. -/
theorem dist_le_iff_sq_le {p q : Point2} {r : ℝ} (hr : 0 ≤ r) :
    dist p q ≤ r ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ r ^ 2 := by
  rw [← dist_sq_eq]
  constructor
  · intro h
    exact pow_le_pow_left₀ dist_nonneg h 2
  · intro h
    nlinarith [dist_nonneg (x := p) (y := q)]

/-- Strict distance inequality in terms of squared coordinates. -/
theorem dist_lt_iff_sq_lt {p q : Point2} {r : ℝ} (hr : 0 ≤ r) :
    dist p q < r ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < r ^ 2 := by
  rw [← dist_sq_eq]
  constructor
  · intro h
    nlinarith [dist_nonneg (x := p) (y := q)]
  · intro h
    nlinarith [dist_nonneg (x := p) (y := q)]

/-- Coordinate-based extensionality for points in `Point2`. -/
theorem point2_ext {p q : Point2} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- An instance of the $k$-Sink Minimum Movement Target Coverage ($k$-MMTC) problem
(Section 3.1, `main.tex:247-249`). -/
@[ext] structure MMTCInstance where
  /-- The finite set of static point targets $T$. -/
  targets : Finset Point2
  /-- The finite set of base stations $P$. -/
  stations : Finset Point2
  /-- There is at least one base station ($k \ge 1$). -/
  stations_nonempty : stations.Nonempty
  /-- The uniform sensing range $r > 0$. -/
  radius : ℝ
  /-- Positivity of the sensing range. -/
  radius_pos : 0 < radius

namespace MMTCInstance

/-- Restrict an instance to a subset (or new finite set) of targets while keeping the same
stations and sensing radius. -/
@[expose] def withTargets (I : MMTCInstance) (T : Finset Point2) : MMTCInstance where
  targets := T
  stations := I.stations
  stations_nonempty := I.stations_nonempty
  radius := I.radius
  radius_pos := I.radius_pos

@[simp] theorem withTargets_targets (I : MMTCInstance) (T : Finset Point2) :
    (I.withTargets T).targets = T := rfl

@[simp] theorem withTargets_stations (I : MMTCInstance) (T : Finset Point2) :
    (I.withTargets T).stations = I.stations := rfl

@[simp] theorem withTargets_radius (I : MMTCInstance) (T : Finset Point2) :
    (I.withTargets T).radius = I.radius := rfl

end MMTCInstance

/-- Movement distance $d(s) = \min_{p_\ell \in P} d(s, p_\ell)$ from a sensor location `s`
to the closest base station in `P` (`main.tex:247`). -/
noncomputable def stationDist (P : Finset Point2) (hP : P.Nonempty) (s : Point2) : ℝ :=
  P.inf' hP (fun p ↦ dist s p)

theorem stationDist_le {P : Finset Point2} {hP : P.Nonempty} {s p : Point2} (hp : p ∈ P) :
    stationDist P hP s ≤ dist s p :=
  Finset.inf'_le (fun p ↦ dist s p) hp

theorem le_stationDist_iff {P : Finset Point2} {hP : P.Nonempty} {s : Point2} {c : ℝ} :
    c ≤ stationDist P hP s ↔ ∀ p ∈ P, c ≤ dist s p :=
  Finset.le_inf'_iff hP (fun p ↦ dist s p)

theorem stationDist_nonneg {P : Finset Point2} {hP : P.Nonempty} (s : Point2) :
    0 ≤ stationDist P hP s :=
  le_stationDist_iff.mpr (fun _ _ ↦ dist_nonneg)

theorem stationDist_eq_zero_of_mem {P : Finset Point2} {hP : P.Nonempty} {p : Point2}
    (hp : p ∈ P) : stationDist P hP p = 0 :=
  le_antisymm (by simpa using stationDist_le (hP := hP) (s := p) hp) (stationDist_nonneg p)

/-- Every point has a nearest station realizing `stationDist`. -/
theorem exists_nearest_station (P : Finset Point2) (hP : P.Nonempty) (s : Point2) :
    ∃ p ∈ P, stationDist P hP s = dist s p := by
  obtain ⟨p, hp, hmin⟩ := Finset.exists_mem_eq_inf' hP (fun p ↦ dist s p)
  exact ⟨p, hp, hmin⟩

/-- Distance to the nearest station is zero iff the point is a station. -/
theorem stationDist_eq_zero_iff {P : Finset Point2} {hP : P.Nonempty} {s : Point2} :
    stationDist P hP s = 0 ↔ s ∈ P := by
  constructor
  · intro h
    obtain ⟨p, hp, hdist⟩ := exists_nearest_station P hP s
    have : dist s p = 0 := by linarith
    rwa [dist_eq_zero.mp this]
  · exact stationDist_eq_zero_of_mem

/-- Triangle inequality for distance to the nearest station. -/
theorem stationDist_le_add_dist (P : Finset Point2) (hP : P.Nonempty) (s₁ s₂ : Point2) :
    stationDist P hP s₁ ≤ stationDist P hP s₂ + dist s₁ s₂ := by
  obtain ⟨p, hp, hdist⟩ := exists_nearest_station P hP s₂
  calc stationDist P hP s₁
      ≤ dist s₁ p := stationDist_le hp
    _ ≤ dist s₁ s₂ + dist s₂ p := dist_triangle s₁ s₂ p
    _ = stationDist P hP s₂ + dist s₁ s₂ := by rw [hdist, add_comm]

/-- Continuity of the nearest-station distance function. -/
@[fun_prop] theorem continuous_stationDist (P : Finset Point2) (hP : P.Nonempty) :
    Continuous (stationDist P hP) := by
  unfold stationDist
  exact Continuous.finset_inf'_apply hP (fun p _ ↦ continuous_id.dist continuous_const)

/-- A sensor set `S` covers a target `t` if some sensor in `S` lies within distance `r` of `t`
(`main.tex:247`). -/
def CoversTarget (r : ℝ) (S : Finset Point2) (t : Point2) : Prop :=
  ∃ s ∈ S, dist s t ≤ r

/-- A sensor set `S` covers a finite target set `T`. -/
def CoversSet (r : ℝ) (S T : Finset Point2) : Prop :=
  ∀ t ∈ T, CoversTarget r S t

/-- Feasibility of a finite sensor set `S` for a $k$-MMTC instance `I`. -/
def IsFeasible (I : MMTCInstance) (S : Finset Point2) : Prop :=
  CoversSet I.radius S I.targets

theorem coversSet_mono_sensors {r : ℝ} {S₁ S₂ T : Finset Point2} (hsub : S₁ ⊆ S₂)
    (hcov : CoversSet r S₁ T) : CoversSet r S₂ T := by
  intro t ht
  obtain ⟨s, hs, hdist⟩ := hcov t ht
  exact ⟨s, hsub hs, hdist⟩

theorem coversSet_mono_targets {r : ℝ} {S T₁ T₂ : Finset Point2} (hsub : T₁ ⊆ T₂)
    (hcov : CoversSet r S T₂) : CoversSet r S T₁ :=
  fun t ht ↦ hcov t (hsub ht)

/-- Total movement cost $\sum_{s \in S} d(s)$ of a sensor placement `S` (`main.tex:249`). -/
noncomputable def totalCost (I : MMTCInstance) (S : Finset Point2) : ℝ :=
  ∑ s ∈ S, stationDist I.stations I.stations_nonempty s

theorem totalCost_nonneg (I : MMTCInstance) (S : Finset Point2) : 0 ≤ totalCost I S :=
  Finset.sum_nonneg (fun s _ ↦ stationDist_nonneg s)

@[simp] theorem totalCost_empty (I : MMTCInstance) : totalCost I ∅ = 0 :=
  Finset.sum_empty

theorem totalCost_singleton (I : MMTCInstance) (s : Point2) :
    totalCost I {s} = stationDist I.stations I.stations_nonempty s :=
  Finset.sum_singleton _ _

theorem totalCost_mono {I : MMTCInstance} {S₁ S₂ : Finset Point2} (h : S₁ ⊆ S₂) :
    totalCost I S₁ ≤ totalCost I S₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun s _ _ ↦ stationDist_nonneg s)

theorem totalCost_union_le (I : MMTCInstance) (S₁ S₂ : Finset Point2) :
    totalCost I (S₁ ∪ S₂) ≤ totalCost I S₁ + totalCost I S₂ := by
  classical
  unfold totalCost
  have h := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂)
    (f := fun s ↦ stationDist I.stations I.stations_nonempty s)
  have hnn : 0 ≤ ∑ s ∈ S₁ ∩ S₂, stationDist I.stations I.stations_nonempty s :=
    Finset.sum_nonneg (fun s _ ↦ stationDist_nonneg s)
  linarith

theorem totalCost_biUnion_le {ι : Type*} (I : MMTCInstance) (U : Finset ι)
    (f : ι → Finset Point2) :
    totalCost I (U.biUnion f) ≤ ∑ i ∈ U, totalCost I (f i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (totalCost_union_le I (f a) (s.biUnion f)).trans (add_le_add le_rfl ih)

theorem totalCost_insert_station (I : MMTCInstance) (S : Finset Point2) {p : Point2}
    (hp : p ∈ I.stations) : totalCost I (insert p S) = totalCost I S := by
  classical
  by_cases hmem : p ∈ S
  · rw [Finset.insert_eq_of_mem hmem]
  · unfold totalCost
    rw [Finset.sum_insert hmem, stationDist_eq_zero_of_mem hp, zero_add]

@[simp] theorem totalCost_withTargets (I : MMTCInstance) (T S : Finset Point2) :
    totalCost (I.withTargets T) S = totalCost I S := by
  rfl

/-- Optimality of a finite sensor placement `S` for a $k$-MMTC instance `I`. -/
def IsOptimal (I : MMTCInstance) (S : Finset Point2) : Prop :=
  IsFeasible I S ∧ ∀ S', IsFeasible I S' → totalCost I S ≤ totalCost I S'

theorem IsOptimal.feasible {I : MMTCInstance} {S : Finset Point2} (h : IsOptimal I S) :
    IsFeasible I S := h.1

theorem IsOptimal.cost_le {I : MMTCInstance} {S S' : Finset Point2} (h : IsOptimal I S)
    (h' : IsFeasible I S') : totalCost I S ≤ totalCost I S' := h.2 S' h'

theorem IsOptimal.cost_eq {I : MMTCInstance} {S₁ S₂ : Finset Point2}
    (h₁ : IsOptimal I S₁) (h₂ : IsOptimal I S₂) : totalCost I S₁ = totalCost I S₂ :=
  le_antisymm (h₁.cost_le h₂.feasible) (h₂.cost_le h₁.feasible)

/-- Detection cycle $D(t) = \{x \in \mathbb{R}^2 : d(x, t) \le r\}$ of a target `t`
(Section 3.3.1, `main.tex:269`). -/
noncomputable def detectionCycle (r : ℝ) (t : Point2) : Set Point2 :=
  Metric.closedBall t r

theorem mem_detectionCycle_iff {r : ℝ} {t x : Point2} :
    x ∈ detectionCycle r t ↔ dist x t ≤ r :=
  Metric.mem_closedBall

/-- Covered-set of a sensor placed at `x`: the subset of targets in `T` within distance `r`
of `x` (Section 3.3.2, `main.tex:311`). -/
noncomputable def coveredSet (T : Finset Point2) (r : ℝ) (x : Point2) : Finset Point2 := by
  classical
  exact T.filter (fun t ↦ dist x t ≤ r)

theorem mem_coveredSet_iff {T : Finset Point2} {r : ℝ} {x t : Point2} :
    t ∈ coveredSet T r x ↔ t ∈ T ∧ dist x t ≤ r := by
  classical
  simp [coveredSet]

theorem coveredSet_subset (T : Finset Point2) (r : ℝ) (x : Point2) :
    coveredSet T r x ⊆ T := by
  intro t ht
  exact (mem_coveredSet_iff.mp ht).1

/-- The set of all minimal subareas (nonempty covered-sets realized by points in the plane)
defined by intersections of detection cycles of `T` (Section 3.3.1, `main.tex:269, 304-311`). -/
noncomputable def minimalSubareas (T : Finset Point2) (r : ℝ) : Finset (Finset Point2) := by
  classical
  exact T.powerset.filter (fun A ↦ A.Nonempty ∧ ∃ x : Point2, coveredSet T r x = A)

theorem mem_minimalSubareas_iff {T : Finset Point2} {r : ℝ} {A : Finset Point2} :
    A ∈ minimalSubareas T r ↔ A ⊆ T ∧ A.Nonempty ∧ ∃ x : Point2, coveredSet T r x = A := by
  classical
  simp [minimalSubareas, Finset.mem_powerset]

/-- The geometric locus $\bigcap_{t \in A} D(t)$ of sensor locations covering every target
in `A`. -/
noncomputable def subareaLocus (r : ℝ) (A : Finset Point2) : Set Point2 :=
  ⋂ t ∈ A, Metric.closedBall t r

theorem mem_subareaLocus_iff {r : ℝ} {A : Finset Point2} {x : Point2} :
    x ∈ subareaLocus r A ↔ ∀ t ∈ A, dist x t ≤ r := by
  simp [subareaLocus, Metric.mem_closedBall]

theorem isCompact_subareaLocus {r : ℝ} {A : Finset Point2} (hA : A.Nonempty) :
    IsCompact (subareaLocus r A) := by
  obtain ⟨t₀, ht₀⟩ := hA
  have hclosed : IsClosed (subareaLocus r A) :=
    isClosed_biInter (fun t _ ↦ Metric.isClosed_closedBall)
  have hsub : subareaLocus r A ⊆ Metric.closedBall t₀ r := by
    intro x hx
    exact (mem_subareaLocus_iff.mp hx) t₀ ht₀
  exact (isCompact_closedBall t₀ r).of_isClosed_subset hclosed hsub

theorem subareaLocus_nonempty_of_mem {T : Finset Point2} {r : ℝ} {A : Finset Point2}
    (hA : A ∈ minimalSubareas T r) : (subareaLocus r A).Nonempty := by
  obtain ⟨_, _, x, hx⟩ := mem_minimalSubareas_iff.mp hA
  refine ⟨x, mem_subareaLocus_iff.mpr ?_⟩
  intro t ht
  rw [← hx] at ht
  exact (mem_coveredSet_iff.mp ht).2

/-- Minimum movement distance $w(\sigma)$ to place a sensor covering all targets in subarea `A`
(Section 3.3.2, `main.tex:311`). -/
noncomputable def subareaWeight (I : MMTCInstance) (A : Finset Point2) : ℝ :=
  sInf (stationDist I.stations I.stations_nonempty '' subareaLocus I.radius A)

/-- Existence of a point attaining the minimum movement cost `subareaWeight I A` in the
compact nonempty locus of any minimal subarea `A`. -/
theorem exists_subarea_minimizer (I : MMTCInstance) {T : Finset Point2} {A : Finset Point2}
    (hA : A ∈ minimalSubareas T I.radius) :
    ∃ x ∈ subareaLocus I.radius A,
      stationDist I.stations I.stations_nonempty x = subareaWeight I A ∧
      ∀ y ∈ subareaLocus I.radius A,
        subareaWeight I A ≤ stationDist I.stations I.stations_nonempty y := by
  have hne : (subareaLocus I.radius A).Nonempty := subareaLocus_nonempty_of_mem hA
  have hAnon : A.Nonempty := (mem_minimalSubareas_iff.mp hA).2.1
  have hcomp : IsCompact (subareaLocus I.radius A) := isCompact_subareaLocus hAnon
  have hcont : ContinuousOn (stationDist I.stations I.stations_nonempty)
      (subareaLocus I.radius A) :=
    (continuous_stationDist I.stations I.stations_nonempty).continuousOn
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hinf : subareaWeight I A = stationDist I.stations I.stations_nonempty x := by
    unfold subareaWeight
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact stationDist_nonneg y⟩ ⟨x, hx, rfl⟩
    · exact le_csInf (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)
  refine ⟨x, hx, hinf.symm, fun y hy ↦ ?_⟩
  rw [hinf]
  exact hmin hy

theorem subareaWeight_nonneg (I : MMTCInstance) {T : Finset Point2} {A : Finset Point2}
    (hA : A ∈ minimalSubareas T I.radius) : 0 ≤ subareaWeight I A := by
  obtain ⟨x, _, hx, _⟩ := exists_subarea_minimizer I hA
  rw [← hx]
  exact stationDist_nonneg x

theorem subareaWeight_le_stationDist (I : MMTCInstance) {T : Finset Point2} {A : Finset Point2}
    (hA : A ∈ minimalSubareas T I.radius) {x : Point2} (hx : x ∈ subareaLocus I.radius A) :
    subareaWeight I A ≤ stationDist I.stations I.stations_nonempty x := by
  obtain ⟨_, _, _, hle⟩ := exists_subarea_minimizer I hA
  exact hle x hx

/-- Total weight of a selected family of subareas (`main.tex:466`). -/
noncomputable def subareaCoverCost (I : MMTCInstance) (R' : Finset (Finset Point2)) : ℝ :=
  ∑ A ∈ R', subareaWeight I A

@[simp] theorem subareaWeight_withTargets (I : MMTCInstance) (T A : Finset Point2) :
    subareaWeight (I.withTargets T) A = subareaWeight I A := by
  rfl

@[simp] theorem subareaCoverCost_withTargets (I : MMTCInstance) (T : Finset Point2)
    (R' : Finset (Finset Point2)) :
    subareaCoverCost (I.withTargets T) R' = subareaCoverCost I R' := by
  rfl

/-- A family of subareas `R'` covers a target set `T` if every target belongs to some `A ∈ R'`. -/
def IsSubareaCover (T : Finset Point2) (R' : Finset (Finset Point2)) : Prop :=
  ∀ t ∈ T, ∃ A ∈ R', t ∈ A

theorem isSubareaCover_iff {T : Finset Point2} {R' : Finset (Finset Point2)} :
    IsSubareaCover T R' ↔ ∀ t ∈ T, ∃ A ∈ R', t ∈ A :=
  Iff.rfl

/-- Every feasible sensor set induces a minimal-subarea cover of no greater cost. -/
theorem exists_subarea_cover_of_feasible (I : MMTCInstance) {S : Finset Point2}
    (hS : IsFeasible I S) :
    ∃ R' ⊆ minimalSubareas I.targets I.radius,
      IsSubareaCover I.targets R' ∧ subareaCoverCost I R' ≤ totalCost I S := by
  classical
  let S' := S.filter (fun s ↦ (coveredSet I.targets I.radius s).Nonempty)
  let R' := S'.image (coveredSet I.targets I.radius)
  have hR'sub : R' ⊆ minimalSubareas I.targets I.radius := by
    intro A hA
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hA
    have hne : (coveredSet I.targets I.radius s).Nonempty := (Finset.mem_filter.mp hs).2
    exact mem_minimalSubareas_iff.mpr ⟨coveredSet_subset _ _ _, hne, s, rfl⟩
  have hcov : IsSubareaCover I.targets R' := by
    intro t ht
    obtain ⟨s, hs, hdist⟩ := hS t ht
    have hmem : t ∈ coveredSet I.targets I.radius s := mem_coveredSet_iff.mpr ⟨ht, hdist⟩
    refine ⟨coveredSet I.targets I.radius s, Finset.mem_image.mpr ⟨s, ?_, rfl⟩, hmem⟩
    exact Finset.mem_filter.mpr ⟨hs, ⟨t, hmem⟩⟩
  have hcost : subareaCoverCost I R' ≤ totalCost I S := by
    unfold subareaCoverCost
    have hmap : ∀ A ∈ R', ∃ s ∈ S', coveredSet I.targets I.radius s = A := by
      intro A hA
      exact Finset.mem_image.mp hA
    choose rep hrep_mem hrep_eq using hmap
    have hinj : ∀ (A₁ : Finset Point2) (h₁ : A₁ ∈ R') (A₂ : Finset Point2) (h₂ : A₂ ∈ R'),
        rep A₁ h₁ = rep A₂ h₂ → A₁ = A₂ := by
      intro A₁ h₁ A₂ h₂ heq
      rw [← hrep_eq A₁ h₁, ← hrep_eq A₂ h₂, heq]
    have hle : ∑ A ∈ R', subareaWeight I A ≤
        ∑ A ∈ R'.attach, stationDist I.stations I.stations_nonempty (rep A.1 A.2) := by
      rw [← Finset.sum_attach R' (fun A ↦ subareaWeight I A)]
      apply Finset.sum_le_sum
      intro A _
      apply subareaWeight_le_stationDist I (hR'sub A.2)
      refine mem_subareaLocus_iff.mpr (fun t ht ↦ ?_)
      rw [← hrep_eq A.1 A.2] at ht
      exact (mem_coveredSet_iff.mp ht).2
    have hsum_img :
        ∑ A ∈ R'.attach, stationDist I.stations I.stations_nonempty (rep A.1 A.2) =
          ∑ s ∈ R'.attach.image (fun A ↦ rep A.1 A.2),
            stationDist I.stations I.stations_nonempty s := by
      symm
      apply Finset.sum_image
      intro A₁ _ A₂ _ heq
      exact Subtype.ext (hinj A₁.1 A₁.2 A₂.1 A₂.2 heq)
    have himg_sub : R'.attach.image (fun A ↦ rep A.1 A.2) ⊆ S := by
      intro s hs
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_filter.mp (hrep_mem A.1 A.2)).1
    calc ∑ A ∈ R', subareaWeight I A
        ≤ ∑ s ∈ R'.attach.image (fun A ↦ rep A.1 A.2),
            stationDist I.stations I.stations_nonempty s := hle.trans_eq hsum_img
      _ ≤ totalCost I S := totalCost_mono himg_sub
  exact ⟨R', hR'sub, hcov, hcost⟩

/-- Every cover by minimal subareas lifts to a feasible sensor set of no greater cost. -/
theorem exists_feasible_of_subarea_cover (I : MMTCInstance) {R' : Finset (Finset Point2)}
    (hsub : R' ⊆ minimalSubareas I.targets I.radius) (hcov : IsSubareaCover I.targets R') :
    ∃ S : Finset Point2, IsFeasible I S ∧ S.card ≤ R'.card ∧
      totalCost I S ≤ subareaCoverCost I R' := by
  classical
  have hmin : ∀ A : {A // A ∈ R'}, ∃ x ∈ subareaLocus I.radius A.1,
      stationDist I.stations I.stations_nonempty x = subareaWeight I A.1 := by
    intro A
    obtain ⟨x, hx, hEq, _⟩ := exists_subarea_minimizer I (hsub A.2)
    exact ⟨x, hx, hEq⟩
  choose f hf_loc hf_cost using hmin
  let S := R'.attach.image f
  have hfeas : IsFeasible I S := by
    intro t ht
    obtain ⟨A, hA, htA⟩ := hcov t ht
    refine ⟨f ⟨A, hA⟩, Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    exact (mem_subareaLocus_iff.mp (hf_loc ⟨A, hA⟩)) t htA
  have hcard : S.card ≤ R'.card := by
    calc S.card ≤ R'.attach.card := Finset.card_image_le
      _ = R'.card := Finset.card_attach
  have hcost : totalCost I S ≤ subareaCoverCost I R' := by
    unfold totalCost subareaCoverCost
    calc ∑ s ∈ R'.attach.image f, stationDist I.stations I.stations_nonempty s
        ≤ ∑ A ∈ R'.attach, stationDist I.stations I.stations_nonempty (f A) :=
          Finset.sum_image_le_of_nonneg (fun _ _ ↦ stationDist_nonneg _)
      _ = ∑ A ∈ R'.attach, subareaWeight I A.1 :=
          Finset.sum_congr rfl (fun A _ ↦ hf_cost A)
      _ = ∑ A ∈ R', subareaWeight I A := Finset.sum_attach R' (fun A ↦ subareaWeight I A)
  exact ⟨S, hfeas, hcard, hcost⟩

/-- Every $k$-MMTC instance admits a feasible minimal-subarea cover. -/
theorem exists_subarea_cover (I : MMTCInstance) :
    ∃ R' ⊆ minimalSubareas I.targets I.radius, IsSubareaCover I.targets R' := by
  have hfeas : IsFeasible I I.targets := by
    intro t ht
    exact ⟨t, ht, by simp [I.radius_pos.le]⟩
  obtain ⟨R', hsub, hcov, _⟩ := exists_subarea_cover_of_feasible I hfeas
  exact ⟨R', hsub, hcov⟩

/-- Existence of an optimal combinatorial minimal-subarea cover and an optimal continuous sensor
placement with equal cost (Section 3.3.2, `main.tex:311-313`). -/
theorem exists_optimal_subarea_cover (I : MMTCInstance) :
    ∃ Rstar ⊆ minimalSubareas I.targets I.radius,
      IsSubareaCover I.targets Rstar ∧
      ∀ R' ⊆ minimalSubareas I.targets I.radius,
        IsSubareaCover I.targets R' → subareaCoverCost I Rstar ≤ subareaCoverCost I R' := by
  classical
  let valid := (minimalSubareas I.targets I.radius).powerset.filter (IsSubareaCover I.targets)
  have hne : valid.Nonempty := by
    obtain ⟨R', hsub, hcov⟩ := exists_subarea_cover I
    exact ⟨R', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcov⟩⟩
  obtain ⟨Rstar, hRstar, hmin⟩ := Finset.exists_min_image valid (subareaCoverCost I) hne
  obtain ⟨hpow, hcov⟩ := Finset.mem_filter.mp hRstar
  refine ⟨Rstar, Finset.mem_powerset.mp hpow, hcov, fun R' hsub' hcov' ↦ ?_⟩
  exact hmin R' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', hcov'⟩)

/-- Every $k$-MMTC instance admits an optimal finite sensor placement. -/
theorem exists_optimal_solution (I : MMTCInstance) :
    ∃ Sstar : Finset Point2, IsOptimal I Sstar := by
  obtain ⟨Rstar, hsub, hcov, hmin⟩ := exists_optimal_subarea_cover I
  obtain ⟨Sstar, hfeas, _, hle⟩ := exists_feasible_of_subarea_cover I hsub hcov
  refine ⟨Sstar, hfeas, fun S' hS' ↦ ?_⟩
  obtain ⟨R', hsub', hcov', hcost'⟩ := exists_subarea_cover_of_feasible I hS'
  exact hle.trans ((hmin R' hsub' hcov').trans hcost')

/-- The continuous optimal movement cost equals the optimal combinatorial minimal-subarea cover
cost (`main.tex:311-313`). -/
theorem optimal_cost_eq_subarea_cost (I : MMTCInstance) {Sstar : Finset Point2}
    {Rstar : Finset (Finset Point2)}
    (hS : IsOptimal I Sstar)
    (hRsub : Rstar ⊆ minimalSubareas I.targets I.radius)
    (hRcov : IsSubareaCover I.targets Rstar)
    (hRmin : ∀ R' ⊆ minimalSubareas I.targets I.radius,
      IsSubareaCover I.targets R' → subareaCoverCost I Rstar ≤ subareaCoverCost I R') :
    totalCost I Sstar = subareaCoverCost I Rstar := by
  apply le_antisymm
  · obtain ⟨S', hfeas', _, hle'⟩ := exists_feasible_of_subarea_cover I hRsub hRcov
    exact (hS.cost_le hfeas').trans hle'
  · obtain ⟨R', hsub', hcov', hcost'⟩ := exists_subarea_cover_of_feasible I hS.feasible
    exact (hRmin R' hsub' hcov').trans hcost'

/-- A closed axis-aligned square $[x_0, x_0 + s] \times [y_0, y_0 + s]$ of side length `s`. -/
def closedSquare (x₀ y₀ side : ℝ) : Set Point2 :=
  {p | x₀ ≤ p 0 ∧ p 0 ≤ x₀ + side ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₀ + side}

/-- A half-open axis-aligned square $[x_0, x_0 + s) \times [y_0, y_0 + s)$ of side length `s`. -/
def halfOpenSquare (x₀ y₀ side : ℝ) : Set Point2 :=
  {p | x₀ ≤ p 0 ∧ p 0 < x₀ + side ∧ y₀ ≤ p 1 ∧ p 1 < y₀ + side}

/-- A cell in the shifted grid $cell(Q_f)$ with shift $(2fr, 2fr)$ and cell size $2mr \times 2mr$
(Sections 4 and 4.2, `main.tex:339, 454`). -/
def gridCell (r : ℝ) (m f : ℕ) (i j : ℤ) : Set Point2 :=
  halfOpenSquare (((2 * (m : ℤ) * i + 2 * (f : ℤ)) : ℤ) * r)
    (((2 * (m : ℤ) * j + 2 * (f : ℤ)) : ℤ) * r) (2 * (m : ℝ) * r)

/-- A half-open vertical strip $[x_0, x_0 + w) \times [y_0, y_0 + h)$. -/
def verticalStrip (x₀ y₀ width height : ℝ) : Set Point2 :=
  {p | x₀ ≤ p 0 ∧ p 0 < x₀ + width ∧ y₀ ≤ p 1 ∧ p 1 < y₀ + height}

/-- A closed vertical strip $[x_0, x_0 + w] \times [y_0, y_0 + h]$. -/
def closedVerticalStrip (x₀ y₀ width height : ℝ) : Set Point2 :=
  {p | x₀ ≤ p 0 ∧ p 0 ≤ x₀ + width ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₀ + height}

theorem mem_closedSquare_iff {x₀ y₀ side : ℝ} {p : Point2} :
    p ∈ closedSquare x₀ y₀ side ↔
      x₀ ≤ p 0 ∧ p 0 ≤ x₀ + side ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₀ + side :=
  Iff.rfl

theorem mem_halfOpenSquare_iff {x₀ y₀ side : ℝ} {p : Point2} :
    p ∈ halfOpenSquare x₀ y₀ side ↔
      x₀ ≤ p 0 ∧ p 0 < x₀ + side ∧ y₀ ≤ p 1 ∧ p 1 < y₀ + side :=
  Iff.rfl

theorem mem_gridCell_iff {r : ℝ} {m f : ℕ} {i j : ℤ} {p : Point2} :
    p ∈ gridCell r m f i j ↔
      (((2 * (m : ℤ) * i + 2 * (f : ℤ)) : ℤ) : ℝ) * r ≤ p 0 ∧
      p 0 < (((2 * (m : ℤ) * i + 2 * (f : ℤ)) : ℤ) : ℝ) * r + 2 * (m : ℝ) * r ∧
      (((2 * (m : ℤ) * j + 2 * (f : ℤ)) : ℤ) : ℝ) * r ≤ p 1 ∧
      p 1 < (((2 * (m : ℤ) * j + 2 * (f : ℤ)) : ℤ) : ℝ) * r + 2 * (m : ℝ) * r :=
  Iff.rfl

theorem mem_verticalStrip_iff {x₀ y₀ width height : ℝ} {p : Point2} :
    p ∈ verticalStrip x₀ y₀ width height ↔
      x₀ ≤ p 0 ∧ p 0 < x₀ + width ∧ y₀ ≤ p 1 ∧ p 1 < y₀ + height :=
  Iff.rfl

theorem mem_closedVerticalStrip_iff {x₀ y₀ width height : ℝ} {p : Point2} :
    p ∈ closedVerticalStrip x₀ y₀ width height ↔
      x₀ ≤ p 0 ∧ p 0 ≤ x₀ + width ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₀ + height :=
  Iff.rfl

/-- Splitting `totalCost` along a subset and its complement. -/
theorem totalCost_sdiff_add (I : MMTCInstance) {S A : Finset Point2} (hA : A ⊆ S) :
    totalCost I (S \ A) + totalCost I A = totalCost I S := by
  classical
  unfold totalCost
  exact Finset.sum_sdiff hA

/-- Cost of erasing a single sensor from a sensor set. -/
theorem totalCost_erase (I : MMTCInstance) {S : Finset Point2} {s : Point2} (hs : s ∈ S) :
    totalCost I (S.erase s) + stationDist I.stations I.stations_nonempty s = totalCost I S := by
  classical
  unfold totalCost
  rw [add_comm]
  exact Finset.add_sum_erase S (fun x ↦ stationDist I.stations I.stations_nonempty x) hs

/-- Cost of inserting a sensor into a set is bounded by adding its station distance. -/
theorem totalCost_insert_le (I : MMTCInstance) (S : Finset Point2) (s : Point2) :
    totalCost I (insert s S) ≤ totalCost I S + stationDist I.stations I.stations_nonempty s := by
  classical
  by_cases h : s ∈ S
  · rw [Finset.insert_eq_of_mem h]
    linarith [stationDist_nonneg (P := I.stations) (hP := I.stations_nonempty) s]
  · unfold totalCost
    rw [Finset.sum_insert h, add_comm]

/-- A sensor belongs to `S` and covers `t` iff `CoversTarget` holds. -/
theorem coversTarget_iff {r : ℝ} {S : Finset Point2} {t : Point2} :
    CoversTarget r S t ↔ ∃ s ∈ S, dist s t ≤ r :=
  Iff.rfl

/-- `IsFeasible` unfolds to covering every target in `I.targets`. -/
theorem isFeasible_iff {I : MMTCInstance} {S : Finset Point2} :
    IsFeasible I S ↔ ∀ t ∈ I.targets, ∃ s ∈ S, dist s t ≤ I.radius :=
  Iff.rfl

/-- `totalCost` as a finite sum over `S`. -/
theorem totalCost_eq_sum (I : MMTCInstance) (S : Finset Point2) :
    totalCost I S = ∑ s ∈ S, stationDist I.stations I.stations_nonempty s := by
  rfl

/-- `subareaCoverCost` as a finite sum over `R'`. -/
theorem subareaCoverCost_eq_sum (I : MMTCInstance) (R' : Finset (Finset Point2)) :
    subareaCoverCost I R' = ∑ A ∈ R', subareaWeight I A := by
  rfl

end Papers.arxiv_2305_03946
