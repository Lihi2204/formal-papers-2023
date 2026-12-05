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

public import PaperLib.Optimization.DynamicProgramming.KruzhkovTransform
public import Papers.arxiv_2303_03351.OptimalControlHJB
public import Papers.arxiv_2303_03351.VTOLBoundaries

/-!
# Discrete Shortest-Path Solver, Kružkov Transform, and Finite Reductions (`arXiv:2303.03351`, §4.1)

Formalization of Section 4.1 of *Piecewise linear value function
approximations in nonlinear dynamic scheduling problems with VTOLs* (`arXiv:2303.03351`):

1. **Euler reach-avoid discretization (`vtolEulerStep`, `vtolDiscreteCost`, `vtolReachCost`)**:
   explicit Euler transition `x + h • u` on `EuclideanSpace ℝ (Fin n_x)` with unit-sphere
   controls `Metric.sphere 0 1`, grid times `Scheduling.gridTime t₀ h k`, shortest-path cost
   `V_h(t_k, x) ∈ ℝ≥0∞`, target/obstacle boundary values, and the `β = 1`
   Bellman equation (`vtolReachCost_eq_bellman`).
2. **Kružkov transformation (`vtolKruzhkovStepFun`, `vtolKruzhkovInit`, `vtolKruzhkovOp`,
   `vtolKruzhkovVal`, `vtolKruzhkovIter`)**: bounded transformation `v_h = exp(-V_h)`, clamped
   DP operator contraction (`contractingWith_vtolKruzhkovOp`, factor `exp (-h) < 1`), monotone
   value iteration convergence (`dist_vtolKruzhkovIterLp_le`), and exact backtransformation
   `invKruzhkov (vtolKruzhkovVal ...) = vtolReachCost` (`invKruzhkov_vtolKruzhkovVal_eq_reachCost`).
3. **Finite-dimensional domain reductions**:
   - *Case 1 (Periodic obstacles)*: `VTOLFleet.IsPeriodic`, `vtolKruzhkovPeriodicOp`,
     `vtolKruzhkovPeriodicVal`, contraction and equivalence with the infinite-horizon solution
     when `K * h = T` (`vtolKruzhkovPeriodicVal_eq_kruzhkovVal`).
   - *Case 2 (Static-after-`tStar` obstacles)*: `vtolKruzhkovStaticOp`, `vtolKruzhkovStaticVal`,
     contraction and equivalence under `VTOLFleet.IsStaticAfterTStar` and `t₀ + K * h ≥ tStar`
     (`vtolKruzhkovStaticVal_eq_kruzhkovVal`, `vtolKruzhkovVal_eq_staticLast`).
4. **Non-vacuity witnesses (`vtolKruzhkov_periodic_and_static_witness`)**: explicit 2D periodic and
   static-after-`tStar` `VTOLFleet` models exhibiting exact target (`1`), 1-step free (`exp (-1)`),
   and obstacle (`0`) Kružkov values.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_03351`:

- `vtolEulerStep`, `vtolDiscreteCost`, `vtolReachCost`, `vtolReachCost_of_mem_target`,
  `vtolReachCost_of_notMem_safe`, `vtolReachCost_eq_bellman`, `vtolReachCost_eq_zero_iff`.
- `vtolKruzhkovStepFun`, `vtolKruzhkovInit`, `vtolKruzhkovOp`, `vtolKruzhkovVal`,
  `vtolKruzhkovIter`, `vtolKruzhkovIterLp`, `contractingWith_vtolKruzhkovOp`,
  `vtolKruzhkovVal_isFixedPt`, `vtolKruzhkovVal_eq_of_isFixedPt`, `vtolKruzhkovIter_mono`,
  `dist_vtolKruzhkovIterLp_le`, `vtolKruzhkovVal_eq_kruzhkovTransform_reachCost`,
  `invKruzhkov_vtolKruzhkovVal_eq_reachCost`.
- `VTOLFleet.IsPeriodic`, `vtolKruzhkovPeriodicOp`, `vtolKruzhkovPeriodicVal`,
  `contractingWith_vtolKruzhkovPeriodicOp`, `vtolKruzhkovPeriodicVal_eq_kruzhkovVal`.
- `vtolKruzhkovStaticOp`, `vtolKruzhkovStaticVal`, `contractingWith_vtolKruzhkovStaticOp`,
  `vtolKruzhkovStaticVal_eq_kruzhkovVal`, `vtolKruzhkovVal_eq_staticLast`.
- `vtolKruzhkov_periodic_and_static_witness`.

## Source correspondence

In `manuscript.tex`:
- Explicit Euler shortest-path discretization (`manuscript.tex:411-419`): `vtolEulerStep`,
  `vtolDiscreteCost`, `Scheduling.gridTime`.
- `\label{eq:v_start}`: `vtolReachCost_of_mem_target`, `vtolReachCost_of_notMem_safe`,
  `vtolReachCost_eq_bellman`.
- `\label{eq:kruzkov}` and clamped iteration (`manuscript.tex:430-461`): `vtolKruzhkovOp`,
  `contractingWith_vtolKruzhkovOp`, `dist_vtolKruzhkovIterLp_le`,
  `invKruzhkov_vtolKruzhkovVal_eq_reachCost`.
- Case 1 periodic reduction (`manuscript.tex:466-471`): `VTOLFleet.IsPeriodic`,
  `vtolKruzhkovPeriodicOp`, `vtolKruzhkovPeriodicVal_eq_kruzhkovVal`.
- Case 2 static-after-`tStar` reduction (`manuscript.tex:472-478`): `vtolKruzhkovStaticOp`,
  `vtolKruzhkovStaticVal_eq_kruzhkovVal`, `vtolKruzhkovVal_eq_staticLast`.

## Formalization Notes

- The unclamped update in `manuscript.tex:446-456` leaks positive values onto `Ω_O(t_k)` and drops
  `v_h^1 < 1` on `Ω_T`; `vtolKruzhkovStepFun` and `vtolKruzhkovOp` clamp target (`1`) and
  obstacle/exterior (`0`).
- Case 1 in `manuscript.tex:466-471` iterates `k = 0..K` with `t_K ↦ t_0` (giving period `(K+1)h`);
  `vtolKruzhkovPeriodicOp` wraps modulo `K` on `Fin K` so `k = 0..K-1` gives period `K * h = T`.
-/

@[expose] public section

namespace Papers.arxiv_2303_03351

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Euler reach-avoid discretization and `β = 1` Bellman DP -/

section DiscreteReachAvoid

/-- Nonemptiness of the unit sphere in `EuclideanSpace ℝ (Fin n_x)` for `0 < n_x`. -/
theorem nonempty_vtolUnitSphere {n_x : ℕ} (hnx : 0 < n_x) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :=
  ⟨⟨WithLp.toLp 2 (fun j : Fin n_x ↦ if j.val = 0 then (1 : ℝ) else 0), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : (∑ j : Fin n_x, ‖(if j.val = 0 then (1 : ℝ) else 0)‖ ^ 2) = 1 := by
      have hmem : (⟨0, hnx⟩ : Fin n_x) ∈ (Finset.univ : Finset (Fin n_x)) := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨0, hnx⟩]
      · simp
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
        simp [hj0]
      · intro hnot; exact absurd hmem hnot
    change Real.sqrt (∑ j : Fin n_x, ‖(if j.val = 0 then (1 : ℝ) else 0)‖ ^ 2) = 1
    rw [hsum, Real.sqrt_one]⟩⟩

/-- Explicit Euler shortest-path step `f(x, u) = x + h • u` with unit-sphere direction
`u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1`. -/
def vtolEulerStep {n_x : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    EuclideanSpace ℝ (Fin n_x) :=
  x + h • u.1

/-- Definitional unfolding of `vtolEulerStep`. -/
theorem vtolEulerStep_def {n_x : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    vtolEulerStep h x u = x + h • u.1 := rfl

/-- Pointwise evaluation and identity with `eulerDynamics (fun _ u ↦ u) h`. -/
@[simp, grind =]
lemma vtolEulerStep_apply {n_x : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    vtolEulerStep h x u = x + h • u.1 := rfl

/-- Equivalence between `vtolEulerStep h` and `eulerDynamics (fun _ u ↦ u) h`. -/
theorem vtolEulerStep_eq_eulerDynamics {n_x : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    vtolEulerStep h x u = eulerDynamics (fun _ w ↦ w) h x u.1 := rfl

/-- Discretized shortest-path running cost `c(x, u) = h` if `x ∈ Ω_S(t_k)` and `0` otherwise. -/
noncomputable def vtolDiscreteCost {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (h t₀ : ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n_x))
    (_u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) : ℝ := by
  classical
  exact if x ∈ fleet.freeSpace (Scheduling.gridTime t₀ h k) then h else 0

/-- Definitional unfolding of `vtolDiscreteCost`. -/
theorem vtolDiscreteCost_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (h t₀ : ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    vtolDiscreteCost fleet h t₀ k x u = by
      classical
      exact if x ∈ fleet.freeSpace (Scheduling.gridTime t₀ h k) then h else 0 := rfl

/-- On `fleet.freeSpace (Scheduling.gridTime t₀ h k)`, `vtolDiscreteCost` equals `h`. -/
@[simp, grind =]
lemma vtolDiscreteCost_of_mem_freeSpace {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {h t₀ : ℝ}
    {k : ℕ} {x : EuclideanSpace ℝ (Fin n_x)}
    (hx : x ∈ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    vtolDiscreteCost fleet h t₀ k x u = h := by
  classical rw [vtolDiscreteCost_def, ite_eq_left hx]

/-- Outside `fleet.freeSpace (Scheduling.gridTime t₀ h k)`, `vtolDiscreteCost` equals `0`. -/
@[simp, grind =]
lemma vtolDiscreteCost_of_notMem_freeSpace {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    {h t₀ : ℝ} {k : ℕ} {x : EuclideanSpace ℝ (Fin n_x)}
    (hx : x ∉ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) :
    vtolDiscreteCost fleet h t₀ k x u = 0 := by
  classical rw [vtolDiscreteCost_def, ite_eq_right hx]

/-- Extended-nonnegative discrete shortest-path value function `V_h(t_k, x₀)` via
`Dynamics.reachCost`. -/
noncomputable def vtolReachCost {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (h t₀ : ℝ)
    (k₀ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x)) : ℝ≥0∞ :=
  Dynamics.reachCost (vtolEulerStep h) fleet.target
    (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h k₀ x₀

/-- Definitional unfolding of `vtolReachCost`. -/
theorem vtolReachCost_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (h t₀ : ℝ)
    (k₀ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    vtolReachCost fleet h t₀ k₀ x₀ =
      Dynamics.reachCost (vtolEulerStep h) fleet.target
        (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h k₀ x₀ := rfl

/-- Pointwise evaluation of `vtolReachCost`. -/
@[simp, grind =]
lemma vtolReachCost_apply {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (h t₀ : ℝ)
    (k₀ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    vtolReachCost fleet h t₀ k₀ x₀ =
      Dynamics.reachCost (vtolEulerStep h) fleet.target
        (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h k₀ x₀ := rfl

/-- Under `IsPartitionedAt t`, `x ∉ Ω_T ∧ x ∉ Ω_S(t)` holds iff `x ∈ (Ω(t))ᶜ ∪ Ω_O(t)`. -/
theorem not_mem_target_and_freeSpace_iff_of_partitioned {n_x N P : ℕ}
    {fleet : VTOLFleet n_x N P} {t : ℝ} (hp : fleet.IsPartitionedAt t)
    {x : EuclideanSpace ℝ (Fin n_x)} :
    (x ∉ fleet.target ∧ x ∉ fleet.freeSpace t) ↔
      x ∈ (fleet.ambient t)ᶜ ∪ fleet.obstaclesUnion t := by
  rcases hp with ⟨hamb, hTO, hTS, hOS⟩
  rw [Set.mem_union, Set.mem_compl_iff, hamb]
  constructor
  · rintro ⟨hxT, hxS⟩
    by_cases hxO : x ∈ fleet.obstaclesUnion t
    · exact Or.inr hxO
    · left; rintro ((hxT' | hxO') | hxS')
      · exact hxT hxT'
      · exact hxO hxO'
      · exact hxS hxS'
  · rintro (hnot | hxO)
    · refine ⟨fun hxT ↦ hnot (Or.inl (Or.inl hxT)), fun hxS ↦ hnot (Or.inr hxS)⟩
    · exact ⟨Set.disjoint_right.mp hTO hxO, Set.disjoint_left.mp hOS hxO⟩

/-- Boundary condition: `vtolReachCost = 0` on `fleet.target`. -/
theorem vtolReachCost_of_mem_target {n_x N P : ℕ} (hnx : 0 < n_x) (fleet : VTOLFleet n_x N P)
    (h t₀ : ℝ) (k₀ : ℕ) {x₀ : EuclideanSpace ℝ (Fin n_x)} (hx : x₀ ∈ fleet.target) :
    vtolReachCost fleet h t₀ k₀ x₀ = 0 :=
  @Dynamics.reachCost_of_mem_target (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    h k₀ x₀ hx

/-- Boundary condition: `vtolReachCost = ⊤` on
`(ℝ^{n_x} \ Ω(t_k)) ∪ Ω_O(t_k)` under `IsPartitionedAt`. -/
theorem vtolReachCost_of_notMem_safe {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (h t₀ : ℝ) (k₀ : ℕ) (hp : fleet.IsPartitionedAt (Scheduling.gridTime t₀ h k₀))
    {x₀ : EuclideanSpace ℝ (Fin n_x)}
    (hx : x₀ ∈ (fleet.ambient (Scheduling.gridTime t₀ h k₀))ᶜ ∪
      fleet.obstaclesUnion (Scheduling.gridTime t₀ h k₀)) :
    vtolReachCost fleet h t₀ k₀ x₀ = ⊤ := by
  obtain ⟨hxT, hxS⟩ := (not_mem_target_and_freeSpace_iff_of_partitioned hp).mpr hx
  exact Dynamics.reachCost_of_notMem (vtolEulerStep h) fleet.target
    (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h k₀ hxT hxS

/-- Discrete `β = 1` Bellman dynamic programming equation for `vtolReachCost`. -/
theorem vtolReachCost_eq_bellman {n_x N P : ℕ} (hnx : 0 < n_x) (fleet : VTOLFleet n_x N P)
    (h t₀ : ℝ) (k₀ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    vtolReachCost fleet h t₀ k₀ x₀ = by
      classical
      exact if x₀ ∈ fleet.target then 0
        else if x₀ ∈ fleet.freeSpace (Scheduling.gridTime t₀ h k₀) then
          ENNReal.ofReal h +
            ⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1,
              vtolReachCost fleet h t₀ (k₀ + 1) (vtolEulerStep h x₀ u)
        else ⊤ :=
  @Dynamics.reachCost_eq_bellman (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    h k₀ x₀

/-- Strict positivity equivalence for positive step `0 < h`: `vtolReachCost = 0 ↔ x₀ ∈ target`. -/
theorem vtolReachCost_eq_zero_iff {n_x N P : ℕ} (hnx : 0 < n_x) (fleet : VTOLFleet n_x N P)
    {h : ℝ} (hh : 0 < h) (t₀ : ℝ) (k₀ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    vtolReachCost fleet h t₀ k₀ x₀ = 0 ↔ x₀ ∈ fleet.target := by
  constructor
  · intro hzero
    by_contra hxT
    rw [vtolReachCost_eq_bellman hnx] at hzero
    by_cases hxS : x₀ ∈ fleet.freeSpace (Scheduling.gridTime t₀ h k₀)
    · rw [ite_eq_right hxT, ite_eq_left hxS] at hzero
      have hpos : 0 < ENNReal.ofReal h := ENNReal.ofReal_pos.mpr hh
      have hge : ENNReal.ofReal h ≤ 0 := by
        calc ENNReal.ofReal h ≤ ENNReal.ofReal h +
              ⨅ u, vtolReachCost fleet h t₀ (k₀ + 1) (vtolEulerStep h x₀ u) := le_self_add
          _ = 0 := hzero
      exact (not_le_of_gt hpos) hge
    · rw [ite_eq_right hxT, ite_eq_right hxS] at hzero
      exact ENNReal.top_ne_zero hzero
  · exact vtolReachCost_of_mem_target hnx fleet h t₀ k₀

end DiscreteReachAvoid

/-! ### Clamped Kružkov transformation, contraction, and convergence -/

section KruzhkovDP

/-- Clamped pointwise Kružkov DP step operator on `(ℕ × E → ℝ)`. -/
noncomputable def vtolKruzhkovStepFun {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (h t₀ : ℝ) : (ℕ × EuclideanSpace ℝ (Fin n_x) → ℝ) → ℕ × EuclideanSpace ℝ (Fin n_x) → ℝ :=
  Dynamics.kruzhkovStepFun (vtolEulerStep h) fleet.target
    (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h

/-- Initial target-indicator guess `v_h^0(t_k, x) = 1` on `Ω_T` and `0` elsewhere. -/
noncomputable def vtolKruzhkovInit {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) :
    ℕ × EuclideanSpace ℝ (Fin n_x) → ℝ :=
  Dynamics.kruzhkovInit fleet.target

/-- Clamped Kružkov DP operator on `lp (fun _ : ℕ × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤`. -/
noncomputable def vtolKruzhkovOp {n_x N P : ℕ} (hnx : 0 < n_x) (fleet : VTOLFleet n_x N P)
    (h t₀ : ℝ) :
    lp (fun _ : ℕ × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ →
      lp (fun _ : ℕ × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ :=
  @Dynamics.kruzhkovOp (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h

/-- Unique fixed point `v_h` of `vtolKruzhkovOp` when `0 < h`. -/
noncomputable def vtolKruzhkovVal {n_x N P : ℕ} (hnx : 0 < n_x) (fleet : VTOLFleet n_x N P)
    {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    lp (fun _ : ℕ × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ :=
  @Dynamics.kruzhkovVal (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h hh

/-- Raw Kružkov value-iteration sequence `(vtolKruzhkovStepFun)^[m] (vtolKruzhkovInit)`. -/
noncomputable def vtolKruzhkovIter {n_x N P : ℕ} (fleet : VTOLFleet n_x N P)
    (h t₀ : ℝ) (m : ℕ) : ℕ × EuclideanSpace ℝ (Fin n_x) → ℝ :=
  Dynamics.kruzhkovIter (vtolEulerStep h) fleet.target
    (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h m

/-- Bounded `lp` representative of `vtolKruzhkovIter` for `0 ≤ h`. -/
noncomputable def vtolKruzhkovIterLp {n_x N P : ℕ} (hnx : 0 < n_x) (fleet : VTOLFleet n_x N P)
    {h : ℝ} (hh : 0 ≤ h) (t₀ : ℝ) (m : ℕ) :
    lp (fun _ : ℕ × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ :=
  @Dynamics.kruzhkovIterLp (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h hh m

/-- Definitional unfolding of `vtolKruzhkovStepFun`. -/
theorem vtolKruzhkovStepFun_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (h t₀ : ℝ) :
    vtolKruzhkovStepFun fleet h t₀ =
      Dynamics.kruzhkovStepFun (vtolEulerStep h) fleet.target
        (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h := rfl

/-- Pointwise evaluation of `vtolKruzhkovOp`. -/
@[simp, grind =]
lemma vtolKruzhkovOp_apply {n_x N P : ℕ} (hnx : 0 < n_x) (fleet : VTOLFleet n_x N P)
    (h t₀ : ℝ) (V : lp (fun _ : ℕ × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤)
    (p : ℕ × EuclideanSpace ℝ (Fin n_x)) :
    vtolKruzhkovOp hnx fleet h t₀ V p = vtolKruzhkovStepFun fleet h t₀ ⇑V p := rfl

/-- Pointwise evaluation of `vtolKruzhkovIterLp`. -/
@[simp, grind =]
lemma vtolKruzhkovIterLp_apply {n_x N P : ℕ} (hnx : 0 < n_x) (fleet : VTOLFleet n_x N P)
    {h : ℝ} (hh : 0 ≤ h) (t₀ : ℝ) (m : ℕ) (p : ℕ × EuclideanSpace ℝ (Fin n_x)) :
    vtolKruzhkovIterLp hnx fleet hh t₀ m p = vtolKruzhkovIter fleet h t₀ m p := rfl

/-- **Contraction property** (`contractingWith_vtolKruzhkovOp`): for `0 < h`, `vtolKruzhkovOp` is
a Banach contraction with constant `Real.toNNReal (Real.exp (-h)) < 1`. -/
theorem contractingWith_vtolKruzhkovOp {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    ContractingWith (Real.toNNReal (Real.exp (-h))) (vtolKruzhkovOp hnx fleet h t₀) :=
  @Dynamics.contractingWith_kruzhkovOp (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h hh

/-- Fixed-point characterization of `vtolKruzhkovVal`. -/
theorem vtolKruzhkovVal_isFixedPt {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    vtolKruzhkovOp hnx fleet h t₀ (vtolKruzhkovVal hnx fleet hh t₀) =
      vtolKruzhkovVal hnx fleet hh t₀ :=
  @Dynamics.kruzhkovVal_isFixedPt (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h hh

/-- Fixed-point uniqueness of `vtolKruzhkovVal`. -/
theorem vtolKruzhkovVal_eq_of_isFixedPt {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ)
    {V : lp (fun _ : ℕ × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤}
    (hV : vtolKruzhkovOp hnx fleet h t₀ V = V) :
    V = vtolKruzhkovVal hnx fleet hh t₀ :=
  @Dynamics.kruzhkovVal_eq_of_isFixedPt (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    h hh V hV

/-- Pointwise monotonicity `v_h^m ≤ v_h^{m+1}` of clamped Kružkov iteration for `0 ≤ h`. -/
theorem vtolKruzhkovIter_mono {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 ≤ h) (t₀ : ℝ)
    (m : ℕ) (p : ℕ × EuclideanSpace ℝ (Fin n_x)) :
    vtolKruzhkovIter fleet h t₀ m p ≤ vtolKruzhkovIter fleet h t₀ (m + 1) p :=
  @Dynamics.kruzhkovIter_mono (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    h hh m p

/-- Geometric convergence rate `dist (v_h^m, v_h) ≤ (exp (-h))^m` for `0 < h`. -/
theorem dist_vtolKruzhkovIterLp_le {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) (m : ℕ) :
    dist (vtolKruzhkovIterLp hnx fleet hh.le t₀ m) (vtolKruzhkovVal hnx fleet hh t₀) ≤
      (Real.exp (-h)) ^ m :=
  @Dynamics.dist_kruzhkovIterLp_kruzhkovVal_le (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    h hh m

/-- Forward Kružkov identity: `v_h(t_k, x₀) = exp (-V_h(t_k, x₀))`. -/
theorem vtolKruzhkovVal_eq_kruzhkovTransform_reachCost {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) (k₀ : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    vtolKruzhkovVal hnx fleet hh t₀ (k₀, x₀) =
      Dynamics.kruzhkovTransform (vtolReachCost fleet h t₀ k₀ x₀) :=
  @Dynamics.kruzhkovVal_eq_kruzhkovTransform_reachCost (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    h hh k₀ x₀

/-- Inverse Kružkov backtransformation (`-ln (v_h)` / `⊤` at `0`): recovers exact `vtolReachCost`.
-/
theorem invKruzhkov_vtolKruzhkovVal_eq_reachCost {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) (k₀ : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    Dynamics.invKruzhkov (vtolKruzhkovVal hnx fleet hh t₀ (k₀, x₀)) =
      vtolReachCost fleet h t₀ k₀ x₀ :=
  @Dynamics.invKruzhkov_kruzhkovVal_eq_reachCost (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx)
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    h hh k₀ x₀

/-- Clamped three-branch Kružkov DP fixed-point equation (`manuscript.tex:436-442`) including the
`(ambient t_k)ᶜ ∪ obstaclesUnion t_k` zero branch under `IsPartitionedAt`. -/
theorem vtolKruzhkovVal_eq_threeBranch {n_x N P : ℕ} (hnx : 0 < n_x)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) (k₀ : ℕ)
    (hp : fleet.IsPartitionedAt (Scheduling.gridTime t₀ h k₀))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    (x₀ ∈ fleet.target → vtolKruzhkovVal hnx fleet hh t₀ (k₀, x₀) = 1) ∧
    (x₀ ∈ fleet.freeSpace (Scheduling.gridTime t₀ h k₀) →
      vtolKruzhkovVal hnx fleet hh t₀ (k₀, x₀) =
        sSup { r | ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1,
          r = Real.exp (-h) *
            vtolKruzhkovVal hnx fleet hh t₀ (k₀ + 1, vtolEulerStep h x₀ u) }) ∧
    (x₀ ∈ (fleet.ambient (Scheduling.gridTime t₀ h k₀))ᶜ ∪
        fleet.obstaclesUnion (Scheduling.gridTime t₀ h k₀) →
      vtolKruzhkovVal hnx fleet hh t₀ (k₀, x₀) = 0) := by
  have hfix := congrArg (fun V : lp (fun _ : ℕ × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ ↦
    V (k₀, x₀)) (vtolKruzhkovVal_isFixedPt hnx fleet hh t₀)
  rw [vtolKruzhkovOp_apply, vtolKruzhkovStepFun_def] at hfix
  refine ⟨fun hxT ↦ ?_, fun hxS ↦ ?_, fun hxO ↦ ?_⟩
  · rw [← hfix, Dynamics.kruzhkovStepFun_of_mem_target hxT]
  · have hxT : x₀ ∉ fleet.target := Set.disjoint_right.mp hp.2.2.1 hxS
    rw [← hfix, Dynamics.kruzhkovStepFun_of_mem_domain hxT hxS]
  · obtain ⟨hxT, hxS⟩ := (not_mem_target_and_freeSpace_iff_of_partitioned hp).mpr hxO
    rw [← hfix, Dynamics.kruzhkovStepFun_of_notMem hxT hxS]

end KruzhkovDP

/-! ### Finite reductions: periodic cycles and static-after-`tStar` domains -/

section FiniteReductions

/-- Periodicity of a `VTOLFleet` with global period `T`: all obstacles and the free space repeat
every `T` units of time. -/
def VTOLFleet.IsPeriodic {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (T : ℝ) : Prop :=
  (∀ (p : Fin P) (t : ℝ), fleet.obstacle p (t + T) = fleet.obstacle p t) ∧
    ∀ t : ℝ, fleet.freeSpace (t + T) = fleet.freeSpace t

/-- Definitional unfolding of `VTOLFleet.IsPeriodic`. -/
theorem VTOLFleet.isPeriodic_def {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (T : ℝ) :
    fleet.IsPeriodic T =
      ((∀ (p : Fin P) (t : ℝ), fleet.obstacle p (t + T) = fleet.obstacle p t) ∧
        ∀ t : ℝ, fleet.freeSpace (t + T) = fleet.freeSpace t) := rfl

/-- Equivalence characterization of `VTOLFleet.IsPeriodic`. -/
@[simp, grind =]
lemma VTOLFleet.isPeriodic_iff {n_x N P : ℕ} (fleet : VTOLFleet n_x N P) (T : ℝ) :
    fleet.IsPeriodic T ↔
      (∀ (p : Fin P) (t : ℝ), fleet.obstacle p (t + T) = fleet.obstacle p t) ∧
        ∀ t : ℝ, fleet.freeSpace (t + T) = fleet.freeSpace t := Iff.rfl

/-- Case 1 finite periodic Kružkov DP operator on `lp (fun _ : Fin K × E ↦ ℝ) ⊤` (`k = 0..K-1`,
wrapping `t_{K-1} ↦ t_0`). -/
noncomputable def vtolKruzhkovPeriodicOp {n_x N P K : ℕ} (hnx : 0 < n_x) (hK : 0 < K)
    (fleet : VTOLFleet n_x N P) (h t₀ : ℝ) :
    lp (fun _ : Fin K × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ →
      lp (fun _ : Fin K × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ :=
  @Dynamics.kruzhkovPeriodicStepOp (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx) K hK
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h

/-- Contraction property of `vtolKruzhkovPeriodicOp` for `0 < h`. -/
theorem contractingWith_vtolKruzhkovPeriodicOp {n_x N P K : ℕ} (hnx : 0 < n_x) (hK : 0 < K)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    ContractingWith (Real.toNNReal (Real.exp (-h)))
      (vtolKruzhkovPeriodicOp hnx hK fleet h t₀) :=
  @Dynamics.contractingWith_kruzhkovPeriodicStepOp (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx) K hK
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h hh

/-- Unique periodic fixed point on `Fin K × EuclideanSpace ℝ (Fin n_x)`. -/
noncomputable def vtolKruzhkovPeriodicVal {n_x N P K : ℕ} (hnx : 0 < n_x) (hK : 0 < K)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    lp (fun _ : Fin K × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ :=
  @Dynamics.kruzhkovPeriodicVal (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx) K hK
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h hh

/-- **Case 1 periodic equivalence theorem**: if `fleet.IsPeriodic T` and `(K : ℝ) * h = T`, then
the `K`-cycle fixed point `vtolKruzhkovPeriodicVal` agrees everywhere with `vtolKruzhkovVal`. -/
theorem vtolKruzhkovPeriodicVal_eq_kruzhkovVal {n_x N P K : ℕ} (hnx : 0 < n_x) (hK : 0 < K)
    {fleet : VTOLFleet n_x N P} {T h : ℝ} (hper : fleet.IsPeriodic T)
    (hKh : (K : ℝ) * h = T) (hh : 0 < h) (t₀ : ℝ)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin n_x)) :
    vtolKruzhkovPeriodicVal hnx hK fleet hh t₀ (k, x) =
      vtolKruzhkovVal hnx fleet hh t₀ (k.val, x) := by
  have hdom : ∀ m : ℕ,
      fleet.freeSpace (Scheduling.gridTime t₀ h (m + K)) =
        fleet.freeSpace (Scheduling.gridTime t₀ h m) := fun m ↦ by
    have htime : Scheduling.gridTime t₀ h (m + K) = Scheduling.gridTime t₀ h m + T := by
      simp only [Scheduling.gridTime_def, Nat.cast_add]
      rw [add_mul, hKh, add_assoc]
    rw [htime, hper.2]
  exact @Dynamics.kruzhkovPeriodicVal_eq_kruzhkovVal (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx) K hK
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    hdom h hh k x

/-- Case 2 finite static-tail Kružkov DP operator on `lp (fun _ : Fin (K + 1) × E ↦ ℝ) ⊤`,
advancing `k < K ↦ k + 1` and clamping `K ↦ K`. -/
noncomputable def vtolKruzhkovStaticOp {n_x N P : ℕ} (hnx : 0 < n_x) (K : ℕ)
    (fleet : VTOLFleet n_x N P) (h t₀ : ℝ) :
    lp (fun _ : Fin (K + 1) × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ →
      lp (fun _ : Fin (K + 1) × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ :=
  @Dynamics.kruzhkovStaticStepOp (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx) K
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h

/-- Contraction property of `vtolKruzhkovStaticOp` for `0 < h`. -/
theorem contractingWith_vtolKruzhkovStaticOp {n_x N P : ℕ} (hnx : 0 < n_x) (K : ℕ)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    ContractingWith (Real.toNNReal (Real.exp (-h)))
      (vtolKruzhkovStaticOp hnx K fleet h t₀) :=
  @Dynamics.contractingWith_kruzhkovStaticStepOp (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx) K
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h hh

/-- Unique static-tail fixed point on `Fin (K + 1) × EuclideanSpace ℝ (Fin n_x)`. -/
noncomputable def vtolKruzhkovStaticVal {n_x N P : ℕ} (hnx : 0 < n_x) (K : ℕ)
    (fleet : VTOLFleet n_x N P) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    lp (fun _ : Fin (K + 1) × EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ :=
  @Dynamics.kruzhkovStaticVal (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx) K
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k)) h hh

/-- **Case 2 static-tail equivalence theorem**: if `fleet.IsStaticAfterTStar` and
`fleet.tStar ≤ t₀ + (K : ℝ) * h`, then `vtolKruzhkovStaticVal` equals `vtolKruzhkovVal` at all
grid nodes `k : Fin (K + 1)`. -/
theorem vtolKruzhkovStaticVal_eq_kruzhkovVal {n_x N P : ℕ} (hnx : 0 < n_x) (K : ℕ)
    {fleet : VTOLFleet n_x N P} {h t₀ : ℝ} (hstat : fleet.IsStaticAfterTStar)
    (hh : 0 < h) (hK : fleet.tStar ≤ t₀ + (K : ℝ) * h)
    (k : Fin (K + 1)) (x : EuclideanSpace ℝ (Fin n_x)) :
    vtolKruzhkovStaticVal hnx K fleet hh t₀ (k, x) =
      vtolKruzhkovVal hnx fleet hh t₀ (k.val, x) := by
  have hdom : ∀ m ≥ K,
      fleet.freeSpace (Scheduling.gridTime t₀ h m) =
        fleet.freeSpace (Scheduling.gridTime t₀ h K) := fun m hm ↦ by
    have hm_t : fleet.tStar ≤ Scheduling.gridTime t₀ h m := by
      rw [Scheduling.gridTime_def]
      have hm_le : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith [mul_le_mul_of_nonneg_right hm_le hh.le]
    have hK_t : fleet.tStar ≤ Scheduling.gridTime t₀ h K := by
      simpa only [Scheduling.gridTime_def] using hK
    rw [hstat.2 _ hm_t, hstat.2 _ hK_t]
  exact @Dynamics.kruzhkovStaticVal_eq_kruzhkovVal (EuclideanSpace ℝ (Fin n_x))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1) (nonempty_vtolUnitSphere hnx) K
    (vtolEulerStep h) fleet.target (fun k ↦ fleet.freeSpace (Scheduling.gridTime t₀ h k))
    hdom h hh k x

/-- For any tail index `k ≥ K`, `vtolKruzhkovVal` agrees with `vtolKruzhkovStaticVal (Fin.last K)`
once `fleet.IsStaticAfterTStar` holds and `fleet.tStar ≤ t₀ + (K : ℝ) * h`. -/
theorem vtolKruzhkovVal_eq_staticLast {n_x N P : ℕ} (hnx : 0 < n_x) (K : ℕ)
    {fleet : VTOLFleet n_x N P} {h t₀ : ℝ} (hstat : fleet.IsStaticAfterTStar)
    (hh : 0 < h) (hK : fleet.tStar ≤ t₀ + (K : ℝ) * h)
    {k : ℕ} (hk : K ≤ k) (x : EuclideanSpace ℝ (Fin n_x)) :
    vtolKruzhkovVal hnx fleet hh t₀ (k, x) =
      vtolKruzhkovStaticVal hnx K fleet hh t₀ (Fin.last K, x) := by
  have hreach : vtolReachCost fleet h t₀ k x = vtolReachCost fleet h t₀ K x := by
    have heq_reach : ∀ (m : ℕ) (u : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1),
        Dynamics.IsReachInSteps (vtolEulerStep h) fleet.target
            (fun j ↦ fleet.freeSpace (Scheduling.gridTime t₀ h j)) k x u m ↔
          Dynamics.IsReachInSteps (vtolEulerStep h) fleet.target
            (fun j ↦ fleet.freeSpace (Scheduling.gridTime t₀ h j)) K x u m := fun m u ↦ by
      simp only [Dynamics.isReachInSteps_iff]
      refine and_congr (forall₂_congr fun j _ ↦ ?_) Iff.rfl
      have htk : fleet.tStar ≤ Scheduling.gridTime t₀ h (k + j) := by
        rw [Scheduling.gridTime_def]
        have hle : (K : ℝ) ≤ ((k + j : ℕ) : ℝ) :=
          Nat.cast_le.mpr (hk.trans (Nat.le_add_right _ _))
        linarith [mul_le_mul_of_nonneg_right hle hh.le]
      have htK : fleet.tStar ≤ Scheduling.gridTime t₀ h (K + j) := by
        rw [Scheduling.gridTime_def]
        have hle : (K : ℝ) ≤ ((K + j : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
        linarith [mul_le_mul_of_nonneg_right hle hh.le]
      rw [hstat.2 _ htk, hstat.2 _ htK]
    simp only [vtolReachCost_apply, Dynamics.reachCost_def]
    refine iInf_congr fun u ↦ iInf_congr fun m ↦ ?_
    exact iInf_congr_Prop (heq_reach m u) fun _ ↦ rfl
  rw [vtolKruzhkovVal_eq_kruzhkovTransform_reachCost hnx fleet hh t₀ k x, hreach,
    ← vtolKruzhkovVal_eq_kruzhkovTransform_reachCost hnx fleet hh t₀ K x]
  simpa only [Fin.val_last] using
    (vtolKruzhkovStaticVal_eq_kruzhkovVal hnx K hstat hh hK (Fin.last K) x).symm

end FiniteReductions

/-! ### Non-vacuity periodic and static-after-`tStar` Kružkov witnesses -/

section Witnesses

private noncomputable def perObsCenter (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if Int.floor t % 2 = 0 then WithLp.toLp 2 ![-10, 0] else WithLp.toLp 2 ![-10, 2]

private noncomputable def perWitnessFleet : VTOLFleet 2 1 1 where
  target := Metric.closedBall 0 1
  obstacle _ t := Metric.ball (perObsCenter t) 1
  freeSpace t := Metric.closedBall 0 20 \ (Metric.closedBall 0 1 ∪ Metric.ball (perObsCenter t) 1)
  ambient _ := Metric.closedBall 0 20
  initPos _ := WithLp.toLp 2 ![3 / 2, 0]
  velocity := 1
  tMin _ := 0
  tMax _ := 4
  alpha := 1
  bigM := 10
  tStar := 2

private noncomputable def statObsCenter (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-10 - min (max t 0) 2, 0]

private noncomputable def statWitnessFleet : VTOLFleet 2 1 1 where
  target := Metric.closedBall 0 1
  obstacle _ t := Metric.ball (statObsCenter t) 1
  freeSpace t := Metric.closedBall 0 20 \ (Metric.closedBall 0 1 ∪ Metric.ball (statObsCenter t) 1)
  ambient _ := Metric.closedBall 0 20
  initPos _ := WithLp.toLp 2 ![3 / 2, 0]
  velocity := 1
  tMin _ := 0
  tMax _ := 4
  alpha := 1
  bigM := 10
  tStar := 2

private lemma witnessBall_norm_bounds {c : EuclideanSpace ℝ (Fin 2)}
    (hc1 : 3 < ‖c‖) (hc2 : ‖c‖ < 19) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.ball c 1) :
    2 < ‖y‖ ∧ ‖y‖ ≤ 20 := by
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h1 : ‖c‖ ≤ ‖c - y‖ + ‖y‖ := by
    simpa [sub_add_cancel] using norm_add_le (c - y) y
  rw [norm_sub_rev] at h1
  have h2 : ‖y‖ ≤ ‖y - c‖ + ‖c‖ := by
    simpa [sub_add_cancel] using norm_add_le (y - c) c
  exact ⟨by linarith, by linarith⟩

private lemma perObsCenter_norm (t : ℝ) : 3 < ‖perObsCenter t‖ ∧ ‖perObsCenter t‖ < 19 := by
  dsimp only [perObsCenter]
  split_ifs
  · have hnorm : ‖WithLp.toLp 2 ![-10, (0 : ℝ)]‖ = 10 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.sqrt_sq]
    rw [hnorm]; norm_num
  · have hnorm : ‖WithLp.toLp 2 ![-10, (2 : ℝ)]‖ = Real.sqrt 104 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]; norm_num
    rw [hnorm]
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma statObsCenter_norm (t : ℝ) : 3 < ‖statObsCenter t‖ ∧ ‖statObsCenter t‖ < 19 := by
  have hclamp : 0 ≤ min (max t 0) 2 ∧ min (max t 0) 2 ≤ 2 :=
    ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
  have hnorm : ‖statObsCenter t‖ = 10 + min (max t 0) 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [statObsCenter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [show (-10 - min (max t 0) 2) ^ 2 = (10 + min (max t 0) 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith [hclamp.1])]
  rw [hnorm]
  exact ⟨by linarith [hclamp.1], by linarith [hclamp.2]⟩

private lemma annulus_ball_isPartitioned (c : EuclideanSpace ℝ (Fin 2))
    (hc : 3 < ‖c‖ ∧ ‖c‖ < 19) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 20 =
      Metric.closedBall 0 1 ∪ Metric.ball c 1 ∪
        (Metric.closedBall 0 20 \ (Metric.closedBall 0 1 ∪ Metric.ball c 1)) ∧
    Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (Metric.ball c 1) ∧
    Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (Metric.closedBall 0 20 \ (Metric.closedBall 0 1 ∪ Metric.ball c 1)) ∧
    Disjoint (Metric.ball c 1)
      (Metric.closedBall 0 20 \ (Metric.closedBall 0 1 ∪ Metric.ball c 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      by_cases hyU : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪ Metric.ball c 1
      · exact Or.inl hyU
      · exact Or.inr ⟨hy, hyU⟩
    · rintro ((hy1 | hyB) | ⟨hy, _⟩)
      · exact (Metric.mem_closedBall.mp hy1).trans (by norm_num)
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (witnessBall_norm_bounds hc.1 hc.2 hyB).2
      · exact hy
  · rw [Set.disjoint_left]
    intro y hy1 hyB
    rw [Metric.mem_closedBall, dist_zero_right] at hy1
    have hgt := (witnessBall_norm_bounds hc.1 hc.2 hyB).1
    linarith
  · rw [Set.disjoint_left]
    intro y hy1 hyS
    exact hyS.2 (Or.inl hy1)
  · rw [Set.disjoint_left]
    intro y hyB hyS
    exact hyS.2 (Or.inr hyB)

private lemma reachCost_y1_eq {ΩS : ℕ → Set (EuclideanSpace ℝ (Fin 2))}
    (hfree : ∀ k, WithLp.toLp 2 ![3 / 2, (0 : ℝ)] ∈ ΩS k) :
    Dynamics.reachCost (vtolEulerStep 1) (Metric.closedBall 0 1) ΩS 1 0
        (WithLp.toLp 2 ![3 / 2, 0]) = 1 := by
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
  let u₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨WithLp.toLp 2 ![-1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]⟩
  have hy₁_not_T : y₁ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [y₁, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [not_le, Real.lt_sqrt (by norm_num)]
    norm_num
  have hstep_T : vtolEulerStep 1 y₁ u₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [vtolEulerStep_apply, y₁, u₁, one_smul, PiLp.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_le_iff]
    norm_num
  have hreach1 : Dynamics.IsReachInSteps (vtolEulerStep 1) (Metric.closedBall 0 1) ΩS
      0 y₁ (fun _ ↦ u₁) 1 := by
    rw [Dynamics.isReachInSteps_succ_iff, Dynamics.isReachInSteps_zero_iff]
    exact ⟨hfree 0, hstep_T⟩
  refine le_antisymm ?_ ?_
  · exact (Dynamics.reachCost_le hreach1).trans_eq (by simp)
  · rw [Dynamics.reachCost_def]
    refine le_iInf fun u ↦ le_iInf fun m ↦ le_iInf fun hm ↦ ?_
    cases m with
    | zero =>
      rw [Dynamics.isReachInSteps_zero_iff] at hm
      exact absurd hm hy₁_not_T
    | succ n =>
      rw [ENNReal.ofReal_one, mul_one]
      exact mod_cast Nat.succ_pos n

/-- **Non-vacuity periodic and static-after-`tStar` Kružkov witnesses**: constructs concrete 2D
periodic (`T = 2, K = 2, h = 1`) and static-after-`tStar` (`tStar = 2, K = 3, h = 1`)
`VTOLFleet` systems satisfying `IsPartitionedAt`, verifying both finite reductions against
`vtolKruzhkovVal`, and exhibiting exact target (`1`), 1-step free (`exp (-1)`), and obstacle (`0`)
Kružkov values together with `invKruzhkov` recovery. -/
theorem vtolKruzhkov_periodic_and_static_witness :
    let y₀ : EuclideanSpace ℝ (Fin 2) := 0
    let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
    let yObs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-10, 0]
    have h2 : (0 : ℕ) < 2 := by norm_num
    have hK2 : (0 : ℕ) < 2 := by norm_num
    have h1 : (0 : ℝ) < 1 := by norm_num
    ∃ (perFleet statFleet : VTOLFleet 2 1 1),
      perFleet.IsPeriodic 2 ∧
      perFleet.obstacle 0 0 ≠ perFleet.obstacle 0 1 ∧
      (∀ t, perFleet.IsPartitionedAt t) ∧
      (∀ (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
        vtolKruzhkovPeriodicVal h2 hK2 perFleet h1 0 (k, x) =
          vtolKruzhkovVal h2 perFleet h1 0 (k.val, x)) ∧
      vtolKruzhkovPeriodicVal h2 hK2 perFleet h1 0 (0, y₀) = 1 ∧
      vtolKruzhkovPeriodicVal h2 hK2 perFleet h1 0 (0, y₁) = Real.exp (-1) ∧
      vtolKruzhkovPeriodicVal h2 hK2 perFleet h1 0 (0, yObs) = 0 ∧
      Dynamics.invKruzhkov (vtolKruzhkovPeriodicVal h2 hK2 perFleet h1 0 (0, y₁)) = 1 ∧
      statFleet.IsStaticAfterTStar ∧
      statFleet.tStar = 2 ∧
      statFleet.obstacle 0 0 ≠ statFleet.obstacle 0 2 ∧
      (∀ t, statFleet.IsPartitionedAt t) ∧
      (∀ (k : Fin 4) (x : EuclideanSpace ℝ (Fin 2)),
        vtolKruzhkovStaticVal h2 3 statFleet h1 0 (k, x) =
          vtolKruzhkovVal h2 statFleet h1 0 (k.val, x)) ∧
      (∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)), 3 ≤ k →
        vtolKruzhkovVal h2 statFleet h1 0 (k, x) =
          vtolKruzhkovStaticVal h2 3 statFleet h1 0 (Fin.last 3, x)) ∧
      vtolKruzhkovStaticVal h2 3 statFleet h1 0 (0, y₀) = 1 ∧
      vtolKruzhkovStaticVal h2 3 statFleet h1 0 (0, y₁) = Real.exp (-1) ∧
      vtolKruzhkovStaticVal h2 3 statFleet h1 0 (0, yObs) = 0 := by
  intro y₀ y₁ yObs h2 hK2 h1
  have hper : perWitnessFleet.IsPeriodic 2 := by
    have hfl : ∀ t : ℝ, Int.floor (t + 2) % 2 = Int.floor t % 2 := fun t ↦ by
      rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast]
      omega
    refine ⟨fun p t ↦ ?_, fun t ↦ ?_⟩
    · simp only [perWitnessFleet, perObsCenter, hfl t]
    · simp only [perWitnessFleet, perObsCenter, hfl t]
  have hper_ne : perWitnessFleet.obstacle 0 0 ≠ perWitnessFleet.obstacle 0 1 := by
    intro heq
    have hmem : WithLp.toLp 2 ![-10, (0 : ℝ)] ∈ perWitnessFleet.obstacle 0 0 := by
      simp [perWitnessFleet, perObsCenter]
    rw [heq] at hmem
    simp only [perWitnessFleet, perObsCenter, Int.floor_one, Int.one_emod_two, one_ne_zero,
      ↓reduceIte, Metric.mem_ball, dist_eq_norm] at hmem
    have hnorm : ‖WithLp.toLp 2 ![-10, (0 : ℝ)] - WithLp.toLp 2 ![-10, (2 : ℝ)]‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.sqrt_sq]
    linarith
  have hper_part : ∀ t, perWitnessFleet.IsPartitionedAt t := fun t ↦ by
    rw [VTOLFleet.isPartitionedAt_iff, VTOLFleet.obstaclesUnion_apply]
    have hobs : (⋃ p : Fin 1, perWitnessFleet.obstacle p t) = Metric.ball (perObsCenter t) 1 := by
      ext y; simp [perWitnessFleet]
    rw [hobs]
    exact annulus_ball_isPartitioned (perObsCenter t) (perObsCenter_norm t)
  have hstat : statWitnessFleet.IsStaticAfterTStar := by
    have hc : ∀ t : ℝ, 2 ≤ t → statObsCenter t = statObsCenter 2 := fun t ht ↦ by
      have hm : min (max t 0) 2 = 2 := min_eq_right (le_max_of_le_left ht)
      have hm2 : min (max (2 : ℝ) 0) 2 = 2 := min_eq_right (le_max_of_le_left le_rfl)
      simp only [statObsCenter, hm, hm2]
    refine ⟨fun _ t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [statWitnessFleet, hc t ht]
    · simp only [statWitnessFleet, hc t ht]
  have hstat_ne : statWitnessFleet.obstacle 0 0 ≠ statWitnessFleet.obstacle 0 2 := by
    intro heq
    have hmem : statObsCenter 0 ∈ statWitnessFleet.obstacle 0 0 := by
      simp [statWitnessFleet]
    rw [heq] at hmem
    simp only [statWitnessFleet, Metric.mem_ball, dist_eq_norm] at hmem
    have hnorm : ‖statObsCenter 0 - statObsCenter 2‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [statObsCenter, Fin.sum_univ_two, Real.sqrt_sq]
    linarith
  have hstat_part : ∀ t, statWitnessFleet.IsPartitionedAt t := fun t ↦ by
    rw [VTOLFleet.isPartitionedAt_iff, VTOLFleet.obstaclesUnion_apply]
    have hobs : (⋃ p : Fin 1, statWitnessFleet.obstacle p t) =
        Metric.ball (statObsCenter t) 1 := by
      ext y; simp [statWitnessFleet]
    rw [hobs]
    exact annulus_ball_isPartitioned (statObsCenter t) (statObsCenter_norm t)
  have hper_eq := vtolKruzhkovPeriodicVal_eq_kruzhkovVal h2 hK2 hper (by norm_num) h1 0
  have hK_bd : statWitnessFleet.tStar ≤ 0 + (3 : ℝ) * 1 := by
    change (2 : ℝ) ≤ 0 + 3 * 1; norm_num
  have hstat_eq := vtolKruzhkovStaticVal_eq_kruzhkovVal h2 3 hstat h1 hK_bd
  have hy₁_norm : ‖y₁‖ = 3 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [y₁, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq (by norm_num)]
  have hy₁_free : ∀ (c : EuclideanSpace ℝ (Fin 2)), (3 < ‖c‖ ∧ ‖c‖ < 19) →
      y₁ ∈ Metric.closedBall 0 20 \ (Metric.closedBall 0 1 ∪ Metric.ball c 1) := fun c hc ↦ by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hy₁_norm]; norm_num
    · rintro (h1' | hB)
      · rw [Metric.mem_closedBall, dist_zero_right, hy₁_norm] at h1'; norm_num at h1'
      · have hgt := (witnessBall_norm_bounds hc.1 hc.2 hB).1
        linarith
  have hreach_per_y1 : vtolReachCost perWitnessFleet 1 0 0 y₁ = 1 :=
    reachCost_y1_eq fun k ↦ hy₁_free _ (perObsCenter_norm _)
  have hreach_stat_y1 : vtolReachCost statWitnessFleet 1 0 0 y₁ = 1 :=
    reachCost_y1_eq fun k ↦ hy₁_free _ (statObsCenter_norm _)
  have hyObs_per : yObs ∈ (perWitnessFleet.ambient 0)ᶜ ∪ perWitnessFleet.obstaclesUnion 0 := by
    right
    rw [VTOLFleet.obstaclesUnion_apply]
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    simp [perWitnessFleet, perObsCenter, yObs]
  have hyObs_stat :
      yObs ∈ (statWitnessFleet.ambient 0)ᶜ ∪ statWitnessFleet.obstaclesUnion 0 := by
    right
    rw [VTOLFleet.obstaclesUnion_apply]
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    simp [statWitnessFleet, statObsCenter, yObs]
  have hy₀_per : vtolKruzhkovPeriodicVal h2 hK2 perWitnessFleet h1 0 (0, y₀) = 1 := by
    rw [hper_eq 0 y₀, Fin.val_zero,
      vtolKruzhkovVal_eq_kruzhkovTransform_reachCost h2 perWitnessFleet h1 0 0 y₀,
      vtolReachCost_of_mem_target h2 perWitnessFleet 1 0 0 (by simp [perWitnessFleet, y₀]),
      Dynamics.kruzhkovTransform_zero]
  have hy₁_per :
      vtolKruzhkovPeriodicVal h2 hK2 perWitnessFleet h1 0 (0, y₁) = Real.exp (-1) := by
    rw [hper_eq 0 y₁, Fin.val_zero,
      vtolKruzhkovVal_eq_kruzhkovTransform_reachCost h2 perWitnessFleet h1 0 0 y₁,
      hreach_per_y1, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
      Dynamics.kruzhkovTransform_ofReal zero_le_one]
  have hyObs_per_val : vtolKruzhkovPeriodicVal h2 hK2 perWitnessFleet h1 0 (0, yObs) = 0 := by
    have hyObs_per0 : yObs ∈ (perWitnessFleet.ambient (Scheduling.gridTime 0 1 0))ᶜ ∪
        perWitnessFleet.obstaclesUnion (Scheduling.gridTime 0 1 0) := by
      simpa only [Scheduling.gridTime_def, Nat.cast_zero, zero_mul, add_zero] using hyObs_per
    rw [hper_eq 0 yObs, Fin.val_zero,
      vtolKruzhkovVal_eq_kruzhkovTransform_reachCost h2 perWitnessFleet h1 0 0 yObs,
      vtolReachCost_of_notMem_safe perWitnessFleet 1 0 0 (hper_part _) hyObs_per0,
      Dynamics.kruzhkovTransform_top]
  have hy₁_inv :
      Dynamics.invKruzhkov (vtolKruzhkovPeriodicVal h2 hK2 perWitnessFleet h1 0 (0, y₁)) = 1 := by
    rw [hper_eq 0 y₁, Fin.val_zero,
      invKruzhkov_vtolKruzhkovVal_eq_reachCost h2 perWitnessFleet h1 0 0 y₁,
      hreach_per_y1]
  have hy₀_stat : vtolKruzhkovStaticVal h2 3 statWitnessFleet h1 0 (0, y₀) = 1 := by
    rw [hstat_eq 0 y₀, Fin.val_zero,
      vtolKruzhkovVal_eq_kruzhkovTransform_reachCost h2 statWitnessFleet h1 0 0 y₀,
      vtolReachCost_of_mem_target h2 statWitnessFleet 1 0 0 (by simp [statWitnessFleet, y₀]),
      Dynamics.kruzhkovTransform_zero]
  have hy₁_stat :
      vtolKruzhkovStaticVal h2 3 statWitnessFleet h1 0 (0, y₁) = Real.exp (-1) := by
    rw [hstat_eq 0 y₁, Fin.val_zero,
      vtolKruzhkovVal_eq_kruzhkovTransform_reachCost h2 statWitnessFleet h1 0 0 y₁,
      hreach_stat_y1, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
      Dynamics.kruzhkovTransform_ofReal zero_le_one]
  have hyObs_stat_val : vtolKruzhkovStaticVal h2 3 statWitnessFleet h1 0 (0, yObs) = 0 := by
    have hyObs_stat0 : yObs ∈ (statWitnessFleet.ambient (Scheduling.gridTime 0 1 0))ᶜ ∪
        statWitnessFleet.obstaclesUnion (Scheduling.gridTime 0 1 0) := by
      simpa only [Scheduling.gridTime_def, Nat.cast_zero, zero_mul, add_zero] using hyObs_stat
    rw [hstat_eq 0 yObs, Fin.val_zero,
      vtolKruzhkovVal_eq_kruzhkovTransform_reachCost h2 statWitnessFleet h1 0 0 yObs,
      vtolReachCost_of_notMem_safe statWitnessFleet 1 0 0 (hstat_part _) hyObs_stat0,
      Dynamics.kruzhkovTransform_top]
  refine ⟨perWitnessFleet, statWitnessFleet, hper, hper_ne, hper_part, hper_eq, hy₀_per, hy₁_per,
    hyObs_per_val, hy₁_inv, hstat, rfl, hstat_ne, hstat_part, hstat_eq, fun k x hk ↦
      vtolKruzhkovVal_eq_staticLast h2 3 hstat h1 hK_bd hk x,
    hy₀_stat, hy₁_stat, hyObs_stat_val⟩

end Witnesses

end Papers.arxiv_2303_03351
