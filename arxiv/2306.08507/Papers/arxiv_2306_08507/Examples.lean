module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis D. Leonidas, Alexander Dukakis,
   Benjamin Tan, Dimitris G. Angelakis, "Qubit efficient quantum algorithms for the vehicle
   routing problem on NISQ processors", arXiv:2306.08507, https://arxiv.org/abs/2306.08507.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2306_08507.IsingAndAlgorithms
public import Papers.arxiv_2306_08507.MinimalEncoding
public import Papers.arxiv_2306_08507.VRPTW

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Toy Example (Fig. 1) and Non-Vacuity Witnesses

Formalizes the 14-destination, 4-route VRPTW toy example from Section 2 (`main.tex:130-138`,
Fig. 1 `fig:fig_new`), together with its exact 3-qubit minimal-encoding optimal state
`|ψ⟩ = (1/2) (|1⟩|00⟩ + |1⟩|01⟩ + |1⟩|10⟩ + |1⟩|11⟩)`, and provides unconditional non-degenerate
joint-hypothesis witnesses exercising every headline theorem across `VRPTW`, `IsingAndAlgorithms`,
and `MinimalEncoding`.

## Main definitions

* `Papers.arxiv_2306_08507.fourRouteToyInstance`, `fourRouteToyRoutes`,
  `fourRouteToyMinState`: the 14-customer, 4-route VRPTW instance and 3-qubit minimal-encoding
  optimal state of Fig. 1 (`main.tex:130-137`).
* `Papers.arxiv_2306_08507.twoCustThreeRouteInstance`, `twoCustThreeRouteRoutes`: a
  non-degenerate 2-customer, 3-route VRPTW instance with multiple feasible solutions of distinct
  costs and vehicle counts.

## Main results

* `Papers.arxiv_2306_08507.fourRouteToy_all_valid`: all 4 routes satisfy arc and time-window
  validity.
* `Papers.arxiv_2306_08507.fourRouteToy_feasible_iff`: `(1, 1, 1, 1)` is the unique feasible
  (and optimal) VRPTW solution (`main.tex:130`).
* `Papers.arxiv_2306_08507.fourRouteToy_minimal_encoding_optimal`: verifies unit normalization,
  projector expectations `⟨P_k⟩ = ⟨P_k^1⟩ = 1/4`, exact minimal-encoding QUBO optimality, and
  `C_norm = 0` on 3 qubits (`main.tex:135`).
* `Papers.arxiv_2306_08507.twoCustThreeRoute_joint_witness`: unconditional non-degenerate
  witness jointly satisfying VRPTW validity, multiple feasible solutions, strict spectral gap,
  Ising ground-state uniqueness, and minimal-encoding cost optimality.
-/

public section

namespace Papers.arxiv_2306_08507

open Finset Matrix Cslib.BitString Cslib.Quantum

/-! ### Fig. 1 (`main.tex:130-138`): 14-Destination, 4-Route Toy Example -/

/-- The 14-destination VRPTW instance for Fig. 1 (`main.tex:130-137`): complete directed network
on depot `none` and `14` customers `Fin 14`, unit arc cost and unit travel time, and time window
`[0, 10]` at every customer. -/
def fourRouteToyInstance : VRPTWInstance (Fin 14) where
  graph := ⊤
  arcCost _ _ := 1
  travelTime _ _ := 1
  earliest _ := 0
  latest _ := 10

/-- Four disjoint valid routes partitioning the `14` destinations (`4 + 4 + 3 + 3 = 14`), each
starting and ending at the depot `none` (Fig. 1, `main.tex:130`). -/
def fourRouteToyRoutes : Fin 4 → List (Option (Fin 14))
  | ⟨0, _⟩ => [none, some 0, some 1, some 2, some 3, none]
  | ⟨1, _⟩ => [none, some 4, some 5, some 6, some 7, none]
  | ⟨2, _⟩ => [none, some 8, some 9, some 10, none]
  | ⟨3, _⟩ => [none, some 11, some 12, some 13, none]

/-- Route costs `c_r` of the four routes in the Fig. 1 toy example (`5, 5, 4, 4`). -/
def fourRouteToyCosts : Fin 4 → ℝ :=
  fun r => routeCost fourRouteToyInstance (fourRouteToyRoutes r)

/-- All four routes in the Fig. 1 toy example are valid (`main.tex:130`). -/
theorem fourRouteToy_all_valid :
    ∀ r : Fin 4, IsValidRoute fourRouteToyInstance (fourRouteToyRoutes r) := by
  intro r
  rw [isValidRoute_iff]
  fin_cases r <;>
    simp [fourRouteToyRoutes, fourRouteToyInstance, stepArrival_eq] <;>
    norm_num

/-- Exact route costs `(5, 5, 4, 4)` and sum `∑ |c_r| = 18` for the Fig. 1 toy example. -/
theorem fourRouteToy_costs :
    fourRouteToyCosts 0 = 5 ∧ fourRouteToyCosts 1 = 5 ∧
      fourRouteToyCosts 2 = 4 ∧ fourRouteToyCosts 3 = 4 ∧
      ∑ r : Fin 4, |fourRouteToyCosts r| = 18 := by
  have h0 : fourRouteToyCosts 0 = 5 := by
    simp [fourRouteToyCosts, fourRouteToyRoutes, fourRouteToyInstance]; norm_num
  have h1 : fourRouteToyCosts 1 = 5 := by
    simp [fourRouteToyCosts, fourRouteToyRoutes, fourRouteToyInstance]; norm_num
  have h2 : fourRouteToyCosts 2 = 4 := by
    simp [fourRouteToyCosts, fourRouteToyRoutes, fourRouteToyInstance]; norm_num
  have h3 : fourRouteToyCosts 3 = 4 := by
    simp [fourRouteToyCosts, fourRouteToyRoutes, fourRouteToyInstance]; norm_num
  refine ⟨h0, h1, h2, h3, ?_⟩
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num

private theorem fourRouteToy_inc (i : Fin 14) :
    (∑ r : Fin 4, incidenceMatrix fourRouteToyRoutes i r *
      bitVal ℝ ((fun _ : Fin 4 => true) r)) = 1 := by
  rw [Fin.sum_univ_four]
  simp only [incidenceMatrix_apply, nodeIncidence_eq_ite, bitVal_true, mul_one]
  fin_cases i <;> simp [fourRouteToyRoutes]

/-- Unique feasibility (`main.tex:130`): in the 14-destination, 4-route toy example, `x = (1,1,1,1)`
is the unique feasible (and hence unique optimal) VRPTW solution. -/
theorem fourRouteToy_feasible_iff (x : Fin 4 → Bool) :
    IsVRPTWFeasible (incidenceMatrix fourRouteToyRoutes) x ↔ x = fun _ => true := by
  rw [isVRPTWFeasible_iff]
  constructor
  · intro hfeas
    funext r
    have checkCust : ∀ (i : Fin 14) (r₀ : Fin 4),
        (∀ r' : Fin 4, incidenceMatrix fourRouteToyRoutes i r' = if r' = r₀ then 1 else 0) →
        x r₀ = true := by
      intro i r₀ hrow
      have hi := hfeas i
      simp_rw [hrow] at hi
      rw [Finset.sum_eq_single r₀ (fun r' _ hr' => by simp [hr']) (by simp)] at hi
      simp only [↓reduceIte, one_mul] at hi
      cases hx : x r₀
      · simp [hx, bitVal_false] at hi
      · rfl
    fin_cases r
    · exact checkCust 0 0 fun r' => by
        simp only [incidenceMatrix_apply, nodeIncidence_eq_ite]
        fin_cases r' <;> simp [fourRouteToyRoutes]
    · exact checkCust 4 1 fun r' => by
        simp only [incidenceMatrix_apply, nodeIncidence_eq_ite]
        fin_cases r' <;> simp [fourRouteToyRoutes]
    · exact checkCust 8 2 fun r' => by
        simp only [incidenceMatrix_apply, nodeIncidence_eq_ite]
        fin_cases r' <;> simp [fourRouteToyRoutes]
    · exact checkCust 11 3 fun r' => by
        simp only [incidenceMatrix_apply, nodeIncidence_eq_ite]
        fin_cases r' <;> simp [fourRouteToyRoutes]
  · intro hx
    subst hx
    exact fourRouteToy_inc

/-- The exact 3-qubit minimal-encoding optimal quantum state from Fig. 1 (`main.tex:135`):
`|ψ⟩ = (1/2) (|1⟩|00⟩ + |1⟩|01⟩ + |1⟩|10⟩ + |1⟩|11⟩)` on `Bool × (Fin 2 → Bool)`. -/
noncomputable def fourRouteToyMinState :
    EuclideanSpace ℂ (Bool × (Fin (Nat.clog 2 4) → Bool)) :=
  minEncodingState (fun _ : Fin 4 => (1 / 2 : ℂ)) (fun _ => 0) (fun _ => 1)
    (registerKet (n_c := 4))

/-- Complete verification of Fig. 1 (`main.tex:130-137`): with `ρ = 19 > 18 = ∑ |c_r|`,
`minimalEncodingQubits 4 = 3`, `fourRouteToyMinState` has unit norm, projector expectations
`⟨P_k⟩ = ⟨P_k^1⟩ = 1/4`, achieves the unique minimum QUBO cost `quboCost A (1,1,1,1)`, and has
`normalizedCost = 0` relative to `C_min < C_max`. -/
theorem fourRouteToy_minimal_encoding_optimal :
    let δ := incidenceMatrix fourRouteToyRoutes
    let A := vrptwQuboMatrix fourRouteToyCosts δ 19
    let xStar : Fin 4 → Bool := fun _ => true
    let xZero : Fin 4 → Bool := fun _ => false
    minimalEncodingQubits 4 = 3 ∧
      ‖fourRouteToyMinState‖ = 1 ∧
      (∀ k : Fin 4,
        inner ℂ fourRouteToyMinState
            (toEuclideanCLM (n := Bool × (Fin (Nat.clog 2 4) → Bool)) (𝕜 := ℂ)
              (registerProjector (registerKet (n_c := 4) k)) fourRouteToyMinState) = (1 / 4 : ℂ) ∧
        inner ℂ fourRouteToyMinState
            (toEuclideanCLM (n := Bool × (Fin (Nat.clog 2 4) → Bool)) (𝕜 := ℂ)
              (ancillaOneProjector (registerKet (n_c := 4) k)) fourRouteToyMinState) =
            (1 / 4 : ℂ)) ∧
      (∀ x : Fin 4 → Bool, IsQUBOMinimizer A x ↔ x = xStar) ∧
      minEncodingProjectorCost A (registerKet (n_c := 4)) fourRouteToyMinState = quboCost A xStar ∧
      fullEncodingCost A (ket xStar) = quboCost A xStar ∧
      quboCost A xStar < quboCost A xZero ∧
      normalizedCost (minEncodingProjectorCost A (registerKet (n_c := 4)) fourRouteToyMinState)
        (quboCost A xStar) (quboCost A xZero) = 0 := by
  dsimp only
  have hqubits : minimalEncodingQubits 4 = 3 := paper_instance_qubit_counts.1
  have hab : ∀ k : Fin 4, ‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1 := fun _ => by norm_num
  have hβ : ∀ k : Fin 4, (1 / 2 : ℂ) ≠ 0 := fun _ => by norm_num
  have hnorm_sq : ‖fourRouteToyMinState‖ ^ 2 = 1 := by
    rw [fourRouteToyMinState, norm_sq_minEncodingState _ _ _ _ orthonormal_registerKet hab]
    norm_num
  have hnorm : ‖fourRouteToyMinState‖ = 1 := by nlinarith [norm_nonneg fourRouteToyMinState]
  have hproj : ∀ k : Fin 4,
      inner ℂ fourRouteToyMinState
          (toEuclideanCLM (n := Bool × (Fin (Nat.clog 2 4) → Bool)) (𝕜 := ℂ)
            (registerProjector (registerKet (n_c := 4) k)) fourRouteToyMinState) = (1 / 4 : ℂ) ∧
      inner ℂ fourRouteToyMinState
          (toEuclideanCLM (n := Bool × (Fin (Nat.clog 2 4) → Bool)) (𝕜 := ℂ)
            (ancillaOneProjector (registerKet (n_c := 4) k)) fourRouteToyMinState) =
          (1 / 4 : ℂ) := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [fourRouteToyMinState, expect_registerProjector _ _ _ _ orthonormal_registerKet (hab k)]
      norm_num
    · rw [fourRouteToyMinState, expect_ancillaOneProjector _ _ _ _ orthonormal_registerKet k]
      norm_num
  have hρ : ∑ r : Fin 4, |fourRouteToyCosts r| < 19 := by
    rw [fourRouteToy_costs.2.2.2.2]; norm_num
  have hfeas_ex : ∃ x₀ : Fin 4 → Bool,
      IsVRPTWFeasible (incidenceMatrix fourRouteToyRoutes) x₀ :=
    ⟨fun _ => true, (fourRouteToy_feasible_iff _).mpr rfl⟩
  have hmin_iff : ∀ x : Fin 4 → Bool,
      IsQUBOMinimizer (vrptwQuboMatrix fourRouteToyCosts
        (incidenceMatrix fourRouteToyRoutes) 19) x ↔ x = fun _ => true := by
    intro x
    rw [vrptw_qubo_minimizer_iff_of_gt_sum_abs (incidenceMatrix_binary fourRouteToyRoutes)
      hρ hfeas_ex, isVRPTWOptimal_iff]
    constructor
    · intro h; exact (fourRouteToy_feasible_iff x).mp h.1
    · intro hx; subst hx
      refine ⟨(fourRouteToy_feasible_iff _).mpr rfl, fun y hy => ?_⟩
      rw [(fourRouteToy_feasible_iff y).mp hy]
  have hme_cost :
      minEncodingProjectorCost
          (vrptwQuboMatrix fourRouteToyCosts (incidenceMatrix fourRouteToyRoutes) 19)
          (registerKet (n_c := 4)) fourRouteToyMinState =
        quboCost (vrptwQuboMatrix fourRouteToyCosts (incidenceMatrix fourRouteToyRoutes) 19)
          (fun _ => true) := by
    rw [fourRouteToyMinState,
      (minEncodingProjectorCost_eq_expected_quboCost _ _ _ _ _ orthonormal_registerKet hab hβ).1]
    have hp : (fun _ : Fin 4 => ‖(1 : ℂ)‖ ^ 2) = fun r => bitVal ℝ ((fun _ : Fin 4 => true) r) := by
      funext r; simp [bitVal_true]
    rw [hp, minEncodingCost_bitVal]
  have hfe_cost :
      fullEncodingCost (vrptwQuboMatrix fourRouteToyCosts (incidenceMatrix fourRouteToyRoutes) 19)
          (ket (fun _ : Fin 4 => true)) =
        quboCost (vrptwQuboMatrix fourRouteToyCosts (incidenceMatrix fourRouteToyRoutes) 19)
          (fun _ => true) :=
    fullEncodingCost_ket _ _
  have hstrict :
      quboCost (vrptwQuboMatrix fourRouteToyCosts (incidenceMatrix fourRouteToyRoutes) 19)
          (fun _ => true) <
        quboCost (vrptwQuboMatrix fourRouteToyCosts (incidenceMatrix fourRouteToyRoutes) 19)
          (fun _ => false) := by
    have hinfeas : ¬ IsVRPTWFeasible (incidenceMatrix fourRouteToyRoutes) (fun _ => false) := by
      intro hf
      have hEq := (fourRouteToy_feasible_iff _).mp hf
      have := congrFun hEq 0
      cases this
    have hgap := vrptw_spectral_gap fourRouteToyCosts (incidenceMatrix_binary fourRouteToyRoutes)
      (by norm_num : (0 : ℝ) ≤ 19)
      ((fourRouteToy_feasible_iff _).mpr rfl) hinfeas
    rw [vrptwPenalizedCost_eq_quboCost_add, vrptwPenalizedCost_eq_quboCost_add] at hgap
    linarith
  have hnorm_zero :
      normalizedCost
        (minEncodingProjectorCost
          (vrptwQuboMatrix fourRouteToyCosts (incidenceMatrix fourRouteToyRoutes) 19)
          (registerKet (n_c := 4)) fourRouteToyMinState)
        (quboCost (vrptwQuboMatrix fourRouteToyCosts (incidenceMatrix fourRouteToyRoutes) 19)
          (fun _ => true))
        (quboCost (vrptwQuboMatrix fourRouteToyCosts (incidenceMatrix fourRouteToyRoutes) 19)
          (fun _ => false)) = 0 := by
    rw [hme_cost, normalizedCost_eq_zero_iff hstrict]
  exact ⟨hqubits, hnorm, hproj, hmin_iff, hme_cost, hfe_cost, hstrict, hnorm_zero⟩

/-! ### Non-Degenerate Multi-Feasible VRPTW Joint-Hypothesis Witness -/

/-- A 2-customer, 3-route VRPTW instance with distinct route costs and two distinct feasible
solutions (using 2 vehicles vs. 1 vehicle). -/
def twoCustThreeRouteInstance : VRPTWInstance (Fin 2) where
  graph := ⊤
  arcCost u v :=
    if (u = none ∧ v = some 1) ∨ (u = some 0 ∧ v = some 1) then 2 else 1
  travelTime _ _ := 1
  earliest _ := 0
  latest _ := 5

/-- Three valid routes on 2 customers: `[d, c0, d]` (cost `2`), `[d, c1, d]` (cost `3`), and
`[d, c0, c1, d]` (cost `4`). -/
def twoCustThreeRouteRoutes : Fin 3 → List (Option (Fin 2))
  | ⟨0, _⟩ => [none, some 0, none]
  | ⟨1, _⟩ => [none, some 1, none]
  | ⟨2, _⟩ => [none, some 0, some 1, none]

/-- Route costs `(2, 3, 4)` for `twoCustThreeRouteRoutes`. -/
def twoCustThreeRouteCosts : Fin 3 → ℝ :=
  fun r => routeCost twoCustThreeRouteInstance (twoCustThreeRouteRoutes r)

/-- Unconditional non-degenerate joint-hypothesis witness exercising VRPTW validity, distinct
feasible solutions with different vehicle counts (`2` vs. `1`), strict penalty gap (`ρ = 10 > 9`),
QUBO symmetry, unique Ising ground state, and minimal-encoding cost optimality. -/
theorem twoCustThreeRoute_joint_witness :
    let δ := incidenceMatrix twoCustThreeRouteRoutes
    let A := vrptwQuboMatrix twoCustThreeRouteCosts δ 10
    let xOneVeh : Fin 3 → Bool := fun r => decide (r = 2)
    let xTwoVeh : Fin 3 → Bool := fun r => decide (r ≠ 2)
    (∀ r : Fin 3, IsValidRoute twoCustThreeRouteInstance (twoCustThreeRouteRoutes r)) ∧
      A.IsSymm ∧
      IsVRPTWFeasible δ xOneVeh ∧
      IsVRPTWFeasible δ xTwoVeh ∧
      vrptwCost twoCustThreeRouteCosts xOneVeh = 4 ∧
      vrptwCost twoCustThreeRouteCosts xTwoVeh = 5 ∧
      (∑ r : Fin 3, nodeIncidence none (twoCustThreeRouteRoutes r) * bitVal ℝ (xOneVeh r)) = 1 ∧
      (∑ r : Fin 3, nodeIncidence none (twoCustThreeRouteRoutes r) * bitVal ℝ (xTwoVeh r)) = 2 ∧
      (∀ x : Fin 3 → Bool, IsQUBOMinimizer A x ↔ x = xOneVeh) ∧
      (∀ p : Fin 3 → ℝ, (∀ k, 0 ≤ p k ∧ p k ≤ 1) →
        (minEncodingCost A p = quboCost A xOneVeh ↔ ∀ k, p k = bitVal ℝ (xOneVeh k))) := by
  dsimp only
  have hvalid : ∀ r : Fin 3,
      IsValidRoute twoCustThreeRouteInstance (twoCustThreeRouteRoutes r) := by
    intro r
    rw [isValidRoute_iff]
    fin_cases r <;>
      simp [twoCustThreeRouteRoutes, twoCustThreeRouteInstance, stepArrival_eq]
    norm_num
  have hc0 : twoCustThreeRouteCosts 0 = 2 := by
    simp [twoCustThreeRouteCosts, twoCustThreeRouteRoutes, twoCustThreeRouteInstance]; norm_num
  have hc1 : twoCustThreeRouteCosts 1 = 3 := by
    simp [twoCustThreeRouteCosts, twoCustThreeRouteRoutes, twoCustThreeRouteInstance]; norm_num
  have hc2 : twoCustThreeRouteCosts 2 = 4 := by
    simp [twoCustThreeRouteCosts, twoCustThreeRouteRoutes, twoCustThreeRouteInstance]; norm_num
  have hsum_abs : ∑ r : Fin 3, |twoCustThreeRouteCosts r| = 9 := by
    rw [Fin.sum_univ_three, hc0, hc1, hc2]; norm_num
  have hfeas1 : IsVRPTWFeasible (incidenceMatrix twoCustThreeRouteRoutes)
      (fun r : Fin 3 => decide (r = 2)) := by
    rw [isVRPTWFeasible_iff]
    intro i
    rw [Fin.sum_univ_three]
    fin_cases i <;>
      simp [incidenceMatrix_apply, nodeIncidence_eq_ite, twoCustThreeRouteRoutes,
        bitVal_true, bitVal_false]
  have hfeas2 : IsVRPTWFeasible (incidenceMatrix twoCustThreeRouteRoutes)
      (fun r : Fin 3 => decide (r ≠ 2)) := by
    rw [isVRPTWFeasible_iff]
    intro i
    rw [Fin.sum_univ_three]
    fin_cases i <;>
      simp [incidenceMatrix_apply, nodeIncidence_eq_ite, twoCustThreeRouteRoutes,
        bitVal_true, bitVal_false]
  have hcost1 : vrptwCost twoCustThreeRouteCosts (fun r : Fin 3 => decide (r = 2)) = 4 := by
    rw [vrptwCost_eq_sum, Fin.sum_univ_three, hc0, hc1, hc2]
    simp [bitVal_true, bitVal_false]
  have hcost2 : vrptwCost twoCustThreeRouteCosts (fun r : Fin 3 => decide (r ≠ 2)) = 5 := by
    rw [vrptwCost_eq_sum, Fin.sum_univ_three, hc0, hc1, hc2]
    simp [bitVal_true, bitVal_false]
    norm_num
  have hveh1 :
      (∑ r : Fin 3, nodeIncidence none (twoCustThreeRouteRoutes r) *
        bitVal ℝ (decide (r = 2))) = 1 := by
    rw [sum_depot_incidence_eq_card_selected twoCustThreeRouteRoutes hvalid]
    have hcard : (Finset.univ.filter fun r : Fin 3 => decide (r = 2) = true).card = 1 := by
      decide
    rw [hcard, Nat.cast_one]
  have hveh2 :
      (∑ r : Fin 3, nodeIncidence none (twoCustThreeRouteRoutes r) *
        bitVal ℝ (decide (r ≠ 2))) = 2 := by
    rw [sum_depot_incidence_eq_card_selected twoCustThreeRouteRoutes hvalid]
    have hcard : (Finset.univ.filter fun r : Fin 3 => decide (r ≠ 2) = true).card = 2 := by
      decide
    rw [hcard]
    norm_num
  have hfeas_cases : ∀ x : Fin 3 → Bool,
      IsVRPTWFeasible (incidenceMatrix twoCustThreeRouteRoutes) x →
      x = (fun r : Fin 3 => decide (r = 2)) ∨ x = (fun r : Fin 3 => decide (r ≠ 2)) := by
    intro x hfx
    rw [isVRPTWFeasible_iff] at hfx
    have h0 := hfx 0
    have h1 := hfx 1
    rw [Fin.sum_univ_three] at h0 h1
    simp only [incidenceMatrix_apply, nodeIncidence_eq_ite, twoCustThreeRouteRoutes,
      List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Fin.isValue, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, or_self,
      ↓reduceIte, one_mul] at h0 h1
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp [hx0, hx1, hx2, bitVal_true, bitVal_false] at h0 h1
    · left; funext r; fin_cases r <;> simp [hx0, hx1, hx2]
    · right; funext r; fin_cases r <;> simp [hx0, hx1, hx2]
  have hmin_iff : ∀ x : Fin 3 → Bool,
      IsQUBOMinimizer (vrptwQuboMatrix twoCustThreeRouteCosts
        (incidenceMatrix twoCustThreeRouteRoutes) 10) x ↔
        x = fun r : Fin 3 => decide (r = 2) := by
    intro x
    rw [vrptw_qubo_minimizer_iff_of_gt_sum_abs (incidenceMatrix_binary twoCustThreeRouteRoutes)
      (by rw [hsum_abs]; norm_num) ⟨_, hfeas1⟩, isVRPTWOptimal_iff]
    constructor
    · rintro ⟨hfx, hopt⟩
      rcases hfeas_cases x hfx with rfl | rfl
      · rfl
      · have hle := hopt _ hfeas1
        rw [hcost1, hcost2] at hle
        linarith
    · intro hx; subst hx
      refine ⟨hfeas1, fun y hy => ?_⟩
      rcases hfeas_cases y hy with rfl | rfl
      · exact le_rfl
      · rw [hcost1, hcost2]; norm_num
  have hme_uniq : ∀ p : Fin 3 → ℝ, (∀ k : Fin 3, 0 ≤ p k ∧ p k ≤ 1) →
      (minEncodingCost (vrptwQuboMatrix twoCustThreeRouteCosts
        (incidenceMatrix twoCustThreeRouteRoutes) 10) p =
        quboCost (vrptwQuboMatrix twoCustThreeRouteCosts
          (incidenceMatrix twoCustThreeRouteRoutes) 10) (fun r => decide (r = 2)) ↔
        ∀ k : Fin 3, p k = bitVal ℝ (decide (k = 2))) := fun p hp =>
    minEncodingCost_eq_unique_min_iff _ ((hmin_iff _).mpr rfl) (fun y hy => (hmin_iff y).mp hy) hp
  exact ⟨hvalid, vrptwQuboMatrix_isSymm _ _ _, hfeas1, hfeas2, hcost1, hcost2,
    hveh1, hveh2, hmin_iff, hme_uniq⟩

end Papers.arxiv_2306_08507
