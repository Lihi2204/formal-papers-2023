module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Tiu, Shankar Ramharack, Patrick
   Hosein, "On the Optimal Placement of Electric Vehicle Charging Stations", arXiv:2306.11069,
   https://arxiv.org/abs/2306.11069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11069.DemandPrediction
public import Papers.arxiv_2306_11069.PlacementOptimization

import Mathlib.Tactic

/-!
# Benchmark Instantiations and Strict Integrality Gap Witnesses

Concrete planar Euclidean charging network instantiations and quantitative benchmark theorems for
`arXiv:2306.11069`: the $64 \times 64$ demand lattice with $100$ candidate supply locations
(`hackathonGridNetwork`) and a $2$-node planar network (`strictGapNetwork`) demonstrating a strict
MILP-to-LP integrality gap and near-optimality certificate.

## Main declarations
- `gridDemandPos`, `gridDemandPos_injective`, `supplyPos100`, `supplyPos100_injective`:
  injective planar Euclidean embeddings of the $64 \times 64$ demand lattice and $100$ supply sites.
- `hackathonGridNetwork`, `hackathonGridNetwork_wna_zero`, `hackathonGridNetwork_wna_atTop`,
  `hackathonGridNetwork_milp_feasible`, `hackathonGridNetwork_exists_optimal`: full-scale grid
  network instantiation, WNA limit regimes, explicit feasible placement, and global MILP optimum
  existence.
- `strictGapNetwork`, `strictGapNetwork_lp_lt_milp`, `strictGapNetwork_eps_optimal_witness`:
  planar Euclidean benchmark network with exact LP relaxation value $450$, MILP lower bound
  $1100$, strict integrality gap $450 < 1100$, and $(13/9)$-near-optimality certificate.

## Source correspondence
Anchored to `evdemand.tex` (`arXiv:2306.11069`), Sec. 2.1, 3.1, 3.2.
-/

@[expose] public section

namespace Papers.arxiv_2306_11069

/-! ### 1. Full-scale 64 x 64 demand grid and 100 supply sites instantiation -/

/-- Planar Euclidean embedding of the $64 \times 64$ demand lattice `(r, c) ↦ (r, c)`. -/
def gridDemandPos : Fin 64 × Fin 64 → EuclideanSpace ℝ (Fin 2)
  | (r, c) => !₂[(r : ℝ), (c : ℝ)]

/-- Injectivity of the $64 \times 64$ planar demand grid embedding `gridDemandPos`. -/
theorem gridDemandPos_injective : Function.Injective gridDemandPos := by
  rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
  have h0 : (r₁ : ℝ) = (r₂ : ℝ) := by simpa [gridDemandPos] using congr_arg (· 0) h
  have h1 : (c₁ : ℝ) = (c₂ : ℝ) := by simpa [gridDemandPos] using congr_arg (· 1) h
  exact Prod.ext (Fin.ext (Nat.cast_injective h0)) (Fin.ext (Nat.cast_injective h1))

/-- Planar Euclidean embedding of the $100$ candidate charging supply locations on a
$10 \times 10$ grid with spacing $6$. -/
noncomputable def supplyPos100 : Fin 100 → EuclideanSpace ℝ (Fin 2) :=
  fun j ↦ !₂[6 * (((j : ℕ) % 10 : ℕ) : ℝ), 6 * (((j : ℕ) / 10 : ℕ) : ℝ)]

/-- Injectivity of the $100$-site planar supply embedding `supplyPos100`. -/
theorem supplyPos100_injective : Function.Injective supplyPos100 := by
  intro j₁ j₂ h
  have h0 : (supplyPos100 j₁) 0 = (supplyPos100 j₂) 0 := congr_arg (· 0) h
  have h1 : (supplyPos100 j₁) 1 = (supplyPos100 j₂) 1 := congr_arg (· 1) h
  simp only [supplyPos100, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hMod : (j₁ : ℕ) % 10 = (j₂ : ℕ) % 10 :=
    Nat.cast_injective (mul_left_cancel₀ (by norm_num) h0)
  have hDiv : (j₁ : ℕ) / 10 = (j₂ : ℕ) / 10 :=
    Nat.cast_injective (mul_left_cancel₀ (by norm_num) h1)
  exact Fin.ext (by rw [← Nat.div_add_mod j₁ 10, ← Nat.div_add_mod j₂ 10, hDiv, hMod])

/-- Full-scale $64 \times 64$ demand lattice and $100$-supply-site planar charging network. -/
noncomputable def hackathonGridNetwork : ChargingStationNetwork (Fin 64 × Fin 64) (Fin 100) where
  demandPos := gridDemandPos
  supplyPos := supplyPos100
  parkingCap := fun _ ↦ 3
  initSlow := fun j ↦ if (j : ℕ) < 50 then 1 else 0
  initFast := fun j ↦ if (j : ℕ) < 20 then 1 else 0
  predictedDemand := fun _ ↦ 10

/-- At decay exponent $\kappa = 0$, WNA smoothed demand on `hackathonGridNetwork` equals the
uniform average over all $4096$ grid points. -/
theorem hackathonGridNetwork_wna_zero (D : Fin 64 × Fin 64 → ℝ) (k : Fin 64 × Fin 64) :
    wnaDemand Finset.univ hackathonGridNetwork.demandDist D 0 k =
      (∑ j : Fin 64 × Fin 64, D j) / 4096 := by
  rw [wnaDemand_zero_exp, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  congr 1

/-- As $\kappa \to \infty$, WNA smoothed demand at any grid node `k` of `hackathonGridNetwork`
converges to the unsmoothed demand `D k`. -/
theorem hackathonGridNetwork_wna_atTop (D : Fin 64 × Fin 64 → ℝ) (k : Fin 64 × Fin 64) :
    Filter.Tendsto (fun κ ↦ wnaDemand Finset.univ hackathonGridNetwork.demandDist D κ k)
      Filter.atTop (nhds (D k)) := by
  apply tendsto_wnaDemand_atTop_euclid
  · exact gridDemandPos_injective
  · simp only [Finset.mem_univ]

private lemma alphaParam_eq : alphaParam = 1 := rfl
private lemma gammaParam_eq : gammaParam = 600 := rfl
private lemma ratioParam_eq : ratioParam = 3 / 2 := rfl
private lemma capSlowParam_eq : capSlowParam = 200 := rfl
private lemma capFastParam_eq : capFastParam = 400 := rfl

/-- Explicit MILP-feasible charger placement and uniform demand-supply assignment on
`hackathonGridNetwork`. -/
theorem hackathonGridNetwork_milp_feasible :
    IsMilpFeasible capSlowParam capFastParam hackathonGridNetwork.parkingCap
      hackathonGridNetwork.initSlow hackathonGridNetwork.initFast
      hackathonGridNetwork.predictedDemand
      (fun _ _ ↦ (1 / 10 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) := by
  refine IsMilpFeasible.mk (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num [hackathonGridNetwork])
    (fun _ ↦ ?_) (fun j ↦ ?_) (fun _ ↦ ?_)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, capSlowParam_eq, capFastParam_eq]
    norm_num
  · simp only [hackathonGridNetwork]
    split_ifs <;> norm_num
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [hackathonGridNetwork]
    norm_num

/-- Existence of a global MILP-optimal placement and LP relaxation lower bound on
`hackathonGridNetwork`. -/
theorem hackathonGridNetwork_exists_optimal :
    (∃ (xStar : (Fin 64 × Fin 64) → Fin 100 → ℝ) (nSStar nFStar : Fin 100 → ℕ),
      IsMilpOptimal alphaParam gammaParam ratioParam capSlowParam capFastParam
        hackathonGridNetwork.distMat hackathonGridNetwork.parkingCap
        hackathonGridNetwork.initSlow hackathonGridNetwork.initFast
        hackathonGridNetwork.predictedDemand xStar nSStar nFStar) ∧
    lpRelaxOptVal alphaParam gammaParam ratioParam capSlowParam capFastParam
      hackathonGridNetwork.distMat hackathonGridNetwork.parkingCap
      hackathonGridNetwork.initSlow hackathonGridNetwork.initFast
      hackathonGridNetwork.predictedDemand ≤
    milpOptVal alphaParam gammaParam ratioParam capSlowParam capFastParam
      hackathonGridNetwork.distMat hackathonGridNetwork.parkingCap
      hackathonGridNetwork.initSlow hackathonGridNetwork.initFast
      hackathonGridNetwork.predictedDemand :=
  ⟨exists_isMilpOptimal_of_feasible ⟨_, _, _, hackathonGridNetwork_milp_feasible⟩,
    lpRelaxOptVal_le_milpOptVal
      (milpObjSet_nonempty_iff.mpr ⟨_, _, _, hackathonGridNetwork_milp_feasible⟩)⟩

/-! ### 2. Strict integrality gap and near-optimality certificate witness -/

/-- Two-demand, two-supply planar Euclidean charging network on `(0, 0)` and `(3, 4)`
exhibiting a strict MILP-to-LP integrality gap. -/
def strictGapNetwork : ChargingStationNetwork (Fin 2) (Fin 2) where
  demandPos := ![!₂[0, 0], !₂[3, 4]]
  supplyPos := ![!₂[0, 0], !₂[3, 4]]
  parkingCap := ![1, 1]
  initSlow := ![0, 0]
  initFast := ![0, 0]
  predictedDemand := ![100, 100]

private lemma dist_origin_three_four :
    dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[3, 4] = 5 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
  norm_num

private lemma strictGapNetwork_distMat_eval :
    strictGapNetwork.distMat 0 0 = 0 ∧ strictGapNetwork.distMat 1 1 = 0 ∧
    strictGapNetwork.distMat 0 1 = 5 ∧ strictGapNetwork.distMat 1 0 = 5 := by
  refine ⟨dist_self _, dist_self _, ?_, ?_⟩
  · rw [ChargingStationNetwork.distMat_def]
    simpa [strictGapNetwork] using dist_origin_three_four
  · rw [ChargingStationNetwork.distMat_def]
    simpa [strictGapNetwork] using
      (dist_comm (!₂[3, 4] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0]).trans dist_origin_three_four

private lemma strictGapNetwork_lp_lower_bound
    (x : Fin 2 → Fin 2 → ℝ) (nS nF : Fin 2 → ℝ)
    (hFeas : IsLpRelaxFeasible capSlowParam capFastParam strictGapNetwork.parkingCap
      strictGapNetwork.initSlow strictGapNetwork.initFast strictGapNetwork.predictedDemand
      x nS nF) :
    450 ≤ placementObjective alphaParam gammaParam ratioParam strictGapNetwork.distMat x nS nF := by
  have hCap := hFeas.sum_demand_le_supply
  simp only [Fin.sum_univ_two, strictGapNetwork, capSlowParam_eq, capFastParam_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hCap
  have hCD : 0 ≤ customerDissatisfaction alphaParam strictGapNetwork.distMat x :=
    customerDissatisfaction_nonneg (by rw [alphaParam_eq]; norm_num)
      strictGapNetwork.distMat_nonneg hFeas.flow_nonneg
  have hnS0 : 0 ≤ nS 0 := hFeas.slow_nonneg 0
  have hnS1 : 0 ≤ nS 1 := hFeas.slow_nonneg 1
  rw [placementObjective_def, infrastructureCost_def]
  simp only [Fin.sum_univ_two, gammaParam_eq, ratioParam_eq]
  linarith

private lemma strictGapNetwork_lp_witness_feasible :
    IsLpRelaxFeasible capSlowParam capFastParam strictGapNetwork.parkingCap
      strictGapNetwork.initSlow strictGapNetwork.initFast strictGapNetwork.predictedDemand
      (fun i j ↦ if i = j then (100 : ℝ) else 0) ![0, 0] ![1 / 4, 1 / 4] := by
  refine IsLpRelaxFeasible.mk (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
    (fun j ↦ by fin_cases j <;> simp [strictGapNetwork] <;> norm_num)
    (fun j ↦ by fin_cases j <;> simp [capSlowParam_eq, capFastParam_eq] <;> norm_num)
    (fun j ↦ by fin_cases j <;> simp [strictGapNetwork])
    (fun i ↦ by fin_cases i <;> simp [strictGapNetwork])

private lemma strictGapNetwork_lp_witness_obj :
    placementObjective alphaParam gammaParam ratioParam strictGapNetwork.distMat
      (fun i j ↦ if i = j then (100 : ℝ) else 0) ![0, 0] ![1 / 4, 1 / 4] = 450 := by
  obtain ⟨hd00, hd11, _, _⟩ := strictGapNetwork_distMat_eval
  rw [placementObjective_def, customerDissatisfaction_def, infrastructureCost_def]
  simp only [Fin.sum_univ_two, alphaParam_eq, gammaParam_eq, ratioParam_eq]
  norm_num [hd00, hd11]

private lemma strictGapNetwork_milp_witness_feasible :
    IsMilpFeasible capSlowParam capFastParam strictGapNetwork.parkingCap
      strictGapNetwork.initSlow strictGapNetwork.initFast strictGapNetwork.predictedDemand
      (fun _ j ↦ if j = 0 then (100 : ℝ) else 0) ![1, 0] ![0, 0] := by
  refine IsMilpFeasible.mk (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
    (fun j ↦ by fin_cases j <;> simp [strictGapNetwork])
    (fun j ↦ by
      fin_cases j <;>
        simp only [Fin.sum_univ_two, capSlowParam_eq, capFastParam_eq] <;> norm_num)
    (fun j ↦ by fin_cases j <;> simp [strictGapNetwork])
    (fun i ↦ by fin_cases i <;> simp [strictGapNetwork])

private lemma strictGapNetwork_milp_witness_obj :
    placementObjective alphaParam gammaParam ratioParam strictGapNetwork.distMat
      (fun _ j ↦ if j = 0 then (100 : ℝ) else 0)
      (fun j ↦ ((![1, 0] : Fin 2 → ℕ) j : ℝ))
      (fun j ↦ ((![0, 0] : Fin 2 → ℕ) j : ℝ)) = 1100 := by
  obtain ⟨hd00, _, _, hd10⟩ := strictGapNetwork_distMat_eval
  rw [placementObjective_def, customerDissatisfaction_def, infrastructureCost_def]
  simp only [Fin.sum_univ_two, alphaParam_eq, gammaParam_eq, ratioParam_eq]
  norm_num [hd00, hd10]

private lemma strictGapNetwork_milp_lower_bound
    (x : Fin 2 → Fin 2 → ℝ) (nS nF : Fin 2 → ℕ)
    (hFeas : IsMilpFeasible capSlowParam capFastParam strictGapNetwork.parkingCap
      strictGapNetwork.initSlow strictGapNetwork.initFast strictGapNetwork.predictedDemand
      x nS nF) :
    1100 ≤ placementObjective alphaParam gammaParam ratioParam strictGapNetwork.distMat
      x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) := by
  obtain ⟨hd00, hd11, hd01, hd10⟩ := strictGapNetwork_distMat_eval
  have hx := hFeas.flow_nonneg
  have hp0 : nS 0 + nF 0 ≤ 1 := by simpa [strictGapNetwork] using hFeas.parking_le 0
  have hp1 : nS 1 + nF 1 ≤ 1 := by simpa [strictGapNetwork] using hFeas.parking_le 1
  have hsup0 := hFeas.supply_le 0
  have hsup1 := hFeas.supply_le 1
  have hdem0 := hFeas.demand_eq 0
  have hdem1 := hFeas.demand_eq 1
  simp only [Fin.sum_univ_two, capSlowParam_eq, capFastParam_eq, strictGapNetwork,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hsup0 hsup1 hdem0 hdem1
  rw [placementObjective_def, customerDissatisfaction_def, infrastructureCost_def]
  simp only [Fin.sum_univ_two, alphaParam_eq, gammaParam_eq, ratioParam_eq,
    hd00, hd11, hd01, hd10]
  have hx00 := hx 0 0
  have hx01 := hx 0 1
  have hx10 := hx 1 0
  have hx11 := hx 1 1
  rcases Nat.eq_zero_or_pos (nS 0 + nF 0) with h0 | h0 <;>
    rcases Nat.eq_zero_or_pos (nS 1 + nF 1) with h1 | h1
  · have hs0 : nS 0 = 0 := by omega
    have hf0 : nF 0 = 0 := by omega
    have hs1 : nS 1 = 0 := by omega
    have hf1 : nF 1 = 0 := by omega
    simp only [hs0, hf0, hs1, hf1, Nat.cast_zero] at hsup0 hsup1
    linarith
  · have hs0 : nS 0 = 0 := by omega
    have hf0 : nF 0 = 0 := by omega
    have hsum1 : (nS 1 : ℝ) + (nF 1 : ℝ) = 1 := by exact_mod_cast (by omega : nS 1 + nF 1 = 1)
    simp only [hs0, hf0, Nat.cast_zero] at hsup0 ⊢
    linarith
  · have hs1 : nS 1 = 0 := by omega
    have hf1 : nF 1 = 0 := by omega
    have hsum0 : (nS 0 : ℝ) + (nF 0 : ℝ) = 1 := by exact_mod_cast (by omega : nS 0 + nF 0 = 1)
    simp only [hs1, hf1, Nat.cast_zero] at hsup1 ⊢
    linarith
  · have hsum0 : (nS 0 : ℝ) + (nF 0 : ℝ) = 1 := by exact_mod_cast (by omega : nS 0 + nF 0 = 1)
    have hsum1 : (nS 1 : ℝ) + (nF 1 : ℝ) = 1 := by exact_mod_cast (by omega : nS 1 + nF 1 = 1)
    linarith

/-- Strict integrality gap on `strictGapNetwork`: the continuous LP relaxation attains exact
optimal objective $450$ while every MILP-feasible placement has objective at least $1100$, yielding
`lpRelaxOptVal < milpOptVal` on a planar Euclidean network. -/
theorem strictGapNetwork_lp_lt_milp :
    lpRelaxOptVal alphaParam gammaParam ratioParam capSlowParam capFastParam
      strictGapNetwork.distMat strictGapNetwork.parkingCap strictGapNetwork.initSlow
      strictGapNetwork.initFast strictGapNetwork.predictedDemand = 450 ∧
    1100 ≤ milpOptVal alphaParam gammaParam ratioParam capSlowParam capFastParam
      strictGapNetwork.distMat strictGapNetwork.parkingCap strictGapNetwork.initSlow
      strictGapNetwork.initFast strictGapNetwork.predictedDemand ∧
    lpRelaxOptVal alphaParam gammaParam ratioParam capSlowParam capFastParam
      strictGapNetwork.distMat strictGapNetwork.parkingCap strictGapNetwork.initSlow
      strictGapNetwork.initFast strictGapNetwork.predictedDemand <
    milpOptVal alphaParam gammaParam ratioParam capSlowParam capFastParam
      strictGapNetwork.distMat strictGapNetwork.parkingCap strictGapNetwork.initSlow
      strictGapNetwork.initFast strictGapNetwork.predictedDemand := by
  have hLpEq : lpRelaxOptVal alphaParam gammaParam ratioParam capSlowParam capFastParam
      strictGapNetwork.distMat strictGapNetwork.parkingCap strictGapNetwork.initSlow
      strictGapNetwork.initFast strictGapNetwork.predictedDemand = 450 := by
    rw [lpRelaxOptVal_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le lpRelaxObjSet_bddBelow
        ⟨_, _, _, strictGapNetwork_lp_witness_feasible, strictGapNetwork_lp_witness_obj⟩
    · refine le_csInf
        ⟨450, _, _, _, strictGapNetwork_lp_witness_feasible, strictGapNetwork_lp_witness_obj⟩ ?_
      rintro z ⟨x, nS, nF, hF, rfl⟩
      exact strictGapNetwork_lp_lower_bound x nS nF hF
  have hMilpGe : 1100 ≤ milpOptVal alphaParam gammaParam ratioParam capSlowParam capFastParam
      strictGapNetwork.distMat strictGapNetwork.parkingCap strictGapNetwork.initSlow
      strictGapNetwork.initFast strictGapNetwork.predictedDemand := by
    rw [milpOptVal_def]
    refine le_csInf
      ⟨1100, _, _, _, strictGapNetwork_milp_witness_feasible, strictGapNetwork_milp_witness_obj⟩ ?_
    rintro z ⟨x, nS, nF, hF, rfl⟩
    exact strictGapNetwork_milp_lower_bound x nS nF hF
  exact ⟨hLpEq, hMilpGe, by linarith⟩

/-- Explicit $(13 / 9)$-near-optimality certificate for the single-station MILP placement on
`strictGapNetwork` relative to the exact LP relaxation lower bound `450`
(`1100 ≤ (1 + 13 / 9) * 450`), via `milp_eps_optimal_of_lp_bound`. -/
theorem strictGapNetwork_eps_optimal_witness :
    (∀ (x' : Fin 2 → Fin 2 → ℝ) (nS' nF' : Fin 2 → ℕ),
      IsMilpFeasible capSlowParam capFastParam strictGapNetwork.parkingCap
        strictGapNetwork.initSlow strictGapNetwork.initFast strictGapNetwork.predictedDemand
        x' nS' nF' →
      placementObjective alphaParam gammaParam ratioParam strictGapNetwork.distMat
        (fun _ j ↦ if j = 0 then (100 : ℝ) else 0)
        (fun j ↦ ((![1, 0] : Fin 2 → ℕ) j : ℝ))
        (fun j ↦ ((![0, 0] : Fin 2 → ℕ) j : ℝ)) ≤
        (1 + (13 / 9 : ℝ)) * placementObjective alphaParam gammaParam ratioParam
          strictGapNetwork.distMat x' (fun j ↦ (nS' j : ℝ)) (fun j ↦ (nF' j : ℝ))) ∧
    placementObjective alphaParam gammaParam ratioParam strictGapNetwork.distMat
      (fun _ j ↦ if j = 0 then (100 : ℝ) else 0)
      (fun j ↦ ((![1, 0] : Fin 2 → ℕ) j : ℝ))
      (fun j ↦ ((![0, 0] : Fin 2 → ℕ) j : ℝ)) -
      milpOptVal alphaParam gammaParam ratioParam capSlowParam capFastParam
        strictGapNetwork.distMat strictGapNetwork.parkingCap strictGapNetwork.initSlow
        strictGapNetwork.initFast strictGapNetwork.predictedDemand ≤
      (13 / 9 : ℝ) * 450 := by
  refine milp_eps_optimal_of_lp_bound (L := 450) (ε := 13 / 9)
    (by norm_num) (by norm_num) strictGapNetwork_lp_lower_bound
    strictGapNetwork_milp_witness_feasible ?_
  rw [strictGapNetwork_milp_witness_obj]
  norm_num

end Papers.arxiv_2306_11069

end
