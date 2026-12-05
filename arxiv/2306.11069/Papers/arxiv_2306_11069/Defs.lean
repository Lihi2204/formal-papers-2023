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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic

/-!
# Optimal Placement of Electric Vehicle Charging Stations: Core Definitions

Core definitions, planar network carriers, cost functionals, WNA demand predictors, cubic
regression predicates, and MILP / LP relaxation formulations for `arXiv:2306.11069`.

## Main declarations
- `alphaParam`, `betaParam`, `gammaParam`, `ratioParam`, `capSlowParam`, `capFastParam`,
  `kappaOptimalParam`, `gapToleranceParam`, `gridSideParam`, `supplyCountParam`, `paperParams_pos`.
- `ChargingStationNetwork`, `.distMat`, `.demandDist`, `customerDissatisfaction`, `demandMismatch`,
  `infrastructureCost`, `placementObjective`, `infrastructureCost_nat_eq_init_add_delta`.
- `wnaWeight`, `wnaDemand`, `meanSquareError`, `IsCubicPoly`, `IsMilpFeasible`,
  `IsLpRelaxFeasible`, `IsMilpOptimal`, `IsLpRelaxOptimal`, `milpObjSet`, `lpRelaxObjSet`,
  `milpOptVal`, `lpRelaxOptVal`, `lpRelaxOptVal_le_milpOptVal`, `sampleNetwork_witness`.

## Source correspondence
Anchored to `evdemand.tex` (`arXiv:2306.11069`), Sec. 2.1–3.2.
-/
@[expose] public section
namespace Papers.arxiv_2306_11069

/-! ### 1. Paper parameters -/

/-- Customer dissatisfaction travel-distance weight $\alpha = 1$. -/
def alphaParam : ℝ := 1
/-- Demand forecasting mismatch penalty weight $\beta = 25$. -/
def betaParam : ℝ := 25
/-- Infrastructure unit cost weight $\gamma = 600$ per slow-station equivalent. -/
def gammaParam : ℝ := 600
/-- Fast-to-slow charging station cost ratio $r = 3 / 2$. -/
noncomputable def ratioParam : ℝ := 3 / 2
/-- Service capacity $\Gamma_{\mathrm{scs}} = 200$ of a slow charging station. -/
def capSlowParam : ℝ := 200
/-- Service capacity $\Gamma_{\mathrm{fcs}} = 400$ of a fast charging station. -/
def capFastParam : ℝ := 400
/-- Selected WNA spatial decay exponent $\kappa = 4.7$ minimizing 2018 validation MSE. -/
noncomputable def kappaOptimalParam : ℝ := 47 / 10
/-- Relative MILP-to-LP optimality gap tolerance $0.01\% = 10^{-4}$. -/
noncomputable def gapToleranceParam : ℝ := 1 / 10000
/-- Grid side length $64$ of the $64 \times 64$ demand lattice. -/
def gridSideParam : ℕ := 64
/-- Number $100$ of candidate charging supply locations. -/
def supplyCountParam : ℕ := 100
/-- Positivity and basic ordering sanity check for the benchmark model parameters. -/
theorem paperParams_pos : 0 < alphaParam ∧ 0 < betaParam ∧ 0 < gammaParam ∧ 1 < ratioParam ∧
    0 < capSlowParam ∧ capSlowParam < capFastParam ∧ 0 < kappaOptimalParam ∧
    0 < gapToleranceParam ∧ 0 < gridSideParam ∧ 0 < supplyCountParam := by
  unfold alphaParam betaParam gammaParam ratioParam capSlowParam capFastParam kappaOptimalParam
    gapToleranceParam gridSideParam supplyCountParam; norm_num

/-! ### 2. Planar charging network carrier -/

/-- Planar EV charging infrastructure network over demand type `I` and supply type `J`. -/
@[ext] structure ChargingStationNetwork (I J : Type*) where
  /-- Planar Euclidean coordinates of each demand point. -/
  demandPos : I → EuclideanSpace ℝ (Fin 2)
  /-- Planar Euclidean coordinates of each candidate supply point. -/
  supplyPos : J → EuclideanSpace ℝ (Fin 2)
  /-- Maximum total number of chargers permitted at each supply point. -/
  parkingCap : J → ℕ
  /-- Existing (2018 baseline) slow charging stations at each supply point. -/
  initSlow : J → ℕ
  /-- Existing (2018 baseline) fast charging stations at each supply point. -/
  initFast : J → ℕ
  /-- Forecasted charging demand at each demand point. -/
  predictedDemand : I → ℝ
namespace ChargingStationNetwork
variable {I J : Type*} (N : ChargingStationNetwork I J)
/-- Euclidean distance $d_{ij}$ between demand point `i` and supply point `j`. -/
noncomputable def distMat (i : I) (j : J) : ℝ := dist (N.demandPos i) (N.supplyPos j)
/-- Definitional unfolding of `ChargingStationNetwork.distMat`. -/
theorem distMat_def (i : I) (j : J) :
    N.distMat i j = dist (N.demandPos i) (N.supplyPos j) := rfl
/-- Euclidean demand-to-supply distance `N.distMat i j` is always nonnegative. -/
@[simp] theorem distMat_nonneg (i : I) (j : J) : 0 ≤ N.distMat i j := dist_nonneg
/-- Euclidean distance $d_{jk}$ between two demand points `j` and `k`. -/
noncomputable def demandDist (j k : I) : ℝ := dist (N.demandPos j) (N.demandPos k)
/-- Definitional unfolding of `ChargingStationNetwork.demandDist`. -/
theorem demandDist_def (j k : I) : N.demandDist j k = dist (N.demandPos j) (N.demandPos k) := rfl
/-- Distance from a demand point to itself is zero. -/
@[simp, grind =] theorem demandDist_self (j : I) :
    N.demandDist j j = 0 := dist_self (N.demandPos j)
/-- Pairwise demand-point distance `N.demandDist j k` is always nonnegative. -/
@[simp] theorem demandDist_nonneg (j k : I) : 0 ≤ N.demandDist j k := dist_nonneg
/-- Pairwise demand-point distance is symmetric. -/
theorem demandDist_comm (j k : I) :
    N.demandDist j k = N.demandDist k j := dist_comm (N.demandPos j) (N.demandPos k)
/-- Demand-point distance is strictly positive whenever the two planar positions differ. -/
theorem demandDist_pos_of_ne {j k : I} (h : N.demandPos j ≠ N.demandPos k) :
    0 < N.demandDist j k := dist_pos.mpr h
/-- Demand-point distance is positive for distinct indices when `demandPos` is injective. -/
theorem demandDist_pos_of_injective (hInj : Function.Injective N.demandPos) {j k : I} (h : j ≠ k) :
    0 < N.demandDist j k := N.demandDist_pos_of_ne (hInj.ne h)
end ChargingStationNetwork

/-! ### 3. Objective cost functionals -/

section Objectives
variable {I J : Type*} [Fintype I] [Fintype J]
/-- Customer dissatisfaction cost $C_{\mathrm{cd}} = \alpha \sum_{i,j} x_{ij} d_{ij}$. -/
def customerDissatisfaction (α : ℝ) (d : I → J → ℝ) (x : I → J → ℝ) : ℝ :=
  α * ∑ i : I, ∑ j : J, x i j * d i j
/-- Definitional unfolding of `customerDissatisfaction`. -/
theorem customerDissatisfaction_def (α : ℝ) (d : I → J → ℝ) (x : I → J → ℝ) :
    customerDissatisfaction α d x = α * ∑ i : I, ∑ j : J, x i j * d i j := rfl
/-- Customer dissatisfaction vanishes under zero demand-supply flow. -/
@[simp] theorem customerDissatisfaction_zero (α : ℝ) (d : I → J → ℝ) :
    customerDissatisfaction α d 0 = 0 := by simp [customerDissatisfaction]
/-- Customer dissatisfaction vanishes when $\alpha = 0$. -/
@[simp] theorem customerDissatisfaction_zero_weight (d : I → J → ℝ) (x : I → J → ℝ) :
    customerDissatisfaction 0 d x = 0 := by simp [customerDissatisfaction]
/-- Customer dissatisfaction is additive in the flow matrix `x`. -/
@[simp] theorem customerDissatisfaction_add (α : ℝ) (d : I → J → ℝ) (x y : I → J → ℝ) :
    customerDissatisfaction α d (x + y) =
      customerDissatisfaction α d x + customerDissatisfaction α d y := by
  simp only [customerDissatisfaction, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
/-- Customer dissatisfaction is nonnegative under nonnegative weight, distances, and flows. -/
theorem customerDissatisfaction_nonneg {α : ℝ} {d x : I → J → ℝ} (hα : 0 ≤ α)
    (hd : ∀ i j, 0 ≤ d i j) (hx : ∀ i j, 0 ≤ x i j) : 0 ≤ customerDissatisfaction α d x :=
  mul_nonneg hα <|
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx i j) (hd i j)
/-- Demand forecasting mismatch cost $C_{\mathrm{dm}} = \beta \sum_i |\hat{D}_i - D_i|$. -/
def demandMismatch (β : ℝ) (Dhat D : I → ℝ) : ℝ := β * ∑ i : I, |Dhat i - D i|
/-- Definitional unfolding of `demandMismatch`. -/
theorem demandMismatch_def (β : ℝ) (Dhat D : I → ℝ) :
    demandMismatch β Dhat D = β * ∑ i : I, |Dhat i - D i| := rfl
/-- Demand mismatch vanishes when predicted demand equals true demand everywhere. -/
@[simp] theorem demandMismatch_self (β : ℝ) (D : I → ℝ) :
    demandMismatch β D D = 0 := by simp [demandMismatch]
/-- Demand mismatch vanishes when $\beta = 0$. -/
@[simp] theorem demandMismatch_zero_weight (Dhat D : I → ℝ) :
    demandMismatch 0 Dhat D = 0 := by simp [demandMismatch]
/-- Demand mismatch is symmetric between predicted and true demand vectors. -/
theorem demandMismatch_comm (β : ℝ) (Dhat D : I → ℝ) :
    demandMismatch β Dhat D = demandMismatch β D Dhat := by simp only [demandMismatch, abs_sub_comm]
/-- Demand mismatch is nonnegative whenever $\beta \ge 0$. -/
theorem demandMismatch_nonneg {β : ℝ} (Dhat D : I → ℝ) (hβ : 0 ≤ β) :
    0 ≤ demandMismatch β Dhat D := mul_nonneg hβ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- Infrastructure cost $C_{\mathrm{ic}}$ over slow and fast charging stations. -/
def infrastructureCost (γ r : ℝ) (nS nF : J → ℝ) : ℝ := γ * ∑ j : J, (nS j + r * nF j)
/-- Definitional unfolding of `infrastructureCost`. -/
theorem infrastructureCost_def (γ r : ℝ) (nS nF : J → ℝ) :
    infrastructureCost γ r nS nF = γ * ∑ j : J, (nS j + r * nF j) := rfl
/-- Infrastructure cost vanishes when zero slow and fast chargers are present. -/
@[simp] theorem infrastructureCost_zero (γ r : ℝ) :
    infrastructureCost γ r (0 : J → ℝ) (0 : J → ℝ) = 0 := by simp [infrastructureCost]
/-- Infrastructure cost vanishes when $\gamma = 0$. -/
@[simp] theorem infrastructureCost_zero_weight (r : ℝ) (nS nF : J → ℝ) :
    infrastructureCost 0 r nS nF = 0 := by simp [infrastructureCost]
/-- Infrastructure cost is additive in the slow and fast charger count vectors. -/
@[simp] theorem infrastructureCost_add (γ r : ℝ) (nS₁ nS₂ nF₁ nF₂ : J → ℝ) :
    infrastructureCost γ r (nS₁ + nS₂) (nF₁ + nF₂) =
      infrastructureCost γ r nS₁ nF₁ + infrastructureCost γ r nS₂ nF₂ := by
  simp only [infrastructureCost, Pi.add_apply]; rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Infrastructure cost is nonnegative under nonnegative weights and charger counts. -/
theorem infrastructureCost_nonneg {γ r : ℝ} {nS nF : J → ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r)
    (hnS : ∀ j, 0 ≤ nS j) (hnF : ∀ j, 0 ≤ nF j) : 0 ≤ infrastructureCost γ r nS nF :=
  mul_nonneg hγ <| Finset.sum_nonneg fun j _ ↦ add_nonneg (hnS j) (mul_nonneg hr (hnF j))
/-- Decomposition of integer charging station infrastructure cost into baseline plus expansion. -/
theorem infrastructureCost_nat_eq_init_add_delta (γ r : ℝ) (initS initF nS nF : J → ℕ)
    (hS : ∀ j, initS j ≤ nS j) (hF : ∀ j, initF j ≤ nF j) :
    infrastructureCost γ r (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) = infrastructureCost γ r
      (fun j ↦ (initS j : ℝ)) (fun j ↦ (initF j : ℝ)) + infrastructureCost γ r
      (fun j ↦ ((nS j - initS j : ℕ) : ℝ)) (fun j ↦ ((nF j - initF j : ℕ) : ℝ)) := by
  simp only [infrastructureCost, Nat.cast_sub (hS _), Nat.cast_sub (hF _)]
  rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Total placement optimization objective $Z = C_{\mathrm{cd}} + C_{\mathrm{ic}}$. -/
def placementObjective (α γ r : ℝ) (d : I → J → ℝ) (x : I → J → ℝ) (nS nF : J → ℝ) : ℝ :=
  customerDissatisfaction α d x + infrastructureCost γ r nS nF
/-- Definitional unfolding of `placementObjective`. -/
theorem placementObjective_def (α γ r : ℝ) (d : I → J → ℝ) (x : I → J → ℝ) (nS nF : J → ℝ) :
    placementObjective α γ r d x nS nF =
      customerDissatisfaction α d x + infrastructureCost γ r nS nF := rfl
/-- Total placement objective vanishes at zero flow and zero chargers. -/
@[simp] theorem placementObjective_zero (α γ r : ℝ) (d : I → J → ℝ) :
    placementObjective α γ r d 0 0 0 = 0 := by simp [placementObjective]
/-- Total placement objective is additive in the flow matrix and charger vectors. -/
@[simp] theorem placementObjective_add (α γ r : ℝ) (d : I → J → ℝ) (x y : I → J → ℝ)
    (nS₁ nS₂ nF₁ nF₂ : J → ℝ) :
    placementObjective α γ r d (x + y) (nS₁ + nS₂) (nF₁ + nF₂) =
      placementObjective α γ r d x nS₁ nF₁ + placementObjective α γ r d y nS₂ nF₂ := by
  simp only [placementObjective, customerDissatisfaction_add, infrastructureCost_add]; ring
/-- Total placement objective is nonnegative under nonnegative weights, distances, and variables. -/
theorem placementObjective_nonneg {α γ r : ℝ} {d x : I → J → ℝ} {nS nF : J → ℝ} (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hd : ∀ i j, 0 ≤ d i j) (hx : ∀ i j, 0 ≤ x i j)
    (hnS : ∀ j, 0 ≤ nS j) (hnF : ∀ j, 0 ≤ nF j) : 0 ≤ placementObjective α γ r d x nS nF :=
  add_nonneg (customerDissatisfaction_nonneg hα hd hx) (infrastructureCost_nonneg hγ hr hnS hnF)
end Objectives

/-! ### 4. Weighted Neighborhood Averaging (WNA) and Polynomial MSE -/

/-- Inverse-power spatial weight $(1 + d)^{-\kappa}$ in Weighted Neighborhood Averaging. -/
noncomputable def wnaWeight (distVal κ : ℝ) : ℝ := (1 + distVal) ^ (-κ)
/-- Definitional unfolding of `wnaWeight`. -/
theorem wnaWeight_def (distVal κ : ℝ) : wnaWeight distVal κ = (1 + distVal) ^ (-κ) := rfl
/-- At exponent $\kappa = 0$, every WNA weight equals $1$. -/
@[simp, grind =] theorem wnaWeight_zero_exp (distVal : ℝ) :
    wnaWeight distVal 0 = 1 := by simp [wnaWeight]
/-- At distance $d = 0$, the WNA weight equals $1$ for any exponent $\kappa$. -/
@[simp, grind =] theorem wnaWeight_zero_dist (κ : ℝ) : wnaWeight 0 κ = 1 := by simp [wnaWeight]
/-- WNA weight is strictly positive whenever `0 ≤ distVal`. -/
theorem wnaWeight_pos {distVal κ : ℝ} (hd : 0 ≤ distVal) :
    0 < wnaWeight distVal κ := Real.rpow_pos_of_pos (by linarith) (-κ)
/-- WNA weight is at most $1$ whenever `0 ≤ distVal` and `0 ≤ κ`. -/
theorem wnaWeight_le_one {distVal κ : ℝ} (hd : 0 ≤ distVal) (hκ : 0 ≤ κ) :
    wnaWeight distVal κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
/-- WNA weight is antitone in distance when `0 ≤ d₁`, `d₁ ≤ d₂`, and `0 ≤ κ`. -/
theorem wnaWeight_anti {d₁ d₂ κ : ℝ} (hd : 0 ≤ d₁) (hd₁₂ : d₁ ≤ d₂) (hκ : 0 ≤ κ) :
    wnaWeight d₂ κ ≤ wnaWeight d₁ κ :=
  Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
/-- WNA weight is antitone in the decay exponent $\kappa$ when `0 ≤ d`. -/
theorem wnaWeight_anti_exp {d κ₁ κ₂ : ℝ} (hd : 0 ≤ d) (hκ : κ₁ ≤ κ₂) :
    wnaWeight d κ₂ ≤ wnaWeight d κ₁ :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hκ)
section WnaMse
variable {ι : Type*}
/-- Weighted Neighborhood Averaging (WNA) smoothed demand estimate $\tilde{D}_k$. -/
noncomputable def wnaDemand (J : Finset ι) (d : ι → ι → ℝ) (D : ι → ℝ) (κ : ℝ) (k : ι) : ℝ :=
  (∑ j ∈ J, D j * wnaWeight (d j k) κ) / (∑ j ∈ J, wnaWeight (d j k) κ)
/-- Definitional unfolding of `wnaDemand`. -/
theorem wnaDemand_def (J : Finset ι) (d : ι → ι → ℝ) (D : ι → ℝ) (κ : ℝ) (k : ι) :
    wnaDemand J d D κ k =
      (∑ j ∈ J, D j * wnaWeight (d j k) κ) / (∑ j ∈ J, wnaWeight (d j k) κ) := rfl
/-- Denominator of `wnaDemand` is strictly positive for nonempty `J` and nonnegative distances. -/
theorem wnaDenom_pos (J : Finset ι) (d : ι → ι → ℝ) (κ : ℝ) (k : ι) (hJ : J.Nonempty)
    (hd : ∀ j ∈ J, 0 ≤ d j k) : 0 < ∑ j ∈ J, wnaWeight (d j k) κ :=
  Finset.sum_pos (fun j hj ↦ wnaWeight_pos (hd j hj)) hJ
/-- At exponent $\kappa = 0$, `wnaDemand` reduces to the arithmetic mean of `D` over `J`. -/
theorem wnaDemand_zero_exp (J : Finset ι) (d : ι → ι → ℝ) (D : ι → ℝ) (k : ι) :
    wnaDemand J d D 0 k = (∑ j ∈ J, D j) / (J.card : ℝ) := by simp [wnaDemand]
/-- `wnaDemand` is nonnegative when demands and distances are nonnegative on `J`. -/
theorem wnaDemand_nonneg (J : Finset ι) (d : ι → ι → ℝ) (D : ι → ℝ) (κ : ℝ) (k : ι)
    (hD : ∀ j ∈ J, 0 ≤ D j) (hd : ∀ j ∈ J, 0 ≤ d j k) : 0 ≤ wnaDemand J d D κ k := div_nonneg
  (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hD j hj) (le_of_lt (wnaWeight_pos (hd j hj))))
  (Finset.sum_nonneg fun j hj ↦ le_of_lt (wnaWeight_pos (hd j hj)))
/-- Mean Square Error $\frac{1}{|I|} \sum_{i \in I} (\hat{D}_i - D_i)^2$ over `I`. -/
noncomputable def meanSquareError (I : Finset ι) (Dhat D : ι → ℝ) : ℝ :=
  (∑ i ∈ I, (Dhat i - D i) ^ 2) / (I.card : ℝ)
/-- Definitional unfolding of `meanSquareError`. -/
theorem meanSquareError_def (I : Finset ι) (Dhat D : ι → ℝ) :
    meanSquareError I Dhat D = (∑ i ∈ I, (Dhat i - D i) ^ 2) / (I.card : ℝ) := rfl
/-- Mean square error is always nonnegative. -/
theorem meanSquareError_nonneg (I : Finset ι) (Dhat D : ι → ℝ) : 0 ≤ meanSquareError I Dhat D :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
/-- Mean square error vanishes iff predicted and reference demands agree on `I`. -/
@[simp, grind =] theorem meanSquareError_eq_zero_iff (I : Finset ι) (Dhat D : ι → ℝ) :
    meanSquareError I Dhat D = 0 ↔ ∀ i ∈ I, Dhat i = D i := by
  rw [meanSquareError, div_eq_zero_iff]; by_cases hI : I.card = 0
  · rw [Finset.card_eq_zero.mp hI]; simp
  · simp [hI, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sub_eq_zero]
/-- Mean square error of a demand vector against itself is zero. -/
@[simp] theorem meanSquareError_self (I : Finset ι) (D : ι → ℝ) :
    meanSquareError I D D = 0 := by simp
end WnaMse
/-- Predicate characterizing real polynomials of degree at most $3$ (cubic regression models). -/
def IsCubicPoly (p : Polynomial ℝ) : Prop := p.natDegree ≤ 3
/-- Simplification characterization of `IsCubicPoly`. -/
@[simp, grind =] theorem isCubicPoly_iff (p : Polynomial ℝ) : IsCubicPoly p ↔ p.natDegree ≤ 3 :=
  Iff.rfl
/-- The zero polynomial has degree at most $3$. -/
theorem isCubicPoly_zero : IsCubicPoly 0 := by simp
/-- Constant polynomials have degree at most $3$. -/
theorem isCubicPoly_C (c : ℝ) : IsCubicPoly (Polynomial.C c) := by simp
/-- The indeterminate `Polynomial.X` has degree at most $3$. -/
theorem isCubicPoly_X : IsCubicPoly Polynomial.X := by simp
/-- The sum of two cubic polynomials has degree at most $3$. -/
theorem isCubicPoly_add {p q : Polynomial ℝ} (hp : IsCubicPoly p) (hq : IsCubicPoly q) :
    IsCubicPoly (p + q) := le_trans (Polynomial.natDegree_add_le p q) (max_le hp hq)

/-! ### 5. MILP and LP relaxation feasibility, optimality, and optimal values -/

section MilpLp
variable {I J : Type*} [Fintype I] [Fintype J]
section FeasibilityDefs
variable (capS capF : ℝ) (p initS initF : J → ℕ) (Dhat : I → ℝ) (x : I → J → ℝ)
/-- Feasibility of a Mixed-Integer Linear Programming (MILP) charging station placement. -/
def IsMilpFeasible (nS nF : J → ℕ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ j, nS j + nF j ≤ p j) ∧
  (∀ j, ∑ i : I, x i j ≤ capS * (nS j : ℝ) + capF * (nF j : ℝ)) ∧
  (∀ j, initS j ≤ nS j ∧ initF j ≤ nF j) ∧ (∀ i, ∑ j : J, x i j = Dhat i)
/-- Simplification characterization of `IsMilpFeasible`. -/
@[simp, grind =] theorem isMilpFeasible_iff (nS nF : J → ℕ) :
    IsMilpFeasible capS capF p initS initF Dhat x nS nF ↔ (∀ i j, 0 ≤ x i j) ∧
      (∀ j, nS j + nF j ≤ p j) ∧ (∀ j, ∑ i : I, x i j ≤ capS * (nS j : ℝ) + capF * (nF j : ℝ)) ∧
      (∀ j, initS j ≤ nS j ∧ initF j ≤ nF j) ∧ (∀ i, ∑ j : J, x i j = Dhat i) := Iff.rfl
/-- Feasibility of the continuous Linear Programming (LP) relaxation of charger placement. -/
def IsLpRelaxFeasible (nS nF : J → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ j, 0 ≤ nS j) ∧ (∀ j, 0 ≤ nF j) ∧ (∀ j, nS j + nF j ≤ (p j : ℝ)) ∧
  (∀ j, ∑ i : I, x i j ≤ capS * nS j + capF * nF j) ∧
  (∀ j, (initS j : ℝ) ≤ nS j ∧ (initF j : ℝ) ≤ nF j) ∧ (∀ i, ∑ j : J, x i j = Dhat i)
/-- Simplification characterization of `IsLpRelaxFeasible`. -/
@[simp, grind =] theorem isLpRelaxFeasible_iff (nS nF : J → ℝ) :
    IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF ↔ (∀ i j, 0 ≤ x i j) ∧
      (∀ j, 0 ≤ nS j) ∧ (∀ j, 0 ≤ nF j) ∧ (∀ j, nS j + nF j ≤ (p j : ℝ)) ∧
      (∀ j, ∑ i : I, x i j ≤ capS * nS j + capF * nF j) ∧
      (∀ j, (initS j : ℝ) ≤ nS j ∧ (initF j : ℝ) ≤ nF j) ∧ (∀ i, ∑ j : J, x i j = Dhat i) := Iff.rfl
end FeasibilityDefs
section FeasibilityProjections
variable {capS capF : ℝ} {p initS initF : J → ℕ} {Dhat : I → ℝ} {x : I → J → ℝ}
section
variable {nS nF : J → ℕ}
/-- Constructor for `IsMilpFeasible` from its five constraint families. -/
theorem IsMilpFeasible.mk (hx : ∀ i j, 0 ≤ x i j) (hp : ∀ j, nS j + nF j ≤ p j)
    (hsup : ∀ j, ∑ i : I, x i j ≤ capS * (nS j : ℝ) + capF * (nF j : ℝ))
    (hinit : ∀ j, initS j ≤ nS j ∧ initF j ≤ nF j) (hdem : ∀ i, ∑ j : J, x i j = Dhat i) :
    IsMilpFeasible capS capF p initS initF Dhat x nS nF := ⟨hx, hp, hsup, hinit, hdem⟩
/-- Nonnegativity of demand-supply flows in a MILP-feasible solution. -/
theorem IsMilpFeasible.flow_nonneg
    (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF) : ∀ i j, 0 ≤ x i j := h.1
/-- Parking spot capacity bound in a MILP-feasible solution. -/
theorem IsMilpFeasible.parking_le
    (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF) : ∀ j, nS j + nF j ≤ p j := h.2.1
/-- Supply capacity bound at each site in a MILP-feasible solution. -/
theorem IsMilpFeasible.supply_le (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF) :
    ∀ j, ∑ i : I, x i j ≤ capS * (nS j : ℝ) + capF * (nF j : ℝ) := h.2.2.1
/-- Baseline monotonicity for slow and fast chargers in a MILP-feasible solution. -/
theorem IsMilpFeasible.init_le (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF) :
    ∀ j, initS j ≤ nS j ∧ initF j ≤ nF j := h.2.2.2.1
/-- Baseline slow-charger lower bound in a MILP-feasible solution. -/
theorem IsMilpFeasible.initSlow_le (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF)
    (j : J) : initS j ≤ nS j := (h.init_le j).1
/-- Baseline fast-charger lower bound in a MILP-feasible solution. -/
theorem IsMilpFeasible.initFast_le (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF)
    (j : J) : initF j ≤ nF j := (h.init_le j).2
/-- Exact demand satisfaction at each demand point in a MILP-feasible solution. -/
theorem IsMilpFeasible.demand_eq (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF) :
    ∀ i, ∑ j : J, x i j = Dhat i := h.2.2.2.2
/-- Every MILP-feasible solution embeds into an LP-relaxation-feasible solution. -/
theorem IsMilpFeasible.toLpRelaxFeasible (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF) :
    IsLpRelaxFeasible capS capF p initS initF Dhat x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) :=
  ⟨h.1, fun _ ↦ Nat.cast_nonneg _, fun _ ↦ Nat.cast_nonneg _,
    fun j ↦ by simpa using Nat.cast_le.mpr (h.2.1 j), h.2.2.1,
    fun j ↦ ⟨Nat.cast_le.mpr (h.2.2.2.1 j).1, Nat.cast_le.mpr (h.2.2.2.1 j).2⟩, h.2.2.2.2⟩
end
section
variable {nS nF : J → ℝ}
/-- Constructor for `IsLpRelaxFeasible` from its seven constraint families. -/
theorem IsLpRelaxFeasible.mk (hx : ∀ i j, 0 ≤ x i j) (hnS : ∀ j, 0 ≤ nS j) (hnF : ∀ j, 0 ≤ nF j)
    (hp : ∀ j, nS j + nF j ≤ (p j : ℝ)) (hsup : ∀ j, ∑ i : I, x i j ≤ capS * nS j + capF * nF j)
    (hinit : ∀ j, (initS j : ℝ) ≤ nS j ∧ (initF j : ℝ) ≤ nF j)
    (hdem : ∀ i, ∑ j : J, x i j = Dhat i) :
    IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF := ⟨hx, hnS, hnF, hp, hsup, hinit, hdem⟩
/-- Nonnegativity of demand-supply flows in an LP-relaxation-feasible solution. -/
theorem IsLpRelaxFeasible.flow_nonneg
    (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF) : ∀ i j, 0 ≤ x i j := h.1
/-- Nonnegativity of relaxed slow charger counts. -/
theorem IsLpRelaxFeasible.slow_nonneg
    (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF) : ∀ j, 0 ≤ nS j := h.2.1
/-- Nonnegativity of relaxed fast charger counts. -/
theorem IsLpRelaxFeasible.fast_nonneg
    (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF) : ∀ j, 0 ≤ nF j := h.2.2.1
/-- Parking spot capacity bound in an LP-relaxation-feasible solution. -/
theorem IsLpRelaxFeasible.parking_le (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF) :
    ∀ j, nS j + nF j ≤ (p j : ℝ) := h.2.2.2.1
/-- Supply capacity bound in an LP-relaxation-feasible solution. -/
theorem IsLpRelaxFeasible.supply_le (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF) :
    ∀ j, ∑ i : I, x i j ≤ capS * nS j + capF * nF j := h.2.2.2.2.1
/-- Baseline monotonicity in an LP-relaxation-feasible solution. -/
theorem IsLpRelaxFeasible.init_le (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF) :
    ∀ j, (initS j : ℝ) ≤ nS j ∧ (initF j : ℝ) ≤ nF j := h.2.2.2.2.2.1
/-- Baseline slow-charger lower bound in an LP-relaxation-feasible solution. -/
theorem IsLpRelaxFeasible.initSlow_le (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF)
    (j : J) : (initS j : ℝ) ≤ nS j := (h.init_le j).1
/-- Baseline fast-charger lower bound in an LP-relaxation-feasible solution. -/
theorem IsLpRelaxFeasible.initFast_le (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF)
    (j : J) : (initF j : ℝ) ≤ nF j := (h.init_le j).2
/-- Exact demand satisfaction in an LP-relaxation-feasible solution. -/
theorem IsLpRelaxFeasible.demand_eq (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF) :
    ∀ i, ∑ j : J, x i j = Dhat i := h.2.2.2.2.2.2
end
end FeasibilityProjections
section OptimalityDefs
variable (α γ r capS capF : ℝ) (d : I → J → ℝ) (p initS initF : J → ℕ) (Dhat : I → ℝ)
section
variable (x : I → J → ℝ) (nS nF : J → ℕ)
/-- Optimality of a MILP charging station placement `(x, nS, nF)`. -/
def IsMilpOptimal : Prop := IsMilpFeasible capS capF p initS initF Dhat x nS nF ∧ ∀ x' nS' nF',
  IsMilpFeasible capS capF p initS initF Dhat x' nS' nF' →
  placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) ≤
    placementObjective α γ r d x' (fun j ↦ (nS' j : ℝ)) (fun j ↦ (nF' j : ℝ))
/-- Simplification characterization of `IsMilpOptimal`. -/
@[simp, grind =] theorem isMilpOptimal_iff :
    IsMilpOptimal α γ r capS capF d p initS initF Dhat x nS nF ↔
      IsMilpFeasible capS capF p initS initF Dhat x nS nF ∧ ∀ x' nS' nF',
        IsMilpFeasible capS capF p initS initF Dhat x' nS' nF' →
        placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) ≤
          placementObjective α γ r d x' (fun j ↦ (nS' j : ℝ)) (fun j ↦ (nF' j : ℝ)) := Iff.rfl
end
section
variable (x : I → J → ℝ) (nS nF : J → ℝ)
/-- Optimality of an LP-relaxation charging station placement `(x, nS, nF)`. -/
def IsLpRelaxOptimal : Prop :=
  IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF ∧ ∀ x' nS' nF',
    IsLpRelaxFeasible capS capF p initS initF Dhat x' nS' nF' →
    placementObjective α γ r d x nS nF ≤ placementObjective α γ r d x' nS' nF'
/-- Simplification characterization of `IsLpRelaxOptimal`. -/
@[simp, grind =] theorem isLpRelaxOptimal_iff :
    IsLpRelaxOptimal α γ r capS capF d p initS initF Dhat x nS nF ↔
      IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF ∧ ∀ x' nS' nF',
        IsLpRelaxFeasible capS capF p initS initF Dhat x' nS' nF' →
        placementObjective α γ r d x nS nF ≤ placementObjective α γ r d x' nS' nF' := Iff.rfl
end
/-- Set of achievable objective values over all MILP-feasible placements. -/
def milpObjSet : Set ℝ := { z : ℝ | ∃ (x : I → J → ℝ) (nS nF : J → ℕ),
  IsMilpFeasible capS capF p initS initF Dhat x nS nF ∧
  placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) = z }
/-- Definitional unfolding of `milpObjSet`. -/
theorem milpObjSet_def : milpObjSet α γ r capS capF d p initS initF Dhat = { z : ℝ |
    ∃ (x : I → J → ℝ) (nS nF : J → ℕ), IsMilpFeasible capS capF p initS initF Dhat x nS nF ∧
      placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) = z } := rfl
/-- Membership characterization for `milpObjSet`. -/
@[simp, grind =] theorem mem_milpObjSet_iff (z : ℝ) :
    z ∈ milpObjSet α γ r capS capF d p initS initF Dhat ↔ ∃ (x : I → J → ℝ) (nS nF : J → ℕ),
      IsMilpFeasible capS capF p initS initF Dhat x nS nF ∧
      placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) = z := Iff.rfl
/-- Set of achievable objective values over all LP-relaxation-feasible placements. -/
def lpRelaxObjSet : Set ℝ := { z : ℝ | ∃ (x : I → J → ℝ) (nS nF : J → ℝ),
  IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF ∧ placementObjective α γ r d x nS nF = z }
/-- Definitional unfolding of `lpRelaxObjSet`. -/
theorem lpRelaxObjSet_def : lpRelaxObjSet α γ r capS capF d p initS initF Dhat = { z : ℝ |
    ∃ (x : I → J → ℝ) (nS nF : J → ℝ), IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF ∧
      placementObjective α γ r d x nS nF = z } := rfl
/-- Membership characterization for `lpRelaxObjSet`. -/
@[simp, grind =] theorem mem_lpRelaxObjSet_iff (z : ℝ) :
    z ∈ lpRelaxObjSet α γ r capS capF d p initS initF Dhat ↔ ∃ (x : I → J → ℝ) (nS nF : J → ℝ),
      IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF ∧
      placementObjective α γ r d x nS nF = z := Iff.rfl
/-- Optimal objective value `sInf (milpObjSet ...)` of the charging station placement MILP. -/
noncomputable def milpOptVal : ℝ := sInf (milpObjSet α γ r capS capF d p initS initF Dhat)
/-- Definitional unfolding of `milpOptVal`. -/
theorem milpOptVal_def : milpOptVal α γ r capS capF d p initS initF Dhat =
    sInf (milpObjSet α γ r capS capF d p initS initF Dhat) := rfl
/-- Optimal objective value `sInf (lpRelaxObjSet ...)` of the LP relaxation. -/
noncomputable def lpRelaxOptVal : ℝ := sInf (lpRelaxObjSet α γ r capS capF d p initS initF Dhat)
/-- Definitional unfolding of `lpRelaxOptVal`. -/
theorem lpRelaxOptVal_def : lpRelaxOptVal α γ r capS capF d p initS initF Dhat =
    sInf (lpRelaxObjSet α γ r capS capF d p initS initF Dhat) := rfl
end OptimalityDefs
section OptimalityProjections
variable {α γ r capS capF : ℝ} {d : I → J → ℝ} {p initS initF : J → ℕ} {Dhat : I → ℝ}
/-- Nonemptiness of `milpObjSet` is equivalent to existence of a MILP-feasible placement. -/
theorem milpObjSet_nonempty_iff :
    (milpObjSet α γ r capS capF d p initS initF Dhat).Nonempty ↔
      ∃ (x : I → J → ℝ) (nS nF : J → ℕ), IsMilpFeasible capS capF p initS initF Dhat x nS nF :=
  ⟨fun ⟨_, x, nS, nF, h, _⟩ ↦ ⟨x, nS, nF, h⟩, fun ⟨x, nS, nF, h⟩ ↦ ⟨_, x, nS, nF, h, rfl⟩⟩
/-- Nonemptiness of `lpRelaxObjSet` is equivalent to existence of an LP-feasible placement. -/
theorem lpRelaxObjSet_nonempty_iff :
    (lpRelaxObjSet α γ r capS capF d p initS initF Dhat).Nonempty ↔
      ∃ (x : I → J → ℝ) (nS nF : J → ℝ), IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF :=
  ⟨fun ⟨_, x, nS, nF, h, _⟩ ↦ ⟨x, nS, nF, h⟩, fun ⟨x, nS, nF, h⟩ ↦ ⟨_, x, nS, nF, h, rfl⟩⟩
/-- Every MILP objective value belongs to the LP-relaxation objective set. -/
theorem milpObjSet_subset_lpRelaxObjSet : milpObjSet α γ r capS capF d p initS initF Dhat ⊆
    lpRelaxObjSet α γ r capS capF d p initS initF Dhat := fun _ ⟨x, nS, nF, hFeas, hEq⟩ ↦
  ⟨x, fun j ↦ (nS j : ℝ), fun j ↦ (nF j : ℝ), hFeas.toLpRelaxFeasible, hEq⟩
/-- The LP-relaxation objective set is bounded below by demand and parking bounds. -/
theorem lpRelaxObjSet_bddBelow :
    BddBelow (lpRelaxObjSet α γ r capS capF d p initS initF Dhat) := by
  refine ⟨-(|α| * ∑ i : I, ∑ j : J, |Dhat i| * |d i j|) -
      |γ| * ∑ j : J, ((p j : ℝ) + |r| * (p j : ℝ)), ?_⟩
  intro z ⟨x, nS, nF, h, hEq⟩; rw [← hEq, placementObjective]
  have hcd : -(|α| * ∑ i : I, ∑ j : J, |Dhat i| * |d i j|) ≤ customerDissatisfaction α d x := by
    rw [customerDissatisfaction, Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ neg_le_of_abs_le ?_
    have hxLe : x i j ≤ |Dhat i| := ((Finset.single_le_sum (fun j' _ ↦ h.flow_nonneg i j')
      (Finset.mem_univ j)).trans_eq (h.demand_eq i)).trans (le_abs_self _)
    simpa [abs_mul, abs_of_nonneg (h.flow_nonneg i j)] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxLe (abs_nonneg _)) (abs_nonneg _)
  have hic : -(|γ| * ∑ j : J, ((p j : ℝ) + |r| * (p j : ℝ))) ≤ infrastructureCost γ r nS nF := by
    simp_rw [infrastructureCost, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ neg_le_of_abs_le ?_
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : |nS j + r * nF j| ≤ nS j + |r| * nF j := (abs_add_le _ _).trans_eq
      (by rw [abs_of_nonneg (h.slow_nonneg j), abs_mul, abs_of_nonneg (h.fast_nonneg j)])
    exact h1.trans (add_le_add (by linarith [h.parking_le j, h.fast_nonneg j])
      (mul_le_mul_of_nonneg_left (by linarith [h.parking_le j, h.slow_nonneg j]) (abs_nonneg _)))
  linarith
/-- The MILP objective set is always bounded below. -/
theorem milpObjSet_bddBelow : BddBelow (milpObjSet α γ r capS capF d p initS initF Dhat) :=
  lpRelaxObjSet_bddBelow.mono milpObjSet_subset_lpRelaxObjSet
section
variable {x : I → J → ℝ} {nS nF : J → ℕ}
/-- Constructor for `IsMilpOptimal`. -/
theorem IsMilpOptimal.mk (hFeas : IsMilpFeasible capS capF p initS initF Dhat x nS nF)
    (hOpt : ∀ x' nS' nF', IsMilpFeasible capS capF p initS initF Dhat x' nS' nF' →
      placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) ≤
        placementObjective α γ r d x' (fun j ↦ (nS' j : ℝ)) (fun j ↦ (nF' j : ℝ))) :
    IsMilpOptimal α γ r capS capF d p initS initF Dhat x nS nF := ⟨hFeas, hOpt⟩
/-- Extracts MILP feasibility from `IsMilpOptimal`. -/
theorem IsMilpOptimal.feasible (h : IsMilpOptimal α γ r capS capF d p initS initF Dhat x nS nF) :
    IsMilpFeasible capS capF p initS initF Dhat x nS nF := h.1
/-- Extracts objective minimality from `IsMilpOptimal`. -/
theorem IsMilpOptimal.le_of_feasible
    (h : IsMilpOptimal α γ r capS capF d p initS initF Dhat x nS nF)
    {x' nS' nF'} (h' : IsMilpFeasible capS capF p initS initF Dhat x' nS' nF') :
    placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) ≤
      placementObjective α γ r d x' (fun j ↦ (nS' j : ℝ)) (fun j ↦ (nF' j : ℝ)) := h.2 x' nS' nF' h'
/-- Any MILP-feasible solution whose real cast is LP-relaxation-optimal is MILP-optimal. -/
theorem IsLpRelaxOptimal.toMilpOptimal (hFeas : IsMilpFeasible capS capF p initS initF Dhat x nS nF)
    (hOpt : IsLpRelaxOptimal α γ r capS capF d p initS initF Dhat x (fun j ↦ (nS j : ℝ))
      (fun j ↦ (nF j : ℝ))) : IsMilpOptimal α γ r capS capF d p initS initF Dhat x nS nF :=
  IsMilpOptimal.mk hFeas fun _ _ _ h' ↦ hOpt.2 _ _ _ h'.toLpRelaxFeasible
/-- The objective value of any MILP-optimal solution equals `milpOptVal`. -/
theorem IsMilpOptimal.objective_eq_milpOptVal
    (h : IsMilpOptimal α γ r capS capF d p initS initF Dhat x nS nF) :
    placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) =
      milpOptVal α γ r capS capF d p initS initF Dhat := le_antisymm
  (le_csInf ⟨_, x, nS, nF, h.feasible, rfl⟩ fun _ ⟨_, _, _, h', hE⟩ ↦ hE ▸ h.le_of_feasible h')
  (csInf_le milpObjSet_bddBelow ⟨x, nS, nF, h.feasible, rfl⟩)
end
section
variable {x : I → J → ℝ} {nS nF : J → ℝ}
/-- Constructor for `IsLpRelaxOptimal`. -/
theorem IsLpRelaxOptimal.mk (hFeas : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF)
    (hOpt : ∀ x' nS' nF', IsLpRelaxFeasible capS capF p initS initF Dhat x' nS' nF' →
      placementObjective α γ r d x nS nF ≤ placementObjective α γ r d x' nS' nF') :
    IsLpRelaxOptimal α γ r capS capF d p initS initF Dhat x nS nF := ⟨hFeas, hOpt⟩
/-- Extracts LP-relaxation feasibility from `IsLpRelaxOptimal`. -/
theorem IsLpRelaxOptimal.feasible
    (h : IsLpRelaxOptimal α γ r capS capF d p initS initF Dhat x nS nF) :
    IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF := h.1
/-- Extracts objective minimality from `IsLpRelaxOptimal`. -/
theorem IsLpRelaxOptimal.le_of_feasible
    (h : IsLpRelaxOptimal α γ r capS capF d p initS initF Dhat x nS nF)
    {x' nS' nF'} (h' : IsLpRelaxFeasible capS capF p initS initF Dhat x' nS' nF') :
    placementObjective α γ r d x nS nF ≤ placementObjective α γ r d x' nS' nF' := h.2 x' nS' nF' h'
/-- The objective value of any LP-relaxation-optimal solution equals `lpRelaxOptVal`. -/
theorem IsLpRelaxOptimal.objective_eq_lpRelaxOptVal
    (h : IsLpRelaxOptimal α γ r capS capF d p initS initF Dhat x nS nF) :
    placementObjective α γ r d x nS nF = lpRelaxOptVal α γ r capS capF d p initS initF Dhat :=
  le_antisymm (le_csInf ⟨_, x, nS, nF, h.feasible, rfl⟩ fun _ ⟨_, _, _, h', hE⟩ ↦
    hE ▸ h.le_of_feasible h') (csInf_le lpRelaxObjSet_bddBelow ⟨x, nS, nF, h.feasible, rfl⟩)
end
/-- When the MILP is feasible, `milpOptVal` is nonnegative under nonnegative weights. -/
theorem milpOptVal_nonneg (hNe : (milpObjSet α γ r capS capF d p initS initF Dhat).Nonempty)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hd : ∀ i j, 0 ≤ d i j) :
    0 ≤ milpOptVal α γ r capS capF d p initS initF Dhat := le_csInf hNe fun _ ⟨_, _, _, hF, hE⟩ ↦
  hE ▸ placementObjective_nonneg hα hγ hr hd hF.flow_nonneg
    (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
/-- When the LP relaxation is feasible, `lpRelaxOptVal` is nonnegative under nonnegative weights. -/
theorem lpRelaxOptVal_nonneg (hNe : (lpRelaxObjSet α γ r capS capF d p initS initF Dhat).Nonempty)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hd : ∀ i j, 0 ≤ d i j) :
    0 ≤ lpRelaxOptVal α γ r capS capF d p initS initF Dhat := le_csInf hNe fun _ ⟨_, _, _, hF, hE⟩ ↦
  hE ▸ placementObjective_nonneg hα hγ hr hd hF.flow_nonneg hF.slow_nonneg hF.fast_nonneg
/-- LP relaxation lower-bound theorem: `lpRelaxOptVal ≤ milpOptVal` when MILP is feasible. -/
theorem lpRelaxOptVal_le_milpOptVal
    (hNe : (milpObjSet α γ r capS capF d p initS initF Dhat).Nonempty) :
    lpRelaxOptVal α γ r capS capF d p initS initF Dhat ≤
      milpOptVal α γ r capS capF d p initS initF Dhat :=
  csInf_le_csInf lpRelaxObjSet_bddBelow hNe milpObjSet_subset_lpRelaxObjSet
end OptimalityProjections
end MilpLp

/-! ### 6. Concrete non-degenerate planar network benchmark witness -/

/-- Non-degenerate 2-demand, 2-supply planar charging station network benchmark. -/
def sampleNetwork : ChargingStationNetwork (Fin 2) (Fin 2) :=
  ⟨![!₂[0, 0], !₂[3, 4]], ![!₂[0, 0], !₂[3, 4]], ![2, 2], ![1, 0], ![0, 0], ![150, 350]⟩
/-- Non-vacuity and benchmark verification on `sampleNetwork`. -/
theorem sampleNetwork_witness : 0 < sampleNetwork.demandDist 0 1 ∧
    lpRelaxOptVal alphaParam gammaParam ratioParam capSlowParam capFastParam sampleNetwork.distMat
      sampleNetwork.parkingCap sampleNetwork.initSlow sampleNetwork.initFast
      sampleNetwork.predictedDemand ≤ milpOptVal alphaParam gammaParam ratioParam capSlowParam
      capFastParam sampleNetwork.distMat sampleNetwork.parkingCap sampleNetwork.initSlow
      sampleNetwork.initFast sampleNetwork.predictedDemand := by
  refine ⟨sampleNetwork.demandDist_pos_of_ne
    (fun h ↦ by simpa [sampleNetwork] using congr_arg (· 0) h), ?_⟩
  refine lpRelaxOptVal_le_milpOptVal (milpObjSet_nonempty_iff.mpr
    ⟨fun i j ↦ if i = j then sampleNetwork.predictedDemand i else 0, ![1, 0], ![0, 1],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sampleNetwork],
      fun j ↦ by fin_cases j <;> simp [sampleNetwork],
      fun j ↦ by fin_cases j <;> simp [sampleNetwork, capSlowParam, capFastParam] <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [sampleNetwork],
      fun i ↦ by fin_cases i <;> simp [sampleNetwork]⟩)

end Papers.arxiv_2306_11069
