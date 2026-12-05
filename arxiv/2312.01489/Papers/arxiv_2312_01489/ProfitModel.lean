module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiali Deng, Giovanni Pantuso, "Zonification and Pricing in Carsharing", arXiv:2312.01489v1,
https://arxiv.org/abs/2312.01489v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_01489.Benders

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Rental Profit Model, Allocation MILP, Greedy Algorithm, and Extensive MILP

Formalization of Section 6.1, Appendix A (Algorithm 1), and Appendix B (formulation (12)) of
Jiali Deng and Giovanni Pantuso, *Zonification and Pricing in Carsharing* (`arXiv:2312.01489v1`).

## Main declarations

- **Customer mode choice & requests (Section 6.1)**:
  `Papers.arxiv_2312_01489.carsharingFare`,
  `Papers.arxiv_2312_01489.carsharingFare_eq_of_unique_price`,
  `Papers.arxiv_2312_01489.generalizedCost`, `Papers.arxiv_2312_01489.isRequest`,
  `Papers.arxiv_2312_01489.acceptableLevels`,
  `Papers.arxiv_2312_01489.isRequest_of_acceptableLevels`,
  `Papers.arxiv_2312_01489.priorityRequests`, `Papers.arxiv_2312_01489.netRevenue`.
- **Allocation MILP (Problem (9))**: `Papers.arxiv_2312_01489.IsAllocationFeasible`,
  `Papers.arxiv_2312_01489.isAllocationFeasible_def`,
  `Papers.arxiv_2312_01489.isAllocationFeasible_iff`,
  `Papers.arxiv_2312_01489.allocationProfit`, `Papers.arxiv_2312_01489.allocationOptProfit`,
  `Papers.arxiv_2312_01489.vehiclesAt`.
- **Appendix A greedy FCFS allocation (Algorithm 1)**:
  `Papers.arxiv_2312_01489.earlierAcceptedCount`, `Papers.arxiv_2312_01489.greedyFCFSY`,
  `Papers.arxiv_2312_01489.isAllocationFeasible_greedyFCFSY`,
  `Papers.arxiv_2312_01489.sum_vehicles_eq_of_isAllocationFeasible`,
  `Papers.arxiv_2312_01489.allocationProfit_eq_greedyFCFSY`,
  `Papers.arxiv_2312_01489.allocationOptProfit_eq_greedyFCFSY`,
  plus `Papers.arxiv_2312_01489.exists_algorithm1_without_break_infeasible`.
- **Appendix B extensive MILP (Formulation (12))**:
  `Papers.arxiv_2312_01489.IsExtensiveMILPFeasible`,
  `Papers.arxiv_2312_01489.isExtensiveMILPFeasible_def`,
  `Papers.arxiv_2312_01489.isExtensiveMILPFeasible_iff`,
  `Papers.arxiv_2312_01489.extensiveMILPOptValue_eq_pricingOptValue`.

## Source correspondence

- Section 6.1 (Problem (9), constraints (9a)–(9f)):
  `Papers.arxiv_2312_01489.carsharingFare`, `Papers.arxiv_2312_01489.generalizedCost`,
  `Papers.arxiv_2312_01489.isRequest`, `Papers.arxiv_2312_01489.acceptableLevels`,
  `Papers.arxiv_2312_01489.priorityRequests`, `Papers.arxiv_2312_01489.netRevenue`,
  `Papers.arxiv_2312_01489.IsAllocationFeasible`, `Papers.arxiv_2312_01489.allocationProfit`,
  `Papers.arxiv_2312_01489.allocationOptProfit`.
- Appendix A (Algorithm 1): `Papers.arxiv_2312_01489.greedyFCFSY`,
  `Papers.arxiv_2312_01489.isAllocationFeasible_greedyFCFSY`,
  `Papers.arxiv_2312_01489.allocationProfit_eq_greedyFCFSY`,
  `Papers.arxiv_2312_01489.allocationOptProfit_eq_greedyFCFSY`.
- Appendix B (Formulation (12)): `Papers.arxiv_2312_01489.IsExtensiveMILPFeasible`,
  `Papers.arxiv_2312_01489.extensiveMILPOptValue_eq_pricingOptValue`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01489

/-! ### 1. Customer generalized cost, requests, and net revenue (Section 6.1) -/

section CustomerChoices

variable {ι L M K : Type*}

/-- Carsharing fare
$p_{k, m_0} = P^{CS} T^V_{k, m_0} + \sum_{l \in \mathcal{L}} L_l \alpha_{i(k), j(k), l}$
from Section 6.1. -/
def carsharingFare [Fintype L] (pCS : ℝ) (inVehTime : ℝ) (fee : L → ℝ)
    (alf : ι → ι → L → ℝ) (orig dest : ι) : ℝ :=
  pCS * inVehTime + ∑ l : L, fee l * alf orig dest l

lemma carsharingFare_def [Fintype L] (pCS inVehTime : ℝ) (fee : L → ℝ)
    (alf : ι → ι → L → ℝ) (orig dest : ι) :
    carsharingFare pCS inVehTime fee alf orig dest =
      pCS * inVehTime + ∑ l : L, fee l * alf orig dest l := rfl

@[simp, grind =]
lemma carsharingFare_apply [Fintype L] (pCS inVehTime : ℝ) (fee : L → ℝ)
    (alf : ι → ι → L → ℝ) (orig dest : ι) :
    carsharingFare pCS inVehTime fee alf orig dest =
      pCS * inVehTime + ∑ l : L, fee l * alf orig dest l := rfl

/-- Generalized transport cost $c_{km} = p_{km} + \mu^V_{km} T^V_{km} + \mu^W_k T^W_{km}$
from Section 6.1. -/
def generalizedCost (fare votV timeV votW timeW : ℝ) : ℝ :=
  fare + votV * timeV + votW * timeW

lemma generalizedCost_def (fare votV timeV votW timeW : ℝ) :
    generalizedCost fare votV timeV votW timeW = fare + votV * timeV + votW * timeW := rfl

@[simp, grind =]
lemma generalizedCost_apply (fare votV timeV votW timeW : ℝ) :
    generalizedCost fare votV timeV votW timeW = fare + votV * timeV + votW * timeW := rfl

/-- Potential carsharing request predicate (Section 6.1): customer `k` is a request if there exists
a price level `l ∈ L` at which the carsharing generalized cost `csCost k l` is no larger than the
generalized cost `otherCost k m` of every alternative transport mode `m ≠ m₀`. -/
def isRequest (csCost : K → L → ℝ) (otherCost : K → M → ℝ) (m₀ : M) (k : K) : Prop :=
  ∃ l : L, ∀ m : M, m ≠ m₀ → csCost k l ≤ otherCost k m

lemma isRequest_def (csCost : K → L → ℝ) (otherCost : K → M → ℝ) (m₀ : M) (k : K) :
    isRequest csCost otherCost m₀ k =
      (∃ l : L, ∀ m : M, m ≠ m₀ → csCost k l ≤ otherCost k m) := rfl

@[simp, grind =]
lemma isRequest_iff (csCost : K → L → ℝ) (otherCost : K → M → ℝ) (m₀ : M) (k : K) :
    isRequest csCost otherCost m₀ k ↔
      ∃ l : L, ∀ m : M, m ≠ m₀ → csCost k l ≤ otherCost k m := Iff.rfl

/-- Acceptable price levels $\mathcal{L}_r = \{l \in \mathcal{L} : L_l \le L_{l(r)}\}$ for a
request `r` with highest acceptable price level `maxLevel`. -/
noncomputable def acceptableLevels [Fintype L] (fee : L → ℝ) (maxLevel : L) : Finset L :=
  Finset.univ.filter fun l ↦ fee l ≤ fee maxLevel

lemma acceptableLevels_def [Fintype L] (fee : L → ℝ) (maxLevel : L) :
    acceptableLevels fee maxLevel = Finset.univ.filter fun l ↦ fee l ≤ fee maxLevel := rfl

@[simp, grind =]
lemma mem_acceptableLevels_iff [Fintype L] (fee : L → ℝ) (maxLevel l : L) :
    l ∈ acceptableLevels fee maxLevel ↔ fee l ≤ fee maxLevel := by
  simp [acceptableLevels]

/-- Higher-priority requests at the same origin station:
$\mathcal{R}_r = \{q \in \mathcal{R} : i(q) = i(r) \wedge k(q) < k(r)\}$. -/
noncomputable def priorityRequests {R : Type*} [Fintype R]
    (orig : R → ι) (rank : R → ℕ) (r : R) : Finset R :=
  let _ := Classical.decEq ι
  Finset.univ.filter fun q ↦ orig q = orig r ∧ rank q < rank r

lemma priorityRequests_def {R : Type*} [Fintype R] (orig : R → ι) (rank : R → ℕ) (r : R) :
    priorityRequests orig rank r =
      let _ := Classical.decEq ι
      Finset.univ.filter fun q ↦ orig q = orig r ∧ rank q < rank r := rfl

@[simp, grind =]
lemma mem_priorityRequests_iff {R : Type*} [Fintype R]
    (orig : R → ι) (rank : R → ℕ) (r q : R) :
    q ∈ priorityRequests orig rank r ↔ orig q = orig r ∧ rank q < rank r := by
  classical
  simp [priorityRequests]

/-- Net revenue $R^N_{r, l} = P^{CS} T^V_{k(r), m_0} + L_l - C^U_{i(r), j(r)}$ obtained by the
carsharing operator when serving request `r` at price level `l` (Section 6.1). -/
def netRevenue (pCS rideTime feeL opCost : ℝ) : ℝ :=
  pCS * rideTime + feeL - opCost

lemma netRevenue_def (pCS rideTime feeL opCost : ℝ) :
    netRevenue pCS rideTime feeL opCost = pCS * rideTime + feeL - opCost := rfl

@[simp, grind =]
lemma netRevenue_apply (pCS rideTime feeL opCost : ℝ) :
    netRevenue pCS rideTime feeL opCost = pCS * rideTime + feeL - opCost := rfl

/-- When station-to-station price `alf orig dest` selects a unique price level `l₀` (e.g. via
`\label{spc2}`), `carsharingFare` reduces to `pCS * inVehTime + fee l₀`. -/
theorem carsharingFare_eq_of_unique_price [Fintype L] (pCS inVehTime : ℝ) (fee : L → ℝ)
    (alf : ι → ι → L → ℝ) (orig dest : ι) (l₀ : L)
    (hl₀ : alf orig dest l₀ = 1) (hOther : ∀ l : L, l ≠ l₀ → alf orig dest l = 0) :
    carsharingFare pCS inVehTime fee alf orig dest = pCS * inVehTime + fee l₀ := by
  rw [carsharingFare_apply, Finset.sum_eq_single l₀]
  · rw [hl₀, mul_one]
  · intro l _ hne
    rw [hOther l hne, mul_zero]
  · intro hNot
    exact (hNot (Finset.mem_univ l₀)).elim

/-- Under monotone carsharing generalized costs with respect to `fee`, if `maxLevel` is a
highest acceptable price level for customer `k`, then every `l ∈ acceptableLevels fee maxLevel`
makes carsharing at least as attractive as every alternative mode `m ≠ m₀` (establishing
`isRequest`). -/
theorem isRequest_of_acceptableLevels [Fintype L] (fee : L → ℝ) (maxLevel : L)
    (votV timeV votW timeW pCS : ℝ) (otherCost : K → M → ℝ) (m₀ : M) (k : K)
    (hAccept : ∀ m : M, m ≠ m₀ →
      generalizedCost (pCS * timeV + fee maxLevel) votV timeV votW timeW ≤ otherCost k m) :
    (∀ l ∈ acceptableLevels fee maxLevel, ∀ m : M, m ≠ m₀ →
      generalizedCost (pCS * timeV + fee l) votV timeV votW timeW ≤ otherCost k m) ∧
    isRequest (fun _ l ↦ generalizedCost (pCS * timeV + fee l) votV timeV votW timeW)
      otherCost m₀ k := by
  refine ⟨fun l hl m hm ↦ ?_, ⟨maxLevel, hAccept⟩⟩
  have hFee : fee l ≤ fee maxLevel := (mem_acceptableLevels_iff fee maxLevel l).mp hl
  have hCost : generalizedCost (pCS * timeV + fee l) votV timeV votW timeW ≤
      generalizedCost (pCS * timeV + fee maxLevel) votV timeV votW timeW := by
    simp only [generalizedCost_apply]
    linarith
  exact hCost.trans (hAccept m hm)

end CustomerChoices

/-! ### 2. Allocation MILP (`\label{eq:allocation}`) and Appendix A Greedy Algorithm -/

section AllocationMILPDefs

variable {ι L R V : Type*} [Fintype R] [Fintype V]

/-- Feasibility predicate for the customer-to-vehicle allocation MILP `\label{eq:allocation}`
(constraints `\label{con_yr}`–`\label{con_l}` in Section 6.1, using the intended summation index
$y_{v, r_1, l_1}$ in `\label{con_z}`):
- `y v r l ∈ {0, 1}`;
- `\label{con_yr}`: `∑ v, ∑ l ∈ L_r, y v r l ≤ 1` for all `r`;
- `\label{con_yv}`: `∑ r, ∑ l ∈ L_r, y v r l ≤ 1` for all `v`;
- `\label{con_yl}`: `∑ v, y v r l ≤ α (orig r) (dest r) l` for all `r` and `l ∈ L_r`;
- `\label{con_z}`: `∑ l ∈ L_r, y v r l + ∑ r₁ ∈ R_r, ∑ l₁ ∈ L_{r₁}, y v r₁ l₁ ≤ G v (orig r)`;
- `\label{con_l}`: `y v r l + ∑ r₁ ∈ R_r, ∑ l₁ ∈ L_{r₁}, y v r₁ l₁ + ∑ v₁ ≠ v, y v₁ r l ≥
  α (orig r) (dest r) l + G v (orig r) - 1` for all `r, v` and `l ∈ L_r`. -/
def IsAllocationFeasible (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (G : V → ι → ℝ) (alf : ι → ι → L → ℝ)
    (y : V → R → L → ℝ) : Prop :=
  (∀ v r l, y v r l = 0 ∨ y v r l = 1) ∧
    (∀ r, ∑ v : V, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
    (∀ v, ∑ r : R, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
    (∀ r, ∀ l ∈ accLevels r, ∑ v : V, y v r l ≤ alf (orig r) (dest r) l) ∧
    (∀ r v, (∑ l ∈ accLevels r, y v r l) +
        (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) ≤
        G v (orig r)) ∧
    (∀ r v, ∀ l ∈ accLevels r,
      alf (orig r) (dest r) l + G v (orig r) - 1 ≤
        y v r l +
          (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
          (∑ v₁ ∈ let _ := Classical.decEq V; Finset.univ.erase v, y v₁ r l))

lemma isAllocationFeasible_def (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (G : V → ι → ℝ) (alf : ι → ι → L → ℝ)
    (y : V → R → L → ℝ) :
    IsAllocationFeasible orig dest rank accLevels G alf y =
      ((∀ v r l, y v r l = 0 ∨ y v r l = 1) ∧
        (∀ r, ∑ v : V, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
        (∀ v, ∑ r : R, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
        (∀ r, ∀ l ∈ accLevels r, ∑ v : V, y v r l ≤ alf (orig r) (dest r) l) ∧
        (∀ r v, (∑ l ∈ accLevels r, y v r l) +
            (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) ≤
            G v (orig r)) ∧
        (∀ r v, ∀ l ∈ accLevels r,
          alf (orig r) (dest r) l + G v (orig r) - 1 ≤
            y v r l +
              (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
              (∑ v₁ ∈ let _ := Classical.decEq V; Finset.univ.erase v, y v₁ r l))) := rfl

@[simp, grind =]
lemma isAllocationFeasible_iff (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (G : V → ι → ℝ) (alf : ι → ι → L → ℝ)
    (y : V → R → L → ℝ) :
    IsAllocationFeasible orig dest rank accLevels G alf y ↔
      (∀ v r l, y v r l = 0 ∨ y v r l = 1) ∧
        (∀ r, ∑ v : V, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
        (∀ v, ∑ r : R, ∑ l ∈ accLevels r, y v r l ≤ 1) ∧
        (∀ r, ∀ l ∈ accLevels r, ∑ v : V, y v r l ≤ alf (orig r) (dest r) l) ∧
        (∀ r v, (∑ l ∈ accLevels r, y v r l) +
            (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) ≤
            G v (orig r)) ∧
        (∀ r v, ∀ l ∈ accLevels r,
          alf (orig r) (dest r) l + G v (orig r) - 1 ≤
            y v r l +
              (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
              (∑ v₁ ∈ let _ := Classical.decEq V; Finset.univ.erase v, y v₁ r l)) := Iff.rfl

/-- Objective function `\label{sp_obj}` of the allocation MILP `\label{eq:allocation}`:
$\sum_{r \in \mathcal{R}} \sum_{v \in \mathcal{V}} \sum_{l \in \mathcal{L}_r} R^N_{rl} y_{vrl}$. -/
def allocationProfit (rev : R → L → ℝ) (accLevels : R → Finset L) (y : V → R → L → ℝ) : ℝ :=
  ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l

lemma allocationProfit_def (rev : R → L → ℝ) (accLevels : R → Finset L) (y : V → R → L → ℝ) :
    allocationProfit rev accLevels y =
      ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l := rfl

@[simp, grind =]
lemma allocationProfit_apply (rev : R → L → ℝ) (accLevels : R → Finset L) (y : V → R → L → ℝ) :
    allocationProfit rev accLevels y =
      ∑ r : R, ∑ v : V, ∑ l ∈ accLevels r, rev r l * y v r l := rfl

/-- Optimal profit $Q(a, \lambda, \alpha)$ of the allocation MILP `\label{eq:allocation}`. -/
noncomputable def allocationOptProfit (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (rev : R → L → ℝ) (G : V → ι → ℝ) (alf : ι → ι → L → ℝ) : ℝ :=
  sSup {z : ℝ | ∃ y, IsAllocationFeasible orig dest rank accLevels G alf y ∧
    z = allocationProfit rev accLevels y}

lemma allocationOptProfit_def (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (rev : R → L → ℝ) (G : V → ι → ℝ) (alf : ι → ι → L → ℝ) :
    allocationOptProfit orig dest rank accLevels rev G alf =
      sSup {z : ℝ | ∃ y, IsAllocationFeasible orig dest rank accLevels G alf y ∧
        z = allocationProfit rev accLevels y} := rfl

/-- Vehicles located at station `i`: $\mathcal{V}_i = \{v \in \mathcal{V} : G_{v, i} = 1\}$. -/
noncomputable def vehiclesAt (G : V → ι → ℝ) (i : ι) : Finset V :=
  Finset.univ.filter fun v ↦ G v i = 1

lemma vehiclesAt_def (G : V → ι → ℝ) (i : ι) :
    vehiclesAt G i = Finset.univ.filter fun v ↦ G v i = 1 := rfl

@[simp, grind =]
lemma mem_vehiclesAt_iff (G : V → ι → ℝ) (i : ι) (v : V) :
    v ∈ vehiclesAt G i ↔ G v i = 1 := by
  simp [vehiclesAt]

/-- Number of higher-priority requests at `orig r` that accept the offered station-to-station price
under `alf`. -/
noncomputable def earlierAcceptedCount (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (alf : ι → ι → L → ℝ) (r : R) : ℕ :=
  ((priorityRequests orig rank r).filter fun q ↦
    ∃ l ∈ accLevels q, alf (orig q) (dest q) l = 1).card

lemma earlierAcceptedCount_def (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (alf : ι → ι → L → ℝ) (r : R) :
    earlierAcceptedCount orig dest rank accLevels alf r =
      ((priorityRequests orig rank r).filter fun q ↦
        ∃ l ∈ accLevels q, alf (orig q) (dest q) l = 1).card := rfl

lemma earlierAcceptedCount_apply (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (alf : ι → ι → L → ℝ) (r : R) :
    earlierAcceptedCount orig dest rank accLevels alf r =
      ((priorityRequests orig rank r).filter fun q ↦
        ∃ l ∈ accLevels q, alf (orig q) (dest q) l = 1).card := rfl

/-- Functional formalization of the repaired Appendix A greedy FCFS allocation (`\label{greedy_alg}`
with `break` after assigning the first available vehicle at station `i(r)`). -/
noncomputable def greedyFCFSY (orig dest : R → ι) (rank : R → ℕ)
    (accLevels : R → Finset L) (G : V → ι → ℝ) (alf : ι → ι → L → ℝ)
    (v : V) (r : R) (l : L) : ℝ :=
  let _ := Classical.propDecidable
  let k := earlierAcceptedCount orig dest rank accLevels alf r
  let V_i := vehiclesAt G (orig r)
  if h : l ∈ accLevels r ∧ alf (orig r) (dest r) l = 1 ∧ k < V_i.card then
    if (V_i.equivFin.symm ⟨k, h.2.2⟩).1 = v then 1 else 0
  else 0

private lemma earlierAcceptedCount_lt_of_rank_lt {orig dest : R → ι} {rank : R → ℕ}
    {accLevels : R → Finset L} {alf : ι → ι → L → ℝ} {q r : R}
    (hOrig : orig q = orig r) (hRank : rank q < rank r)
    (hAccQ : ∃ l ∈ accLevels q, alf (orig q) (dest q) l = 1) :
    earlierAcceptedCount orig dest rank accLevels alf q <
      earlierAcceptedCount orig dest rank accLevels alf r := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro p hp
    rw [Finset.mem_filter, mem_priorityRequests_iff] at hp ⊢
    exact ⟨⟨hp.1.1.trans hOrig, hp.1.2.trans hRank⟩, hp.2⟩
  · intro hEq
    have hMemR : q ∈ (priorityRequests orig rank r).filter
        (fun p ↦ ∃ l ∈ accLevels p, alf (orig p) (dest p) l = 1) := by
      rw [Finset.mem_filter, mem_priorityRequests_iff]
      exact ⟨⟨hOrig, hRank⟩, hAccQ⟩
    rw [← hEq, Finset.mem_filter, mem_priorityRequests_iff] at hMemR
    exact Nat.lt_irrefl _ hMemR.1.2

end AllocationMILPDefs

section AllocationMILPTheorems

variable {ι L R V : Type*} [Fintype R] [Fintype V] [Fintype L]

/-- **Feasibility of the repaired Appendix A greedy FCFS algorithm (`\label{app:alg}`)**:
under the standing assumptions that:
1. `G` is binary and each vehicle sits at most at one station
   (`∀ v i₁ i₂, G v i₁ = 1 → G v i₂ = 1 → i₁ = i₂`),
2. `alf` is binary with `∑ l, alf i j l = 1` for every station pair `(i, j)`,
3. customer arrival ranks `rank : R → ℕ` are distinct among requests at the same origin station
   (`∀ r₁ r₂, orig r₁ = orig r₂ → rank r₁ = rank r₂ → r₁ = r₂`),
the greedy FCFS allocation `greedyFCFSY` satisfies every constraint `\label{con_yr}`–`\label{con_l}`
of `\label{eq:allocation}`. -/
theorem isAllocationFeasible_greedyFCFSY {orig dest : R → ι} {rank : R → ℕ}
    {accLevels : R → Finset L} {G : V → ι → ℝ} {alf : ι → ι → L → ℝ}
    (hGBin : ∀ v i, G v i = 0 ∨ G v i = 1)
    (hGUniq : ∀ v i₁ i₂, G v i₁ = 1 → G v i₂ = 1 → i₁ = i₂)
    (hAlfBin : ∀ i j l, alf i j l = 0 ∨ alf i j l = 1)
    (hAlfSum : ∀ i j, ∑ l : L, alf i j l = 1)
    (hRankInj : ∀ r₁ r₂, orig r₁ = orig r₂ → rank r₁ = rank r₂ → r₁ = r₂) :
    IsAllocationFeasible orig dest rank accLevels G alf
      (greedyFCFSY orig dest rank accLevels G alf) := by
  classical
  let y := greedyFCFSY orig dest rank accLevels G alf
  have hAlfUniq : ∀ i j l₁ l₂, alf i j l₁ = 1 → alf i j l₂ = 1 → l₁ = l₂ := by
    intro i j l₁ l₂ h₁ h₂
    by_contra hne
    have hNonneg : ∀ l, 0 ≤ alf i j l := fun l ↦ by rcases hAlfBin i j l with h0 | h1 <;> linarith
    have hPair : alf i j l₁ + alf i j l₂ ≤ ∑ l : L, alf i j l := by
      have hLe := Finset.sum_le_sum_of_subset_of_nonneg
        (s := ({l₁, l₂} : Finset L)) (Finset.subset_univ _) (fun l _ _ ↦ hNonneg l)
      rwa [Finset.sum_pair hne] at hLe
    linarith [hAlfSum i j]
  have hyBin : ∀ v r l, y v r l = 0 ∨ y v r l = 1 := fun v r l ↦ by
    dsimp [y, greedyFCFSY]
    split_ifs <;> simp
  have hyNonneg : ∀ v r l, 0 ≤ y v r l := fun v r l ↦ by
    rcases hyBin v r l with h0 | h1 <;> linarith
  have hyEqOne_iff : ∀ v r l, y v r l = 1 ↔
      ∃ h : l ∈ accLevels r ∧ alf (orig r) (dest r) l = 1 ∧
        earlierAcceptedCount orig dest rank accLevels alf r < (vehiclesAt G (orig r)).card,
        ((vehiclesAt G (orig r)).equivFin.symm
          ⟨earlierAcceptedCount orig dest rank accLevels alf r, h.2.2⟩).1 = v := by
    intro v r l
    dsimp [y, greedyFCFSY]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩
    · exact ⟨fun h0 ↦ by norm_num at h0, fun ⟨_, hEq⟩ ↦ (h2 hEq).elim⟩
    · exact ⟨fun h0 ↦ by norm_num at h0, fun ⟨h1', _⟩ ↦ (h1 h1').elim⟩
  have hReqUniq : ∀ r v₁ l₁ v₂ l₂, y v₁ r l₁ = 1 → y v₂ r l₂ = 1 → v₁ = v₂ ∧ l₁ = l₂ := by
    intro r v₁ l₁ v₂ l₂ h₁ h₂
    rcases (hyEqOne_iff v₁ r l₁).mp h₁ with ⟨hA₁, hv₁⟩
    rcases (hyEqOne_iff v₂ r l₂).mp h₂ with ⟨hA₂, hv₂⟩
    exact ⟨hv₁.symm.trans hv₂, hAlfUniq (orig r) (dest r) l₁ l₂ hA₁.2.1 hA₂.2.1⟩
  have hVehUniq : ∀ v r₁ l₁ r₂ l₂, y v r₁ l₁ = 1 → y v r₂ l₂ = 1 → r₁ = r₂ ∧ l₁ = l₂ := by
    intro v r₁ l₁ r₂ l₂ h₁ h₂
    rcases (hyEqOne_iff v r₁ l₁).mp h₁ with ⟨hA₁, hv₁⟩
    rcases (hyEqOne_iff v r₂ l₂).mp h₂ with ⟨hA₂, hv₂⟩
    have hG₁ : G v (orig r₁) = 1 := by
      have hMem := ((vehiclesAt G (orig r₁)).equivFin.symm
        ⟨earlierAcceptedCount orig dest rank accLevels alf r₁, hA₁.2.2⟩).2
      rw [hv₁, mem_vehiclesAt_iff] at hMem
      exact hMem
    have hG₂ : G v (orig r₂) = 1 := by
      have hMem := ((vehiclesAt G (orig r₂)).equivFin.symm
        ⟨earlierAcceptedCount orig dest rank accLevels alf r₂, hA₂.2.2⟩).2
      rw [hv₂, mem_vehiclesAt_iff] at hMem
      exact hMem
    have hOrigEq : orig r₁ = orig r₂ := hGUniq v (orig r₁) (orig r₂) hG₁ hG₂
    have hIdxEq : earlierAcceptedCount orig dest rank accLevels alf r₁ =
        earlierAcceptedCount orig dest rank accLevels alf r₂ := by
      have hSubEq :
          (vehiclesAt G (orig r₁)).equivFin.symm
            ⟨earlierAcceptedCount orig dest rank accLevels alf r₁, hA₁.2.2⟩ =
          (vehiclesAt G (orig r₁)).equivFin.symm
            ⟨earlierAcceptedCount orig dest rank accLevels alf r₂, hOrigEq ▸ hA₂.2.2⟩ := by
        apply Subtype.ext
        rw [hv₁]
        have hTransport : ∀ {i₁ i₂ : ι} (h : i₁ = i₂) {m : ℕ} (hm : m < (vehiclesAt G i₂).card),
            ((vehiclesAt G i₁).equivFin.symm ⟨m, h ▸ hm⟩).1 =
              ((vehiclesAt G i₂).equivFin.symm ⟨m, hm⟩).1 := by
          intro i₁ i₂ h m hm
          cases h
          rfl
        rw [hTransport hOrigEq hA₂.2.2, hv₂]
      exact congrArg Fin.val ((vehiclesAt G (orig r₁)).equivFin.symm.injective hSubEq)
    have hReqEq : r₁ = r₂ := by
      rcases lt_trichotomy (rank r₁) (rank r₂) with hlt | heq | hgt
      · exfalso
        have hLt := earlierAcceptedCount_lt_of_rank_lt hOrigEq hlt ⟨l₁, hA₁.1, hA₁.2.1⟩
        omega
      · exact hRankInj r₁ r₂ hOrigEq heq
      · exfalso
        have hLt := earlierAcceptedCount_lt_of_rank_lt hOrigEq.symm hgt ⟨l₂, hA₂.1, hA₂.2.1⟩
        omega
    subst hReqEq
    exact ⟨rfl, hAlfUniq (orig r₁) (dest r₁) l₁ l₂ hA₁.2.1 hA₂.2.1⟩
  have hSumLeOne_V : ∀ (f : V → ℝ), (∀ x, f x = 0 ∨ f x = 1) →
      (∀ x x', f x = 1 → f x' = 1 → x = x') → ∑ x : V, f x ≤ 1 := by
    intro f hfBin hfUniq
    by_cases hEx : ∃ x : V, f x = 1
    · rcases hEx with ⟨x₀, hx₀⟩
      rw [Finset.sum_eq_single x₀ (fun x _ hne ↦ by
        rcases hfBin x with h0 | h1; · exact h0
        · exact (hne (hfUniq x x₀ h1 hx₀)).elim) (fun h ↦ (h (Finset.mem_univ x₀)).elim), hx₀]
    · push Not at hEx
      have hZ : ∑ x : V, f x = 0 := Finset.sum_eq_zero fun x _ ↦ by
        rcases hfBin x with h0 | h1; · exact h0
        · exact (hEx x h1).elim
      linarith
  have hSumLeOne_VL : ∀ (s : Finset (V × L)) (f : V × L → ℝ),
      (∀ x ∈ s, f x = 0 ∨ f x = 1) →
      (∀ x ∈ s, ∀ x' ∈ s, f x = 1 → f x' = 1 → x = x') → ∑ x ∈ s, f x ≤ 1 := by
    intro s f hfBin hfUniq
    by_cases hEx : ∃ x ∈ s, f x = 1
    · rcases hEx with ⟨x₀, hx₀s, hx₀⟩
      rw [Finset.sum_eq_single x₀ (fun x hxs hne ↦ by
        rcases hfBin x hxs with h0 | h1; · exact h0
        · exact (hne (hfUniq x hxs x₀ hx₀s h1 hx₀)).elim) (fun h ↦ (h hx₀s).elim), hx₀]
    · push Not at hEx
      have hZ : ∑ x ∈ s, f x = 0 := Finset.sum_eq_zero fun x hxs ↦ by
        rcases hfBin x hxs with h0 | h1; · exact h0
        · exact (hEx x hxs h1).elim
      linarith
  have hSumLeOne_RL : ∀ (s : Finset ((_ : R) × L)) (f : ((_ : R) × L) → ℝ),
      (∀ x ∈ s, f x = 0 ∨ f x = 1) →
      (∀ x ∈ s, ∀ x' ∈ s, f x = 1 → f x' = 1 → x = x') → ∑ x ∈ s, f x ≤ 1 := by
    intro s f hfBin hfUniq
    by_cases hEx : ∃ x ∈ s, f x = 1
    · rcases hEx with ⟨x₀, hx₀s, hx₀⟩
      rw [Finset.sum_eq_single x₀ (fun x hxs hne ↦ by
        rcases hfBin x hxs with h0 | h1; · exact h0
        · exact (hne (hfUniq x hxs x₀ hx₀s h1 hx₀)).elim) (fun h ↦ (h hx₀s).elim), hx₀]
    · push Not at hEx
      have hZ : ∑ x ∈ s, f x = 0 := Finset.sum_eq_zero fun x hxs ↦ by
        rcases hfBin x hxs with h0 | h1; · exact h0
        · exact (hEx x hxs h1).elim
      linarith
  refine ⟨hyBin, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [← Finset.sum_product']
    refine hSumLeOne_VL (Finset.univ ×ˢ accLevels r) (fun p ↦ y p.1 r p.2)
      (fun p _ ↦ hyBin p.1 r p.2) ?_
    rintro ⟨v₁, l₁⟩ _ ⟨v₂, l₂⟩ _ h₁ h₂
    exact Prod.ext (hReqUniq r v₁ l₁ v₂ l₂ h₁ h₂).1 (hReqUniq r v₁ l₁ v₂ l₂ h₁ h₂).2
  · intro v
    have hSig : ∑ r : R, ∑ l ∈ accLevels r, y v r l =
        ∑ p ∈ Finset.univ.sigma accLevels, y v p.1 p.2 :=
      (Finset.sum_sigma Finset.univ accLevels (fun p ↦ y v p.1 p.2)).symm
    change ∑ r : R, ∑ l ∈ accLevels r, y v r l ≤ 1
    rw [hSig]
    refine hSumLeOne_RL (Finset.univ.sigma accLevels) (fun p ↦ y v p.1 p.2)
      (fun p _ ↦ hyBin v p.1 p.2) ?_
    rintro ⟨r₁, l₁⟩ _ ⟨r₂, l₂⟩ _ h₁ h₂
    rcases hVehUniq v r₁ l₁ r₂ l₂ h₁ h₂ with ⟨rfl, rfl⟩
    rfl
  · intro r l hl
    rcases hAlfBin (orig r) (dest r) l with h0 | h1
    · rw [h0]
      have hZero : ∑ v : V, y v r l = 0 := Finset.sum_eq_zero fun v _ ↦ by
        rcases hyBin v r l with h0' | h1'
        · exact h0'
        · exfalso
          rcases (hyEqOne_iff v r l).mp h1' with ⟨hA, _⟩
          linarith [hA.2.1]
      linarith
    · rw [h1]
      exact hSumLeOne_V (fun v ↦ y v r l)
        (fun v ↦ hyBin v r l) fun v₁ v₂ hv₁ hv₂ ↦ (hReqUniq r v₁ l v₂ l hv₁ hv₂).1
  · intro r v
    rcases hGBin v (orig r) with hG0 | hG1
    · rw [hG0]
      have hZ1 : ∑ l ∈ accLevels r, y v r l = 0 := Finset.sum_eq_zero fun l _ ↦ by
        rcases hyBin v r l with h0 | h1
        · exact h0
        · exfalso
          rcases (hyEqOne_iff v r l).mp h1 with ⟨hA, hv⟩
          have hMem := ((vehiclesAt G (orig r)).equivFin.symm
            ⟨earlierAcceptedCount orig dest rank accLevels alf r, hA.2.2⟩).2
          rw [hv, mem_vehiclesAt_iff] at hMem
          linarith
      have hZ2 : ∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ = 0 := by
        refine Finset.sum_eq_zero fun r₁ hr₁ ↦ Finset.sum_eq_zero fun l₁ _ ↦ ?_
        have hOrigEq : orig r₁ = orig r := (mem_priorityRequests_iff orig rank r r₁).mp hr₁ |>.1
        rcases hyBin v r₁ l₁ with h0 | h1
        · exact h0
        · exfalso
          rcases (hyEqOne_iff v r₁ l₁).mp h1 with ⟨hA, hv⟩
          have hMem := ((vehiclesAt G (orig r₁)).equivFin.symm
            ⟨earlierAcceptedCount orig dest rank accLevels alf r₁, hA.2.2⟩).2
          rw [hv, mem_vehiclesAt_iff, hOrigEq] at hMem
          linarith
      linarith
    · rw [hG1]
      have hNotMem : r ∉ priorityRequests orig rank r := by
        rw [mem_priorityRequests_iff]
        rintro ⟨_, hlt⟩
        exact Nat.lt_irrefl _ hlt
      have hSub : insert r (priorityRequests orig rank r) ⊆ Finset.univ := Finset.subset_univ _
      have hSumLe :
          (∑ l ∈ accLevels r, y v r l) +
            (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) =
          ∑ r₁ ∈ insert r (priorityRequests orig rank r), ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ := by
        rw [Finset.sum_insert hNotMem]
      rw [hSumLe]
      calc ∑ r₁ ∈ insert r (priorityRequests orig rank r), ∑ l₁ ∈ accLevels r₁, y v r₁ l₁
          ≤ ∑ r₁ : R, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun r₁ _ _ ↦
              Finset.sum_nonneg fun l₁ _ ↦ hyNonneg v r₁ l₁
        _ ≤ 1 := by
            have hSig : ∑ r₁ : R, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ =
                ∑ p ∈ Finset.univ.sigma accLevels, y v p.1 p.2 :=
              (Finset.sum_sigma Finset.univ accLevels (fun p ↦ y v p.1 p.2)).symm
            rw [hSig]
            refine hSumLeOne_RL (Finset.univ.sigma accLevels) (fun p ↦ y v p.1 p.2)
              (fun p _ ↦ hyBin v p.1 p.2) ?_
            rintro ⟨r₁, l₁⟩ _ ⟨r₂, l₂⟩ _ h₁ h₂
            rcases hVehUniq v r₁ l₁ r₂ l₂ h₁ h₂ with ⟨rfl, rfl⟩
            rfl
  · intro r v l hl
    have hSumNonneg1 : 0 ≤ ∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hyNonneg _ _ _
    have hSumNonneg2 : 0 ≤ ∑ v₁ ∈ Finset.univ.erase v, y v₁ r l :=
      Finset.sum_nonneg fun _ _ ↦ hyNonneg _ _ _
    rcases hAlfBin (orig r) (dest r) l with hAlf0 | hAlf1
    · rcases hGBin v (orig r) with hG0 | hG1 <;> linarith [hyNonneg v r l]
    · rcases hGBin v (orig r) with hG0 | hG1
      · linarith [hyNonneg v r l]
      · rw [hAlf1, hG1]
        have hvMem : v ∈ vehiclesAt G (orig r) := (mem_vehiclesAt_iff G (orig r) v).mpr hG1
        let k := earlierAcceptedCount orig dest rank accLevels alf r
        let V_i := vehiclesAt G (orig r)
        by_cases hk : k < V_i.card
        · let v₀ : V := (V_i.equivFin.symm ⟨k, hk⟩).1
          have hv₀One : y v₀ r l = 1 :=
            (hyEqOne_iff v₀ r l).mpr ⟨⟨hl, hAlf1, hk⟩, rfl⟩
          change 1 + 1 - 1 ≤ y v r l +
              (∑ r₁ ∈ priorityRequests orig rank r, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) +
              (∑ v₁ ∈ Finset.univ.erase v, y v₁ r l)
          by_cases hvEq : v₀ = v
          · rw [← hvEq, hv₀One]
            have hS1 : 0 ≤ ∑ r₁ ∈ priorityRequests orig rank r,
                ∑ l₁ ∈ accLevels r₁, y v₀ r₁ l₁ := by subst hvEq; exact hSumNonneg1
            have hS2 : 0 ≤ ∑ v₁ ∈ Finset.univ.erase v₀, y v₁ r l := by
              subst hvEq; exact hSumNonneg2
            linarith
          · have hSingle : y v₀ r l ≤ ∑ v₁ ∈ Finset.univ.erase v, y v₁ r l :=
              Finset.single_le_sum (fun v₁ _ ↦ hyNonneg v₁ r l)
                (Finset.mem_erase.mpr ⟨hvEq, Finset.mem_univ v₀⟩)
            linarith [hyNonneg v r l]
        · have hCardLe : V_i.card ≤ k := le_of_not_gt hk
          let idx : ℕ := (V_i.equivFin ⟨v, hvMem⟩).1
          have hIdxLtCard : idx < V_i.card := (V_i.equivFin ⟨v, hvMem⟩).2
          have hIdxLtK : idx < k := lt_of_lt_of_le hIdxLtCard hCardLe
          let P : Finset R := (priorityRequests orig rank r).filter
            fun q ↦ ∃ l₁ ∈ accLevels q, alf (orig q) (dest q) l₁ = 1
          have hPCard : P.card = k := rfl
          have hCountMaps : ∀ q ∈ P, earlierAcceptedCount orig dest rank accLevels alf q < k := by
            intro q hq
            rw [Finset.mem_filter, mem_priorityRequests_iff] at hq
            exact earlierAcceptedCount_lt_of_rank_lt hq.1.1 hq.1.2 hq.2
          have hCountInj :
              Set.InjOn (earlierAcceptedCount orig dest rank accLevels alf) (P : Set R) := by
            intro q₁ hq₁ q₂ hq₂ hEq
            have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)
            have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)
            have hO1 := (mem_priorityRequests_iff orig rank r q₁).mp h1.1 |>.1
            have hO2 := (mem_priorityRequests_iff orig rank r q₂).mp h2.1 |>.1
            rcases lt_trichotomy (rank q₁) (rank q₂) with hlt | heq | hgt
            · have := earlierAcceptedCount_lt_of_rank_lt (hO1.trans hO2.symm) hlt h1.2
              omega
            · exact hRankInj q₁ q₂ (hO1.trans hO2.symm) heq
            · have := earlierAcceptedCount_lt_of_rank_lt (hO2.trans hO1.symm) hgt h2.2
              omega
          have hImageEq : P.image (earlierAcceptedCount orig dest rank accLevels alf) =
              Finset.range k := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro m hm
              rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
              exact Finset.mem_range.mpr (hCountMaps q hq)
            · rw [Finset.card_image_of_injOn hCountInj, Finset.card_range, hPCard]
          have hIdxMemImg : idx ∈ P.image (earlierAcceptedCount orig dest rank accLevels alf) := by
            rw [hImageEq]
            exact Finset.mem_range.mpr hIdxLtK
          rcases Finset.mem_image.mp hIdxMemImg with ⟨r₁, hr₁P, hr₁Count⟩
          have hr₁Mem := Finset.mem_filter.mp hr₁P
          have hr₁Prio : r₁ ∈ priorityRequests orig rank r := hr₁Mem.1
          have hr₁Orig : orig r₁ = orig r :=
            (mem_priorityRequests_iff orig rank r r₁).mp hr₁Prio |>.1
          rcases hr₁Mem.2 with ⟨l₁, hl₁Acc, hl₁Alf⟩
          have hr₁CountLt : earlierAcceptedCount orig dest rank accLevels alf r₁ <
              (vehiclesAt G (orig r₁)).card := by
            rw [hr₁Count, hr₁Orig]; exact hIdxLtCard
          have hvAssigned : y v r₁ l₁ = 1 := by
            refine (hyEqOne_iff v r₁ l₁).mpr ⟨⟨hl₁Acc, hl₁Alf, hr₁CountLt⟩, ?_⟩
            have hSubTransport : ∀ {i₁ i₂ : ι} (h : i₁ = i₂) (hv₂ : v ∈ vehiclesAt G i₂)
                (m : ℕ) (hm₁ : m < (vehiclesAt G i₁).card),
                m = ((vehiclesAt G i₂).equivFin ⟨v, hv₂⟩).1 →
                ((vehiclesAt G i₁).equivFin.symm ⟨m, hm₁⟩).1 = v := by
              intro i₁ i₂ h hv₂ m hm₁ hEq
              cases h
              have hFinEq : (⟨m, hm₁⟩ : Fin (vehiclesAt G i₁).card) =
                  (vehiclesAt G i₁).equivFin ⟨v, hv₂⟩ := Fin.ext hEq
              rw [hFinEq, Equiv.symm_apply_apply]
            exact hSubTransport hr₁Orig hvMem
              (earlierAcceptedCount orig dest rank accLevels alf r₁) hr₁CountLt
              hr₁Count
          have hSingleInner : y v r₁ l₁ ≤ ∑ l' ∈ accLevels r₁, y v r₁ l' :=
            Finset.single_le_sum (fun l' _ ↦ hyNonneg v r₁ l') hl₁Acc
          have hSingleOuter : (∑ l' ∈ accLevels r₁, y v r₁ l') ≤
              ∑ r' ∈ priorityRequests orig rank r, ∑ l' ∈ accLevels r', y v r' l' :=
            Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun l' _ ↦ hyNonneg v r' l') hr₁Prio
          linarith [hyNonneg v r l]

/-- **FCFS service characterization and optimality of `\label{greedy_alg}` (`\label{app:alg}`)**:
under the standing assumptions of `isAllocationFeasible_greedyFCFSY`, in *every* feasible
allocation `y` of `\label{eq:allocation}`, request `r` is served at level `l` (`∑ v, y v r l = 1`)
if and only if `l ∈ accLevels r`, `alf (orig r) (dest r) l = 1`, and
`earlierAcceptedCount orig dest rank accLevels alf r < (vehiclesAt G (orig r)).card`. -/
theorem sum_vehicles_eq_of_isAllocationFeasible {orig dest : R → ι} {rank : R → ℕ}
    {accLevels : R → Finset L} {G : V → ι → ℝ} {alf : ι → ι → L → ℝ} {y : V → R → L → ℝ}
    (hGBin : ∀ v i, G v i = 0 ∨ G v i = 1)
    (hAlfBin : ∀ i j l, alf i j l = 0 ∨ alf i j l = 1)
    (hAlfSum : ∀ i j, ∑ l : L, alf i j l = 1)
    (hRankInj : ∀ r₁ r₂, orig r₁ = orig r₂ → rank r₁ = rank r₂ → r₁ = r₂)
    (hy : IsAllocationFeasible orig dest rank accLevels G alf y)
    (r : R) (l : L) (hl : l ∈ accLevels r) :
    ∑ v : V, y v r l =
      if alf (orig r) (dest r) l = 1 ∧
          earlierAcceptedCount orig dest rank accLevels alf r < (vehiclesAt G (orig r)).card
      then 1 else 0 := by
  classical
  have hyNonneg : ∀ v r' l', 0 ≤ y v r' l' := fun v r' l' ↦ by
    rcases hy.1 v r' l' with h0 | h1 <;> linarith
  have hAlfUniq : ∀ i j l₁ l₂, alf i j l₁ = 1 → alf i j l₂ = 1 → l₁ = l₂ := by
    intro i j l₁ l₂ h₁ h₂
    by_contra hne
    have hNonneg : ∀ l', 0 ≤ alf i j l' := fun l' ↦ by
      rcases hAlfBin i j l' with h0 | h1 <;> linarith
    have hPair : alf i j l₁ + alf i j l₂ ≤ ∑ l' : L, alf i j l' := by
      have hLe := Finset.sum_le_sum_of_subset_of_nonneg
        (s := ({l₁, l₂} : Finset L)) (Finset.subset_univ _) (fun l' _ _ ↦ hNonneg l')
      rwa [Finset.sum_pair hne] at hLe
    linarith [hAlfSum i j]
  have hInd : ∀ n : ℕ, ∀ r' : R, rank r' = n →
      ∑ v : V, ∑ l' ∈ accLevels r', y v r' l' =
        if (∃ l' ∈ accLevels r', alf (orig r') (dest r') l' = 1) ∧
            earlierAcceptedCount orig dest rank accLevels alf r' <
              (vehiclesAt G (orig r')).card
        then 1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r' hr'
      have hNotAccZero : ∀ q : R,
          (¬ ∃ l' ∈ accLevels q, alf (orig q) (dest q) l' = 1) →
          ∑ v : V, ∑ l' ∈ accLevels q, y v q l' = 0 := by
        intro q hNot
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l' hl' ↦ ?_
        have hAlf0 : alf (orig q) (dest q) l' = 0 := by
          rcases hAlfBin (orig q) (dest q) l' with h0 | h1
          · exact h0
          · exact (hNot ⟨l', hl', h1⟩).elim
        have hLe := hy.2.2.2.1 q l' hl'
        rw [hAlf0] at hLe
        exact le_antisymm hLe (Finset.sum_nonneg fun v _ ↦ hyNonneg v q l')
      let P : Finset R := (priorityRequests orig rank r').filter
        fun q ↦ ∃ l₁ ∈ accLevels q, alf (orig q) (dest q) l₁ = 1
      have hEarlierSum :
          ∑ v : V, ∑ r₁ ∈ priorityRequests orig rank r', ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ =
            (min (earlierAcceptedCount orig dest rank accLevels alf r')
              (vehiclesAt G (orig r')).card : ℝ) := by
        rw [Finset.sum_comm]
        have hFilter :
            ∑ r₁ ∈ priorityRequests orig rank r', ∑ v : V, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ =
            ∑ r₁ ∈ P, ∑ v : V, ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hNotP ↦ ?_).symm
          have hNotAcc : ¬ ∃ l₁ ∈ accLevels q, alf (orig q) (dest q) l₁ = 1 := fun hAcc ↦
            hNotP (Finset.mem_filter.mpr ⟨hq, hAcc⟩)
          exact hNotAccZero q hNotAcc
        rw [hFilter]
        have hTerm : ∀ q ∈ P,
            ∑ v : V, ∑ l₁ ∈ accLevels q, y v q l₁ =
              if earlierAcceptedCount orig dest rank accLevels alf q <
                  (vehiclesAt G (orig r')).card then 1 else 0 := by
          intro q hq
          have hqMem := Finset.mem_filter.mp hq
          have hqPrio := (mem_priorityRequests_iff orig rank r' q).mp hqMem.1
          have hIh := ih (rank q) (hr' ▸ hqPrio.2) q rfl
          rw [hIh, hqPrio.1]
          split_ifs with hA hB hB <;> simp_all
        rw [Finset.sum_congr rfl hTerm]
        let k := earlierAcceptedCount orig dest rank accLevels alf r'
        have hCountMaps : ∀ q ∈ P, earlierAcceptedCount orig dest rank accLevels alf q < k := by
          intro q hq
          rw [Finset.mem_filter, mem_priorityRequests_iff] at hq
          exact earlierAcceptedCount_lt_of_rank_lt hq.1.1 hq.1.2 hq.2
        have hCountInj :
            Set.InjOn (earlierAcceptedCount orig dest rank accLevels alf) (P : Set R) := by
          intro q₁ hq₁ q₂ hq₂ hEq
          have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)
          have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)
          have hO1 := (mem_priorityRequests_iff orig rank r' q₁).mp h1.1 |>.1
          have hO2 := (mem_priorityRequests_iff orig rank r' q₂).mp h2.1 |>.1
          rcases lt_trichotomy (rank q₁) (rank q₂) with hlt | heq | hgt
          · have := earlierAcceptedCount_lt_of_rank_lt (hO1.trans hO2.symm) hlt h1.2
            omega
          · exact hRankInj q₁ q₂ (hO1.trans hO2.symm) heq
          · have := earlierAcceptedCount_lt_of_rank_lt (hO2.trans hO1.symm) hgt h2.2
            omega
        have hImageEq : P.image (earlierAcceptedCount orig dest rank accLevels alf) =
            Finset.range k := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro m hm
            rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
            exact Finset.mem_range.mpr (hCountMaps q hq)
          · rw [Finset.card_image_of_injOn hCountInj, Finset.card_range]
            rfl
        have hReindex :
            ∑ q ∈ P, (if earlierAcceptedCount orig dest rank accLevels alf q <
                (vehiclesAt G (orig r')).card then (1 : ℝ) else 0) =
            ∑ m ∈ Finset.range k,
              (if m < (vehiclesAt G (orig r')).card then (1 : ℝ) else 0) := by
          rw [← hImageEq, Finset.sum_image (fun x hx y hy hxy ↦ hCountInj hx hy hxy)]
        rw [hReindex]
        have hFiltRange :
            (Finset.range k).filter (fun m ↦ m < (vehiclesAt G (orig r')).card) =
              Finset.range (min k (vehiclesAt G (orig r')).card) := by
          ext m
          simp [Finset.mem_range, lt_min_iff]
        rw [← Finset.sum_filter, hFiltRange, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, Nat.cast_min]
      have hGSum : ∑ v : V, G v (orig r') = ((vehiclesAt G (orig r')).card : ℝ) := by
        rw [vehiclesAt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rcases hGBin v (orig r') with h0 | h1
        · simp [h0]
        · simp [h1]
      split_ifs with hCond
      · rcases hCond with ⟨⟨l₀, hl₀Acc, hl₀Alf⟩, hKLt⟩
        have hExistsFreeV : ∃ v : V, G v (orig r') = 1 ∧
            ∑ r₁ ∈ priorityRequests orig rank r', ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ = 0 := by
          by_contra hNone
          push Not at hNone
          have hGeOne : ∀ v ∈ vehiclesAt G (orig r'),
              (1 : ℝ) ≤ ∑ r₁ ∈ priorityRequests orig rank r', ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ := by
            intro v hv
            have hvG : G v (orig r') = 1 := (mem_vehiclesAt_iff G (orig r') v).mp hv
            have hNeZero := hNone v hvG
            have hExOne : ∃ r₁ ∈ priorityRequests orig rank r', ∃ l₁ ∈ accLevels r₁,
                y v r₁ l₁ = 1 := by
              by_contra hNoOne
              push Not at hNoOne
              apply hNeZero
              refine Finset.sum_eq_zero fun r₁ hr₁ ↦ Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
              rcases hy.1 v r₁ l₁ with h0 | h1
              · exact h0
              · exact (hNoOne r₁ hr₁ l₁ hl₁ h1).elim
            rcases hExOne with ⟨r₁, hr₁, l₁, hl₁, hy1⟩
            have h1 : y v r₁ l₁ ≤ ∑ l' ∈ accLevels r₁, y v r₁ l' :=
              Finset.single_le_sum (fun l' _ ↦ hyNonneg v r₁ l') hl₁
            have h2 : ∑ l' ∈ accLevels r₁, y v r₁ l' ≤
                ∑ r'' ∈ priorityRequests orig rank r', ∑ l' ∈ accLevels r'', y v r'' l' :=
              Finset.single_le_sum
                (fun r'' _ ↦ Finset.sum_nonneg fun l' _ ↦ hyNonneg v r'' l') hr₁
            linarith
          have hSumGeCard : ((vehiclesAt G (orig r')).card : ℝ) ≤
              ∑ v : V, ∑ r₁ ∈ priorityRequests orig rank r', ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ := by
            calc ((vehiclesAt G (orig r')).card : ℝ)
                = ∑ _v ∈ vehiclesAt G (orig r'), (1 : ℝ) := by simp
              _ ≤ ∑ v ∈ vehiclesAt G (orig r'),
                    ∑ r₁ ∈ priorityRequests orig rank r', ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ :=
                  Finset.sum_le_sum hGeOne
              _ ≤ ∑ v : V,
                    ∑ r₁ ∈ priorityRequests orig rank r', ∑ l₁ ∈ accLevels r₁, y v r₁ l₁ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦
                    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hyNonneg _ _ _
          have hMinLe : min (earlierAcceptedCount orig dest rank accLevels alf r' : ℝ)
              ((vehiclesAt G (orig r')).card : ℝ) =
              (earlierAcceptedCount orig dest rank accLevels alf r' : ℝ) :=
            min_eq_left (Nat.cast_le.mpr hKLt.le)
          rw [hEarlierSum, hMinLe] at hSumGeCard
          have hNat : (vehiclesAt G (orig r')).card ≤
              earlierAcceptedCount orig dest rank accLevels alf r' :=
            Nat.cast_le.mp hSumGeCard
          omega
        rcases hExistsFreeV with ⟨v₀, hv₀G, hv₀Free⟩
        have hConL := hy.2.2.2.2.2 r' v₀ l₀ hl₀Acc
        rw [hl₀Alf, hv₀G, hv₀Free] at hConL
        have hSumV : y v₀ r' l₀ + ∑ v₁ ∈ Finset.univ.erase v₀, y v₁ r' l₀ =
            ∑ v : V, y v r' l₀ :=
          Finset.add_sum_erase Finset.univ (fun v ↦ y v r' l₀) (Finset.mem_univ v₀)
        have hSumL₀Ge : 1 ≤ ∑ v : V, y v r' l₀ := by linarith
        have hTotalGe : 1 ≤ ∑ v : V, ∑ l' ∈ accLevels r', y v r' l' := by
          rw [Finset.sum_comm]
          exact hSumL₀Ge.trans (Finset.single_le_sum
            (fun l' _ ↦ Finset.sum_nonneg fun v _ ↦ hyNonneg v r' l') hl₀Acc)
        exact le_antisymm (hy.2.1 r') hTotalGe
      · by_cases hAcc : ∃ l' ∈ accLevels r', alf (orig r') (dest r') l' = 1
        · have hCardLe : (vehiclesAt G (orig r')).card ≤
              earlierAcceptedCount orig dest rank accLevels alf r' := by
            by_contra hLt
            exact hCond ⟨hAcc, lt_of_not_ge hLt⟩
          have hSumZ :
              (∑ v : V, ∑ l' ∈ accLevels r', y v r' l') +
              (∑ v : V, ∑ r₁ ∈ priorityRequests orig rank r', ∑ l₁ ∈ accLevels r₁, y v r₁ l₁) ≤
              ∑ v : V, G v (orig r') := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun v _ ↦ hy.2.2.2.2.1 r' v
          have hMinRight : min (earlierAcceptedCount orig dest rank accLevels alf r' : ℝ)
              ((vehiclesAt G (orig r')).card : ℝ) = ((vehiclesAt G (orig r')).card : ℝ) :=
            min_eq_right (Nat.cast_le.mpr hCardLe)
          rw [hEarlierSum, hMinRight, hGSum] at hSumZ
          have hNonneg : 0 ≤ ∑ v : V, ∑ l' ∈ accLevels r', y v r' l' :=
            Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun l' _ ↦ hyNonneg v r' l'
          linarith
        · exact hNotAccZero r' hAcc
  have hTot := hInd (rank r) r rfl
  split_ifs with hCond
  · rcases hCond with ⟨hAlf1, hKLt⟩
    have hExAcc : ∃ l' ∈ accLevels r, alf (orig r) (dest r) l' = 1 := ⟨l, hl, hAlf1⟩
    rw [ite_eq_left ⟨hExAcc, hKLt⟩] at hTot
    have hOthers : ∀ l' ∈ accLevels r, l' ≠ l → ∑ v : V, y v r l' = 0 := by
      intro l' hl' hne
      have hAlf0 : alf (orig r) (dest r) l' = 0 := by
        rcases hAlfBin (orig r) (dest r) l' with h0 | h1
        · exact h0
        · exact (hne (hAlfUniq (orig r) (dest r) l' l h1 hAlf1)).elim
      have hLe := hy.2.2.2.1 r l' hl'
      rw [hAlf0] at hLe
      exact le_antisymm hLe (Finset.sum_nonneg fun v _ ↦ hyNonneg v r l')
    rw [Finset.sum_comm, Finset.sum_eq_single l (fun l' hl' hne ↦ hOthers l' hl' hne)
      (fun h ↦ (h hl).elim)] at hTot
    exact hTot
  · by_cases hAlf1 : alf (orig r) (dest r) l = 1
    · have hNotLt : ¬ earlierAcceptedCount orig dest rank accLevels alf r <
          (vehiclesAt G (orig r)).card := fun hlt ↦ hCond ⟨hAlf1, hlt⟩
      rw [ite_eq_right (fun h ↦ hNotLt h.2)] at hTot
      have hSingle : ∑ v : V, y v r l ≤ ∑ v : V, ∑ l' ∈ accLevels r, y v r l' := by
        rw [Finset.sum_comm]
        exact Finset.single_le_sum
          (fun l' _ ↦ Finset.sum_nonneg fun v _ ↦ hyNonneg v r l') hl
      have hNonneg : 0 ≤ ∑ v : V, y v r l := Finset.sum_nonneg fun v _ ↦ hyNonneg v r l
      linarith
    · have hAlf0 : alf (orig r) (dest r) l = 0 := by
        rcases hAlfBin (orig r) (dest r) l with h0 | h1
        · exact h0
        · exact (hAlf1 h1).elim
      have hLe := hy.2.2.2.1 r l hl
      rw [hAlf0] at hLe
      exact le_antisymm hLe (Finset.sum_nonneg fun v _ ↦ hyNonneg v r l)

/-- **Optimality of the repaired Appendix A greedy FCFS algorithm (`\label{app:alg}`)**:
every feasible allocation `y` of `\label{eq:allocation}` has the exact same objective value as
`greedyFCFSY`. -/
theorem allocationProfit_eq_greedyFCFSY {orig dest : R → ι} {rank : R → ℕ}
    {accLevels : R → Finset L} {rev : R → L → ℝ} {G : V → ι → ℝ} {alf : ι → ι → L → ℝ}
    {y : V → R → L → ℝ}
    (hGBin : ∀ v i, G v i = 0 ∨ G v i = 1)
    (hGUniq : ∀ v i₁ i₂, G v i₁ = 1 → G v i₂ = 1 → i₁ = i₂)
    (hAlfBin : ∀ i j l, alf i j l = 0 ∨ alf i j l = 1)
    (hAlfSum : ∀ i j, ∑ l : L, alf i j l = 1)
    (hRankInj : ∀ r₁ r₂, orig r₁ = orig r₂ → rank r₁ = rank r₂ → r₁ = r₂)
    (hy : IsAllocationFeasible orig dest rank accLevels G alf y) :
    allocationProfit rev accLevels y =
      allocationProfit rev accLevels (greedyFCFSY orig dest rank accLevels G alf) := by
  have hGreedy := isAllocationFeasible_greedyFCFSY
    (accLevels := accLevels) (dest := dest) hGBin hGUniq hAlfBin hAlfSum hRankInj
  simp only [allocationProfit_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_vehicles_eq_of_isAllocationFeasible hGBin hAlfBin hAlfSum hRankInj hy r l hl,
    sum_vehicles_eq_of_isAllocationFeasible hGBin hAlfBin hAlfSum hRankInj hGreedy r l hl]

/-- **Exact optimal value theorem for `\label{eq:allocation}`**:
`allocationOptProfit` is attained by `greedyFCFSY`. -/
theorem allocationOptProfit_eq_greedyFCFSY {orig dest : R → ι} {rank : R → ℕ}
    {accLevels : R → Finset L} {rev : R → L → ℝ} {G : V → ι → ℝ} {alf : ι → ι → L → ℝ}
    (hGBin : ∀ v i, G v i = 0 ∨ G v i = 1)
    (hGUniq : ∀ v i₁ i₂, G v i₁ = 1 → G v i₂ = 1 → i₁ = i₂)
    (hAlfBin : ∀ i j l, alf i j l = 0 ∨ alf i j l = 1)
    (hAlfSum : ∀ i j, ∑ l : L, alf i j l = 1)
    (hRankInj : ∀ r₁ r₂, orig r₁ = orig r₂ → rank r₁ = rank r₂ → r₁ = r₂) :
    allocationOptProfit orig dest rank accLevels rev G alf =
      allocationProfit rev accLevels (greedyFCFSY orig dest rank accLevels G alf) := by
  have hGreedy := isAllocationFeasible_greedyFCFSY
    (accLevels := accLevels) (dest := dest) hGBin hGUniq hAlfBin hAlfSum hRankInj
  rw [allocationOptProfit_def]
  have hSetEq :
      {z : ℝ | ∃ y, IsAllocationFeasible orig dest rank accLevels G alf y ∧
        z = allocationProfit rev accLevels y} =
      {allocationProfit rev accLevels (greedyFCFSY orig dest rank accLevels G alf)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact allocationProfit_eq_greedyFCFSY hGBin hGUniq hAlfBin hAlfSum hRankInj hy
    · intro hz
      exact ⟨greedyFCFSY orig dest rank accLevels G alf, hGreedy, hz⟩
  rw [hSetEq, csSup_singleton]

end AllocationMILPTheorems

/-! ### 3. Appendix B extensive MILP (`\label{app: MILP form}`) -/

section ExtensiveMILPDefs

variable {ι L R V : Type*} [Fintype ι] [Fintype L] [Fintype R] [Fintype V]

/-- Feasibility predicate for the extensive MILP formulation `\label{compact_formulation}` in
Appendix B (`\label{app: MILP form}`). -/
def IsExtensiveMILPFeasible (d : ι → ι → ℝ) (S : ℕ)
    (orig dest : R → ι) (rank : R → ℕ) (accLevels : R → Finset L) (G : V → ι → ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (y : V → R → L → ℝ) : Prop :=
  IsPricingFeasible d S a lam alf ∧
    IsAllocationFeasible orig dest rank accLevels G alf y

lemma isExtensiveMILPFeasible_def (d : ι → ι → ℝ) (S : ℕ)
    (orig dest : R → ι) (rank : R → ℕ) (accLevels : R → Finset L) (G : V → ι → ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (y : V → R → L → ℝ) :
    IsExtensiveMILPFeasible d S orig dest rank accLevels G a lam alf y =
      (IsPricingFeasible d S a lam alf ∧
        IsAllocationFeasible orig dest rank accLevels G alf y) := rfl

@[simp, grind =]
lemma isExtensiveMILPFeasible_iff (d : ι → ι → ℝ) (S : ℕ)
    (orig dest : R → ι) (rank : R → ℕ) (accLevels : R → Finset L) (G : V → ι → ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (y : V → R → L → ℝ) :
    IsExtensiveMILPFeasible d S orig dest rank accLevels G a lam alf y ↔
      IsPricingFeasible d S a lam alf ∧
        IsAllocationFeasible orig dest rank accLevels G alf y := Iff.rfl

/-- **Exact equivalence of the extensive MILP (Appendix B) and the bilevel pricing problem
(Section 4 + Section 6.1)**. -/
theorem extensiveMILPOptValue_eq_pricingOptValue {d : ι → ι → ℝ} {S : ℕ}
    {orig dest : R → ι} {rank : R → ℕ} {accLevels : R → Finset L}
    {rev : R → L → ℝ} {G : V → ι → ℝ}
    (hGBin : ∀ v i, G v i = 0 ∨ G v i = 1)
    (hGUniq : ∀ v i₁ i₂, G v i₁ = 1 → G v i₂ = 1 → i₁ = i₂)
    (hRankInj : ∀ r₁ r₂, orig r₁ = orig r₂ → rank r₁ = rank r₂ → r₁ = r₂) :
    sSup {z : ℝ | ∃ (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (y : V → R → L → ℝ),
        IsExtensiveMILPFeasible d S orig dest rank accLevels G a lam alf y ∧
        z = allocationProfit rev accLevels y} =
      pricingOptValue d S (fun _ _ alf ↦
        allocationOptProfit orig dest rank accLevels rev G alf) := by
  let S_ext : Set ℝ :=
    {z : ℝ | ∃ (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (y : V → R → L → ℝ),
      IsExtensiveMILPFeasible d S orig dest rank accLevels G a lam alf y ∧
      z = allocationProfit rev accLevels y}
  let S_pri : Set ℝ :=
    {z : ℝ | ∃ (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ), IsPricingFeasible d S a lam alf ∧
      z = allocationOptProfit orig dest rank accLevels rev G alf}
  have hSetEq : S_ext = S_pri := by
    ext z
    simp only [S_ext, S_pri, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, lam, alf, y, ⟨hP, hy⟩, rfl⟩
      refine ⟨a, lam, alf, hP, ?_⟩
      rw [allocationOptProfit_eq_greedyFCFSY
        (dest := dest) (accLevels := accLevels) (rev := rev)
        hGBin hGUniq hP.2.2.1 hP.2.2.2.2.2.2.2 hRankInj,
        allocationProfit_eq_greedyFCFSY
          (dest := dest) (accLevels := accLevels) (rev := rev)
          hGBin hGUniq hP.2.2.1 hP.2.2.2.2.2.2.2 hRankInj hy]
    · rintro ⟨a, lam, alf, hP, rfl⟩
      refine ⟨a, lam, alf, greedyFCFSY orig dest rank accLevels G alf,
        ⟨hP, isAllocationFeasible_greedyFCFSY hGBin hGUniq hP.2.2.1 hP.2.2.2.2.2.2.2 hRankInj⟩, ?_⟩
      exact allocationOptProfit_eq_greedyFCFSY
        (dest := dest) (accLevels := accLevels) (rev := rev)
        hGBin hGUniq hP.2.2.1 hP.2.2.2.2.2.2.2 hRankInj
  rw [pricingOptValue_def]
  exact congrArg sSup hSetEq

end ExtensiveMILPDefs

/-! ### 4. Appendix A loop-bug counterexample -/

section LoopCounterexample

/-- **Counterexample for `\label{greedy_alg}` without `break` (`\label{app:alg}`)**:
with 1 station (`Fin 1`), 1 price level (`Fin 1`), 1 request (`Fin 1`) accepting level `0`, and
2 available vehicles (`Fin 2`) at station `0`, executing the literal inner loop of
`\label{greedy_alg}` without exiting after assigning the first vehicle sets `y v 0 0 = 1` for both
`v ∈ Fin 2`, giving `∑ v, ∑ l, y v 0 l = 2 > 1` and violating `\label{con_yr}`. -/
theorem exists_algorithm1_without_break_infeasible :
    let orig : Fin 1 → Fin 1 := fun _ ↦ 0
    let dest : Fin 1 → Fin 1 := fun _ ↦ 0
    let rank : Fin 1 → ℕ := fun _ ↦ 0
    let accLevels : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
    let G : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let alf : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let yNoBreak : Fin 2 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    ¬ IsAllocationFeasible orig dest rank accLevels G alf yNoBreak := by
  intro orig dest rank accLevels G alf yNoBreak hFeas
  have hConYr := hFeas.2.1 0
  simp [accLevels, yNoBreak] at hConYr

end LoopCounterexample

end Papers.arxiv_2312_01489
