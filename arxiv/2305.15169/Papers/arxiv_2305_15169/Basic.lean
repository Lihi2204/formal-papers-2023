/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Ricardo Gázquez, Juan
   Miguel Morales, Salvador Pineda, "The Cooperative Maximal Covering Location Problem with
   ordered partial attractions", arXiv:2305.15169, https://arxiv.org/abs/2305.15169, DOI:
   https://doi.org/10.1016/j.cor.2024.106782. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Parameters, Location Constraints, and Attraction Primitives for OCMCLP

Data structures, standing-assumption predicates, first-level multiperiod facility location
constraints, partial customer attractions, and covering objective for the Cooperative Maximal
Covering Location Problem with ordered partial attractions (OCMCLP).

## Main declarations

- **Problem instance and plans**: `Papers.arxiv_2305_15169.OcmclpInstance`,
  `Papers.arxiv_2305_15169.LocationPlan`.
- **Standing assumptions**: `Papers.arxiv_2305_15169.HasNonnegAttraction`,
  `Papers.arxiv_2305_15169.HasMonotoneAttraction`,
  `Papers.arxiv_2305_15169.HasMonotoneCost`, `Papers.arxiv_2305_15169.HasNonnegOmfWeight`,
  `Papers.arxiv_2305_15169.HasAntitoneOmfWeight`,
  `Papers.arxiv_2305_15169.HasNonnegWeight`, `Papers.arxiv_2305_15169.HasPosWeight`,
  `Papers.arxiv_2305_15169.HasPositiveTypes`.
- **First-level location constraints and derived quantities**: `Papers.arxiv_2305_15169.xPrev`,
  `Papers.arxiv_2305_15169.cumulCost`, `Papers.arxiv_2305_15169.cumulBudget`,
  `Papers.arxiv_2305_15169.typeLevelSum`, `Papers.arxiv_2305_15169.IsLocationFeasible`,
  `Papers.arxiv_2305_15169.partialAttraction`, `Papers.arxiv_2305_15169.maxTypeAttraction`,
  `Papers.arxiv_2305_15169.barTypeIndex`, `Papers.arxiv_2305_15169.coveringObjective`.
- **API and bounds**: `_def`, `_iff` / `_apply`, nonnegativity, upper-bound by
  `maxTypeAttraction`, monotone attraction bounds above `barTypeIndex`, and `coveringObjective`
  monotonicity.

## Source correspondence

Section 2 of
Domínguez, Gázquez, Morales, and Pineda, *The Cooperative Maximal Covering Location Problem with
ordered partial attractions* (`arXiv:2305.15169`):
- Instance parameters (`\mathcal{J}`, `\mathcal{K}_j`, `\mathcal{T}`, `\mathcal{I}`,
  `\mathcal{S}`, `b^t`, `c_{jk}^t`, `n_i^t`, `T_i^{ts}`, `a_{ijk}^{ts}`, `\lambda_{ir}`):
  `Papers.arxiv_2305_15169.OcmclpInstance`.
- `\eqref{BL1_budgettemporal}`–`\eqref{BL1_xbinaria}`:
  `Papers.arxiv_2305_15169.IsLocationFeasible`.
- `\eqref{BL1_OF1}`: `Papers.arxiv_2305_15169.coveringObjective`.
- `\eqref{def_varuparciales}`, `\eqref{BL1_covering}`:
  `Papers.arxiv_2305_15169.partialAttraction`.
-/

@[expose] public section

namespace Papers.arxiv_2305_15169

open Optimization

/-! ### 1. Problem instance and location plans -/

/-- Problem parameters for a multiperiod stochastic OCMCLP instance indexed by customer classes
`I` and scenarios `S`, with `numLocations` candidate facility sites, `numPeriods` time periods,
and `numTypes j` facility types at each site `j`. -/
@[ext]
structure OcmclpInstance (I S : Type*) where
  /-- Number of candidate facility locations `|𝒥|`. -/
  numLocations : ℕ
  /-- Number of planning periods `|𝒯|`. -/
  numPeriods : ℕ
  /-- Number of facility types `|𝒦_j|` available at candidate location `j`. -/
  numTypes : Fin numLocations → ℕ
  /-- Per-period investment budget `b^t`. -/
  budget : Fin numPeriods → ℝ
  /-- Cost `c_{jk}^t` of installing/upgrading to facility type `k` at site `j` in period `t`. -/
  cost : ∀ j : Fin numLocations, Fin (numTypes j) → Fin numPeriods → ℝ
  /-- Importance weight `n_i^t` of customer class `i` in period `t`. -/
  weight : I → Fin numPeriods → ℝ
  /-- Covering threshold `T_i^{ts}` of customer class `i` in period `t`, scenario `s`. -/
  threshold : I → Fin numPeriods → S → ℝ
  /-- Partial attraction `a_{ijk}^{ts}` of facility type `k` at site `j` for `(i, t, s)`. -/
  attraction : I → ∀ j : Fin numLocations, Fin (numTypes j) → Fin numPeriods → S → ℝ
  /-- Ordered median weights `λ_{ir}` assigned to sorted partial attractions for class `i`. -/
  omfWeight : I → Fin numLocations → ℝ

/-- First-level location and customer-covering decision pair `(x, z)` for an OCMCLP instance. -/
@[ext]
structure LocationPlan {I S : Type*} (inst : OcmclpInstance I S) where
  /-- Binary location decision `x_{jk}^t`. -/
  x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ
  /-- Customer coverage variable `z_i^{ts}`. -/
  z : I → Fin inst.numPeriods → S → ℝ

/-! ### 2. Standing assumptions -/

section StandingAssumptions

variable {I S : Type*}

/-- Nonnegativity of all partial attraction parameters `0 ≤ a_{ijk}^{ts}`. -/
def HasNonnegAttraction (inst : OcmclpInstance I S) : Prop :=
  ∀ i (j : Fin inst.numLocations) (k : Fin (inst.numTypes j)) (t : Fin inst.numPeriods) (s : S),
    0 ≤ inst.attraction i j k t s

theorem hasNonnegAttraction_def (inst : OcmclpInstance I S) :
    HasNonnegAttraction inst =
      (∀ i j k t s, 0 ≤ inst.attraction i j k t s) := rfl

@[simp, grind =]
theorem hasNonnegAttraction_iff (inst : OcmclpInstance I S) :
    HasNonnegAttraction inst ↔ ∀ i j k t s, 0 ≤ inst.attraction i j k t s := Iff.rfl

/-- Non-decreasing partial attractions in the facility type index `k`. -/
def HasMonotoneAttraction (inst : OcmclpInstance I S) : Prop :=
  ∀ i (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S),
    Monotone fun k ↦ inst.attraction i j k t s

theorem hasMonotoneAttraction_def (inst : OcmclpInstance I S) :
    HasMonotoneAttraction inst =
      (∀ i j t s, Monotone fun k ↦ inst.attraction i j k t s) := rfl

@[simp, grind =]
theorem hasMonotoneAttraction_iff (inst : OcmclpInstance I S) :
    HasMonotoneAttraction inst ↔ ∀ i j t s, Monotone fun k ↦ inst.attraction i j k t s :=
  Iff.rfl

/-- Nonnegativity of all ordered median weights `0 ≤ λ_{ir}`. -/
def HasNonnegOmfWeight (inst : OcmclpInstance I S) : Prop :=
  ∀ i (r : Fin inst.numLocations), 0 ≤ inst.omfWeight i r

theorem hasNonnegOmfWeight_def (inst : OcmclpInstance I S) :
    HasNonnegOmfWeight inst = (∀ i r, 0 ≤ inst.omfWeight i r) := rfl

@[simp, grind =]
theorem hasNonnegOmfWeight_iff (inst : OcmclpInstance I S) :
    HasNonnegOmfWeight inst ↔ ∀ i r, 0 ≤ inst.omfWeight i r := Iff.rfl

/-- Non-increasing ordered median weights `λ_{i,1} ≥ ... ≥ λ_{i,|𝒥|}` for every customer `i`. -/
def HasAntitoneOmfWeight (inst : OcmclpInstance I S) : Prop :=
  ∀ i, Antitone (inst.omfWeight i)

theorem hasAntitoneOmfWeight_def (inst : OcmclpInstance I S) :
    HasAntitoneOmfWeight inst = (∀ i, Antitone (inst.omfWeight i)) := rfl

@[simp, grind =]
theorem hasAntitoneOmfWeight_iff (inst : OcmclpInstance I S) :
    HasAntitoneOmfWeight inst ↔ ∀ i, Antitone (inst.omfWeight i) := Iff.rfl

/-- Nonnegativity of customer class weights `0 ≤ n_i^t`. -/
def HasNonnegWeight (inst : OcmclpInstance I S) : Prop :=
  ∀ i (t : Fin inst.numPeriods), 0 ≤ inst.weight i t

theorem hasNonnegWeight_def (inst : OcmclpInstance I S) :
    HasNonnegWeight inst = (∀ i t, 0 ≤ inst.weight i t) := rfl

@[simp, grind =]
theorem hasNonnegWeight_iff (inst : OcmclpInstance I S) :
    HasNonnegWeight inst ↔ ∀ i t, 0 ≤ inst.weight i t := Iff.rfl

/-- Strict positivity of customer class weights `0 < n_i^t`. -/
def HasPosWeight (inst : OcmclpInstance I S) : Prop :=
  ∀ i (t : Fin inst.numPeriods), 0 < inst.weight i t

theorem hasPosWeight_def (inst : OcmclpInstance I S) :
    HasPosWeight inst = (∀ i t, 0 < inst.weight i t) := rfl

@[simp, grind =]
theorem hasPosWeight_iff (inst : OcmclpInstance I S) :
    HasPosWeight inst ↔ ∀ i t, 0 < inst.weight i t := Iff.rfl

/-- Strict positivity implies nonnegativity of customer class weights. -/
theorem HasPosWeight.hasNonnegWeight {inst : OcmclpInstance I S} (h : HasPosWeight inst) :
    HasNonnegWeight inst := fun i t ↦ (h i t).le

/-- Nonemptiness of facility types `0 < |𝒦_j|` at every candidate location. -/
def HasPositiveTypes (inst : OcmclpInstance I S) : Prop :=
  ∀ j : Fin inst.numLocations, 0 < inst.numTypes j

theorem hasPositiveTypes_def (inst : OcmclpInstance I S) :
    HasPositiveTypes inst = (∀ j, 0 < inst.numTypes j) := rfl

@[simp, grind =]
theorem hasPositiveTypes_iff (inst : OcmclpInstance I S) :
    HasPositiveTypes inst ↔ ∀ j, 0 < inst.numTypes j := Iff.rfl

/-- Non-decreasing facility installation/upgrade costs `c_{jk}^t` in the facility type index `k`. -/
def HasMonotoneCost (inst : OcmclpInstance I S) : Prop :=
  ∀ (j : Fin inst.numLocations) (t : Fin inst.numPeriods), Monotone fun k ↦ inst.cost j k t

theorem hasMonotoneCost_def (inst : OcmclpInstance I S) :
    HasMonotoneCost inst =
      (∀ j t, Monotone fun k ↦ inst.cost j k t) := rfl

@[simp, grind =]
theorem hasMonotoneCost_iff (inst : OcmclpInstance I S) :
    HasMonotoneCost inst ↔ ∀ j t, Monotone fun k ↦ inst.cost j k t := Iff.rfl

end StandingAssumptions

/-! ### 3. Location constraints, partial attractions, and covering objective -/

section LocationAndObjective

variable {I S : Type*}

/-- Previous-period location decision `x_{jk}^{t-1}`, equal to `0` at the initial period `t = 0`. -/
def xPrev {n T : ℕ} {m : Fin n → ℕ}
    (x : ∀ j : Fin n, Fin (m j) → Fin T → ℝ)
    (j : Fin n) (k : Fin (m j)) (t : Fin T) : ℝ :=
  if 0 < t.val then x j k ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ else 0

theorem xPrev_def {n T : ℕ} {m : Fin n → ℕ}
    (x : ∀ j : Fin n, Fin (m j) → Fin T → ℝ)
    (j : Fin n) (k : Fin (m j)) (t : Fin T) :
    xPrev x j k t =
      if 0 < t.val then x j k ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ else 0 :=
  rfl

@[simp, grind =]
theorem xPrev_zero {n T : ℕ} {m : Fin n → ℕ}
    (x : ∀ j : Fin n, Fin (m j) → Fin (T + 1) → ℝ)
    (j : Fin n) (k : Fin (m j)) :
    xPrev x j k 0 = 0 := by simp [xPrev]

@[simp, grind =]
theorem xPrev_succ {n T : ℕ} {m : Fin n → ℕ}
    (x : ∀ j : Fin n, Fin (m j) → Fin (T + 1) → ℝ)
    (j : Fin n) (k : Fin (m j)) (t : Fin T) :
    xPrev x j k t.succ = x j k t.castSucc := by
  simp only [xPrev_def, Fin.val_succ, Nat.succ_pos', ↓reduceIte, Nat.add_one_sub_one]
  rfl

/-- Cumulative facility installation and upgrade cost up to period `t`. -/
def cumulCost (inst : OcmclpInstance I S)
    (x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (t : Fin inst.numPeriods) : ℝ :=
  ∑ t' : Fin inst.numPeriods with t' ≤ t,
    ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
      inst.cost j k t' * (x j k t' - xPrev x j k t')

theorem cumulCost_def (inst : OcmclpInstance I S)
    (x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (t : Fin inst.numPeriods) :
    cumulCost inst x t = ∑ t' : Fin inst.numPeriods with t' ≤ t,
      ∑ j : Fin inst.numLocations, ∑ k : Fin (inst.numTypes j),
        inst.cost j k t' * (x j k t' - xPrev x j k t') := rfl

/-- Cumulative available investment budget up to period `t`. -/
def cumulBudget (inst : OcmclpInstance I S) (t : Fin inst.numPeriods) : ℝ :=
  ∑ t' : Fin inst.numPeriods with t' ≤ t, inst.budget t'

theorem cumulBudget_def (inst : OcmclpInstance I S) (t : Fin inst.numPeriods) :
    cumulBudget inst t = ∑ t' : Fin inst.numPeriods with t' ≤ t, inst.budget t' := rfl

/-- 1-indexed facility type sum `∑_{k ∈ 𝒦_j} k · x_{jk}^t` used in the aggregated upgrade
constraints. -/
def typeLevelSum {n T : ℕ} {m : Fin n → ℕ}
    (x : ∀ j : Fin n, Fin (m j) → Fin T → ℝ) (j : Fin n) (t : Fin T) : ℝ :=
  ∑ k : Fin (m j), ((k.val : ℝ) + 1) * x j k t

theorem typeLevelSum_def {n T : ℕ} {m : Fin n → ℕ}
    (x : ∀ j : Fin n, Fin (m j) → Fin T → ℝ) (j : Fin n) (t : Fin T) :
    typeLevelSum x j t = ∑ k : Fin (m j), ((k.val : ℝ) + 1) * x j k t := rfl

/-- First-level location feasibility: cumulative budget, at most one facility type per site,
non-decreasing facility upgrades over periods, and binary location variables. -/
def IsLocationFeasible (inst : OcmclpInstance I S)
    (x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ) : Prop :=
  (∀ t : Fin inst.numPeriods, cumulCost inst x t ≤ cumulBudget inst t) ∧
  (∀ (j : Fin inst.numLocations) (t : Fin inst.numPeriods),
    ∑ k : Fin (inst.numTypes j), x j k t ≤ 1) ∧
  (∀ (j : Fin inst.numLocations) (t : Fin inst.numPeriods), 0 < t.val →
    typeLevelSum x j ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
      typeLevelSum x j t) ∧
  (∀ (j : Fin inst.numLocations) (k : Fin (inst.numTypes j)) (t : Fin inst.numPeriods),
    IsBinary (x j k t))

theorem isLocationFeasible_def (inst : OcmclpInstance I S)
    (x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ) :
    IsLocationFeasible inst x =
      ((∀ t : Fin inst.numPeriods, cumulCost inst x t ≤ cumulBudget inst t) ∧
       (∀ j t, ∑ k : Fin (inst.numTypes j), x j k t ≤ 1) ∧
       (∀ j (t : Fin inst.numPeriods), 0 < t.val →
         typeLevelSum x j ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
           typeLevelSum x j t) ∧
       (∀ j k t, IsBinary (x j k t))) := rfl

@[simp, grind =]
theorem isLocationFeasible_iff (inst : OcmclpInstance I S)
    (x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ) :
    IsLocationFeasible inst x ↔
      (∀ t : Fin inst.numPeriods, cumulCost inst x t ≤ cumulBudget inst t) ∧
      (∀ j t, ∑ k : Fin (inst.numTypes j), x j k t ≤ 1) ∧
      (∀ j (t : Fin inst.numPeriods), 0 < t.val →
        typeLevelSum x j ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
          typeLevelSum x j t) ∧
      (∀ j k t, IsBinary (x j k t)) := Iff.rfl

section LocationFeasibleAPI

variable {inst : OcmclpInstance I S}
  {x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}

theorem IsLocationFeasible.budget_le (hx : IsLocationFeasible inst x) (t : Fin inst.numPeriods) :
    cumulCost inst x t ≤ cumulBudget inst t := hx.1 t

theorem IsLocationFeasible.sum_type_le (hx : IsLocationFeasible inst x)
    (j : Fin inst.numLocations) (t : Fin inst.numPeriods) :
    ∑ k : Fin (inst.numTypes j), x j k t ≤ 1 := hx.2.1 j t

theorem IsLocationFeasible.upgrade_le (hx : IsLocationFeasible inst x)
    (j : Fin inst.numLocations) {t : Fin inst.numPeriods} (ht : 0 < t.val) :
    typeLevelSum x j ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
      typeLevelSum x j t := hx.2.2.1 j t ht

theorem IsLocationFeasible.x_binary (hx : IsLocationFeasible inst x)
    (j : Fin inst.numLocations) (k : Fin (inst.numTypes j)) (t : Fin inst.numPeriods) :
    IsBinary (x j k t) := hx.2.2.2 j k t

theorem IsLocationFeasible.x_nonneg (hx : IsLocationFeasible inst x)
    (j : Fin inst.numLocations) (k : Fin (inst.numTypes j)) (t : Fin inst.numPeriods) :
    0 ≤ x j k t := (hx.x_binary j k t).nonneg

theorem IsLocationFeasible.x_le_one (hx : IsLocationFeasible inst x)
    (j : Fin inst.numLocations) (k : Fin (inst.numTypes j)) (t : Fin inst.numPeriods) :
    x j k t ≤ 1 := (hx.x_binary j k t).le_one

end LocationFeasibleAPI

/-- Partial attraction `u_{ij}^{ts} = ∑_{k ∈ 𝒦_j} a_{ijk}^{ts} x_{jk}^t` induced by `x`. -/
def partialAttraction (inst : OcmclpInstance I S)
    (x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (i : I) (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S) : ℝ :=
  ∑ k : Fin (inst.numTypes j), inst.attraction i j k t s * x j k t

theorem partialAttraction_def (inst : OcmclpInstance I S)
    (x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (i : I) (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S) :
    partialAttraction inst x i j t s =
      ∑ k : Fin (inst.numTypes j), inst.attraction i j k t s * x j k t := rfl

@[simp, grind =]
theorem partialAttraction_apply (inst : OcmclpInstance I S)
    (x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ)
    (i : I) (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S) :
    partialAttraction inst x i j t s =
      ∑ k : Fin (inst.numTypes j), inst.attraction i j k t s * x j k t := rfl

/-- Highest-type partial attraction `a_{ij|𝒦_j|}^{ts}` (totalized to `0` if `|𝒦_j| = 0`). -/
def maxTypeAttraction (inst : OcmclpInstance I S)
    (i : I) (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S) : ℝ :=
  if h : 0 < inst.numTypes j then
    inst.attraction i j ⟨inst.numTypes j - 1, Nat.sub_lt h Nat.zero_lt_one⟩ t s
  else 0

theorem maxTypeAttraction_def (inst : OcmclpInstance I S)
    (i : I) (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S) :
    maxTypeAttraction inst i j t s =
      if h : 0 < inst.numTypes j then
        inst.attraction i j ⟨inst.numTypes j - 1, Nat.sub_lt h Nat.zero_lt_one⟩ t s
      else 0 := rfl

@[simp, grind =]
theorem maxTypeAttraction_of_pos (inst : OcmclpInstance I S)
    {j : Fin inst.numLocations} (hj : 0 < inst.numTypes j)
    (i : I) (t : Fin inst.numPeriods) (s : S) :
    maxTypeAttraction inst i j t s =
      inst.attraction i j ⟨inst.numTypes j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ t s := by
  simp [maxTypeAttraction, hj]

/-- Nonnegativity of induced partial attractions when all attractions and location decisions are
nonnegative. -/
theorem partialAttraction_nonneg {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst)
    {x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    (hx : ∀ j k t, 0 ≤ x j k t) (i : I) (j : Fin inst.numLocations) (t : Fin inst.numPeriods)
    (s : S) :
    0 ≤ partialAttraction inst x i j t s :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha i j k t s) (hx j k t)

/-- Each facility-type partial attraction is bounded above by `maxTypeAttraction` under
monotone attractions. -/
theorem attraction_le_maxTypeAttraction {inst : OcmclpInstance I S}
    (hmono : HasMonotoneAttraction inst) (i : I) (j : Fin inst.numLocations)
    (k : Fin (inst.numTypes j)) (t : Fin inst.numPeriods) (s : S) :
    inst.attraction i j k t s ≤ maxTypeAttraction inst i j t s := by
  have hj : 0 < inst.numTypes j := Fin.pos k
  rw [maxTypeAttraction_of_pos inst hj]
  exact hmono i j t s (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt k.isLt))

/-- Any feasible assignment of nonnegative weights summing to at most `1` induces partial
attraction bounded above by `maxTypeAttraction`. -/
theorem partialAttraction_le_maxTypeAttraction {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst) (hmono : HasMonotoneAttraction inst)
    {x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    (hx0 : ∀ j k t, 0 ≤ x j k t) (hx1 : ∀ j t, ∑ k, x j k t ≤ 1)
    (i : I) (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S) :
    partialAttraction inst x i j t s ≤ maxTypeAttraction inst i j t s := by
  rcases Nat.eq_zero_or_pos (inst.numTypes j) with h0 | hj
  · rw [partialAttraction_apply, Finset.sum_eq_zero (fun k _ ↦ absurd k.isLt (by omega))]
    simp [maxTypeAttraction, h0]
  · have hmax_nn : 0 ≤ maxTypeAttraction inst i j t s := by
      rw [maxTypeAttraction_of_pos inst hj]
      exact ha i j ⟨inst.numTypes j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ t s
    calc partialAttraction inst x i j t s
        ≤ ∑ k : Fin (inst.numTypes j), maxTypeAttraction inst i j t s * x j k t :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (attraction_le_maxTypeAttraction hmono i j k t s) (hx0 j k t)
      _ = maxTypeAttraction inst i j t s * ∑ k : Fin (inst.numTypes j), x j k t :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ maxTypeAttraction inst i j t s * 1 := mul_le_mul_of_nonneg_left (hx1 j t) hmax_nn
      _ = maxTypeAttraction inst i j t s := mul_one _

/-- If `x_j` is binary with at most one active type `∑_k x_{jk} ≤ 1`, then either all `x_{jk} = 0`
or there is a unique type `k₀` with `x_{jk₀} = 1` and all other coordinates `0`. -/
theorem binary_sum_le_one_cases {m : ℕ} {x : Fin m → ℝ}
    (hbin : ∀ k, IsBinary (x k)) (hsum : ∑ k, x k ≤ 1) :
    (∀ k, x k = 0) ∨ ∃ k₀ : Fin m, x k₀ = 1 ∧ ∀ k ≠ k₀, x k = 0 := by
  classical
  by_cases hex : ∃ k₀, x k₀ = 1
  · obtain ⟨k₀, hk₀⟩ := hex
    refine Or.inr ⟨k₀, hk₀, fun k hne ↦ ?_⟩
    rcases hbin k with hk0 | hk1
    · exact hk0
    · exfalso
      have hpair : x k₀ + x k ≤ ∑ k', x k' :=
        Finset.add_le_sum (fun k' _ ↦ (hbin k').nonneg)
          (Finset.mem_univ k₀) (Finset.mem_univ k) hne.symm
      linarith
  · push Not at hex
    exact Or.inl fun k ↦ (hbin k).eq_zero_of_ne_one (hex k)

/-- Partial attraction vanishes at site `j` when all type indicators `x j k t` are zero. -/
theorem partialAttraction_eq_zero_of_all_zero {inst : OcmclpInstance I S}
    {x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    {i : I} {j : Fin inst.numLocations} {t : Fin inst.numPeriods} {s : S}
    (hz : ∀ k, x j k t = 0) :
    partialAttraction inst x i j t s = 0 := by
  simp [partialAttraction, hz]

/-- Partial attraction equals `inst.attraction i j k₀ t s` when `k₀` is the unique active type at
site `j` in period `t`. -/
theorem partialAttraction_eq_attraction_of_unique_one {inst : OcmclpInstance I S}
    {x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    {i : I} {j : Fin inst.numLocations} {t : Fin inst.numPeriods} {s : S}
    {k₀ : Fin (inst.numTypes j)} (h1 : x j k₀ t = 1) (h0 : ∀ k ≠ k₀, x j k t = 0) :
    partialAttraction inst x i j t s = inst.attraction i j k₀ t s := by
  rw [partialAttraction_apply, Finset.sum_eq_single k₀]
  · simp [h1]
  · intro k _ hne; simp [h0 k hne]
  · intro h; exact absurd (Finset.mem_univ k₀) h

/-- 1-indexed active facility type `k̄_j ∈ {0, 1, ..., |𝒦_j|}` (`0` when no type is open). -/
noncomputable def barTypeIndex {m : ℕ} (x : Fin m → ℝ) : ℕ :=
  ∑ k : Fin m, @ite ℕ (x k = 1) (Classical.propDecidable _) (k.val + 1) 0

theorem barTypeIndex_def {m : ℕ} (x : Fin m → ℝ) :
    barTypeIndex x =
      ∑ k : Fin m, @ite ℕ (x k = 1) (Classical.propDecidable _) (k.val + 1) 0 := rfl

/-- `barTypeIndex` is `0` when all binary type indicators vanish. -/
theorem barTypeIndex_eq_zero_of_forall_zero {m : ℕ} {x : Fin m → ℝ} (hx : ∀ k, x k = 0) :
    barTypeIndex x = 0 := by
  classical
  simp [barTypeIndex_def, hx]

/-- `barTypeIndex` equals `k₀.val + 1` when `k₀` is the unique active type. -/
theorem barTypeIndex_eq_succ_of_unique_one {m : ℕ} {x : Fin m → ℝ} {k₀ : Fin m}
    (h1 : x k₀ = 1) (h0 : ∀ k ≠ k₀, x k = 0) :
    barTypeIndex x = k₀.val + 1 := by
  classical
  rw [barTypeIndex_def, Finset.sum_eq_single k₀]
  · simp [h1]
  · intro k _ hne; simp [h0 k hne]
  · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Upper bound `barTypeIndex x ≤ m` for binary type vectors summing to at most `1`. -/
theorem barTypeIndex_le {m : ℕ} {x : Fin m → ℝ}
    (hbin : ∀ k, IsBinary (x k)) (hsum : ∑ k, x k ≤ 1) :
    barTypeIndex x ≤ m := by
  rcases binary_sum_le_one_cases hbin hsum with hz | ⟨k₀, h1, h0⟩
  · rw [barTypeIndex_eq_zero_of_forall_zero hz]; exact Nat.zero_le _
  · rw [barTypeIndex_eq_succ_of_unique_one h1 h0]; exact k₀.isLt

/-- `k.val + 1 ≤ barTypeIndex x` holds iff some facility type `k' ≥ k` is active. -/
theorem succ_le_barTypeIndex_iff {m : ℕ} {x : Fin m → ℝ}
    (hbin : ∀ k, IsBinary (x k)) (hsum : ∑ k, x k ≤ 1) (k : Fin m) :
    k.val + 1 ≤ barTypeIndex x ↔ ∃ k' : Fin m, k ≤ k' ∧ x k' = 1 := by
  rcases binary_sum_le_one_cases hbin hsum with hz | ⟨k₀, h1, h0⟩
  · rw [barTypeIndex_eq_zero_of_forall_zero hz]
    simp [hz]
  · rw [barTypeIndex_eq_succ_of_unique_one h1 h0]
    constructor
    · intro hle
      exact ⟨k₀, Fin.mk_le_mk.mpr (by omega), h1⟩
    · rintro ⟨k', hkk', hk'⟩
      have heq : k' = k₀ := by
        by_contra hne
        have := h0 k' hne
        linarith
      subst heq
      omega

/-- `barTypeIndex x < k.val + 1` holds iff all facility types `k' ≥ k` are inactive. -/
theorem barTypeIndex_lt_succ_iff {m : ℕ} {x : Fin m → ℝ}
    (hbin : ∀ k, IsBinary (x k)) (hsum : ∑ k, x k ≤ 1) (k : Fin m) :
    barTypeIndex x < k.val + 1 ↔ ∀ k' : Fin m, k ≤ k' → x k' = 0 := by
  have hnot := not_congr (succ_le_barTypeIndex_iff hbin hsum k)
  rw [not_le] at hnot
  refine hnot.trans ⟨fun h k' hle ↦ (hbin k').eq_zero_of_ne_one fun h1 ↦ h ⟨k', hle, h1⟩,
    fun h ⟨k', hle, h1⟩ ↦ by linarith [h k' hle]⟩

/-- When `barTypeIndex (x_j^t) < k + 1`, the realized partial attraction is at most
`inst.attraction i j k t s`. -/
theorem partialAttraction_le_attraction_of_barTypeIndex_lt {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst) (hmono : HasMonotoneAttraction inst)
    {x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    (hbin : ∀ j k t, IsBinary (x j k t)) (hsum : ∀ j t, ∑ k, x j k t ≤ 1)
    {i : I} {j : Fin inst.numLocations} {t : Fin inst.numPeriods} {s : S}
    {k : Fin (inst.numTypes j)} (hk : barTypeIndex (fun k' ↦ x j k' t) < k.val + 1) :
    partialAttraction inst x i j t s ≤ inst.attraction i j k t s := by
  rcases binary_sum_le_one_cases (fun k' ↦ hbin j k' t) (hsum j t) with hz | ⟨k₀, h1, h0⟩
  · rw [partialAttraction_eq_zero_of_all_zero hz]
    exact ha i j k t s
  · rw [barTypeIndex_eq_succ_of_unique_one (x := fun k' ↦ x j k' t) h1 h0] at hk
    rw [partialAttraction_eq_attraction_of_unique_one h1 h0]
    exact hmono i j t s (Fin.mk_le_mk.mpr (by omega))

/-- Expected weighted covered demand objective `∑_t ∑_i n_i^t (1 / |𝒮|) ∑_s z_i^{ts}`. -/
noncomputable def coveringObjective [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (z : I → Fin inst.numPeriods → S → ℝ) : ℝ :=
  ∑ t : Fin inst.numPeriods, ∑ i : I,
    inst.weight i t * ((1 / (Fintype.card S : ℝ)) * ∑ s : S, z i t s)

theorem coveringObjective_def [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (z : I → Fin inst.numPeriods → S → ℝ) :
    coveringObjective inst z =
      ∑ t : Fin inst.numPeriods, ∑ i : I,
        inst.weight i t * ((1 / (Fintype.card S : ℝ)) * ∑ s : S, z i t s) := rfl

@[simp, grind =]
theorem coveringObjective_apply [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (z : I → Fin inst.numPeriods → S → ℝ) :
    coveringObjective inst z =
      ∑ t : Fin inst.numPeriods, ∑ i : I,
        inst.weight i t * ((1 / (Fintype.card S : ℝ)) * ∑ s : S, z i t s) := rfl

/-- Monotonicity of `coveringObjective` in `z` when customer weights are nonnegative. -/
theorem coveringObjective_mono [Fintype I] [Fintype S] {inst : OcmclpInstance I S}
    (hw : HasNonnegWeight inst) {z₁ z₂ : I → Fin inst.numPeriods → S → ℝ}
    (hle : ∀ i t s, z₁ i t s ≤ z₂ i t s) :
    coveringObjective inst z₁ ≤ coveringObjective inst z₂ := by
  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hw i t)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hle i t s) ?_
  positivity

/-- Upper bound `coveringObjective inst z ≤ ∑_t ∑_i n_i^t` whenever `z ≤ 1` and weights are
nonnegative. -/
theorem coveringObjective_le_of_le_one [Fintype I] [Fintype S] {inst : OcmclpInstance I S}
    (hw : HasNonnegWeight inst) {z : I → Fin inst.numPeriods → S → ℝ}
    (hz : ∀ i t s, z i t s ≤ 1) :
    coveringObjective inst z ≤
      ∑ t : Fin inst.numPeriods, ∑ i : I, inst.weight i t := by
  have h1 : coveringObjective inst z ≤ coveringObjective inst (fun _ _ _ ↦ 1) :=
    coveringObjective_mono hw hz
  refine h1.trans (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div]
  rcases Nat.eq_zero_or_pos (Fintype.card S) with h0 | hpos
  · simp only [h0, Nat.cast_zero, inv_zero, mul_zero]
    exact hw i t
  · have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [inv_mul_cancel₀ hcard, mul_one]

end LocationAndObjective

end Papers.arxiv_2305_15169
