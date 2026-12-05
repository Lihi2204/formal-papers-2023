module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunjoong Kim, Yoichiro Mori, Joshua B
   Plotkin, "Finite population effects on optimal communication for social foragers",
   arXiv:2308.00298 (v1), https://arxiv.org/abs/2308.00298. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finite Population Markov Chain Model for Social Foragers

This module formalizes Section 3 (Equations (3.1)–(3.21)) of Kim, Mori, and Plotkin
(`arXiv:2308.00298v1`), introducing the discrete-time Markov chain for a finite population
of `ξ` foragers across `m` foraging sites with recruitment parameter `ρ ∈ [0, 1]`.

## Main declarations

* Discrete state space and bulk/edge partition (Equation (3.1), Section 3, and Section 4.2):
  `ForagingState`, `foragingStateEquivPiAntidiag`, `instFintypeForagingState`,
  `foragingState_nonempty`, `IsBulkState`, `IsEdgeState`.
* Binomial foraging and multinomial redistribution transition kernels (Equations (3.10)–(3.13)):
  `siteForagingProb`, `binomProb`, `successKernel`, `redistributionProb`, `multinomialProb`,
  `redistKernel`, `transitionMatrix`.
* Strict positivity, column stochasticity, primitivity, and unique stationary distribution
  (Equations (3.14)–(3.16)):
  `transitionMatrix_pos`, `transitionMatrix_nonneg`, `transitionMatrix_col_sum`,
  `transitionMatrix_isPrimitive`, `transitionMatrix_perronRoot`, `existsUnique_stationaryDist`,
  `stationaryDist`, `stationaryDist_pos`, `sum_stationaryDist`,
  `transitionMatrix_mulVec_stationaryDist`, `eq_stationaryDist_of_mulVec_eq`.
* Long-term reward rate, geometric convergence to stationarity, and continuity in `ρ`
  (Equations (3.18)–(3.19) and (3.21)):
  `stateReward`, `expectedSuccessFraction`, `expectedSuccessFraction_eq_sum_stateReward`,
  `finiteRewardRate`, `tendsto_pow_mulVec_stationaryDist`,
  `tendsto_expectedReward_eq_finiteRewardRate`, `continuousOn_stationaryDist`,
  `continuousOn_finiteRewardRate`.

## Source correspondence

Corresponds to `ex_article_final.tex`, Section 3:
* Equation (3.1), Section 3 (`ex_article_final.tex`, line 438), and Section 4.2 (line 600):
  `ForagingState`, `IsBulkState`, `IsEdgeState`.
* Equations (3.2)–(3.13): `siteForagingProb`, `binomProb`, `successKernel`, `redistributionProb`,
  `multinomialProb`, `redistKernel`, `transitionMatrix`.
* Equations (3.14)–(3.16): `transitionMatrix_pos`, `transitionMatrix_col_sum`,
  `transitionMatrix_isPrimitive`, `transitionMatrix_perronRoot`, `existsUnique_stationaryDist`,
  `stationaryDist`.
* Equations (3.18)–(3.19) and (3.21): `stateReward`, `expectedSuccessFraction`, `finiteRewardRate`,
  `tendsto_pow_mulVec_stationaryDist`, `tendsto_expectedReward_eq_finiteRewardRate`,
  `continuousOn_stationaryDist`, `continuousOn_finiteRewardRate`.

## Formalization notes

* In Equation (3.5) (`ex_article_final.tex`, line 414), the redistribution probability for `R_n ≠ 0`
  is printed with `U_{i,n} / R_n`; we use the successful-forager fraction
  `V_{i,n} / R_n = y_i / ∑_j y_j` so `∑_i q_{i,n} = 1` holds.
* In `ex_article_final.tex`, line 443 (following Equation (3.10)), the binomial PMF is printed with
  `(1 - p)^y`; we use the standard `(1 - p)^{x - y}`.
-/

public section

open scoped Matrix Topology
open Finset Filter

namespace Papers.arxiv_2308_00298

/-! ### 1. Discrete state space, bulk states, and edge states -/

section StateSpace

/-- The discrete state space `𝒮_ξ = {x ∈ ℕ^m | ∑ i, x_i = ξ}` of forager allocations across `m`
sites with fixed total population `ξ`. -/
abbrev ForagingState (m ξ : ℕ) := { x : Fin m → ℕ // ∑ i, x i = ξ }

/-- Canonical equivalence between `ForagingState m ξ` and `Finset.piAntidiag Finset.univ ξ`. -/
def foragingStateEquivPiAntidiag (m ξ : ℕ) :
    ForagingState m ξ ≃ Finset.piAntidiag (Finset.univ : Finset (Fin m)) ξ where
  toFun x := ⟨x.1, Finset.mem_piAntidiag.mpr ⟨x.2, fun i _ ↦ Finset.mem_univ i⟩⟩
  invFun y := ⟨y.1, (Finset.mem_piAntidiag.mp y.2).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem foragingStateEquivPiAntidiag_apply {m ξ : ℕ} (x : ForagingState m ξ) :
    (foragingStateEquivPiAntidiag m ξ x).1 = x.1 := by
  unfold foragingStateEquivPiAntidiag; rfl

@[simp, grind =]
theorem foragingStateEquivPiAntidiag_symm_apply {m ξ : ℕ}
    (y : Finset.piAntidiag (Finset.univ : Finset (Fin m)) ξ) :
    ((foragingStateEquivPiAntidiag m ξ).symm y).1 = y.1 := by
  unfold foragingStateEquivPiAntidiag; rfl

/-- Fintype instance on `ForagingState m ξ` inherited from `Finset.piAntidiag`. -/
instance instFintypeForagingState (m ξ : ℕ) : Fintype (ForagingState m ξ) :=
  Fintype.ofEquiv _ (foragingStateEquivPiAntidiag m ξ).symm

/-- Whenever `0 < m`, the discrete state space `ForagingState m ξ` is nonempty. -/
theorem foragingState_nonempty {m : ℕ} (hm : 0 < m) (ξ : ℕ) : Nonempty (ForagingState m ξ) :=
  ⟨⟨Pi.single ⟨0, hm⟩ ξ, by simp⟩⟩

/-- Every state in `ForagingState m ξ` has total population `ξ`. -/
theorem ForagingState.sum_eq {m ξ : ℕ} (x : ForagingState m ξ) : ∑ i, x.1 i = ξ := x.2

/-- Every site population in a state `x : ForagingState m ξ` is at most `ξ`. -/
theorem ForagingState.le_population {m ξ : ℕ} (x : ForagingState m ξ) (i : Fin m) :
    x.1 i ≤ ξ := by
  calc x.1 i ≤ ∑ j, x.1 j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = ξ := x.2

/-- A state `x : ForagingState m ξ` belongs to the bulk `ℬ` if every site has at least one
forager (`∀ i, 0 < x_i`). -/
def IsBulkState {m ξ : ℕ} (x : ForagingState m ξ) : Prop := ∀ i, 0 < x.1 i

/-- Definitional unfolding of `IsBulkState`. -/
theorem isBulkState_def {m ξ : ℕ} (x : ForagingState m ξ) :
    IsBulkState x ↔ ∀ i, 0 < x.1 i := by
  unfold IsBulkState; rfl

@[simp, grind =]
theorem isBulkState_iff {m ξ : ℕ} (x : ForagingState m ξ) :
    IsBulkState x ↔ ∀ i, 0 < x.1 i :=
  isBulkState_def x

/-- Decidability of `IsBulkState`. -/
instance instDecidablePredIsBulkState {m ξ : ℕ} (x : ForagingState m ξ) :
    Decidable (IsBulkState x) :=
  decidable_of_iff (∀ i, 0 < x.1 i) (isBulkState_def x).symm

/-- A state `x : ForagingState m ξ` belongs to the edge `ℰ = 𝒮_ξ \ ℬ` if it is not a bulk
state. -/
def IsEdgeState {m ξ : ℕ} (x : ForagingState m ξ) : Prop := ¬ IsBulkState x

/-- Definitional unfolding of `IsEdgeState`. -/
theorem isEdgeState_def {m ξ : ℕ} (x : ForagingState m ξ) :
    IsEdgeState x ↔ ¬ IsBulkState x := by
  unfold IsEdgeState; rfl

@[simp, grind =]
theorem isEdgeState_iff {m ξ : ℕ} (x : ForagingState m ξ) :
    IsEdgeState x ↔ ∃ i, x.1 i = 0 := by
  rw [isEdgeState_def, isBulkState_iff]
  push Not
  simp only [Nat.le_zero]

/-- Decidability of `IsEdgeState`. -/
instance instDecidablePredIsEdgeState {m ξ : ℕ} (x : ForagingState m ξ) :
    Decidable (IsEdgeState x) :=
  decidable_of_iff (¬ IsBulkState x) (isEdgeState_def x).symm

end StateSpace

/-! ### 2. Binomial foraging and multinomial redistribution transition kernels -/

section Kernels

/-- Per-forager success probability `φ_i(x / ξ) = K / (K + x / ξ)` at a site with resource
abundance `K`, site occupancy `x`, and total population `ξ`. -/
noncomputable def siteForagingProb (K : ℝ) (x ξ : ℕ) : ℝ := K / (K + (x : ℝ) / (ξ : ℝ))

/-- Definitional unfolding of `siteForagingProb`. -/
theorem siteForagingProb_def (K : ℝ) (x ξ : ℕ) :
    siteForagingProb K x ξ = K / (K + (x : ℝ) / (ξ : ℝ)) := by
  unfold siteForagingProb; rfl

/-- For `0 < K` and `0 < ξ`, `siteForagingProb K x ξ` is strictly positive. -/
theorem siteForagingProb_pos {K : ℝ} (hK : 0 < K) (x : ℕ) {ξ : ℕ} (hξ : 0 < ξ) :
    0 < siteForagingProb K x ξ := by
  have hξ_pos : (0 : ℝ) < (ξ : ℝ) := Nat.cast_pos.mpr hξ
  have hx_nn : (0 : ℝ) ≤ (x : ℝ) / (ξ : ℝ) := div_nonneg (Nat.cast_nonneg x) hξ_pos.le
  rw [siteForagingProb_def]
  exact div_pos hK (by linarith)

/-- For `0 < K` and `0 < ξ`, `siteForagingProb K x ξ` is at most `1`. -/
theorem siteForagingProb_le_one {K : ℝ} (hK : 0 < K) (x : ℕ) {ξ : ℕ} (hξ : 0 < ξ) :
    siteForagingProb K x ξ ≤ 1 := by
  have hξ_pos : (0 : ℝ) < (ξ : ℝ) := Nat.cast_pos.mpr hξ
  have hx_nn : (0 : ℝ) ≤ (x : ℝ) / (ξ : ℝ) := div_nonneg (Nat.cast_nonneg x) hξ_pos.le
  rw [siteForagingProb_def, div_le_one (by linarith)]
  linarith

/-- Complement of `siteForagingProb`: `1 - φ(x / ξ) = (x / ξ) / (K + x / ξ)`. -/
theorem one_sub_siteForagingProb_eq {K : ℝ} (hK : 0 < K) (x : ℕ) {ξ : ℕ} (hξ : 0 < ξ) :
    1 - siteForagingProb K x ξ = ((x : ℝ) / (ξ : ℝ)) / (K + (x : ℝ) / (ξ : ℝ)) := by
  have hξ_pos : (0 : ℝ) < (ξ : ℝ) := Nat.cast_pos.mpr hξ
  have hx_nn : (0 : ℝ) ≤ (x : ℝ) / (ξ : ℝ) := div_nonneg (Nat.cast_nonneg x) hξ_pos.le
  have hden : K + (x : ℝ) / (ξ : ℝ) ≠ 0 := by linarith
  rw [siteForagingProb_def, one_sub_div hden, add_sub_cancel_left]

/-- For `0 < K` and `0 < ξ`, the all-fail factor `(1 - φ(x / ξ))^x` is strictly positive for
every occupancy `x : ℕ` (including `x = 0`, where `0^0 = 1`). -/
theorem one_sub_siteForagingProb_pow_pos {K : ℝ} (hK : 0 < K) (x : ℕ) {ξ : ℕ} (hξ : 0 < ξ) :
    0 < (1 - siteForagingProb K x ξ) ^ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [one_sub_siteForagingProb_eq hK x hξ]
    have hξ_pos : (0 : ℝ) < (ξ : ℝ) := Nat.cast_pos.mpr hξ
    have hx_pos : (0 : ℝ) < (x : ℝ) / (ξ : ℝ) := div_pos (Nat.cast_pos.mpr hx) hξ_pos
    exact pow_pos (div_pos hx_pos (by linarith)) x

/-- Binomial probability mass function `b_2(k; n, p) = C(n, k) p^k (1 - p)^{n - k}`. -/
def binomProb (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Definitional unfolding of `binomProb`. -/
theorem binomProb_def (n k : ℕ) (p : ℝ) :
    binomProb n k p = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  unfold binomProb; rfl

/-- Nonnegativity of `binomProb` for `p ∈ [0, 1]`. -/
theorem binomProb_nonneg {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomProb n k p := by
  rw [binomProb_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 k))
    (pow_nonneg (sub_nonneg.mpr hp1) (n - k))

@[simp]
theorem binomProb_zero (n : ℕ) (p : ℝ) : binomProb n 0 p = (1 - p) ^ n := by
  simp [binomProb_def]

/-- Normalization of the binomial distribution: `∑ k ∈ Iic n, binomProb n k p = 1`. -/
theorem sum_binomProb (n : ℕ) (p : ℝ) : ∑ k ∈ Finset.Iic n, binomProb n k p = 1 := by
  rw [← Nat.range_succ_eq_Iic]
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binomProb_def]
  ring

/-- First moment of the binomial distribution: `∑ k ∈ Iic n, k * binomProb n k p = n * p`. -/
theorem sum_mul_binomProb (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.Iic n, (k : ℝ) * binomProb n k p = (n : ℝ) * p := by
  cases n with
  | zero =>
    rw [← Nat.range_succ_eq_Iic]
    simp
  | succ m =>
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((j + 1 : ℕ) : ℝ) * binomProb (m + 1) (j + 1) p =
          ((m + 1 : ℕ) : ℝ) * p * binomProb m j p := by
      intro j _
      have hchoose : (((m + 1).choose (j + 1) * (j + 1) : ℕ) : ℝ) =
          (((m + 1) * m.choose j : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
      rw [binomProb_def, binomProb_def, Nat.succ_sub_succ, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * (((m + 1).choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - j))
          = (((m + 1).choose (j + 1) * (j + 1) : ℕ) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - j) := by
            push_cast; ring
        _ = (((m + 1) * m.choose j : ℕ) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - j) := by rw [hchoose]
        _ = ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
            push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.range_succ_eq_Iic, sum_binomProb, mul_one]

/-- Conditional probability `a_1(y | x')` that `y_i` out of `x'_i` foragers succeed at each
site `i` independently. -/
noncomputable def successKernel {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (x' : ForagingState m ξ)
    (y : Fin m → ℕ) : ℝ :=
  ∏ i, binomProb (x'.1 i) (y i) (siteForagingProb (K i) (x'.1 i) ξ)

/-- Definitional unfolding of `successKernel`. -/
theorem successKernel_def {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (x' : ForagingState m ξ)
    (y : Fin m → ℕ) :
    successKernel K ξ x' y =
      ∏ i, binomProb (x'.1 i) (y i) (siteForagingProb (K i) (x'.1 i) ξ) := by
  unfold successKernel; rfl

/-- Nonnegativity of `successKernel` for `0 < K_i` and `0 < ξ`. -/
theorem successKernel_nonneg {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) {ξ : ℕ} (hξ : 0 < ξ)
    (x' : ForagingState m ξ) (y : Fin m → ℕ) : 0 ≤ successKernel K ξ x' y := by
  rw [successKernel_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  exact binomProb_nonneg (siteForagingProb_pos (hK i) (x'.1 i) hξ).le
    (siteForagingProb_le_one (hK i) (x'.1 i) hξ)

/-- Evaluation of `successKernel` at the all-failure outcome `y = 0`. -/
theorem successKernel_zero {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (x' : ForagingState m ξ) :
    successKernel K ξ x' 0 = ∏ i, (1 - siteForagingProb (K i) (x'.1 i) ξ) ^ (x'.1 i) := by
  simp [successKernel_def]

/-- Strict positivity of `successKernel` at the all-failure outcome `y = 0`. -/
theorem successKernel_zero_pos {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) {ξ : ℕ} (hξ : 0 < ξ)
    (x' : ForagingState m ξ) : 0 < successKernel K ξ x' 0 := by
  rw [successKernel_zero]
  exact Finset.prod_pos fun i _ ↦ one_sub_siteForagingProb_pow_pos (hK i) (x'.1 i) hξ

/-- Normalization of `successKernel` over the product box `∏_i [0, x'_i]`. -/
theorem sum_successKernel {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (x' : ForagingState m ξ) :
    ∑ y ∈ Fintype.piFinset (fun i ↦ Finset.Iic (x'.1 i)), successKernel K ξ x' y = 1 := by
  simp only [successKernel_def]
  rw [← Finset.prod_univ_sum (fun i ↦ Finset.Iic (x'.1 i))
    (fun i k ↦ binomProb (x'.1 i) k (siteForagingProb (K i) (x'.1 i) ξ))]
  exact Finset.prod_eq_one fun i _ ↦ sum_binomProb (x'.1 i) _

/-- Redistribution probability `q_i(y)` for unsuccessful foragers (Equations (3.4) and (3.5)):
uniform `1 / m` when `∑ j, y_j = 0`, and `ρ (y_i / ∑ j, y_j) + (1 - ρ) / m` otherwise. -/
noncomputable def redistributionProb (ρ : ℝ) (m : ℕ) (y : Fin m → ℕ) (i : Fin m) : ℝ :=
  if ∑ j, y j = 0 then 1 / (m : ℝ)
  else ρ * ((y i : ℝ) / ((∑ j, y j : ℕ) : ℝ)) + (1 - ρ) / (m : ℝ)

/-- Definitional unfolding of `redistributionProb`. -/
theorem redistributionProb_def (ρ : ℝ) (m : ℕ) (y : Fin m → ℕ) (i : Fin m) :
    redistributionProb ρ m y i =
      if ∑ j, y j = 0 then 1 / (m : ℝ)
      else ρ * ((y i : ℝ) / ((∑ j, y j : ℕ) : ℝ)) + (1 - ρ) / (m : ℝ) := by
  unfold redistributionProb; rfl

@[simp]
theorem redistributionProb_zero (ρ : ℝ) (m : ℕ) (i : Fin m) :
    redistributionProb ρ m 0 i = 1 / (m : ℝ) := by
  simp [redistributionProb_def]

/-- Nonnegativity of `redistributionProb` for `0 < m` and `ρ ∈ [0, 1]`. -/
theorem redistributionProb_nonneg {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin m → ℕ) (i : Fin m) : 0 ≤ redistributionProb ρ m y i := by
  rw [redistributionProb_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  split_ifs with h0
  · exact div_nonneg zero_le_one hm_pos.le
  · have hsum_pos : (0 : ℝ) < ((∑ j, y j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have ht1 : 0 ≤ ρ * ((y i : ℝ) / ((∑ j, y j : ℕ) : ℝ)) :=
      mul_nonneg hρ.1 (div_nonneg (Nat.cast_nonneg _) hsum_pos.le)
    have ht2 : 0 ≤ (1 - ρ) / (m : ℝ) := div_nonneg (sub_nonneg.mpr hρ.2) hm_pos.le
    linarith

/-- Normalization of `redistributionProb`: `∑ i, q_i(y) = 1` whenever `0 < m`. -/
theorem sum_redistributionProb {m : ℕ} (hm : 0 < m) (ρ : ℝ) (y : Fin m → ℕ) :
    ∑ i : Fin m, redistributionProb ρ m y i = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [redistributionProb_def]
  split_ifs with h0
  · simp [hm_ne]
  · have hsum_ne : ((∑ j, y j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum,
      div_self hsum_ne, mul_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hm_ne]
    ring

/-- Multinomial probability mass function `b_m(z; n, q)` on `Fin m → ℕ`. -/
def multinomialProb {m : ℕ} (n : ℕ) (q : Fin m → ℝ) (z : Fin m → ℕ) : ℝ :=
  if ∑ i, z i = n then (Nat.multinomial Finset.univ z : ℝ) * ∏ i, q i ^ z i else 0

/-- Definitional unfolding of `multinomialProb`. -/
theorem multinomialProb_def {m : ℕ} (n : ℕ) (q : Fin m → ℝ) (z : Fin m → ℕ) :
    multinomialProb n q z =
      if ∑ i, z i = n then (Nat.multinomial Finset.univ z : ℝ) * ∏ i, q i ^ z i else 0 := by
  unfold multinomialProb; rfl

/-- Nonnegativity of `multinomialProb` for nonnegative probability weights `q`. -/
theorem multinomialProb_nonneg {m : ℕ} (n : ℕ) {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i)
    (z : Fin m → ℕ) : 0 ≤ multinomialProb n q z := by
  rw [multinomialProb_def]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hq i) _)
  · exact le_rfl

/-- Strict positivity of `multinomialProb` when `∑ i, z_i = n` and all `q_i > 0`. -/
theorem multinomialProb_pos {m n : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 < q i) {z : Fin m → ℕ}
    (hz : ∑ i, z i = n) : 0 < multinomialProb n q z := by
  simp only [multinomialProb_def, hz, ↓reduceIte]
  exact mul_pos (Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ z))
    (Finset.prod_pos fun i _ ↦ pow_pos (hq i) _)

/-- Multinomial theorem: summing `multinomialProb n q z` over `piAntidiag univ n` gives
`(∑ i, q_i)^n`. -/
theorem sum_multinomialProb_piAntidiag {m : ℕ} (n : ℕ) (q : Fin m → ℝ) :
    ∑ z ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) n, multinomialProb n q z =
      (∑ i, q i) ^ n := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hsum : ∑ i, z i = n := (Finset.mem_piAntidiag.mp hz).1
  simp only [multinomialProb_def, hsum, ↓reduceIte]

/-- Conditional redistribution kernel `a_2(x | y)` (Equation (3.12)), distributing the
`ξ - ∑ i, y_i` unsuccessful foragers across sites according to `redistributionProb ρ m y`. -/
noncomputable def redistKernel {m : ℕ} (ρ : ℝ) (ξ : ℕ) (y : Fin m → ℕ)
    (x : ForagingState m ξ) : ℝ :=
  if ∀ i, y i ≤ x.1 i then
    multinomialProb (ξ - ∑ i, y i) (redistributionProb ρ m y) (fun i ↦ x.1 i - y i)
  else 0

/-- Definitional unfolding of `redistKernel`. -/
theorem redistKernel_def {m : ℕ} (ρ : ℝ) (ξ : ℕ) (y : Fin m → ℕ) (x : ForagingState m ξ) :
    redistKernel ρ ξ y x =
      if ∀ i, y i ≤ x.1 i then
        multinomialProb (ξ - ∑ i, y i) (redistributionProb ρ m y) (fun i ↦ x.1 i - y i)
      else 0 := by
  unfold redistKernel; rfl

/-- Nonnegativity of `redistKernel` for `0 < m` and `ρ ∈ [0, 1]`. -/
theorem redistKernel_nonneg {m : ℕ} (hm : 0 < m) (ξ : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin m → ℕ) (x : ForagingState m ξ) : 0 ≤ redistKernel ρ ξ y x := by
  rw [redistKernel_def]
  split_ifs
  · exact multinomialProb_nonneg _ (redistributionProb_nonneg hm hρ y) _
  · exact le_rfl

/-- Strict positivity of `redistKernel` when `y = 0` and `0 < m`. -/
theorem redistKernel_zero_pos {m : ℕ} (hm : 0 < m) (ξ : ℕ) (ρ : ℝ) (x : ForagingState m ξ) :
    0 < redistKernel ρ ξ 0 x := by
  rw [redistKernel_def]
  split_ifs with hall
  · simp only [Pi.zero_apply, Finset.sum_const_zero, tsub_zero]
    refine multinomialProb_pos (fun i ↦ ?_) x.2
    rw [redistributionProb_zero]
    exact div_pos zero_lt_one (Nat.cast_pos.mpr hm)
  · exact False.elim (hall fun _ ↦ Nat.zero_le _)

/-- Column normalization of `redistKernel`: `∑ x : ForagingState m ξ, redistKernel ρ ξ y x = 1`
whenever `0 < m` and `∑ i, y_i ≤ ξ`. -/
theorem sum_redistKernel {m : ℕ} (hm : 0 < m) (ξ : ℕ) (ρ : ℝ) {y : Fin m → ℕ}
    (hy : ∑ i, y i ≤ ξ) :
    ∑ x : ForagingState m ξ, redistKernel ρ ξ y x = 1 := by
  classical
  let s := Finset.univ.filter fun x : ForagingState m ξ ↦ ∀ i, y i ≤ x.1 i
  have hfilter : ∑ x : ForagingState m ξ, redistKernel ρ ξ y x =
      ∑ x ∈ s, multinomialProb (ξ - ∑ i, y i) (redistributionProb ρ m y) (fun i ↦ x.1 i - y i) := by
    simp only [redistKernel_def, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hfilter]
  let t := Finset.piAntidiag (Finset.univ : Finset (Fin m)) (ξ - ∑ i, y i)
  have hbij : ∑ x ∈ s,
      multinomialProb (ξ - ∑ i, y i) (redistributionProb ρ m y) (fun i ↦ x.1 i - y i) =
      ∑ z ∈ t, multinomialProb (ξ - ∑ i, y i) (redistributionProb ρ m y) z := by
    refine Finset.sum_bij (fun (x : ForagingState m ξ) _ i ↦ x.1 i - y i) ?_ ?_ ?_ ?_
    · intro x hx
      have hx_le : ∀ i, y i ≤ x.1 i := (Finset.mem_filter.mp hx).2
      refine Finset.mem_piAntidiag.mpr ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
      have hsub : ∀ i, x.1 i - y i + y i = x.1 i := fun i ↦ Nat.sub_add_cancel (hx_le i)
      have htot : (∑ i, (x.1 i - y i)) + ∑ i, y i = ξ := by
        rw [← Finset.sum_add_distrib]
        simp only [hsub]
        exact x.2
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : ∀ i, y i ≤ x₁.1 i := (Finset.mem_filter.mp hx₁).2
      have h2 : ∀ i, y i ≤ x₂.1 i := (Finset.mem_filter.mp hx₂).2
      ext i
      have h1i := h1 i
      have h2i := h2 i
      have hi : x₁.1 i - y i = x₂.1 i - y i := congrFun heq i
      omega
    · intro z hz
      have hz_sum : ∑ i, z i = ξ - ∑ i, y i := (Finset.mem_piAntidiag.mp hz).1
      let x : ForagingState m ξ := ⟨fun i ↦ y i + z i, by
        rw [Finset.sum_add_distrib, hz_sum, Nat.add_sub_of_le hy]⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ Nat.le_add_right _ _⟩, ?_⟩
      ext i
      exact Nat.add_sub_cancel_left (y i) (z i)
    · intro _ _
      rfl
  rw [hbij, sum_multinomialProb_piAntidiag, sum_redistributionProb hm, one_pow]

/-- One-step Markov transition matrix `A(x | x')` (Equation (3.13)) on `ForagingState m ξ`. -/
noncomputable def transitionMatrix {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (ρ : ℝ) :
    Matrix (ForagingState m ξ) (ForagingState m ξ) ℝ :=
  fun x x' ↦
    ∑ y ∈ Fintype.piFinset (fun i ↦ Finset.Iic (x'.1 i)),
      redistKernel ρ ξ y x * successKernel K ξ x' y

/-- Definitional unfolding of `transitionMatrix`. -/
theorem transitionMatrix_def {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (ρ : ℝ) :
    transitionMatrix K ξ ρ = fun x x' ↦
      ∑ y ∈ Fintype.piFinset (fun i ↦ Finset.Iic (x'.1 i)),
        redistKernel ρ ξ y x * successKernel K ξ x' y := by
  unfold transitionMatrix; rfl

@[simp, grind =]
theorem transitionMatrix_apply {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (ρ : ℝ)
    (x x' : ForagingState m ξ) :
    transitionMatrix K ξ ρ x x' =
      ∑ y ∈ Fintype.piFinset (fun i ↦ Finset.Iic (x'.1 i)),
        redistKernel ρ ξ y x * successKernel K ξ x' y := by
  rw [transitionMatrix_def]

end Kernels

/-! ### 3. Strict positivity, column stochasticity, primitivity, and stationary distribution -/

section StationaryDistribution

/-- Strict positivity (Equation (3.16)) of every entry `A(x | x') > 0` via the all-failure reset
event `y = 0`. -/
theorem transitionMatrix_pos {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x x' : ForagingState m ξ) :
    0 < transitionMatrix K ξ ρ x x' := by
  rw [transitionMatrix_apply]
  have h0_mem : (0 : Fin m → ℕ) ∈ Fintype.piFinset (fun i ↦ Finset.Iic (x'.1 i)) :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Iic.mpr (Nat.zero_le _)
  have h0_pos : 0 < redistKernel ρ ξ 0 x * successKernel K ξ x' 0 :=
    mul_pos (redistKernel_zero_pos hm ξ ρ x) (successKernel_zero_pos hK hξ x')
  refine lt_of_lt_of_le h0_pos
    (Finset.single_le_sum (f := fun y ↦ redistKernel ρ ξ y x * successKernel K ξ x' y)
      (fun y _ ↦ ?_) h0_mem)
  exact mul_nonneg (redistKernel_nonneg hm ξ hρ y x) (successKernel_nonneg hK hξ x' y)

/-- Entrywise nonnegativity of `transitionMatrix K ξ ρ`. -/
theorem transitionMatrix_nonneg {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x x' : ForagingState m ξ) :
    0 ≤ transitionMatrix K ξ ρ x x' :=
  (transitionMatrix_pos hm hξ hK hρ x x').le

/-- Column stochasticity of `transitionMatrix K ξ ρ`: `∑ x, A(x | x') = 1` for every `x'`. -/
theorem transitionMatrix_col_sum {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x' : ForagingState m ξ) :
    ∑ x : ForagingState m ξ, transitionMatrix K ξ ρ x x' = 1 := by
  have _ := hξ; have _ := hK; have _ := hρ
  simp only [transitionMatrix_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ y ∈ Fintype.piFinset (fun i ↦ Finset.Iic (x'.1 i)),
      ∑ x : ForagingState m ξ, redistKernel ρ ξ y x * successKernel K ξ x' y =
        successKernel K ξ x' y := by
    intro y hy
    have hy_le : ∑ i, y i ≤ ξ := by
      rw [← x'.2]
      exact Finset.sum_le_sum fun i _ ↦ Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hy i)
    rw [← Finset.sum_mul, sum_redistKernel hm ξ ρ hy_le, one_mul]
  rw [Finset.sum_congr rfl hterm, sum_successKernel]

/-- Primitivity of `transitionMatrix K ξ ρ` (`(transitionMatrix K ξ ρ).IsPrimitive`). -/
theorem transitionMatrix_isPrimitive {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (transitionMatrix K ξ ρ).IsPrimitive :=
  ⟨transitionMatrix_nonneg hm hξ hK hρ, 1, zero_lt_one, fun x x' ↦ by
    rw [pow_one]
    exact transitionMatrix_pos hm hξ hK hρ x x'⟩

/-- The Perron root of `transitionMatrix K ξ ρ` equals `1`. -/
theorem transitionMatrix_perronRoot {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (transitionMatrix K ξ ρ).perronRoot = 1 := by
  have _ : Nonempty (ForagingState m ξ) := foragingState_nonempty hm ξ
  obtain ⟨r, _, hr_eq, v, _, hv, _, hAv, _, _⟩ :=
    (transitionMatrix_isPrimitive hm hξ hK hρ).isIrreducible.exists_normalized_perron_eigenvectors
  have hsum_v : 0 < ∑ x : ForagingState m ξ, v x :=
    Finset.sum_pos (fun x _ ↦ hv x) Finset.univ_nonempty
  have hsum_eq : r * ∑ x : ForagingState m ξ, v x = ∑ x : ForagingState m ξ, v x := by
    calc r * ∑ x : ForagingState m ξ, v x
        = ∑ x : ForagingState m ξ, (r • v) x := by simp [Finset.mul_sum]
      _ = ∑ x : ForagingState m ξ, (transitionMatrix K ξ ρ *ᵥ v) x := by rw [hAv]
      _ = ∑ x : ForagingState m ξ, ∑ x' : ForagingState m ξ,
            transitionMatrix K ξ ρ x x' * v x' := rfl
      _ = ∑ x' : ForagingState m ξ,
            (∑ x : ForagingState m ξ, transitionMatrix K ξ ρ x x') * v x' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ x' : ForagingState m ξ, v x' := by
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [transitionMatrix_col_sum hm hξ hK hρ x', one_mul]
  have hr1 : r = 1 := mul_right_cancel₀ hsum_v.ne' (hsum_eq.trans (one_mul _).symm)
  rw [← hr_eq, hr1]

/-- Existence and uniqueness of the stationary probability distribution `π` solving `A π = π`
(Equations (3.14)–(3.15)). -/
theorem existsUnique_stationaryDist {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ∃! π : ForagingState m ξ → ℝ,
      (∀ x, 0 ≤ π x) ∧ (∑ x, π x = 1) ∧ transitionMatrix K ξ ρ *ᵥ π = π := by
  have _ : Nonempty (ForagingState m ξ) := foragingState_nonempty hm ξ
  have hprim := transitionMatrix_isPrimitive hm hξ hK hρ
  obtain ⟨r, _, hr_eq, v, _, hv, _, hAv, _, _⟩ :=
    hprim.isIrreducible.exists_normalized_perron_eigenvectors
  have hr1 : r = 1 := by rw [hr_eq, transitionMatrix_perronRoot hm hξ hK hρ]
  rw [hr1, one_smul] at hAv
  let S : ℝ := ∑ x : ForagingState m ξ, v x
  have hS_pos : 0 < S := Finset.sum_pos (fun x _ ↦ hv x) Finset.univ_nonempty
  let π₀ : ForagingState m ξ → ℝ := S⁻¹ • v
  have hπ₀_pos : ∀ x, 0 < π₀ x := fun x ↦ mul_pos (inv_pos.mpr hS_pos) (hv x)
  have hπ₀_sum : ∑ x : ForagingState m ξ, π₀ x = 1 := by
    simp only [π₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hS_pos.ne'
  have hπ₀_eig : transitionMatrix K ξ ρ *ᵥ π₀ = π₀ := by
    rw [Matrix.mulVec_smul, hAv]
  refine ⟨π₀, ⟨fun x ↦ (hπ₀_pos x).le, hπ₀_sum, hπ₀_eig⟩, ?_⟩
  rintro π ⟨_, hπ_sum, hπ_eig⟩
  have hπ_eig' : transitionMatrix K ξ ρ *ᵥ π = (1 : ℝ) • π := by rwa [one_smul]
  have hπ₀_eig' : transitionMatrix K ξ ρ *ᵥ π₀ = (1 : ℝ) • π₀ := by rwa [one_smul]
  obtain ⟨c, rfl⟩ := hprim.isIrreducible.exists_eq_smul_of_mulVec_eq_smul hπ₀_pos hπ₀_eig' hπ_eig'
  have hc : c = 1 := by
    have hs := hπ_sum
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ₀_sum, mul_one] at hs
    exact hs
  rw [hc, one_smul]

/-- The unique stationary distribution `π(·; K, ξ, ρ)` of the finite-population Markov chain
(`0` outside the valid parameter domain). -/
noncomputable def stationaryDist {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (ρ : ℝ) :
    ForagingState m ξ → ℝ :=
  if h : 0 < m ∧ 0 < ξ ∧ (∀ i, 0 < K i) ∧ ρ ∈ Set.Icc (0 : ℝ) 1 then
    (existsUnique_stationaryDist h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

/-- Unfolding of `stationaryDist` on the valid parameter domain. -/
theorem stationaryDist_def {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    stationaryDist K ξ ρ =
      (existsUnique_stationaryDist hm hξ hK hρ).choose := by
  unfold stationaryDist
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hm, hξ, hK, hρ⟩)

/-- Total probability mass of `stationaryDist K ξ ρ` equals `1`. -/
theorem sum_stationaryDist {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x : ForagingState m ξ, stationaryDist K ξ ρ x = 1 := by
  rw [stationaryDist_def hm hξ hK hρ]
  exact (existsUnique_stationaryDist hm hξ hK hρ).choose_spec.1.2.1

/-- Stationarity equation `A *ᵥ π = π` (Equation (3.15)) for `stationaryDist K ξ ρ`. -/
theorem transitionMatrix_mulVec_stationaryDist {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ)
    {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    transitionMatrix K ξ ρ *ᵥ stationaryDist K ξ ρ = stationaryDist K ξ ρ := by
  rw [stationaryDist_def hm hξ hK hρ]
  exact (existsUnique_stationaryDist hm hξ hK hρ).choose_spec.1.2.2

/-- Strict positivity `π(x) > 0` of every component of `stationaryDist K ξ ρ`. -/
theorem stationaryDist_pos {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : ForagingState m ξ) :
    0 < stationaryDist K ξ ρ x := by
  have _ : Nonempty (ForagingState m ξ) := foragingState_nonempty hm ξ
  have hirr := (transitionMatrix_isPrimitive hm hξ hK hρ).isIrreducible
  have hnonneg : ∀ y, 0 ≤ stationaryDist K ξ ρ y := by
    rw [stationaryDist_def hm hξ hK hρ]
    exact (existsUnique_stationaryDist hm hξ hK hρ).choose_spec.1.1
  have hne : stationaryDist K ξ ρ ≠ 0 := by
    intro h0
    have hs := sum_stationaryDist hm hξ hK hρ
    simp [h0] at hs
  have heig : transitionMatrix K ξ ρ *ᵥ stationaryDist K ξ ρ = (1 : ℝ) • stationaryDist K ξ ρ := by
    rw [one_smul]
    exact transitionMatrix_mulVec_stationaryDist hm hξ hK hρ
  exact hirr.pos_of_mulVec_eq_smul hnonneg hne heig x

/-- Nonnegativity `0 ≤ π(x)` of every component of `stationaryDist K ξ ρ`. -/
theorem stationaryDist_nonneg {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : ForagingState m ξ) :
    0 ≤ stationaryDist K ξ ρ x :=
  (stationaryDist_pos hm hξ hK hρ x).le

/-- Uniqueness characterization: any nonnegative probability vector solving `A *ᵥ π = π` equals
`stationaryDist K ξ ρ`. -/
theorem eq_stationaryDist_of_mulVec_eq {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {π : ForagingState m ξ → ℝ}
    (hnonneg : ∀ x, 0 ≤ π x) (hsum : ∑ x, π x = 1)
    (heig : transitionMatrix K ξ ρ *ᵥ π = π) :
    π = stationaryDist K ξ ρ := by
  rw [stationaryDist_def hm hξ hK hρ]
  exact (existsUnique_stationaryDist hm hξ hK hρ).choose_spec.2 π ⟨hnonneg, hsum, heig⟩

end StationaryDistribution

/-! ### 4. Long-term reward rate, relaxation convergence, and continuity in `ρ` -/

section RewardAndConvergence

/-- Instantaneous expected fraction of successful foragers `∑_i f_i(x_i / ξ)` in state `x`
(Equation (3.19)). -/
noncomputable def stateReward {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (x : ForagingState m ξ) : ℝ :=
  ∑ i, K i * ((x.1 i : ℝ) / (ξ : ℝ)) / (K i + (x.1 i : ℝ) / (ξ : ℝ))

/-- Definitional unfolding of `stateReward`. -/
theorem stateReward_def {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (x : ForagingState m ξ) :
    stateReward K ξ x =
      ∑ i, K i * ((x.1 i : ℝ) / (ξ : ℝ)) / (K i + (x.1 i : ℝ) / (ξ : ℝ)) := by
  unfold stateReward; rfl

/-- Nonnegativity of `stateReward` for positive resource abundances `K_i > 0`. -/
theorem stateReward_nonneg {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) (ξ : ℕ)
    (x : ForagingState m ξ) : 0 ≤ stateReward K ξ x := by
  rw [stateReward_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hx : (0 : ℝ) ≤ (x.1 i : ℝ) / (ξ : ℝ) := by positivity
  exact div_nonneg (mul_nonneg (hK i).le hx) (by linarith [hK i])

/-- Upper bound `stateReward K ξ x ≤ 1` for `0 < ξ` and `∀ i, 0 < K_i`. -/
theorem stateReward_le_one {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) {ξ : ℕ} (hξ : 0 < ξ)
    (x : ForagingState m ξ) : stateReward K ξ x ≤ 1 := by
  have hξ_pos : (0 : ℝ) < (ξ : ℝ) := Nat.cast_pos.mpr hξ
  rw [stateReward_def]
  calc ∑ i, K i * ((x.1 i : ℝ) / (ξ : ℝ)) / (K i + (x.1 i : ℝ) / (ξ : ℝ))
      ≤ ∑ i, (x.1 i : ℝ) / (ξ : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hx_nn : (0 : ℝ) ≤ (x.1 i : ℝ) / (ξ : ℝ) := by positivity
        rw [div_le_iff₀ (by linarith [hK i])]
        nlinarith [hK i]
    _ = (∑ i, (x.1 i : ℝ)) / (ξ : ℝ) := (Finset.sum_div _ _ _).symm
    _ = 1 := by
        have hsum : (∑ i, (x.1 i : ℝ)) = (ξ : ℝ) := by exact_mod_cast x.2
        rw [hsum, div_self hξ_pos.ne']

/-- One-step expected successful-forager fraction `𝔼_p[R] / ξ` (Equation (3.19)) under state
distribution `p`. -/
noncomputable def expectedSuccessFraction {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ)
    (p : ForagingState m ξ → ℝ) : ℝ :=
  (1 / (ξ : ℝ)) *
    ∑ x : ForagingState m ξ,
      (∑ y ∈ Fintype.piFinset (fun i ↦ Finset.Iic (x.1 i)),
        (∑ i, (y i : ℝ)) * successKernel K ξ x y) * p x

/-- Definitional unfolding of `expectedSuccessFraction`. -/
theorem expectedSuccessFraction_def {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ)
    (p : ForagingState m ξ → ℝ) :
    expectedSuccessFraction K ξ p =
      (1 / (ξ : ℝ)) *
        ∑ x : ForagingState m ξ,
          (∑ y ∈ Fintype.piFinset (fun i ↦ Finset.Iic (x.1 i)),
            (∑ i, (y i : ℝ)) * successKernel K ξ x y) * p x := by
  unfold expectedSuccessFraction; rfl

/-- Reduction of the binomial expectation to the state reward expectation (Equation (3.19)). -/
theorem expectedSuccessFraction_eq_sum_stateReward {m : ℕ} (K : Fin m → ℝ) {ξ : ℕ} (hξ : 0 < ξ)
    (p : ForagingState m ξ → ℝ) :
    expectedSuccessFraction K ξ p = ∑ x : ForagingState m ξ, stateReward K ξ x * p x := by
  have hξ_ne : (ξ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hξ.ne'
  rw [expectedSuccessFraction_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hbox : ∑ y ∈ Fintype.piFinset (fun i ↦ Finset.Iic (x.1 i)),
      (∑ i, (y i : ℝ)) * successKernel K ξ x y =
      ∑ i, (x.1 i : ℝ) * siteForagingProb (K i) (x.1 i) ξ := by
    simp_rw [Finset.sum_mul, successKernel_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : ∀ y : Fin m → ℕ,
        (y i : ℝ) * ∏ j, binomProb (x.1 j) (y j) (siteForagingProb (K j) (x.1 j) ξ) =
          ∏ j, if j = i then
            (y j : ℝ) * binomProb (x.1 j) (y j) (siteForagingProb (K j) (x.1 j) ξ)
          else binomProb (x.1 j) (y j) (siteForagingProb (K j) (x.1 j) ξ) := by
      intro y
      rw [← Finset.mul_prod_erase (M := ℝ) (s := Finset.univ) (a := i)
            (f := fun j ↦ binomProb (x.1 j) (y j) (siteForagingProb (K j) (x.1 j) ξ))
            (Finset.mem_univ i),
          ← Finset.mul_prod_erase (M := ℝ) (s := Finset.univ) (a := i)
            (f := fun j ↦ if j = i then
              (y j : ℝ) * binomProb (x.1 j) (y j) (siteForagingProb (K j) (x.1 j) ξ)
            else binomProb (x.1 j) (y j) (siteForagingProb (K j) (x.1 j) ξ))
            (Finset.mem_univ i)]
      simp only [↓reduceIte]
      rw [← mul_assoc]
      congr 1
      refine Finset.prod_congr (M := ℝ) rfl fun j hj ↦ ?_
      simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
    simp_rw [hsplit]
    rw [← Finset.prod_univ_sum (fun j ↦ Finset.Iic (x.1 j))
          (fun j k ↦ if j = i then (k : ℝ) * binomProb (x.1 j) k (siteForagingProb (K j) (x.1 j) ξ)
            else binomProb (x.1 j) k (siteForagingProb (K j) (x.1 j) ξ)),
      ← Finset.mul_prod_erase (M := ℝ) (s := Finset.univ) (a := i)
        (f := fun j ↦ ∑ k ∈ Finset.Iic (x.1 j),
          if j = i then (k : ℝ) * binomProb (x.1 j) k (siteForagingProb (K j) (x.1 j) ξ)
          else binomProb (x.1 j) k (siteForagingProb (K j) (x.1 j) ξ))
        (Finset.mem_univ i)]
    simp only [↓reduceIte]
    rw [sum_mul_binomProb (x.1 i) _]
    have hrest : ∏ j ∈ Finset.univ.erase i,
        ∑ k ∈ Finset.Iic (x.1 j),
          (if j = i then (k : ℝ) * binomProb (x.1 j) k (siteForagingProb (K j) (x.1 j) ξ)
           else binomProb (x.1 j) k (siteForagingProb (K j) (x.1 j) ξ)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
      exact sum_binomProb (x.1 j) _
    rw [hrest, mul_one]
  rw [hbox, ← mul_assoc]
  congr 1
  rw [Finset.mul_sum, stateReward_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [siteForagingProb_def]
  field_simp [hξ_ne]

/-- Long-term finite-population foraging reward rate `μ_ξ(ρ) = ∑_x (∑_i f_i(x_i/ξ)) π(x)`
(Equation (3.19)). -/
noncomputable def finiteRewardRate {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (ρ : ℝ) : ℝ :=
  ∑ x : ForagingState m ξ, stateReward K ξ x * stationaryDist K ξ ρ x

/-- Definitional unfolding of `finiteRewardRate`. -/
theorem finiteRewardRate_def {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) (ρ : ℝ) :
    finiteRewardRate K ξ ρ =
      ∑ x : ForagingState m ξ, stateReward K ξ x * stationaryDist K ξ ρ x := by
  unfold finiteRewardRate; rfl

/-- Nonnegativity of `finiteRewardRate`. -/
theorem finiteRewardRate_nonneg {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ finiteRewardRate K ξ ρ := by
  rw [finiteRewardRate_def]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (stateReward_nonneg hK ξ x) (stationaryDist_nonneg hm hξ hK hρ x)

/-- Upper bound `finiteRewardRate K ξ ρ ≤ 1`. -/
theorem finiteRewardRate_le_one {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    finiteRewardRate K ξ ρ ≤ 1 := by
  rw [finiteRewardRate_def]
  calc ∑ x : ForagingState m ξ, stateReward K ξ x * stationaryDist K ξ ρ x
      ≤ ∑ x : ForagingState m ξ, 1 * stationaryDist K ξ ρ x := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (stateReward_le_one hK hξ x)
          (stationaryDist_nonneg hm hξ hK hρ x)
    _ = 1 := by simp [sum_stationaryDist hm hξ hK hρ]

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α] {S : Set α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Relaxation convergence (Equation (3.21)): from any normalized initial distribution `p₀`,
`A^n *ᵥ p₀` converges to `stationaryDist K ξ ρ` as `n → ∞`. -/
theorem tendsto_pow_mulVec_stationaryDist {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {p₀ : ForagingState m ξ → ℝ}
    (hp₀ : ∑ x, p₀ x = 1) :
    Filter.Tendsto (fun n ↦ (transitionMatrix K ξ ρ ^ n) *ᵥ p₀) Filter.atTop
      (nhds (stationaryDist K ξ ρ)) := by
  have _ : Nonempty (ForagingState m ξ) := foragingState_nonempty hm ξ
  have hprim := transitionMatrix_isPrimitive hm hξ hK hρ
  have hperron := hprim.tendsto_pow_perronRoot_inv_smul
  rw [transitionMatrix_perronRoot hm hξ hK hρ, inv_one, one_smul] at hperron
  have hP : hprim.isIrreducible.perronProjection =
      Matrix.vecMulVec (stationaryDist K ξ ρ) (fun _ ↦ 1) := by
    refine (hprim.isIrreducible.vecMulVec_eq_perronProjection (r₁ := 1) (r₂ := 1)
      (stationaryDist_pos hm hξ hK hρ) (fun _ ↦ zero_lt_one) ?_ ?_ ?_).symm
    · rw [one_smul]
      exact transitionMatrix_mulVec_stationaryDist hm hξ hK hρ
    · ext x'
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.smul_apply,
        smul_eq_mul]
      exact transitionMatrix_col_sum hm hξ hK hρ x'
    · simp only [dotProduct, one_mul]
      exact sum_stationaryDist hm hξ hK hρ
  rw [hP] at hperron
  have hvec : Filter.Tendsto (fun n ↦ (transitionMatrix K ξ ρ ^ n) *ᵥ p₀) Filter.atTop
      (nhds (Matrix.vecMulVec (stationaryDist K ξ ρ) (fun _ ↦ 1) *ᵥ p₀)) := by
    refine tendsto_pi_nhds.mpr fun x ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine tendsto_sum_atTop _ _ _ fun x' _ ↦ ?_
    exact (((continuous_apply_apply x x').tendsto _).comp hperron).mul tendsto_const_nhds
  have hlim_eq : Matrix.vecMulVec (stationaryDist K ξ ρ) (fun _ ↦ 1) *ᵥ p₀ =
      stationaryDist K ξ ρ := by
    ext x
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_one, ← Finset.mul_sum, hp₀]
  rwa [hlim_eq] at hvec

/-- Asymptotic convergence of the expected reward rate `𝔼[R_n] / ξ` to `finiteRewardRate K ξ ρ`
(Equations (3.18)–(3.19)). -/
theorem tendsto_expectedReward_eq_finiteRewardRate {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ)
    {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    {p₀ : ForagingState m ξ → ℝ} (hp₀ : ∑ x, p₀ x = 1) :
    Filter.Tendsto (fun n ↦ expectedSuccessFraction K ξ ((transitionMatrix K ξ ρ ^ n) *ᵥ p₀))
      Filter.atTop (nhds (finiteRewardRate K ξ ρ)) := by
  simp_rw [expectedSuccessFraction_eq_sum_stateReward K hξ]
  rw [finiteRewardRate_def]
  refine tendsto_sum_atTop _ _ _ fun x _ ↦ ?_
  exact tendsto_const_nhds.mul
    (((continuous_apply x).tendsto _).comp
      (tendsto_pow_mulVec_stationaryDist hm hξ hK hρ hp₀))

private lemma continuous_redistributionProb {m : ℕ} (y : Fin m → ℕ) (i : Fin m) :
    Continuous (fun ρ : ℝ ↦ redistributionProb ρ m y i) := by
  simp only [redistributionProb_def]
  split_ifs
  · exact continuous_const
  · fun_prop

private lemma continuous_transitionMatrix {m : ℕ} (K : Fin m → ℝ) (ξ : ℕ) :
    Continuous (fun ρ : ℝ ↦ transitionMatrix K ξ ρ) := by
  refine continuous_pi fun x ↦ continuous_pi fun x' ↦ ?_
  simp only [transitionMatrix_apply]
  refine continuous_sum_finset _ _ fun y _ ↦ ?_
  refine Continuous.mul ?_ continuous_const
  simp only [redistKernel_def]
  split_ifs
  · simp only [multinomialProb_def]
    split_ifs
    · refine Continuous.mul continuous_const ?_
      refine continuous_prod_finset (Finset.univ : Finset (Fin m)) _ fun i _ ↦ ?_
      exact (continuous_redistributionProb y i).pow _
    · exact continuous_const
  · exact continuous_const

/-- Continuity of the stationary distribution `ρ ↦ stationaryDist K ξ ρ` on `[0, 1]`. -/
theorem continuousOn_stationaryDist {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) :
    ContinuousOn (stationaryDist K ξ) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let I := Set.Icc (0 : ℝ) 1
  let Δ := { v : ForagingState m ξ → ℝ | (∀ x, 0 ≤ v x) ∧ ∑ x, v x = 1 }
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ : ForagingState m ξ ↦ Set.Icc (0 : ℝ) 1) := by
    intro v hv x _
    refine ⟨hv.1 x, ?_⟩
    calc v x ≤ ∑ y, v y := Finset.single_le_sum (fun y _ ↦ hv.1 y) (Finset.mem_univ x)
      _ = 1 := hv.2
  have hΔ_closed : IsClosed Δ := by
    dsimp only [Δ]
    rw [Set.ofPred_and]
    refine IsClosed.inter (X := ForagingState m ξ → ℝ) ?_ ?_
    · have heq : { v : ForagingState m ξ → ℝ | ∀ x, 0 ≤ v x } =
          ⋂ x : ForagingState m ξ, { v : ForagingState m ξ → ℝ | 0 ≤ v x } := by ext; simp
      rw [heq]
      exact isClosed_iInter
        (f := fun x : ForagingState m ξ ↦ { v : ForagingState m ξ → ℝ | 0 ≤ v x })
        fun x ↦ isClosed_le continuous_const (continuous_apply x)
    · exact isClosed_eq (continuous_sum_finset _ _ fun x _ ↦ continuous_apply x) continuous_const
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have _ : CompactSpace Δ := isCompact_iff_compactSpace.mp hΔ_compact
  let G := { p : I × Δ | transitionMatrix K ξ p.1.1 *ᵥ p.2.1 = p.2.1 }
  have hG_closed : IsClosed G := by
    refine isClosed_eq ?_ (continuous_subtype_val.comp continuous_snd)
    refine continuous_pi fun x ↦ continuous_sum_finset _ _ fun x' _ ↦ ?_
    have hA : Continuous (fun p : I × Δ ↦ transitionMatrix K ξ p.1.1 x x') :=
      ((continuous_apply_apply x x').comp
        ((continuous_transitionMatrix K ξ).comp (continuous_subtype_val.comp continuous_fst)))
    have hv : Continuous (fun p : I × Δ ↦ p.2.1 x') :=
      (continuous_apply x').comp (continuous_subtype_val.comp continuous_snd)
    exact hA.mul hv
  have _ : CompactSpace G := isCompact_iff_compactSpace.mp hG_closed.isCompact
  let proj : G → I := fun p ↦ p.1.1
  have hproj_cont : Continuous proj := continuous_fst.comp continuous_subtype_val
  have hproj_bij : Function.Bijective proj := by
    refine ⟨?_, ?_⟩
    · intro p₁ p₂ hp
      ext1
      refine Prod.ext hp ?_
      ext1
      have hv₁ : p₁.1.2.1 = stationaryDist K ξ p₁.1.1 :=
        eq_stationaryDist_of_mulVec_eq hm hξ hK p₁.1.1.2 p₁.1.2.2.1 p₁.1.2.2.2 p₁.2
      have hv₂ : p₂.1.2.1 = stationaryDist K ξ p₂.1.1 :=
        eq_stationaryDist_of_mulVec_eq hm hξ hK p₂.1.1.2 p₂.1.2.2.1 p₂.1.2.2.2 p₂.2
      rw [hv₁, hv₂, congrArg Subtype.val hp]
    · intro r
      refine ⟨⟨(r, ⟨stationaryDist K ξ r.1,
        ⟨stationaryDist_nonneg hm hξ hK r.2, sum_stationaryDist hm hξ hK r.2⟩⟩),
        transitionMatrix_mulVec_stationaryDist hm hξ hK r.2⟩, rfl⟩
  let e : G ≃ₜ I := hproj_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective proj hproj_bij)
  have heq_fn : (Set.Icc (0 : ℝ) 1).domRestrict (stationaryDist K ξ) =
      fun r : I ↦ (e.symm r).1.2.1 := by
    ext r x
    have hproj_symm : (e.symm r).1.1 = r := e.apply_symm_apply r
    have hstat : (e.symm r).1.2.1 = stationaryDist K ξ (e.symm r).1.1 :=
      eq_stationaryDist_of_mulVec_eq hm hξ hK (e.symm r).1.1.2 (e.symm r).1.2.2.1
        (e.symm r).1.2.2.2 (e.symm r).2
    have hval : (e.symm r).1.1.1 = r.1 := congrArg Subtype.val hproj_symm
    change stationaryDist K ξ r.1 x = (e.symm r).1.2.1 x
    rw [hstat, hval]
  rw [heq_fn]
  exact continuous_subtype_val.comp
    (continuous_snd.comp (continuous_subtype_val.comp e.continuous_symm))

/-- Continuity of the finite-population reward rate `ρ ↦ finiteRewardRate K ξ ρ` on `[0, 1]`. -/
theorem continuousOn_finiteRewardRate {m ξ : ℕ} (hm : 0 < m) (hξ : 0 < ξ) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) :
    ContinuousOn (finiteRewardRate K ξ) (Set.Icc (0 : ℝ) 1) := by
  have hcomp : ContinuousOn (fun ρ ↦ ∑ x : ForagingState m ξ,
      stateReward K ξ x * stationaryDist K ξ ρ x) (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_sum_finset _ _ fun x _ ↦ ?_
    exact continuousOn_const.mul ((continuous_apply x).comp_continuousOn
      (continuousOn_stationaryDist hm hξ hK))
  refine hcomp.congr fun ρ _ ↦ finiteRewardRate_def K ξ ρ

end RewardAndConvergence

end Papers.arxiv_2308_00298
