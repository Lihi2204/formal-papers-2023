module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaaben Kouki, Melvin Drent, Collin Drent,
   Mohamed Zied Babai, "Dedicated maintenance and repair shop control for spare parts networks",
   arXiv:2308.12640v1, https://arxiv.org/abs/2308.12640. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.Queueing.MG1Stationary
public import Papers.arxiv_2308_12640.AgeInstallation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Multi-Class FCFS Repair Shop Decomposition

Formalizes Section 4.1 ("Repairing under a first-come, first-served discipline") of Kouki,
Drent, Drent, and Babai, *"Dedicated maintenance and repair shop control for spare parts
networks"* (`arXiv:2308.12640v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. Two-node closed Jackson subnetwork:
   `subnetworkWeight`, `subnetworkProb`, `subnetworkGenerator`, Markov generator check,
   detailed balance, `π ᵥ* Q = 0`, `marieNodeArrivalRate_eq_shopService`, and
   `marieShopArrivalRate_eq_nodeService`.
2. Isolated capital-good throughput: `isolatedNodeThroughput`, strict
   positivity, and flow conservation.
3. Multi-class FCFS `K`-server repair shop (`\label{eq25}`–`\label{eq27}`): `FcfsShopState`,
   `fcfsShopWeight`, `fcfsShopProb`, `fcfsShopMarginal`, `fcfsShopDepartureRate`,
   `fcfsShopGenerator`, Markov generator check, detailed balance, `P₀ ᵥ* Q₀ = 0`, marginal sum,
   `marieShopThroughput`, and `marieShopThroughput_mul_marginal_eq`.
4. Marie–Baynat–Dallery iteration (`Algorithm \ref{algo3}`): `marieInitRates`,
   `marieIterationStep`, `marieIter`, `marieIter_pos`, `marieConverged`, and domain witnesses.

Source notes: `\mu_{i,0}` vs `\mu_{0,i}` in `\eqref{prodnetwork0}`/`\eqref{arrivalrate}` are
unified as `μ_0`; in `Algorithm \ref{algo3}`, Step 2 superscript `r` denotes `v`, Step 3 range
`0..S_i-1` is aligned to `1..S_i`, and termination is quantified uniformly via `|·| ≤ ε`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_12640

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators

private lemma vecMul_eq_zero_of_detailedBalance {α : Type*} [Fintype α] (Q : Matrix α α ℝ)
    (π : α → ℝ) (hrow : ∀ y, ∑ x, Q y x = 0)
    (hdb : ∀ x y, π x * Q x y = π y * Q y x) : π ᵥ* Q = 0 := by
  ext y; change ∑ x, π x * Q x y = 0
  calc ∑ x, π x * Q x y = ∑ x, π y * Q y x := Finset.sum_congr rfl fun x _ ↦ hdb x y
    _ = π y * ∑ x, Q y x := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [hrow y, mul_zero]

/-! ### 1. Two-Node Closed Jackson Subnetwork -/

/-- Product-form weight `\tilde{P}_i(n) / T_i` (`\eqref{prodnetwork0}`). -/
def subnetworkWeight (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.Icc 1 n, (μ_i k)⁻¹) * (∏ k ∈ Finset.Icc 1 (S - n), (μ_0 k)⁻¹)
lemma subnetworkWeight_def (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (n : ℕ) :
    subnetworkWeight S μ_i μ_0 n = (∏ k ∈ Finset.Icc 1 n, (μ_i k)⁻¹) *
      (∏ k ∈ Finset.Icc 1 (S - n), (μ_0 k)⁻¹) := by unfold subnetworkWeight; rfl
@[simp, grind =] lemma subnetworkWeight_apply (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (n : ℕ) :
    subnetworkWeight S μ_i μ_0 n = (∏ k ∈ Finset.Icc 1 n, (μ_i k)⁻¹) *
      (∏ k ∈ Finset.Icc 1 (S - n), (μ_0 k)⁻¹) := subnetworkWeight_def S μ_i μ_0 n

private lemma subnetworkWeight_nonneg {S : ℕ} {μ_i μ_0 : ℕ → ℝ}
    (hμi : ∀ k ∈ Finset.Icc 1 S, 0 ≤ μ_i k) (hμ0 : ∀ k ∈ Finset.Icc 1 S, 0 ≤ μ_0 k)
    {n : ℕ} (hn : n ≤ S) : 0 ≤ subnetworkWeight S μ_i μ_0 n := by
  rw [subnetworkWeight_apply]
  refine mul_nonneg (Finset.prod_nonneg fun k hk ↦ inv_nonneg.mpr (hμi k ?_))
    (Finset.prod_nonneg fun k hk ↦ inv_nonneg.mpr (hμ0 k ?_)) <;>
    (rw [Finset.mem_Icc] at hk ⊢; omega)

private lemma subnetworkWeight_pos {S : ℕ} {μ_i μ_0 : ℕ → ℝ}
    (hμi : ∀ k ∈ Finset.Icc 1 S, 0 < μ_i k) (hμ0 : ∀ k ∈ Finset.Icc 1 S, 0 < μ_0 k)
    {n : ℕ} (hn : n ≤ S) : 0 < subnetworkWeight S μ_i μ_0 n := by
  rw [subnetworkWeight_apply]
  refine mul_pos (Finset.prod_pos fun k hk ↦ inv_pos.mpr (hμi k ?_))
    (Finset.prod_pos fun k hk ↦ inv_pos.mpr (hμ0 k ?_)) <;>
    (rw [Finset.mem_Icc] at hk ⊢; omega)

private lemma sum_subnetworkWeight_pos {S : ℕ} {μ_i μ_0 : ℕ → ℝ}
    (hμi : ∀ k ∈ Finset.Icc 1 S, 0 < μ_i k) (hμ0 : ∀ k ∈ Finset.Icc 1 S, 0 < μ_0 k) :
    0 < ∑ m ∈ Finset.range (S + 1), subnetworkWeight S μ_i μ_0 m :=
  (subnetworkWeight_pos hμi hμ0 (Nat.zero_le S)).trans_le (Finset.single_le_sum
    (fun _ hm ↦ subnetworkWeight_nonneg (fun k hk ↦ (hμi k hk).le)
      (fun k hk ↦ (hμ0 k hk).le) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    (Finset.mem_range.mpr (Nat.succ_pos S)))

private lemma subnetworkWeight_detailed_balance {S : ℕ} {μ_i μ_0 : ℕ → ℝ} {n : ℕ} (hn : n < S)
    (hi : μ_i (n + 1) ≠ 0) (h0 : μ_0 (S - n) ≠ 0) :
    subnetworkWeight S μ_i μ_0 (n + 1) * μ_i (n + 1) =
      subnetworkWeight S μ_i μ_0 n * μ_0 (S - n) := by
  have hIcc1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc2 : Finset.Icc 1 (S - n) = insert (S - n) (Finset.Icc 1 (S - (n + 1))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [subnetworkWeight_apply, subnetworkWeight_apply, hIcc1,
    Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), hIcc2,
    Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
  field_simp [hi, h0]

/-- Stationary probability `\tilde{P}_i(n)` (`\eqref{prodnetwork0}`). -/
def subnetworkProb (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≤ S then
    subnetworkWeight S μ_i μ_0 n / ∑ m ∈ Finset.range (S + 1), subnetworkWeight S μ_i μ_0 m
  else 0
lemma subnetworkProb_def (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (n : ℕ) : subnetworkProb S μ_i μ_0 n =
    if n ≤ S then subnetworkWeight S μ_i μ_0 n /
      ∑ m ∈ Finset.range (S + 1), subnetworkWeight S μ_i μ_0 m else 0 := by
  unfold subnetworkProb; rfl
@[simp, grind =] lemma subnetworkProb_apply (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (n : ℕ) :
    subnetworkProb S μ_i μ_0 n = if n ≤ S then subnetworkWeight S μ_i μ_0 n /
      ∑ m ∈ Finset.range (S + 1), subnetworkWeight S μ_i μ_0 m else 0 :=
  subnetworkProb_def S μ_i μ_0 n

/-- Nonnegativity of `subnetworkProb` under positive rates. -/
theorem subnetworkProb_nonneg {S : ℕ} {μ_i μ_0 : ℕ → ℝ}
    (hμi : ∀ k ∈ Finset.Icc 1 S, 0 < μ_i k) (hμ0 : ∀ k ∈ Finset.Icc 1 S, 0 < μ_0 k)
    (n : ℕ) : 0 ≤ subnetworkProb S μ_i μ_0 n := by
  rw [subnetworkProb_apply]; split_ifs with hn
  · exact div_nonneg (subnetworkWeight_nonneg (fun k hk ↦ (hμi k hk).le)
      (fun k hk ↦ (hμ0 k hk).le) hn) (sum_subnetworkWeight_pos hμi hμ0).le
  · exact le_rfl

/-- Strict positivity of `subnetworkProb S μ_i μ_0 n` for `n ≤ S`. -/
theorem subnetworkProb_pos {S : ℕ} {μ_i μ_0 : ℕ → ℝ}
    (hμi : ∀ k ∈ Finset.Icc 1 S, 0 < μ_i k) (hμ0 : ∀ k ∈ Finset.Icc 1 S, 0 < μ_0 k)
    {n : ℕ} (hn : n ≤ S) : 0 < subnetworkProb S μ_i μ_0 n := by
  rw [subnetworkProb_apply, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  exact div_pos (subnetworkWeight_pos hμi hμ0 hn) (sum_subnetworkWeight_pos hμi hμ0)

/-- Total mass of `subnetworkProb` on `{0, ..., S}` equals `1`. -/
theorem sum_subnetworkProb {S : ℕ} {μ_i μ_0 : ℕ → ℝ}
    (hμi : ∀ k ∈ Finset.Icc 1 S, 0 < μ_i k) (hμ0 : ∀ k ∈ Finset.Icc 1 S, 0 < μ_0 k) :
    ∑ n ∈ Finset.range (S + 1), subnetworkProb S μ_i μ_0 n = 1 := by
  rw [Finset.sum_congr rfl fun n hn ↦ by
      rw [subnetworkProb_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) h],
    ← Finset.sum_div, div_self (sum_subnetworkWeight_pos hμi hμ0).ne']

/-- Detailed balance of `subnetworkProb`:
`\tilde{P}_i(n + 1) \mu_i(n + 1) = \tilde{P}_i(n) \mu_0(S - n)`. -/
theorem subnetworkProb_detailed_balance {S : ℕ} {μ_i μ_0 : ℕ → ℝ}
    (hμi : ∀ k ∈ Finset.Icc 1 S, 0 < μ_i k) (hμ0 : ∀ k ∈ Finset.Icc 1 S, 0 < μ_0 k)
    {n : ℕ} (hn : n < S) :
    subnetworkProb S μ_i μ_0 (n + 1) * μ_i (n + 1) =
      subnetworkProb S μ_i μ_0 n * μ_0 (S - n) := by
  have hi := (hμi (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).ne'
  have h0 := (hμ0 (S - n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).ne'
  rw [subnetworkProb_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n + 1 ≤ S) h,
    subnetworkProb_apply, ite_eq_left_iff.mpr fun h ↦ absurd hn.le h,
    div_mul_eq_mul_div, div_mul_eq_mul_div, subnetworkWeight_detailed_balance hn hi h0]

/-- Birth–death CTMC generator of the 2-node closed Jackson subnetwork on `Fin (S + 1)`. -/
def subnetworkGenerator (S : ℕ) (μ_i μ_0 : ℕ → ℝ) : Matrix (Fin (S + 1)) (Fin (S + 1)) ℝ :=
  ProbabilityTheory.jumpRateMatrix fun x y : Fin (S + 1) ↦
    if x.1 = y.1 + 1 then μ_i x.1 else if y.1 = x.1 + 1 then μ_0 (S - x.1) else 0
lemma subnetworkGenerator_def (S : ℕ) (μ_i μ_0 : ℕ → ℝ) : subnetworkGenerator S μ_i μ_0 =
    ProbabilityTheory.jumpRateMatrix fun x y : Fin (S + 1) ↦ if x.1 = y.1 + 1 then μ_i x.1
      else if y.1 = x.1 + 1 then μ_0 (S - x.1) else 0 := by unfold subnetworkGenerator; rfl
@[simp, grind =] lemma subnetworkGenerator_apply (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (x y : Fin (S + 1)) :
    subnetworkGenerator S μ_i μ_0 x y = ProbabilityTheory.jumpRateMatrix (fun a b : Fin (S + 1) ↦
      if a.1 = b.1 + 1 then μ_i a.1 else if b.1 = a.1 + 1 then μ_0 (S - a.1) else 0) x y :=
  congrFun (congrFun (subnetworkGenerator_def S μ_i μ_0) x) y

/-- `subnetworkGenerator` is a `Matrix.IsMarkovGenerator` for nonnegative rates. -/
theorem isMarkovGenerator_subnetworkGenerator {S : ℕ} {μ_i μ_0 : ℕ → ℝ}
    (hμi : ∀ k ∈ Finset.Icc 1 S, 0 ≤ μ_i k) (hμ0 : ∀ k ∈ Finset.Icc 1 S, 0 ≤ μ_0 k) :
    (subnetworkGenerator S μ_i μ_0).IsMarkovGenerator := by
  rw [subnetworkGenerator_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff,
    ProbabilityTheory.hasNonnegOffDiag_iff]
  intro x y _
  split_ifs with h1 h2
  · exact hμi x.1 (Finset.mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp x.2⟩)
  · exact hμ0 (S - x.1) (Finset.mem_Icc.mpr ⟨by have := Nat.lt_succ_iff.mp y.2; omega,
      Nat.sub_le S x.1⟩)
  · exact le_rfl

/-- `subnetworkProb` is stationary for `subnetworkGenerator`: `π ᵥ* Q = 0`. -/
theorem subnetworkProb_vecMul_generator {S : ℕ} {μ_i μ_0 : ℕ → ℝ}
    (hμi : ∀ k ∈ Finset.Icc 1 S, 0 < μ_i k) (hμ0 : ∀ k ∈ Finset.Icc 1 S, 0 < μ_0 k) :
    (fun n : Fin (S + 1) ↦ subnetworkProb S μ_i μ_0 n.1) ᵥ*
        subnetworkGenerator S μ_i μ_0 = 0 := by
  rw [subnetworkGenerator_def]
  refine vecMul_eq_zero_of_detailedBalance _ _ (ProbabilityTheory.sum_jumpRateMatrix_row _) ?_
  intro x y; by_cases hxy : x = y
  · subst hxy; rfl
  · have hx := Nat.lt_succ_iff.mp x.2; have hy := Nat.lt_succ_iff.mp y.2
    rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hxy,
      ProbabilityTheory.jumpRateMatrix_of_ne _ (Ne.symm hxy)]
    rcases eq_or_ne x.1 (y.1 + 1) with h1 | h1 <;> rcases eq_or_ne y.1 (x.1 + 1) with h2 | h2
    · omega
    · simp only [h1, show y.1 ≠ y.1 + 1 + 1 by omega, ↓reduceIte]
      exact subnetworkProb_detailed_balance hμi hμ0 (by omega)
    · simp only [h2, show x.1 ≠ x.1 + 1 + 1 by omega, ↓reduceIte]
      exact (subnetworkProb_detailed_balance hμi hμ0 (by omega)).symm
    · simp only [h1, ↓reduceIte, h2, mul_zero]

/-- State-dependent arrival rate `\lambda_i(n)` at capital good `i` (`\eqref{arrivalrate}`). -/
def marieNodeArrivalRate (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (n : ℕ) : ℝ :=
  μ_i (n + 1) * (subnetworkProb S μ_i μ_0 (n + 1) / subnetworkProb S μ_i μ_0 n)
lemma marieNodeArrivalRate_def (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (n : ℕ) :
    marieNodeArrivalRate S μ_i μ_0 n = μ_i (n + 1) * (subnetworkProb S μ_i μ_0 (n + 1) /
      subnetworkProb S μ_i μ_0 n) := by unfold marieNodeArrivalRate; rfl
@[simp, grind =] lemma marieNodeArrivalRate_apply (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (n : ℕ) :
    marieNodeArrivalRate S μ_i μ_0 n = μ_i (n + 1) * (subnetworkProb S μ_i μ_0 (n + 1) /
      subnetworkProb S μ_i μ_0 n) := marieNodeArrivalRate_def S μ_i μ_0 n

/-- State-dependent arrival rate `\lambda_{0,i}(m)` at the repair shop (`\eqref{arrivalrate}`). -/
def marieShopArrivalRate (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (m : ℕ) : ℝ :=
  μ_0 (m + 1) * (subnetworkProb S μ_i μ_0 (S - m - 1) / subnetworkProb S μ_i μ_0 (S - m))
lemma marieShopArrivalRate_def (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (m : ℕ) :
    marieShopArrivalRate S μ_i μ_0 m = μ_0 (m + 1) * (subnetworkProb S μ_i μ_0 (S - m - 1) /
      subnetworkProb S μ_i μ_0 (S - m)) := by unfold marieShopArrivalRate; rfl
@[simp, grind =] lemma marieShopArrivalRate_apply (S : ℕ) (μ_i μ_0 : ℕ → ℝ) (m : ℕ) :
    marieShopArrivalRate S μ_i μ_0 m = μ_0 (m + 1) * (subnetworkProb S μ_i μ_0 (S - m - 1) /
      subnetworkProb S μ_i μ_0 (S - m)) := marieShopArrivalRate_def S μ_i μ_0 m

/-- Simplification `\lambda_i(n) = \mu_0(S - n)` for `n < S` (`\eqref{arrivalrate}`). -/
theorem marieNodeArrivalRate_eq_shopService {S : ℕ} {μ_i μ_0 : ℕ → ℝ}
    (hμi : ∀ k ∈ Finset.Icc 1 S, 0 < μ_i k) (hμ0 : ∀ k ∈ Finset.Icc 1 S, 0 < μ_0 k)
    {n : ℕ} (hn : n < S) : marieNodeArrivalRate S μ_i μ_0 n = μ_0 (S - n) := by
  rw [marieNodeArrivalRate_apply, ← mul_div_assoc, mul_comm (μ_i (n + 1)),
    subnetworkProb_detailed_balance hμi hμ0 hn,
    mul_div_cancel_left₀ _ (subnetworkProb_pos hμi hμ0 hn.le).ne']

/-- Simplification `\lambda_{0,i}(m) = \mu_i(S - m)` for `m < S` (`\eqref{arrivalrate}`). -/
theorem marieShopArrivalRate_eq_nodeService {S : ℕ} {μ_i μ_0 : ℕ → ℝ}
    (hμi : ∀ k ∈ Finset.Icc 1 S, 0 < μ_i k) (hμ0 : ∀ k ∈ Finset.Icc 1 S, 0 < μ_0 k)
    {m : ℕ} (hm : m < S) : marieShopArrivalRate S μ_i μ_0 m = μ_i (S - m) := by
  have hdb := subnetworkProb_detailed_balance hμi hμ0 (show S - m - 1 < S by omega)
  rw [show S - m - 1 + 1 = S - m by omega, show S - (S - m - 1) = m + 1 by omega] at hdb
  rw [marieShopArrivalRate_apply, ← mul_div_assoc, mul_comm (μ_0 (m + 1)), ← hdb,
    mul_div_cancel_left₀ _ (subnetworkProb_pos hμi hμ0 (Nat.sub_le S m)).ne']

/-! ### 2. Isolated Capital-Good Conditional Throughput Update -/

private lemma mnG1MeanResidual_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) (hint : Integrable id ν) {lam : ℕ → ℝ} {m : ℕ}
    (hpos : ∀ k ∈ Finset.Icc 1 m, 0 < lam k) : 0 < mnG1MeanResidual ν lam m := by
  let ρ := mnG1ResidualMeasure ν lam m
  have _ := isProbabilityMeasure_mnG1ResidualMeasure hsupp m hpos
  have hsupp_ρ := mnG1ResidualMeasure_Iic_zero ν hsupp lam m
  rw [mnG1MeanResidual_apply, show (fun x : ℝ ↦ x) = id from rfl,
    integral_pos_iff_support_of_nonneg_ae
      (by rw [Filter.EventuallyLE, ae_iff]
          exact measure_mono_null (fun x hx ↦ (not_le.mp hx).le) hsupp_ρ)
      (integrable_id_mnG1ResidualMeasure hsupp hint m hpos)]
  have hIoi : ρ (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top ρ _),
      hsupp_ρ, measure_univ, tsub_zero]
  exact zero_lt_one.trans_le (hIoi ▸ measure_mono fun x hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))

private lemma mnG1StationaryProb_pos_of_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) (hint : Integrable id ν) {lam : ℕ → ℝ} {S n : ℕ}
    (hpos : ∀ j ∈ Finset.range S, 0 < lam j) (hn : n ≤ S) :
    0 < mnG1StationaryProb ν lam S n := by
  rcases lt_or_eq_of_le hn with hnS | rfl
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact mnG1StationaryProb_zero_pos hsupp hpos
    · rw [mnG1StationaryProb_of_pos_lt ν lam (Nat.pos_of_ne_zero hn0) hnS]
      exact mul_pos (div_pos (mul_pos (hpos 0 (Finset.mem_range.mpr (by omega)))
        (mnG1StationaryProb_zero_pos hsupp hpos)) (hpos n (Finset.mem_range.mpr hnS)))
        (mnG1LevelProd_pos hsupp fun j hj ↦ hpos j (Finset.mem_range.mpr
          ((Finset.mem_Icc.mp hj).2.trans_lt hnS)))
  · rcases lt_trichotomy n 1 with hS0 | rfl | hS2
    · obtain rfl : n = 0 := by omega
      rw [mnG1StationaryProb_zero_cap]; simp
    · rw [mnG1StationaryProb_top_of_pos ν lam zero_lt_one]
      simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
        sub_zero, mnG1StationaryProb_zero_of_pos ν lam zero_lt_one, mnG1BusyServices_zero,
        mul_one]
      have hEX : 0 < ∫ x, x ∂ν := by
        simpa [mnG1MeanResidual_zero] using
          mnG1MeanResidual_pos hsupp hint (lam := lam) (m := 0) (by simp)
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀
        (lt_add_of_pos_right 1 (mul_pos (hpos 0 (Finset.mem_range.mpr zero_lt_one)) hEX)))
    · have hp0_pos := mnG1StationaryProb_zero_pos hsupp hpos
      have hab := mnG1StationaryProb_zero_eq_aboueeMehrizi hsupp hint hS2 hpos
      have hlS1 : lam (n - 1) ≠ 0 := (hpos (n - 1) (Finset.mem_range.mpr (by omega))).ne'
      have hsum_eq : ∑ j ∈ Finset.Icc 1 (n - 1),
            (lam 0 * mnG1StationaryProb ν lam n 0 / lam j) * mnG1LevelProd ν lam j =
          mnG1StationaryProb ν lam n 0 * ((lam 0 / lam (n - 1)) * mnG1LevelProd ν lam (n - 1) +
            ∑ j ∈ Finset.Icc 1 (n - 2), (lam 0 / lam j) * mnG1LevelProd ν lam j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
          mul_add, Finset.mul_sum]
        congr 1; · ring
        exact Finset.sum_congr (by ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega)
          fun _ _ ↦ by ring
      have htop : mnG1StationaryProb ν lam n n = mnG1StationaryProb ν lam n 0 *
          (lam 0 * mnG1MeanResidual ν lam (n - 1) * mnG1LevelProd ν lam (n - 1)) := by
        rw [mnG1StationaryProb_top_of_pos ν lam (by omega), hsum_eq]
        have hfac : ∀ a b c : ℝ, a ≠ 0 → 1 - a - a * (b + c) = a * (a⁻¹ - 1 - c - b) :=
          fun a b c ha ↦ by rw [mul_sub, mul_sub, mul_sub, mul_inv_cancel₀ ha]; ring
        rw [hfac _ _ _ hp0_pos.ne']; congr 1; rw [hab, inv_inv]; field_simp [hlS1]; ring
      have hpos_icc : ∀ k ∈ Finset.Icc 1 (n - 1), 0 < lam k :=
        fun k hk ↦ hpos k (Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      rw [htop]
      exact mul_pos hp0_pos (mul_pos (mul_pos (hpos 0 (Finset.mem_range.mpr (by omega)))
        (mnG1MeanResidual_pos hsupp hint hpos_icc)) (mnG1LevelProd_pos hsupp hpos_icc))

/-- Conditional throughput `\upsilon_i(n) = \lambda_i(n - 1) P_i(n - 1) / P_i(n)`
(`\eqref{service-rate-i}`) under `ageTruncatedLaw μX τ`. -/
def isolatedNodeThroughput (μX : Measure ℝ) (τ : ℝ) (lam_i : ℕ → ℝ) (S n : ℕ) : ℝ :=
  lam_i (n - 1) * (mnG1StationaryProb (ageTruncatedLaw μX τ) lam_i S (n - 1) /
    mnG1StationaryProb (ageTruncatedLaw μX τ) lam_i S n)
lemma isolatedNodeThroughput_def (μX : Measure ℝ) (τ : ℝ) (lam_i : ℕ → ℝ) (S n : ℕ) :
    isolatedNodeThroughput μX τ lam_i S n = lam_i (n - 1) *
      (mnG1StationaryProb (ageTruncatedLaw μX τ) lam_i S (n - 1) /
        mnG1StationaryProb (ageTruncatedLaw μX τ) lam_i S n) := by
  unfold isolatedNodeThroughput; rfl
@[simp, grind =] lemma isolatedNodeThroughput_apply (μX : Measure ℝ) (τ : ℝ) (lam_i : ℕ → ℝ)
    (S n : ℕ) : isolatedNodeThroughput μX τ lam_i S n = lam_i (n - 1) *
      (mnG1StationaryProb (ageTruncatedLaw μX τ) lam_i S (n - 1) /
        mnG1StationaryProb (ageTruncatedLaw μX τ) lam_i S n) :=
  isolatedNodeThroughput_def μX τ lam_i S n

/-- Strict positivity of `isolatedNodeThroughput` for `1 ≤ n ≤ S`. -/
theorem isolatedNodeThroughput_pos {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ : ℝ} (hτ : 0 < τ) {lam_i : ℕ → ℝ} {S n : ℕ}
    (hpos : ∀ k ∈ Finset.range S, 0 < lam_i k) (hn1 : 1 ≤ n) (hnS : n ≤ S) :
    0 < isolatedNodeThroughput μX τ lam_i S n := by
  have hsupp_age := ageTruncatedLaw_Iic_zero hsupp hτ
  have hint_age := integrable_id_ageTruncatedLaw hsupp hτ.le
  rw [isolatedNodeThroughput_apply]
  exact mul_pos (hpos (n - 1) (Finset.mem_range.mpr (by omega))) (div_pos
    (mnG1StationaryProb_pos_of_le hsupp_age hint_age hpos (by omega))
    (mnG1StationaryProb_pos_of_le hsupp_age hint_age hpos hnS))

/-- Flow conservation `\sum_{n=1}^S \upsilon_i(n) P_i(n) = \mu (1 - P_i(0))`. -/
theorem sum_isolatedNodeThroughput_mul_prob {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ : ℝ} (hτ : 0 < τ) {lam_i : ℕ → ℝ} {S : ℕ}
    (hpos : ∀ k ∈ Finset.range S, 0 < lam_i k) :
    ∑ n ∈ Finset.Icc 1 S, isolatedNodeThroughput μX τ lam_i S n *
        mnG1StationaryProb (ageTruncatedLaw μX τ) lam_i S n =
      installationRate μX τ * (1 - mnG1StationaryProb (ageTruncatedLaw μX τ) lam_i S 0) := by
  have hsupp_age := ageTruncatedLaw_Iic_zero hsupp hτ
  have hint_age := integrable_id_ageTruncatedLaw hsupp hτ.le
  have hterm : ∑ n ∈ Finset.Icc 1 S, isolatedNodeThroughput μX τ lam_i S n *
        mnG1StationaryProb (ageTruncatedLaw μX τ) lam_i S n =
      ∑ j ∈ Finset.range S, lam_i j * mnG1StationaryProb (ageTruncatedLaw μX τ) lam_i S j := by
    refine Finset.sum_bij' (fun n _ ↦ n - 1) (fun j _ ↦ j + 1)
      (fun _ hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
      (fun _ hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun _ hn ↦ by have := Finset.mem_Icc.mp hn; omega) (fun _ _ ↦ by omega) fun n hn ↦ ?_
    rw [isolatedNodeThroughput_apply, mul_assoc, div_mul_cancel₀ _
      (mnG1StationaryProb_pos_of_le hsupp_age hint_age hpos (Finset.mem_Icc.mp hn).2).ne']
  have htp := sum_mul_mnG1StationaryProb_eq_throughput hsupp_age hpos
  have hmean_pos : 0 < meanInstallationTime μX τ := (meanInstallationTime_pos hsupp hτ).1
  rw [meanInstallationTime_apply] at hmean_pos
  rw [hterm, installationRate_apply, meanInstallationTime_apply, ← htp, ← mul_assoc,
    inv_mul_cancel₀ hmean_pos.ne', one_mul]

/-! ### 3. Multi-Class FCFS `K`-Server Repair Shop BCMP Network (`\label{eq25}`–`\label{eq27}`) -/

/-- Bounded multi-class state space `\prod_{i=1}^J \{0, \dots, S_i\}` at the repair shop. -/
abbrev FcfsShopState (J : ℕ) (S : Fin J → ℕ) := (i : Fin J) → Fin (S i + 1)

/-- BCMP product-form weight (`\eqref{eq25}`) of state `n : FcfsShopState J S`. -/
def fcfsShopWeight (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (lam0 : Fin J → ℕ → ℝ) (μr : ℝ)
    (n : FcfsShopState J S) : ℝ :=
  (if ∑ i : Fin J, (n i).1 ≤ K then (1 / μr) ^ (∑ i : Fin J, (n i).1 : ℕ)
   else ((∑ i : Fin J, (n i).1).factorial : ℝ) * (1 / μr) ^ (∑ i : Fin J, (n i).1 : ℕ) /
     ((K.factorial : ℝ) * (K : ℝ) ^ ((∑ i : Fin J, (n i).1 - K : ℕ)))) *
    ∏ i : Fin J, (∏ k ∈ Finset.range (n i).1, lam0 i k) / ((n i).1.factorial : ℝ)
lemma fcfsShopWeight_def (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (lam0 : Fin J → ℕ → ℝ) (μr : ℝ)
    (n : FcfsShopState J S) : fcfsShopWeight J S K lam0 μr n =
      (if ∑ i : Fin J, (n i).1 ≤ K then (1 / μr) ^ (∑ i : Fin J, (n i).1 : ℕ)
       else ((∑ i : Fin J, (n i).1).factorial : ℝ) * (1 / μr) ^ (∑ i : Fin J, (n i).1 : ℕ) /
         ((K.factorial : ℝ) * (K : ℝ) ^ ((∑ i : Fin J, (n i).1 - K : ℕ)))) *
        ∏ i : Fin J, (∏ k ∈ Finset.range (n i).1, lam0 i k) / ((n i).1.factorial : ℝ) := by
  unfold fcfsShopWeight; rfl
@[simp, grind =] lemma fcfsShopWeight_apply (J : ℕ) (S : Fin J → ℕ) (K : ℕ)
    (lam0 : Fin J → ℕ → ℝ) (μr : ℝ) (n : FcfsShopState J S) : fcfsShopWeight J S K lam0 μr n =
      (if ∑ i : Fin J, (n i).1 ≤ K then (1 / μr) ^ (∑ i : Fin J, (n i).1 : ℕ)
       else ((∑ i : Fin J, (n i).1).factorial : ℝ) * (1 / μr) ^ (∑ i : Fin J, (n i).1 : ℕ) /
         ((K.factorial : ℝ) * (K : ℝ) ^ ((∑ i : Fin J, (n i).1 - K : ℕ)))) *
        ∏ i : Fin J, (∏ k ∈ Finset.range (n i).1, lam0 i k) / ((n i).1.factorial : ℝ) :=
  fcfsShopWeight_def J S K lam0 μr n

private lemma fcfsShopWeight_zero (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (lam0 : Fin J → ℕ → ℝ)
    (μr : ℝ) : fcfsShopWeight J S K lam0 μr 0 = 1 := by simp [fcfsShopWeight_apply]

private lemma fcfsShopWeight_nonneg {J : ℕ} {S : Fin J → ℕ} {K : ℕ} {lam0 : Fin J → ℕ → ℝ}
    {μr : ℝ} (hlam : ∀ i : Fin J, ∀ k < S i, 0 ≤ lam0 i k) (hμr : 0 ≤ μr)
    (n : FcfsShopState J S) : 0 ≤ fcfsShopWeight J S K lam0 μr n := by
  rw [fcfsShopWeight_apply]
  refine mul_nonneg (by split_ifs <;> positivity) (Finset.prod_nonneg fun i _ ↦ div_nonneg
    (Finset.prod_nonneg fun k hk ↦ hlam i k ((Finset.mem_range.mp hk).trans_le
      (Nat.lt_succ_iff.mp (n i).2))) (Nat.cast_nonneg _))

private lemma fcfsShopWeight_pos {J : ℕ} {S : Fin J → ℕ} {K : ℕ} {lam0 : Fin J → ℕ → ℝ}
    {μr : ℝ} (hK : 0 < K) (hlam : ∀ i : Fin J, ∀ k < S i, 0 < lam0 i k) (hμr : 0 < μr)
    (n : FcfsShopState J S) : 0 < fcfsShopWeight J S K lam0 μr n := by
  rw [fcfsShopWeight_apply]
  refine mul_pos ?_ (Finset.prod_pos fun i _ ↦ div_pos (Finset.prod_pos fun k hk ↦
    hlam i k ((Finset.mem_range.mp hk).trans_le (Nat.lt_succ_iff.mp (n i).2)))
    (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  split_ifs
  · exact pow_pos (one_div_pos.mpr hμr) _
  · have : (0 : ℝ) < K := Nat.cast_pos.mpr hK; positivity

private lemma sum_fcfsShopWeight_pos {J : ℕ} {S : Fin J → ℕ} (K : ℕ) {lam0 : Fin J → ℕ → ℝ}
    {μr : ℝ} (hlam : ∀ i : Fin J, ∀ k < S i, 0 ≤ lam0 i k) (hμr : 0 ≤ μr) :
    0 < ∑ n : FcfsShopState J S, fcfsShopWeight J S K lam0 μr n := by
  have hle := Finset.single_le_sum (fun n _ ↦ fcfsShopWeight_nonneg (K := K) hlam hμr n)
    (Finset.mem_univ (0 : FcfsShopState J S))
  linarith [fcfsShopWeight_zero J S K lam0 μr]

/-- Class-`i` instantaneous departure rate `(n_i / N) * min(N, K) * μr` from the symmetric
`K`-server FCFS repair shop at state `n : FcfsShopState J S`. -/
def fcfsShopDepartureRate (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (μr : ℝ)
    (n : FcfsShopState J S) (i : Fin J) : ℝ :=
  if ∑ j : Fin J, (n j).1 = 0 then 0
  else ((n i).1 : ℝ) / ((∑ j : Fin J, (n j).1 : ℕ) : ℝ) *
    ((min (∑ j : Fin J, (n j).1) K : ℕ) : ℝ) * μr
lemma fcfsShopDepartureRate_def (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (μr : ℝ)
    (n : FcfsShopState J S) (i : Fin J) : fcfsShopDepartureRate J S K μr n i =
      if ∑ j : Fin J, (n j).1 = 0 then 0
      else ((n i).1 : ℝ) / ((∑ j : Fin J, (n j).1 : ℕ) : ℝ) *
        ((min (∑ j : Fin J, (n j).1) K : ℕ) : ℝ) * μr := by unfold fcfsShopDepartureRate; rfl
@[simp, grind =] lemma fcfsShopDepartureRate_apply (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (μr : ℝ)
    (n : FcfsShopState J S) (i : Fin J) : fcfsShopDepartureRate J S K μr n i =
      if ∑ j : Fin J, (n j).1 = 0 then 0
      else ((n i).1 : ℝ) / ((∑ j : Fin J, (n j).1 : ℕ) : ℝ) *
        ((min (∑ j : Fin J, (n j).1) K : ℕ) : ℝ) * μr :=
  fcfsShopDepartureRate_def J S K μr n i

private lemma fcfsShopWeight_detailed_balance {J : ℕ} {S : Fin J → ℕ} {K : ℕ}
    {lam0 : Fin J → ℕ → ℝ} {μr : ℝ} (hK : 0 < K) (hμr : μr ≠ 0)
    {x y : FcfsShopState J S} {i : Fin J}
    (hyi : (y i).1 = (x i).1 + 1) (hyj : ∀ j, j ≠ i → y j = x j) :
    fcfsShopWeight J S K lam0 μr x * lam0 i (x i).1 =
      fcfsShopWeight J S K lam0 μr y * fcfsShopDepartureRate J S K μr y i := by
  set N : ℕ := ∑ j : Fin J, (x j).1
  have hNx : ∑ j : Fin J, (x j).1 = N := rfl
  have hNy : ∑ j : Fin J, (y j).1 = N + 1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (y j).1) (Finset.mem_univ i),
      Finset.sum_congr rfl fun j hj ↦ congrArg Fin.val (hyj j (Finset.ne_of_mem_erase hj)),
      hyi, add_assoc, add_comm 1, ← add_assoc,
      Finset.add_sum_erase Finset.univ (fun j ↦ (x j).1) (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, (∏ k ∈ Finset.range (y j).1, lam0 j k) /
        ((y j).1.factorial : ℝ) = ∏ j ∈ Finset.univ.erase i,
      (∏ k ∈ Finset.range (x j).1, lam0 j k) / ((x j).1.factorial : ℝ) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [hyj j (Finset.ne_of_mem_erase hj)]
  have hxi1 : ((x i).1 : ℝ) + 1 ≠ 0 := by positivity
  have hprod : (∏ j : Fin J, (∏ k ∈ Finset.range (y j).1, lam0 j k) /
        ((y j).1.factorial : ℝ)) = (∏ j : Fin J, (∏ k ∈ Finset.range (x j).1, lam0 j k) /
      ((x j).1.factorial : ℝ)) * (lam0 i (x i).1 / (((x i).1 : ℝ) + 1)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (∏ k ∈ Finset.range (x j).1, lam0 j k) / ((x j).1.factorial : ℝ))
        (Finset.mem_univ i), hrest, hyi, Finset.prod_range_succ, Nat.factorial_succ]; push_cast
    have hfac : ((x i).1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac, hxi1]
  have hdep : fcfsShopDepartureRate J S K μr y i =
      (((x i).1 : ℝ) + 1) / ((N : ℝ) + 1) * ((min (N + 1) K : ℕ) : ℝ) * μr := by
    rw [fcfsShopDepartureRate_apply, hNy, ite_eq_right_iff.mpr fun h ↦ by omega, hyi]
    push_cast; rfl
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hKf : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [fcfsShopWeight_apply, fcfsShopWeight_apply, hNy, hNx, hprod, hdep]
  rcases lt_trichotomy N K with hNK | hNK | hKN
  · have hNK1 : N + 1 ≤ K := hNK
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hNK.le h,
      ite_eq_left_iff.mpr fun h ↦ absurd hNK1 h, min_eq_left hNK1, pow_succ]
    push_cast; field_simp [hμr, hxi1, hN1]
  · rw [hNK, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      ite_eq_right_iff.mpr fun h ↦ by omega, min_eq_right (Nat.le_succ K),
      Nat.add_sub_cancel_left, pow_one, pow_succ, Nat.factorial_succ]
    push_cast; field_simp [hμr, hxi1, hN1, hKf, hK_ne]
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      min_eq_right (by omega : K ≤ N + 1), show N + 1 - K = (N - K) + 1 by omega,
      pow_succ, pow_succ, Nat.factorial_succ]
    push_cast; field_simp [hμr, hxi1, hN1, hKf, hK_ne]

/-- Joint steady-state probability `P_0(n_1, ..., n_J)` (`\eqref{eq25}`). -/
def fcfsShopProb (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (lam0 : Fin J → ℕ → ℝ) (μr : ℝ)
    (n : FcfsShopState J S) : ℝ :=
  fcfsShopWeight J S K lam0 μr n / ∑ m : FcfsShopState J S, fcfsShopWeight J S K lam0 μr m
lemma fcfsShopProb_def (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (lam0 : Fin J → ℕ → ℝ) (μr : ℝ)
    (n : FcfsShopState J S) : fcfsShopProb J S K lam0 μr n = fcfsShopWeight J S K lam0 μr n /
      ∑ m : FcfsShopState J S, fcfsShopWeight J S K lam0 μr m := by unfold fcfsShopProb; rfl
@[simp, grind =] lemma fcfsShopProb_apply (J : ℕ) (S : Fin J → ℕ) (K : ℕ)
    (lam0 : Fin J → ℕ → ℝ) (μr : ℝ) (n : FcfsShopState J S) : fcfsShopProb J S K lam0 μr n =
      fcfsShopWeight J S K lam0 μr n / ∑ m : FcfsShopState J S, fcfsShopWeight J S K lam0 μr m :=
  fcfsShopProb_def J S K lam0 μr n

/-- Nonnegativity of `fcfsShopProb`. -/
theorem fcfsShopProb_nonneg {J : ℕ} {S : Fin J → ℕ} (K : ℕ) {lam0 : Fin J → ℕ → ℝ} {μr : ℝ}
    (hlam : ∀ i : Fin J, ∀ k < S i, 0 ≤ lam0 i k) (hμr : 0 ≤ μr) (n : FcfsShopState J S) :
    0 ≤ fcfsShopProb J S K lam0 μr n :=
  fcfsShopProb_apply J S K lam0 μr n ▸ div_nonneg (fcfsShopWeight_nonneg hlam hμr n)
    (sum_fcfsShopWeight_pos K hlam hμr).le

/-- Strict positivity of `fcfsShopProb` for positive rates and `K > 0`. -/
theorem fcfsShopProb_pos {J : ℕ} {S : Fin J → ℕ} {K : ℕ} {lam0 : Fin J → ℕ → ℝ} {μr : ℝ}
    (hK : 0 < K) (hlam : ∀ i : Fin J, ∀ k < S i, 0 < lam0 i k) (hμr : 0 < μr)
    (n : FcfsShopState J S) : 0 < fcfsShopProb J S K lam0 μr n :=
  fcfsShopProb_apply J S K lam0 μr n ▸ div_pos (fcfsShopWeight_pos hK hlam hμr n)
    (sum_fcfsShopWeight_pos K (fun i k hk ↦ (hlam i k hk).le) hμr.le)

/-- Normalization of `fcfsShopProb` over `FcfsShopState J S`. -/
theorem sum_fcfsShopProb {J : ℕ} {S : Fin J → ℕ} (K : ℕ) {lam0 : Fin J → ℕ → ℝ} {μr : ℝ}
    (hlam : ∀ i : Fin J, ∀ k < S i, 0 ≤ lam0 i k) (hμr : 0 ≤ μr) :
    ∑ n : FcfsShopState J S, fcfsShopProb J S K lam0 μr n = 1 := by
  simp_rw [fcfsShopProb_apply, ← Finset.sum_div]
  exact div_self (sum_fcfsShopWeight_pos K hlam hμr).ne'

/-- Detailed balance for `fcfsShopProb` across `x ↦ y = x + e_i`. -/
theorem fcfsShopProb_detailed_balance {J : ℕ} {S : Fin J → ℕ} {K : ℕ} {lam0 : Fin J → ℕ → ℝ}
    {μr : ℝ} (hK : 0 < K) (hμr : μr ≠ 0) {x y : FcfsShopState J S} {i : Fin J}
    (hyi : (y i).1 = (x i).1 + 1) (hyj : ∀ j, j ≠ i → y j = x j) :
    fcfsShopProb J S K lam0 μr x * lam0 i (x i).1 =
      fcfsShopProb J S K lam0 μr y * fcfsShopDepartureRate J S K μr y i := by
  rw [fcfsShopProb_apply, fcfsShopProb_apply, div_mul_eq_mul_div, div_mul_eq_mul_div,
    fcfsShopWeight_detailed_balance hK hμr hyi hyj]

/-- Continuous-time Markov generator of the multi-class FCFS `K`-server repair shop. -/
def fcfsShopGenerator (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (lam0 : Fin J → ℕ → ℝ) (μr : ℝ) :
    Matrix (FcfsShopState J S) (FcfsShopState J S) ℝ :=
  ProbabilityTheory.jumpRateMatrix fun x y : FcfsShopState J S ↦ ∑ i : Fin J,
    ((if (y i).1 = (x i).1 + 1 ∧ ∀ j, j ≠ i → y j = x j then lam0 i (x i).1 else 0) +
     (if (x i).1 = (y i).1 + 1 ∧ ∀ j, j ≠ i → x j = y j then
        fcfsShopDepartureRate J S K μr x i else 0))
lemma fcfsShopGenerator_def (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (lam0 : Fin J → ℕ → ℝ) (μr : ℝ) :
    fcfsShopGenerator J S K lam0 μr = ProbabilityTheory.jumpRateMatrix
      (fun x y : FcfsShopState J S ↦ ∑ i : Fin J,
        ((if (y i).1 = (x i).1 + 1 ∧ ∀ j, j ≠ i → y j = x j then lam0 i (x i).1 else 0) +
         (if (x i).1 = (y i).1 + 1 ∧ ∀ j, j ≠ i → x j = y j then
            fcfsShopDepartureRate J S K μr x i else 0))) := by unfold fcfsShopGenerator; rfl
@[simp, grind =] lemma fcfsShopGenerator_apply (J : ℕ) (S : Fin J → ℕ) (K : ℕ)
    (lam0 : Fin J → ℕ → ℝ) (μr : ℝ) (x y : FcfsShopState J S) :
    fcfsShopGenerator J S K lam0 μr x y = ProbabilityTheory.jumpRateMatrix
      (fun a b : FcfsShopState J S ↦ ∑ i : Fin J,
        ((if (b i).1 = (a i).1 + 1 ∧ ∀ j, j ≠ i → b j = a j then lam0 i (a i).1 else 0) +
         (if (a i).1 = (b i).1 + 1 ∧ ∀ j, j ≠ i → a j = b j then
            fcfsShopDepartureRate J S K μr a i else 0))) x y :=
  congrFun (congrFun (fcfsShopGenerator_def J S K lam0 μr) x) y

/-- `fcfsShopGenerator` is a `Matrix.IsMarkovGenerator` for nonnegative rates. -/
theorem isMarkovGenerator_fcfsShopGenerator {J : ℕ} {S : Fin J → ℕ} (K : ℕ)
    {lam0 : Fin J → ℕ → ℝ} {μr : ℝ} (hlam : ∀ i : Fin J, ∀ k < S i, 0 ≤ lam0 i k)
    (hμr : 0 ≤ μr) : (fcfsShopGenerator J S K lam0 μr).IsMarkovGenerator := by
  rw [fcfsShopGenerator_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff,
    ProbabilityTheory.hasNonnegOffDiag_iff]
  intro x y _
  refine Finset.sum_nonneg fun i _ ↦ add_nonneg
    (by split_ifs with h <;> [exact hlam i (x i).1 (by have := (y i).2; omega); exact le_rfl])
    (by split_ifs <;> [rw [fcfsShopDepartureRate_apply]; exact le_rfl]; split_ifs <;> positivity)

/-- Exact CTMC global balance for the multi-class FCFS `K`-server repair shop:
`fcfsShopProb ᵥ* fcfsShopGenerator = 0`. -/
theorem fcfsShopProb_vecMul_generator {J : ℕ} {S : Fin J → ℕ} {K : ℕ} {lam0 : Fin J → ℕ → ℝ}
    {μr : ℝ} (hK : 0 < K) (hμr : 0 < μr) :
    fcfsShopProb J S K lam0 μr ᵥ* fcfsShopGenerator J S K lam0 μr = 0 := by
  rw [fcfsShopGenerator_def]
  refine vecMul_eq_zero_of_detailedBalance _ _ (ProbabilityTheory.sum_jumpRateMatrix_row _) ?_
  intro x y; by_cases hxy : x = y
  · subst hxy; rfl
  · rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hxy,
      ProbabilityTheory.jumpRateMatrix_of_ne _ (Ne.symm hxy), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, mul_add, add_comm (fcfsShopProb J S K lam0 μr y * _)]
    congr 1
    · split_ifs with h <;> [exact fcfsShopProb_detailed_balance hK hμr.ne' h.1 h.2; ring]
    · split_ifs with h <;> [exact (fcfsShopProb_detailed_balance hK hμr.ne' h.1 h.2).symm; ring]

/-- Marginal stationary probability `P_0(n_i)` (`\eqref{eq26}`). -/
def fcfsShopMarginal (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (lam0 : Fin J → ℕ → ℝ) (μr : ℝ)
    (i : Fin J) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.univ.filter (fun n : FcfsShopState J S ↦ (n i).1 = k),
    fcfsShopProb J S K lam0 μr n
lemma fcfsShopMarginal_def (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (lam0 : Fin J → ℕ → ℝ) (μr : ℝ)
    (i : Fin J) (k : ℕ) : fcfsShopMarginal J S K lam0 μr i k =
      ∑ n ∈ Finset.univ.filter (fun n : FcfsShopState J S ↦ (n i).1 = k),
        fcfsShopProb J S K lam0 μr n := by unfold fcfsShopMarginal; rfl
@[simp, grind =] lemma fcfsShopMarginal_apply (J : ℕ) (S : Fin J → ℕ) (K : ℕ)
    (lam0 : Fin J → ℕ → ℝ) (μr : ℝ) (i : Fin J) (k : ℕ) : fcfsShopMarginal J S K lam0 μr i k =
      ∑ n ∈ Finset.univ.filter (fun n : FcfsShopState J S ↦ (n i).1 = k),
        fcfsShopProb J S K lam0 μr n := fcfsShopMarginal_def J S K lam0 μr i k

/-- Nonnegativity of `fcfsShopMarginal`. -/
theorem fcfsShopMarginal_nonneg {J : ℕ} {S : Fin J → ℕ} (K : ℕ) {lam0 : Fin J → ℕ → ℝ} {μr : ℝ}
    (hlam : ∀ j : Fin J, ∀ m < S j, 0 ≤ lam0 j m) (hμr : 0 ≤ μr) (i : Fin J) (k : ℕ) :
    0 ≤ fcfsShopMarginal J S K lam0 μr i k := by
  rw [fcfsShopMarginal_apply]; exact Finset.sum_nonneg fun n _ ↦ fcfsShopProb_nonneg K hlam hμr n

/-- Strict positivity of `fcfsShopMarginal J S K lam0 μr i k` for `k ≤ S i`. -/
theorem fcfsShopMarginal_pos {J : ℕ} {S : Fin J → ℕ} {K : ℕ} {lam0 : Fin J → ℕ → ℝ} {μr : ℝ}
    (hK : 0 < K) (hlam : ∀ j : Fin J, ∀ m < S j, 0 < lam0 j m) (hμr : 0 < μr)
    (i : Fin J) {k : ℕ} (hk : k ≤ S i) : 0 < fcfsShopMarginal J S K lam0 μr i k := by
  let w : FcfsShopState J S := Function.update (0 : FcfsShopState J S) i ⟨k, Nat.lt_succ_of_le hk⟩
  rw [fcfsShopMarginal_apply]
  exact (fcfsShopProb_pos hK hlam hμr w).trans_le (Finset.single_le_sum (fun n _ ↦
    fcfsShopProb_nonneg K (fun j m hm ↦ (hlam j m hm).le) hμr.le n) (by simp [w]))

/-- The class-`i` marginal probabilities sum to `1` over `Fin (S i + 1)`. -/
theorem sum_fcfsShopMarginal {J : ℕ} {S : Fin J → ℕ} (K : ℕ) {lam0 : Fin J → ℕ → ℝ} {μr : ℝ}
    (hlam : ∀ j : Fin J, ∀ m < S j, 0 ≤ lam0 j m) (hμr : 0 ≤ μr) (i : Fin J) :
    ∑ k : Fin (S i + 1), fcfsShopMarginal J S K lam0 μr i k.1 = 1 := by
  rw [← sum_fcfsShopProb K hlam hμr,
    ← Finset.sum_fiberwise Finset.univ (fun n : FcfsShopState J S ↦ n i)
      (fcfsShopProb J S K lam0 μr)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fcfsShopMarginal_apply]; exact Finset.sum_congr (by ext n; simp [Fin.ext_iff]) fun _ _ ↦ rfl

/-- Conditional class-`i` throughput `\upsilon_{0,i}(k)` at the repair shop (`\eqref{eq27}`). -/
def marieShopThroughput (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (lam0 : Fin J → ℕ → ℝ) (μr : ℝ)
    (i : Fin J) (k : ℕ) : ℝ :=
  lam0 i (k - 1) * (fcfsShopMarginal J S K lam0 μr i (k - 1) / fcfsShopMarginal J S K lam0 μr i k)
lemma marieShopThroughput_def (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (lam0 : Fin J → ℕ → ℝ) (μr : ℝ)
    (i : Fin J) (k : ℕ) : marieShopThroughput J S K lam0 μr i k = lam0 i (k - 1) *
      (fcfsShopMarginal J S K lam0 μr i (k - 1) /
        fcfsShopMarginal J S K lam0 μr i k) := by unfold marieShopThroughput; rfl
@[simp, grind =] lemma marieShopThroughput_apply (J : ℕ) (S : Fin J → ℕ) (K : ℕ)
    (lam0 : Fin J → ℕ → ℝ) (μr : ℝ) (i : Fin J) (k : ℕ) :
    marieShopThroughput J S K lam0 μr i k = lam0 i (k - 1) *
      (fcfsShopMarginal J S K lam0 μr i (k - 1) / fcfsShopMarginal J S K lam0 μr i k) :=
  marieShopThroughput_def J S K lam0 μr i k

/-- Strict positivity of `marieShopThroughput` for `1 ≤ k ≤ S i`. -/
theorem marieShopThroughput_pos {J : ℕ} {S : Fin J → ℕ} {K : ℕ} {lam0 : Fin J → ℕ → ℝ} {μr : ℝ}
    (hK : 0 < K) (hlam : ∀ j : Fin J, ∀ m < S j, 0 < lam0 j m) (hμr : 0 < μr)
    (i : Fin J) {k : ℕ} (hk1 : 1 ≤ k) (hkS : k ≤ S i) :
    0 < marieShopThroughput J S K lam0 μr i k := by
  rw [marieShopThroughput_apply]
  exact mul_pos (hlam i (k - 1) (by omega)) (div_pos
    (fcfsShopMarginal_pos hK hlam hμr i (by omega)) (fcfsShopMarginal_pos hK hlam hμr i hkS))

/-- Exact conditional expectation identity for `marieShopThroughput` (`\eqref{eq27}`). -/
theorem marieShopThroughput_mul_marginal_eq {J : ℕ} {S : Fin J → ℕ} {K : ℕ}
    {lam0 : Fin J → ℕ → ℝ} {μr : ℝ} (hK : 0 < K)
    (hlam : ∀ j : Fin J, ∀ m < S j, 0 < lam0 j m) (hμr : 0 < μr)
    (i : Fin J) {k : ℕ} (hk1 : 1 ≤ k) (hkS : k ≤ S i) :
    marieShopThroughput J S K lam0 μr i k * fcfsShopMarginal J S K lam0 μr i k =
      ∑ n ∈ Finset.univ.filter (fun n : FcfsShopState J S ↦ (n i).1 = k),
        fcfsShopProb J S K lam0 μr n * fcfsShopDepartureRate J S K μr n i := by
  rw [marieShopThroughput_apply, mul_assoc,
    div_mul_cancel₀ _ (fcfsShopMarginal_pos hK hlam hμr i hkS).ne',
    fcfsShopMarginal_apply, Finset.mul_sum]
  refine Finset.sum_bij' (fun m _ ↦ Function.update m i ⟨k, Nat.lt_succ_of_le hkS⟩)
    (fun n _ ↦ Function.update n i ⟨k - 1, by omega⟩) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp)
    (fun m hm ↦ by
      rw [Finset.mem_filter] at hm; ext j
      by_cases hj : j = i <;> [(subst hj; simp [hm.2]); simp [hj]])
    (fun n hn ↦ by
      rw [Finset.mem_filter] at hn; ext j
      by_cases hj : j = i <;> [(subst hj; simp [hn.2]); simp [hj]])
    fun m hm ↦ by
      rw [Finset.mem_filter] at hm; have hmi : (m i).1 = k - 1 := hm.2
      rw [← hmi, mul_comm (lam0 i (m i).1)]
      exact fcfsShopProb_detailed_balance hK hμr.ne' (by simp [hmi]; omega)
        fun j hj ↦ by simp [hj]

/-! ### 4. Marie–Baynat–Dallery Iterative Procedure -/

/-- Step 1 initialization of `Algorithm 3`. -/
def marieInitRates (J : ℕ) (μX : Fin J → Measure ℝ) (τ : Fin J → ℝ) (μr : ℝ) :
    (Fin J → ℕ → ℝ) × (Fin J → ℕ → ℝ) :=
  (fun _ (n : ℕ) ↦ (n : ℝ) * μr, fun i _ ↦ installationRate (μX i) (τ i))
lemma marieInitRates_def (J : ℕ) (μX : Fin J → Measure ℝ) (τ : Fin J → ℝ) (μr : ℝ) :
    marieInitRates J μX τ μr = (fun _ (n : ℕ) ↦ (n : ℝ) * μr,
      fun i _ ↦ installationRate (μX i) (τ i)) := by unfold marieInitRates; rfl
@[simp, grind =] lemma marieInitRates_apply (J : ℕ) (μX : Fin J → Measure ℝ) (τ : Fin J → ℝ)
    (μr : ℝ) : marieInitRates J μX τ μr = (fun _ (n : ℕ) ↦ (n : ℝ) * μr,
      fun i _ ↦ installationRate (μX i) (τ i)) := marieInitRates_def J μX τ μr

/-- `marieInitRates` assigns strictly positive service rates on `1, ..., S i` for every `i`. -/
theorem marieInitRates_pos {J : ℕ} (S : Fin J → ℕ) {μX : Fin J → Measure ℝ}
    (hprob : ∀ i, IsProbabilityMeasure (μX i)) (hsupp : ∀ i, μX i (Set.Iic 0) = 0)
    {τ : Fin J → ℝ} (hτ : ∀ i, 0 < τ i) {μr : ℝ} (hμr : 0 < μr) :
    (∀ i, ∀ k ∈ Finset.Icc 1 (S i), 0 < (marieInitRates J μX τ μr).1 i k) ∧
      (∀ i, ∀ k ∈ Finset.Icc 1 (S i), 0 < (marieInitRates J μX τ μr).2 i k) := by
  rw [marieInitRates_apply]
  refine ⟨fun i k hk ↦ mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1) hμr,
    fun i k _ ↦ ?_⟩
  have _ := hprob i; exact (meanInstallationTime_pos (hsupp i) (hτ i)).2

/-- One full Marie–Baynat–Dallery outer iteration step (`Algorithm 3`, Steps 2–3). -/
def marieIterationStep (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (μX : Fin J → Measure ℝ)
    (τ : Fin J → ℝ) (μr : ℝ) (rates : (Fin J → ℕ → ℝ) × (Fin J → ℕ → ℝ)) :
    (Fin J → ℕ → ℝ) × (Fin J → ℕ → ℝ) :=
  let lam_i : Fin J → ℕ → ℝ := fun i n ↦ marieNodeArrivalRate (S i) (rates.2 i) (rates.1 i) n
  let lam0 : Fin J → ℕ → ℝ := fun i m ↦ marieShopArrivalRate (S i) (rates.2 i) (rates.1 i) m
  (fun i n ↦ if 1 ≤ n ∧ n ≤ S i then marieShopThroughput J S K lam0 μr i n else 0,
   fun i n ↦ if 1 ≤ n ∧ n ≤ S i then isolatedNodeThroughput (μX i) (τ i) (lam_i i) (S i) n else 0)
lemma marieIterationStep_def (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (μX : Fin J → Measure ℝ)
    (τ : Fin J → ℝ) (μr : ℝ) (rates : (Fin J → ℕ → ℝ) × (Fin J → ℕ → ℝ)) :
    marieIterationStep J S K μX τ μr rates =
      (fun i n ↦ if 1 ≤ n ∧ n ≤ S i then marieShopThroughput J S K
          (fun j m ↦ marieShopArrivalRate (S j) (rates.2 j) (rates.1 j) m) μr i n else 0,
       fun i n ↦ if 1 ≤ n ∧ n ≤ S i then isolatedNodeThroughput (μX i) (τ i)
          (fun k ↦ marieNodeArrivalRate (S i) (rates.2 i) (rates.1 i) k) (S i) n else 0) := by
  unfold marieIterationStep; rfl
@[simp, grind =] lemma marieIterationStep_apply (J : ℕ) (S : Fin J → ℕ) (K : ℕ)
    (μX : Fin J → Measure ℝ) (τ : Fin J → ℝ) (μr : ℝ)
    (rates : (Fin J → ℕ → ℝ) × (Fin J → ℕ → ℝ)) :
    marieIterationStep J S K μX τ μr rates =
      (fun i n ↦ if 1 ≤ n ∧ n ≤ S i then marieShopThroughput J S K
          (fun j m ↦ marieShopArrivalRate (S j) (rates.2 j) (rates.1 j) m) μr i n else 0,
       fun i n ↦ if 1 ≤ n ∧ n ≤ S i then isolatedNodeThroughput (μX i) (τ i)
          (fun k ↦ marieNodeArrivalRate (S i) (rates.2 i) (rates.1 i) k) (S i) n else 0) :=
  marieIterationStep_def J S K μX τ μr rates

/-- `marieIterationStep` preserves strict positivity on `1, ..., S i` for every class `i`. -/
theorem marieIterationStep_pos {J : ℕ} {S : Fin J → ℕ} {K : ℕ} {μX : Fin J → Measure ℝ}
    (hK : 0 < K) (hprob : ∀ i, IsProbabilityMeasure (μX i)) (hsupp : ∀ i, μX i (Set.Iic 0) = 0)
    {τ : Fin J → ℝ} (hτ : ∀ i, 0 < τ i) {μr : ℝ} (hμr : 0 < μr)
    {rates : (Fin J → ℕ → ℝ) × (Fin J → ℕ → ℝ)}
    (h0 : ∀ i, ∀ k ∈ Finset.Icc 1 (S i), 0 < rates.1 i k)
    (hi : ∀ i, ∀ k ∈ Finset.Icc 1 (S i), 0 < rates.2 i k) :
    (∀ i, ∀ k ∈ Finset.Icc 1 (S i), 0 < (marieIterationStep J S K μX τ μr rates).1 i k) ∧
      (∀ i, ∀ k ∈ Finset.Icc 1 (S i),
        0 < (marieIterationStep J S K μX τ μr rates).2 i k) := by
  have hlam0_pos : ∀ j : Fin J, ∀ m < S j,
      0 < marieShopArrivalRate (S j) (rates.2 j) (rates.1 j) m := fun j m hm ↦ by
    rw [marieShopArrivalRate_eq_nodeService (hi j) (h0 j) hm]
    exact hi j (S j - m) (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le (S j) m⟩)
  have hlami_pos : ∀ j : Fin J, ∀ n ∈ Finset.range (S j),
      0 < marieNodeArrivalRate (S j) (rates.2 j) (rates.1 j) n := fun j n hn ↦ by
    rw [marieNodeArrivalRate_eq_shopService (hi j) (h0 j) (Finset.mem_range.mp hn)]
    exact h0 j (S j - n) (Finset.mem_Icc.mpr
      ⟨by have := Finset.mem_range.mp hn; omega, Nat.sub_le (S j) n⟩)
  rw [marieIterationStep_apply]
  refine ⟨fun i k hk ↦ ?_, fun i k hk ↦ ?_⟩ <;>
    (dsimp only; rw [Finset.mem_Icc] at hk; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h])
  · exact marieShopThroughput_pos hK hlam0_pos hμr i hk.1 hk.2
  · have _ := hprob i; exact isolatedNodeThroughput_pos (hsupp i) (hτ i) (hlami_pos i) hk.1 hk.2

/-- Sequence of rate profiles generated by `v` outer iterations of `Algorithm 3`. -/
def marieIter (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (μX : Fin J → Measure ℝ) (τ : Fin J → ℝ)
    (μr : ℝ) : ℕ → (Fin J → ℕ → ℝ) × (Fin J → ℕ → ℝ)
  | 0 => marieInitRates J μX τ μr
  | v + 1 => marieIterationStep J S K μX τ μr (marieIter J S K μX τ μr v)
@[simp, grind =] lemma marieIter_zero (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (μX : Fin J → Measure ℝ)
    (τ : Fin J → ℝ) (μr : ℝ) :
    marieIter J S K μX τ μr 0 = marieInitRates J μX τ μr := by unfold marieIter; rfl
@[simp, grind =] lemma marieIter_succ (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (μX : Fin J → Measure ℝ)
    (τ : Fin J → ℝ) (μr : ℝ) (v : ℕ) : marieIter J S K μX τ μr (v + 1) =
      marieIterationStep J S K μX τ μr (marieIter J S K μX τ μr v) := by rw [marieIter]

/-- Every iterate `v : ℕ` of `Algorithm 3` maintains strictly positive rates on `1, ..., S i`. -/
theorem marieIter_pos {J : ℕ} (S : Fin J → ℕ) {K : ℕ} {μX : Fin J → Measure ℝ}
    (hK : 0 < K) (hprob : ∀ i, IsProbabilityMeasure (μX i)) (hsupp : ∀ i, μX i (Set.Iic 0) = 0)
    {τ : Fin J → ℝ} (hτ : ∀ i, 0 < τ i) {μr : ℝ} (hμr : 0 < μr) (v : ℕ) :
    (∀ i, ∀ k ∈ Finset.Icc 1 (S i), 0 < (marieIter J S K μX τ μr v).1 i k) ∧
      (∀ i, ∀ k ∈ Finset.Icc 1 (S i), 0 < (marieIter J S K μX τ μr v).2 i k) := by
  induction v with
  | zero => rw [marieIter_zero]; exact marieInitRates_pos S hprob hsupp hτ hμr
  | succ v ih => rw [marieIter_succ]; exact marieIterationStep_pos hK hprob hsupp hτ hμr ih.1 ih.2

/-- Uniform max-norm stopping criterion for `Algorithm 3` at iteration `v` and tolerance `ε`. -/
def marieConverged (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (μX : Fin J → Measure ℝ) (τ : Fin J → ℝ)
    (μr ε : ℝ) (v : ℕ) : Prop :=
  ∀ i : Fin J, ∀ n ∈ Finset.Icc 1 (S i),
    |(marieIter J S K μX τ μr (v + 1)).1 i n - (marieIter J S K μX τ μr v).1 i n| ≤ ε
lemma marieConverged_def (J : ℕ) (S : Fin J → ℕ) (K : ℕ) (μX : Fin J → Measure ℝ)
    (τ : Fin J → ℝ) (μr ε : ℝ) (v : ℕ) : marieConverged J S K μX τ μr ε v ↔
      ∀ i : Fin J, ∀ n ∈ Finset.Icc 1 (S i), |(marieIter J S K μX τ μr (v + 1)).1 i n -
        (marieIter J S K μX τ μr v).1 i n| ≤ ε := Iff.rfl
@[simp, grind =] lemma marieConverged_iff (J : ℕ) (S : Fin J → ℕ) (K : ℕ)
    (μX : Fin J → Measure ℝ) (τ : Fin J → ℝ) (μr ε : ℝ) (v : ℕ) :
    marieConverged J S K μX τ μr ε v ↔ ∀ i : Fin J, ∀ n ∈ Finset.Icc 1 (S i),
      |(marieIter J S K μX τ μr (v + 1)).1 i n -
        (marieIter J S K μX τ μr v).1 i n| ≤ ε := Iff.rfl

/-! ### 5. Concrete Non-Vacuity Witnesses -/

/-- Concrete 2-class, 1-server FCFS repair shop witness (`S = ![1, 1]`, `K = 1`, unit rates). -/
theorem fcfsShop_twoClass_witness :
    let S : Fin 2 → ℕ := ![1, 1]
    let lam0 : Fin 2 → ℕ → ℝ := fun _ _ ↦ 1
    let st10 : FcfsShopState 2 S := fun i ↦ if h : i = 0 then ⟨1, by simp [S, h]⟩ else 0
    let st11 : FcfsShopState 2 S := fun i ↦ ⟨1, by fin_cases i <;> simp [S]⟩
    fcfsShopProb 2 S 1 lam0 1 st10 = 1 / 5 ∧ fcfsShopProb 2 S 1 lam0 1 st11 = 2 / 5 ∧
      fcfsShopMarginal 2 S 1 lam0 1 0 0 = 2 / 5 ∧
      fcfsShopMarginal 2 S 1 lam0 1 0 1 = 3 / 5 ∧
      marieShopThroughput 2 S 1 lam0 1 0 1 = 2 / 3 := by
  intro S lam0 st10 st11
  let mk (a b : Fin 2) : FcfsShopState 2 S :=
    fun i ↦ ⟨if i = 0 then a.1 else b.1, by fin_cases i <;> simp [S] <;> omega⟩
  have hbnd : ∀ (n : FcfsShopState 2 S) (i : Fin 2), (n i).1 < 2 := fun n i ↦ by
    have := (n i).2; fin_cases i <;> simp [S] at this ⊢ <;> omega
  let hbij : Fin 2 × Fin 2 ≃ FcfsShopState 2 S :=
    { toFun := fun p ↦ mk p.1 p.2
      invFun := fun n ↦ (⟨(n 0).1, hbnd n 0⟩, ⟨(n 1).1, hbnd n 1⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp [mk]
      right_inv := fun n ↦ by ext i; fin_cases i <;> simp [mk] }
  have hwt : ∀ n : FcfsShopState 2 S, fcfsShopWeight 2 S 1 lam0 1 n =
      if (n 0).1 = 1 ∧ (n 1).1 = 1 then 2 else 1 := fun n ↦ by
    have hn0 : (n 0).1 = 0 ∨ (n 0).1 = 1 := by have := hbnd n 0; omega
    have hn1 : (n 1).1 = 0 ∨ (n 1).1 = 1 := by have := hbnd n 1; omega
    rw [fcfsShopWeight_apply, Fin.sum_univ_two, Fin.prod_univ_two]
    rcases hn0 with h0 | h0 <;> rcases hn1 with h1 | h1 <;>
      simp [h0, h1, lam0, Nat.factorial_succ]
  have hsum : ∑ n : FcfsShopState 2 S, fcfsShopWeight 2 S 1 lam0 1 n = 5 := by
    rw [← Fintype.sum_equiv hbij _ _ (fun _ ↦ rfl)]
    simp only [hbij, Equiv.coe_fn_mk, hwt, mk, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  have hp : ∀ a b : Fin 2, fcfsShopProb 2 S 1 lam0 1 (mk a b) =
      if a = 1 ∧ b = 1 then 2 / 5 else 1 / 5 := fun a b ↦ by
    rw [fcfsShopProb_apply, hwt, hsum]; fin_cases a <;> fin_cases b <;> norm_num [mk]
  have hm : ∀ c : Fin 2, fcfsShopMarginal 2 S 1 lam0 1 0 c.1 =
      ∑ b : Fin 2, fcfsShopProb 2 S 1 lam0 1 (mk c b) := fun c ↦ by
    rw [fcfsShopMarginal_apply]
    refine Finset.sum_bij' (fun n _ ↦ ⟨(n 1).1, hbnd n 1⟩) (fun b _ ↦ mk c b)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp [mk])
      (fun n hn ↦ by rw [Finset.mem_filter] at hn; ext i; fin_cases i <;> simp [mk, hn.2])
      (fun b _ ↦ by ext; simp [mk]) fun n hn ↦ by
        rw [Finset.mem_filter] at hn; congr 1; ext i; fin_cases i <;> simp [mk, hn.2]
  have hm0 : fcfsShopMarginal 2 S 1 lam0 1 0 0 = 2 / 5 := by
    change fcfsShopMarginal 2 S 1 lam0 1 0 (0 : Fin 2).1 = 2 / 5
    rw [hm 0, Fin.sum_univ_two, hp, hp]; norm_num
  have hm1 : fcfsShopMarginal 2 S 1 lam0 1 0 1 = 3 / 5 := by
    change fcfsShopMarginal 2 S 1 lam0 1 0 (1 : Fin 2).1 = 3 / 5
    rw [hm 1, Fin.sum_univ_two, hp, hp]; norm_num
  refine ⟨?_, ?_, hm0, hm1, ?_⟩
  · rw [show st10 = mk 1 0 by ext i; fin_cases i <;> simp [st10, mk], hp]; norm_num
  · rw [show st11 = mk 1 1 by ext i; fin_cases i <;> simp [st11, mk], hp]; norm_num
  · rw [marieShopThroughput_apply, Nat.sub_self]; dsimp only [lam0]; rw [hm0, hm1]; norm_num

/-- Non-vacuity domain witness for `Algorithm 3` (`marieIter`) using `expMeasure 1` lifetimes. -/
theorem marieIter_expMeasure_pos (v : ℕ) :
    let S : Fin 2 → ℕ := ![1, 2]
    let μX : Fin 2 → Measure ℝ := fun _ ↦ expMeasure 1
    let τ : Fin 2 → ℝ := fun _ ↦ 1
    (∀ i, ∀ k ∈ Finset.Icc 1 (S i), 0 < (marieIter 2 S 1 μX τ 2 v).1 i k) ∧
      (∀ i, ∀ k ∈ Finset.Icc 1 (S i), 0 < (marieIter 2 S 1 μX τ 2 v).2 i k) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hsupp : (expMeasure (1 : ℝ)) (Set.Iic 0) = 0 := by
    have h0 := TauCeti.Probability.ae_pos_expMeasure (1 : ℝ)
    rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) < x} = Set.Iic 0 by ext x; simp] at h0; exact h0
  exact marieIter_pos ![1, 2] zero_lt_one (fun _ ↦ inferInstance) (fun _ ↦ hsupp)
    (fun _ ↦ zero_lt_one) zero_lt_two v

/-- Witness on `expMeasure 1` lifetimes (`J = 2, S = ![1, 1], K = 1, τ = ![1, 1], μr = 1`)
showing that `(marieIter ... 1).1 0 1 < (marieIter ... 0).1 0 1`, so for every `ε ≥ 0` the
literal signed stopping condition `μ_{0,0}^1(1) - μ_{0,0}^0(1) > ε` (`Paper.tex:641`) is false
at `v = 1` and terminates after a single outer iteration. -/
theorem algo3_signed_stopping_terminates_at_step_one {ε : ℝ} (hε : 0 ≤ ε) :
    let S : Fin 2 → ℕ := ![1, 1]
    let μX : Fin 2 → Measure ℝ := fun _ ↦ expMeasure 1
    let τ : Fin 2 → ℝ := fun _ ↦ 1
    (marieIter 2 S 1 μX τ 1 1).1 0 1 < (marieIter 2 S 1 μX τ 1 0).1 0 1 ∧
      ¬ ((marieIter 2 S 1 μX τ 1 1).1 0 1 - (marieIter 2 S 1 μX τ 1 0).1 0 1 > ε) := by
  intro S μX τ
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hsupp : (expMeasure (1 : ℝ)) (Set.Iic 0) = 0 := by
    have h0 := TauCeti.Probability.ae_pos_expMeasure (1 : ℝ)
    rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) < x} = Set.Iic 0 by ext x; simp] at h0; exact h0
  let r : ℝ := installationRate (expMeasure 1) 1
  have hr_pos : 0 < r := (meanInstallationTime_pos hsupp zero_lt_one).2
  have hinit0 : (marieIter 2 S 1 μX τ 1 0).1 0 1 = 1 := by
    rw [marieIter_zero, marieInitRates_apply]; norm_num
  have hinit1 : ∀ i : Fin 2, ∀ k ∈ Finset.Icc 1 (S i),
      (marieIter 2 S 1 μX τ 1 0).1 i k = 1 := fun i k hk ↦ by
    have hS1 : S i = 1 := by fin_cases i <;> rfl
    have hk1 : k = 1 := by rw [hS1, Finset.mem_Icc] at hk; omega
    subst hk1; rw [marieIter_zero, marieInitRates_apply]; norm_num
  have hinit2 : ∀ i : Fin 2, ∀ k ∈ Finset.Icc 1 (S i),
      (marieIter 2 S 1 μX τ 1 0).2 i k = r := fun i k _ ↦ by
    rw [marieIter_zero, marieInitRates_apply]
  have hlam0_pos : ∀ j : Fin 2, ∀ m < S j,
      0 < marieShopArrivalRate (S j) ((marieIter 2 S 1 μX τ 1 0).2 j)
        ((marieIter 2 S 1 μX τ 1 0).1 j) m := fun j m hm ↦ by
    rw [marieShopArrivalRate_eq_nodeService (fun k hk ↦ by rw [hinit2 j k hk]; exact hr_pos)
      (fun k hk ↦ by rw [hinit1 j k hk]; exact zero_lt_one) hm]
    exact hr_pos
  let lam0 : Fin 2 → ℕ → ℝ := fun j m ↦
    marieShopArrivalRate (S j) ((marieIter 2 S 1 μX τ 1 0).2 j)
      ((marieIter 2 S 1 μX τ 1 0).1 j) m
  have hstep1 : (marieIter 2 S 1 μX τ 1 1).1 0 1 = marieShopThroughput 2 S 1 lam0 1 0 1 := by
    rw [marieIter_succ, marieIterationStep_apply]
    dsimp only [lam0]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, le_rfl⟩ h]
  have hbal := marieShopThroughput_mul_marginal_eq (J := 2) (S := S) (K := 1) (lam0 := lam0)
    (μr := 1) zero_lt_one hlam0_pos zero_lt_one 0 (le_rfl : 1 ≤ 1) (le_rfl : 1 ≤ S 0)
  let st11 : FcfsShopState 2 S := fun i ↦ ⟨1, by fin_cases i <;> simp [S]⟩
  have hst11_mem : st11 ∈ Finset.univ.filter (fun n : FcfsShopState 2 S ↦ (n 0).1 = 1) := by
    simp [st11]
  have hst11_rate : fcfsShopDepartureRate 2 S 1 1 st11 0 = 1 / 2 := by
    rw [fcfsShopDepartureRate_apply, Fin.sum_univ_two]
    simp [st11]
  have hother_le : ∀ n ∈ Finset.univ.filter (fun n : FcfsShopState 2 S ↦ (n 0).1 = 1),
      fcfsShopProb 2 S 1 lam0 1 n * fcfsShopDepartureRate 2 S 1 1 n 0 ≤
        fcfsShopProb 2 S 1 lam0 1 n := fun n hn ↦ by
    have hnn := fcfsShopProb_nonneg (J := 2) (S := S) 1
      (fun j m hm ↦ (hlam0_pos j m hm).le) zero_le_one n
    have hn0 : (n 0).1 = 1 := (Finset.mem_filter.mp hn).2
    have hsum_pos : ∑ j : Fin 2, (n j).1 ≠ 0 := by
      rw [Fin.sum_univ_two, hn0]; omega
    have hrate_le : fcfsShopDepartureRate 2 S 1 1 n 0 ≤ 1 := by
      rw [fcfsShopDepartureRate_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hsum_pos, mul_one]
      have hmin : ((min (∑ j : Fin 2, (n j).1) 1 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast Nat.min_le_right _ 1
      have hdiv : ((n 0).1 : ℝ) / ((∑ j : Fin 2, (n j).1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsum_pos))]
        exact_mod_cast Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j).1) (Finset.mem_univ 0)
      have hdiv_nn : 0 ≤ ((n 0).1 : ℝ) / ((∑ j : Fin 2, (n j).1 : ℕ) : ℝ) := by positivity
      calc (((n 0).1 : ℝ) / ((∑ j : Fin 2, (n j).1 : ℕ) : ℝ)) *
            ((min (∑ j : Fin 2, (n j).1) 1 : ℕ) : ℝ)
          ≤ (((n 0).1 : ℝ) / ((∑ j : Fin 2, (n j).1 : ℕ) : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hmin hdiv_nn
        _ ≤ 1 := by rw [mul_one]; exact hdiv
    exact mul_le_of_le_one_right hnn hrate_le
  have hst11_lt :
      fcfsShopProb 2 S 1 lam0 1 st11 * fcfsShopDepartureRate 2 S 1 1 st11 0 <
        fcfsShopProb 2 S 1 lam0 1 st11 := by
    rw [hst11_rate]
    linarith [fcfsShopProb_pos (J := 2) (S := S) zero_lt_one hlam0_pos zero_lt_one st11]
  have hsum_lt :
      ∑ n ∈ Finset.univ.filter (fun n : FcfsShopState 2 S ↦ (n 0).1 = 1),
        fcfsShopProb 2 S 1 lam0 1 n * fcfsShopDepartureRate 2 S 1 1 n 0 <
      fcfsShopMarginal 2 S 1 lam0 1 0 1 := by
    rw [fcfsShopMarginal_apply]
    exact Finset.sum_lt_sum hother_le ⟨st11, hst11_mem, hst11_lt⟩
  rw [← hbal] at hsum_lt
  have hmarg_pos : 0 < fcfsShopMarginal 2 S 1 lam0 1 0 1 :=
    fcfsShopMarginal_pos zero_lt_one hlam0_pos zero_lt_one 0 (le_rfl : 1 ≤ S 0)
  have hlt1 : marieShopThroughput 2 S 1 lam0 1 0 1 < 1 := by
    by_contra hge
    push Not at hge
    linarith [le_mul_of_one_le_left hmarg_pos.le hge]
  rw [hstep1, hinit0]
  exact ⟨hlt1, by linarith⟩

end Papers.arxiv_2308_12640

end
