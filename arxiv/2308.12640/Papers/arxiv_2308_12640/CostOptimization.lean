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

public import Papers.arxiv_2308_12640.SingleCapitalGood

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Single-Good Cost Optimization, Algorithms 1 and 2, and Branch-and-Bound Repair

This module formalizes Section 3.1 and Section 3.3 of Kouki, Drent, Drent,
and Babai, *"Dedicated maintenance and repair shop control for spare parts networks"*
(`arXiv:2308.12640v1`):

1. **MIPP objective**: `correctiveFailureRate`, `singleGoodLowerBound`,
   and `singleGoodTotalCost`, together with monotonicity, coercivity, and tail-bounding lemmas.
2. **Algorithm 1**: terminating search `algo0Search` for fixed `(\tau, K)` and
   global optimality `algo0Search_eq_argmin_totalCost` over all `S : ℕ`.
3. **Algorithm 2 errata witnesses**:
   - `singleGoodLowerBound_algo1_not_lower_bound`: on `expMeasure 1`, `LB(S*(1), 1) > TC(S*(2), 2)`.
   - `algo1_literal_suboptimal_counterexample`: under Lemma 2 monotonicity (`P0` antitone in
     `S` and `K`), literal Algorithm 2 stops at `(1, 1)` with cost `179/20 = 8.95 > 8`.
4. **Repaired two-variable search**: `algo1RepairedSearch` using `Cw * K`, proved globally optimal
   over all `(S, K)` with `1 ≤ K` in `algo1RepairedSearch_eq_argmin_totalCost`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_12640

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Objective Function and Monotonicity Properties -/

section ObjectiveProperties

/-- Corrective failure rate $\mu\,\mathbb{P}(X < \tau)$ in the MIPP objective (`\label{objective}`,
`Paper.tex:286, 413`). -/
def correctiveFailureRate (μX : Measure ℝ) (τ : ℝ) : ℝ :=
  installationRate μX τ * μX.real (Set.Iio τ)

/-- Definitional unfolding of `correctiveFailureRate`. -/
lemma correctiveFailureRate_def (μX : Measure ℝ) (τ : ℝ) :
    correctiveFailureRate μX τ = installationRate μX τ * μX.real (Set.Iio τ) := by rfl

/-- Pointwise evaluation of `correctiveFailureRate`. -/
@[simp, grind =]
lemma correctiveFailureRate_apply (μX : Measure ℝ) (τ : ℝ) :
    correctiveFailureRate μX τ = installationRate μX τ * μX.real (Set.Iio τ) := by rfl

/-- Nonnegativity of `correctiveFailureRate` when `μX (Set.Iic 0) = 0` and `0 < τ`. -/
theorem correctiveFailureRate_nonneg {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ correctiveFailureRate μX τ :=
  mul_nonneg (meanInstallationTime_pos hsupp hτ).2.le measureReal_nonneg

private lemma expMeasure_one_Iic_zero_local : (expMeasure 1) (Set.Iic 0) = 0 := by
  rw [← compl_compl (Set.Iic (0 : ℝ))]
  exact ae_iff.mp ((ae_pos_expMeasure 1).mono fun _ hx ↦ by simpa [Set.mem_Iic] using hx)

private lemma meanInstallationTime_expMeasure_one :
    meanInstallationTime (expMeasure 1) 1 = 1 - Real.exp (-1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hcon : Set.EqOn (fun x ↦ 1 - cdf (expMeasure 1) x) (fun x ↦ Real.exp (-x))
      (Set.Ioc 0 1) := fun x hx ↦ by
    dsimp only; rw [cdf_expMeasure_eq zero_lt_one x,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hx.1.le hnot, one_mul]; ring
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ -Real.exp (-y)) (Real.exp (-x)) x := fun x _ ↦
    ((hasDerivAt_id x).neg.exp.neg).congr_deriv (by simp)
  rw [meanInstallationTime_eq_integral_one_sub_cdf
      (measure_mono_null Set.Iio_subset_Iic_self expMeasure_one_Iic_zero_local) zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc hcon,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt
      hd (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [neg_zero, Real.exp_zero]; ring

/-- Exact evaluation `correctiveFailureRate (expMeasure 1) 1 = 1`. -/
theorem correctiveFailureRate_expMeasure_one : correctiveFailureRate (expMeasure 1) 1 = 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ : NullSingletonClass (expMeasure 1) := nullSingletonClass_expMeasure 1
  have hae : (Set.Iio (1 : ℝ) : Set ℝ) =ᵐ[expMeasure 1] Set.Iic 1 := by
    rw [MeasureTheory.ae_eq_set, Set.sdiff_eq_empty.mpr Set.Iio_subset_Iic_self, measure_empty]
    exact ⟨rfl, measure_mono_null (fun _ hx ↦ Set.mem_singleton_iff.mpr
      (le_antisymm hx.1 (not_lt.mp hx.2))) (measure_singleton 1)⟩
  have hIio : (expMeasure 1).real (Set.Iio 1) = 1 - Real.exp (-1) := by
    rw [measureReal_congr hae, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one 1,
      ite_eq_left_iff.mpr fun hnot ↦ absurd zero_le_one hnot, one_mul]
  have hne : 1 - Real.exp (-1) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  rw [correctiveFailureRate_apply, installationRate_apply, meanInstallationTime_expMeasure_one,
    hIio, inv_mul_cancel₀ hne]

/-- Lower-bound component of the MIPP objective (`Paper.tex:486`), parameterized by any
empty-queue probability function `P0 : ℕ → ℕ → ℝ`. -/
def generalLowerBound (P0 : ℕ → ℕ → ℝ) (corrRate Cu Ca Cw : ℝ) (S K : ℕ) : ℝ :=
  Cu * (1 - P0 S K) * corrRate + Ca * (S : ℝ) + Cw * (K : ℝ)

/-- Definitional unfolding of `generalLowerBound`. -/
lemma generalLowerBound_def (P0 : ℕ → ℕ → ℝ) (corrRate Cu Ca Cw : ℝ) (S K : ℕ) :
    generalLowerBound P0 corrRate Cu Ca Cw S K =
      Cu * (1 - P0 S K) * corrRate + Ca * (S : ℝ) + Cw * (K : ℝ) := by rfl

/-- Pointwise evaluation of `generalLowerBound`. -/
@[simp, grind =]
lemma generalLowerBound_apply (P0 : ℕ → ℕ → ℝ) (corrRate Cu Ca Cw : ℝ) (S K : ℕ) :
    generalLowerBound P0 corrRate Cu Ca Cw S K =
      Cu * (1 - P0 S K) * corrRate + Ca * (S : ℝ) + Cw * (K : ℝ) := by rfl

/-- Total expected cost rate parameterized by `P0 : ℕ → ℕ → ℝ`. -/
def generalTotalCost (P0 : ℕ → ℕ → ℝ) (corrRate Cu Cd Ca Cw : ℝ) (S K : ℕ) : ℝ :=
  generalLowerBound P0 corrRate Cu Ca Cw S K + Cd * P0 S K

/-- Definitional unfolding of `generalTotalCost`. -/
lemma generalTotalCost_def (P0 : ℕ → ℕ → ℝ) (corrRate Cu Cd Ca Cw : ℝ) (S K : ℕ) :
    generalTotalCost P0 corrRate Cu Cd Ca Cw S K =
      generalLowerBound P0 corrRate Cu Ca Cw S K + Cd * P0 S K := by rfl

/-- Pointwise evaluation of `generalTotalCost`. -/
@[simp, grind =]
lemma generalTotalCost_apply (P0 : ℕ → ℕ → ℝ) (corrRate Cu Cd Ca Cw : ℝ) (S K : ℕ) :
    generalTotalCost P0 corrRate Cu Cd Ca Cw S K =
      generalLowerBound P0 corrRate Cu Ca Cw S K + Cd * P0 S K := by rfl

/-- Single-good MIPP lower-bound cost (`Paper.tex:486`):
$C_u (1 - P(0 \mid S, \tau, K)) \mu \mathbb{P}(X < \tau) + C_a S + C_w K$. -/
def singleGoodLowerBound (μX : Measure ℝ) (τ μr Cu Ca Cw : ℝ) (S K : ℕ) : ℝ :=
  generalLowerBound (fun s k ↦ singleGoodStationaryProb μX τ μr s k 0)
    (correctiveFailureRate μX τ) Cu Ca Cw S K

/-- Definitional unfolding of `singleGoodLowerBound`. -/
lemma singleGoodLowerBound_def (μX : Measure ℝ) (τ μr Cu Ca Cw : ℝ) (S K : ℕ) :
    singleGoodLowerBound μX τ μr Cu Ca Cw S K =
      Cu * (1 - singleGoodStationaryProb μX τ μr S K 0) * correctiveFailureRate μX τ +
        Ca * (S : ℝ) + Cw * (K : ℝ) := by rfl

/-- Pointwise evaluation of `singleGoodLowerBound`. -/
@[simp, grind =]
lemma singleGoodLowerBound_apply (μX : Measure ℝ) (τ μr Cu Ca Cw : ℝ) (S K : ℕ) :
    singleGoodLowerBound μX τ μr Cu Ca Cw S K =
      Cu * (1 - singleGoodStationaryProb μX τ μr S K 0) * correctiveFailureRate μX τ +
        Ca * (S : ℝ) + Cw * (K : ℝ) := by rfl

/-- Single-good MIPP total cost objective (`\label{objective}`, `Paper.tex:286, 413`). -/
def singleGoodTotalCost (μX : Measure ℝ) (τ μr Cu Cd Ca Cw : ℝ) (S K : ℕ) : ℝ :=
  singleGoodLowerBound μX τ μr Cu Ca Cw S K + Cd * singleGoodStationaryProb μX τ μr S K 0

/-- Definitional unfolding of `singleGoodTotalCost`. -/
lemma singleGoodTotalCost_def (μX : Measure ℝ) (τ μr Cu Cd Ca Cw : ℝ) (S K : ℕ) :
    singleGoodTotalCost μX τ μr Cu Cd Ca Cw S K =
      singleGoodLowerBound μX τ μr Cu Ca Cw S K +
        Cd * singleGoodStationaryProb μX τ μr S K 0 := by rfl

/-- Pointwise evaluation of `singleGoodTotalCost`. -/
@[simp, grind =]
lemma singleGoodTotalCost_apply (μX : Measure ℝ) (τ μr Cu Cd Ca Cw : ℝ) (S K : ℕ) :
    singleGoodTotalCost μX τ μr Cu Cd Ca Cw S K =
      singleGoodLowerBound μX τ μr Cu Ca Cw S K +
        Cd * singleGoodStationaryProb μX τ μr S K 0 := by rfl

/-- General lower bound is bounded above by total cost when `0 ≤ P0 S K` and `0 ≤ Cd`. -/
theorem generalLowerBound_le_totalCost {P0 : ℕ → ℕ → ℝ} {S K : ℕ} (hP0_nn : 0 ≤ P0 S K)
    {corrRate Cu Cd Ca Cw : ℝ} (hCd : 0 ≤ Cd) :
    generalLowerBound P0 corrRate Cu Ca Cw S K ≤
      generalTotalCost P0 corrRate Cu Cd Ca Cw S K := by
  rw [generalTotalCost_apply]; exact le_add_of_nonneg_right (mul_nonneg hCd hP0_nn)

/-- Single-good lower bound does not exceed total cost when `0 ≤ Cd` and `0 < K`. -/
theorem singleGoodLowerBound_le_totalCost {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr Cu Cd Ca Cw : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    (hCd : 0 ≤ Cd) (S : ℕ) {K : ℕ} (hK : 0 < K) :
    singleGoodLowerBound μX τ μr Cu Ca Cw S K ≤ singleGoodTotalCost μX τ μr Cu Cd Ca Cw S K := by
  rw [singleGoodTotalCost_apply]
  exact le_add_of_nonneg_right
    (mul_nonneg hCd (singleGoodStationaryProb_zero_pos hsupp hτ hμr hK).le)

/-- Strict monotonicity of `generalLowerBound` in `S` whenever `P0 · K` is antitone. -/
theorem generalLowerBound_strictMono_S {P0 : ℕ → ℕ → ℝ} (K : ℕ)
    (hP0_anti : ∀ S₁ S₂, S₁ ≤ S₂ → P0 S₂ K ≤ P0 S₁ K)
    {corrRate Cu Ca : ℝ} (Cw : ℝ) (hcorr : 0 ≤ corrRate) (hCu : 0 ≤ Cu) (hCa : 0 < Ca)
    {S₁ S₂ : ℕ} (hS : S₁ < S₂) :
    generalLowerBound P0 corrRate Cu Ca Cw S₁ K <
      generalLowerBound P0 corrRate Cu Ca Cw S₂ K := by
  rw [generalLowerBound_apply, generalLowerBound_apply]
  have h1 : 1 - P0 S₁ K ≤ 1 - P0 S₂ K := sub_le_sub_left (hP0_anti S₁ S₂ hS.le) 1
  have h2 : Cu * (1 - P0 S₁ K) * corrRate ≤ Cu * (1 - P0 S₂ K) * corrRate :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCu) hcorr
  have h3 : Ca * (S₁ : ℝ) < Ca * (S₂ : ℝ) := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hS) hCa
  linarith

/-- Strict monotonicity of `singleGoodLowerBound` in `S` (`Paper.tex:468`). -/
theorem singleGoodLowerBound_strictMono_S {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr Cu Ca : ℝ} (Cw : ℝ) (hτ : 0 < τ) (hμr : 0 < μr)
    (hCu : 0 ≤ Cu) (hCa : 0 < Ca) {K : ℕ} (hK : 0 < K) {S₁ S₂ : ℕ} (hS : S₁ < S₂) :
    singleGoodLowerBound μX τ μr Cu Ca Cw S₁ K <
      singleGoodLowerBound μX τ μr Cu Ca Cw S₂ K :=
  generalLowerBound_strictMono_S (P0 := fun s k ↦ singleGoodStationaryProb μX τ μr s k 0) K
    (fun _ _ hs ↦ singleGoodStationaryProb_zero_antitone_S hsupp hτ hμr hK hs)
    Cw (correctiveFailureRate_nonneg hsupp hτ) hCu hCa hS

/-- Linear lower bound `Ca * S + Cw * K ≤ generalLowerBound`. -/
theorem generalLowerBound_ge_linear {P0 : ℕ → ℕ → ℝ} {S K : ℕ} (hP0_le : P0 S K ≤ 1)
    {corrRate Cu Ca : ℝ} (Cw : ℝ) (hcorr : 0 ≤ corrRate) (hCu : 0 ≤ Cu) :
    Ca * (S : ℝ) + Cw * (K : ℝ) ≤ generalLowerBound P0 corrRate Cu Ca Cw S K := by
  rw [generalLowerBound_apply]
  linarith [mul_nonneg (mul_nonneg hCu (sub_nonneg.mpr hP0_le)) hcorr]

/-- Linear lower bound `Ca * S + Cw * K ≤ generalTotalCost`. -/
theorem generalTotalCost_ge_linear {P0 : ℕ → ℕ → ℝ} {S K : ℕ} (hP0_nn : 0 ≤ P0 S K)
    (hP0_le : P0 S K ≤ 1) {corrRate Cu Cd Ca : ℝ} (Cw : ℝ) (hcorr : 0 ≤ corrRate)
    (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd) :
    Ca * (S : ℝ) + Cw * (K : ℝ) ≤ generalTotalCost P0 corrRate Cu Cd Ca Cw S K :=
  (generalLowerBound_ge_linear hP0_le Cw hcorr hCu).trans
    (generalLowerBound_le_totalCost hP0_nn hCd)

/-- Upper bound `P(0 | S, τ, K) ≤ 1` from stationary distribution normalization. -/
theorem singleGoodStationaryProb_zero_le_one {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    (S : ℕ) {K : ℕ} (hK : 0 < K) :
    singleGoodStationaryProb μX τ μr S K 0 ≤ 1 := by
  have hsum := sum_singleGoodStationaryProb μX τ μr S K
  have h0 : singleGoodStationaryProb μX τ μr S K 0 ≤
      ∑ n ∈ Finset.range (S + 1), singleGoodStationaryProb μX τ μr S K n :=
    Finset.single_le_sum (fun n _ ↦ singleGoodStationaryProb_nonneg hsupp hτ hμr hK n)
      (Finset.mem_range.mpr (Nat.succ_pos S))
  linarith

/-- Linear lower bound `Ca * S + Cw * K ≤ singleGoodLowerBound`. -/
theorem singleGoodLowerBound_ge_linear {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr Cu Ca : ℝ} (Cw : ℝ) (hτ : 0 < τ) (hμr : 0 < μr)
    (hCu : 0 ≤ Cu) (S : ℕ) {K : ℕ} (hK : 0 < K) :
    Ca * (S : ℝ) + Cw * (K : ℝ) ≤ singleGoodLowerBound μX τ μr Cu Ca Cw S K :=
  generalLowerBound_ge_linear (P0 := fun s k ↦ singleGoodStationaryProb μX τ μr s k 0)
    (singleGoodStationaryProb_zero_le_one hsupp hτ hμr S hK) Cw
    (correctiveFailureRate_nonneg hsupp hτ) hCu

/-- Coercivity in `S`: for any bound `B`, `B ≤ singleGoodTotalCost ... S K` for large `S`. -/
theorem singleGoodTotalCost_coercive_S {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr Cu Cd Ca : ℝ} (Cw : ℝ) (hτ : 0 < τ) (hμr : 0 < μr)
    (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd) (hCa : 0 < Ca) {K : ℕ} (hK : 0 < K) (B : ℝ) :
    ∃ S₀ : ℕ, ∀ S ≥ S₀, B ≤ singleGoodTotalCost μX τ μr Cu Cd Ca Cw S K := by
  refine ⟨Nat.ceil ((B - Cw * (K : ℝ)) / Ca), fun S hS ↦ ?_⟩
  have hle : (B - Cw * (K : ℝ)) / Ca ≤ (S : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hS)
  have hmul : B - Cw * (K : ℝ) ≤ Ca * (S : ℝ) := by
    calc B - Cw * (K : ℝ) = Ca * ((B - Cw * (K : ℝ)) / Ca) := by field_simp [hCa.ne']
      _ ≤ Ca * (S : ℝ) := mul_le_mul_of_nonneg_left hle hCa.le
  exact (by linarith : B ≤ Ca * (S : ℝ) + Cw * (K : ℝ)).trans
    ((singleGoodLowerBound_ge_linear hsupp Cw hτ hμr hCu S hK).trans
      (singleGoodLowerBound_le_totalCost hsupp hτ hμr hCd S hK))

/-- Soundness of the `Algo0` stopping rule (`Paper.tex:487-489`): if `tcBest ≤ LB(S, K)`, then
`tcBest ≤ TC(S', K)` for all `S' ≥ S`. -/
theorem singleGoodLowerBound_le_totalCost_above_S {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr Cu Cd Ca Cw : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd) (hCa : 0 < Ca) {K S : ℕ} (hK : 0 < K)
    {tcBest : ℝ} (hstop : tcBest ≤ singleGoodLowerBound μX τ μr Cu Ca Cw S K) :
    ∀ S' ≥ S, tcBest ≤ singleGoodTotalCost μX τ μr Cu Cd Ca Cw S' K := fun S' hS' ↦
  (hstop.trans (by
    rcases eq_or_lt_of_le hS' with rfl | hlt
    exacts [le_rfl, (singleGoodLowerBound_strictMono_S hsupp Cw hτ hμr hCu hCa hK hlt).le])).trans
    (singleGoodLowerBound_le_totalCost hsupp hτ hμr hCd S' hK)

end ObjectiveProperties

/-! ### 2. Algorithm 1: Stock Optimization for Fixed `(τ, K)` -/

section Algorithm0

/-- Fuel-bounded loop implementing repaired Algorithm 1 (`\label{Algo0}`, `Paper.tex:474-491`),
updating `sBest` whenever `TC S < tcBest` and advancing `S := S + 1` unconditionally. -/
def algo0Loop (TC LB : ℕ → ℝ) (S sBest : ℕ) (tcBest : ℝ) : ℕ → ℕ × ℝ
  | 0 => (sBest, tcBest)
  | fuel + 1 =>
      let sBest' := if TC S < tcBest then S else sBest
      let tcBest' := if TC S < tcBest then TC S else tcBest
      if LB (S + 1) < tcBest' then algo0Loop TC LB (S + 1) sBest' tcBest' fuel
      else (sBest', tcBest')

/-- Terminating repaired Algorithm 1 search over `S` for general `P0`. -/
def algo0SearchGeneral (P0 : ℕ → ℕ → ℝ) (corrRate Cu Cd Ca Cw : ℝ) (K : ℕ) : ℕ × ℝ :=
  let TC : ℕ → ℝ := fun S ↦ generalTotalCost P0 corrRate Cu Cd Ca Cw S K
  let LB : ℕ → ℝ := fun S ↦ generalLowerBound P0 corrRate Cu Ca Cw S K
  algo0Loop TC LB 1 0 (TC 0) (Nat.ceil ((TC 0 - Cw * (K : ℝ)) / Ca) + 1)

/-- Definitional unfolding of `algo0SearchGeneral`. -/
lemma algo0SearchGeneral_def (P0 : ℕ → ℕ → ℝ) (corrRate Cu Cd Ca Cw : ℝ) (K : ℕ) :
    algo0SearchGeneral P0 corrRate Cu Cd Ca Cw K =
      algo0Loop (fun S ↦ generalTotalCost P0 corrRate Cu Cd Ca Cw S K)
        (fun S ↦ generalLowerBound P0 corrRate Cu Ca Cw S K) 1 0
        (generalTotalCost P0 corrRate Cu Cd Ca Cw 0 K)
        (Nat.ceil ((generalTotalCost P0 corrRate Cu Cd Ca Cw 0 K - Cw * (K : ℝ)) / Ca) + 1) := by
  rfl

/-- Terminating repaired Algorithm 1 search for the single-capital-good MIPP
objective at fixed `(τ, K)`. -/
def algo0Search (μX : Measure ℝ) (τ μr Cu Cd Ca Cw : ℝ) (K : ℕ) : ℕ × ℝ :=
  algo0SearchGeneral (fun s k ↦ singleGoodStationaryProb μX τ μr s k 0)
    (correctiveFailureRate μX τ) Cu Cd Ca Cw K

/-- Definitional unfolding of `algo0Search`. -/
lemma algo0Search_def (μX : Measure ℝ) (τ μr Cu Cd Ca Cw : ℝ) (K : ℕ) :
    algo0Search μX τ μr Cu Cd Ca Cw K =
      algo0SearchGeneral (fun s k ↦ singleGoodStationaryProb μX τ μr s k 0)
        (correctiveFailureRate μX τ) Cu Cd Ca Cw K := by rfl

/-- Pointwise evaluation of `algo0Search`. -/
@[simp, grind =]
lemma algo0Search_apply (μX : Measure ℝ) (τ μr Cu Cd Ca Cw : ℝ) (K : ℕ) :
    algo0Search μX τ μr Cu Cd Ca Cw K =
      algo0SearchGeneral (fun s k ↦ singleGoodStationaryProb μX τ μr s k 0)
        (correctiveFailureRate μX τ) Cu Cd Ca Cw K := by rfl

private lemma algo0Loop_sound {TC LB : ℕ → ℝ} (hLB_le : ∀ S, LB S ≤ TC S) (hLB_mono : Monotone LB) :
    ∀ fuel S sBest tcBest, tcBest = TC sBest → (∀ s < S, tcBest ≤ TC s) → tcBest ≤ LB (S + fuel) →
      let res := algo0Loop TC LB S sBest tcBest fuel; res.2 = TC res.1 ∧ ∀ s : ℕ, res.2 ≤ TC s
  | 0, S, sBest, tcBest, hEq, hPrev, hTail => ⟨hEq, fun s ↦ by
      by_cases hs : s < S
      · exact hPrev s hs
      · exact (hTail.trans (hLB_mono (by omega : S + 0 ≤ s))).trans (hLB_le s)⟩
  | fuel + 1, S, sBest, tcBest, hEq, hPrev, hTail => by
      dsimp only [algo0Loop]
      let sBest' := if TC S < tcBest then S else sBest
      let tcBest' := if TC S < tcBest then TC S else tcBest
      have hupd : tcBest' = TC sBest' ∧ tcBest' ≤ tcBest ∧ tcBest' ≤ TC S := by
        dsimp only [sBest', tcBest']; split_ifs with h
        exacts [⟨rfl, h.le, le_rfl⟩, ⟨hEq, le_rfl, le_of_not_gt h⟩]
      have hPrev' : ∀ s < S + 1, tcBest' ≤ TC s := fun s hs ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        exacts [hupd.2.1.trans (hPrev s hlt), hupd.2.2]
      by_cases hcont : LB (S + 1) < tcBest'
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcont hnot]
        exact algo0Loop_sound hLB_le hLB_mono fuel (S + 1) sBest' tcBest' hupd.1 hPrev'
          (by rw [show S + 1 + fuel = S + (fuel + 1) by omega]; exact hupd.2.1.trans hTail)
      · rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hcont]
        refine ⟨hupd.1, fun s ↦ ?_⟩
        by_cases hs : s < S + 1
        · exact hPrev' s hs
        · exact ((le_of_not_gt hcont).trans (hLB_mono (by omega : S + 1 ≤ s))).trans (hLB_le s)

/-- Exact global optimality of `algo0SearchGeneral` over all `S : ℕ` at fixed `K`. -/
theorem algo0SearchGeneral_eq_argmin_totalCost {P0 : ℕ → ℕ → ℝ} (K : ℕ)
    (hP0_nn : ∀ S, 0 ≤ P0 S K) (hP0_le : ∀ S, P0 S K ≤ 1)
    (hP0_anti : ∀ S₁ S₂, S₁ ≤ S₂ → P0 S₂ K ≤ P0 S₁ K)
    {corrRate Cu Cd Ca : ℝ} (Cw : ℝ) (hcorr : 0 ≤ corrRate) (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd)
    (hCa : 0 < Ca) :
    let res := algo0SearchGeneral P0 corrRate Cu Cd Ca Cw K
    res.2 = generalTotalCost P0 corrRate Cu Cd Ca Cw res.1 K ∧
    ∀ S : ℕ, res.2 ≤ generalTotalCost P0 corrRate Cu Cd Ca Cw S K := by
  let TC : ℕ → ℝ := fun S ↦ generalTotalCost P0 corrRate Cu Cd Ca Cw S K
  let LB : ℕ → ℝ := fun S ↦ generalLowerBound P0 corrRate Cu Ca Cw S K
  have hLB_mono : Monotone LB := fun S₁ S₂ hS ↦ by
    rcases eq_or_lt_of_le hS with rfl | hlt
    exacts [le_rfl, (generalLowerBound_strictMono_S K hP0_anti Cw hcorr hCu hCa hlt).le]
  let fuel : ℕ := Nat.ceil ((TC 0 - Cw * (K : ℝ)) / Ca) + 1
  have hTail : TC 0 ≤ LB (1 + fuel) := by
    have hle : (TC 0 - Cw * (K : ℝ)) / Ca ≤ (1 + fuel : ℕ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hmul : TC 0 - Cw * (K : ℝ) ≤ Ca * ((1 + fuel : ℕ) : ℝ) := by
      calc TC 0 - Cw * (K : ℝ) = Ca * ((TC 0 - Cw * (K : ℝ)) / Ca) := by field_simp [hCa.ne']
        _ ≤ Ca * ((1 + fuel : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hle hCa.le
    exact (by linarith : TC 0 ≤ Ca * ((1 + fuel : ℕ) : ℝ) + Cw * (K : ℝ)).trans
      (generalLowerBound_ge_linear (hP0_le (1 + fuel)) Cw hcorr hCu)
  exact algo0Loop_sound (fun S ↦ generalLowerBound_le_totalCost (hP0_nn S) hCd)
    hLB_mono fuel 1 0 (TC 0) rfl (fun s hs ↦ by rw [Nat.lt_one_iff.mp hs]) hTail

/-- Exact global optimality of repaired Algorithm 1 (`\label{Algo0}`, `Paper.tex:474-491`) over
all turn-around stock levels `S : ℕ` for any fixed `(τ, K)`. -/
theorem algo0Search_eq_argmin_totalCost {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr Cu Cd Ca : ℝ} (Cw : ℝ) (hτ : 0 < τ) (hμr : 0 < μr)
    (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd) (hCa : 0 < Ca) {K : ℕ} (hK : 0 < K) :
    let res := algo0Search μX τ μr Cu Cd Ca Cw K
    res.2 = singleGoodTotalCost μX τ μr Cu Cd Ca Cw res.1 K ∧
    ∀ S : ℕ, res.2 ≤ singleGoodTotalCost μX τ μr Cu Cd Ca Cw S K :=
  algo0SearchGeneral_eq_argmin_totalCost (P0 := fun s k ↦ singleGoodStationaryProb μX τ μr s k 0)
    K (fun _ ↦ (singleGoodStationaryProb_zero_pos hsupp hτ hμr hK).le)
    (fun S ↦ singleGoodStationaryProb_zero_le_one hsupp hτ hμr S hK)
    (fun _ _ hs ↦ singleGoodStationaryProb_zero_antitone_S hsupp hτ hμr hK hs)
    Cw (correctiveFailureRate_nonneg hsupp hτ) hCu hCd hCa

/-- One iteration of literal Algorithm 1 (`\label{Algo0}`, `Paper.tex:480-489`), where `S^*`
(`sBest`) is never updated and `S := S + 1` is nested inside `if TC < TC_min`. Returns `Sum.inl`
to continue at Step 2 or `Sum.inr sBest` to stop. -/
def algo0LiteralStep (TC LB : ℕ → ℝ) (st : ℕ × ℕ × ℝ) : (ℕ × ℕ × ℝ) ⊕ ℕ :=
  let (S, sBest, tcMin) := st
  let tc := TC S
  let tcMin' := if tc < tcMin then tc else tcMin
  let S' := if tc < tcMin then S + 1 else S
  if LB S' < tcMin' then Sum.inl (S', sBest, tcMin') else Sum.inr sBest

/-- Definitional unfolding of `algo0LiteralStep`. -/
lemma algo0LiteralStep_def (TC LB : ℕ → ℝ) (st : ℕ × ℕ × ℝ) :
    algo0LiteralStep TC LB st =
      let (S, sBest, tcMin) := st
      let tc := TC S
      let tcMin' := if tc < tcMin then tc else tcMin
      let S' := if tc < tcMin then S + 1 else S
      if LB S' < tcMin' then Sum.inl (S', sBest, tcMin') else Sum.inr sBest := by rfl

/-- Witness on `expMeasure 1` (`τ = 1, μr = 1, K = 1`, all cost rates strictly positive) showing
both literal defects in `\label{Algo0}` (`Paper.tex:479-489`):
1. With `Cu = 1, Cd = 1000, Ca = 550, Cw = 1`, after `S = 0` sets `tcMin = 1001` and `S = 1`,
   state `(1, 0, 1001)` is an exact fixed point of `algo0LiteralStep` (`TC(1) > 1001` skips
   `S := S + 1`, while `LB(1) < 1001` loops back to Step 2 with `S = 1`).
2. With `Cu = 1, Cd = 1000, Ca = 100, Cw = 1`, `TC(1) < TC(0)` while `S^*` remains `0`. -/
theorem algo0_literal_fixed_point_and_sBest_bug :
    let μX := expMeasure 1
    let TC1 := fun S ↦ singleGoodTotalCost μX 1 1 1 1000 550 1 S 1
    let LB1 := fun S ↦ singleGoodLowerBound μX 1 1 1 550 1 S 1
    algo0LiteralStep TC1 LB1 (1, 0, TC1 0) = Sum.inl (1, 0, TC1 0) ∧
    singleGoodTotalCost μX 1 1 1 1000 100 1 1 1 <
      singleGoodTotalCost μX 1 1 1 1000 100 1 0 1 := by
  intro μX TC1 LB1
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_expMeasure zero_lt_one
  have hsupp := expMeasure_one_Iic_zero_local
  have hcorr := correctiveFailureRate_expMeasure_one
  have hP0_0 : singleGoodStationaryProb μX 1 1 0 1 0 = 1 := by
    rw [singleGoodStationaryProb_apply, mnG1StationaryProb_zero_cap]; simp
  have hP0_1_eq : singleGoodStationaryProb μX 1 1 1 1 0 =
      1 / (1 + meanInstallationTime μX 1) := by
    rw [singleGoodStationaryProb_apply, mnG1StationaryProb_zero_of_pos _ _ (by omega : 0 < 1),
      Nat.sub_self, mnG1BusyServices_zero, repairArrivalRate_apply, Nat.sub_zero, min_self,
      Nat.cast_one, mul_one, mul_one, integral_id_ageTruncatedLaw_eq_meanInstallationTime, one_div,
      one_mul]
  have hm_pos : 0 < meanInstallationTime μX 1 :=
    (meanInstallationTime_pos hsupp zero_lt_one).1
  have hm_lt_one : meanInstallationTime μX 1 < 1 := by
    rw [meanInstallationTime_expMeasure_one]; linarith [Real.exp_pos (-1 : ℝ)]
  have hP0_1_gt_half : (1 : ℝ) / 2 < singleGoodStationaryProb μX 1 1 1 1 0 := by
    rw [hP0_1_eq]; exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hP0_1_pos : 0 < singleGoodStationaryProb μX 1 1 1 1 0 :=
    singleGoodStationaryProb_zero_pos hsupp zero_lt_one zero_lt_one zero_lt_one
  have hP0_1_le_one : singleGoodStationaryProb μX 1 1 1 1 0 ≤ 1 :=
    singleGoodStationaryProb_zero_le_one hsupp zero_lt_one zero_lt_one 1 zero_lt_one
  have hTC1_0 : TC1 0 = 1001 := by
    dsimp only [TC1]; rw [singleGoodTotalCost_apply, singleGoodLowerBound_apply, hP0_0, hcorr]
    norm_num
  have hTC1_1_gt : TC1 0 < TC1 1 := by
    rw [hTC1_0]; dsimp only [TC1]; rw [singleGoodTotalCost_apply, singleGoodLowerBound_apply, hcorr]
    simp only [Nat.cast_one]; linarith
  have hLB1_1_lt : LB1 1 < TC1 0 := by
    dsimp only [LB1]; rw [singleGoodLowerBound_apply, hcorr, hTC1_0]
    simp only [Nat.cast_one]; linarith
  refine ⟨?_, ?_⟩
  · simp only [algo0LiteralStep, not_lt.mpr hTC1_1_gt.le, ↓reduceIte, hLB1_1_lt]
  · have hm_gt_half : (1 : ℝ) / 2 < meanInstallationTime μX 1 := by
      have h_low : (65 : ℝ) / 24 ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          one_pow, one_div, Nat.factorial] at hsum; norm_num at hsum; exact hsum
      have hexp_le : Real.exp (-1) ≤ 24 / 65 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact ((one_div_le_one_div (Real.exp_pos 1) (by norm_num)).mpr h_low).trans (by norm_num)
      rw [meanInstallationTime_expMeasure_one]; linarith
    have hP0_1_lt : singleGoodStationaryProb μX 1 1 1 1 0 < 2 / 3 := by
      rw [hP0_1_eq, div_lt_iff₀ (by linarith)]; linarith
    rw [singleGoodTotalCost_apply, singleGoodLowerBound_apply,
      singleGoodTotalCost_apply, singleGoodLowerBound_apply, hP0_0, hcorr]
    simp only [Nat.cast_zero, Nat.cast_one]; linarith

end Algorithm0

/-! ### 3. Algorithm 2 Errata Witnesses -/

section Algo1Errata

private lemma exp_one_bounds : (65 : ℝ) / 24 ≤ Real.exp 1 ∧ Real.exp 1 < 3 := by
  have h_low : (65 : ℝ) / 24 ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      one_pow, one_div, Nat.factorial] at hsum; norm_num at hsum; exact hsum
  have h_up : Real.exp 1 < 3 := by
    have h_bnd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      one_pow, one_div, Nat.factorial] at h_bnd
    norm_num at h_bnd; linarith [(abs_sub_le_iff.mp h_bnd).1]
  exact ⟨h_low, h_up⟩

private lemma exp_neg_five_lt : Real.exp (-5) < (1 : ℝ) / 100 := by
  have hpow : (100 : ℝ) < (Real.exp 1) ^ 5 :=
    (by norm_num : (100 : ℝ) < ((65 : ℝ) / 24) ^ 5).trans_le
      (pow_le_pow_left₀ (by norm_num) exp_one_bounds.1 5)
  have h5eq : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (h5eq ▸ hpow)

private lemma expMeasure_one_dens_local :
    expMeasure 1 = volume.withDensity fun x ↦
      ENNReal.ofReal (if 0 < x then Real.exp (-x) else 0) := by
  rw [expMeasure_eq_withDensity]; refine withDensity_congr_ae ?_
  filter_upwards [show ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume by
    rw [mem_ae_iff, compl_compl, Real.volume_singleton]] with x hx
  rw [exponentialPDF_eq]
  rcases lt_or_gt_of_ne (hx : x ≠ 0) with hlt | hgt
  · simp [not_le.mpr hlt, not_lt.mpr hlt.le]
  · simp [hgt, hgt.le]

private lemma Gstar_exp1_four_bounds :
    (1 : ℝ) / 5 ≤ serviceLaplace (ageTruncatedLaw (expMeasure 1) 1) 4 ∧
    serviceLaplace (ageTruncatedLaw (expMeasure 1) 1) 4 ≤ 26 / 125 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
  have hfm : AEMeasurable f volume := (Measurable.ite measurableSet_Ioi
    (Real.continuous_exp.measurable.comp measurable_neg) measurable_const).aemeasurable
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x ↦ by
    dsimp only [f]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  have hcon : Set.EqOn (fun x ↦ f x * Real.exp (-(4 * x))) (fun x ↦ Real.exp (-5 * x))
      (Set.Ioc 0 1) := fun x hx ↦ by
    dsimp only [f]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx.1 hnot, ← Real.exp_add]
    congr 1; ring
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ -Real.exp (-5 * y) / 5) (Real.exp (-5 * x)) x := fun x _ ↦
    (((hasDerivAt_id x).const_mul (-5)).exp.neg.div_const 5).congr_deriv (by simp)
  have hG_eq : serviceLaplace (ageTruncatedLaw (expMeasure 1) 1) 4 =
      (1 + 4 * Real.exp (-5)) / 5 := by
    rw [serviceLaplace_ageTruncatedLaw_eq_of_withDensity expMeasure_one_dens_local
        expMeasure_one_Iic_zero_local hfm hf_nn zero_le_one 4,
      cdf_expMeasure_eq zero_lt_one 1, ite_eq_left_iff.mpr fun hnot ↦ absurd zero_le_one hnot,
      one_mul, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc hcon, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hexp5 : Real.exp (-4) * (1 - (1 - Real.exp (-1))) = Real.exp (-5) := by
      rw [sub_sub_cancel, ← Real.exp_add]; ring_nf
    simp only [mul_zero, Real.exp_zero, mul_one] at hexp5 ⊢; rw [hexp5]; ring
  rw [hG_eq]; exact ⟨by linarith [Real.exp_pos (-5 : ℝ)], by linarith [exp_neg_five_lt]⟩

private lemma mean_exp1_one_bounds :
    (41 : ℝ) / 65 ≤ meanInstallationTime (expMeasure 1) 1 ∧
    meanInstallationTime (expMeasure 1) 1 ≤ 2 / 3 := by
  have hlow : Real.exp (-1) ≤ 24 / 65 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact ((one_div_le_one_div (Real.exp_pos 1) (by norm_num)).mpr exp_one_bounds.1).trans
      (by norm_num)
  have hup : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div (by norm_num) (Real.exp_pos 1) |>.mpr exp_one_bounds.2.le
  rw [meanInstallationTime_expMeasure_one]; exact ⟨by linarith, by linarith⟩

private lemma F1_exp1_four_lt : singleGoodResidualLaplace (expMeasure 1) 1 4 3 1 1 4 ≤ 3 / 10 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hcap := (singleGoodResidualLaplace_capacitated_one expMeasure_one_Iic_zero_local zero_lt_one
    (by norm_num : (0 : ℝ) < 4) zero_lt_one (by omega : 1 + 1 ≤ 3)).2
  rw [show (4 : ℝ) * (1 : ℕ) = 4 by norm_num] at hcap
  have hint_bd :
      (∫ x, x * Real.exp (-(4 * x)) ∂(ageTruncatedLaw (expMeasure 1) 1)) ≤ 1 / 25 + 1 / 100 := by
    have hint_min : Integrable (fun x : ℝ ↦ min x 1 * Real.exp (-(4 * min x 1)))
        (expMeasure 1) := by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards [ae_pos_expMeasure 1] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (le_min hx.le zero_le_one) (Real.exp_pos _).le)]
      have hmin_nn : 0 ≤ 4 * min x 1 := mul_nonneg (by norm_num) (le_min hx.le zero_le_one)
      exact (mul_le_mul (min_le_right x 1) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hmin_nn))
        (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    have hmap := integral_map (μ := expMeasure 1) (φ := fun x : ℝ ↦ min x 1)
      (f := fun z : ℝ ↦ z * Real.exp (-(4 * z))) (measurable_id.min measurable_const).aemeasurable
      (by fun_prop : Continuous fun z : ℝ ↦ z * Real.exp (-(4 * z))).aestronglyMeasurable
    rw [ageTruncatedLaw_def, hmap,
      ← integral_add_compl (measurableSet_Iic : MeasurableSet (Set.Iic (1 : ℝ))) hint_min,
      Set.compl_Iic]
    have h1 : ∫ x in Set.Iic 1, min x 1 * Real.exp (-(4 * min x 1)) ∂(expMeasure 1) ≤ 1 / 25 := by
      let f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
      have hfm : AEMeasurable f volume := (Measurable.ite measurableSet_Ioi
        (Real.continuous_exp.measurable.comp measurable_neg) measurable_const).aemeasurable
      have hsdiff : Set.Iic (1 : ℝ) \ Set.Ioc 0 1 ⊆ Set.Iic 0 := fun _ hx ↦ by
        by_contra hpos; exact hx.2 ⟨lt_of_not_ge hpos, hx.1⟩
      have hcon3 : ∫ x in (0 : ℝ)..1, (ENNReal.ofReal (f x)).toReal • (x * Real.exp (-(4 * x))) =
          ∫ x in (0 : ℝ)..1, x * Real.exp (-5 * x) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
        rw [Set.uIoc_of_le zero_le_one] at hx; dsimp only [f]
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx.1 hnot,
          ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_left_comm, ← Real.exp_add]
        congr 2; ring
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun y ↦ -(5 * y + 1) * Real.exp (-5 * y) / 25) (x * Real.exp (-5 * x)) x :=
        fun x _ ↦ (((((hasDerivAt_id x).const_mul 5).add_const 1).neg).mul
          ((hasDerivAt_id x).const_mul (-5)).exp).div_const 25 |>.congr_deriv (by simp; ring)
      have hae : (Set.Iic (1 : ℝ) : Set ℝ) =ᵐ[expMeasure 1] Set.Ioc 0 1 := ae_eq_set.mpr
        ⟨measure_mono_null hsdiff expMeasure_one_Iic_zero_local,
          by rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Iic_self, measure_empty]⟩
      rw [setIntegral_congr_fun measurableSet_Iic (fun x hx ↦ by rw [min_eq_left hx]),
        setIntegral_congr_set hae, expMeasure_one_dens_local,
        setIntegral_withDensity_eq_setIntegral_toReal_smul₀
          (hfm.ennreal_ofReal.mono_measure Measure.restrict_le_self)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ x * Real.exp (-(4 * x)))
          measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hcon3,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      simp only [mul_one, mul_zero, Real.exp_zero]; linarith [Real.exp_pos (-5 : ℝ)]
    have h2 : ∫ x in Set.Ioi 1, min x 1 * Real.exp (-(4 * min x 1)) ∂(expMeasure 1) ≤
        1 / 100 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by
          rw [min_eq_right (Set.mem_Ioi.mp hx).le]), setIntegral_const, smul_eq_mul,
        measureReal_Ioi_expMeasure zero_lt_one 1,
        ite_eq_left_iff.mpr fun hnot ↦ absurd zero_le_one hnot,
        show (1 : ℝ) * 1 = 1 by norm_num, one_mul, mul_comm, ← Real.exp_add,
        show -(4 * (1 : ℝ)) + -1 = -5 by norm_num]
      exact exp_neg_five_lt.le
    linarith
  have h1G : 99 / 125 ≤ 1 - serviceLaplace (ageTruncatedLaw (expMeasure 1) 1) 4 := by
    linarith [Gstar_exp1_four_bounds.2]
  have hint_nn : 0 ≤ ∫ x, x * Real.exp (-(4 * x)) ∂(ageTruncatedLaw (expMeasure 1) 1) := by
    refine integral_nonneg_of_ae ?_
    have h0 : ∀ᵐ x ∂(ageTruncatedLaw (expMeasure 1) 1), 0 ≤ x := by
      rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio 0 by ext x; simp]
      exact measure_mono_null Set.Iio_subset_Iic_self
        (ageTruncatedLaw_Iic_zero expMeasure_one_Iic_zero_local zero_lt_one)
    filter_upwards [h0] with x hx; exact mul_nonneg hx (Real.exp_pos _).le
  rw [hcap]
  calc (4 : ℝ) / (1 - serviceLaplace (ageTruncatedLaw (expMeasure 1) 1) 4) *
        ∫ x, x * Real.exp (-(4 * x)) ∂(ageTruncatedLaw (expMeasure 1) 1)
      ≤ (4 / (99 / 125)) * (1 / 25 + 1 / 100) :=
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1G)
          hint_bd hint_nn (by norm_num)
    _ ≤ 3 / 10 := by norm_num

/-- Concrete witness on the exact `singleGoodStationaryProb` (`expMeasure 1`) model showing
`algo0Search` finds `S*(1) = 3` and `S*(2) = 2`, and the literal `Algo1` Step 3 lower-bound
expression `LB(S*(1), 1)` strictly exceeds `TC(S*(2), 2)`. Hence `LB(S*(K), K)` is NOT a valid
global lower bound over `K' ≥ K`. -/
theorem singleGoodLowerBound_algo1_not_lower_bound :
    let μX := expMeasure 1
    (algo0Search μX 1 4 1 1000 44 1 1).1 = 3 ∧
    (algo0Search μX 1 4 1 1000 44 1 2).1 = 2 ∧
    (algo0Search μX 1 4 1 1000 44 1 2).2 <
      singleGoodLowerBound μX 1 4 1 44 1 (algo0Search μX 1 4 1 1000 44 1 1).1 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hsupp := expMeasure_one_Iic_zero_local
  have hτ : (0 : ℝ) < 1 := zero_lt_one; have hμr : (0 : ℝ) < 4 := by norm_num
  let G := serviceLaplace (ageTruncatedLaw (expMeasure 1) 1) 4
  let m := meanInstallationTime (expMeasure 1) 1
  let F1 := singleGoodResidualLaplace (expMeasure 1) 1 4 3 1 1 4
  have hG : (1 : ℝ) / 5 ≤ G ∧ G ≤ 26 / 125 := Gstar_exp1_four_bounds
  have hm : (41 : ℝ) / 65 ≤ m ∧ m ≤ 2 / 3 := mean_exp1_one_bounds
  have hm_nn : 0 ≤ m := by linarith [hm.1]
  have hF1 : F1 ≤ 3 / 10 := F1_exp1_four_lt
  have hcorr := correctiveFailureRate_expMeasure_one
  have hP0_0 : ∀ K, singleGoodStationaryProb (expMeasure 1) 1 4 0 K 0 = 1 := fun K ↦ by
    rw [singleGoodStationaryProb_apply, mnG1StationaryProb_zero_cap]; simp
  have hP0_1 : ∀ K ∈ ({1, 2} : Finset ℕ),
      (3 : ℝ) / 11 ≤ singleGoodStationaryProb (expMeasure 1) 1 4 1 K 0 := fun K hK ↦ by
    have hK1 : K = 1 ∨ K = 2 := by simpa using hK
    rw [singleGoodStationaryProb_apply, mnG1StationaryProb_zero_of_pos _ _ (by omega : 0 < 1)]
    simp only [Nat.sub_self, mnG1BusyServices_zero, repairArrivalRate_apply, Nat.sub_zero,
      integral_id_ageTruncatedLaw_eq_meanInstallationTime, mul_one]
    rcases hK1 with rfl | rfl <;>
      [rw [show min 1 1 = 1 by decide]; rw [show min 1 2 = 1 by decide]] <;>
      · rw [Nat.cast_one, mul_one, ← one_div]
        exact (by norm_num : (3 : ℝ) / 11 ≤ 1 / (1 + 4 * (2 / 3))).trans
          (one_div_le_one_div_of_le (by linarith [hm_nn]) (by linarith [hm.2]))
  have hP0_21 : (3 : ℝ) / 43 ≤ singleGoodStationaryProb (expMeasure 1) 1 4 2 1 0 := by
    rw [singleGoodStationaryProb_zero_eq_telescoped hsupp hτ hμr zero_lt_one (by omega : 2 ≤ 2)]
    simp only [show Finset.Icc 2 (2 - 1) = ∅ by decide, Finset.sum_empty, mul_zero, add_zero,
      repairArrivalRate_apply, Nat.sub_zero, Nat.reduceSub, ← one_div]
    rw [show min 2 1 = 1 by decide, show min 1 1 = 1 by decide, Nat.cast_one, mul_one]
    have hdiv : 4 * m / G ≤ 4 * (2 / 3) / (1 / 5) :=
      div_le_div₀ (by norm_num : (0 : ℝ) ≤ 4 * (2 / 3)) (by linarith [hm.2])
        (by norm_num : (0 : ℝ) < 1 / 5) hG.1
    refine (by norm_num : (3 : ℝ) / 43 ≤ 1 / (1 + 4 * (2 / 3) / (1 / 5))).trans
      (one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (by linarith [hm_nn]) (by linarith [hG.1]))) ?_)
    change 1 + 4 * m / G ≤ 1 + 4 * (2 / 3) / (1 / 5)
    linarith [hdiv]
  have hP0_22 : singleGoodStationaryProb (expMeasure 1) 1 4 2 2 0 ≤ 4 / 100 := by
    rw [singleGoodStationaryProb_zero_eq_telescoped hsupp hτ hμr
      (by omega : 0 < 2) (by omega : 2 ≤ 2)]
    simp only [show Finset.Icc 2 (2 - 1) = ∅ by decide, Finset.sum_empty, mul_zero, add_zero,
      repairArrivalRate_apply, Nat.sub_zero, Nat.reduceSub, ← one_div]
    rw [show min 2 2 = 2 by decide, show min 1 2 = 1 by decide, Nat.cast_ofNat, Nat.cast_one,
      mul_one]
    have hdiv := div_le_div₀ (by linarith [hm_nn] : (0 : ℝ) ≤ 4 * 2 * m)
      (by linarith [hm.1] : 4 * (2 : ℝ) * (41 / 65) ≤ 4 * 2 * m)
      (by linarith [hG.1] : 0 < G) hG.2
    have hnum : (24 : ℝ) ≤ 4 * (2 : ℝ) * (41 / 65) / (26 / 125) := by norm_num
    exact (one_div_le_one_div_of_le (by norm_num)
      (by linarith : (25 : ℝ) ≤ 1 + 4 * 2 * m / G)).trans (by norm_num)
  have hP0_31 : singleGoodStationaryProb (expMeasure 1) 1 4 3 1 0 ≤ 22 / 1000 := by
    rw [singleGoodStationaryProb_zero_eq_telescoped hsupp hτ hμr zero_lt_one (by omega : 2 ≤ 3)]
    simp only [show Finset.Icc 2 (3 - 1) = {2} by decide, Finset.sum_singleton,
      repairArrivalRate_apply, Nat.sub_zero, Nat.reduceSub, ← one_div]
    rw [show min 3 1 = 1 by decide, show min 2 1 = 1 by decide, Nat.cast_one, mul_one]
    have hl1 : repairArrivalRate 3 1 4 1 = 4 := by rw [repairArrivalRate_apply]; norm_num
    have hl2 : repairArrivalRate 3 1 4 2 = 4 := by rw [repairArrivalRate_apply]; norm_num
    rw [mnG1LevelProd_succ, mnG1LevelProd_succ, mnG1LevelProd_zero, one_mul,
      mnG1ResidualLaplace_zero, hl1, hl2, ← singleGoodResidualLaplace_apply]
    have hq1 : (99 : ℝ) / 26 ≤ (1 - G) / G :=
      (by norm_num : (99 : ℝ) / 26 ≤ (99 / 125) / (26 / 125)).trans
        (div_le_div₀ (by linarith [hG.2]) (by linarith [hG.2]) (by linarith [hG.1]) hG.2)
    have hq2 := div_le_div₀ (by linarith [hF1] : (0 : ℝ) ≤ 1 - F1)
      (by linarith [hF1] : 7 / 10 ≤ 1 - F1) (by linarith [hG.1] : 0 < G) hG.2
    have hprod_lb := mul_le_mul hq1 hq2 (by positivity) (by positivity)
    have hterm1 := div_le_div₀ (by linarith [hm_nn] : 0 ≤ 4 * m)
      (by linarith [hm.1] : 4 * (41 / 65) ≤ 4 * m) (by linarith [hG.1] : 0 < G) hG.2
    have hterm2 := mul_le_mul (by linarith [hm.1] : 4 * (41 / 65) ≤ 4 * m) hprod_lb
      (by positivity) (by linarith [hm_nn])
    exact (one_div_le_one_div_of_le (by norm_num) (by linarith :
      (1000 : ℝ) / 22 ≤ 1 + 4 * m / G + 4 * m * (((1 - G) / G) * ((1 - F1) / G)))).trans
      (by norm_num)
  have hTC_eq : ∀ S K : ℕ, singleGoodTotalCost (expMeasure 1) 1 4 1 1000 44 1 S K =
      1 + 44 * (S : ℝ) + (K : ℝ) + 999 * singleGoodStationaryProb (expMeasure 1) 1 4 S K 0 :=
    fun S K ↦ by rw [singleGoodTotalCost_apply, singleGoodLowerBound_apply, hcorr]; ring
  have hTC31_lt : singleGoodTotalCost (expMeasure 1) 1 4 1 1000 44 1 3 1 ≤ 157 := by
    rw [hTC_eq]; simp only [Nat.cast_ofNat, Nat.cast_one]; linarith [hP0_31]
  have hTC01_gt : 157 < singleGoodTotalCost (expMeasure 1) 1 4 1 1000 44 1 0 1 := by
    rw [hTC_eq, hP0_0]; norm_num
  have hTC11_gt : 157 < singleGoodTotalCost (expMeasure 1) 1 4 1 1000 44 1 1 1 := by
    rw [hTC_eq]; simp only [Nat.cast_one]; linarith [hP0_1 1 (by simp)]
  have hTC21_gt : 157 < singleGoodTotalCost (expMeasure 1) 1 4 1 1000 44 1 2 1 := by
    rw [hTC_eq]; simp only [Nat.cast_ofNat, Nat.cast_one]; linarith [hP0_21]
  have hTC22_lt : singleGoodTotalCost (expMeasure 1) 1 4 1 1000 44 1 2 2 ≤ 131 := by
    rw [hTC_eq]; simp only [Nat.cast_ofNat]; linarith [hP0_22]
  have hTC02_gt : 131 < singleGoodTotalCost (expMeasure 1) 1 4 1 1000 44 1 0 2 := by
    rw [hTC_eq, hP0_0]; norm_num
  have hTC12_gt : 131 < singleGoodTotalCost (expMeasure 1) 1 4 1 1000 44 1 1 2 := by
    rw [hTC_eq]; simp only [Nat.cast_ofNat, Nat.cast_one]; linarith [hP0_1 2 (by simp)]
  have hTC_ge : ∀ K S : ℕ, 0 < K → ∀ bound : ℝ, bound < 44 * (S : ℝ) + (K : ℝ) →
      bound < singleGoodTotalCost (expMeasure 1) 1 4 1 1000 44 1 S K := by
    intro K S hK bound hb
    have hlin := (singleGoodLowerBound_ge_linear hsupp 1 hτ hμr zero_le_one S hK
      (Cu := 1) (Ca := 44)).trans
      (singleGoodLowerBound_le_totalCost hsupp hτ hμr (by norm_num : (0 : ℝ) ≤ 1000) S hK)
    linarith
  have hopt1 := algo0Search_eq_argmin_totalCost hsupp 1 hτ hμr zero_le_one (by norm_num)
    (by norm_num) zero_lt_one (μX := expMeasure 1) (τ := 1) (μr := 4) (Cu := 1) (Cd := 1000)
    (Ca := 44)
  have hopt2 := algo0Search_eq_argmin_totalCost hsupp 1 hτ hμr zero_le_one (by norm_num)
    (by norm_num) (by omega : 0 < 2) (μX := expMeasure 1) (τ := 1) (μr := 4) (Cu := 1)
    (Cd := 1000) (Ca := 44)
  have hS1_eq : (algo0Search (expMeasure 1) 1 4 1 1000 44 1 1).1 = 3 := by
    have hlt157 : singleGoodTotalCost (expMeasure 1) 1 4 1 1000 44 1
        (algo0Search (expMeasure 1) 1 4 1 1000 44 1 1).1 1 ≤ 157 := by
      linarith [hopt1.2 3, hopt1.1, hTC31_lt]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (algo0Search (expMeasure 1) 1 4 1 1000 44 1 1).1 = 0 ∨
          (algo0Search (expMeasure 1) 1 4 1 1000 44 1 1).1 = 1 ∨
          (algo0Search (expMeasure 1) 1 4 1 1000 44 1 1).1 = 2 := by omega
      rcases this with h | h | h <;> rw [h] at hlt157 <;> linarith
    · exact absurd hlt157 (not_le.mpr (hTC_ge 1 _ zero_lt_one 157
        (by have : (4 : ℝ) ≤ ((algo0Search (expMeasure 1) 1 4 1 1000 44 1 1).1 : ℝ) :=
              Nat.cast_le.mpr hgt; linarith)))
  have hS2_eq : (algo0Search (expMeasure 1) 1 4 1 1000 44 1 2).1 = 2 := by
    have hlt131 : singleGoodTotalCost (expMeasure 1) 1 4 1 1000 44 1
        (algo0Search (expMeasure 1) 1 4 1 1000 44 1 2).1 2 ≤ 131 := by
      linarith [hopt2.2 2, hopt2.1, hTC22_lt]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (algo0Search (expMeasure 1) 1 4 1 1000 44 1 2).1 = 0 ∨
          (algo0Search (expMeasure 1) 1 4 1 1000 44 1 2).1 = 1 := by omega
      rcases this with h | h <;> rw [h] at hlt131 <;> linarith
    · exact absurd hlt131 (not_le.mpr (hTC_ge 2 _ (by omega) 131
        (by have : (3 : ℝ) ≤ ((algo0Search (expMeasure 1) 1 4 1 1000 44 1 2).1 : ℝ) :=
              Nat.cast_le.mpr hgt; linarith)))
  refine ⟨hS1_eq, hS2_eq, ?_⟩
  have hLB31 : (133 : ℝ) ≤ singleGoodLowerBound (expMeasure 1) 1 4 1 44 1 3 1 :=
    (by norm_num : (133 : ℝ) ≤ 44 * (3 : ℕ) + 1 * (1 : ℕ)).trans
      (singleGoodLowerBound_ge_linear hsupp 1 hτ hμr zero_le_one 3 zero_lt_one
        (Cu := 1) (Ca := 44))
  have hres2_le : (algo0Search (expMeasure 1) 1 4 1 1000 44 1 2).2 ≤ 131 := by
    have hEq2 := hopt2.1; rw [hS2_eq] at hEq2; linarith [hEq2, hTC22_lt]
  rw [hS1_eq]; linarith

/-- Literal Step 2–3 loop of Algorithm 2 (`\label{Algo1}`, `Paper.tex:500-508`), which replaces
`(sBest, kBest, tcMin)` if `TC < tcMin` and stops unless `LB(S*(K), K) < tcMin`. -/
def algo1LiteralLoop (P0 : ℕ → ℕ → ℝ) (corrRate Cu Cd Ca Cw : ℝ) (K : ℕ)
    (sBest kBest : ℕ) (tcMin : ℝ) : ℕ → ℕ × ℕ × ℝ
  | 0 => (sBest, kBest, tcMin)
  | fuel + 1 =>
      let K' := K + 1
      let res := algo0SearchGeneral P0 corrRate Cu Cd Ca Cw K'
      let sBest' := if res.2 < tcMin then res.1 else sBest
      let kBest' := if res.2 < tcMin then K' else kBest
      let tcMin' := if res.2 < tcMin then res.2 else tcMin
      if generalLowerBound P0 corrRate Cu Ca Cw res.1 K' < tcMin' then
        algo1LiteralLoop P0 corrRate Cu Cd Ca Cw K' sBest' kBest' tcMin' fuel
      else (sBest', kBest', tcMin')

/-- Literal Algorithm 2 (`\label{Algo1}`, `Paper.tex:494-510`) starting at `K = 1`. -/
def algo1LiteralSearch (P0 : ℕ → ℕ → ℝ) (corrRate Cu Cd Ca Cw : ℝ) (fuel : ℕ) : ℕ × ℕ × ℝ :=
  let res1 := algo0SearchGeneral P0 corrRate Cu Cd Ca Cw 1
  algo1LiteralLoop P0 corrRate Cu Cd Ca Cw 1 res1.1 1 res1.2 fuel

/-- Definitional unfolding of `algo1LiteralSearch`. -/
lemma algo1LiteralSearch_def (P0 : ℕ → ℕ → ℝ) (corrRate Cu Cd Ca Cw : ℝ) (fuel : ℕ) :
    algo1LiteralSearch P0 corrRate Cu Cd Ca Cw fuel =
      let res1 := algo0SearchGeneral P0 corrRate Cu Cd Ca Cw 1
      algo1LiteralLoop P0 corrRate Cu Cd Ca Cw 1 res1.1 1 res1.2 fuel := by rfl

/-- Counterexample showing literal Algorithm 2 (`\label{Algo1}`, `Paper.tex:494-510`) fails to
find the global optimum under all monotonicity hypotheses of Lemma 2 (`P0` in `[0, 1]` antitone
in both `S` and `K`) and strictly positive cost rates (`Cu = 1, Cd = 100, Ca = 1, Cw = 2`).
Literal Algorithm 2 stops at `K = 2` returning `(1, 1)` with cost `179 / 20 = 8.95`, strictly
above `TC(1, 3) = 8`. -/
theorem algo1_literal_suboptimal_counterexample :
    let P0 : ℕ → ℕ → ℝ := fun S K ↦
      if S = 0 then 1 else if K ≤ 1 ∨ (K = 2 ∧ S ≤ 4) then 1 / 20 else 0
    (∀ S K, 0 ≤ P0 S K ∧ P0 S K ≤ 1) ∧
    (∀ K S₁ S₂, S₁ ≤ S₂ → P0 S₂ K ≤ P0 S₁ K) ∧
    (∀ S K₁ K₂, K₁ ≤ K₂ → P0 S K₂ ≤ P0 S K₁) ∧
    (∀ fuel ≥ 1, algo1LiteralSearch P0 1 1 100 1 2 fuel = (1, 1, 179 / 20)) ∧
    generalTotalCost P0 1 1 100 1 2 1 3 = 8 ∧
    generalTotalCost P0 1 1 100 1 2 1 3 < (algo1LiteralSearch P0 1 1 100 1 2 10).2.2 := by
  intro P0
  have hbd : ∀ S K, 0 ≤ P0 S K ∧ P0 S K ≤ 1 := fun S K ↦ by
    dsimp only [P0]; split_ifs <;> norm_num
  have hantiS : ∀ K S₁ S₂, S₁ ≤ S₂ → P0 S₂ K ≤ P0 S₁ K := fun K S₁ S₂ hS ↦ by
    dsimp only [P0]; split_ifs <;> first | (norm_num; done) | omega
  have hantiK : ∀ S K₁ K₂, K₁ ≤ K₂ → P0 S K₂ ≤ P0 S K₁ := fun S K₁ K₂ hK ↦ by
    dsimp only [P0]; split_ifs <;> first | (norm_num; done) | omega
  have hopt1 := algo0SearchGeneral_eq_argmin_totalCost 1 (fun S ↦ (hbd S 1).1)
    (fun S ↦ (hbd S 1).2) (hantiS 1) 2 zero_le_one zero_le_one (by norm_num) zero_lt_one
    (Cu := 1) (Cd := 100) (Ca := 1)
  have hTC_k1 : ∀ S, generalTotalCost P0 1 1 100 1 2 S 1 =
      if S = 0 then 102 else (S : ℝ) + 159 / 20 := fun S ↦ by
    dsimp only [generalTotalCost, generalLowerBound, P0]
    by_cases h0 : S = 0 <;> simp [h0] <;> ring
  have hres1 : algo0SearchGeneral P0 1 1 100 1 2 1 = (1, 179 / 20) := by
    have h1 := hopt1.1; have hle := hopt1.2 1; rw [hTC_k1] at h1 hle
    simp only [one_ne_zero, ↓reduceIte, Nat.cast_one] at hle
    have hS1 : (algo0SearchGeneral P0 1 1 100 1 2 1).1 = 1 := by
      by_cases h0 : (algo0SearchGeneral P0 1 1 100 1 2 1).1 = 0
      · simp [h0] at h1; linarith
      · simp [h0] at h1
        have hle_nat : (algo0SearchGeneral P0 1 1 100 1 2 1).1 ≤ 1 := by
          exact_mod_cast (by linarith : ((algo0SearchGeneral P0 1 1 100 1 2 1).1 : ℝ) ≤ (1 : ℝ))
        exact le_antisymm hle_nat (Nat.pos_of_ne_zero h0)
    exact Prod.ext hS1 (by rw [h1, hS1]; norm_num)
  have hopt2 := algo0SearchGeneral_eq_argmin_totalCost 2 (fun S ↦ (hbd S 2).1)
    (fun S ↦ (hbd S 2).2) (hantiS 2) 2 zero_le_one zero_le_one (by norm_num) zero_lt_one
    (Cu := 1) (Cd := 100) (Ca := 1)
  have hTC_k2 : ∀ S, generalTotalCost P0 1 1 100 1 2 S 2 =
      if S = 0 then 104 else if S ≤ 4 then (S : ℝ) + 199 / 20 else (S : ℝ) + 5 := fun S ↦ by
    dsimp only [generalTotalCost, generalLowerBound, P0]
    by_cases h0 : S = 0 <;> by_cases h4 : S ≤ 4 <;> simp [h0, h4] <;> ring
  have hres2 : algo0SearchGeneral P0 1 1 100 1 2 2 = (5, 10) := by
    have h1 := hopt2.1; have hle := hopt2.2 5; rw [hTC_k2] at h1 hle
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show ¬ 5 ≤ 4 by omega, Nat.cast_ofNat] at hle
    have hS2 : (algo0SearchGeneral P0 1 1 100 1 2 2).1 = 5 := by
      by_cases h0 : (algo0SearchGeneral P0 1 1 100 1 2 2).1 = 0
      · simp [h0] at h1; linarith
      · by_cases h4 : (algo0SearchGeneral P0 1 1 100 1 2 2).1 ≤ 4
        · simp [h0, h4] at h1
          have h1le : (1 : ℝ) ≤ ((algo0SearchGeneral P0 1 1 100 1 2 2).1 : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero h0
          linarith
        · simp [h0, h4] at h1
          have hle_nat : (algo0SearchGeneral P0 1 1 100 1 2 2).1 ≤ 5 := by
            exact_mod_cast (by linarith :
              ((algo0SearchGeneral P0 1 1 100 1 2 2).1 : ℝ) ≤ (5 : ℝ))
          omega
    exact Prod.ext hS2 (by rw [h1, hS2]; norm_num)
  have hsearch : ∀ fuel ≥ 1, algo1LiteralSearch P0 1 1 100 1 2 fuel = (1, 1, 179 / 20) := by
    intro fuel hfuel
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    dsimp only [algo1LiteralSearch, algo1LiteralLoop]; rw [hres1, hres2]
    have hLB52 : generalLowerBound P0 1 1 1 2 5 2 = 10 := by
      dsimp only [generalLowerBound, P0]; norm_num
    simp only [hLB52, show ¬ (10 : ℝ) < 179 / 20 by norm_num, ↓reduceIte]
  have hTC13 : generalTotalCost P0 1 1 100 1 2 1 3 = 8 := by
    dsimp only [generalTotalCost, generalLowerBound, P0]; norm_num
  refine ⟨hbd, hantiS, hantiK, hsearch, hTC13, ?_⟩
  rw [hsearch 10 (by omega), hTC13]; norm_num

end Algo1Errata

/-! ### 4. Repaired Algorithm 2: Global Optimality Over `(S, K)` -/

section RepairedAlgorithm1

/-- Fuel-bounded branch-and-bound loop for Algorithm 2 using the valid
uniform capacity lower bound `Cw * K` (`Paper.tex:505-508` repaired). -/
def algo1RepairedLoop (P0 : ℕ → ℕ → ℝ) (corrRate Cu Cd Ca Cw : ℝ) (K : ℕ)
    (sBest kBest : ℕ) (tcMin : ℝ) : ℕ → ℕ × ℕ × ℝ
  | 0 => (sBest, kBest, tcMin)
  | fuel + 1 =>
      let K' := K + 1
      let res := algo0SearchGeneral P0 corrRate Cu Cd Ca Cw K'
      let sBest' := if res.2 < tcMin then res.1 else sBest
      let kBest' := if res.2 < tcMin then K' else kBest
      let tcMin' := if res.2 < tcMin then res.2 else tcMin
      if Cw * (K' + 1 : ℕ) < tcMin' then
        algo1RepairedLoop P0 corrRate Cu Cd Ca Cw K' sBest' kBest' tcMin' fuel
      else (sBest', kBest', tcMin')

/-- Repaired Algorithm 2 searching globally over `(S, K)` (`1 ≤ K`). -/
def algo1RepairedSearchGeneral (P0 : ℕ → ℕ → ℝ) (corrRate Cu Cd Ca Cw : ℝ) : ℕ × ℕ × ℝ :=
  let res1 := algo0SearchGeneral P0 corrRate Cu Cd Ca Cw 1
  algo1RepairedLoop P0 corrRate Cu Cd Ca Cw 1 res1.1 1 res1.2 (Nat.ceil (res1.2 / Cw) + 1)

/-- Definitional unfolding of `algo1RepairedSearchGeneral`. -/
lemma algo1RepairedSearchGeneral_def (P0 : ℕ → ℕ → ℝ) (corrRate Cu Cd Ca Cw : ℝ) :
    algo1RepairedSearchGeneral P0 corrRate Cu Cd Ca Cw =
      let res1 := algo0SearchGeneral P0 corrRate Cu Cd Ca Cw 1
      algo1RepairedLoop P0 corrRate Cu Cd Ca Cw 1 res1.1 1 res1.2
        (Nat.ceil (res1.2 / Cw) + 1) := by rfl

/-- Repaired Algorithm 2 for the single-capital-good MIPP objective. -/
def algo1RepairedSearch (μX : Measure ℝ) (τ μr Cu Cd Ca Cw : ℝ) : ℕ × ℕ × ℝ :=
  algo1RepairedSearchGeneral (fun s k ↦ singleGoodStationaryProb μX τ μr s k 0)
    (correctiveFailureRate μX τ) Cu Cd Ca Cw

/-- Definitional unfolding of `algo1RepairedSearch`. -/
lemma algo1RepairedSearch_def (μX : Measure ℝ) (τ μr Cu Cd Ca Cw : ℝ) :
    algo1RepairedSearch μX τ μr Cu Cd Ca Cw =
      algo1RepairedSearchGeneral (fun s k ↦ singleGoodStationaryProb μX τ μr s k 0)
        (correctiveFailureRate μX τ) Cu Cd Ca Cw := by rfl

/-- Pointwise evaluation of `algo1RepairedSearch`. -/
@[simp, grind =]
lemma algo1RepairedSearch_apply (μX : Measure ℝ) (τ μr Cu Cd Ca Cw : ℝ) :
    algo1RepairedSearch μX τ μr Cu Cd Ca Cw =
      algo1RepairedSearchGeneral (fun s k ↦ singleGoodStationaryProb μX τ μr s k 0)
        (correctiveFailureRate μX τ) Cu Cd Ca Cw := by rfl

private lemma algo1RepairedLoop_sound {P0 : ℕ → ℕ → ℝ}
    (hP0_nn : ∀ S K, 1 ≤ K → 0 ≤ P0 S K) (hP0_le : ∀ S K, 1 ≤ K → P0 S K ≤ 1)
    (hP0_anti : ∀ K, 1 ≤ K → ∀ S₁ S₂, S₁ ≤ S₂ → P0 S₂ K ≤ P0 S₁ K)
    {corrRate Cu Cd Ca Cw : ℝ} (hcorr : 0 ≤ corrRate) (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd)
    (hCa : 0 < Ca) (hCw : 0 < Cw) :
    ∀ fuel K sBest kBest tcMin, 1 ≤ kBest →
      tcMin = generalTotalCost P0 corrRate Cu Cd Ca Cw sBest kBest →
      (∀ S k, 1 ≤ k → k ≤ K → tcMin ≤ generalTotalCost P0 corrRate Cu Cd Ca Cw S k) →
      tcMin ≤ Cw * ((K + 1 + fuel : ℕ) : ℝ) →
      let res := algo1RepairedLoop P0 corrRate Cu Cd Ca Cw K sBest kBest tcMin fuel
      1 ≤ res.2.1 ∧ res.2.2 = generalTotalCost P0 corrRate Cu Cd Ca Cw res.1 res.2.1 ∧
      ∀ S k : ℕ, 1 ≤ k → res.2.2 ≤ generalTotalCost P0 corrRate Cu Cd Ca Cw S k
  | 0, K, sBest, kBest, tcMin, hkBest, hEq, hPrev, hTail => ⟨hkBest, hEq, fun S k hk ↦ by
      by_cases hkK : k ≤ K
      · exact hPrev S k hk hkK
      · have hlin : Cw * ((K + 1 + 0 : ℕ) : ℝ) ≤ Cw * (k : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hCw.le
        have hCost := generalTotalCost_ge_linear (hP0_nn S k hk) (hP0_le S k hk) Cw hcorr hCu hCd
          (Ca := Ca)
        have hCaS : 0 ≤ Ca * (S : ℝ) := mul_nonneg hCa.le (Nat.cast_nonneg S)
        exact hTail.trans (hlin.trans (by linarith))⟩
  | fuel + 1, K, sBest, kBest, tcMin, hkBest, hEq, hPrev, hTail => by
      dsimp only [algo1RepairedLoop]
      let K' := K + 1; have hK' : 1 ≤ K' := by omega
      let res := algo0SearchGeneral P0 corrRate Cu Cd Ca Cw K'
      have hopt := algo0SearchGeneral_eq_argmin_totalCost K' (fun S ↦ hP0_nn S K' hK')
        (fun S ↦ hP0_le S K' hK') (hP0_anti K' hK') Cw hcorr hCu hCd hCa
      let sBest' := if res.2 < tcMin then res.1 else sBest
      let kBest' := if res.2 < tcMin then K' else kBest
      let tcMin' := if res.2 < tcMin then res.2 else tcMin
      have hupd : 1 ≤ kBest' ∧ tcMin' = generalTotalCost P0 corrRate Cu Cd Ca Cw sBest' kBest' ∧
          tcMin' ≤ tcMin ∧ tcMin' ≤ res.2 := by
        dsimp only [sBest', kBest', tcMin']; split_ifs with h
        exacts [⟨hK', hopt.1, h.le, le_rfl⟩, ⟨hkBest, hEq, le_rfl, le_of_not_gt h⟩]
      have hPrev' : ∀ S k, 1 ≤ k → k ≤ K' →
          tcMin' ≤ generalTotalCost P0 corrRate Cu Cd Ca Cw S k := fun S k hk hkK' ↦ by
        rcases Nat.le_succ_iff.mp hkK' with hkK | rfl
        exacts [hupd.2.2.1.trans (hPrev S k hk hkK), hupd.2.2.2.trans (hopt.2 S)]
      by_cases hcont : Cw * (K' + 1 : ℕ) < tcMin'
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcont hnot]
        exact algo1RepairedLoop_sound hP0_nn hP0_le hP0_anti hcorr hCu hCd hCa hCw fuel K' sBest'
          kBest' tcMin' hupd.1 hupd.2.1 hPrev'
          (by rw [show K' + 1 + fuel = K + 1 + (fuel + 1) by omega]; exact hupd.2.2.1.trans hTail)
      · rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hcont]
        refine ⟨hupd.1, hupd.2.1, fun S k hk ↦ ?_⟩
        by_cases hkK' : k ≤ K'
        · exact hPrev' S k hk hkK'
        · have hlin : Cw * ((K' + 1 : ℕ) : ℝ) ≤ Cw * (k : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hCw.le
          have hCost := generalTotalCost_ge_linear (hP0_nn S k hk) (hP0_le S k hk) Cw hcorr hCu
            hCd (Ca := Ca)
          have hCaS : 0 ≤ Ca * (S : ℝ) := mul_nonneg hCa.le (Nat.cast_nonneg S)
          exact (le_of_not_gt hcont).trans (hlin.trans (by linarith))

/-- Exact global optimality of `algo1RepairedSearchGeneral` over all `(S, K)` with `1 ≤ K`. -/
theorem algo1RepairedSearchGeneral_eq_argmin_totalCost {P0 : ℕ → ℕ → ℝ}
    (hP0_nn : ∀ S K, 1 ≤ K → 0 ≤ P0 S K) (hP0_le : ∀ S K, 1 ≤ K → P0 S K ≤ 1)
    (hP0_anti : ∀ K, 1 ≤ K → ∀ S₁ S₂, S₁ ≤ S₂ → P0 S₂ K ≤ P0 S₁ K)
    {corrRate Cu Cd Ca Cw : ℝ} (hcorr : 0 ≤ corrRate) (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd)
    (hCa : 0 < Ca) (hCw : 0 < Cw) :
    let res := algo1RepairedSearchGeneral P0 corrRate Cu Cd Ca Cw
    1 ≤ res.2.1 ∧
    res.2.2 = generalTotalCost P0 corrRate Cu Cd Ca Cw res.1 res.2.1 ∧
    ∀ S K : ℕ, 1 ≤ K → res.2.2 ≤ generalTotalCost P0 corrRate Cu Cd Ca Cw S K := by
  let res1 := algo0SearchGeneral P0 corrRate Cu Cd Ca Cw 1
  have hopt1 := algo0SearchGeneral_eq_argmin_totalCost 1 (fun S ↦ hP0_nn S 1 le_rfl)
    (fun S ↦ hP0_le S 1 le_rfl) (hP0_anti 1 le_rfl) Cw hcorr hCu hCd hCa
  let fuel : ℕ := Nat.ceil (res1.2 / Cw) + 1
  have hTail : res1.2 ≤ Cw * ((1 + 1 + fuel : ℕ) : ℝ) := by
    have hle : res1.2 / Cw ≤ (1 + 1 + fuel : ℕ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    calc res1.2 = Cw * (res1.2 / Cw) := by field_simp [hCw.ne']
      _ ≤ Cw * ((1 + 1 + fuel : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hle hCw.le
  exact algo1RepairedLoop_sound hP0_nn hP0_le hP0_anti hcorr hCu hCd hCa hCw fuel 1 res1.1 1
    res1.2 le_rfl hopt1.1 (fun S k hk hk1 ↦ by rw [show k = 1 by omega]; exact hopt1.2 S) hTail

/-- Exact global optimality of the repaired Algorithm 2 (`algo1RepairedSearch`) over all
`(S, K)` with `1 ≤ K` (`0 < τ`, `0 < μr`, `0 ≤ Cu, Cd`, `0 < Ca, Cw`). -/
theorem algo1RepairedSearch_eq_argmin_totalCost {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr Cu Cd Ca Cw : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd) (hCa : 0 < Ca) (hCw : 0 < Cw) :
    let res := algo1RepairedSearch μX τ μr Cu Cd Ca Cw
    1 ≤ res.2.1 ∧
    res.2.2 = singleGoodTotalCost μX τ μr Cu Cd Ca Cw res.1 res.2.1 ∧
    ∀ S K : ℕ, 1 ≤ K → res.2.2 ≤ singleGoodTotalCost μX τ μr Cu Cd Ca Cw S K :=
  algo1RepairedSearchGeneral_eq_argmin_totalCost
    (P0 := fun s k ↦ singleGoodStationaryProb μX τ μr s k 0)
    (fun _ _ hK ↦ (singleGoodStationaryProb_zero_pos hsupp hτ hμr hK).le)
    (fun S _ hK ↦ singleGoodStationaryProb_zero_le_one hsupp hτ hμr S hK)
    (fun _ hK _ _ hs ↦ singleGoodStationaryProb_zero_antitone_S hsupp hτ hμr hK hs)
    (correctiveFailureRate_nonneg hsupp hτ) hCu hCd hCa hCw

end RepairedAlgorithm1

end Papers.arxiv_2308_12640

end
