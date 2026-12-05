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

public import PaperLib.Probability.Queueing.MG1Monotone
public import Papers.arxiv_2308_12640.AgeInstallation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Single-Capital-Good Cyclic Repair Queue and Stochastic Monotonicity

This module formalizes Section 3.1 and Section 3.2 of Kouki, Drent, Drent, and Babai,
*"Dedicated maintenance and repair shop control for spare parts networks"* (`arXiv:2308.12640v1`),
modeling the single-capital-good repair network as a finite-capacity state-dependent $M_n/GI/1/S$
queue with age-truncated installation time `ageTruncatedLaw μX τ` and cyclic repair arrival rates
`repairArrivalRate S K μr`:

1. **Cyclic arrival rates and stationary quantities**: `repairArrivalRate`, positivity,
   ample-capacity (`S ≤ K`) strict antitonicity, capacitated (`n + K ≤ S`) constant-rate
   plateau, monotonicity in `S` and `K`, `singleGoodStationaryProb`, `singleGoodResidualLaplace`,
   and `singleGoodMeanResidual`.
2. **Section 3.2.1 ample-capacity equations**: recursive residual LST, mean
   residual recursion, finite-capacity stationary distribution,
   nonnegativity, normalization, telescoped empty-queue probability, and throughput balance.
3. **Section 3.2.2 capacitated equations and errata counterexamples**: equal-rate derivative
   evaluation, higher-derivative chain, corrected `n = 1, 2` formulas, Lebesgue density
   correspondence, and compiling counterexamples
   to the `1 - F_n^*(\lambda)` index typo in `\label{eq5}` and sign/denominator slips in
   `\label{eq6}`.
4. **Lemma 2**: antitonicity of $P(0 \mid S, \tau, K)$ in both the
   turn-around stock `S` and repair capacity `K`, together with a concrete `expMeasure 1` witness.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_12640

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Cyclic Repair Arrival Rates and Steady-State Definitions -/

section CyclicQueue

/-- State-dependent repair arrival rate $\lambda_n = \mu_r \min(S - n, K)$ when $n$ spare
parts are in stock (including the operating component) in a single-capital-good cyclic network of
turn-around stock `S`, repair capacity `K`, and unit repair rate `μr`. -/
def repairArrivalRate (S K : ℕ) (μr : ℝ) (n : ℕ) : ℝ :=
  μr * (min (S - n) K : ℕ)

/-- Definitional unfolding of `repairArrivalRate`. -/
lemma repairArrivalRate_def (S K : ℕ) (μr : ℝ) (n : ℕ) :
    repairArrivalRate S K μr n = μr * (min (S - n) K : ℕ) := by rfl

/-- Pointwise evaluation of `repairArrivalRate`. -/
@[simp, grind =]
lemma repairArrivalRate_apply (S K : ℕ) (μr : ℝ) (n : ℕ) :
    repairArrivalRate S K μr n = μr * (min (S - n) K : ℕ) := by rfl

/-- Nonnegativity of `repairArrivalRate` when `0 ≤ μr`. -/
theorem repairArrivalRate_nonneg (S K : ℕ) {μr : ℝ} (hμr : 0 ≤ μr) (n : ℕ) :
    0 ≤ repairArrivalRate S K μr n := by
  rw [repairArrivalRate_apply]; exact mul_nonneg hμr (Nat.cast_nonneg _)

/-- Strict positivity of `repairArrivalRate` for `0 < μr`, `0 < K`, and `n < S`. -/
theorem repairArrivalRate_pos {S K : ℕ} {μr : ℝ} (hμr : 0 < μr) (hK : 0 < K) {n : ℕ}
    (hn : n < S) : 0 < repairArrivalRate S K μr n := by
  rw [repairArrivalRate_apply]
  exact mul_pos hμr (by exact_mod_cast lt_min (Nat.sub_pos_of_lt hn) hK)

/-- At full stock `n = S`, the repair shop is empty and `repairArrivalRate S K μr S = 0`. -/
theorem repairArrivalRate_self (S K : ℕ) (μr : ℝ) :
    repairArrivalRate S K μr S = 0 := by simp [repairArrivalRate_apply]

/-- For `S ≤ n`, `repairArrivalRate S K μr n = 0`. -/
theorem repairArrivalRate_of_le {S K : ℕ} (μr : ℝ) {n : ℕ} (hn : S ≤ n) :
    repairArrivalRate S K μr n = 0 := by
  rw [repairArrivalRate_apply, Nat.sub_eq_zero_of_le hn]; simp

/-- Ample-capacity simplification (`S ≤ K`): $\lambda_n = \mu_r (S - n)$. -/
theorem repairArrivalRate_ample {S K : ℕ} (hSK : S ≤ K) (μr : ℝ) (n : ℕ) :
    repairArrivalRate S K μr n = μr * (S - n : ℕ) := by
  rw [repairArrivalRate_apply, min_eq_left ((Nat.sub_le S n).trans hSK)]

/-- Capacitated plateau (`n + K ≤ S`): $\lambda_n = \mu_r K$. -/
theorem repairArrivalRate_capacitated {S K n : ℕ} (hnK : n + K ≤ S) (μr : ℝ) :
    repairArrivalRate S K μr n = μr * (K : ℕ) := by
  rw [repairArrivalRate_apply, min_eq_right (Nat.le_sub_of_add_le' hnK)]

/-- Monotonicity of `repairArrivalRate` in turn-around stock `S` when `0 ≤ μr`. -/
theorem repairArrivalRate_mono_S {S₁ S₂ K : ℕ} {μr : ℝ} (hμr : 0 ≤ μr) (hS : S₁ ≤ S₂) (n : ℕ) :
    repairArrivalRate S₁ K μr n ≤ repairArrivalRate S₂ K μr n := by
  rw [repairArrivalRate_apply, repairArrivalRate_apply]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast min_le_min (Nat.sub_le_sub_right hS n) le_rfl) hμr

/-- Monotonicity of `repairArrivalRate` in repair capacity `K` when `0 ≤ μr`. -/
theorem repairArrivalRate_mono_K {S K₁ K₂ : ℕ} {μr : ℝ} (hμr : 0 ≤ μr) (hK : K₁ ≤ K₂) (n : ℕ) :
    repairArrivalRate S K₁ μr n ≤ repairArrivalRate S K₂ μr n := by
  rw [repairArrivalRate_apply, repairArrivalRate_apply]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_min le_rfl hK) hμr

/-- Under ample capacity (`S ≤ K`), arrival rates strictly decrease on `0 ≤ i < j ≤ S`, so
off-diagonal singularities $s = \lambda_n$ never occur when evaluating $F_{n-1}^*(\lambda_m)$ for
$m > n$. -/
theorem repairArrivalRate_strictAnti_ample {S K : ℕ} {μr : ℝ} (hμr : 0 < μr) (hSK : S ≤ K)
    {i j : ℕ} (hij : i < j) (hj : j ≤ S) :
    repairArrivalRate S K μr j < repairArrivalRate S K μr i := by
  rw [repairArrivalRate_ample hSK, repairArrivalRate_ample hSK]
  exact mul_lt_mul_of_pos_left
    (by exact_mod_cast Nat.sub_lt_sub_left (hij.trans_le hj) hij) hμr

/-- Stationary queue-length probability $P(n \mid S, \tau, K)$ for the single-capital-good cyclic
repair network. -/
def singleGoodStationaryProb (μX : Measure ℝ) (τ μr : ℝ) (S K n : ℕ) : ℝ :=
  mnG1StationaryProb (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) S n

/-- Definitional unfolding of `singleGoodStationaryProb`. -/
lemma singleGoodStationaryProb_def (μX : Measure ℝ) (τ μr : ℝ) (S K n : ℕ) :
    singleGoodStationaryProb μX τ μr S K n =
      mnG1StationaryProb (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) S n := by rfl

/-- Pointwise evaluation of `singleGoodStationaryProb`. -/
@[simp, grind =]
lemma singleGoodStationaryProb_apply (μX : Measure ℝ) (τ μr : ℝ) (S K n : ℕ) :
    singleGoodStationaryProb μX τ μr S K n =
      mnG1StationaryProb (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) S n := by rfl

/-- Conditional residual installation-time Laplace–Stieltjes transform $F_n^*(s)$ for the
single-capital-good cyclic repair queue. -/
def singleGoodResidualLaplace (μX : Measure ℝ) (τ μr : ℝ) (S K n : ℕ) (s : ℝ) : ℝ :=
  mnG1ResidualLaplace (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) n s

/-- Definitional unfolding of `singleGoodResidualLaplace`. -/
lemma singleGoodResidualLaplace_def (μX : Measure ℝ) (τ μr : ℝ) (S K n : ℕ) :
    singleGoodResidualLaplace μX τ μr S K n =
      mnG1ResidualLaplace (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) n := by rfl

/-- Pointwise evaluation of `singleGoodResidualLaplace`. -/
@[simp, grind =]
lemma singleGoodResidualLaplace_apply (μX : Measure ℝ) (τ μr : ℝ) (S K n : ℕ) (s : ℝ) :
    singleGoodResidualLaplace μX τ μr S K n s =
      mnG1ResidualLaplace (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) n s := by rfl

/-- Conditional mean residual installation time $R(n) = \mathbb{E}[R_n]$ for the
single-capital-good cyclic repair queue. -/
def singleGoodMeanResidual (μX : Measure ℝ) (τ μr : ℝ) (S K n : ℕ) : ℝ :=
  mnG1MeanResidual (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) n

/-- Definitional unfolding of `singleGoodMeanResidual`. -/
lemma singleGoodMeanResidual_def (μX : Measure ℝ) (τ μr : ℝ) (S K n : ℕ) :
    singleGoodMeanResidual μX τ μr S K n =
      mnG1MeanResidual (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) n := by rfl

/-- Pointwise evaluation of `singleGoodMeanResidual`. -/
@[simp, grind =]
lemma singleGoodMeanResidual_apply (μX : Measure ℝ) (τ μr : ℝ) (S K n : ℕ) :
    singleGoodMeanResidual μX τ μr S K n =
      mnG1MeanResidual (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) n := by rfl

/-- Mean installation time under `ageTruncatedLaw μX τ` equals `meanInstallationTime μX τ`. -/
theorem integral_id_ageTruncatedLaw_eq_meanInstallationTime (μX : Measure ℝ) (τ : ℝ) :
    (∫ x, x ∂(ageTruncatedLaw μX τ)) = meanInstallationTime μX τ :=
  (meanInstallationTime_apply μX τ).symm

/-- Mean installation time under `ageTruncatedLaw μX τ` equals
$\int_0^\tau (1 - F(x))\,\mathrm{d}x$. -/
theorem integral_id_ageTruncatedLaw_eq_integral_one_sub_cdf {μX : Measure ℝ}
    [IsProbabilityMeasure μX] (hsupp : μX (Set.Iic 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ x, x ∂(ageTruncatedLaw μX τ)) = ∫ x in (0 : ℝ)..τ, (1 - cdf μX x) := by
  rw [integral_id_ageTruncatedLaw_eq_meanInstallationTime,
    meanInstallationTime_eq_integral_one_sub_cdf
      (measure_mono_null Set.Iio_subset_Iic_self hsupp) hτ]

private lemma repairArrivalRate_pos_Icc {S K : ℕ} {μr : ℝ} (hμr : 0 < μr) (hK : 0 < K)
    {m : ℕ} (hm : m < S) : ∀ k ∈ Finset.Icc 1 m, 0 < repairArrivalRate S K μr k := fun _ hk ↦
  repairArrivalRate_pos hμr hK ((Finset.mem_Icc.mp hk).2.trans_lt hm)

private lemma repairArrivalRate_pos_range {S K : ℕ} {μr : ℝ} (hμr : 0 < μr) (hK : 0 < K) :
    ∀ k ∈ Finset.range S, 0 < repairArrivalRate S K μr k := fun _ hk ↦
  repairArrivalRate_pos hμr hK (Finset.mem_range.mp hk)

end CyclicQueue

/-! ### 2. Section 3.2.1 Ample-Capacity Equations -/

section Section321

/-- Base case $n = 0$ of Equation `\eqref{eq1}`: $F_0^*(s) = G^*(s)$. -/
theorem singleGoodResidualLaplace_zero (μX : Measure ℝ) (τ μr : ℝ) (S K : ℕ) (s : ℝ) :
    singleGoodResidualLaplace μX τ μr S K 0 s = serviceLaplace (ageTruncatedLaw μX τ) s := by
  rw [singleGoodResidualLaplace_apply, mnG1ResidualLaplace_zero]

/-- Recursive step $n \ge 1$ of Equation `\eqref{eq1}` (and the off-diagonal case of
`\eqref{eq10}`) for $s \ne \lambda_{n+1}$. -/
theorem singleGoodResidualLaplace_eq_of_ne {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K n : ℕ} (hK : 0 < K) (hn : n + 1 < S) {s : ℝ} (hs : 0 ≤ s)
    (hne : s ≠ repairArrivalRate S K μr (n + 1)) :
    singleGoodResidualLaplace μX τ μr S K (n + 1) s =
      (repairArrivalRate S K μr (n + 1) / (s - repairArrivalRate S K μr (n + 1))) *
        (serviceLaplace (ageTruncatedLaw μX τ) (repairArrivalRate S K μr (n + 1)) *
            (1 - singleGoodResidualLaplace μX τ μr S K n s) /
            (1 - singleGoodResidualLaplace μX τ μr S K n (repairArrivalRate S K μr (n + 1))) -
          serviceLaplace (ageTruncatedLaw μX τ) s) := by
  simpa only [singleGoodResidualLaplace_apply] using mnG1ResidualLaplace_succ_of_ne
    (ageTruncatedLaw_Iic_zero hsupp hτ) (repairArrivalRate_pos_Icc hμr hK hn) hs hne

/-- In the ample-capacity regime `S ≤ K`, evaluating $F_{n+1}^*(\lambda_m)$ at any strictly
higher stock level `n + 1 < m ≤ S` automatically satisfies the off-diagonal recursion
`\eqref{eq1}`. -/
theorem singleGoodResidualLaplace_ample_of_lt {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K n m : ℕ} (hK : 0 < K) (hSK : S ≤ K) (hnm : n + 1 < m) (hm : m ≤ S) :
    singleGoodResidualLaplace μX τ μr S K (n + 1) (repairArrivalRate S K μr m) =
      (repairArrivalRate S K μr (n + 1) /
          (repairArrivalRate S K μr m - repairArrivalRate S K μr (n + 1))) *
        (serviceLaplace (ageTruncatedLaw μX τ) (repairArrivalRate S K μr (n + 1)) *
            (1 - singleGoodResidualLaplace μX τ μr S K n (repairArrivalRate S K μr m)) /
            (1 - singleGoodResidualLaplace μX τ μr S K n (repairArrivalRate S K μr (n + 1))) -
          serviceLaplace (ageTruncatedLaw μX τ) (repairArrivalRate S K μr m)) :=
  singleGoodResidualLaplace_eq_of_ne hsupp hτ hμr hK (hnm.trans_le hm)
    (repairArrivalRate_nonneg S K hμr.le m) (repairArrivalRate_strictAnti_ample hμr hSK hnm hm).ne

/-- At $n = 0$, the conditional mean residual installation time equals $1/\mu$. -/
theorem singleGoodMeanResidual_zero (μX : Measure ℝ) (τ μr : ℝ) (S K : ℕ) :
    singleGoodMeanResidual μX τ μr S K 0 = meanInstallationTime μX τ := by
  rw [singleGoodMeanResidual_apply, mnG1MeanResidual_zero,
    integral_id_ageTruncatedLaw_eq_meanInstallationTime]

/-- Equation `\eqref{eq2}` for $n = 1$:
$R(1) = \frac{1/\mu}{1 - G^*(\lambda_1)} - \frac{1}{\lambda_1}$. -/
theorem singleGoodMeanResidual_one {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K : ℕ} (hK : 0 < K) (hS : 1 < S) :
    singleGoodMeanResidual μX τ μr S K 1 =
      meanInstallationTime μX τ /
          (1 - serviceLaplace (ageTruncatedLaw μX τ) (repairArrivalRate S K μr 1)) -
        1 / repairArrivalRate S K μr 1 := by
  rw [singleGoodMeanResidual_apply, mnG1MeanResidual_one (ageTruncatedLaw_Iic_zero hsupp hτ)
      (integrable_id_ageTruncatedLaw hsupp hτ.le) (repairArrivalRate_pos hμr hK hS),
    integral_id_ageTruncatedLaw_eq_meanInstallationTime]

/-- Integral form of Equation `\eqref{eq2}` for $n = 1$ with
$1/\mu = \int_0^\tau (1 - F(x))\,\mathrm{d}x$. -/
theorem singleGoodMeanResidual_one_eq_integral {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K : ℕ} (hK : 0 < K) (hS : 1 < S) :
    singleGoodMeanResidual μX τ μr S K 1 =
      (∫ x in (0 : ℝ)..τ, (1 - cdf μX x)) /
          (1 - serviceLaplace (ageTruncatedLaw μX τ) (repairArrivalRate S K μr 1)) -
        1 / repairArrivalRate S K μr 1 := by
  rw [singleGoodMeanResidual_one hsupp hτ hμr hK hS,
    ← integral_id_ageTruncatedLaw_eq_meanInstallationTime,
    integral_id_ageTruncatedLaw_eq_integral_one_sub_cdf hsupp hτ.le]

/-- Recursive step $n + 1$ of Equation `\eqref{eq2}`:
$R(n + 1) = \frac{G^*(\lambda_{n+1}) R(n)}{1 - F_n^*(\lambda_{n+1})} -
\frac{1}{\lambda_{n+1}} + \frac{1}{\mu}$. -/
theorem singleGoodMeanResidual_succ {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K n : ℕ} (hK : 0 < K) (hn : n + 1 < S) :
    singleGoodMeanResidual μX τ μr S K (n + 1) =
      serviceLaplace (ageTruncatedLaw μX τ) (repairArrivalRate S K μr (n + 1)) *
            singleGoodMeanResidual μX τ μr S K n /
          (1 - singleGoodResidualLaplace μX τ μr S K n (repairArrivalRate S K μr (n + 1))) -
        1 / repairArrivalRate S K μr (n + 1) + meanInstallationTime μX τ := by
  rw [singleGoodMeanResidual_apply, mnG1MeanResidual_succ (ageTruncatedLaw_Iic_zero hsupp hτ)
      (integrable_id_ageTruncatedLaw hsupp hτ.le) (repairArrivalRate_pos_Icc hμr hK hn),
    integral_id_ageTruncatedLaw_eq_meanInstallationTime]; rfl

/-- Equation `\eqref{eq4}` at $n = 0$ for $2 \le S$ (Abouee-Mehrizi and Baron 2016,
Corollary 4). -/
theorem singleGoodStationaryProb_zero_eq_aboueeMehrizi {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K : ℕ} (hK : 0 < K) (hS : 2 ≤ S) :
    singleGoodStationaryProb μX τ μr S K 0 =
      (1 + (1 + repairArrivalRate S K μr (S - 1) *
              singleGoodMeanResidual μX τ μr S K (S - 1)) *
            (repairArrivalRate S K μr 0 / repairArrivalRate S K μr (S - 1)) *
            mnG1LevelProd (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) (S - 1) +
          ∑ j ∈ Finset.Icc 1 (S - 2),
            (repairArrivalRate S K μr 0 / repairArrivalRate S K μr j) *
              mnG1LevelProd (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) j)⁻¹ := by
  simpa only [singleGoodStationaryProb_apply, singleGoodMeanResidual_apply] using
    mnG1StationaryProb_zero_eq_aboueeMehrizi (ageTruncatedLaw_Iic_zero hsupp hτ)
      (integrable_id_ageTruncatedLaw hsupp hτ.le) hS (repairArrivalRate_pos_range hμr hK)

/-- Equation `\eqref{eq4}` for $1 \le n \le S - 1$. -/
theorem singleGoodStationaryProb_of_pos_lt (μX : Measure ℝ) (τ μr : ℝ)
    {S K n : ℕ} (hn0 : 0 < n) (hnS : n < S) :
    singleGoodStationaryProb μX τ μr S K n =
      (repairArrivalRate S K μr 0 * singleGoodStationaryProb μX τ μr S K 0 /
          repairArrivalRate S K μr n) *
        mnG1LevelProd (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) n :=
  mnG1StationaryProb_of_pos_lt (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) hn0 hnS

/-- Equation `\eqref{eq4}` for $n = S$: $P(S \mid S, \tau, K) = 1 - \sum_{j=0}^{S-1} P(j)$. -/
theorem singleGoodStationaryProb_top (μX : Measure ℝ) (τ μr : ℝ) (S K : ℕ) :
    singleGoodStationaryProb μX τ μr S K S =
      1 - ∑ j ∈ Finset.range S, singleGoodStationaryProb μX τ μr S K j := by
  have hsum := sum_mnG1StationaryProb (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) S
  rw [Finset.sum_range_succ] at hsum; simp only [singleGoodStationaryProb_apply]; linarith

/-- Strict positivity of the empty-queue stationary probability $P(0 \mid S, \tau, K) > 0$. -/
theorem singleGoodStationaryProb_zero_pos {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K : ℕ} (hK : 0 < K) : 0 < singleGoodStationaryProb μX τ μr S K 0 :=
  mnG1StationaryProb_zero_pos (ageTruncatedLaw_Iic_zero hsupp hτ)
    (repairArrivalRate_pos_range hμr hK)

/-- Nonnegativity of every stationary probability $P(n \mid S, \tau, K) \ge 0$. -/
theorem singleGoodStationaryProb_nonneg {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K : ℕ} (hK : 0 < K) (n : ℕ) : 0 ≤ singleGoodStationaryProb μX τ μr S K n :=
  mnG1StationaryProb_nonneg (ageTruncatedLaw_Iic_zero hsupp hτ)
    (integrable_id_ageTruncatedLaw hsupp hτ.le) (repairArrivalRate_pos_range hμr hK) n

/-- Normalization of the stationary distribution: $\sum_{n=0}^S P(n \mid S, \tau, K) = 1$. -/
theorem sum_singleGoodStationaryProb (μX : Measure ℝ) (τ μr : ℝ) (S K : ℕ) :
    ∑ n ∈ Finset.range (S + 1), singleGoodStationaryProb μX τ μr S K n = 1 :=
  sum_mnG1StationaryProb (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) S

/-- Telescoped empty-queue formula used in the proof of Lemma 2 (`Paper.tex:432-433`) for
$2 \le S$. -/
theorem singleGoodStationaryProb_zero_eq_telescoped {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K : ℕ} (hK : 0 < K) (hS : 2 ≤ S) :
    singleGoodStationaryProb μX τ μr S K 0 =
      (1 + repairArrivalRate S K μr 0 * meanInstallationTime μX τ /
            serviceLaplace (ageTruncatedLaw μX τ) (repairArrivalRate S K μr 1) +
          repairArrivalRate S K μr 0 * meanInstallationTime μX τ *
            ∑ k ∈ Finset.Icc 2 (S - 1),
              mnG1LevelProd (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) k)⁻¹ := by
  rw [singleGoodStationaryProb_apply,
    mnG1StationaryProb_zero_eq_telescoped (ageTruncatedLaw_Iic_zero hsupp hτ) hS
      (repairArrivalRate_pos hμr hK (by omega)),
    integral_id_ageTruncatedLaw_eq_meanInstallationTime]

/-- Rate-balance throughput law used in the proof of Lemma 2 (`Paper.tex:437`):
$\frac{1}{\mu} \sum_{j=0}^{S-1} \lambda_j P(j \mid S, \tau, K) = 1 - P(0 \mid S, \tau, K)$. -/
theorem sum_mul_singleGoodStationaryProb_eq_throughput {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K : ℕ} (hK : 0 < K) :
    meanInstallationTime μX τ *
        ∑ j ∈ Finset.range S,
          repairArrivalRate S K μr j * singleGoodStationaryProb μX τ μr S K j =
      1 - singleGoodStationaryProb μX τ μr S K 0 := by
  rw [← integral_id_ageTruncatedLaw_eq_meanInstallationTime]
  exact sum_mul_mnG1StationaryProb_eq_throughput (ageTruncatedLaw_Iic_zero hsupp hτ)
    (repairArrivalRate_pos_range hμr hK)

/-- Multiplicative form of throughput conservation (`Paper.tex:437`):
$\sum_{j=0}^{S-1} \lambda_j P(j \mid S, \tau, K) = \mu(1 - P(0 \mid S, \tau, K))$. -/
theorem sum_mul_singleGoodStationaryProb_eq_rate_mul {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K : ℕ} (hK : 0 < K) :
    ∑ j ∈ Finset.range S,
        repairArrivalRate S K μr j * singleGoodStationaryProb μX τ μr S K j =
      installationRate μX τ * (1 - singleGoodStationaryProb μX τ μr S K 0) := by
  have hpos := (meanInstallationTime_pos hsupp hτ).1
  rw [installationRate_apply, ← sum_mul_singleGoodStationaryProb_eq_throughput hsupp hτ hμr hK]
  field_simp [hpos.ne']

end Section321

/-! ### 3. Section 3.2.2 Capacitated Equations and Eq (5) Counterexample -/

section Section322

/-- Equal-rate case of Equation `\eqref{eq10}` (`Paper.tex:402`) in the capacitated plateau
`n + 1 + K ≤ S`, where $\lambda_1 = \dots = \lambda_{n+1} = K \mu_r$. -/
theorem singleGoodResidualLaplace_capacitated_self {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K n : ℕ} (hK : 0 < K) (hcap : n + 1 + K ≤ S) :
    singleGoodResidualLaplace μX τ μr S K (n + 1) (μr * (K : ℕ)) =
      ((μr * (K : ℕ)) /
          (1 - singleGoodResidualLaplace μX τ μr S K n (μr * (K : ℕ)))) *
        (-serviceLaplace (ageTruncatedLaw μX τ) (μr * (K : ℕ)) *
            deriv (singleGoodResidualLaplace μX τ μr S K n) (μr * (K : ℕ)) +
          deriv (serviceLaplace (ageTruncatedLaw μX τ)) (μr * (K : ℕ)) *
            (singleGoodResidualLaplace μX τ μr S K n (μr * (K : ℕ)) - 1)) := by
  have hself := mnG1ResidualLaplace_succ_self (ageTruncatedLaw_Iic_zero hsupp hτ)
    (repairArrivalRate_pos_Icc hμr hK (by omega : n + 1 < S))
  rw [repairArrivalRate_capacitated hcap μr] at hself
  simpa only [singleGoodResidualLaplace_def, singleGoodResidualLaplace_apply] using hself

/-- Higher-order equal-rate derivative chain (`Paper.tex:390-394`) for `n + 1 + K ≤ S` at
$s = K \mu_r$. -/
theorem iteratedDeriv_singleGoodResidualLaplace_capacitated_self {μX : Measure ℝ}
    [IsProbabilityMeasure μX] (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ)
    (hμr : 0 < μr) {S K n : ℕ} (hK : 0 < K) (hcap : n + 1 + K ≤ S) (k : ℕ) :
    iteratedDeriv k (singleGoodResidualLaplace μX τ μr S K (n + 1)) (μr * (K : ℕ)) =
      ((μr * (K : ℕ)) /
          (1 - singleGoodResidualLaplace μX τ μr S K n (μr * (K : ℕ)))) *
        (1 / ((k : ℝ) + 1)) *
        (-serviceLaplace (ageTruncatedLaw μX τ) (μr * (K : ℕ)) *
            iteratedDeriv (k + 1) (singleGoodResidualLaplace μX τ μr S K n) (μr * (K : ℕ)) +
          iteratedDeriv (k + 1) (serviceLaplace (ageTruncatedLaw μX τ)) (μr * (K : ℕ)) *
            (singleGoodResidualLaplace μX τ μr S K n (μr * (K : ℕ)) - 1)) := by
  have hchain := iteratedDeriv_mnG1ResidualLaplace_succ_self (ageTruncatedLaw_Iic_zero hsupp hτ)
    (repairArrivalRate_pos_Icc hμr hK (by omega : n + 1 < S)) k
  rw [repairArrivalRate_capacitated hcap μr] at hchain
  simpa only [singleGoodResidualLaplace_def, singleGoodResidualLaplace_apply] using hchain

/-- Base step ($n = 1$) of the higher-derivative chain (`Paper.tex:393`), where $F_0^* = G^*$
collapses the numerator to $-(G^*)^{(k+1)}(K\mu_r)$. -/
theorem iteratedDeriv_singleGoodResidualLaplace_capacitated_one {μX : Measure ℝ}
    [IsProbabilityMeasure μX] (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ)
    (hμr : 0 < μr) {S K : ℕ} (hK : 0 < K) (hcap : 1 + K ≤ S) (k : ℕ) :
    iteratedDeriv k (singleGoodResidualLaplace μX τ μr S K 1) (μr * (K : ℕ)) =
      -((μr * (K : ℕ)) / (1 - serviceLaplace (ageTruncatedLaw μX τ) (μr * (K : ℕ)))) *
        (1 / ((k : ℝ) + 1)) *
        iteratedDeriv (k + 1) (serviceLaplace (ageTruncatedLaw μX τ)) (μr * (K : ℕ)) := by
  have hchain := iteratedDeriv_singleGoodResidualLaplace_capacitated_self hsupp hτ hμr hK
    (by omega : 0 + 1 + K ≤ S) k
  have hF0 : singleGoodResidualLaplace μX τ μr S K 0 = serviceLaplace (ageTruncatedLaw μX τ) :=
    funext (singleGoodResidualLaplace_zero μX τ μr S K)
  rw [hchain, hF0]; ring

/-- Repaired $n = 1$ capacitated formula from `\eqref{eq6}` (`Paper.tex:376`) at $s = \lambda =
K\mu_r$: the true expression carries a minus sign before $\frac{\mathrm{d}F_0^*}{\mathrm{d}s}$
(corresponding to $+\int_0^\infty x e^{-\lambda x} g(x)\,\mathrm{d}x$), whereas `Paper.tex:376`
omitted the minus sign and wrote $s$ instead of $\lambda$. -/
theorem singleGoodResidualLaplace_capacitated_one {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K : ℕ} (hK : 0 < K) (hcap : 1 + K ≤ S) :
    singleGoodResidualLaplace μX τ μr S K 1 (μr * (K : ℕ)) =
      -((μr * (K : ℕ)) / (1 - serviceLaplace (ageTruncatedLaw μX τ) (μr * (K : ℕ)))) *
        deriv (serviceLaplace (ageTruncatedLaw μX τ)) (μr * (K : ℕ)) ∧
    singleGoodResidualLaplace μX τ μr S K 1 (μr * (K : ℕ)) =
      ((μr * (K : ℕ)) / (1 - serviceLaplace (ageTruncatedLaw μX τ) (μr * (K : ℕ)))) *
        ∫ x, x * Real.exp (-(μr * (K : ℕ) * x)) ∂(ageTruncatedLaw μX τ) := by
  have h0 := iteratedDeriv_singleGoodResidualLaplace_capacitated_one hsupp hτ hμr hK hcap 0
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_zero, zero_add, div_one,
    mul_one] at h0
  refine ⟨h0, ?_⟩
  have hneg : (∫ x, (-x) * Real.exp (-(μr * (K : ℕ) * x)) ∂(ageTruncatedLaw μX τ)) =
      -∫ x, x * Real.exp (-(μr * (K : ℕ) * x)) ∂(ageTruncatedLaw μX τ) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [h0, deriv_serviceLaplace (ageTruncatedLaw_Iic_zero hsupp hτ)
    (mul_pos hμr (Nat.cast_pos.mpr hK)), hneg]; ring

/-- Repaired $n = 2$ capacitated formula from `\eqref{eq6}` (`Paper.tex:378`) at $s = \lambda =
K\mu_r$: the true expression has a `+` sign before the second-derivative term and
$(1 - F_1^*(\lambda))(1 - F_0^*(\lambda))$ in the denominator, whereas `Paper.tex:378` printed
`-` and $(1 - F_1^*(\lambda)) F_0^*(\lambda)$. -/
theorem singleGoodResidualLaplace_capacitated_two {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K : ℕ} (hK : 0 < K) (hcap : 2 + K ≤ S) :
    singleGoodResidualLaplace μX τ μr S K 2 (μr * (K : ℕ)) =
      -(μr * (K : ℕ)) * deriv (serviceLaplace (ageTruncatedLaw μX τ)) (μr * (K : ℕ)) +
        ((μr * (K : ℕ)) ^ 2 * serviceLaplace (ageTruncatedLaw μX τ) (μr * (K : ℕ)) /
            ((1 - singleGoodResidualLaplace μX τ μr S K 1 (μr * (K : ℕ))) *
              (1 - serviceLaplace (ageTruncatedLaw μX τ) (μr * (K : ℕ))))) *
          (iteratedDeriv 2 (serviceLaplace (ageTruncatedLaw μX τ)) (μr * (K : ℕ)) / 2) := by
  have h2 := singleGoodResidualLaplace_capacitated_self hsupp hτ hμr hK (by omega : 1 + 1 + K ≤ S)
  have hd1 := iteratedDeriv_singleGoodResidualLaplace_capacitated_one hsupp hτ hμr hK
    (by omega : 1 + K ≤ S) 1
  rw [iteratedDeriv_one, show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at hd1
  rw [show (1 : ℕ) + 1 = 2 by rfl] at h2 hd1
  have hage := ageTruncatedLaw_Iic_zero hsupp hτ
  have hlam : 0 < μr * (K : ℕ) := mul_pos hμr (Nat.cast_pos.mpr hK)
  have hG_ne : 1 - serviceLaplace (ageTruncatedLaw μX τ) (μr * (K : ℕ)) ≠ 0 :=
    sub_ne_zero.mpr (serviceLaplace_lt_one_of_Iic_zero hage hlam).ne'
  have hF1_ne : 1 - singleGoodResidualLaplace μX τ μr S K 1 (μr * (K : ℕ)) ≠ 0 :=
    sub_ne_zero.mpr (mnG1ResidualLaplace_lt_one hage
      (repairArrivalRate_pos_Icc hμr hK (by omega)) hlam).ne'
  rw [h2, hd1]; field_simp [hG_ne, hF1_ne]; ring

private lemma measurable_and_ae_eq_of_withDensity_Iic_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Set.Iic 0) = 0) {h : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (h x))
    (hh_meas : AEMeasurable h volume) (hh_nn : 0 ≤ᵐ[volume] h) :
    ∃ h_mk : ℝ → ℝ, Measurable h_mk ∧ (∀ x, 0 ≤ h_mk x) ∧ h_mk =ᵐ[volume] h ∧
      Integrable h_mk volume := by
  let h_mk : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else max (hh_meas.mk h x) 0
  have hm_mk : Measurable h_mk :=
    Measurable.ite measurableSet_Iic measurable_const (hh_meas.measurable_mk.max measurable_const)
  have hnn_mk : ∀ x, 0 ≤ h_mk x := fun x ↦ by
    dsimp only [h_mk]; split_ifs
    · exact le_rfl
    · exact le_max_right _ _
  have hae_le_zero : ∀ᵐ x ∂volume, x ≤ 0 → h x ≤ 0 := by
    have h0 : ∫⁻ x in Set.Iic 0, ENNReal.ofReal (h x) ∂volume = 0 := by
      rw [← withDensity_apply _ measurableSet_Iic, ← hμ, hsupp]
    have h1 : ∀ᵐ x ∂(volume.restrict (Set.Iic 0)), ENNReal.ofReal (h x) = 0 :=
      (lintegral_eq_zero_iff' (hh_meas.ennreal_ofReal.mono_measure
        Measure.restrict_le_self)).mp h0
    rw [ae_restrict_iff' measurableSet_Iic] at h1
    exact h1.mono fun x hx hle ↦ ENNReal.ofReal_eq_zero.mp (hx hle)
  have hae_eq : h_mk =ᵐ[volume] h := by
    filter_upwards [hh_meas.ae_eq_mk, hh_nn, hae_le_zero] with x hmk hnn hle
    change 0 ≤ h x at hnn; dsimp only [h_mk]
    split_ifs with hx
    · exact (le_antisymm (hle hx) hnn).symm
    · rw [← hmk, max_eq_left hnn]
  have hlint : ∫⁻ x, ENNReal.ofReal (h_mk x) ∂volume < ⊤ := by
    have hcon : ∫⁻ x, ENNReal.ofReal (h_mk x) ∂volume = ∫⁻ x, ENNReal.ofReal (h x) ∂volume :=
      lintegral_congr_ae (hae_eq.mono fun _ hx ↦ by dsimp only; rw [hx])
    rw [hcon, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ, measure_univ]
    exact ENNReal.one_lt_top
  exact ⟨h_mk, hm_mk, hnn_mk, hae_eq,
    (integrable_toReal_of_lintegral_ne_top hm_mk.ennreal_ofReal.aemeasurable hlint.ne).congr
      (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (hnn_mk x))⟩

private lemma tail_integral_exp_mul_spec {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ x, 0 ≤ h x)
    (hint : Integrable h volume) {l : ℝ} (hl : 0 < l) :
    (∀ x ≥ 0, IntegrableOn (fun x₀ ↦ Real.exp (-(l * x₀)) * h x₀) (Set.Ioi x)) ∧
    Measurable (fun x ↦ if x < 0 then 0 else
      l * Real.exp (l * x) * ∫ x₀ in Set.Ioi x, Real.exp (-(l * x₀)) * h x₀) ∧
    (∀ x, 0 ≤ if x < 0 then 0 else
      l * Real.exp (l * x) * ∫ x₀ in Set.Ioi x, Real.exp (-(l * x₀)) * h x₀) := by
  have hint_on : ∀ x ≥ 0, IntegrableOn (fun x₀ ↦ Real.exp (-(l * x₀)) * h x₀) (Set.Ioi x) := by
    intro x hx
    refine hint.integrableOn.mono' ((by fun_prop : Continuous fun x₀ ↦
      Real.exp (-(l * x₀))).measurable.mul hm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x₀ hx₀
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnn x₀))]
    exact mul_le_of_le_one_left (hnn x₀) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hl.le (hx.trans (Set.mem_Ioi.mp hx₀).le))))
  let G : ℝ → ℝ := fun x ↦ ∫ x₀ in Set.Ioi (max x 0), Real.exp (-(l * x₀)) * h x₀
  have hG_anti : Antitone G := fun x y hxy ↦ setIntegral_mono_set
    (hint_on (max x 0) (le_max_right x 0))
    (ae_of_all _ fun x₀ ↦ mul_nonneg (Real.exp_pos _).le (hnn x₀))
    (Eventually.of_forall (Set.Ioi_subset_Ioi (max_le_max hxy le_rfl)))
  have hF_eq : (fun x ↦ if x < 0 then 0 else
      l * Real.exp (l * x) * ∫ x₀ in Set.Ioi x, Real.exp (-(l * x₀)) * h x₀) =
      fun x ↦ if x < 0 then 0 else l * Real.exp (l * x) * G x := by
    ext x; split_ifs with hx
    · rfl
    · simp only [G, max_eq_left (not_lt.mp hx)]
  have hF_meas : Measurable (fun x ↦ if x < 0 then 0 else
      l * Real.exp (l * x) * ∫ x₀ in Set.Ioi x, Real.exp (-(l * x₀)) * h x₀) := by
    rw [hF_eq]
    exact Measurable.ite measurableSet_Iio measurable_const
      (((by fun_prop : Continuous fun x ↦ l * Real.exp (l * x)).measurable).mul hG_anti.measurable)
  refine ⟨hint_on, hF_meas, fun x ↦ ?_⟩
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg hl.le (Real.exp_pos _).le)
      (setIntegral_nonneg measurableSet_Ioi fun x₀ _ ↦ mul_nonneg (Real.exp_pos _).le (hnn x₀))

private lemma tiltedExcessKernelMeasure_eq_withDensity_of_withDensity {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Set.Iic 0) = 0) {h : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (h x))
    (hh_meas : AEMeasurable h volume) (hh_nn : 0 ≤ᵐ[volume] h) {l : ℝ} (hl : 0 < l) :
    tiltedExcessKernelMeasure l μ = volume.withDensity fun x ↦
      ENNReal.ofReal (if x < 0 then 0 else
        l * Real.exp (l * x) * ∫ x₀ in Set.Ioi x, Real.exp (-(l * x₀)) * h x₀) := by
  classical
  have _ : IsProbabilityMeasure (expMeasure l) := isProbabilityMeasure_expMeasure hl
  obtain ⟨h_mk, hm_mk, hnn_mk, hae_eq, hint_mk⟩ :=
    measurable_and_ae_eq_of_withDensity_Iic_zero hsupp hμ hh_meas hh_nn
  obtain ⟨hint_on, _, _⟩ := tail_integral_exp_mul_spec hm_mk hnn_mk hint_mk hl
  have hμ_mk : μ = volume.withDensity fun x₀ ↦ ENNReal.ofReal (h_mk x₀) :=
    hμ.trans (withDensity_congr_ae (hae_eq.symm.mono fun _ hx ↦ by dsimp only; rw [hx]))
  have hdens_congr : volume.withDensity (fun x ↦ ENNReal.ofReal (if x < 0 then 0 else
        l * Real.exp (l * x) * ∫ x₀ in Set.Ioi x, Real.exp (-(l * x₀)) * h x₀)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if x < 0 then 0 else
        l * Real.exp (l * x) * ∫ x₀ in Set.Ioi x, Real.exp (-(l * x₀)) * h_mk x₀)) := by
    congr 1; ext x
    rw [setIntegral_congr_ae measurableSet_Ioi (hae_eq.mono fun _ hx _ ↦ by rw [hx])
      (f := fun x₀ ↦ Real.exp (-(l * x₀)) * h x₀)
      (g := fun x₀ ↦ Real.exp (-(l * x₀)) * h_mk x₀)]
  rw [hdens_congr]
  ext s hs
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 - p.2 ∈ s}
  have hEm : MeasurableSet E := (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_fst).inter
      (hs.preimage (measurable_fst.sub measurable_snd)))
  have hLHS1 : tiltedExcessKernelMeasure l μ s = (μ.prod (expMeasure l)) E := by
    rw [tiltedExcessKernelMeasure_apply l μ hs,
      Measure.restrict_apply (hs.preimage (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2))]
    congr 1; ext p; simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
  have h_inner : ∀ x₀ : ℝ, (expMeasure l) (Prod.mk x₀ ⁻¹' E) =
      ∫⁻ x, (if 0 < x ∧ x < x₀ ∧ x ∈ s then
        ENNReal.ofReal (l * Real.exp (-(l * (x₀ - x)))) else 0) ∂volume := by
    intro x₀
    have hm_pre : MeasurableSet (Prod.mk x₀ ⁻¹' E) := hEm.preimage measurable_prodMk_left
    rw [expMeasure_eq_withDensity, withDensity_apply _ hm_pre, ← lintegral_indicator hm_pre,
      ← lintegral_sub_left_eq_self (f := fun u ↦ (Prod.mk x₀ ⁻¹' E).indicator
        (exponentialPDF l) u) x₀]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    have hmem : x₀ - x ∈ Prod.mk x₀ ⁻¹' E ↔ 0 < x ∧ x < x₀ ∧ x ∈ s := by
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, sub_pos, sub_lt_self_iff,
        sub_sub_cancel]; tauto
    by_cases hx : 0 < x ∧ x < x₀ ∧ x ∈ s
    · rw [Set.indicator_of_mem (hmem.mpr hx), exponentialPDF_eq,
        ite_eq_left_iff.mpr fun hnot ↦ absurd (sub_nonneg.mpr hx.2.1.le) hnot,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot]
    · rw [Set.indicator_of_notMem (fun h ↦ hx (hmem.mp h)),
        ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  let K : ℝ → ℝ → ℝ≥0∞ := fun x₀ x ↦ if 0 < x ∧ x < x₀ ∧ x ∈ s then
    ENNReal.ofReal (h_mk x₀ * (l * Real.exp (-(l * (x₀ - x))))) else 0
  have hμ_prod : (∫⁻ x₀, (expMeasure l) (Prod.mk x₀ ⁻¹' E) ∂μ) =
      ∫⁻ x₀, ∫⁻ x, K x₀ x ∂volume ∂volume := by
    rw [hμ_mk, lintegral_withDensity_eq_lintegral_mul₀ hm_mk.ennreal_ofReal.aemeasurable
      (measurable_measure_prodMk_left hEm).aemeasurable]
    refine lintegral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    rw [Pi.mul_apply, h_inner x₀]
    have hm_f : Measurable (fun x ↦ if 0 < x ∧ x < x₀ ∧ x ∈ s then
        ENNReal.ofReal (l * Real.exp (-(l * (x₀ - x)))) else 0) :=
      Measurable.ite (measurableSet_Ioi.inter (measurableSet_Iio.inter hs))
        (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const
    rw [← lintegral_const_mul _ hm_f]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : 0 < x ∧ x < x₀ ∧ x ∈ s <;> simp [K, hx, ← ENNReal.ofReal_mul (hnn_mk x₀)]
  have h_swap_meas : AEMeasurable (Function.uncurry K) (volume.prod volume) :=
    (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_snd measurable_fst).inter (hs.preimage measurable_snd)))
      (ENNReal.measurable_ofReal.comp ((hm_mk.comp measurable_fst).mul
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_fst.sub measurable_snd)).neg))))
      measurable_const).aemeasurable
  have h_ae_zero_x : (fun x ↦ ∫⁻ x₀, K x₀ x ∂volume) =ᵐ[volume]
      s.indicator (fun x ↦ ENNReal.ofReal (if x < 0 then 0 else
        l * Real.exp (l * x) * ∫ x₀ in Set.Ioi x, Real.exp (-(l * x₀)) * h_mk x₀)) := by
    have hne0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      rw [ae_iff, show {x : ℝ | ¬ x ≠ 0} = {0} by ext x; simp, Real.volume_singleton]
    filter_upwards [hne0] with x hx0
    by_cases hx : 0 < x ∧ x ∈ s
    · rw [Set.indicator_of_mem hx.2,
        ite_eq_right_iff.mpr fun h ↦ absurd hx.1 (not_lt.mpr h.le)]
      have hIoi : (∫⁻ x₀, K x₀ x ∂volume) = ∫⁻ x₀ in Set.Ioi x,
          ENNReal.ofReal (l * Real.exp (l * x) * (Real.exp (-(l * x₀)) * h_mk x₀)) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
        by_cases hx₀ : x < x₀
        · rw [Set.indicator_of_mem hx₀]; dsimp only [K]
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hx.1, hx₀, hx.2⟩ hnot]
          congr 1
          rw [show Real.exp (-(l * (x₀ - x))) = Real.exp (l * x) * Real.exp (-(l * x₀)) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
        · rw [Set.indicator_of_notMem hx₀]; dsimp only [K]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hx₀
      rw [hIoi, ← ofReal_integral_eq_lintegral_ofReal
        ((hint_on x hx.1.le).const_mul (l * Real.exp (l * x)))
        (ae_of_all _ fun x₀ ↦ mul_nonneg (mul_nonneg hl.le (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le (hnn_mk x₀))), integral_const_mul]
    · have hf0 : (fun x₀ ↦ K x₀ x) = fun _ ↦ 0 := by
        ext x₀; dsimp only [K]; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.2⟩ hx
      rw [show (∫⁻ x₀, K x₀ x ∂volume) = 0 by simp [hf0]]
      by_cases hxs : x ∈ s
      · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp fun hp ↦ hx ⟨hp, hxs⟩) hx0
        rw [Set.indicator_of_mem hxs, ite_eq_left_iff.mpr fun hnot ↦ absurd hx_neg hnot,
          ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem hxs]
  rw [hLHS1, Measure.prod_apply hEm, hμ_prod, lintegral_lintegral_swap h_swap_meas,
    lintegral_congr_ae h_ae_zero_x, lintegral_indicator hs, withDensity_apply _ hs]

private lemma tiltedExcessMeasure_eq_withDensity_of_withDensity {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Set.Iic 0) = 0) {h : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (h x))
    (hh_meas : AEMeasurable h volume) (hh_nn : 0 ≤ᵐ[volume] h) {l : ℝ} (hl : 0 < l) :
    tiltedExcessMeasure l μ = volume.withDensity fun x ↦
      ENNReal.ofReal ((1 - serviceLaplace μ l)⁻¹ * (if x < 0 then 0 else
        l * Real.exp (l * x) * ∫ x₀ in Set.Ioi x, Real.exp (-(l * x₀)) * h x₀)) := by
  have hpos : 0 < 1 - serviceLaplace μ l := sub_pos.mpr (serviceLaplace_lt_one_of_Iic_zero hsupp hl)
  rw [tiltedExcessMeasure_def, tiltedExcessKernelMeasure_eq_withDensity_of_withDensity hsupp hμ
    hh_meas hh_nn hl, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext x
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]

private lemma mnG1ResidualMeasure_eq_withDensity_aux {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {g : ℝ → ℝ}
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hg_meas : AEMeasurable g volume) (hg_nn : 0 ≤ᵐ[volume] g) {lam : ℕ → ℝ} :
    ∀ n : ℕ, (∀ k ∈ Finset.Icc 1 n, 0 < lam k) →
      mnG1ResidualMeasure ν lam n = volume.withDensity (fun x ↦ ENNReal.ofReal
        (mnG1ResidualDensity g (serviceLaplace ν) (mnG1ResidualLaplace ν lam) lam n x)) ∧
      AEMeasurable (mnG1ResidualDensity g (serviceLaplace ν) (mnG1ResidualLaplace ν lam) lam n)
        volume ∧
      0 ≤ᵐ[volume] mnG1ResidualDensity g (serviceLaplace ν) (mnG1ResidualLaplace ν lam) lam n
  | 0, _ => by
      have h0 : mnG1ResidualDensity g (serviceLaplace ν) (mnG1ResidualLaplace ν lam) lam 0 = g :=
        funext (mnG1ResidualDensity_zero _ _ _ _)
      rw [mnG1ResidualMeasure_zero, h0]; exact ⟨hν, hg_meas, hg_nn⟩
  | n + 1, hpos => by
      have hpos_n : ∀ k ∈ Finset.Icc 1 n, 0 < lam k := fun _ hk ↦ hpos _ (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩)
      have _ := isProbabilityMeasure_mnG1ResidualMeasure hsupp n hpos_n
      have hsupp_n := mnG1ResidualMeasure_Iic_zero ν hsupp lam n
      obtain ⟨ih_dens, ih_meas, ih_nn⟩ :=
        mnG1ResidualMeasure_eq_withDensity_aux hsupp hν hg_meas hg_nn n hpos_n
      have hl : 0 < lam (n + 1) := hpos _ (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, le_rfl⟩)
      have hG_nn : 0 ≤ serviceLaplace ν (lam (n + 1)) :=
        (serviceLaplace_pos_of_Iic_zero hsupp hl.le).le
      have h1G_pos : 0 < 1 - serviceLaplace ν (lam (n + 1)) :=
        sub_pos.mpr (serviceLaplace_lt_one_of_Iic_zero hsupp hl)
      have h1Fn_pos : 0 < 1 - mnG1ResidualLaplace ν lam n (lam (n + 1)) :=
        sub_pos.mpr (mnG1ResidualLaplace_lt_one hsupp hpos_n hl)
      let d := mnG1ResidualDensity g (serviceLaplace ν) (mnG1ResidualLaplace ν lam) lam
      let T : (ℝ → ℝ) → ℝ → ℝ := fun k x ↦ if x < 0 then 0 else
        lam (n + 1) * Real.exp (lam (n + 1) * x) *
          ∫ x₀ in Set.Ioi x, Real.exp (-(lam (n + 1) * x₀)) * k x₀
      have hT_spec : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ], μ (Set.Iic 0) = 0 →
          ∀ {k : ℝ → ℝ}, μ = volume.withDensity (fun x ↦ ENNReal.ofReal (k x)) →
          AEMeasurable k volume → 0 ≤ᵐ[volume] k → Measurable (T k) ∧ ∀ x, 0 ≤ T k x := by
        intro μ _ hμ0 k hμk hkm hk_nn
        obtain ⟨k_mk, hm_mk, hnn_mk, hae_k, hint_mk⟩ :=
          measurable_and_ae_eq_of_withDensity_Iic_zero hμ0 hμk hkm hk_nn
        obtain ⟨_, hTk_m, hTk_nn⟩ := tail_integral_exp_mul_spec hm_mk hnn_mk hint_mk hl
        have hTk_eq : T k = fun x ↦ if x < 0 then 0 else lam (n + 1) * Real.exp (lam (n + 1) * x) *
            ∫ x₀ in Set.Ioi x, Real.exp (-(lam (n + 1) * x₀)) * k_mk x₀ := by
          ext x; dsimp only [T]; split_ifs
          · rfl
          · exact congrArg _ (setIntegral_congr_ae measurableSet_Ioi
              (hae_k.mono fun _ hx _ ↦ by rw [hx]))
        rw [hTk_eq]; exact ⟨hTk_m, hTk_nn⟩
      obtain ⟨hTg_m, hTg_nn⟩ := hT_spec hsupp hν hg_meas hg_nn
      obtain ⟨hTfn_m, hTfn_nn⟩ := hT_spec hsupp_n ih_dens ih_meas ih_nn
      let c := serviceLaplace ν (lam (n + 1)) / (1 - mnG1ResidualLaplace ν lam n (lam (n + 1)))
      have h_eq : d (n + 1) = fun x ↦ T g x + c * T (d n) x := funext fun x ↦ by
        dsimp only [d, T, c]; rw [mnG1ResidualDensity_succ]; split_ifs <;> ring
      have hm_fn1 : AEMeasurable (d (n + 1)) volume := by
        rw [h_eq]; exact (hTg_m.add (hTfn_m.const_mul c)).aemeasurable
      have hnn_fn1 : 0 ≤ᵐ[volume] d (n + 1) := ae_of_all _ fun x ↦ by
        rw [h_eq]
        exact add_nonneg (hTg_nn x) (mul_nonneg (div_nonneg hG_nn h1Fn_pos.le) (hTfn_nn x))
      have hm_sum : Measurable (ENNReal.ofReal (1 - serviceLaplace ν (lam (n + 1))) •
          fun x ↦ ENNReal.ofReal ((1 - serviceLaplace ν (lam (n + 1)))⁻¹ * T g x)) :=
        (ENNReal.measurable_ofReal.comp (measurable_const.mul hTg_m)).const_mul _
      have hmeas_sum : mnG1ResidualMeasure ν lam (n + 1) =
          volume.withDensity fun x ↦ ENNReal.ofReal (d (n + 1) x) := by
        rw [mnG1ResidualMeasure_succ,
          tiltedExcessMeasure_eq_withDensity_of_withDensity hsupp hν hg_meas hg_nn hl,
          tiltedExcessMeasure_eq_withDensity_of_withDensity hsupp_n ih_dens ih_meas ih_nn hl,
          ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
          ← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← withDensity_add_left hm_sum]
        congr 1; ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul h1G_pos.le,
          ← ENNReal.ofReal_mul hG_nn]
        have hc1 : (1 - serviceLaplace ν (lam (n + 1))) *
            ((1 - serviceLaplace ν (lam (n + 1)))⁻¹ * T g x) = T g x := by
          field_simp [h1G_pos.ne']
        have hc2 : serviceLaplace ν (lam (n + 1)) *
            ((1 - serviceLaplace (mnG1ResidualMeasure ν lam n) (lam (n + 1)))⁻¹ * T (d n) x) =
            c * T (d n) x := by
          dsimp only [c, d]; rw [mnG1ResidualLaplace_apply]; ring
        rw [hc1, hc2, ← ENNReal.ofReal_add (hTg_nn x)
          (mul_nonneg (div_nonneg hG_nn h1Fn_pos.le) (hTfn_nn x)), h_eq]
      exact ⟨hmeas_sum, hm_fn1, hnn_fn1⟩

/-- Density correspondence for Equation `\eqref{eq5}`: whenever `ageTruncatedLaw μX τ` admits a
nonnegative Lebesgue density `g`, the `n`-th conditional residual service-time measure
`mnG1ResidualMeasure` has Lebesgue density `mnG1ResidualDensity`. -/
theorem singleGoodResidualMeasure_eq_withDensity {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K n : ℕ} (hK : 0 < K) (hn : n < S) {g : ℝ → ℝ}
    (hage_dens : ageTruncatedLaw μX τ = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hg_meas : AEMeasurable g volume) (hg_nn : 0 ≤ᵐ[volume] g) :
    mnG1ResidualMeasure (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) n =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (mnG1ResidualDensity g (serviceLaplace (ageTruncatedLaw μX τ))
          (singleGoodResidualLaplace μX τ μr S K) (repairArrivalRate S K μr) n x) := by
  have hmain := (mnG1ResidualMeasure_eq_withDensity_aux (ageTruncatedLaw_Iic_zero hsupp hτ)
    hage_dens hg_meas hg_nn n (repairArrivalRate_pos_Icc hμr hK hn)).1
  have hF : singleGoodResidualLaplace μX τ μr S K =
      mnG1ResidualLaplace (ageTruncatedLaw μX τ) (repairArrivalRate S K μr) := by
    ext m s; exact singleGoodResidualLaplace_apply μX τ μr S K m s
  rw [hF]; exact hmain

/-- Simplified `n = 1` density formula from `\eqref{eq6}` (`Paper.tex:375`) in the capacitated
plateau `1 + K ≤ S`. -/
theorem singleGoodResidualDensity_capacitated_one {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K : ℕ} (hK : 0 < K) (hcap : 1 + K ≤ S) (g : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    mnG1ResidualDensity g (serviceLaplace (ageTruncatedLaw μX τ))
        (singleGoodResidualLaplace μX τ μr S K) (repairArrivalRate S K μr) 1 x =
      ((μr * (K : ℕ)) * Real.exp ((μr * (K : ℕ)) * x) *
          ∫ x₀ in Set.Ioi x, Real.exp (-((μr * (K : ℕ)) * x₀)) * g x₀) /
        (1 - singleGoodResidualLaplace μX τ μr S K 0 (μr * (K : ℕ))) := by
  have h1G_ne : 1 - serviceLaplace (ageTruncatedLaw μX τ) (μr * (K : ℕ)) ≠ 0 :=
    sub_ne_zero.mpr (serviceLaplace_lt_one_of_Iic_zero (ageTruncatedLaw_Iic_zero hsupp hτ)
      (mul_pos hμr (Nat.cast_pos.mpr hK))).ne'
  rw [mnG1ResidualDensity_succ, repairArrivalRate_capacitated hcap μr,
    singleGoodResidualLaplace_zero]
  simp only [mnG1ResidualDensity_zero]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr hx)
  · field_simp [h1G_ne]; ring

/-- `n = 2` density formula from `\eqref{eq6}` (`Paper.tex:377`) in the capacitated plateau
`2 + K ≤ S`. -/
theorem singleGoodResidualDensity_capacitated_two (μX : Measure ℝ) (τ μr : ℝ)
    {S K : ℕ} (hcap : 2 + K ≤ S) (g : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    mnG1ResidualDensity g (serviceLaplace (ageTruncatedLaw μX τ))
        (singleGoodResidualLaplace μX τ μr S K) (repairArrivalRate S K μr) 2 x =
      (μr * (K : ℕ)) * Real.exp ((μr * (K : ℕ)) * x) *
          (∫ x₀ in Set.Ioi x, Real.exp (-((μr * (K : ℕ)) * x₀)) * g x₀) +
        (serviceLaplace (ageTruncatedLaw μX τ) (μr * (K : ℕ)) /
            (1 - singleGoodResidualLaplace μX τ μr S K 1 (μr * (K : ℕ)))) *
          ((μr * (K : ℕ)) * Real.exp ((μr * (K : ℕ)) * x) *
            ∫ x₀ in Set.Ioi x, Real.exp (-((μr * (K : ℕ)) * x₀)) *
              mnG1ResidualDensity g (serviceLaplace (ageTruncatedLaw μX τ))
                (singleGoodResidualLaplace μX τ μr S K) (repairArrivalRate S K μr) 1 x₀) := by
  rw [mnG1ResidualDensity_succ, repairArrivalRate_capacitated hcap μr]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr hx)
  · rfl

private lemma expMeasure_one_dens :
    expMeasure 1 = volume.withDensity fun x ↦
      ENNReal.ofReal (if 0 < x then Real.exp (-x) else 0) := by
  rw [expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [show ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume by
    rw [mem_ae_iff, compl_compl, Real.volume_singleton]] with x hx
  rw [exponentialPDF_eq]
  rcases lt_or_gt_of_ne (hx : x ≠ 0) with hlt | hgt
  · simp [not_le.mpr hlt, not_lt.mpr hlt.le]
  · simp [hgt, hgt.le]

private lemma expMeasure_one_Iic_zero : (expMeasure 1) (Set.Iic 0) = 0 := by
  rw [← compl_compl (Set.Iic (0 : ℝ))]
  exact ae_iff.mp ((ae_pos_expMeasure 1).mono fun x hx ↦ by simpa [Set.mem_Iic] using hx)

private lemma integral_exp_neg_one (a b : ℝ) :
    ∫ x in a..b, Real.exp (-x) = Real.exp (-a) - Real.exp (-b) := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ -Real.exp (-y)) (Real.exp (-x)) x :=
    fun x _ ↦ ((hasDerivAt_id x).neg.exp.neg).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

private lemma integral_exp_neg_two_zero_one :
    ∫ x in (0 : ℝ)..1, Real.exp (-2 * x) = (1 - Real.exp (-2)) / 2 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ -Real.exp (-2 * y) / 2) (Real.exp (-2 * x)) x := fun x _ ↦
    (((hasDerivAt_id x).const_mul (-2)).exp.neg.div_const 2).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp; ring

private lemma integral_id_mul_exp_neg_two_zero_one :
    ∫ x in (0 : ℝ)..1, x * Real.exp (-2 * x) = (1 - 3 * Real.exp (-2)) / 4 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ -(2 * y + 1) * Real.exp (-2 * y) / 4) (x * Real.exp (-2 * x)) x :=
    fun x _ ↦ (((((hasDerivAt_id x).const_mul 2).add_const 1).neg).mul
      ((hasDerivAt_id x).const_mul (-2)).exp).div_const 4 |>.congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [mul_one, mul_zero, Real.exp_zero]; ring

/-- Verification on the exponential baseline (`ν = expMeasure 1`, `λ = 1`, `S = 3`, `K = 1`):
the corrected denominator $1 - F_0^*(1) = 1/2$ produces $f_1(x) = e^{-x}$ on $(0, \infty)$, which
integrates to `1`. -/
theorem paper_eq5_expMeasure_correct :
    let g : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
    (1 - mnG1ResidualLaplace (expMeasure 1) (repairArrivalRate 3 1 1) 0 1 = 1 / 2) ∧
    (∀ x ≥ 0,
      mnG1ResidualDensity g (serviceLaplace (expMeasure 1))
        (mnG1ResidualLaplace (expMeasure 1) (repairArrivalRate 3 1 1))
        (repairArrivalRate 3 1 1) 1 x = Real.exp (-x)) ∧
    (∫ x in Set.Ioi (0 : ℝ),
      mnG1ResidualDensity g (serviceLaplace (expMeasure 1))
        (mnG1ResidualLaplace (expMeasure 1) (repairArrivalRate 3 1 1))
        (repairArrivalRate 3 1 1) 1 x) = 1 := by
  intro g
  have hrate : repairArrivalRate 3 1 1 1 = 1 := by
    rw [repairArrivalRate_capacitated (by omega : 1 + 1 ≤ 3)]; norm_num
  have hG1 : serviceLaplace (expMeasure 1) 1 = 1 / 2 := by
    rw [serviceLaplace_expMeasure zero_lt_one zero_le_one]; norm_num
  have hf1 : ∀ x ≥ 0,
      mnG1ResidualDensity g (serviceLaplace (expMeasure 1))
        (mnG1ResidualLaplace (expMeasure 1) (repairArrivalRate 3 1 1))
        (repairArrivalRate 3 1 1) 1 x = Real.exp (-x) := by
    intro x hx
    have hcon : Set.EqOn (fun x₀ ↦ Real.exp (-(1 * x₀)) * g x₀)
        (fun x₀ ↦ Real.exp (-2 * x₀)) (Set.Ioi x) := fun x₀ hx₀ ↦ by
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hx.trans_lt (Set.mem_Ioi.mp hx₀)) hnot,
        one_mul, ← Real.exp_add]; congr 1; ring
    have htail : (∫ x₀ in Set.Ioi x, Real.exp (-(1 * x₀)) * g x₀) = Real.exp (-2 * x) / 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hcon, integral_exp_mul_Ioi (by norm_num) x]; ring
    rw [mnG1ResidualDensity_succ, hrate, mnG1ResidualLaplace_zero, hG1]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr hx)
    · simp only [mnG1ResidualDensity_zero]
      rw [htail, one_mul, show Real.exp (1 * x) * (Real.exp (-2 * x) / 2) = Real.exp (-x) / 2 by
        rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring]
      ring
  refine ⟨by rw [mnG1ResidualLaplace_zero, hG1]; norm_num, hf1, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hf1 x (Set.mem_Ioi.mp hx).le,
    integral_exp_neg_Ioi_zero]

/-- Counterexample to the `Paper.tex:365` typo on truncated exponential
service (`μX = expMeasure 1`, `τ = 1`, `μr = 1`, `S = 3`, `K = 1`, `λ₁ = 1`):
$F_0^*(1) = \frac{1 + e^{-2}}{2}$ while $F_1^*(1) = \frac{1 + e^{-2}}{2(1 - e^{-2})} \ne F_0^*(1)$,
so replacing $1 - F_0^*(\lambda)$ by $1 - F_1^*(\lambda)$ alters the recursion. -/
theorem paper_eq5_typo_truncatedExp_ne :
    singleGoodResidualLaplace (expMeasure 1) 1 1 3 1 0 1 = (1 + Real.exp (-2)) / 2 ∧
    singleGoodResidualLaplace (expMeasure 1) 1 1 3 1 1 1 =
      (1 + Real.exp (-2)) / (2 * (1 - Real.exp (-2))) ∧
    singleGoodResidualLaplace (expMeasure 1) 1 1 3 1 1 1 ≠
      singleGoodResidualLaplace (expMeasure 1) 1 1 3 1 0 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
  have hfm : AEMeasurable f volume := (Measurable.ite measurableSet_Ioi
    (Real.continuous_exp.measurable.comp measurable_neg) measurable_const).aemeasurable
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x ↦ by
    dsimp only [f]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hG1 : serviceLaplace (ageTruncatedLaw (expMeasure 1) 1) 1 = (1 + Real.exp (-2)) / 2 := by
    have hcon : Set.EqOn (fun x ↦ f x * Real.exp (-(1 * x))) (fun x ↦ Real.exp (-2 * x))
        (Set.Ioc 0 1) := fun x hx ↦ by
      dsimp only [f]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx.1 hnot, ← Real.exp_add]
      congr 1; ring
    rw [serviceLaplace_ageTruncatedLaw_eq_of_withDensity expMeasure_one_dens
        expMeasure_one_Iic_zero hfm hf_nn zero_le_one 1, cdf_expMeasure_eq zero_lt_one 1,
      ite_eq_left_iff.mpr fun hnot ↦ absurd zero_le_one hnot, one_mul,
      intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc hcon,
      ← intervalIntegral.integral_of_le zero_le_one, integral_exp_neg_two_zero_one,
      show Real.exp (-1) * (1 - (1 - Real.exp (-1))) = Real.exp (-2) by
        rw [sub_sub_cancel, ← Real.exp_add]; norm_num]
    ring
  have hF0 : singleGoodResidualLaplace (expMeasure 1) 1 1 3 1 0 1 = (1 + Real.exp (-2)) / 2 := by
    rw [singleGoodResidualLaplace_zero, hG1]
  have hcap := (singleGoodResidualLaplace_capacitated_one expMeasure_one_Iic_zero zero_lt_one
    zero_lt_one zero_lt_one (by omega : 1 + 1 ≤ 3)).2
  rw [show (1 : ℝ) * (1 : ℕ) = 1 by norm_num, hG1] at hcap
  have hint_x : (∫ x, x * Real.exp (-(1 * x)) ∂(ageTruncatedLaw (expMeasure 1) 1)) =
      (1 + Real.exp (-2)) / 4 := by
    have hint_min : Integrable (fun x : ℝ ↦ min x 1 * Real.exp (-(1 * min x 1)))
        (expMeasure 1) := by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards [ae_pos_expMeasure 1] with x hx
      have h0 : 0 ≤ min x 1 := le_min hx.le zero_le_one
      rw [Real.norm_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le)]
      calc min x 1 * Real.exp (-(1 * min x 1)) ≤ 1 * 1 := mul_le_mul (min_le_right x 1)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by linarith : 0 ≤ 1 * min x 1)))
            (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hmap := integral_map (μ := expMeasure 1) (φ := fun x : ℝ ↦ min x 1)
      (f := fun z : ℝ ↦ z * Real.exp (-(1 * z)))
      (measurable_id.min measurable_const).aemeasurable
      (by fun_prop : Continuous fun z : ℝ ↦ z * Real.exp (-(1 * z))).aestronglyMeasurable
    rw [ageTruncatedLaw_def, hmap,
      ← integral_add_compl (measurableSet_Iic : MeasurableSet (Set.Iic (1 : ℝ))) hint_min,
      Set.compl_Iic]
    have h1 : ∫ x in Set.Iic 1, min x 1 * Real.exp (-(1 * min x 1)) ∂(expMeasure 1) =
        (1 - 3 * Real.exp (-2)) / 4 := by
      have hsdiff : Set.Iic (1 : ℝ) \ Set.Ioc 0 1 ⊆ Set.Iic 0 := fun x hx ↦ by
        by_contra hpos; exact hx.2 ⟨lt_of_not_ge hpos, hx.1⟩
      have hcon3 : ∫ x in (0 : ℝ)..1, (ENNReal.ofReal (f x)).toReal • (x * Real.exp (-x)) =
          ∫ x in (0 : ℝ)..1, x * Real.exp (-2 * x) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
        rw [Set.uIoc_of_le zero_le_one] at hx; dsimp only [f]
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx.1 hnot,
          ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_left_comm, ← Real.exp_add]
        congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Iic (fun x hx ↦ by rw [min_eq_left hx, one_mul]),
        setIntegral_congr_set (ae_eq_set.mpr ⟨measure_mono_null hsdiff expMeasure_one_Iic_zero, by
          rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Iic_self, measure_empty]⟩),
        expMeasure_one_dens, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
          (hfm.ennreal_ofReal.mono_measure Measure.restrict_le_self)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ x * Real.exp (-x))
          measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hcon3,
        integral_id_mul_exp_neg_two_zero_one]
    have h2 : ∫ x in Set.Ioi 1, min x 1 * Real.exp (-(1 * min x 1)) ∂(expMeasure 1) =
        Real.exp (-2) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by
        rw [min_eq_right (Set.mem_Ioi.mp hx).le, one_mul]), setIntegral_const, smul_eq_mul,
        measureReal_Ioi_expMeasure zero_lt_one 1,
        ite_eq_left_iff.mpr fun hnot ↦ absurd zero_le_one hnot,
        show (1 : ℝ) * 1 = 1 by norm_num, ← Real.exp_add]
      congr 1; norm_num
    rw [h1, h2]; ring
  rw [hint_x] at hcap
  have hF1 : singleGoodResidualLaplace (expMeasure 1) 1 1 3 1 1 1 =
      (1 + Real.exp (-2)) / (2 * (1 - Real.exp (-2))) := by
    have hne : 1 - Real.exp (-2) ≠ 0 := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
    rw [hcap, show 1 - (1 + Real.exp (-2)) / 2 = (1 - Real.exp (-2)) / 2 by ring]
    field_simp [hne]; ring
  refine ⟨hF0, hF1, ?_⟩
  rw [hF1, hF0]
  exact (div_lt_div_of_pos_left (by linarith [Real.exp_pos (-2)] : 0 < 1 + Real.exp (-2))
    (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)] :
      0 < 2 * (1 - Real.exp (-2)))
    (by linarith [Real.exp_pos (-2)] : 2 * (1 - Real.exp (-2)) < 2)).ne'

/-- Counterexample to the `Paper.tex:365` typo on `Uniform(0, 1)`
(`μX = volume.restrict (Set.Ioo 0 1)`, `τ = 1`, `μr = 1`, `S = 3`, `K = 1`, `λ₁ = 1`):
`ageTruncatedLaw μX 1 = μX` has genuine Lebesgue density $g(x) = \mathbf{1}_{(0,1)}(x)$,
$F_1^*(1) = e - 2 \ne 1 - e^{-1} = F_0^*(1)$, and replacing $1 - F_0^*(1)$ by $1 - F_1^*(1)$
in `\eqref{eq5}` yields a function whose integral over $(0, \infty)$ is not `1` (hence not a
PDF). -/
theorem paper_eq5_typo_uniform_not_pdf :
    let μU : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let gU : ℝ → ℝ := fun x ↦ if 0 < x ∧ x < 1 then 1 else 0
    let f1Typo : ℝ → ℝ := fun x ↦
      if x < 0 then 0 else
        1 * Real.exp (1 * x) * (∫ x₀ in Set.Ioi x, Real.exp (-(1 * x₀)) * gU x₀) +
        (serviceLaplace μU 1 / (1 - singleGoodResidualLaplace μU 1 1 3 1 1 1)) *
          (1 * Real.exp (1 * x) * (∫ x₀ in Set.Ioi x, Real.exp (-(1 * x₀)) * gU x₀))
    IsProbabilityMeasure μU ∧
    μU (Set.Iic 0) = 0 ∧
    (ageTruncatedLaw μU 1 = volume.withDensity fun x ↦ ENNReal.ofReal (gU x)) ∧
    singleGoodResidualLaplace μU 1 1 3 1 0 1 = 1 - Real.exp (-1) ∧
    singleGoodResidualLaplace μU 1 1 3 1 1 1 = Real.exp 1 - 2 ∧
    singleGoodResidualLaplace μU 1 1 3 1 1 1 ≠ singleGoodResidualLaplace μU 1 1 3 1 0 1 ∧
    (∫ x in Set.Ioi (0 : ℝ), f1Typo x) ≠ 1 := by
  intro μU gU f1Typo
  have hprob : IsProbabilityMeasure μU := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]; simp⟩
  have hsupp : μU (Set.Iic 0) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iic, show Set.Iic (0 : ℝ) ∩ Set.Ioo 0 1 = ∅ by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2 _; linarith, measure_empty]
  have hage_eq : ageTruncatedLaw μU 1 = μU := by
    ext s hs
    rw [ageTruncatedLaw_apply _ _ hs, Measure.restrict_apply (hs.preimage
      (by fun_prop : Measurable fun x : ℝ ↦ min x 1)), Measure.restrict_apply hs]
    congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨hx, h0, h1⟩ ↦ ⟨(min_eq_left h1.le) ▸ hx, h0, h1⟩,
      fun ⟨hx, h0, h1⟩ ↦ ⟨(min_eq_left h1.le).symm ▸ hx, h0, h1⟩⟩
  have hage_dens : ageTruncatedLaw μU 1 = volume.withDensity fun x ↦ ENNReal.ofReal (gU x) := by
    rw [hage_eq]; ext s hs
    have hcon : (fun x ↦ ENNReal.ofReal (gU x)) = (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1) := by
      ext x; dsimp only [gU]; by_cases hx : 0 < x ∧ x < 1 <;> simp [hx]
    rw [Measure.restrict_apply hs, withDensity_apply _ hs, hcon,
      lintegral_indicator measurableSet_Ioo, setLIntegral_one,
      Measure.restrict_apply measurableSet_Ioo, Set.inter_comm]
  have hG1 : serviceLaplace μU 1 = 1 - Real.exp (-1) := by
    have hcon : Set.EqOn (fun x ↦ Real.exp (-(1 * x))) (fun x ↦ Real.exp (-x))
        (Set.Ioo (0 : ℝ) 1) := fun x _ ↦ by simp
    rw [serviceLaplace_apply]; change ∫ x in Set.Ioo (0 : ℝ) 1, Real.exp (-(1 * x)) = _
    rw [setIntegral_congr_fun measurableSet_Ioo hcon, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_exp_neg_one]; simp
  have hF0 : singleGoodResidualLaplace μU 1 1 3 1 0 1 = 1 - Real.exp (-1) := by
    rw [singleGoodResidualLaplace_zero, hage_eq, hG1]
  have hcap := (singleGoodResidualLaplace_capacitated_one hsupp zero_lt_one zero_lt_one
    zero_lt_one (by omega : 1 + 1 ≤ 3)).2
  rw [show (1 : ℝ) * (1 : ℕ) = 1 by norm_num, hage_eq, hG1] at hcap
  have hint_x : (∫ x, x * Real.exp (-(1 * x)) ∂μU) = 1 - 2 * Real.exp (-1) := by
    change ∫ x in Set.Ioo (0 : ℝ) 1, x * Real.exp (-(1 * x)) = _
    have hcon : Set.EqOn (fun x ↦ x * Real.exp (-(1 * x))) (fun x ↦ x * Real.exp (-x))
        (Set.Ioo (0 : ℝ) 1) := fun x _ ↦ by simp
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ -(y + 1) * Real.exp (-y)) (x * Real.exp (-x)) x := fun x _ ↦
      ((((hasDerivAt_id x).add_const 1).neg).mul (hasDerivAt_id x).neg.exp).congr_deriv
        (by simp; ring)
    rw [setIntegral_congr_fun measurableSet_Ioo hcon, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt
        hd (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp; ring
  rw [hint_x] at hcap
  have hF1 : singleGoodResidualLaplace μU 1 1 3 1 1 1 = Real.exp 1 - 2 := by
    rw [hcap, show 1 - (1 - Real.exp (-1)) = Real.exp (-1) by ring, one_div,
      show (Real.exp (-1))⁻¹ = Real.exp 1 by rw [Real.exp_neg, inv_inv],
      mul_sub, mul_one, mul_left_comm, ← Real.exp_add]; norm_num
  have h_up : Real.exp 1 < 3 := by
    have h_bnd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      one_pow, one_div, Nat.factorial] at h_bnd
    norm_num at h_bnd; linarith [(abs_sub_le_iff.mp h_bnd).1]
  have h_e_gt : 3 < Real.exp 1 + Real.exp (-1) := by
    have h_low : (65 : ℝ) / 24 ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        one_pow, one_div, Nat.factorial] at hsum
      norm_num at hsum; exact hsum
    have h_neg : (1 : ℝ) / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) h_up
    linarith
  let c : ℝ := 1 + serviceLaplace μU 1 / (1 - singleGoodResidualLaplace μU 1 1 3 1 1 1)
  have hf1_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      f1Typo x = (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ c * (1 - Real.exp (x - 1))) x := by
    intro x hx; have hx_pos : 0 < x := Set.mem_Ioi.mp hx; dsimp only [f1Typo]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr hx_pos.le)
    · have htail_ind : (fun x₀ ↦ Real.exp (-(1 * x₀)) * gU x₀) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun x₀ ↦ Real.exp (-x₀)) := by
        ext x₀; dsimp only [gU]; by_cases h : 0 < x₀ ∧ x₀ < 1 <;> simp [h]
      rw [htail_ind, setIntegral_indicator measurableSet_Ioo]
      by_cases hx1 : x < 1
      · have hinter : Set.Ioi x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo x 1 := by
          ext x₀; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]; exact
            ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hx_pos.trans h1, h2⟩⟩
        rw [hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx1.le,
          integral_exp_neg_one,
          Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨hx_pos, hx1⟩),
          show 1 * Real.exp (1 * x) * (Real.exp (-x) - Real.exp (-1)) = 1 - Real.exp (x - 1) by
            rw [one_mul, one_mul, mul_sub, ← Real.exp_add, ← Real.exp_add, add_neg_cancel,
              Real.exp_zero, ← sub_eq_add_neg]]
        dsimp only [c]; ring
      · have hinter : Set.Ioi x ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
          ext x₀; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi,
            Set.mem_empty_iff_false, iff_false, not_and]; intro h1 _ h2; linarith
        rw [hinter, Measure.restrict_empty, integral_zero_measure,
          Set.indicator_of_notMem (show x ∉ Set.Ioo (0 : ℝ) 1 from fun h ↦ hx1 h.2)]; ring
  have hint_f1 : ∫ x in Set.Ioi (0 : ℝ), f1Typo x = c * Real.exp (-1) := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ y - Real.exp (y - 1)) (1 - Real.exp (x - 1)) x := fun x _ ↦
      ((hasDerivAt_id x).sub ((hasDerivAt_id x).sub_const 1).exp).congr_deriv (by simp)
    rw [setIntegral_congr_fun measurableSet_Ioi hf1_eq, setIntegral_indicator measurableSet_Ioo,
      show Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 1 = Set.Ioo 0 1 from Set.inter_eq_right.mpr fun _ h ↦ h.1,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp
  have hf1_ne : (∫ x in Set.Ioi (0 : ℝ), f1Typo x) ≠ 1 := by
    rw [hint_f1]; intro heq; dsimp only [c] at heq; rw [hG1, hF1] at heq
    have hden : 1 - (Real.exp 1 - 2) ≠ 0 := by linarith [h_up]
    have h1e : 1 - Real.exp (-1) ≠ 0 := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    have hclear : (3 - Real.exp 1 + (1 - Real.exp (-1))) * Real.exp (-1) = 3 - Real.exp 1 := by
      field_simp [hden] at heq; linarith
    rcases mul_eq_zero.mp (by linear_combination hclear :
      (1 - Real.exp (-1)) * (Real.exp 1 + Real.exp (-1) - 3) = 0) with h0 | h0
    · exact h1e h0
    · linarith
  exact ⟨hprob, hsupp, hage_dens, hF0, hF1, (by rw [hF1, hF0]; intro h; linarith), hf1_ne⟩

/-- Counterexample to the `Paper.tex:376, 378` sign and denominator slips on
`Uniform(0, 1)` (`μX = volume.restrict (Set.Ioo 0 1)`, `τ = 1`, `μr = 1`, `S = 3`, `K = 1`,
`λ = 1`):
1. `Paper.tex:376` omits the minus sign on $\frac{\mathrm{d}F_0^*}{\mathrm{d}s}(\lambda)$, yielding
   $-(e - 2) < 0$ instead of $F_1^*(1) = e - 2 > 0$.
2. `Paper.tex:378` writes `-` and $(1 - F_1^*(\lambda))F_0^*(\lambda)$ instead of `+` and
   $(1 - F_1^*(\lambda))(1 - F_0^*(\lambda))$, yielding a value strictly smaller than $F_2^*(1)$. -/
theorem paper_eq6_sign_and_denom_counterexample :
    let μU : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let Gstar : ℝ → ℝ := serviceLaplace (ageTruncatedLaw μU 1)
    let Fstar : ℕ → ℝ → ℝ := singleGoodResidualLaplace μU 1 1 3 1
    let F1_lit : ℝ := (1 / (1 - Fstar 0 1)) * deriv (Fstar 0) 1
    let F2_lit : ℝ := -1 * deriv Gstar 1 -
      ((1 : ℝ) ^ 2 * Gstar 1 / ((1 - Fstar 1 1) * Fstar 0 1)) *
        (iteratedDeriv 2 (Fstar 0) 1 / 2)
    IsProbabilityMeasure μU ∧
    μU (Set.Iic 0) = 0 ∧
    F1_lit = -(Real.exp 1 - 2) ∧
    Fstar 1 1 = Real.exp 1 - 2 ∧
    F1_lit ≠ Fstar 1 1 ∧
    F2_lit < Fstar 2 1 ∧
    F2_lit ≠ Fstar 2 1 := by
  intro μU Gstar Fstar F1_lit F2_lit
  obtain ⟨hprob, hsupp, _, hF0, hF1, _, _⟩ := paper_eq5_typo_uniform_not_pdf
  change Fstar 0 1 = 1 - Real.exp (-1) at hF0
  change Fstar 1 1 = Real.exp 1 - 2 at hF1
  have hage_eq : ageTruncatedLaw μU 1 = μU := by
    ext s hs
    rw [ageTruncatedLaw_apply _ _ hs, Measure.restrict_apply (hs.preimage
      (by fun_prop : Measurable fun x : ℝ ↦ min x 1)), Measure.restrict_apply hs]
    congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨hx, h0, h1⟩ ↦ ⟨(min_eq_left h1.le) ▸ hx, h0, h1⟩,
      fun ⟨hx, h0, h1⟩ ↦ ⟨(min_eq_left h1.le).symm ▸ hx, h0, h1⟩⟩
  have hF0_fun : Fstar 0 = Gstar := funext fun s ↦ singleGoodResidualLaplace_zero μU 1 1 3 1 s
  have hG1 : Gstar 1 = 1 - Real.exp (-1) := by
    have h0 := hF0; rw [hF0_fun] at h0; exact h0
  have h_up : Real.exp 1 < 3 := by
    have h_bnd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      one_pow, one_div, Nat.factorial] at h_bnd
    norm_num at h_bnd; linarith [(abs_sub_le_iff.mp h_bnd).1]
  have h_low : (65 : ℝ) / 24 ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      one_pow, one_div, Nat.factorial] at hsum
    norm_num at hsum; exact hsum
  have hcap1 := (singleGoodResidualLaplace_capacitated_one hsupp zero_lt_one zero_lt_one
    zero_lt_one (by omega : 1 + 1 ≤ 3)).1
  rw [show (1 : ℝ) * (1 : ℕ) = 1 by norm_num] at hcap1
  change Fstar 1 1 = -(1 / (1 - Gstar 1)) * deriv Gstar 1 at hcap1
  have hF1_lit : F1_lit = -(Real.exp 1 - 2) := by
    dsimp only [F1_lit]; rw [hF0_fun]; linarith [hcap1, hF1]
  have hd2_pos : 0 < iteratedDeriv 2 Gstar 1 := by
    dsimp only [Gstar]
    rw [hage_eq, iteratedDeriv_serviceLaplace hsupp 2 zero_lt_one]
    change 0 < ∫ x in Set.Ioo (0 : ℝ) 1, (-x) ^ 2 * Real.exp (-(1 * x))
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      ((Continuous.integrableOn_Icc (by fun_prop) :
        IntegrableOn (fun x : ℝ ↦ (-x) ^ 2 * Real.exp (-(1 * x))) (Set.Icc 0 1) volume).mono_set
        Set.Ioo_subset_Icc_self)]
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆
        Function.support (fun x : ℝ ↦ (-x) ^ 2 * Real.exp (-(1 * x))) ∩ Set.Ioo 0 1 := by
      intro x hx
      refine ⟨Function.mem_support.mpr (mul_ne_zero (pow_ne_zero 2 (neg_ne_zero.mpr hx.1.ne'))
        (Real.exp_pos _).ne'), hx⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]; norm_num
  have hcap2 := singleGoodResidualLaplace_capacitated_two hsupp zero_lt_one zero_lt_one
    zero_lt_one (by omega : 2 + 1 ≤ 3)
  rw [show (1 : ℝ) * (1 : ℕ) = 1 by norm_num] at hcap2
  change Fstar 2 1 = -1 * deriv Gstar 1 +
    ((1 : ℝ) ^ 2 * Gstar 1 / ((1 - Fstar 1 1) * (1 - Gstar 1))) *
      (iteratedDeriv 2 Gstar 1 / 2) at hcap2
  have hG1_pos : 0 < Gstar 1 := by
    rw [hG1]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have h1G1_pos : 0 < 1 - Gstar 1 := by rw [hG1]; linarith [Real.exp_pos (-1 : ℝ)]
  have hF0_pos : 0 < Fstar 0 1 := by rw [hF0, ← hG1]; exact hG1_pos
  have h1F1_pos : 0 < 1 - Fstar 1 1 := by rw [hF1]; linarith
  have hdiff_pos : F2_lit < Fstar 2 1 := by
    rw [hcap2]; dsimp only [F2_lit]; rw [hF0_fun]
    have ht1 : 0 < ((1 : ℝ) ^ 2 * Gstar 1 / ((1 - Fstar 1 1) * (1 - Gstar 1))) *
        (iteratedDeriv 2 Gstar 1 / 2) := by positivity
    have ht2 : 0 < ((1 : ℝ) ^ 2 * Gstar 1 / ((1 - Fstar 1 1) * Fstar 0 1)) *
        (iteratedDeriv 2 Gstar 1 / 2) := by positivity
    rw [hF0_fun] at ht2
    linarith
  exact ⟨hprob, hsupp, hF1_lit, hF1, (by rw [hF1_lit, hF1]; linarith), hdiff_pos, hdiff_pos.ne⟩

end Section322

/-! ### 4. Lemma 2: Stochastic Monotonicity and Witness -/

section Lemma2

/-- Lemma 2, Assertion (i): the empty-queue stationary probability
$P(0 \mid S, \tau, K)$ is non-increasing in the turn-around stock `S`. -/
theorem singleGoodStationaryProb_zero_antitone_S {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {K S₁ S₂ : ℕ} (hK : 0 < K) (hS : S₁ ≤ S₂) :
    singleGoodStationaryProb μX τ μr S₂ K 0 ≤ singleGoodStationaryProb μX τ μr S₁ K 0 := by
  have hage : ageTruncatedLaw μX τ (Set.Iic 0) = 0 := ageTruncatedLaw_Iic_zero hsupp hτ
  induction hS with
  | refl => exact le_rfl
  | @step m _ ih =>
      exact (mnG1StationaryProb_zero_le_succ_capacity hage (repairArrivalRate_pos_range hμr hK)
        (fun k _ ↦ repairArrivalRate_mono_S hμr.le (Nat.le_succ m) k)
        (repairArrivalRate_pos hμr hK (Nat.lt_succ_self m))).trans ih

/-- Lemma 2, Assertion (ii): the empty-queue stationary probability
$P(0 \mid S, \tau, K)$ is non-increasing in the repair capacity `K`. -/
theorem singleGoodStationaryProb_zero_antitone_K {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hsupp : μX (Set.Iic 0) = 0) {τ μr : ℝ} (hτ : 0 < τ) (hμr : 0 < μr)
    {S K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂) :
    singleGoodStationaryProb μX τ μr S K₂ 0 ≤ singleGoodStationaryProb μX τ μr S K₁ 0 :=
  mnG1StationaryProb_zero_antitone_rates (ageTruncatedLaw_Iic_zero hsupp hτ)
    (repairArrivalRate_pos_range hμr hK₁) (fun k _ ↦ repairArrivalRate_mono_K hμr.le hK k)

/-- Non-degenerate concrete domain witness verifying joint satisfiability of all single-good
queueing and Lemma 2 hypotheses on `μX = expMeasure 1`, `τ = 1`, `μr = 1`, `S = 2`, `K = 1`. -/
theorem singleGood_stationary_witness :
    IsProbabilityMeasure (expMeasure 1) ∧
    (expMeasure 1) (Set.Iic 0) = 0 ∧
    meanInstallationTime (expMeasure 1) 1 = 1 - Real.exp (-1) ∧
    0 < singleGoodStationaryProb (expMeasure 1) 1 1 2 1 0 ∧
    (∀ n : ℕ, 0 ≤ singleGoodStationaryProb (expMeasure 1) 1 1 2 1 n) ∧
    (∑ n ∈ Finset.range 3, singleGoodStationaryProb (expMeasure 1) 1 1 2 1 n = 1) ∧
    singleGoodStationaryProb (expMeasure 1) 1 1 3 1 0 ≤
      singleGoodStationaryProb (expMeasure 1) 1 1 2 1 0 ∧
    singleGoodStationaryProb (expMeasure 1) 1 1 2 2 0 ≤
      singleGoodStationaryProb (expMeasure 1) 1 1 2 1 0 := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hsupp := expMeasure_one_Iic_zero
  have hmean : meanInstallationTime (expMeasure 1) 1 = 1 - Real.exp (-1) := by
    have hcon : Set.EqOn (fun x ↦ 1 - cdf (expMeasure 1) x) (fun x ↦ Real.exp (-x))
        (Set.Ioc 0 1) := fun x hx ↦ by
      dsimp only; rw [cdf_expMeasure_eq zero_lt_one x,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hx.1.le hnot, one_mul]; ring
    rw [meanInstallationTime_eq_integral_one_sub_cdf
        (measure_mono_null Set.Iio_subset_Iic_self hsupp) zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc hcon,
      ← intervalIntegral.integral_of_le zero_le_one, integral_exp_neg_one]; simp
  exact ⟨hprob, hsupp, hmean,
    singleGoodStationaryProb_zero_pos hsupp zero_lt_one zero_lt_one zero_lt_one,
    fun n ↦ singleGoodStationaryProb_nonneg hsupp zero_lt_one zero_lt_one zero_lt_one n,
    sum_singleGoodStationaryProb (expMeasure 1) 1 1 2 1,
    singleGoodStationaryProb_zero_antitone_S hsupp zero_lt_one zero_lt_one zero_lt_one (by omega),
    singleGoodStationaryProb_zero_antitone_K hsupp zero_lt_one zero_lt_one zero_lt_one (by omega)⟩

end Lemma2

end Papers.arxiv_2308_12640

end
