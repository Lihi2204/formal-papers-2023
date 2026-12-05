module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Banawan, Ahmed Arafa, Karim G.
   Seddik, "Timely Multi-Process Estimation Over Erasure Channels With and Without Feedback:
   Signal-Independent Policies", arXiv:2303.13485 (v2), https://arxiv.org/abs/2303.13485.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13485.SystemModel
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Stationary Waiting Policies: Epoch Reformulations

This module formalizes Section 3 of Banawan, Arafa, and Seddik (`arXiv:2303.13485v2`),
establishing the stationary waiting-time reformulations for multi-process Ornstein–Uhlenbeck
remote estimation over memoryless erasure channels with and without erasure status feedback,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.13485».geomTrialsMeasure`,
  `Papers.«arxiv-2303.13485».expectedGeomTrials`, and
  `Papers.«arxiv-2303.13485».waldGeomSumMean`: shifted geometric trial distribution on
  $\{1, 2, \dots\}$ with success probability $1 - \epsilon$, mean trial count
  $\mathbb{E}[M] = 1 / (1 - \epsilon)$, and Wald's geometric-sum expectation
  $\mathbb{E}[M] \cdot \mu_0 = \mu_0 / (1 - \epsilon)$.
* `Papers.«arxiv-2303.13485».mafAttemptTime`, `Papers.«arxiv-2303.13485».mafDeliveryTime`,
  `Papers.«arxiv-2303.13485».mafUnaggEpoch`, `Papers.«arxiv-2303.13485».mafAggWait`,
  `Papers.«arxiv-2303.13485».mafEpochService`,
  `Papers.«arxiv-2303.13485».mafExpectedEpochService`,
  `Papers.«arxiv-2303.13485».mafSamplingConstraintLHS`,
  `Papers.«arxiv-2303.13485».lemma_reformulation_presence_of_feedback`, and
  `Papers.«arxiv-2303.13485».remark_1_sampling_constraint_activity`: Maximum-Age-First (MAF)
  epoch timing, waiting-time aggregation at the beginning of each epoch, sampling constraint
  equivalence, and constraint activity analysis in the presence of erasure feedback.
* `Papers.«arxiv-2303.13485».rrRoundWait`, `Papers.«arxiv-2303.13485».rrRoundService`,
  `Papers.«arxiv-2303.13485».rrUnaggEpoch`, `Papers.«arxiv-2303.13485».rrAggEpoch`,
  `Papers.«arxiv-2303.13485».rrExpectedEpoch`,
  `Papers.«arxiv-2303.13485».rrSamplingConstraintLHS`,
  `Papers.«arxiv-2303.13485».lemma_reformulation_absence_of_feedback`,
  `Papers.«arxiv-2303.13485».rrSamplingConstraint_indep_eps`, and
  `Papers.«arxiv-2303.13485».maf_eq_rr_at_zero_erasure`: Round-Robin (RR) round-level
  waiting-time aggregation, sampling constraint invariance with respect to erasure probability,
  and equivalence between MAF and RR at zero erasure probability.

## Source correspondence

* Section 3.1, equations (12)–(21) (and Section 4, eq. (40)), Lemma 1, and Remark 1:
  `mafAttemptTime`, `mafDeliveryTime`, `mafUnaggEpoch`, `mafAggWait`, `mafEpochService`,
  `mafExpectedEpochService`, `mafSamplingConstraintLHS`,
  `lemma_reformulation_presence_of_feedback`, and `remark_1_sampling_constraint_activity`.
* Section 3.2, equations (22)–(26) (and Section 5, eq. (85)), Lemma 2, and Remarks 2–4:
  `rrRoundWait`, `rrRoundService`, `rrUnaggEpoch`, `rrAggEpoch`, `rrExpectedEpoch`,
  `rrSamplingConstraintLHS`, `lemma_reformulation_absence_of_feedback`,
  `rrSamplingConstraint_indep_eps`, and `maf_eq_rr_at_zero_erasure`.
-/

@[expose] public section

namespace Papers.arxiv_2303_13485

open MeasureTheory ProbabilityTheory Set Filter BigOperators

section GeometricTrialCountAndWald

/-- Success probability $p = 1 - \epsilon \in [0, 1]$ packaged as a `unitInterval` element for a
memoryless erasure channel with erasure probability $\epsilon \in [0, 1)$. -/
def geomTrialsSuccessProb (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : unitInterval :=
  ⟨1 - ε, sub_nonneg.mpr (le_of_lt hε₁), sub_le_self 1 hε₀⟩

/-- Real coercion of `geomTrialsSuccessProb ε hε₀ hε₁` equals $1 - \epsilon$. -/
@[simp]
theorem geomTrialsSuccessProb_coe (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (geomTrialsSuccessProb ε hε₀ hε₁ : ℝ) = 1 - ε := rfl

/-- When $\epsilon < 1$, the success probability `geomTrialsSuccessProb ε hε₀ hε₁` is nonzero. -/
theorem geomTrialsSuccessProb_ne_zero (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    geomTrialsSuccessProb ε hε₀ hε₁ ≠ 0 := by
  intro h
  have hval : (geomTrialsSuccessProb ε hε₀ hε₁ : ℝ) = 0 := congrArg Subtype.val h
  simp only [geomTrialsSuccessProb_coe] at hval
  linarith

/-- Geometric failure-count measure on `ℕ` with success probability $1 - \epsilon$ for an erasure
channel with $\epsilon \in [0, 1)$; the total number of transmission attempts is $n + 1$. -/
noncomputable def geomTrialsMeasure (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : Measure ℕ :=
  ProbabilityTheory.geometricMeasure (geomTrialsSuccessProb ε hε₀ hε₁)

/-- Definitional expansion of `geomTrialsMeasure`. -/
theorem geomTrialsMeasure_def (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    geomTrialsMeasure ε hε₀ hε₁ =
      ProbabilityTheory.geometricMeasure (geomTrialsSuccessProb ε hε₀ hε₁) := rfl

/-- Real probability mass of `{n}` under `geomTrialsMeasure ε hε₀ hε₁` is
$\epsilon^n (1 - \epsilon)$. -/
theorem geomTrialsMeasure_real_singleton (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (n : ℕ) :
    (geomTrialsMeasure ε hε₀ hε₁).real {n} = ε ^ n * (1 - ε) := by
  have hp : geomTrialsSuccessProb ε hε₀ hε₁ ≠ 0 := geomTrialsSuccessProb_ne_zero ε hε₀ hε₁
  rw [geomTrialsMeasure_def, ProbabilityTheory.geometricMeasure_real_singleton hp]
  simp [sub_sub_cancel]

/-- Expected number of transmission attempts $\mathbb{E}[M] = \sum_{n=0}^{\infty}
\epsilon^n (1 - \epsilon)(n + 1)$ until the first unerased reception. -/
noncomputable def expectedGeomTrials (ε : ℝ) : ℝ :=
  ∑' n : ℕ, ε ^ n * (1 - ε) * ((n + 1 : ℕ) : ℝ)

/-- Definitional expansion of `expectedGeomTrials`. -/
theorem expectedGeomTrials_def (ε : ℝ) :
    expectedGeomTrials ε = ∑' n : ℕ, ε ^ n * (1 - ε) * ((n + 1 : ℕ) : ℝ) := rfl

/-- Integration of the shifted attempt count `n + 1` against `geomTrialsMeasure ε hε₀ hε₁` equals
`expectedGeomTrials ε`. -/
theorem integral_geomTrialsMeasure_eq_expectedGeomTrials (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ∂(geomTrialsMeasure ε hε₀ hε₁) = expectedGeomTrials ε := by
  have hp : geomTrialsSuccessProb ε hε₀ hε₁ ≠ 0 := geomTrialsSuccessProb_ne_zero ε hε₀ hε₁
  rw [geomTrialsMeasure_def,
    ProbabilityTheory.integral_geometricMeasure hp,
    expectedGeomTrials_def]
  congr with n
  simp [sub_sub_cancel, smul_eq_mul]

/-- Closed-form expectation $\mathbb{E}[M] = 1 / (1 - \epsilon)$ for a geometric trial count on
$\{1, 2, \dots\}$ with erasure probability $0 \le \epsilon < 1$. -/
theorem expectedGeomTrials_eq {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    expectedGeomTrials ε = 1 / (1 - ε) := by
  have hnorm : ‖ε‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hε₀]
    exact hε₁
  have h1 : HasSum (fun n : ℕ ↦ (n : ℝ) * ε ^ n) (ε / (1 - ε) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 : HasSum (fun n : ℕ ↦ ε ^ n) (1 / (1 - ε)) := by
    simpa [one_div] using hasSum_geometric_of_lt_one hε₀ hε₁
  have hsum : HasSum (fun n : ℕ ↦ ((n : ℝ) * ε ^ n + ε ^ n) * (1 - ε))
      ((ε / (1 - ε) ^ 2 + 1 / (1 - ε)) * (1 - ε)) :=
    (h1.add h2).mul_right (1 - ε)
  have hterm : (fun n : ℕ ↦ ((n : ℝ) * ε ^ n + ε ^ n) * (1 - ε)) =
      fun n : ℕ ↦ ε ^ n * (1 - ε) * ((n + 1 : ℕ) : ℝ) := by
    ext n
    push_cast
    ring
  have hne : 1 - ε ≠ 0 := sub_ne_zero.mpr (ne_of_gt hε₁)
  have hval : (ε / (1 - ε) ^ 2 + 1 / (1 - ε)) * (1 - ε) = 1 / (1 - ε) := by
    field_simp [hne]
    ring
  rw [expectedGeomTrials_def, ← hterm, hsum.tsum_eq, hval]

/-- At zero erasure probability $\epsilon = 0$, the expected number of trials is $1$. -/
@[simp]
theorem expectedGeomTrials_zero : expectedGeomTrials 0 = 1 := by
  rw [expectedGeomTrials_eq le_rfl zero_lt_one]
  norm_num

/-- For $0 \le \epsilon < 1$, the expected number of geometric trials satisfies
$1 \le \mathbb{E}[M]$. -/
theorem one_le_expectedGeomTrials {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    1 ≤ expectedGeomTrials ε := by
  rw [expectedGeomTrials_eq hε₀ hε₁]
  exact one_le_one_div (sub_pos.mpr hε₁) (sub_le_self 1 hε₀)

/-- Wald's identity expectation $\mathbb{E}[M] \cdot \mu_0$ for the sum of $M$ i.i.d. random
variables of mean $\mu_0$ stopped at a geometric trial count $M$. -/
noncomputable def waldGeomSumMean (ε meanUnit : ℝ) : ℝ :=
  expectedGeomTrials ε * meanUnit

/-- Definitional expansion of `waldGeomSumMean`. -/
theorem waldGeomSumMean_def (ε meanUnit : ℝ) :
    waldGeomSumMean ε meanUnit = expectedGeomTrials ε * meanUnit := rfl

/-- Closed-form Wald geometric-sum expectation $\mu_0 / (1 - \epsilon)$ for $0 \le \epsilon < 1$. -/
theorem waldGeomSumMean_eq {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (meanUnit : ℝ) :
    waldGeomSumMean ε meanUnit = meanUnit / (1 - ε) := by
  rw [waldGeomSumMean_def, expectedGeomTrials_eq hε₀ hε₁, one_div_mul_eq_div]

/-- At $\epsilon = 0$, Wald's geometric-sum expectation reduces to the single-step mean. -/
@[simp]
theorem waldGeomSumMean_zero_eps (meanUnit : ℝ) :
    waldGeomSumMean 0 meanUnit = meanUnit := by
  simp [waldGeomSumMean_def]

/-- For $0 \le \epsilon < 1$ and $\mu_0 \ge 0$, `waldGeomSumMean ε meanUnit` is nonnegative. -/
theorem waldGeomSumMean_nonneg {ε meanUnit : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hm : 0 ≤ meanUnit) : 0 ≤ waldGeomSumMean ε meanUnit := by
  rw [waldGeomSumMean_eq hε₀ hε₁]
  exact div_nonneg hm (sub_nonneg.mpr (le_of_lt hε₁))

end GeometricTrialCountAndWald

section MAFEpochWithFeedback

/-- Sampling instant $S_i^{[k]}(m) = D_i^{[k-1]} + \sum_{j < m} Y_i^{[k]}(j) +
\sum_{j \le m} W_i^{[k]}(j)$ of the `(m + 1)`-st transmission attempt (0-indexed `m`) under MAF
scheduling with erasure feedback. -/
def mafAttemptTime (D_prev : ℝ) (Y W : ℕ → ℝ) (m : ℕ) : ℝ :=
  D_prev + (∑ j ∈ Finset.range m, Y j) + (∑ j ∈ Finset.range (m + 1), W j)

/-- Definitional expansion of `mafAttemptTime`. -/
theorem mafAttemptTime_def (D_prev : ℝ) (Y W : ℕ → ℝ) (m : ℕ) :
    mafAttemptTime D_prev Y W m =
      D_prev + (∑ j ∈ Finset.range m, Y j) + (∑ j ∈ Finset.range (m + 1), W j) := rfl

/-- The first sampling attempt (`m = 0`) occurs at $D_{\mathrm{prev}} + W(0)$. -/
@[simp]
theorem mafAttemptTime_zero (D_prev : ℝ) (Y W : ℕ → ℝ) :
    mafAttemptTime D_prev Y W 0 = D_prev + W 0 := by
  simp [mafAttemptTime_def]

/-- Recurrence relating consecutive MAF sampling attempt instants. -/
theorem mafAttemptTime_succ (D_prev : ℝ) (Y W : ℕ → ℝ) (m : ℕ) :
    mafAttemptTime D_prev Y W (m + 1) = mafAttemptTime D_prev Y W m + Y m + W (m + 1) := by
  simp only [mafAttemptTime_def, Finset.sum_range_succ]
  ring

/-- Delivery instant $D_i^{[k]} = S_i^{[k]}(M) + Y_i^{[k]}(M)$ after `M + 1` transmission attempts
(0-indexed final successful attempt `M`) under MAF scheduling with feedback. -/
def mafDeliveryTime (D_prev : ℝ) (Y W : ℕ → ℝ) (M : ℕ) : ℝ :=
  mafAttemptTime D_prev Y W M + Y M

/-- Definitional expansion of `mafDeliveryTime`. -/
theorem mafDeliveryTime_def (D_prev : ℝ) (Y W : ℕ → ℝ) (M : ℕ) :
    mafDeliveryTime D_prev Y W M = mafAttemptTime D_prev Y W M + Y M := rfl

/-- At `M = 0` (single-attempt delivery), `mafDeliveryTime` equals
$D_{\mathrm{prev}} + W(0) + Y(0)$. -/
@[simp]
theorem mafDeliveryTime_zero (D_prev : ℝ) (Y W : ℕ → ℝ) :
    mafDeliveryTime D_prev Y W 0 = D_prev + W 0 + Y 0 := by
  simp [mafDeliveryTime_def]

/-- Total inter-delivery elapsed duration $D_i^{[k]} - D_i^{[k-1]}$ decomposes into the sum of
all `M + 1` waiting times plus all `M + 1` service times. -/
theorem mafDeliveryTime_sub_eq (D_prev : ℝ) (Y W : ℕ → ℝ) (M : ℕ) :
    mafDeliveryTime D_prev Y W M - D_prev =
      (∑ j ∈ Finset.range (M + 1), W j) + (∑ j ∈ Finset.range (M + 1), Y j) := by
  simp only [mafDeliveryTime_def, mafAttemptTime_def, Finset.sum_range_succ]
  ring

/-- Unaggregated MAF epoch duration $\Gamma = \sum_{k} \sum_{m < M_k} (W^{[k]}(m) + Y^{[k]}(m))$
across all $K$ processes with per-process attempt counts `M k`. -/
def mafUnaggEpoch (K : ℕ) (M : Fin K → ℕ) (W Y : Fin K → ℕ → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m ∈ Finset.range (M k), (W k m + Y k m)

/-- Definitional expansion of `mafUnaggEpoch`. -/
theorem mafUnaggEpoch_def (K : ℕ) (M : Fin K → ℕ) (W Y : Fin K → ℕ → ℝ) :
    mafUnaggEpoch K M W Y = ∑ k : Fin K, ∑ m ∈ Finset.range (M k), (W k m + Y k m) := rfl

/-- Total waiting time $W = \sum_{k} \sum_{m < M_k} W^{[k]}(m)$ aggregated across all attempts
in a typical MAF epoch. -/
def mafAggWait (K : ℕ) (M : Fin K → ℕ) (W : Fin K → ℕ → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m ∈ Finset.range (M k), W k m

/-- Definitional expansion of `mafAggWait`. -/
theorem mafAggWait_def (K : ℕ) (M : Fin K → ℕ) (W : Fin K → ℕ → ℝ) :
    mafAggWait K M W = ∑ k : Fin K, ∑ m ∈ Finset.range (M k), W k m := rfl

/-- Total service time $\tilde{Y} = \sum_{k} \sum_{m < M_k} Y^{[k]}(m)$ accumulated across all
transmission attempts in a typical MAF epoch. -/
def mafEpochService (K : ℕ) (M : Fin K → ℕ) (Y : Fin K → ℕ → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m ∈ Finset.range (M k), Y k m

/-- Definitional expansion of `mafEpochService`. -/
theorem mafEpochService_def (K : ℕ) (M : Fin K → ℕ) (Y : Fin K → ℕ → ℝ) :
    mafEpochService K M Y = ∑ k : Fin K, ∑ m ∈ Finset.range (M k), Y k m := rfl

/-- Waiting-time aggregation invariance of MAF epoch duration: grouping all waiting times into
`mafAggWait K M W` at the beginning of the epoch leaves the total epoch duration invariant. -/
theorem mafUnaggEpoch_eq_agg (K : ℕ) (M : Fin K → ℕ) (W Y : Fin K → ℕ → ℝ) :
    mafUnaggEpoch K M W Y = mafAggWait K M W + mafEpochService K M Y := by
  simp only [mafUnaggEpoch_def, mafAggWait_def, mafEpochService_def, Finset.sum_add_distrib]

/-- Nonnegativity of `mafAggWait` whenever every individual attempt waiting time is nonnegative. -/
theorem mafAggWait_nonneg {K : ℕ} {M : Fin K → ℕ} {W : Fin K → ℕ → ℝ}
    (hW : ∀ k m, 0 ≤ W k m) : 0 ≤ mafAggWait K M W :=
  Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦ hW k m

/-- Placing the entire aggregated waiting time $W^*$ before the first attempt of process `k₀`
(provided $1 \le M(k_0)$) and zero elsewhere realizes `mafAggWait K M W = W^*`. -/
theorem mafAggWait_single {K : ℕ} (M : Fin K → ℕ) (k₀ : Fin K) (hM : 1 ≤ M k₀) (W_star : ℝ) :
    mafAggWait K M (fun k m ↦ if k = k₀ ∧ m = 0 then W_star else 0) = W_star := by
  rw [mafAggWait_def]
  have hinner : ∀ k : Fin K,
      (∑ m ∈ Finset.range (M k), if k = k₀ ∧ m = 0 then W_star else 0) =
        if k = k₀ then W_star else 0 := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      have h0 : 0 ∈ Finset.range (M k) := Finset.mem_range.mpr hM
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm
        simp [hm]
      · intro habs
        exact False.elim (habs h0)
    · simp [hk]
  simp [hinner]

/-- Expected total service time $\mathbb{E}[\tilde{Y}] = K \cdot \mathbb{E}[M] \cdot (1/\mu)$ in a
typical MAF epoch across $K$ processes with erasure probability $\epsilon$ and service rate $\mu$.
-/
noncomputable def mafExpectedEpochService (K : ℕ) (ε μ : ℝ) : ℝ :=
  (K : ℝ) * waldGeomSumMean ε (1 / μ)

/-- Definitional expansion of `mafExpectedEpochService`. -/
theorem mafExpectedEpochService_def (K : ℕ) (ε μ : ℝ) :
    mafExpectedEpochService K ε μ = (K : ℝ) * waldGeomSumMean ε (1 / μ) := rfl

/-- Closed-form expected MAF epoch service time $\mathbb{E}[\tilde{Y}] = K / (\mu (1 - \epsilon))$
for $0 \le \epsilon < 1$ and $\mu > 0$. -/
theorem mafExpectedEpochService_eq (K : ℕ) {ε μ : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hμ : 0 < μ) :
    mafExpectedEpochService K ε μ = (K : ℝ) / (μ * (1 - ε)) := by
  rw [mafExpectedEpochService_def, waldGeomSumMean_eq hε₀ hε₁ (1 / μ)]
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  have hε0 : 1 - ε ≠ 0 := sub_ne_zero.mpr (ne_of_gt hε₁)
  field_simp [hμ0, hε0]

/-- Expected MAF epoch duration $\mathbb{E}[\Gamma] = \mathbb{E}[W] + \mathbb{E}[\tilde{Y}]$
given expected aggregated epoch waiting time `EW`. -/
noncomputable def mafExpectedEpoch (K : ℕ) (ε μ EW : ℝ) : ℝ :=
  EW + mafExpectedEpochService K ε μ

/-- Definitional expansion of `mafExpectedEpoch`. -/
theorem mafExpectedEpoch_def (K : ℕ) (ε μ EW : ℝ) :
    mafExpectedEpoch K ε μ EW = EW + mafExpectedEpochService K ε μ := rfl

/-- Closed-form expected MAF epoch duration $\mathbb{E}[W] + K / (\mu (1 - \epsilon))$. -/
theorem mafExpectedEpoch_eq (K : ℕ) {ε μ : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hμ : 0 < μ)
    (EW : ℝ) : mafExpectedEpoch K ε μ EW = EW + (K : ℝ) / (μ * (1 - ε)) := by
  rw [mafExpectedEpoch_def, mafExpectedEpochService_eq K hε₀ hε₁ hμ]

/-- Expected MAF epoch duration is strictly positive when $K > 0$, $0 \le \epsilon < 1$, $\mu > 0$,
and $\mathbb{E}[W] \ge 0$. -/
theorem mafExpectedEpoch_pos {K : ℕ} (hK : 0 < K) {ε μ EW : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hμ : 0 < μ) (hEW : 0 ≤ EW) : 0 < mafExpectedEpoch K ε μ EW := by
  rw [mafExpectedEpoch_eq K hε₀ hε₁ hμ]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hden : 0 < μ * (1 - ε) := mul_pos hμ (sub_pos.mpr hε₁)
  linarith [div_pos hKpos hden]

/-- Left-hand side $(1 - \epsilon)(\mathbb{E}[W] + \mathbb{E}[\tilde{Y}])$ of the stationary MAF
per-process sampling frequency constraint. -/
noncomputable def mafSamplingConstraintLHS (K : ℕ) (ε μ EW : ℝ) : ℝ :=
  (1 - ε) * (EW + mafExpectedEpochService K ε μ)

/-- Definitional expansion of `mafSamplingConstraintLHS`. -/
theorem mafSamplingConstraintLHS_def (K : ℕ) (ε μ EW : ℝ) :
    mafSamplingConstraintLHS K ε μ EW = (1 - ε) * (EW + mafExpectedEpochService K ε μ) := rfl

/-- Factorization of `mafSamplingConstraintLHS` in terms of `mafExpectedEpoch`. -/
theorem mafSamplingConstraintLHS_eq_mul_expectedEpoch (K : ℕ) (ε μ EW : ℝ) :
    mafSamplingConstraintLHS K ε μ EW = (1 - ε) * mafExpectedEpoch K ε μ EW := rfl

/-- Simplified form $(1 - \epsilon)\mathbb{E}[W] + K / \mu$ of the stationary MAF sampling
constraint left-hand side. -/
theorem mafSamplingConstraintLHS_eq (K : ℕ) {ε μ : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hμ : 0 < μ)
    (EW : ℝ) : mafSamplingConstraintLHS K ε μ EW = (1 - ε) * EW + (K : ℝ) / μ := by
  rw [mafSamplingConstraintLHS_def, mafExpectedEpochService_eq K hε₀ hε₁ hμ]
  have hε0 : 1 - ε ≠ 0 := sub_ne_zero.mpr (ne_of_gt hε₁)
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  field_simp [hε0, hμ0]

/-- Equivalence of the stationary MAF sampling constraint
$(1 - \epsilon)(\mathbb{E}[W] + \mathbb{E}[\tilde{Y}]) \ge K / f_{\max}$ with the explicit lower
bound $\mathbb{E}[W] \ge \frac{1}{1 - \epsilon}\left(\frac{K}{f_{\max}} - \frac{K}{\mu}\right)$.
-/
theorem mafSamplingConstraint_iff (K : ℕ) {ε μ : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hμ : 0 < μ)
    (fmax EW : ℝ) :
    mafSamplingConstraintLHS K ε μ EW ≥ (K : ℝ) / fmax ↔
      EW ≥ (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) := by
  rw [mafSamplingConstraintLHS_eq K hε₀ hε₁ hμ]
  have hpos : 0 < 1 - ε := sub_pos.mpr hε₁
  have hne : 1 - ε ≠ 0 := ne_of_gt hpos
  constructor
  · intro h
    have h1 : (K : ℝ) / fmax - (K : ℝ) / μ ≤ (1 - ε) * EW := by linarith
    have h2 : (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) ≤
        (1 / (1 - ε)) * ((1 - ε) * EW) :=
      mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr (le_of_lt hpos))
    have hcancel : (1 / (1 - ε)) * ((1 - ε) * EW) = EW := by
      field_simp [hne]
    linarith
  · intro h
    have h1 : (1 - ε) * ((1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ)) ≤ (1 - ε) * EW :=
      mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    have hcancel : (1 - ε) * ((1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ)) =
        (K : ℝ) / fmax - (K : ℝ) / μ := by
      field_simp [hne]
    linarith

/-- Objective value $g(\overline{\mathrm{mse}}_{\mathrm{MAF}}^{[1]}, \dots,
\overline{\mathrm{mse}}_{\mathrm{MAF}}^{[K]})$ evaluated on a stationary MAF policy with random
epoch length $\Gamma$ and expected waiting time `EW`. -/
noncomputable def mafPolicyObj {K : ℕ} (sys : MultiProcessOUSystem K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Γ : Ω → ℝ) (EW : ℝ) (g : (Fin K → ℝ) → ℝ) : ℝ :=
  g (fun k ↦ stationaryProcessMSE (sys.θ k) (sys.σ k) sys.μ
    (mafExpectedEpoch K sys.ε sys.μ EW)
    (∫ ω, Real.exp (-2 * sys.θ k * Γ ω) ∂P))

/-- Equivalence of stationary waiting policy optimization under MAF scheduling with erasure
feedback: unaggregated per-attempt waiting policies `W : Ω → Fin K → ℕ → ℝ` (`W ≥ 0`) and
aggregated beginning-of-epoch waiting policies `W_agg : Ω → ℝ` (`W_agg ≥ 0`) induce identical
epoch durations, identical stationary per-process MSEs, identical objective values under any
objective `g : (Fin K → ℝ) → ℝ`, identical sampling constraints, and identical feasible objective
value sets (hence identical infimal objective values). -/
theorem lemma_reformulation_presence_of_feedback {K : ℕ} (sys : MultiProcessOUSystem K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Fin K → ℕ) (hM : ∀ ω, 1 ≤ M ω ⟨0, sys.hK⟩)
    (Y : Ω → Fin K → ℕ → ℝ) (g : (Fin K → ℝ) → ℝ) :
    (∀ (W : Ω → Fin K → ℕ → ℝ), (∀ ω k m, 0 ≤ W ω k m) →
      let W_agg : Ω → ℝ := fun ω ↦ mafAggWait K (M ω) (W ω)
      (∀ ω, 0 ≤ W_agg ω) ∧
        (∀ ω, mafUnaggEpoch K (M ω) (W ω) (Y ω) = W_agg ω + mafEpochService K (M ω) (Y ω)) ∧
        (∀ k : Fin K,
          stationaryProcessMSE (sys.θ k) (sys.σ k) sys.μ
            (mafExpectedEpoch K sys.ε sys.μ (∫ ω, mafAggWait K (M ω) (W ω) ∂P))
            (∫ ω, Real.exp (-2 * sys.θ k * mafUnaggEpoch K (M ω) (W ω) (Y ω)) ∂P) =
          stationaryProcessMSE (sys.θ k) (sys.σ k) sys.μ
            (mafExpectedEpoch K sys.ε sys.μ (∫ ω, W_agg ω ∂P))
            (∫ ω, Real.exp (-2 * sys.θ k * (W_agg ω + mafEpochService K (M ω) (Y ω))) ∂P))) ∧
    (∀ (W_agg : Ω → ℝ), (∀ ω, 0 ≤ W_agg ω) →
      let W_unagg : Ω → Fin K → ℕ → ℝ :=
        fun ω k m ↦ if k = ⟨0, sys.hK⟩ ∧ m = 0 then W_agg ω else 0
      (∀ ω k m, 0 ≤ W_unagg ω k m) ∧
        (∀ ω, mafAggWait K (M ω) (W_unagg ω) = W_agg ω) ∧
        (∀ ω, mafUnaggEpoch K (M ω) (W_unagg ω) (Y ω) =
          W_agg ω + mafEpochService K (M ω) (Y ω))) ∧
    ({ obj : ℝ | ∃ (W : Ω → Fin K → ℕ → ℝ),
        (∀ ω k m, 0 ≤ W ω k m) ∧
        Integrable (fun ω ↦ mafAggWait K (M ω) (W ω)) P ∧
        mafSamplingConstraintLHS K sys.ε sys.μ (∫ ω, mafAggWait K (M ω) (W ω) ∂P) ≥
          (K : ℝ) / sys.fmax ∧
        obj = mafPolicyObj sys P (fun ω ↦ mafUnaggEpoch K (M ω) (W ω) (Y ω))
          (∫ ω, mafAggWait K (M ω) (W ω) ∂P) g } =
      { obj : ℝ | ∃ (W_agg : Ω → ℝ),
        (∀ ω, 0 ≤ W_agg ω) ∧
        Integrable W_agg P ∧
        mafSamplingConstraintLHS K sys.ε sys.μ (∫ ω, W_agg ω ∂P) ≥ (K : ℝ) / sys.fmax ∧
        obj = mafPolicyObj sys P (fun ω ↦ W_agg ω + mafEpochService K (M ω) (Y ω))
          (∫ ω, W_agg ω ∂P) g }) := by
  refine ⟨?_, ?_, ?_⟩
  · intro W hW
    refine ⟨fun ω ↦ mafAggWait_nonneg (hW ω), fun ω ↦ mafUnaggEpoch_eq_agg K (M ω) (W ω) (Y ω), ?_⟩
    intro k
    congr 1
    refine congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) ?_
    ext ω
    rw [mafUnaggEpoch_eq_agg]
  · intro W_agg hW_agg
    refine ⟨?_, fun ω ↦ mafAggWait_single (M ω) ⟨0, sys.hK⟩ (hM ω) (W_agg ω), ?_⟩
    · intro ω k m
      dsimp only
      split_ifs
      · exact hW_agg ω
      · exact le_rfl
    · intro ω
      rw [mafUnaggEpoch_eq_agg, mafAggWait_single (M ω) ⟨0, sys.hK⟩ (hM ω) (W_agg ω)]
  · ext obj
    constructor
    · rintro ⟨W, hW, hint, hcons, hobj⟩
      refine ⟨fun ω ↦ mafAggWait K (M ω) (W ω), fun ω ↦ mafAggWait_nonneg (hW ω),
        hint, hcons, ?_⟩
      rw [hobj]
      simp only [mafPolicyObj]
      congr 1
      ext k
      congr 1
      refine congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) ?_
      ext ω
      rw [mafUnaggEpoch_eq_agg]
    · rintro ⟨W_agg, hW_agg, hint, hcons, hobj⟩
      let W_unagg : Ω → Fin K → ℕ → ℝ :=
        fun ω k m ↦ if k = ⟨0, sys.hK⟩ ∧ m = 0 then W_agg ω else 0
      have hagg_eq : (fun ω ↦ mafAggWait K (M ω) (W_unagg ω)) = W_agg := by
        ext ω
        exact mafAggWait_single (M ω) ⟨0, sys.hK⟩ (hM ω) (W_agg ω)
      refine ⟨W_unagg, ?_, ?_, ?_, ?_⟩
      · intro ω k m
        dsimp only [W_unagg]
        split_ifs
        · exact hW_agg ω
        · exact le_rfl
      · rwa [hagg_eq]
      · rwa [hagg_eq]
      · rw [hagg_eq, hobj]
        simp only [mafPolicyObj]
        congr 1
        ext k
        congr 1
        refine congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) ?_
        ext ω
        rw [mafUnaggEpoch_eq_agg, mafAggWait_single (M ω) ⟨0, sys.hK⟩ (hM ω) (W_agg ω)]

/-- Corollary of `lemma_reformulation_presence_of_feedback`: the infimal objective values over
feasible unaggregated and aggregated stationary MAF waiting policies are equal. -/
theorem sInf_maf_unagg_eq_agg {K : ℕ} (sys : MultiProcessOUSystem K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Fin K → ℕ) (hM : ∀ ω, 1 ≤ M ω ⟨0, sys.hK⟩)
    (Y : Ω → Fin K → ℕ → ℝ) (g : (Fin K → ℝ) → ℝ) :
    sInf { obj : ℝ | ∃ (W : Ω → Fin K → ℕ → ℝ),
        (∀ ω k m, 0 ≤ W ω k m) ∧
        Integrable (fun ω ↦ mafAggWait K (M ω) (W ω)) P ∧
        mafSamplingConstraintLHS K sys.ε sys.μ (∫ ω, mafAggWait K (M ω) (W ω) ∂P) ≥
          (K : ℝ) / sys.fmax ∧
        obj = mafPolicyObj sys P (fun ω ↦ mafUnaggEpoch K (M ω) (W ω) (Y ω))
          (∫ ω, mafAggWait K (M ω) (W ω) ∂P) g } =
      sInf { obj : ℝ | ∃ (W_agg : Ω → ℝ),
        (∀ ω, 0 ≤ W_agg ω) ∧
        Integrable W_agg P ∧
        mafSamplingConstraintLHS K sys.ε sys.μ (∫ ω, W_agg ω ∂P) ≥ (K : ℝ) / sys.fmax ∧
        obj = mafPolicyObj sys P (fun ω ↦ W_agg ω + mafEpochService K (M ω) (Y ω))
          (∫ ω, W_agg ω ∂P) g } := by
  rw [(lemma_reformulation_presence_of_feedback sys P M hM Y g).2.2]

/-- Activity and monotonicity properties of the stationary MAF sampling constraint:
1. When $\mu \le f_{\max}$ (in particular when $f_{\max} > \mu$), the required lower bound
   $\frac{1}{1 - \epsilon}(\frac{K}{f_{\max}} - \frac{K}{\mu})$ is nonpositive, so every
   $\mathbb{E}[W] \ge 0$ satisfies the MAF sampling constraint;
2. When $f_{\max} < \mu$, the required lower bound is strictly positive and strictly increasing
   with the erasure probability $\epsilon \in [0, 1)$. -/
theorem remark_1_sampling_constraint_activity {K : ℕ} (sys : MultiProcessOUSystem K) :
    (sys.μ ≤ sys.fmax →
      (1 / (1 - sys.ε)) * ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) ≤ 0 ∧
      ∀ {EW : ℝ}, 0 ≤ EW → mafSamplingConstraintLHS K sys.ε sys.μ EW ≥ (K : ℝ) / sys.fmax) ∧
    (sys.fmax < sys.μ →
      0 < (1 / (1 - sys.ε)) * ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) ∧
      StrictMonoOn
        (fun ε : ℝ ↦ (1 / (1 - ε)) * ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ))
        (Set.Ico 0 1)) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr sys.hK
  constructor
  · intro hμf
    have hdiff : (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ ≤ 0 :=
      sub_nonpos.mpr (div_le_div_of_nonneg_left (le_of_lt hK) sys.hμ hμf)
    have hinv : 0 ≤ 1 / (1 - sys.ε) := one_div_nonneg.mpr (le_of_lt sys.one_sub_eps_pos)
    have hlb : (1 / (1 - sys.ε)) * ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hinv hdiff
    refine ⟨hlb, ?_⟩
    intro EW hEW
    exact (mafSamplingConstraint_iff K sys.hε_nonneg sys.hε_lt_one sys.hμ sys.fmax EW).mpr
      (le_trans hlb hEW)
  · intro hfμ
    have hdiff : 0 < (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ :=
      sub_pos.mpr (div_lt_div_of_pos_left hK sys.hfmax hfμ)
    have hinv : 0 < 1 / (1 - sys.ε) := one_div_pos.mpr sys.one_sub_eps_pos
    refine ⟨mul_pos hinv hdiff, ?_⟩
    intro ε₁ _ ε₂ hε₂ hlt
    have hpos₂ : 0 < 1 - ε₂ := sub_pos.mpr hε₂.2
    have hlt_den : 1 - ε₂ < 1 - ε₁ := sub_lt_sub_left hlt 1
    have hlt_inv : 1 / (1 - ε₁) < 1 / (1 - ε₂) := one_div_lt_one_div_of_lt hpos₂ hlt_den
    exact mul_lt_mul_of_pos_right hlt_inv hdiff

end MAFEpochWithFeedback

section RREpochWithoutFeedback

/-- Aggregated waiting time $W_i(m) = \sum_{k} W_i^{[k]}(m)$ at the beginning of the `m`-th
Round-Robin transmission round. -/
def rrRoundWait (K : ℕ) (W : ℕ → Fin K → ℝ) (m : ℕ) : ℝ :=
  ∑ k : Fin K, W m k

/-- Definitional expansion of `rrRoundWait`. -/
theorem rrRoundWait_def (K : ℕ) (W : ℕ → Fin K → ℝ) (m : ℕ) :
    rrRoundWait K W m = ∑ k : Fin K, W m k := rfl

/-- Total service time $\tilde{Y}_i(m) = \sum_{k} Y_i^{[k]}(m)$ across all $K$ processes during
the `m`-th Round-Robin transmission round. -/
def rrRoundService (K : ℕ) (Y : ℕ → Fin K → ℝ) (m : ℕ) : ℝ :=
  ∑ k : Fin K, Y m k

/-- Definitional expansion of `rrRoundService`. -/
theorem rrRoundService_def (K : ℕ) (Y : ℕ → Fin K → ℝ) (m : ℕ) :
    rrRoundService K Y m = ∑ k : Fin K, Y m k := rfl

/-- Unaggregated Round-Robin epoch duration
$\Gamma = \sum_{m < M} \sum_{k} (W^{[k]}(m) + Y^{[k]}(m))$ over `M` transmission rounds without
erasure feedback. -/
def rrUnaggEpoch (K M : ℕ) (W Y : ℕ → Fin K → ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, ∑ k : Fin K, (W m k + Y m k)

/-- Definitional expansion of `rrUnaggEpoch`. -/
theorem rrUnaggEpoch_def (K M : ℕ) (W Y : ℕ → Fin K → ℝ) :
    rrUnaggEpoch K M W Y = ∑ m ∈ Finset.range M, ∑ k : Fin K, (W m k + Y m k) := rfl

/-- Round-aggregated Round-Robin epoch duration
$\Gamma = \sum_{m < M} (W(m) + \sum_{k} Y^{[k]}(m))$ where all waiting in round `m` is placed at
the start of round `m`. -/
def rrAggEpoch (K M : ℕ) (W_round : ℕ → ℝ) (Y : ℕ → Fin K → ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (W_round m + rrRoundService K Y m)

/-- Definitional expansion of `rrAggEpoch`. -/
theorem rrAggEpoch_def (K M : ℕ) (W_round : ℕ → ℝ) (Y : ℕ → Fin K → ℝ) :
    rrAggEpoch K M W_round Y = ∑ m ∈ Finset.range M, (W_round m + rrRoundService K Y m) := rfl

/-- Round-level waiting-time aggregation invariance of Round-Robin epoch duration: grouping
within-round waiting times at the beginning of each round preserves the epoch duration. -/
theorem rrUnaggEpoch_eq_agg (K M : ℕ) (W Y : ℕ → Fin K → ℝ) :
    rrUnaggEpoch K M W Y = rrAggEpoch K M (rrRoundWait K W) Y := by
  simp only [rrUnaggEpoch_def, rrAggEpoch_def, rrRoundWait_def, rrRoundService_def,
    Finset.sum_add_distrib]

/-- Nonnegativity of `rrRoundWait K W m` whenever every per-process waiting time is nonnegative. -/
theorem rrRoundWait_nonneg {K : ℕ} {W : ℕ → Fin K → ℝ} (hW : ∀ m k, 0 ≤ W m k) (m : ℕ) :
    0 ≤ rrRoundWait K W m :=
  Finset.sum_nonneg fun k _ ↦ hW m k

/-- Placing the entire round waiting time `W_round m` before process `k₀` in round `m` and `0`
before all other processes realizes `rrRoundWait K W m = W_round m`. -/
theorem rrRoundWait_single {K : ℕ} (k₀ : Fin K) (W_round : ℕ → ℝ) (m : ℕ) :
    rrRoundWait K (fun r k ↦ if k = k₀ then W_round r else 0) m = W_round m := by
  simp [rrRoundWait_def]

/-- Expected Round-Robin epoch duration $\mathbb{E}[\Gamma] = \mathbb{E}[M] \cdot
(\mathbb{E}[W(m)] + K / \mu)$ across a geometric number of transmission rounds. -/
noncomputable def rrExpectedEpoch (K : ℕ) (ε μ EW_round : ℝ) : ℝ :=
  waldGeomSumMean ε (EW_round + (K : ℝ) / μ)

/-- Definitional expansion of `rrExpectedEpoch`. -/
theorem rrExpectedEpoch_def (K : ℕ) (ε μ EW_round : ℝ) :
    rrExpectedEpoch K ε μ EW_round = waldGeomSumMean ε (EW_round + (K : ℝ) / μ) := rfl

/-- Closed-form expected Round-Robin epoch duration $(\mathbb{E}[W(m)] + K / \mu) / (1 - \epsilon)$
for $0 \le \epsilon < 1$. -/
theorem rrExpectedEpoch_eq (K : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (μ EW_round : ℝ) :
    rrExpectedEpoch K ε μ EW_round = (EW_round + (K : ℝ) / μ) / (1 - ε) :=
  waldGeomSumMean_eq hε₀ hε₁ (EW_round + (K : ℝ) / μ)

/-- Left-hand side $\mathbb{E}[W(m)] + K / \mu$ of the stationary Round-Robin per-process
sampling frequency constraint in the absence of erasure feedback. -/
noncomputable def rrSamplingConstraintLHS (K : ℕ) (μ EW_round : ℝ) : ℝ :=
  EW_round + (K : ℝ) / μ

/-- Definitional expansion of `rrSamplingConstraintLHS`. -/
theorem rrSamplingConstraintLHS_def (K : ℕ) (μ EW_round : ℝ) :
    rrSamplingConstraintLHS K μ EW_round = EW_round + (K : ℝ) / μ := rfl

/-- Relation $(1 - \epsilon) \mathbb{E}[\Gamma_{\mathrm{RR}}] = \mathbb{E}[W(m)] + K / \mu$
connecting expected Round-Robin epoch duration to the Round-Robin sampling constraint. -/
theorem rrSamplingConstraint_eq_one_sub_mul_expectedEpoch (K : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1) (μ EW_round : ℝ) :
    (1 - ε) * rrExpectedEpoch K ε μ EW_round = rrSamplingConstraintLHS K μ EW_round := by
  rw [rrExpectedEpoch_eq K hε₀ hε₁ μ EW_round, rrSamplingConstraintLHS_def]
  have hne : 1 - ε ≠ 0 := sub_ne_zero.mpr (ne_of_gt hε₁)
  field_simp [hne]

/-- Equivalence of the stationary Round-Robin sampling constraint
$\mathbb{E}[W(m)] + K / \mu \ge K / f_{\max}$ with $\mathbb{E}[W(m)] \ge K / f_{\max} - K / \mu$.
-/
theorem rrSamplingConstraint_iff (K : ℕ) (μ fmax EW_round : ℝ) :
    rrSamplingConstraintLHS K μ EW_round ≥ (K : ℝ) / fmax ↔
      EW_round ≥ (K : ℝ) / fmax - (K : ℝ) / μ := by
  rw [rrSamplingConstraintLHS_def]
  constructor <;> intro h <;> linarith

/-- Objective value $g(\overline{\mathrm{mse}}_{\mathrm{RR}}^{[1]}, \dots,
\overline{\mathrm{mse}}_{\mathrm{RR}}^{[K]})$ evaluated on a stationary Round-Robin policy with
random epoch length $\Gamma$ and expected per-round waiting time `EW_round`. -/
noncomputable def rrPolicyObj {K : ℕ} (sys : MultiProcessOUSystem K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Γ : Ω → ℝ) (EW_round : ℝ) (g : (Fin K → ℝ) → ℝ) : ℝ :=
  g (fun k ↦ stationaryProcessMSE (sys.θ k) (sys.σ k) sys.μ
    (rrExpectedEpoch K sys.ε sys.μ EW_round)
    (∫ ω, Real.exp (-2 * sys.θ k * Γ ω) ∂P))

/-- Equivalence of stationary waiting policy optimization under Round-Robin scheduling in the
absence of erasure feedback: unaggregated per-sample waiting policies `W : Ω → ℕ → Fin K → ℝ`
(`W ≥ 0`) and round-aggregated waiting policies `W_round : Ω → ℕ → ℝ` (`W_round ≥ 0`) induce
identical epoch durations, identical stationary per-process MSEs, identical objective values,
identical sampling constraints, and identical feasible objective value sets. -/
theorem lemma_reformulation_absence_of_feedback {K : ℕ} (sys : MultiProcessOUSystem K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → ℕ) (Y : Ω → ℕ → Fin K → ℝ) (g : (Fin K → ℝ) → ℝ) :
    (∀ (W : Ω → ℕ → Fin K → ℝ), (∀ ω m k, 0 ≤ W ω m k) →
      let W_round : Ω → ℕ → ℝ := fun ω m ↦ rrRoundWait K (W ω) m
      (∀ ω m, 0 ≤ W_round ω m) ∧
        (∀ ω, rrUnaggEpoch K (M ω) (W ω) (Y ω) = rrAggEpoch K (M ω) (W_round ω) (Y ω)) ∧
        (∀ k : Fin K,
          stationaryProcessMSE (sys.θ k) (sys.σ k) sys.μ
            (rrExpectedEpoch K sys.ε sys.μ (∫ ω, rrRoundWait K (W ω) 0 ∂P))
            (∫ ω, Real.exp (-2 * sys.θ k * rrUnaggEpoch K (M ω) (W ω) (Y ω)) ∂P) =
          stationaryProcessMSE (sys.θ k) (sys.σ k) sys.μ
            (rrExpectedEpoch K sys.ε sys.μ (∫ ω, W_round ω 0 ∂P))
            (∫ ω, Real.exp (-2 * sys.θ k * rrAggEpoch K (M ω) (W_round ω) (Y ω)) ∂P))) ∧
    (∀ (W_round : Ω → ℕ → ℝ), (∀ ω m, 0 ≤ W_round ω m) →
      let W_unagg : Ω → ℕ → Fin K → ℝ :=
        fun ω m k ↦ if k = ⟨0, sys.hK⟩ then W_round ω m else 0
      (∀ ω m k, 0 ≤ W_unagg ω m k) ∧
        (∀ ω m, rrRoundWait K (W_unagg ω) m = W_round ω m) ∧
        (∀ ω, rrUnaggEpoch K (M ω) (W_unagg ω) (Y ω) =
          rrAggEpoch K (M ω) (W_round ω) (Y ω))) ∧
    ({ obj : ℝ | ∃ (W : Ω → ℕ → Fin K → ℝ),
        (∀ ω m k, 0 ≤ W ω m k) ∧
        Integrable (fun ω ↦ rrRoundWait K (W ω) 0) P ∧
        rrSamplingConstraintLHS K sys.μ (∫ ω, rrRoundWait K (W ω) 0 ∂P) ≥
          (K : ℝ) / sys.fmax ∧
        obj = rrPolicyObj sys P (fun ω ↦ rrUnaggEpoch K (M ω) (W ω) (Y ω))
          (∫ ω, rrRoundWait K (W ω) 0 ∂P) g } =
      { obj : ℝ | ∃ (W_round : Ω → ℕ → ℝ),
        (∀ ω m, 0 ≤ W_round ω m) ∧
        Integrable (fun ω ↦ W_round ω 0) P ∧
        rrSamplingConstraintLHS K sys.μ (∫ ω, W_round ω 0 ∂P) ≥ (K : ℝ) / sys.fmax ∧
        obj = rrPolicyObj sys P (fun ω ↦ rrAggEpoch K (M ω) (W_round ω) (Y ω))
          (∫ ω, W_round ω 0 ∂P) g }) := by
  refine ⟨?_, ?_, ?_⟩
  · intro W hW
    refine ⟨fun ω m ↦ rrRoundWait_nonneg (hW ω) m,
      fun ω ↦ rrUnaggEpoch_eq_agg K (M ω) (W ω) (Y ω), ?_⟩
    intro k
    congr 1
    refine congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) ?_
    ext ω
    rw [rrUnaggEpoch_eq_agg]
  · intro W_round hW_round
    refine ⟨?_, fun ω m ↦ rrRoundWait_single ⟨0, sys.hK⟩ (W_round ω) m, ?_⟩
    · intro ω m k
      dsimp only
      split_ifs
      · exact hW_round ω m
      · exact le_rfl
    · intro ω
      rw [rrUnaggEpoch_eq_agg]
      congr 1
      ext m
      exact rrRoundWait_single ⟨0, sys.hK⟩ (W_round ω) m
  · ext obj
    constructor
    · rintro ⟨W, hW, hint, hcons, hobj⟩
      refine ⟨fun ω m ↦ rrRoundWait K (W ω) m, fun ω m ↦ rrRoundWait_nonneg (hW ω) m,
        hint, hcons, ?_⟩
      rw [hobj]
      simp only [rrPolicyObj]
      congr 1
      ext k
      congr 1
      refine congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) ?_
      ext ω
      rw [rrUnaggEpoch_eq_agg]
    · rintro ⟨W_round, hW_round, hint, hcons, hobj⟩
      let W_unagg : Ω → ℕ → Fin K → ℝ :=
        fun ω m k ↦ if k = ⟨0, sys.hK⟩ then W_round ω m else 0
      have hround_eq : ∀ ω, rrRoundWait K (W_unagg ω) = W_round ω := fun ω ↦ by
        ext m
        exact rrRoundWait_single ⟨0, sys.hK⟩ (W_round ω) m
      refine ⟨W_unagg, ?_, ?_, ?_, ?_⟩
      · intro ω m k
        dsimp only [W_unagg]
        split_ifs
        · exact hW_round ω m
        · exact le_rfl
      · simpa [hround_eq] using hint
      · simpa [hround_eq] using hcons
      · rw [hobj]
        simp only [rrPolicyObj, hround_eq]
        congr 1
        ext k
        congr 1
        refine congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) ?_
        ext ω
        rw [rrUnaggEpoch_eq_agg, hround_eq]

/-- Single-round Round-Robin epoch duration decomposition: for `M = 1` transmission round,
`rrUnaggEpoch K 1 W Y` equals the round-aggregated waiting time `rrRoundWait K W 0` plus the
round service time `rrRoundService K Y 0`. -/
theorem remark_2_rr_single_round_epoch (K : ℕ) (W Y : ℕ → Fin K → ℝ) :
    rrUnaggEpoch K 1 W Y = rrRoundWait K W 0 + rrRoundService K Y 0 := by
  rw [rrUnaggEpoch_eq_agg, rrAggEpoch_def, Finset.sum_range_one]

/-- Independence of the Round-Robin sampling constraint from the channel erasure probability
$\epsilon$: `rrSamplingConstraintLHS K μ EW_round ≥ K / fmax` depends only on `(K, μ, fmax,
EW_round)` and coincides with the zero-erasure MAF sampling constraint. -/
theorem rrSamplingConstraint_indep_eps (K : ℕ) {μ : ℝ} (hμ : 0 < μ) (fmax EW_round : ℝ) :
    (rrSamplingConstraintLHS K μ EW_round ≥ (K : ℝ) / fmax ↔
      EW_round ≥ (K : ℝ) / fmax - (K : ℝ) / μ) ∧
    (mafSamplingConstraintLHS K 0 μ EW_round ≥ (K : ℝ) / fmax ↔
      rrSamplingConstraintLHS K μ EW_round ≥ (K : ℝ) / fmax) := by
  refine ⟨rrSamplingConstraint_iff K μ fmax EW_round, ?_⟩
  rw [mafSamplingConstraintLHS_eq K le_rfl zero_lt_one hμ EW_round, rrSamplingConstraintLHS_def]
  simp

/-- Equivalence of MAF and Round-Robin epoch durations, expected epoch durations, and sampling
constraints at zero erasure probability ($\epsilon = 0$), where every process succeeds on its
first attempt ($M^{[k]} = 1$ for all $k$ and $M_{\mathrm{RR}} = 1$). -/
theorem maf_eq_rr_at_zero_erasure (K : ℕ) (W_maf Y_maf : Fin K → ℕ → ℝ)
    (W_rr Y_rr : ℕ → Fin K → ℝ)
    (hW : ∀ k : Fin K, W_maf k 0 = W_rr 0 k)
    (hY : ∀ k : Fin K, Y_maf k 0 = Y_rr 0 k)
    (μ EW : ℝ) :
    mafUnaggEpoch K (fun _ ↦ 1) W_maf Y_maf = rrUnaggEpoch K 1 W_rr Y_rr ∧
      mafAggWait K (fun _ ↦ 1) W_maf = rrRoundWait K W_rr 0 ∧
      mafExpectedEpoch K 0 μ EW = rrExpectedEpoch K 0 μ EW ∧
      mafSamplingConstraintLHS K 0 μ EW = rrSamplingConstraintLHS K μ EW := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mafUnaggEpoch_def, rrUnaggEpoch_def, hW, hY]
  · simp [mafAggWait_def, rrRoundWait_def, hW]
  · simp [mafExpectedEpoch_def, mafExpectedEpochService_def, rrExpectedEpoch_def,
      waldGeomSumMean_def, div_eq_mul_inv]
  · simp [mafSamplingConstraintLHS_def, mafExpectedEpochService_def,
      rrSamplingConstraintLHS_def, waldGeomSumMean_def, div_eq_mul_inv]

end RREpochWithoutFeedback

end Papers.arxiv_2303_13485
