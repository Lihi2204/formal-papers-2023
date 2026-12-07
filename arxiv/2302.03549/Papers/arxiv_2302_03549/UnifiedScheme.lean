module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Song, Kai Wan, Zhenyu Liao, Giuseppe
   Caire, "An Achievable and Analytic Solution to Information Bottleneck for Gaussian Mixtures",
   arXiv:2302.03549 (v3), https://arxiv.org/abs/2302.03549. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03549.DeterministicQuantization
public import Papers.arxiv_2302_03549.SoftQuantizationBounds
public import Papers.arxiv_2302_03549.TwoLevelQuantization
public import Papers.arxiv_2302_03549.VectorGaussianIB

/-!
# Unified Analytic Information Bottleneck Scheme and Vector Instantiations

This module combines the two-level random quantization scheme, the multi-level deterministic
quantization scheme, and the $\tanh$ soft quantization scheme into the unified analytic achievable
information bottleneck (IB) bound of Section III-D, constructs an
explicit real-valued Markov representation kernel attaining the unified bound, instantiates the
parallel QPSK and multivariate Gaussian mixture schemes from Remark 4, Section IV, and Appendix C,
and establishes strict positivity and joint hypothesis non-vacuity on intended-domain parameters.

## Main declarations

* `Papers.arxiv_2302_03549.unifiedAchievableRate`,
  `Papers.arxiv_2302_03549.unifiedSchemeKernel`: the combined analytic achievable rate
  $\max\{I_1(q), I_2(\Delta), I_3(\alpha_{\mathrm{lb}_1}), I_4(\alpha_{\mathrm{lb}_2})\}$ and the
  explicit Markov representation channel `Kernel ℝ ℝ` attaining it within rate budget $R$.
* `Papers.arxiv_2302_03549.thm_unified_ib_achievable`,
  `Papers.arxiv_2302_03549.thm_unified_ib_achievable_of_lt_log_two`,
  `Papers.arxiv_2302_03549.thm_unified_ib_achievable_of_log_two_le`: the main unified
  achievability lower bound on $I^\star(Y; T)$ across $0 \le R < \ln 2$ and $R \ge \ln 2$.
* `Papers.arxiv_2302_03549.tendsto_unifiedAchievableRate_atTop`: asymptotic optimality
  $\lim_{R \to \infty} I_{\mathrm{unified}}(\beta, R) = I(Y; X)$.
* `Papers.arxiv_2302_03549.qpsk_unified_scheme_achievable`: parallel QPSK unified scheme
  achieving relevance $I_{\mathrm{unified}}(\beta_1, R_1) + I_{\mathrm{unified}}(\beta_2, R_2)$ at
  complexity at most $R_1 + R_2$.
* `Papers.arxiv_2302_03549.vectorSoftQuantLb1Family`,
  `Papers.arxiv_2302_03549.vectorUnifiedSchemeFamily`,
  `Papers.arxiv_2302_03549.vector_softQuantLb1_achievable`,
  `Papers.arxiv_2302_03549.vector_unified_scheme_achievable`: explicit coordinatewise soft and
  unified product channels for the multivariate Gaussian mixture IB problem.
* `Papers.arxiv_2302_03549.twoLevelRateAt_pos`,
  `Papers.arxiv_2302_03549.unifiedAchievableRate_pos`,
  `Papers.arxiv_2302_03549.ibOptimalRate_pos`,
  `Papers.arxiv_2302_03549.benchmark_threeDim_vector_ib_pos`: strict positivity on $\beta > 0$,
  $R > 0$ and concrete three-dimensional vector Gaussian mixture non-vacuity witness
  $\boldsymbol{\beta} = (0.9, 1.0, 1.1)$.

## Source correspondence

* `\label{theo:main-results-2}` (`paper_v7.tex:677-686`): `unifiedAchievableRate`,
  `unifiedSchemeKernel`, `thm_unified_ib_achievable`,
  `thm_unified_ib_achievable_of_lt_log_two`, `thm_unified_ib_achievable_of_log_two_le`,
  `tendsto_unifiedAchievableRate_atTop`.
* Remark on QPSK extension (`paper_v7.tex:687-689`): `qpsk_unified_scheme_achievable`.
* `\label{sec: application}`,
  `\label{sec:achievability proof}` (`paper_v7.tex:691-723, 3513-3546`):
  `vectorSoftQuantLb1Family`, `vectorUnifiedSchemeFamily`, `vector_softQuantLb1_achievable`,
  `vector_unified_scheme_achievable`, `ibRelevance_coord_le_vectorIbRelevance`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2302_03549

/-! ### Unified analytic achievable rate and explicit realizing Markov kernel -/

/-- Unified analytic achievable relevance bound combining two-level random quantization,
$\lceil e^R \rceil$-level deterministic quantization, and $\tanh$ soft quantization. -/
noncomputable def unifiedAchievableRate (β R : ℝ) : ℝ :=
  max (max (twoLevelRateAt β R) (detQuantAchievableRate β R)) (softQuantAchievableRate β R)

lemma unifiedAchievableRate_def (β R : ℝ) :
    unifiedAchievableRate β R =
      max (max (twoLevelRateAt β R) (detQuantAchievableRate β R))
        (softQuantAchievableRate β R) := by
  rfl

/-- In the low-rate regime $R < \ln 2$, the unified achievable rate is the maximum of $I_1(q)$,
$I_2(\Delta)$, and $I_3(\alpha_{\mathrm{lb}_1})$. -/
theorem unifiedAchievableRate_of_lt_log_two (β : ℝ) {R : ℝ} (hR : R < Real.log 2) :
    unifiedAchievableRate β R =
      max (max (twoLevelRateAt β R) (detQuantAchievableRate β R)) (softQuantRateLb1 β R) := by
  rw [unifiedAchievableRate_def, softQuantAchievableRate_of_lt_log_two β hR]

/-- In the high-rate regime $R \ge \ln 2$, the unified achievable rate is the maximum of all four
analytic bounds $I_1$, $I_2(\Delta)$, $I_3(\alpha_{\mathrm{lb}_1})$, and
$I_4(\alpha_{\mathrm{lb}_2})$. -/
theorem unifiedAchievableRate_of_log_two_le (β : ℝ) {R : ℝ} (hR : Real.log 2 ≤ R) :
    unifiedAchievableRate β R =
      max (max (twoLevelRateAt β R) (detQuantAchievableRate β R))
        (max (softQuantRateLb1 β R) (softQuantRateLb2 β R)) := by
  rw [unifiedAchievableRate_def, softQuantAchievableRate_of_log_two_le β hR]

/-- Real-valued Markov kernel realizing the two-level random quantization scheme at rate $R$. -/
noncomputable def twoLevelRealKernel (R : ℝ) : Kernel ℝ ℝ :=
  (twoLevelKernel (twoLevelFlipProb R)).map boolToReal

instance instIsMarkovKernelTwoLevelRealKernel (R : ℝ) :
    IsMarkovKernel (twoLevelRealKernel R) := by
  rw [twoLevelRealKernel]
  exact Kernel.IsMarkovKernel.map _ measurable_boolToReal

theorem ibComplexity_twoLevelRealKernel_le (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ibComplexity β (twoLevelRealKernel R) ≤ ENNReal.ofReal R := by
  rw [twoLevelRealKernel,
    ibComplexity_map_of_leftInverse β _ measurable_boolToReal measurable_realToBool
      leftInverse_realToBool_boolToReal,
    ibComplexity_twoLevelKernel β (twoLevelFlipProb_nonneg R) (twoLevelFlipProb_le_one R)]
  by_cases hle : R ≤ Real.log 2
  · rw [log_two_sub_binEntropy_twoLevelFlipProb hR hle]
  · push Not at hle
    rw [twoLevelFlipProb_of_log_two_lt hle, Real.binEntropy_zero, sub_zero]
    exact ENNReal.ofReal_le_ofReal hle.le

@[simp]
theorem ibRelevance_twoLevelRealKernel (β R : ℝ) :
    ibRelevance β (twoLevelRealKernel R) = twoLevelRateAt β R := by
  rw [twoLevelRealKernel,
    ibRelevance_map_of_leftInverse β _ measurable_boolToReal measurable_realToBool
      leftInverse_realToBool_boolToReal,
    ibRelevance_twoLevelKernel β (twoLevelFlipProb_nonneg R) (twoLevelFlipProb_le_one R),
    twoLevelRateAt_def]

/-- Canonical real-valued Markov kernel realizing the $\lceil e^R \rceil$-level deterministic
quantization scheme by labeling bin $j$ with $(j : \mathbb{R})$. -/
noncomputable def detQuantRealKernel (β R : ℝ) : Kernel ℝ ℝ :=
  detQuantKernel (detQuantLevels_pos R) (detQuantThresholds β R) (fun j ↦ (j.val : ℝ))

instance instIsMarkovKernelDetQuantRealKernel (β R : ℝ) :
    IsMarkovKernel (detQuantRealKernel β R) := by
  rw [detQuantRealKernel]
  infer_instance

private lemma injective_fin_val_cast (L : ℕ) :
    Function.Injective (fun j : Fin L ↦ (j.val : ℝ)) := by
  intro j₁ j₂ h
  exact Fin.ext (Nat.cast_injective h)

theorem ibComplexity_detQuantRealKernel (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ibComplexity β (detQuantRealKernel β R) = ENNReal.ofReal R := by
  rw [detQuantRealKernel,
    ibComplexity_detQuantKernel β _ _ (injective_fin_val_cast _),
    ← ibComplexity_detQuantFinKernel, (prop_det_quant β hR).1]

@[simp]
theorem ibRelevance_detQuantRealKernel (β R : ℝ) :
    ibRelevance β (detQuantRealKernel β R) = detQuantAchievableRate β R := by
  rw [detQuantRealKernel,
    ibRelevance_detQuantKernel β _ _ (injective_fin_val_cast _),
    detQuantAchievableRate_def]

/-- Real-valued Markov kernel realizing the soft quantization scheme at rate $R$. -/
noncomputable def softQuantRealKernel (β R : ℝ) : Kernel ℝ ℝ :=
  if Real.log 2 ≤ R ∧ softQuantRateLb1 β R ≤ softQuantRateLb2 β R then
    softQuantKernel β (alphaLb2 β R)
  else
    softQuantKernel β (alphaLb1 β R)

instance instIsMarkovKernelSoftQuantRealKernel (β R : ℝ) :
    IsMarkovKernel (softQuantRealKernel β R) := by
  unfold softQuantRealKernel
  split_ifs <;> infer_instance

theorem ibComplexity_softQuantRealKernel_le (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ibComplexity β (softQuantRealKernel β R) ≤ ENNReal.ofReal R := by
  unfold softQuantRealKernel
  split_ifs with h
  · exact ibComplexity_softQuantKernel_alphaLb2_le β h.1
  · exact ibComplexity_softQuantKernel_alphaLb1_le β hR

@[simp]
theorem ibRelevance_softQuantRealKernel (β R : ℝ) :
    ibRelevance β (softQuantRealKernel β R) = softQuantAchievableRate β R := by
  unfold softQuantRealKernel
  split_ifs with h
  · rw [softQuantAchievableRate_of_log_two_le β h.1, max_eq_right h.2,
      ← softQuantRelevance_def, ← softQuantRateLb2_def]
  · by_cases hlog : Real.log 2 ≤ R
    · have hle : ¬ softQuantRateLb1 β R ≤ softQuantRateLb2 β R := fun h2 ↦ h ⟨hlog, h2⟩
      push Not at hle
      rw [softQuantAchievableRate_of_log_two_le β hlog, max_eq_left hle.le,
        ← softQuantRelevance_def, ← softQuantRateLb1_def]
    · push Not at hlog
      rw [softQuantAchievableRate_of_lt_log_two β hlog, ← softQuantRelevance_def,
        ← softQuantRateLb1_def]

/-- Explicit real-valued Markov representation kernel selecting whichever of the three analytic
quantization families maximizes $I(Y; T)$ at rate budget $R$. -/
noncomputable def unifiedSchemeKernel (β R : ℝ) : Kernel ℝ ℝ :=
  if max (twoLevelRateAt β R) (detQuantAchievableRate β R) ≤ softQuantAchievableRate β R then
    softQuantRealKernel β R
  else if twoLevelRateAt β R ≤ detQuantAchievableRate β R then
    detQuantRealKernel β R
  else
    twoLevelRealKernel R

instance instIsMarkovKernelUnifiedSchemeKernel (β R : ℝ) :
    IsMarkovKernel (unifiedSchemeKernel β R) := by
  unfold unifiedSchemeKernel
  split_ifs <;> infer_instance

theorem ibComplexity_unifiedSchemeKernel_le (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ibComplexity β (unifiedSchemeKernel β R) ≤ ENNReal.ofReal R := by
  unfold unifiedSchemeKernel
  split_ifs
  · exact ibComplexity_softQuantRealKernel_le β hR
  · exact (ibComplexity_detQuantRealKernel β hR).le
  · exact ibComplexity_twoLevelRealKernel_le β hR

@[simp]
theorem ibRelevance_unifiedSchemeKernel (β R : ℝ) :
    ibRelevance β (unifiedSchemeKernel β R) = unifiedAchievableRate β R := by
  unfold unifiedSchemeKernel
  rw [unifiedAchievableRate_def]
  split_ifs with h1 h2
  · rw [ibRelevance_softQuantRealKernel, max_eq_right h1]
  · push Not at h1
    rw [ibRelevance_detQuantRealKernel, max_eq_left h1.le, max_eq_right h2]
  · push Not at h1 h2
    rw [ibRelevance_twoLevelRealKernel, max_eq_left h1.le, max_eq_left h2.le]

/-! ### Unified Achievable Bound and Asymptotics -/

/-- Unified analytic achievable lower bound on the optimal Gaussian mixture IB rate $I^\star(Y; T)$
for all $R \ge 0$. -/
theorem thm_unified_ib_achievable (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    unifiedAchievableRate β R ≤ ibOptimalRate β R := by
  rw [← ibRelevance_unifiedSchemeKernel β R]
  exact ibRelevance_le_ibOptimalRate β R (unifiedSchemeKernel β R)
    (ibComplexity_unifiedSchemeKernel_le β hR)

/-- Explicit low-rate form ($0 \le R < \ln 2$) of the unified IB lower bound parameterized by any
root $q \in [0, 1]$ of $\ln 2 - H(q) = R$. -/
theorem thm_unified_ib_achievable_of_lt_log_two (β : ℝ) {R q : ℝ}
    (hR₀ : 0 ≤ R) (hR₁ : R < Real.log 2) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq : Real.log 2 - Real.binEntropy q = R) :
    max (max (twoLevelAchievableRate β q) (detQuantAchievableRate β R))
      (softQuantRateLb1 β R) ≤ ibOptimalRate β R := by
  rw [twoLevelAchievableRate_eq_twoLevelRateAt β hR₀ hR₁.le hq₀ hq₁ hq,
    ← unifiedAchievableRate_of_lt_log_two β hR₁]
  exact thm_unified_ib_achievable β hR₀

/-- Explicit high-rate four-term form ($R \ge \ln 2$) of the unified IB lower bound. -/
theorem thm_unified_ib_achievable_of_log_two_le (β : ℝ) {R : ℝ} (hR : Real.log 2 ≤ R) :
    max (max (twoLevelRateAt β R) (detQuantAchievableRate β R))
      (max (softQuantRateLb1 β R) (softQuantRateLb2 β R)) ≤ ibOptimalRate β R := by
  have hR₀ : 0 ≤ R := (Real.log_nonneg (by norm_num)).trans hR
  rw [← unifiedAchievableRate_of_log_two_le β hR]
  exact thm_unified_ib_achievable β hR₀

@[simp]
theorem unifiedAchievableRate_zero (β : ℝ) : unifiedAchievableRate β 0 = 0 := by
  rw [unifiedAchievableRate_def, twoLevelRateAt_zero, detQuantAchievableRate_zero,
    softQuantAchievableRate_zero, max_self, max_self]

/-- As $R \to \infty$, both the unified achievable rate and the optimal IB rate converge to the full
source-observation mutual information $I(Y; X)$. -/
theorem tendsto_unifiedAchievableRate_atTop (β : ℝ) :
    Tendsto (unifiedAchievableRate β) atTop (𝓝 (mutualInfoYX β)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_detQuantAchievableRate_atTop β)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    rw [unifiedAchievableRate_def]
    exact le_max_of_le_left (le_max_right _ _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (thm_unified_ib_achievable β hR).trans (ibOptimalRate_le_mutualInfoYX β R)

theorem tendsto_ibOptimalRate_atTop (β : ℝ) :
    Tendsto (ibOptimalRate β) atTop (𝓝 (mutualInfoYX β)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_unifiedAchievableRate_atTop β)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact thm_unified_ib_achievable β hR
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    exact ibOptimalRate_le_mutualInfoYX β R

/-! ### Parallel QPSK and Multivariate Gaussian Mixture Instantiations -/

/-- Applying `unifiedSchemeKernel` independently on the in-phase and quadrature BPSK-AWGN streams
achieves relevance $I_{\mathrm{unified}}(\beta_1, R_1) + I_{\mathrm{unified}}(\beta_2, R_2)$ within
total compression rate $R_1 + R_2$. -/
theorem qpsk_unified_scheme_achievable (β₁ β₂ : ℝ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    mutualInfo (((gmmMeasure β₁).prod (gmmMeasure β₂)) ⊗ₘ
      qpskProductChannel (unifiedSchemeKernel β₁ R₁) (unifiedSchemeKernel β₂ R₂)) ≤
        ENNReal.ofReal (R₁ + R₂) ∧
    (mutualInfo (qpskSourceMeasure ⊗ₘ
      (qpskProductChannel (unifiedSchemeKernel β₁ R₁) (unifiedSchemeKernel β₂ R₂) ∘ₖ
        awgnQpskKernel β₁ β₂))).toReal =
      unifiedAchievableRate β₁ R₁ + unifiedAchievableRate β₂ R₂ := by
  refine ⟨?_, ?_⟩
  · rw [mutualInfo_gmmProd_compProd_qpskProductChannel, ENNReal.ofReal_add hR₁ hR₂]
    exact add_le_add (ibComplexity_unifiedSchemeKernel_le β₁ hR₁)
      (ibComplexity_unifiedSchemeKernel_le β₂ hR₂)
  · rw [toReal_mutualInfo_qpskSource_compProd_qpskProductChannel,
      ibRelevance_unifiedSchemeKernel, ibRelevance_unifiedSchemeKernel]

/-- Coordinatewise soft-quantization family $T_i \mid X_i \sim \mathcal{N}(\alpha_{\mathrm{lb}_1}
(\beta_i, R_i)\tanh(\beta_i X_i), 1)$. -/
noncomputable def vectorSoftQuantLb1Family {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) :
    Fin d₀ → Kernel ℝ ℝ :=
  fun i ↦ softQuantKernel (β i) (alphaLb1 (β i) (R_coord i))

instance instIsMarkovKernelVectorSoftQuantLb1Family {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ)
    (i : Fin d₀) : IsMarkovKernel (vectorSoftQuantLb1Family β R_coord i) := by
  rw [vectorSoftQuantLb1Family]
  infer_instance

/-- Coordinatewise unified analytic channel family for the vector Gaussian mixture IB problem. -/
noncomputable def vectorUnifiedSchemeFamily {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) :
    Fin d₀ → Kernel ℝ ℝ :=
  fun i ↦ unifiedSchemeKernel (β i) (R_coord i)

instance instIsMarkovKernelVectorUnifiedSchemeFamily {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ)
    (i : Fin d₀) : IsMarkovKernel (vectorUnifiedSchemeFamily β R_coord i) := by
  rw [vectorUnifiedSchemeFamily]
  infer_instance

/-- Coordinatewise soft-quantization product channel feasibility and achievability for the vector
Gaussian mixture IB problem under rate allocation $\sum_{i=1}^{d_0} R_i = R$. -/
theorem vector_softQuantLb1_achievable {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) {R : ℝ}
    (hR_nonneg : ∀ i, 0 ≤ R_coord i) (hR_sum : ∑ i, R_coord i = R) :
    vectorIbComplexity β (coordProductKernel (vectorSoftQuantLb1Family β R_coord)) ≤
      ENNReal.ofReal R ∧
    vectorIbRelevance β (coordProductKernel (vectorSoftQuantLb1Family β R_coord)) ≤
      vectorCoordIbOptimalRate β R_coord ∧
    vectorIbRelevance β (coordProductKernel (vectorSoftQuantLb1Family β R_coord)) ≤
      vectorIbOptimalRate (d := d₀) β R := by
  have hcoord : ∀ i, ibComplexity (β i) (vectorSoftQuantLb1Family β R_coord i) ≤
      ENNReal.ofReal (R_coord i) := fun i ↦
    ibComplexity_softQuantKernel_alphaLb1_le (β i) (hR_nonneg i)
  have hmem : vectorIbRelevance β (coordProductKernel (vectorSoftQuantLb1Family β R_coord)) ∈
      vectorCoordIbAchievableSet β R_coord := by
    rw [mem_vectorCoordIbAchievableSet_iff]
    exact ⟨vectorSoftQuantLb1Family β R_coord, inferInstance, hcoord, rfl⟩
  have hle_coord :
      vectorIbRelevance β (coordProductKernel (vectorSoftQuantLb1Family β R_coord)) ≤
        vectorCoordIbOptimalRate β R_coord := by
    rw [vectorCoordIbOptimalRate_def]
    exact le_csSup (bddAbove_vectorCoordIbAchievableSet β R_coord) hmem
  exact ⟨vectorIbComplexity_coordProductKernel_le_of_sum_le β R_coord hR_nonneg hR_sum.le _ hcoord,
    hle_coord, hle_coord.trans (vectorCoordIbOptimalRate_le_vectorIbOptimalRate β R_coord
      hR_nonneg hR_sum.le)⟩

/-- Coordinatewise unified product channel feasibility and achievability for the vector Gaussian
mixture IB problem under rate allocation $\sum_{i=1}^{d_0} R_i = R$. -/
theorem vector_unified_scheme_achievable {d₀ : ℕ} (β R_coord : Fin d₀ → ℝ) {R : ℝ}
    (hR_nonneg : ∀ i, 0 ≤ R_coord i) (hR_sum : ∑ i, R_coord i = R) :
    vectorIbComplexity β (coordProductKernel (vectorUnifiedSchemeFamily β R_coord)) ≤
      ENNReal.ofReal R ∧
    vectorIbRelevance β (coordProductKernel (vectorUnifiedSchemeFamily β R_coord)) ≤
      vectorCoordIbOptimalRate β R_coord ∧
    vectorIbRelevance β (coordProductKernel (vectorUnifiedSchemeFamily β R_coord)) ≤
      vectorIbOptimalRate (d := d₀) β R := by
  have hcoord : ∀ i, ibComplexity (β i) (vectorUnifiedSchemeFamily β R_coord i) ≤
      ENNReal.ofReal (R_coord i) := fun i ↦
    ibComplexity_unifiedSchemeKernel_le (β i) (hR_nonneg i)
  have hmem : vectorIbRelevance β (coordProductKernel (vectorUnifiedSchemeFamily β R_coord)) ∈
      vectorCoordIbAchievableSet β R_coord := by
    rw [mem_vectorCoordIbAchievableSet_iff]
    exact ⟨vectorUnifiedSchemeFamily β R_coord, inferInstance, hcoord, rfl⟩
  have hle_coord :
      vectorIbRelevance β (coordProductKernel (vectorUnifiedSchemeFamily β R_coord)) ≤
        vectorCoordIbOptimalRate β R_coord := by
    rw [vectorCoordIbOptimalRate_def]
    exact le_csSup (bddAbove_vectorCoordIbAchievableSet β R_coord) hmem
  exact ⟨vectorIbComplexity_coordProductKernel_le_of_sum_le β R_coord hR_nonneg hR_sum.le _ hcoord,
    hle_coord, hle_coord.trans (vectorCoordIbOptimalRate_le_vectorIbOptimalRate β R_coord
      hR_nonneg hR_sum.le)⟩

/-- Projecting the vector representation $\mathbf{T}$ onto its $i$-th coordinate shows that the
joint relevance $I(Y; \mathbf{T})$ dominates each scalar coordinate relevance $I(Y; T_i)$. -/
theorem ibRelevance_coord_le_vectorIbRelevance {d₀ : ℕ} (β : Fin d₀ → ℝ)
    (κ : Fin d₀ → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)] (i : Fin d₀) :
    ibRelevance (β i) (κ i) ≤ vectorIbRelevance β (coordProductKernel κ) := by
  let eval_i : (Fin d₀ → ℝ) → ℝ := Function.eval i
  have heval : Measurable eval_i := measurable_pi_apply i
  have hproj :
      (uniformBoolMeasure ⊗ₘ (coordProductKernel κ ∘ₖ vectorAwgnBpskKernel β)).map
        (Prod.map id eval_i) =
        uniformBoolMeasure ⊗ₘ (κ i ∘ₖ awgnBpskKernel (β i)) := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply (measurable_id.prodMap heval) (hs.prod ht)]
    have hpre : Prod.map id eval_i ⁻¹' (s ×ˢ t) = s ×ˢ (eval_i ⁻¹' t) := by
      ext ⟨b, y⟩; simp
    rw [hpre, Measure.compProd_apply (hs.prod (heval ht)),
      Measure.compProd_apply (hs.prod ht)]
    refine lintegral_congr fun b ↦ ?_
    by_cases hb : b ∈ s
    · have hp1 : Prod.mk b ⁻¹' (s ×ˢ (eval_i ⁻¹' t)) = eval_i ⁻¹' t := by
        ext y; simp [hb]
      have hp2 : Prod.mk b ⁻¹' (s ×ˢ t) = t := by ext y; simp [hb]
      rw [hp1, hp2, Kernel.comp_apply, Kernel.comp_apply,
        ← Measure.map_apply heval ht,
        map_eval_coordProductKernel_comp κ (vectorAwgnBpskKernel β b) i]
      have hvb : (vectorAwgnBpskKernel β b).map eval_i = awgnBpskKernel (β i) b := by
        rw [vectorAwgnBpskKernel_apply, awgnBpskKernel_apply]
        simp [eval_i, Measure.pi_map_eval]
      rw [hvb]
    · have hp1 : Prod.mk b ⁻¹' (s ×ˢ (eval_i ⁻¹' t)) = ∅ := by ext y; simp [hb]
      have hp2 : Prod.mk b ⁻¹' (s ×ˢ t) = ∅ := by ext y; simp [hb]
      rw [hp1, hp2, measure_empty, measure_empty]
  rw [ibRelevance_def, vectorIbRelevance_def]
  refine ENNReal.toReal_mono
    (mutualInfo_uniformBoolMeasure_compProd_ne_top (coordProductKernel κ ∘ₖ vectorAwgnBpskKernel β))
    ?_
  rw [← hproj]
  exact mutualInfo_map_prodMap_le _ measurable_id heval

/-! ### Strict positivity and concrete intended-domain non-vacuity witnesses -/

/-- For strictly positive SNR $\beta > 0$ and strictly positive rate budget $R > 0$, the two-level
achievable rate $I_1(q(R))$ is strictly positive. -/
theorem twoLevelRateAt_pos {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    0 < twoLevelRateAt β R := by
  rw [twoLevelRateAt_def, twoLevelAchievableRate_def]
  have hp_lt : missProb β < 1 / 2 := by
    rw [missProb_eq_gaussianQ, ← gaussianQ_zero]
    exact strictAnti_gaussianQ hβ
  have hq_lt : twoLevelFlipProb R < 1 / 2 := by
    by_cases hle : R ≤ Real.log 2
    · have hmem := (twoLevelFlipProb_mem_Icc R).2
      refine lt_of_le_of_ne hmem ?_
      intro hq_half
      have heq := log_two_sub_binEntropy_twoLevelFlipProb hR.le hle
      rw [hq_half, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv, sub_self] at heq
      linarith
    · push Not at hle
      rw [twoLevelFlipProb_of_log_two_lt hle]
      norm_num
  have hne_half :
      missProb β * (1 - twoLevelFlipProb R) + twoLevelFlipProb R * (1 - missProb β) ≠ 2⁻¹ := by
    intro heq
    have hprod : (1 - 2 * missProb β) * (1 - 2 * twoLevelFlipProb R) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h1 | h2 <;> linarith
  have hbin_lt :
      Real.binEntropy
        (missProb β * (1 - twoLevelFlipProb R) + twoLevelFlipProb R * (1 - missProb β)) <
        Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr hne_half
  linarith

/-- For $\beta > 0$ and $R > 0$, the unified achievable rate is strictly positive. -/
theorem unifiedAchievableRate_pos {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    0 < unifiedAchievableRate β R := by
  refine (twoLevelRateAt_pos hβ hR).trans_le ?_
  rw [unifiedAchievableRate_def]
  exact le_max_of_le_left (le_max_left _ _)

/-- For $\beta > 0$ and $R > 0$, the optimal Gaussian mixture IB rate $I^\star(Y; T)$ is strictly
positive. -/
theorem ibOptimalRate_pos {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    0 < ibOptimalRate β R :=
  (unifiedAchievableRate_pos hβ hR).trans_le (thm_unified_ib_achievable β hR.le)

/-- For $\beta > 0$, the BPSK-AWGN mutual information $I(Y; X)$ is strictly positive. -/
theorem mutualInfoYX_pos {β : ℝ} (hβ : 0 < β) : 0 < mutualInfoYX β :=
  (ibOptimalRate_pos hβ zero_lt_one).trans_le (ibOptimalRate_le_mutualInfoYX β 1)

/-- Concrete three-dimensional vector Gaussian mixture benchmark witness
($d_0 = 3$, $\boldsymbol{\beta} = (0.9, 1.0, 1.1)$, coordinate rates $(0.5, 0.5, 0.5)$, total rate
$R = 1.5$): the coordinatewise unified product channel satisfies the joint rate constraint and
achieves strictly positive relevance $0 < I(Y; \mathbf{T}) \le I^\star(Y; \mathbf{T})$. -/
theorem benchmark_threeDim_vector_ib_pos :
    let βVec : Fin 3 → ℝ := ![9 / 10, 1, 11 / 10]
    let RVec : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    vectorIbComplexity βVec (coordProductKernel (vectorUnifiedSchemeFamily βVec RVec)) ≤
      ENNReal.ofReal (3 / 2) ∧
    0 < vectorIbRelevance βVec (coordProductKernel (vectorUnifiedSchemeFamily βVec RVec)) ∧
    vectorIbRelevance βVec (coordProductKernel (vectorUnifiedSchemeFamily βVec RVec)) ≤
      vectorIbOptimalRate (d := 3) βVec (3 / 2) := by
  dsimp only
  set βVec : Fin 3 → ℝ := ![9 / 10, 1, 11 / 10]
  set RVec : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
  have hR_nn : ∀ i : Fin 3, 0 ≤ RVec i := by
    intro i; fin_cases i <;> simp [RVec]
  have hR_sum : ∑ i : Fin 3, RVec i = 3 / 2 := by
    simp [Fin.sum_univ_three, RVec]
    norm_num
  obtain ⟨hcomp, -, hopt⟩ := vector_unified_scheme_achievable βVec RVec hR_nn hR_sum
  have hpos0 : 0 < ibRelevance (βVec 0) (vectorUnifiedSchemeFamily βVec RVec 0) := by
    rw [vectorUnifiedSchemeFamily, ibRelevance_unifiedSchemeKernel]
    exact unifiedAchievableRate_pos (by simp [βVec]) (by simp [RVec])
  have hpos :
      0 < vectorIbRelevance βVec (coordProductKernel (vectorUnifiedSchemeFamily βVec RVec)) :=
    hpos0.trans_le (ibRelevance_coord_le_vectorIbRelevance βVec
      (vectorUnifiedSchemeFamily βVec RVec) 0)
  exact ⟨hcomp, hpos, hopt⟩

end Papers.arxiv_2302_03549
