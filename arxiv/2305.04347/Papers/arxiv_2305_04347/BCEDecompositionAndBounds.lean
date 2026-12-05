module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Devroye, A. Mulgund, R. Shekhar, Gy.
   Turán, M. Žefran, Y. Zhou, "Interpreting Training Aspects of Deep-Learned Error-Correcting
   Codes", arXiv:2305.04347 (v1), https://arxiv.org/abs/2305.04347. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.BinaryCrossEntropy

import Mathlib.Analysis.Convex.Integral

/-!
# Binary Cross-Entropy Decomposition, Soft-MAP Optimality, and Two-Sided BER Bounds

Formalization of Section V and Appendices D and E of N. Devroye, A. Mulgund, R. Shekhar,
Gy. Turán, M. Žefran, and Y. Zhou, *Interpreting Training Aspects of Deep-Learned
Error-Correcting Codes* (`arXiv:2305.04347v1`), under standard Lean axioms.

Given a message length $k$, channel input space $\mathcal{X}$, channel output space $\mathcal{Y}$,
Markov transition kernel $\kappa : \mathrm{Kernel}\,\mathcal{X}\,\mathcal{Y}$, encoder
$f : (\mathrm{Fin}\,k \to \mathrm{Bool}) \to \mathcal{X}$, and measurable soft decoder
$g : \mathcal{Y} \to \mathrm{Fin}\,k \to [0, 1]$, we establish:

1. Exact per-bit and block-averaged decomposition of expected base-$2$ binary cross-entropy into
   expected Kullback–Leibler divergence from the posterior bit probability plus conditional bit
   entropy.
2. Global optimality and marginal almost-sure uniqueness of the soft-MAP decoder
   $g_i(y) = \mathbb{P}(U_i = 1 \mid Y = y)$ for minimizing expected binary cross-entropy, together
   with the exact equivalence between joint encoder-decoder cross-entropy minimization and
   decoupled conditional-entropy / KL-divergence minimization.
3. Equivalence of hard-thresholded bit error rate with the indicator-sum formulation, reduction of
   soft-MAP bit error rate to $\mathbb{E}[\min(p_i(Y), 1 - p_i(Y))]$, and global optimality of the
   soft-MAP decoder for bit error rate.
4. Sharp per-bit and block-averaged two-sided bounds
   $2\,\mathbb{B}_i(f) \le \mathbb{C}_i(f) \le \mathbb{H}_2(\mathbb{B}_i(f))$ and
   $2\,\mathbb{B}(f) \le \mathbb{C}(f) \le \frac{1}{k}\sum_{i=1}^k \mathbb{H}_2(\mathbb{B}_i(f))$,
   tightness of the upper bound across all $t \in [0, 1/2]$ via the binary symmetric channel,
   tightness of the lower bound across all $t \in [0, 1/2]$ and all injective one-bit encoders into
   $\mathrm{Fin}\,3$ via the binary erasure construction, general $k$-bit per-bit tightness, and
   strict interior inequalities on an asymmetric channel.

## Main declarations

* `Papers.arxiv_2305_04347.bitCrossEntropy_eq_kl_add_bitCondEntropy`,
  `Papers.arxiv_2305_04347.avgCrossEntropy_eq_kl_add_avgCondEntropy`,
  `Papers.arxiv_2305_04347.avgCrossEntropy_uniform_eq_kl_add_avgCondEntropy`: per-bit and
  averaged binary cross-entropy decomposition into expected KL divergence plus conditional entropy.
* `Papers.arxiv_2305_04347.bitCrossEntropy_softMAPDecoder`,
  `Papers.arxiv_2305_04347.toReal_bitCrossEntropy_softMAPDecoder`,
  `Papers.arxiv_2305_04347.avgCrossEntropy_softMAPDecoder`,
  `Papers.arxiv_2305_04347.toReal_avgCrossEntropy_softMAPDecoder`,
  `Papers.arxiv_2305_04347.bitCrossEntropy_softMAPDecoder_le`,
  `Papers.arxiv_2305_04347.avgCrossEntropy_softMAPDecoder_le`,
  `Papers.arxiv_2305_04347.bitCrossEntropy_min_iff_ae_eq`,
  `Papers.arxiv_2305_04347.avgCrossEntropy_min_iff_ae_eq_softMAPDecoder`,
  `Papers.arxiv_2305_04347.joint_avgCrossEntropy_min_iff`,
  `Papers.arxiv_2305_04347.decoupled_avgCrossEntropy_min_of_condEntropy_and_kl_min`: soft-MAP
  cross-entropy evaluation, global optimality, almost-sure uniqueness, and decoupled encoder-decoder
  minimization.
* `Papers.arxiv_2305_04347.bitErrorRate_eq_indicator_sum`,
  `Papers.arxiv_2305_04347.avgBitErrorRate_eq_indicator_sum`,
  `Papers.arxiv_2305_04347.mapBitErrorRate_eq_integral_min`,
  `Papers.arxiv_2305_04347.mapAvgBitErrorRate_eq_sum_integral_min`,
  `Papers.arxiv_2305_04347.mapBitErrorRate_le_bitErrorRate`,
  `Papers.arxiv_2305_04347.mapAvgBitErrorRate_le_avgBitErrorRate`: indicator-sum BER identity,
  soft-MAP minimum-posterior expectation formula, and soft-MAP BER optimality.
* `Papers.arxiv_2305_04347.two_sided_bound_bitCondEntropy`,
  `Papers.arxiv_2305_04347.two_sided_bound_bitCondEntropy_uniform`,
  `Papers.arxiv_2305_04347.two_sided_bound_avgCondEntropy`,
  `Papers.arxiv_2305_04347.bscKernel`, `Papers.arxiv_2305_04347.becTightnessKernel`,
  `Papers.arxiv_2305_04347.exists_channel_encoder_tightness`,
  `Papers.arxiv_2305_04347.zChannelHalfKernel`,
  `Papers.arxiv_2305_04347.strict_two_sided_bound_zChannelHalfKernel`: two-sided BER–BCE bounds,
  BSC upper-bound tightness, BEC lower-bound tightness, general $k$-bit tightness, and strict
  interior witness.

## Source correspondence

From `ISIT2023-arxiv.tex` (`arXiv:2305.04347v1`):
* Problem 1, Section V-A Equation `\eqref{bce:decomp}` (lines 718–755), and Appendix D Equation
  (lines 1303–1306): `bitCrossEntropy_eq_kl_add_bitCondEntropy`,
  `bitCrossEntropy_uniform_eq_kl_add_bitCondEntropy`,
  `avgCrossEntropy_eq_kl_add_avgCondEntropy`,
  `avgCrossEntropy_uniform_eq_kl_add_avgCondEntropy`.
* Proposition 2 (`\label{thm:decomp_minimizer}`, lines 756–761), Appendix D (lines 1300–1308),
  Section V-B decoupled optimization (line 778), and Appendix G Algorithm 2
  (`\label{alg:alt_train}`):
  `bitCrossEntropy_softMAPDecoder`, `toReal_bitCrossEntropy_softMAPDecoder`,
  `avgCrossEntropy_softMAPDecoder`, `toReal_avgCrossEntropy_softMAPDecoder`,
  `bitCrossEntropy_softMAPDecoder_le`, `avgCrossEntropy_softMAPDecoder_le`,
  `bitCrossEntropy_min_iff_ae_eq`, `avgCrossEntropy_min_iff_ae_eq_softMAPDecoder`,
  `avgCrossEntropy_uniform_min_iff_ae_eq_softMAPDecoder`, `joint_avgCrossEntropy_min_iff`,
  `decoupled_avgCrossEntropy_min_of_condEntropy_and_kl_min`.
* Section V-A soft-MAP BER discussion (line 763) and Appendix E Equations (lines 1313–1319):
  `bitErrorRate_eq_indicator_sum`, `avgBitErrorRate_eq_indicator_sum`,
  `mapBitErrorRate_eq_integral_min`, `mapAvgBitErrorRate_eq_sum_integral_min`,
  `mapBitErrorRate_le_bitErrorRate`, `mapAvgBitErrorRate_le_avgBitErrorRate`.
* Proposition 3 (`\label{2_sided_bound}`, lines 765–774) and Appendix E proof (lines 1320–1336):
  `two_mul_mapBitErrorRate_le_bitCondEntropy`, `bitCondEntropy_le_binEntropy2_mapBitErrorRate`,
  `two_sided_bound_bitCondEntropy`, `two_sided_bound_bitCondEntropy_uniform`,
  `two_sided_bound_avgCondEntropy_of_sum_eq_one`, `two_sided_bound_avgCondEntropy`.
* Appendix E.1–E.2 tightness constructions (lines 1337–1436): `bscKernel`,
  `isMarkovKernel_bscKernel`, `mapAvgBitErrorRate_bscKernel_id`, `avgCondEntropy_bscKernel_id`,
  `mapBitErrorRate_bscKernel_coord`, `bitCondEntropy_bscKernel_coord`, `becTightnessKernel`,
  `isMarkovKernel_becTightnessKernel`, `becTightnessKernel_false_singleton`,
  `becTightnessKernel_true_singleton`, `mapAvgBitErrorRate_becTightnessKernel`,
  `avgCondEntropy_becTightnessKernel`, `exists_channel_encoder_tightness`,
  `strict_two_sided_bound_zChannelHalfKernel`, `strict_two_sided_bound_two_bit_example`.
-/

public section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2305_04347

/-! ### Expected binary cross-entropy decomposition -/

section BCEDecomposition

variable {k : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Per-bit expected binary cross-entropy decomposes into the marginal expectation of base-2 binary
Kullback–Leibler divergence from the posterior bit probability plus conditional bit entropy. -/
theorem bitCrossEntropy_eq_kl_add_bitCondEntropy (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) (i : Fin k) :
    bitCrossEntropy pU κ f g i =
      (∫⁻ y, binaryKL2 (posteriorBitProb pU κ f i y) (g y i) ∂(channelMarginalMeasure pU κ f)) +
        ENNReal.ofReal (bitCondEntropy pU κ f i) := by
  have hgi : Measurable fun y ↦ g y i := (measurable_pi_apply i).comp hg
  rw [bitCrossEntropy_def, lintegral_posteriorBitProb_disintegration pU κ f i
    (fun b y ↦ bitBCELoss b (g y i)) (fun b ↦ (measurable_bitBCELoss b).comp hgi)]
  simp_rw [mul_bitBCELoss_true_add_mul_bitBCELoss_false (posteriorBitProb pU κ f i _) (g _ i)]
  rw [lintegral_add_left (measurable_binaryKL2 (measurable_posteriorBitProb pU κ f i) hgi),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_binEntropy2_posteriorBitProb pU κ f i)
      (Filter.Eventually.of_forall fun y ↦
        binEntropy2_nonneg (posteriorBitProb pU κ f i y).2.1 (posteriorBitProb pU κ f i y).2.2),
    ← bitCondEntropy_def]

/-- Per-bit binary cross-entropy decomposition under the uniform input prior `uniformBitPMF k`. -/
theorem bitCrossEntropy_uniform_eq_kl_add_bitCondEntropy
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) (i : Fin k) :
    bitCrossEntropy (uniformBitPMF k) κ f g i =
      (∫⁻ y, binaryKL2 (posteriorBitProb (uniformBitPMF k) κ f i y) (g y i)
        ∂(channelMarginalMeasure (uniformBitPMF k) κ f)) +
        ENNReal.ofReal (bitCondEntropy (uniformBitPMF k) κ f i) :=
  bitCrossEntropy_eq_kl_add_bitCondEntropy (uniformBitPMF k) κ f hg i

/-- Average expected binary cross-entropy across `k` message bits decomposes into the bit-averaged
expected base-2 Kullback–Leibler divergence plus average conditional bit entropy. -/
theorem avgCrossEntropy_eq_kl_add_avgCondEntropy (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) :
    avgCrossEntropy pU κ f g =
      ((k : ℝ≥0∞)⁻¹ * ∑ i : Fin k, ∫⁻ y,
        binaryKL2 (posteriorBitProb pU κ f i y) (g y i) ∂(channelMarginalMeasure pU κ f)) +
        ENNReal.ofReal (avgCondEntropy pU κ f) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [avgCrossEntropy_def, avgCondEntropy_def]
  · rw [avgCrossEntropy_def, avgCondEntropy_def]
    simp_rw [bitCrossEntropy_eq_kl_add_bitCondEntropy pU κ f hg]
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hk_pos.le),
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ bitCondEntropy_nonneg pU κ f i)]
    congr 1
    rw [← one_div (k : ℝ), ENNReal.ofReal_div_of_pos hk_pos, ENNReal.ofReal_one,
      ENNReal.ofReal_natCast, one_div]

/-- Average binary cross-entropy decomposition under the uniform message prior `uniformBitPMF k`. -/
theorem avgCrossEntropy_uniform_eq_kl_add_avgCondEntropy
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) :
    avgCrossEntropy (uniformBitPMF k) κ f g =
      ((k : ℝ≥0∞)⁻¹ * ∑ i : Fin k, ∫⁻ y,
        binaryKL2 (posteriorBitProb (uniformBitPMF k) κ f i y) (g y i)
          ∂(channelMarginalMeasure (uniformBitPMF k) κ f)) +
        ENNReal.ofReal (avgCondEntropy (uniformBitPMF k) κ f) :=
  avgCrossEntropy_eq_kl_add_avgCondEntropy (uniformBitPMF k) κ f hg

end BCEDecomposition

/-! ### Soft-MAP cross-entropy optimality, uniqueness, and decoupled minimization -/

section SoftMAPOptimality

variable {k : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Evaluating per-bit cross-entropy at `softMAPDecoder` annihilates the KL divergence term and
yields `ENNReal.ofReal (bitCondEntropy pU κ f i)`. -/
theorem bitCrossEntropy_softMAPDecoder (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    bitCrossEntropy pU κ f (softMAPDecoder pU κ f) i =
      ENNReal.ofReal (bitCondEntropy pU κ f i) := by
  rw [bitCrossEntropy_eq_kl_add_bitCondEntropy pU κ f (measurable_softMAPDecoder pU κ f) i]
  simp only [softMAPDecoder_apply, binaryKL2_self, lintegral_zero, zero_add]

/-- Real-valued per-bit cross-entropy of `softMAPDecoder` equals `bitCondEntropy`. -/
theorem toReal_bitCrossEntropy_softMAPDecoder (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    (bitCrossEntropy pU κ f (softMAPDecoder pU κ f) i).toReal = bitCondEntropy pU κ f i := by
  rw [bitCrossEntropy_softMAPDecoder, ENNReal.toReal_ofReal (bitCondEntropy_nonneg pU κ f i)]

/-- Evaluating average cross-entropy at `softMAPDecoder` annihilates the KL divergence sum and
yields `ENNReal.ofReal (avgCondEntropy pU κ f)`. -/
theorem avgCrossEntropy_softMAPDecoder (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) :
    avgCrossEntropy pU κ f (softMAPDecoder pU κ f) =
      ENNReal.ofReal (avgCondEntropy pU κ f) := by
  rw [avgCrossEntropy_eq_kl_add_avgCondEntropy pU κ f (measurable_softMAPDecoder pU κ f)]
  simp only [softMAPDecoder_apply, binaryKL2_self, lintegral_zero, Finset.sum_const_zero, mul_zero,
    zero_add]

/-- Real-valued average cross-entropy of `softMAPDecoder` equals `avgCondEntropy`. -/
theorem toReal_avgCrossEntropy_softMAPDecoder (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) :
    (avgCrossEntropy pU κ f (softMAPDecoder pU κ f)).toReal = avgCondEntropy pU κ f := by
  rw [avgCrossEntropy_softMAPDecoder, ENNReal.toReal_ofReal (avgCondEntropy_nonneg pU κ f)]

/-- Global optimality of `softMAPDecoder` for per-bit binary cross-entropy among all measurable
soft decoders. -/
theorem bitCrossEntropy_softMAPDecoder_le (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) (i : Fin k) :
    bitCrossEntropy pU κ f (softMAPDecoder pU κ f) i ≤ bitCrossEntropy pU κ f g i := by
  rw [bitCrossEntropy_softMAPDecoder, bitCrossEntropy_eq_kl_add_bitCondEntropy pU κ f hg i]
  exact le_add_self

/-- Global optimality of `softMAPDecoder` for block-averaged binary cross-entropy among all
measurable soft decoders. -/
theorem avgCrossEntropy_softMAPDecoder_le (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) :
    avgCrossEntropy pU κ f (softMAPDecoder pU κ f) ≤ avgCrossEntropy pU κ f g := by
  rw [avgCrossEntropy_softMAPDecoder, avgCrossEntropy_eq_kl_add_avgCondEntropy pU κ f hg]
  exact le_add_self

private lemma ennreal_add_eq_right_iff {a b : ℝ≥0∞} (hb : b ≠ ∞) : a + b = b ↔ a = 0 :=
  ⟨fun h ↦ (ENNReal.add_left_inj hb).mp (by simpa only [zero_add] using h),
    fun h ↦ by simp [h]⟩

private lemma bitCrossEntropy_eq_softMAP_iff_ae_eq (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) (i : Fin k) :
    bitCrossEntropy pU κ f g i = ENNReal.ofReal (bitCondEntropy pU κ f i) ↔
      (fun y ↦ g y i) =ᵐ[channelMarginalMeasure pU κ f]
        (fun y ↦ softMAPDecoder pU κ f y i) := by
  have hgi : Measurable fun y ↦ g y i := (measurable_pi_apply i).comp hg
  have hmeas_kl : Measurable fun y ↦ binaryKL2 (posteriorBitProb pU κ f i y) (g y i) :=
    measurable_binaryKL2 (measurable_posteriorBitProb pU κ f i) hgi
  rw [bitCrossEntropy_eq_kl_add_bitCondEntropy pU κ f hg i,
    ennreal_add_eq_right_iff ENNReal.ofReal_ne_top, lintegral_eq_zero_iff hmeas_kl]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with y hy
    rw [softMAPDecoder_apply]
    exact (binaryKL2_eq_zero_iff.mp hy).symm
  · filter_upwards [h] with y hy
    change binaryKL2 (posteriorBitProb pU κ f i y) (g y i) = 0
    rw [hy, softMAPDecoder_apply, binaryKL2_self]

/-- A measurable soft decoder `g` minimizes `bitCrossEntropy` on bit `i` over all measurable soft
decoders if and only if `g · i` agrees `channelMarginalMeasure`-almost everywhere with
`softMAPDecoder`. -/
theorem bitCrossEntropy_min_iff_ae_eq (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) (i : Fin k) :
    (∀ g' : 𝒴 → Fin k → unitInterval, Measurable g' →
      bitCrossEntropy pU κ f g i ≤ bitCrossEntropy pU κ f g' i) ↔
      (fun y ↦ g y i) =ᵐ[channelMarginalMeasure pU κ f]
        (fun y ↦ softMAPDecoder pU κ f y i) := by
  rw [← bitCrossEntropy_eq_softMAP_iff_ae_eq pU κ f hg i]
  refine ⟨fun hmin ↦ le_antisymm ?_ ?_, fun heq g' hg' ↦ ?_⟩
  · simpa only [bitCrossEntropy_softMAPDecoder] using
      hmin (softMAPDecoder pU κ f) (measurable_softMAPDecoder pU κ f)
  · simpa only [bitCrossEntropy_softMAPDecoder] using bitCrossEntropy_softMAPDecoder_le pU κ f hg i
  · rw [heq, ← bitCrossEntropy_softMAPDecoder]
    exact bitCrossEntropy_softMAPDecoder_le pU κ f hg' i

private lemma avgCrossEntropy_eq_softMAP_iff_ae_eq (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) :
    avgCrossEntropy pU κ f g = ENNReal.ofReal (avgCondEntropy pU κ f) ↔
      g =ᵐ[channelMarginalMeasure pU κ f] softMAPDecoder pU κ f := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [avgCrossEntropy_def, avgCondEntropy_def, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero, ENNReal.ofReal_zero, true_iff]
    exact Filter.Eventually.of_forall fun y ↦ funext fun i ↦ Fin.elim0 i
  · rw [avgCrossEntropy_eq_kl_add_avgCondEntropy pU κ f hg,
      ennreal_add_eq_right_iff ENNReal.ofReal_ne_top, mul_eq_zero,
      or_iff_right (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)), Finset.sum_eq_zero_iff]
    have hcoord : (∀ i ∈ (Finset.univ : Finset (Fin k)),
        ∫⁻ y, binaryKL2 (posteriorBitProb pU κ f i y) (g y i)
          ∂(channelMarginalMeasure pU κ f) = 0) ↔
        ∀ i : Fin k, ∀ᵐ y ∂(channelMarginalMeasure pU κ f),
          g y i = softMAPDecoder pU κ f y i := by
      refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
      · have hgi : Measurable fun y ↦ g y i := (measurable_pi_apply i).comp hg
        have hkl := (lintegral_eq_zero_iff
          (measurable_binaryKL2 (measurable_posteriorBitProb pU κ f i) hgi)).mp
          (h i (Finset.mem_univ i))
        filter_upwards [hkl] with y hy
        rw [softMAPDecoder_apply]
        exact (binaryKL2_eq_zero_iff.mp hy).symm
      · have hgi : Measurable fun y ↦ g y i := (measurable_pi_apply i).comp hg
        refine (lintegral_eq_zero_iff
          (measurable_binaryKL2 (measurable_posteriorBitProb pU κ f i) hgi)).mpr ?_
        filter_upwards [h i] with y hy
        change binaryKL2 (posteriorBitProb pU κ f i y) (g y i) = 0
        rw [hy, softMAPDecoder_apply, binaryKL2_self]
    rw [hcoord, ← Filter.eventually_all]
    exact ⟨fun h ↦ h.mono fun y hy ↦ funext hy, fun h ↦ h.mono fun y hy i ↦ congrFun hy i⟩

/-- For any fixed encoder `f`, a measurable soft decoder `g` globally minimizes `avgCrossEntropy`
over all measurable soft decoders if and only if `g` equals `softMAPDecoder pU κ f` almost
everywhere under `channelMarginalMeasure pU κ f`. -/
theorem avgCrossEntropy_min_iff_ae_eq_softMAPDecoder (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) :
    (∀ g' : 𝒴 → Fin k → unitInterval, Measurable g' →
      avgCrossEntropy pU κ f g ≤ avgCrossEntropy pU κ f g') ↔
      g =ᵐ[channelMarginalMeasure pU κ f] softMAPDecoder pU κ f := by
  rw [← avgCrossEntropy_eq_softMAP_iff_ae_eq pU κ f hg]
  refine ⟨fun hmin ↦ le_antisymm ?_ ?_, fun heq g' hg' ↦ ?_⟩
  · simpa only [avgCrossEntropy_softMAPDecoder] using
      hmin (softMAPDecoder pU κ f) (measurable_softMAPDecoder pU κ f)
  · simpa only [avgCrossEntropy_softMAPDecoder] using avgCrossEntropy_softMAPDecoder_le pU κ f hg
  · rw [heq, ← avgCrossEntropy_softMAPDecoder]
    exact avgCrossEntropy_softMAPDecoder_le pU κ f hg'

/-- Almost-sure uniqueness of `softMAPDecoder` as the global minimizer of average binary
cross-entropy under the uniform message prior `uniformBitPMF k`. -/
theorem avgCrossEntropy_uniform_min_iff_ae_eq_softMAPDecoder
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) :
    (∀ g' : 𝒴 → Fin k → unitInterval, Measurable g' →
      avgCrossEntropy (uniformBitPMF k) κ f g ≤ avgCrossEntropy (uniformBitPMF k) κ f g') ↔
      g =ᵐ[channelMarginalMeasure (uniformBitPMF k) κ f]
        softMAPDecoder (uniformBitPMF k) κ f :=
  avgCrossEntropy_min_iff_ae_eq_softMAPDecoder (uniformBitPMF k) κ f hg

/-- **Joint-to-decoupled cross-entropy optimality equivalence**: an encoder-decoder pair `(f, g)`
with `Measurable g` globally minimizes `avgCrossEntropy pU κ` over all pairs `(f', g')` with
`Measurable g'` if and only if `f` globally minimizes `avgCondEntropy pU κ` and `g` equals
`softMAPDecoder pU κ f` almost everywhere under `channelMarginalMeasure pU κ f`. -/
theorem joint_avgCrossEntropy_min_iff (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) :
    (∀ (f' : (Fin k → Bool) → 𝒳) (g' : 𝒴 → Fin k → unitInterval), Measurable g' →
      avgCrossEntropy pU κ f g ≤ avgCrossEntropy pU κ f' g') ↔
      (∀ f' : (Fin k → Bool) → 𝒳, avgCondEntropy pU κ f ≤ avgCondEntropy pU κ f') ∧
        g =ᵐ[channelMarginalMeasure pU κ f] softMAPDecoder pU κ f := by
  refine ⟨fun hjoint ↦ ?_, fun ⟨hf_min, hg_ae⟩ f' g' hg' ↦ ?_⟩
  · have hg_ae : g =ᵐ[channelMarginalMeasure pU κ f] softMAPDecoder pU κ f :=
      (avgCrossEntropy_min_iff_ae_eq_softMAPDecoder pU κ f hg).mp fun g' hg' ↦ hjoint f g' hg'
    have hval : avgCrossEntropy pU κ f g = ENNReal.ofReal (avgCondEntropy pU κ f) :=
      (avgCrossEntropy_eq_softMAP_iff_ae_eq pU κ f hg).mpr hg_ae
    refine ⟨fun f' ↦ ?_, hg_ae⟩
    have hle := hjoint f' (softMAPDecoder pU κ f') (measurable_softMAPDecoder pU κ f')
    rw [hval, avgCrossEntropy_softMAPDecoder] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (avgCondEntropy_nonneg pU κ f')).mp hle
  · rw [(avgCrossEntropy_eq_softMAP_iff_ae_eq pU κ f hg).mpr hg_ae]
    exact (ENNReal.ofReal_le_ofReal (hf_min f')).trans
      (avgCrossEntropy_softMAPDecoder pU κ f' ▸ avgCrossEntropy_softMAPDecoder_le pU κ f' hg')

/-- **Two-stage decoupled training optimality**: if encoder `f` globally minimizes conditional
entropy `avgCondEntropy pU κ` and measurable soft decoder `g` minimizes the bit-averaged expected
KL divergence from `posteriorBitProb pU κ f`, then `(f, g)` globally minimizes `avgCrossEntropy`. -/
theorem decoupled_avgCrossEntropy_min_of_condEntropy_and_kl_min (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {f : (Fin k → Bool) → 𝒳}
    (hf : ∀ f' : (Fin k → Bool) → 𝒳, avgCondEntropy pU κ f ≤ avgCondEntropy pU κ f')
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g)
    (hkl : ∀ g' : 𝒴 → Fin k → unitInterval, Measurable g' →
      (k : ℝ≥0∞)⁻¹ * (∑ i : Fin k, ∫⁻ y,
        binaryKL2 (posteriorBitProb pU κ f i y) (g y i) ∂(channelMarginalMeasure pU κ f)) ≤
      (k : ℝ≥0∞)⁻¹ * (∑ i : Fin k, ∫⁻ y,
        binaryKL2 (posteriorBitProb pU κ f i y) (g' y i) ∂(channelMarginalMeasure pU κ f))) :
    ∀ (f' : (Fin k → Bool) → 𝒳) (g' : 𝒴 → Fin k → unitInterval), Measurable g' →
      avgCrossEntropy pU κ f g ≤ avgCrossEntropy pU κ f' g' := by
  refine (joint_avgCrossEntropy_min_iff pU κ f hg).mpr ⟨hf, ?_⟩
  refine (avgCrossEntropy_min_iff_ae_eq_softMAPDecoder pU κ f hg).mp fun g' hg' ↦ ?_
  rw [avgCrossEntropy_eq_kl_add_avgCondEntropy pU κ f hg,
    avgCrossEntropy_eq_kl_add_avgCondEntropy pU κ f hg']
  exact add_le_add (hkl g' hg') le_rfl

end SoftMAPOptimality

/-! ### Soft-MAP bit error rate closed form and optimality -/

section SoftMAPBitErrorRate

variable {k : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

private lemma ber_pointwise_eq_indicator_sum (b : Bool) (q : ℝ) :
    (if decide (q > 1 / 2) = b then (0 : ℝ) else 1) =
      (b.toNat : ℝ) * (if q ≤ 1 / 2 then 1 else 0) +
        (1 - (b.toNat : ℝ)) * (if q > 1 / 2 then 1 else 0) := by
  by_cases hgt : q > 1 / 2
  · have hle : ¬ q ≤ 1 / 2 := not_le.mpr hgt
    rw [decide_eq_true hgt]
    simp only [hgt, hle, ↓reduceIte]
    cases b <;> simp
  · have hle : q ≤ 1 / 2 := le_of_not_gt hgt
    rw [decide_eq_false hgt]
    simp only [hgt, hle, ↓reduceIte]
    cases b <;> simp

/-- Equivalence of `bitErrorRate` with the expected sum of threshold indicators
`Uᵢ · 1[gᵢ(Y) ≤ 1/2] + (1 - Uᵢ) · 1[gᵢ(Y) > 1/2]`. -/
theorem bitErrorRate_eq_indicator_sum (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) (i : Fin k) :
    bitErrorRate pU κ f g i = ∑ u : Fin k → Bool, (pU u : ℝ) *
      ∫ y, (((u i).toNat : ℝ) * (if (g y i : ℝ) ≤ 1 / 2 then 1 else 0) +
        (1 - ((u i).toNat : ℝ)) * (if (g y i : ℝ) > 1 / 2 then 1 else 0)) ∂(κ (f u)) := by
  rw [bitErrorRate_def]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg ((pU u : ℝ) * ·) (integral_congr_ae ?_)
  exact Filter.Eventually.of_forall fun y ↦ ber_pointwise_eq_indicator_sum (u i) (g y i : ℝ)

/-- Equivalence of `avgBitErrorRate` with the bit-averaged indicator expectation
`(1 / k) * ∑ᵢ E[Uᵢ · 1[gᵢ(Y) ≤ 1/2] + (1 - Uᵢ) · 1[gᵢ(Y) > 1/2]]`. -/
theorem avgBitErrorRate_eq_indicator_sum (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) :
    avgBitErrorRate pU κ f g = (k : ℝ)⁻¹ * ∑ i : Fin k, ∑ u : Fin k → Bool, (pU u : ℝ) *
      ∫ y, (((u i).toNat : ℝ) * (if (g y i : ℝ) ≤ 1 / 2 then 1 else 0) +
        (1 - ((u i).toNat : ℝ)) * (if (g y i : ℝ) > 1 / 2 then 1 else 0)) ∂(κ (f u)) := by
  rw [avgBitErrorRate_def]
  exact congrArg ((k : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦
    bitErrorRate_eq_indicator_sum pU κ f g i)

private lemma measurable_threshold_indicator {q : 𝒴 → ℝ} (hq : Measurable q) (b : Bool) :
    Measurable fun y ↦ if decide (q y > 1 / 2) = b then (0 : ℝ) else 1 := by
  cases b
  · simp only [decide_eq_false_iff_not, gt_iff_lt, not_lt]
    exact Measurable.ite (measurableSet_le hq measurable_const) measurable_const measurable_const
  · simp only [decide_eq_true_eq, gt_iff_lt]
    exact Measurable.ite (measurableSet_lt measurable_const hq) measurable_const measurable_const

private lemma integrable_min_posteriorBitProb (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    Integrable (fun y ↦ min (posteriorBitProb pU κ f i y : ℝ)
      (1 - (posteriorBitProb pU κ f i y : ℝ))) (channelMarginalMeasure pU κ f) := by
  have hq : Measurable fun y ↦ (posteriorBitProb pU κ f i y : ℝ) :=
    continuous_subtype_val.measurable.comp (measurable_posteriorBitProb pU κ f i)
  refine Integrable.of_bound (hq.min (measurable_const.sub hq)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦ ?_)
  set q := posteriorBitProb pU κ f i y
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min q.2.1 (sub_nonneg.mpr q.2.2))]
  exact (min_le_left _ _).trans q.2.2

/-- Per-bit soft-MAP bit error rate equals the marginal expectation of
`min (posteriorBitProb pU κ f i y) (1 - posteriorBitProb pU κ f i y)`. -/
theorem mapBitErrorRate_eq_integral_min (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    mapBitErrorRate pU κ f i =
      ∫ y, min (posteriorBitProb pU κ f i y : ℝ) (1 - (posteriorBitProb pU κ f i y : ℝ))
        ∂(channelMarginalMeasure pU κ f) := by
  rw [mapBitErrorRate_def, bitErrorRate_def]
  have hq : Measurable fun y ↦ (posteriorBitProb pU κ f i y : ℝ) :=
    continuous_subtype_val.measurable.comp (measurable_posteriorBitProb pU κ f i)
  let ψ : Bool → 𝒴 → ℝ := fun b y ↦
    if decide ((posteriorBitProb pU κ f i y : ℝ) > 1 / 2) = b then 0 else 1
  have hdis := integral_posteriorBitProb_disintegration pU κ f i ψ
    (measurable_threshold_indicator hq) 1 (fun b y ↦ by dsimp [ψ]; split_ifs <;> norm_num)
  refine (Finset.sum_congr rfl fun u _ ↦ by simp only [softMAPDecoder_apply]; rfl).trans
    (hdis.trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)))
  dsimp [ψ]
  set q : ℝ := (posteriorBitProb pU κ f i y : ℝ)
  by_cases hgt : q > 1 / 2
  · rw [decide_eq_true hgt]
    simp only [↓reduceIte, Bool.true_eq_false, mul_zero, mul_one, zero_add]
    exact (min_eq_right (by linarith)).symm
  · rw [decide_eq_false hgt]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero]
    exact (min_eq_left (by linarith)).symm

/-- Block-averaged soft-MAP bit error rate equals
`(1 / k) * ∑ᵢ ∫ y, min (pᵢ(y)) (1 - pᵢ(y)) ∂μ_Y`. -/
theorem mapAvgBitErrorRate_eq_sum_integral_min (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) :
    mapAvgBitErrorRate pU κ f = (k : ℝ)⁻¹ * ∑ i : Fin k,
      ∫ y, min (posteriorBitProb pU κ f i y : ℝ) (1 - (posteriorBitProb pU κ f i y : ℝ))
        ∂(channelMarginalMeasure pU κ f) := by
  rw [mapAvgBitErrorRate_def, avgBitErrorRate_def]
  simp_rw [← mapBitErrorRate_def]
  exact congrArg ((k : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦
    mapBitErrorRate_eq_integral_min pU κ f i)

/-- The soft-MAP decoder minimizes per-bit hard-thresholded bit error rate over all measurable soft
decoders. -/
theorem mapBitErrorRate_le_bitErrorRate (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) (i : Fin k) :
    mapBitErrorRate pU κ f i ≤ bitErrorRate pU κ f g i := by
  rw [mapBitErrorRate_eq_integral_min, bitErrorRate_def]
  have hgi : Measurable fun y ↦ (g y i : ℝ) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply i).comp hg)
  have hq : Measurable fun y ↦ (posteriorBitProb pU κ f i y : ℝ) :=
    continuous_subtype_val.measurable.comp (measurable_posteriorBitProb pU κ f i)
  let ψ : Bool → 𝒴 → ℝ := fun b y ↦ if decide ((g y i : ℝ) > 1 / 2) = b then 0 else 1
  have hψ := measurable_threshold_indicator hgi
  rw [integral_posteriorBitProb_disintegration pU κ f i ψ hψ 1
    (fun b y ↦ by dsimp [ψ]; split_ifs <;> norm_num)]
  refine integral_mono (integrable_min_posteriorBitProb pU κ f i)
    (Integrable.of_bound ((hq.mul (hψ true)).add
        ((measurable_const.sub hq).mul (hψ false))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ by
        set q := posteriorBitProb pU κ f i y
        rw [Real.norm_eq_abs]
        dsimp [ψ]
        cases decide ((g y i : ℝ) > 1 / 2)
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero]
          rw [abs_of_nonneg q.2.1]
          exact q.2.2
        · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, mul_one, zero_add]
          rw [abs_of_nonneg (sub_nonneg.mpr q.2.2)]
          linarith [q.2.1]))
    fun y ↦ ?_
  dsimp [ψ]
  cases decide ((g y i : ℝ) > 1 / 2)
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero]
    exact min_le_left _ _
  · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, mul_one, zero_add]
    exact min_le_right _ _

/-- The soft-MAP decoder minimizes block-averaged bit error rate over all measurable soft decoders.
-/
theorem mapAvgBitErrorRate_le_avgBitErrorRate (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    {g : 𝒴 → Fin k → unitInterval} (hg : Measurable g) :
    mapAvgBitErrorRate pU κ f ≤ avgBitErrorRate pU κ f g := by
  rw [mapAvgBitErrorRate_def, avgBitErrorRate_def, avgBitErrorRate_def]
  simp_rw [← mapBitErrorRate_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ mapBitErrorRate_le_bitErrorRate pU κ f hg i)
    (inv_nonneg.mpr (Nat.cast_nonneg k))

end SoftMAPBitErrorRate

/-! ### Two-sided bounds between conditional bit entropy and soft-MAP bit error rate -/

section TwoSidedBounds

variable {k : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Per-bit linear lower bound `2 * mapBitErrorRate pU κ f i ≤ bitCondEntropy pU κ f i`. -/
theorem two_mul_mapBitErrorRate_le_bitCondEntropy (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    2 * mapBitErrorRate pU κ f i ≤ bitCondEntropy pU κ f i := by
  rw [mapBitErrorRate_eq_integral_min, ← integral_const_mul, bitCondEntropy_def]
  refine integral_mono ((integrable_min_posteriorBitProb pU κ f i).const_mul 2)
    (integrable_binEntropy2_posteriorBitProb pU κ f i) fun y ↦ ?_
  exact two_mul_min_le_binEntropy2 (posteriorBitProb pU κ f i y).2.1
    (posteriorBitProb pU κ f i y).2.2

/-- Per-bit concave Jensen upper bound
`bitCondEntropy pU κ f i ≤ binEntropy2 (mapBitErrorRate pU κ f i)` for normalized priors. -/
theorem bitCondEntropy_le_binEntropy2_mapBitErrorRate (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    (hpU : ∑ u : Fin k → Bool, pU u = 1) (i : Fin k) :
    bitCondEntropy pU κ f i ≤ binEntropy2 (mapBitErrorRate pU κ f i) := by
  have : IsProbabilityMeasure (channelMarginalMeasure pU κ f) :=
    isProbabilityMeasure_channelMarginalMeasure pU κ f hpU
  let T : 𝒴 → ℝ := fun y ↦
    min (posteriorBitProb pU κ f i y : ℝ) (1 - (posteriorBitProb pU κ f i y : ℝ))
  have hT_mem : ∀ᵐ y ∂(channelMarginalMeasure pU κ f), T y ∈ Set.Icc (0 : ℝ) 1 := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    set q := posteriorBitProb pU κ f i y
    exact ⟨le_min q.2.1 (sub_nonneg.mpr q.2.2), (min_le_left _ _).trans q.2.2⟩
  have hT_int : Integrable T (channelMarginalMeasure pU κ f) :=
    integrable_min_posteriorBitProb pU κ f i
  have hcomp_eq : (binEntropy2 ∘ T) = fun y ↦ binEntropy2 (posteriorBitProb pU κ f i y) :=
    funext fun y ↦ binEntropy2_min_eq (posteriorBitProb pU κ f i y : ℝ)
  have hHT_int : Integrable (binEntropy2 ∘ T) (channelMarginalMeasure pU κ f) := by
    rw [hcomp_eq]
    exact integrable_binEntropy2_posteriorBitProb pU κ f i
  have hjensen := concaveOn_binEntropy2.le_map_integral binEntropy2_continuous.continuousOn
    isClosed_Icc hT_mem hT_int hHT_int
  change (∫ y, (binEntropy2 ∘ T) y ∂(channelMarginalMeasure pU κ f)) ≤
    binEntropy2 (∫ y, T y ∂(channelMarginalMeasure pU κ f)) at hjensen
  rwa [hcomp_eq, ← bitCondEntropy_def, ← mapBitErrorRate_eq_integral_min] at hjensen

/-- **Per-bit two-sided bound between BER and optimal BCE**: for any normalized prior `pU`,
Markov kernel `κ`, encoder `f`, and bit index `i`,
`2 * mapBitErrorRate pU κ f i ≤ bitCondEntropy pU κ f i ≤ binEntropy2 (mapBitErrorRate pU κ f i)`.
-/
theorem two_sided_bound_bitCondEntropy (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    (hpU : ∑ u : Fin k → Bool, pU u = 1) (i : Fin k) :
    2 * mapBitErrorRate pU κ f i ≤ bitCondEntropy pU κ f i ∧
      bitCondEntropy pU κ f i ≤ binEntropy2 (mapBitErrorRate pU κ f i) :=
  ⟨two_mul_mapBitErrorRate_le_bitCondEntropy pU κ f i,
    bitCondEntropy_le_binEntropy2_mapBitErrorRate pU κ f hpU i⟩

/-- Per-bit two-sided BER–BCE bound under the uniform message prior `uniformBitPMF k`. -/
theorem two_sided_bound_bitCondEntropy_uniform
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) (i : Fin k) :
    2 * mapBitErrorRate (uniformBitPMF k) κ f i ≤ bitCondEntropy (uniformBitPMF k) κ f i ∧
      bitCondEntropy (uniformBitPMF k) κ f i ≤
        binEntropy2 (mapBitErrorRate (uniformBitPMF k) κ f i) :=
  two_sided_bound_bitCondEntropy (uniformBitPMF k) κ f (sum_uniformBitPMF k) i

/-- Block-averaged two-sided BER–BCE bound for any normalized prior `pU`. -/
theorem two_sided_bound_avgCondEntropy_of_sum_eq_one (pU : (Fin k → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳)
    (hpU : ∑ u : Fin k → Bool, pU u = 1) :
    2 * mapAvgBitErrorRate pU κ f ≤ avgCondEntropy pU κ f ∧
      avgCondEntropy pU κ f ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, binEntropy2 (mapBitErrorRate pU κ f i) := by
  have hk_inv : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
  refine ⟨?_, ?_⟩
  · rw [mapAvgBitErrorRate_def, avgBitErrorRate_def, avgCondEntropy_def, ← mul_assoc,
      mul_comm 2 (k : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hk_inv
    rw [← mapBitErrorRate_def]
    exact two_mul_mapBitErrorRate_le_bitCondEntropy pU κ f i
  · rw [avgCondEntropy_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ bitCondEntropy_le_binEntropy2_mapBitErrorRate pU κ f hpU i)
      hk_inv

/-- **Block-averaged two-sided bound between BER and optimal BCE** under the uniform message prior
`uniformBitPMF k`. -/
theorem two_sided_bound_avgCondEntropy
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin k → Bool) → 𝒳) :
    2 * mapAvgBitErrorRate (uniformBitPMF k) κ f ≤ avgCondEntropy (uniformBitPMF k) κ f ∧
      avgCondEntropy (uniformBitPMF k) κ f ≤
        (k : ℝ)⁻¹ * ∑ i : Fin k, binEntropy2 (mapBitErrorRate (uniformBitPMF k) κ f i) :=
  two_sided_bound_avgCondEntropy_of_sum_eq_one (uniformBitPMF k) κ f (sum_uniformBitPMF k)

end TwoSidedBounds

/-! ### Coordinate-encoder reduction and tightness of the two-sided bounds -/

section TightnessAndInterior

private lemma sum_fin_one_bool {M : Type*} [AddCommMonoid M] (φ : (Fin 1 → Bool) → M) :
    (∑ u : Fin 1 → Bool, φ u) = φ (fun _ ↦ false) + φ (fun _ ↦ true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    ⟨fun b _ ↦ b, fun u ↦ u 0, fun _ ↦ rfl, fun u ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
  rw [← Equiv.sum_comp e φ, Fintype.sum_bool, add_comm]
  rfl

private lemma filter_fin_one_true :
    Finset.univ.filter (fun u : Fin 1 → Bool ↦ u 0 = true) = {fun _ ↦ true} := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h], fun h ↦ congrFun h 0⟩

private lemma ennreal_coe_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0) :
    ∑ x ∈ s, (c x : ℝ≥0∞) = ((∑ x ∈ s, c x : ℝ≥0) : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ENNReal.coe_add, ih]

private lemma sum_filter_coord_uniformBitPMF {k : ℕ} (i : Fin k) (b : Bool) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = b),
      (uniformBitPMF k u : ℝ≥0∞) = ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) := by
  have heq : ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = true), uniformBitPMF k u =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = false), uniformBitPMF k u := by
    refine Finset.sum_nbij (fun u ↦ Function.update u i (!u i)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [Function.update_self, hu]; rfl
    · intro u₁ _ u₂ _ h
      funext j
      by_cases hji : j = i
      · subst hji
        have hj := congrFun h j
        simpa using hj
      · have hj := congrFun h j
        simpa [Function.update_of_ne hji] using hj
    · intro v hv
      refine ⟨Function.update v i (!v i), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [Function.update_self, hv]; rfl
      · funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji]
    · intro _ _; simp [uniformBitPMF_apply]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin k → Bool ↦ u i = true) (uniformBitPMF k)
  have hnot : Finset.univ.filter (fun u : Fin k → Bool ↦ ¬ u i = true) =
      Finset.univ.filter (fun u : Fin k → Bool ↦ u i = false) := by
    ext u; cases u i <;> simp
  rw [hnot, sum_uniformBitPMF k] at hpart
  have hfalse : ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = false),
      uniformBitPMF k u = (2 : ℝ≥0)⁻¹ := by
    rw [heq] at hpart
    have hR : ((∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = false),
          uniformBitPMF k u : ℝ≥0) : ℝ) +
        ((∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = false),
          uniformBitPMF k u : ℝ≥0) : ℝ) = 1 := by
      exact_mod_cast hpart
    ext
    change ((∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ u i = false),
      uniformBitPMF k u : ℝ≥0) : ℝ) = (2 : ℝ)⁻¹
    linarith
  rw [ennreal_coe_finset_sum]
  cases b
  · rw [hfalse]; simp
  · rw [heq, hfalse]; simp

private lemma finset_sum_smul_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (c : ι → ℝ≥0∞) (μ : Measure α) :
    (∑ i ∈ s, c i • μ) = (∑ i ∈ s, c i) • μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    ext t ht
    simp [add_mul]

private lemma channelMarginalMeasure_coord_eq {k : ℕ} {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (κ : Kernel 𝒳 𝒴) (φ : Bool → 𝒳) (i : Fin k) :
    channelMarginalMeasure (uniformBitPMF k) κ (fun u ↦ φ (u i)) =
      channelMarginalMeasure (uniformBitPMF 1) κ (fun u ↦ φ (u 0)) := by
  have hform : ∀ {m : ℕ} (j : Fin m),
      channelMarginalMeasure (uniformBitPMF m) κ (fun u ↦ φ (u j)) =
        ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) • κ (φ true) + ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) • κ (φ false) := by
    intro m j
    rw [channelMarginalMeasure_def]
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : Fin m → Bool ↦ u j = true) (fun u ↦ (uniformBitPMF m u : ℝ≥0∞) • κ (φ (u j)))
    have hnot : Finset.univ.filter (fun u : Fin m → Bool ↦ ¬ u j = true) =
        Finset.univ.filter (fun u : Fin m → Bool ↦ u j = false) := by
      ext u; cases u j <;> simp
    rw [← hpart, hnot]
    have htrue : ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool ↦ u j = true),
        (uniformBitPMF m u : ℝ≥0∞) • κ (φ (u j)) = ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) • κ (φ true) := by
      rw [Finset.sum_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
        finset_sum_smul_measure, sum_filter_coord_uniformBitPMF j true]
    have hfalse : ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool ↦ u j = false),
        (uniformBitPMF m u : ℝ≥0∞) • κ (φ (u j)) = ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) • κ (φ false) := by
      rw [Finset.sum_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
        finset_sum_smul_measure, sum_filter_coord_uniformBitPMF j false]
    rw [htrue, hfalse]
  rw [hform i, hform 0]

private lemma posteriorBitProb_coord_eq {k : ℕ} {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (κ : Kernel 𝒳 𝒴) (φ : Bool → 𝒳) (i : Fin k) :
    posteriorBitProb (uniformBitPMF k) κ (fun u ↦ φ (u i)) i =
      posteriorBitProb (uniformBitPMF 1) κ (fun u ↦ φ (u 0)) 0 := by
  funext y
  rw [posteriorBitProb_def, posteriorBitProb_def, channelMarginalMeasure_coord_eq κ φ i]
  set μY := channelMarginalMeasure (uniformBitPMF 1) κ (fun u ↦ φ (u 0))
  have hsum : ∀ {m : ℕ} (j : Fin m),
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool ↦ u j = true),
        (uniformBitPMF m u : ℝ≥0∞) * (κ (φ (u j))).rnDeriv μY y =
        ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) * (κ (φ true)).rnDeriv μY y := by
    intro m j
    rw [Finset.sum_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
      ← Finset.sum_mul, sum_filter_coord_uniformBitPMF j true]
  rw [hsum i, hsum 0]

private lemma mapBitErrorRate_coord_eq {k : ℕ} {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (φ : Bool → 𝒳) (i : Fin k) :
    mapBitErrorRate (uniformBitPMF k) κ (fun u ↦ φ (u i)) i =
      mapAvgBitErrorRate (uniformBitPMF 1) κ (fun u ↦ φ (u 0)) := by
  rw [mapAvgBitErrorRate_def, avgBitErrorRate_def, Fin.sum_univ_one, Nat.cast_one, inv_one,
    one_mul, ← mapBitErrorRate_def, mapBitErrorRate_eq_integral_min,
    mapBitErrorRate_eq_integral_min, channelMarginalMeasure_coord_eq κ φ i,
    posteriorBitProb_coord_eq κ φ i]

private lemma bitCondEntropy_coord_eq {k : ℕ} {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (κ : Kernel 𝒳 𝒴)
    (φ : Bool → 𝒳) (i : Fin k) :
    bitCondEntropy (uniformBitPMF k) κ (fun u ↦ φ (u i)) i =
      avgCondEntropy (uniformBitPMF 1) κ (fun u ↦ φ (u 0)) := by
  rw [avgCondEntropy_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
    bitCondEntropy_def, bitCondEntropy_def, channelMarginalMeasure_coord_eq κ φ i,
    posteriorBitProb_coord_eq κ φ i]

/-- Binary symmetric channel kernel on `Bool` with crossover probability parameter `t`, flipping
`x` to `!x` with weight `ENNReal.ofReal t` and retaining `x` with weight `ENNReal.ofReal (1 - t)`.
-/
noncomputable def bscKernel (t : ℝ) : Kernel Bool Bool where
  toFun x := ENNReal.ofReal t • Measure.dirac (!x) + ENNReal.ofReal (1 - t) • Measure.dirac x
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `bscKernel`. -/
theorem bscKernel_def (t : ℝ) (x : Bool) :
    bscKernel t x =
      ENNReal.ofReal t • Measure.dirac (!x) + ENNReal.ofReal (1 - t) • Measure.dirac x := by
  rfl

/-- Pointwise evaluation of `bscKernel`. -/
@[simp]
theorem bscKernel_apply (t : ℝ) (x : Bool) :
    bscKernel t x =
      ENNReal.ofReal t • Measure.dirac (!x) + ENNReal.ofReal (1 - t) • Measure.dirac x := by
  rfl

/-- Singleton transition mass of `bscKernel t`. -/
theorem bscKernel_singleton (t : ℝ) (x y : Bool) :
    bscKernel t x {y} = if y = x then ENNReal.ofReal (1 - t) else ENNReal.ofReal t := by
  cases x <;> cases y <;> simp [bscKernel_apply]

/-- For every `t ∈ Set.Icc (0 : ℝ) 1`, `bscKernel t` is a Markov kernel. -/
theorem isMarkovKernel_bscKernel {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (bscKernel t) where
  isProbabilityMeasure x :=
    { measure_univ := by
        rw [bscKernel_apply, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
          smul_eq_mul, smul_eq_mul, mul_one, mul_one,
          ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2), add_sub_cancel, ENNReal.ofReal_one] }

private lemma channelMarginalMeasure_bscKernel_singleton {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (y : Bool) :
    channelMarginalMeasure (uniformBitPMF 1) (bscKernel t) (fun u ↦ u 0) {y} =
      ENNReal.ofReal (1 / 2) := by
  have hhalf : (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal]; norm_num
  rw [channelMarginalMeasure_apply, sum_fin_one_bool]
  simp only [uniformBitPMF_apply, pow_one, hhalf]
  cases y <;>
    { simp only [bscKernel_singleton, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      rw [← mul_add, ← ENNReal.ofReal_add (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])]
      ring_nf
      simp }

private lemma coe_posteriorBitProb_bscKernel {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Bool) :
    (posteriorBitProb (uniformBitPMF 1) (bscKernel t) (fun u ↦ u 0) 0 y : ℝ) =
      if y then 1 - t else t := by
  have : IsMarkovKernel (bscKernel t) := isMarkovKernel_bscKernel ht
  have hne : channelMarginalMeasure (uniformBitPMF 1) (bscKernel t) (fun u ↦ u 0) {y} ≠ 0 := by
    rw [channelMarginalMeasure_bscKernel_singleton ht y]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [coe_posteriorBitProb_uniformBitPMF_eq_div_of_singleton (bscKernel t) (fun u ↦ u 0) 0 hne,
    filter_fin_one_true, Finset.sum_singleton, sum_fin_one_bool]
  cases y <;>
    { simp only [bscKernel_singleton, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
      ring }

/-- For `t ∈ [0, 1 / 2]`, the one-bit identity encoder over `bscKernel t` achieves soft-MAP bit
error rate `t`. -/
theorem mapAvgBitErrorRate_bscKernel_id {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    mapAvgBitErrorRate (uniformBitPMF 1) (bscKernel t) (fun u ↦ u 0) = t := by
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have : IsMarkovKernel (bscKernel t) := isMarkovKernel_bscKernel ht1
  rw [mapAvgBitErrorRate_eq_sum_integral_min, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
    integral_fintype (integrable_min_posteriorBitProb (uniformBitPMF 1) (bscKernel t)
      (fun u ↦ u 0) 0),
    Fintype.sum_bool]
  simp only [Measure.real_def, channelMarginalMeasure_bscKernel_singleton ht1,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul,
    coe_posteriorBitProb_bscKernel ht1]
  have hmin1 : min (1 - t) (1 - (1 - t)) = t := by
    rw [sub_sub_cancel]
    exact min_eq_right (by linarith [ht.2])
  have hmin2 : min t (1 - t) = t := min_eq_left (by linarith [ht.2])
  simp only [↓reduceIte, Bool.false_eq_true, hmin1, hmin2]
  ring

/-- For `t ∈ [0, 1 / 2]`, the one-bit identity encoder over `bscKernel t` achieves conditional
entropy `binEntropy2 t`, making the upper bound in the two-sided inequality hold with equality. -/
theorem avgCondEntropy_bscKernel_id {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    avgCondEntropy (uniformBitPMF 1) (bscKernel t) (fun u ↦ u 0) = binEntropy2 t ∧
      avgCondEntropy (uniformBitPMF 1) (bscKernel t) (fun u ↦ u 0) =
        binEntropy2 (mapAvgBitErrorRate (uniformBitPMF 1) (bscKernel t) (fun u ↦ u 0)) := by
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have : IsMarkovKernel (bscKernel t) := isMarkovKernel_bscKernel ht1
  have hval : avgCondEntropy (uniformBitPMF 1) (bscKernel t) (fun u ↦ u 0) = binEntropy2 t := by
    rw [avgCondEntropy_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, bitCondEntropy_def,
      integral_fintype (integrable_binEntropy2_posteriorBitProb (uniformBitPMF 1) (bscKernel t)
        (fun u ↦ u 0) 0),
      Fintype.sum_bool]
    simp only [Measure.real_def, channelMarginalMeasure_bscKernel_singleton ht1,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul,
      coe_posteriorBitProb_bscKernel ht1, ↓reduceIte, Bool.false_eq_true, binEntropy2_one_sub]
    ring
  exact ⟨hval, by rw [hval, mapAvgBitErrorRate_bscKernel_id ht]⟩

/-- For arbitrary block length `k`, bit index `i : Fin k`, and `t ∈ [0, 1 / 2]`, the coordinate
encoder `fun u ↦ u i` over `bscKernel t` achieves `mapBitErrorRate = t`. -/
theorem mapBitErrorRate_bscKernel_coord {k : ℕ} (i : Fin k) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    mapBitErrorRate (uniformBitPMF k) (bscKernel t) (fun u ↦ u i) i = t := by
  have : IsMarkovKernel (bscKernel t) := isMarkovKernel_bscKernel ⟨ht.1, ht.2.trans (by norm_num)⟩
  exact (mapBitErrorRate_coord_eq (bscKernel t) id i).trans (mapAvgBitErrorRate_bscKernel_id ht)

/-- For arbitrary block length `k`, bit index `i : Fin k`, and `t ∈ [0, 1 / 2]`, the coordinate
encoder `fun u ↦ u i` over `bscKernel t` achieves `bitCondEntropy = binEntropy2 t`. -/
theorem bitCondEntropy_bscKernel_coord {k : ℕ} (i : Fin k) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    bitCondEntropy (uniformBitPMF k) (bscKernel t) (fun u ↦ u i) i = binEntropy2 t ∧
      bitCondEntropy (uniformBitPMF k) (bscKernel t) (fun u ↦ u i) i =
        binEntropy2 (mapBitErrorRate (uniformBitPMF k) (bscKernel t) (fun u ↦ u i) i) := by
  have hce : bitCondEntropy (uniformBitPMF k) (bscKernel t) (fun u ↦ u i) i = binEntropy2 t :=
    (bitCondEntropy_coord_eq (bscKernel t) id i).trans (avgCondEntropy_bscKernel_id ht).1
  exact ⟨hce, by rw [hce, mapBitErrorRate_bscKernel_coord i ht]⟩

/-- Binary erasure channel kernel on `Fin 3` adapted to a one-bit encoder `f : (Fin 1 → Bool) →
Fin 3` and target BER `t ∈ [0, 1 / 2]`: sends `f (fun _ ↦ false)` to `(1 - 2t) δ₀ + 2t δ₂`,
`f (fun _ ↦ true)` to `(1 - 2t) δ₁ + 2t δ₂`, and any unused input symbol to the erasure symbol
`2`. -/
noncomputable def becTightnessKernel (f : (Fin 1 → Bool) → Fin 3) (t : ℝ) :
    Kernel (Fin 3) (Fin 3) where
  toFun x :=
    if x = f (fun _ ↦ false) then
      ENNReal.ofReal (1 - 2 * t) • Measure.dirac 0 + ENNReal.ofReal (2 * t) • Measure.dirac 2
    else if x = f (fun _ ↦ true) then
      ENNReal.ofReal (1 - 2 * t) • Measure.dirac 1 + ENNReal.ofReal (2 * t) • Measure.dirac 2
    else
      Measure.dirac 2
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `becTightnessKernel`. -/
theorem becTightnessKernel_def (f : (Fin 1 → Bool) → Fin 3) (t : ℝ) (x : Fin 3) :
    becTightnessKernel f t x =
      if x = f (fun _ ↦ false) then
        ENNReal.ofReal (1 - 2 * t) • Measure.dirac 0 + ENNReal.ofReal (2 * t) • Measure.dirac 2
      else if x = f (fun _ ↦ true) then
        ENNReal.ofReal (1 - 2 * t) • Measure.dirac 1 + ENNReal.ofReal (2 * t) • Measure.dirac 2
      else
        Measure.dirac 2 := by
  rfl

/-- Pointwise evaluation of `becTightnessKernel`. -/
@[simp]
theorem becTightnessKernel_apply (f : (Fin 1 → Bool) → Fin 3) (t : ℝ) (x : Fin 3) :
    becTightnessKernel f t x =
      if x = f (fun _ ↦ false) then
        ENNReal.ofReal (1 - 2 * t) • Measure.dirac 0 + ENNReal.ofReal (2 * t) • Measure.dirac 2
      else if x = f (fun _ ↦ true) then
        ENNReal.ofReal (1 - 2 * t) • Measure.dirac 1 + ENNReal.ofReal (2 * t) • Measure.dirac 2
      else
        Measure.dirac 2 := by
  rfl

/-- For every `f : (Fin 1 → Bool) → Fin 3` and `t ∈ Set.Icc (0 : ℝ) (1 / 2)`,
`becTightnessKernel f t` is a Markov kernel. -/
theorem isMarkovKernel_becTightnessKernel (f : (Fin 1 → Bool) → Fin 3) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsMarkovKernel (becTightnessKernel f t) where
  isProbabilityMeasure x :=
    { measure_univ := by
        rw [becTightnessKernel_apply]
        have h1 : 0 ≤ 1 - 2 * t := by linarith [ht.2]
        have h2 : 0 ≤ 2 * t := by linarith [ht.1]
        split_ifs
        · rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
            Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, smul_eq_mul, mul_one,
            mul_one, ← ENNReal.ofReal_add h1 h2, sub_add_cancel, ENNReal.ofReal_one]
        · rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
            Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, smul_eq_mul, mul_one,
            mul_one, ← ENNReal.ofReal_add h1 h2, sub_add_cancel, ENNReal.ofReal_one]
        · exact Measure.dirac_apply_of_mem (Set.mem_univ _) }

private lemma fin_one_false_ne_true :
    (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- Singleton transition probabilities of `becTightnessKernel f t` from `f (fun _ ↦ false)` match
the first column `(1 - 2t, 0, 2t)` of the binary erasure transition matrix. -/
theorem becTightnessKernel_false_singleton (f : (Fin 1 → Bool) → Fin 3) (t : ℝ) (y : Fin 3) :
    becTightnessKernel f t (f (fun _ ↦ false)) {y} =
      match y with
      | 0 => ENNReal.ofReal (1 - 2 * t)
      | 1 => 0
      | 2 => ENNReal.ofReal (2 * t) := by
  rw [becTightnessKernel_apply]
  simp only [↓reduceIte, add_apply, smul_apply, smul_eq_mul]
  fin_cases y <;> simp

/-- For any injective encoder `f : (Fin 1 → Bool) → Fin 3`, singleton transition probabilities of
`becTightnessKernel f t` from `f (fun _ ↦ true)` match the second column `(0, 1 - 2t, 2t)` of the
binary erasure transition matrix. -/
theorem becTightnessKernel_true_singleton {f : (Fin 1 → Bool) → Fin 3} (hf : Function.Injective f)
    (t : ℝ) (y : Fin 3) :
    becTightnessKernel f t (f (fun _ ↦ true)) {y} =
      match y with
      | 0 => 0
      | 1 => ENNReal.ofReal (1 - 2 * t)
      | 2 => ENNReal.ofReal (2 * t) := by
  have hne : f (fun _ ↦ true) ≠ f (fun _ ↦ false) := hf.ne fin_one_false_ne_true.symm
  rw [becTightnessKernel_apply]
  simp only [hne, ↓reduceIte, add_apply, smul_apply, smul_eq_mul]
  fin_cases y <;> simp

private lemma channelMarginalMeasure_becTightnessKernel_singleton {f : (Fin 1 → Bool) → Fin 3}
    (hf : Function.Injective f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) (y : Fin 3) :
    channelMarginalMeasure (uniformBitPMF 1) (becTightnessKernel f t) f {y} =
      match y with
      | 0 => ENNReal.ofReal (1 / 2 - t)
      | 1 => ENNReal.ofReal (1 / 2 - t)
      | 2 => ENNReal.ofReal (2 * t) := by
  have hhalf : (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal]; norm_num
  have h1 : 0 ≤ 1 - 2 * t := by linarith [ht.2]
  have h2 : 0 ≤ 2 * t := by linarith [ht.1]
  rw [channelMarginalMeasure_apply, sum_fin_one_bool]
  simp only [uniformBitPMF_apply, pow_one, hhalf, becTightnessKernel_false_singleton f t y,
    becTightnessKernel_true_singleton hf t y]
  fin_cases y
  · simp only [mul_zero, add_zero, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2)]
    congr 1; ring
  · simp only [mul_zero, zero_add, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2)]
    congr 1; ring
  · rw [← mul_add, ← ENNReal.ofReal_add h2 h2,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2)]
    congr 1; ring

private lemma coe_posteriorBitProb_bec_zero {f : (Fin 1 → Bool) → Fin 3}
    (hf : Function.Injective f) {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 1 / 2) :
    (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 0 : ℝ) = 0 := by
  have ht : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht0, ht_lt.le⟩
  have : IsMarkovKernel (becTightnessKernel f t) := isMarkovKernel_becTightnessKernel f ht
  have hne : channelMarginalMeasure (uniformBitPMF 1) (becTightnessKernel f t) f {0} ≠ 0 := by
    rw [channelMarginalMeasure_becTightnessKernel_singleton hf ht 0]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [coe_posteriorBitProb_uniformBitPMF_eq_div_of_singleton (becTightnessKernel f t) f 0 hne,
    filter_fin_one_true, Finset.sum_singleton, sum_fin_one_bool,
    becTightnessKernel_true_singleton hf t 0, becTightnessKernel_false_singleton f t 0]
  simp

private lemma coe_posteriorBitProb_bec_one {f : (Fin 1 → Bool) → Fin 3}
    (hf : Function.Injective f) {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 1 / 2) :
    (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 1 : ℝ) = 1 := by
  have ht : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht0, ht_lt.le⟩
  have : IsMarkovKernel (becTightnessKernel f t) := isMarkovKernel_becTightnessKernel f ht
  have hne : channelMarginalMeasure (uniformBitPMF 1) (becTightnessKernel f t) f {1} ≠ 0 := by
    rw [channelMarginalMeasure_becTightnessKernel_singleton hf ht 1]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [coe_posteriorBitProb_uniformBitPMF_eq_div_of_singleton (becTightnessKernel f t) f 0 hne,
    filter_fin_one_true, Finset.sum_singleton, sum_fin_one_bool,
    becTightnessKernel_true_singleton hf t 1, becTightnessKernel_false_singleton f t 1]
  simp only [ENNReal.toReal_zero, zero_add, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - 2 * t)]
  exact div_self (by linarith)

private lemma coe_posteriorBitProb_bec_two {f : (Fin 1 → Bool) → Fin 3}
    (hf : Function.Injective f) {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1 / 2) :
    (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 2 : ℝ) = 1 / 2 := by
  have ht : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht_pos.le, ht_le⟩
  have : IsMarkovKernel (becTightnessKernel f t) := isMarkovKernel_becTightnessKernel f ht
  have hne : channelMarginalMeasure (uniformBitPMF 1) (becTightnessKernel f t) f {2} ≠ 0 := by
    rw [channelMarginalMeasure_becTightnessKernel_singleton hf ht 2]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [coe_posteriorBitProb_uniformBitPMF_eq_div_of_singleton (becTightnessKernel f t) f 0 hne,
    filter_fin_one_true, Finset.sum_singleton, sum_fin_one_bool,
    becTightnessKernel_true_singleton hf t 2, becTightnessKernel_false_singleton f t 2,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * t)]
  field_simp [ht_pos.ne']
  ring

/-- For every injective one-bit encoder `f : (Fin 1 → Bool) → Fin 3` and every `t ∈ [0, 1 / 2]`,
the channel `becTightnessKernel f t` achieves soft-MAP bit error rate `t`. -/
theorem mapAvgBitErrorRate_becTightnessKernel {f : (Fin 1 → Bool) → Fin 3}
    (hf : Function.Injective f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    mapAvgBitErrorRate (uniformBitPMF 1) (becTightnessKernel f t) f = t := by
  have : IsMarkovKernel (becTightnessKernel f t) := isMarkovKernel_becTightnessKernel f ht
  rw [mapAvgBitErrorRate_eq_sum_integral_min, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
    integral_fintype (integrable_min_posteriorBitProb (uniformBitPMF 1)
      (becTightnessKernel f t) f 0),
    Fin.sum_univ_three]
  simp only [Measure.real_def, channelMarginalMeasure_becTightnessKernel_singleton hf ht,
    ENNReal.toReal_ofReal (by linarith [ht.2] : 0 ≤ 1 / 2 - t),
    ENNReal.toReal_ofReal (by linarith [ht.1] : 0 ≤ 2 * t), smul_eq_mul]
  have h01 : (1 / 2 - t) *
        min (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 0 : ℝ)
          (1 - (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 0 : ℝ)) +
      (1 / 2 - t) *
        min (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 1 : ℝ)
          (1 - (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 1 : ℝ)) = 0 := by
    rcases ht.2.eq_or_lt with rfl | ht_lt
    · simp
    · rw [coe_posteriorBitProb_bec_zero hf ht.1 ht_lt,
        coe_posteriorBitProb_bec_one hf ht.1 ht_lt]
      simp
  have h2 : 2 * t *
      min (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 2 : ℝ)
        (1 - (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 2 : ℝ)) = t := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · rw [coe_posteriorBitProb_bec_two hf ht_pos ht.2]
      norm_num
      ring
  linarith

/-- For every injective one-bit encoder `f : (Fin 1 → Bool) → Fin 3` and every `t ∈ [0, 1 / 2]`,
the channel `becTightnessKernel f t` achieves conditional entropy `2 * t`, making the lower bound
`2 * B(f) ≤ C(f)` hold with equality. -/
theorem avgCondEntropy_becTightnessKernel {f : (Fin 1 → Bool) → Fin 3}
    (hf : Function.Injective f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    avgCondEntropy (uniformBitPMF 1) (becTightnessKernel f t) f = 2 * t ∧
      2 * mapAvgBitErrorRate (uniformBitPMF 1) (becTightnessKernel f t) f =
        avgCondEntropy (uniformBitPMF 1) (becTightnessKernel f t) f := by
  have : IsMarkovKernel (becTightnessKernel f t) := isMarkovKernel_becTightnessKernel f ht
  have hval : avgCondEntropy (uniformBitPMF 1) (becTightnessKernel f t) f = 2 * t := by
    rw [avgCondEntropy_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, bitCondEntropy_def,
      integral_fintype (integrable_binEntropy2_posteriorBitProb (uniformBitPMF 1)
        (becTightnessKernel f t) f 0),
      Fin.sum_univ_three]
    simp only [Measure.real_def, channelMarginalMeasure_becTightnessKernel_singleton hf ht,
      ENNReal.toReal_ofReal (by linarith [ht.2] : 0 ≤ 1 / 2 - t),
      ENNReal.toReal_ofReal (by linarith [ht.1] : 0 ≤ 2 * t), smul_eq_mul]
    have h01 : (1 / 2 - t) *
          binEntropy2 (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 0 : ℝ) +
        (1 / 2 - t) *
          binEntropy2 (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 1 : ℝ) =
        0 := by
      rcases ht.2.eq_or_lt with rfl | ht_lt
      · simp
      · rw [coe_posteriorBitProb_bec_zero hf ht.1 ht_lt,
          coe_posteriorBitProb_bec_one hf ht.1 ht_lt, binEntropy2_zero, binEntropy2_one]
        ring
    have h2 : 2 * t *
        binEntropy2 (posteriorBitProb (uniformBitPMF 1) (becTightnessKernel f t) f 0 2 : ℝ) =
        2 * t := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp
      · rw [coe_posteriorBitProb_bec_two hf ht_pos ht.2, binEntropy2_half, mul_one]
    linarith
  exact ⟨hval, by rw [hval, mapAvgBitErrorRate_becTightnessKernel hf ht]⟩

/-- **General `k`-bit per-bit tightness of both sides of the two-sided BER–BCE bound**: for every
block length `k`, bit index `i : Fin k`, and target BER `t ∈ [0, 1 / 2]`, there exist Markov
channels and `k`-bit encoders achieving `mapBitErrorRate = t` with lower-bound equality
`2 * mapBitErrorRate = bitCondEntropy = 2 * t` and with upper-bound equality
`bitCondEntropy = binEntropy2 mapBitErrorRate = binEntropy2 t`. -/
theorem exists_channel_encoder_tightness {k : ℕ} (i : Fin k) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (∃ (κ : Kernel (Fin 3) (Fin 3)) (_ : IsMarkovKernel κ) (f : (Fin k → Bool) → Fin 3),
      mapBitErrorRate (uniformBitPMF k) κ f i = t ∧
        bitCondEntropy (uniformBitPMF k) κ f i = 2 * t ∧
        2 * mapBitErrorRate (uniformBitPMF k) κ f i = bitCondEntropy (uniformBitPMF k) κ f i) ∧
    (∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (f : (Fin k → Bool) → Bool),
      mapBitErrorRate (uniformBitPMF k) κ f i = t ∧
        bitCondEntropy (uniformBitPMF k) κ f i = binEntropy2 t ∧
        bitCondEntropy (uniformBitPMF k) κ f i =
          binEntropy2 (mapBitErrorRate (uniformBitPMF k) κ f i)) := by
  let φ : Bool → Fin 3 := fun b ↦ if b then 1 else 0
  let f₁ : (Fin 1 → Bool) → Fin 3 := fun u ↦ φ (u 0)
  have hf₁ : Function.Injective f₁ := by
    intro u₁ u₂ h
    funext j
    rw [Fin.eq_zero j]
    dsimp [f₁, φ] at h
    cases h₁ : u₁ 0 <;> cases h₂ : u₂ 0 <;> simp_all
  refine ⟨⟨becTightnessKernel f₁ t, isMarkovKernel_becTightnessKernel f₁ ht, fun u ↦ φ (u i), ?_⟩,
    ⟨bscKernel t, isMarkovKernel_bscKernel ⟨ht.1, ht.2.trans (by norm_num)⟩, fun u ↦ u i,
      mapBitErrorRate_bscKernel_coord i ht, (bitCondEntropy_bscKernel_coord i ht).1,
      (bitCondEntropy_bscKernel_coord i ht).2⟩⟩
  have : IsMarkovKernel (becTightnessKernel f₁ t) := isMarkovKernel_becTightnessKernel f₁ ht
  have hber : mapBitErrorRate (uniformBitPMF k) (becTightnessKernel f₁ t) (fun u ↦ φ (u i)) i =
      t := by
    rw [mapBitErrorRate_coord_eq (becTightnessKernel f₁ t) φ i]
    exact mapAvgBitErrorRate_becTightnessKernel hf₁ ht
  have hce : bitCondEntropy (uniformBitPMF k) (becTightnessKernel f₁ t) (fun u ↦ φ (u i)) i =
      2 * t := by
    rw [bitCondEntropy_coord_eq (becTightnessKernel f₁ t) φ i]
    exact (avgCondEntropy_becTightnessKernel hf₁ ht).1
  exact ⟨hber, hce, by rw [hber, hce]⟩

private lemma strictConcaveOn_binEntropy2 : StrictConcaveOn ℝ (Set.Icc 0 1) binEntropy2 := by
  have hsc := Real.strictConcave_binEntropy
  refine ⟨hsc.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [binEntropy2_def, smul_eq_mul]
  rw [show a * (Real.binEntropy x / Real.log 2) + b * (Real.binEntropy y / Real.log 2) =
      (a * Real.binEntropy x + b * Real.binEntropy y) / Real.log 2 by ring]
  exact div_lt_div_of_pos_right (hsc.2 hx hy hxy ha hb hab) (Real.log_pos one_lt_two)

/-- Asymmetric binary Z-channel kernel with crossover probability `1 / 2` on `true`: sends `false`
deterministically to `false` and `true` uniformly to `{false, true}`. -/
noncomputable def zChannelHalfKernel : Kernel Bool Bool where
  toFun x :=
    if x then
      ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true
    else
      Measure.dirac false
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `zChannelHalfKernel`. -/
theorem zChannelHalfKernel_def (x : Bool) :
    zChannelHalfKernel x =
      if x then
        ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true
      else
        Measure.dirac false := by
  rfl

/-- Pointwise evaluation of `zChannelHalfKernel`. -/
@[simp]
theorem zChannelHalfKernel_apply (x : Bool) :
    zChannelHalfKernel x =
      if x then
        ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true
      else
        Measure.dirac false := by
  rfl

private lemma zChannelHalfKernel_singleton (x y : Bool) :
    zChannelHalfKernel x {y} =
      match x, y with
      | false, false => ENNReal.ofReal 1
      | false, true => 0
      | true, false => ENNReal.ofReal (1 / 2)
      | true, true => ENNReal.ofReal (1 / 2) := by
  cases x <;> cases y <;> simp [zChannelHalfKernel_apply]

/-- `zChannelHalfKernel` is a Markov kernel. -/
instance instIsMarkovKernelZChannelHalfKernel : IsMarkovKernel zChannelHalfKernel where
  isProbabilityMeasure x :=
    { measure_univ := by
        cases x
        · simp [zChannelHalfKernel_apply]
        · rw [zChannelHalfKernel_apply]
          simp only [↓reduceIte, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
            ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          norm_num }

private lemma channelMarginalMeasure_zChannelHalfKernel_singleton (y : Bool) :
    channelMarginalMeasure (uniformBitPMF 1) zChannelHalfKernel (fun u ↦ u 0) {y} =
      if y then ENNReal.ofReal (1 / 4) else ENNReal.ofReal (3 / 4) := by
  have hhalf : (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal]; norm_num
  rw [channelMarginalMeasure_apply, sum_fin_one_bool]
  simp only [uniformBitPMF_apply, pow_one, hhalf]
  cases y
  · rw [zChannelHalfKernel_singleton false false, zChannelHalfKernel_singleton true false,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    norm_num
  · rw [zChannelHalfKernel_singleton false true, zChannelHalfKernel_singleton true true,
      mul_zero, zero_add, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [↓reduceIte]
    norm_num

private lemma coe_posteriorBitProb_zChannelHalfKernel (y : Bool) :
    (posteriorBitProb (uniformBitPMF 1) zChannelHalfKernel (fun u ↦ u 0) 0 y : ℝ) =
      if y then 1 else 1 / 3 := by
  have hne : channelMarginalMeasure (uniformBitPMF 1) zChannelHalfKernel (fun u ↦ u 0) {y} ≠ 0 := by
    rw [channelMarginalMeasure_zChannelHalfKernel_singleton y]
    cases y <;> simp
  rw [coe_posteriorBitProb_uniformBitPMF_eq_div_of_singleton zChannelHalfKernel (fun u ↦ u 0) 0 hne,
    filter_fin_one_true, Finset.sum_singleton, sum_fin_one_bool]
  cases y
  · rw [zChannelHalfKernel_singleton true false, zChannelHalfKernel_singleton false false,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  · rw [zChannelHalfKernel_singleton true true, zChannelHalfKernel_singleton false true,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.toReal_zero]
    norm_num

/-- **Strict interior two-sided bound witness**: on `zChannelHalfKernel`, the coordinate encoder
`fun u ↦ u i` achieves `mapBitErrorRate = 1 / 4` and strict inequalities on both sides:
`2 * mapBitErrorRate < bitCondEntropy < binEntropy2 mapBitErrorRate`. -/
theorem strict_two_sided_bound_zChannelHalfKernel {k : ℕ} (i : Fin k) :
    mapBitErrorRate (uniformBitPMF k) zChannelHalfKernel (fun u ↦ u i) i = 1 / 4 ∧
      2 * mapBitErrorRate (uniformBitPMF k) zChannelHalfKernel (fun u ↦ u i) i <
        bitCondEntropy (uniformBitPMF k) zChannelHalfKernel (fun u ↦ u i) i ∧
      bitCondEntropy (uniformBitPMF k) zChannelHalfKernel (fun u ↦ u i) i <
        binEntropy2 (mapBitErrorRate (uniformBitPMF k) zChannelHalfKernel (fun u ↦ u i) i) := by
  have hber : mapBitErrorRate (uniformBitPMF k) zChannelHalfKernel (fun u ↦ u i) i = 1 / 4 := by
    refine (mapBitErrorRate_coord_eq zChannelHalfKernel id i).trans ?_
    rw [mapAvgBitErrorRate_eq_sum_integral_min, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
      integral_fintype (integrable_min_posteriorBitProb (uniformBitPMF 1) zChannelHalfKernel
        (fun u ↦ id (u 0)) 0),
      Fintype.sum_bool]
    simp only [id_eq, Measure.real_def, channelMarginalMeasure_zChannelHalfKernel_singleton,
      coe_posteriorBitProb_zChannelHalfKernel, ↓reduceIte, Bool.false_eq_true, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  have hce : bitCondEntropy (uniformBitPMF k) zChannelHalfKernel (fun u ↦ u i) i =
      (3 / 4 : ℝ) * binEntropy2 (1 / 3) := by
    refine (bitCondEntropy_coord_eq zChannelHalfKernel id i).trans ?_
    rw [avgCondEntropy_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, bitCondEntropy_def,
      integral_fintype (integrable_binEntropy2_posteriorBitProb (uniformBitPMF 1)
        zChannelHalfKernel (fun u ↦ id (u 0)) 0),
      Fintype.sum_bool]
    simp only [id_eq, Measure.real_def, channelMarginalMeasure_zChannelHalfKernel_singleton,
      coe_posteriorBitProb_zChannelHalfKernel, ↓reduceIte, Bool.false_eq_true, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4), binEntropy2_one]
    ring
  have hlow_third : (2 / 3 : ℝ) < binEntropy2 (1 / 3) := by
    have hsc := strictConcaveOn_binEntropy2.2
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)
    simp only [smul_eq_mul, binEntropy2_zero, binEntropy2_half] at hsc
    norm_num at hsc ⊢
    exact hsc
  have hup_quarter : (3 / 4 : ℝ) * binEntropy2 (1 / 3) < binEntropy2 (1 / 4) := by
    have hsc := strictConcaveOn_binEntropy2.2
      (⟨by norm_num, by norm_num⟩ : (1 / 3 : ℝ) ∈ Set.Icc 0 1)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num)
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    simp only [smul_eq_mul, binEntropy2_zero, mul_zero, add_zero] at hsc
    rwa [show (3 / 4 : ℝ) * (1 / 3) = 1 / 4 by norm_num] at hsc
  refine ⟨hber, ?_, ?_⟩
  · rw [hber, hce]; linarith
  · rw [hber, hce]; exact hup_quarter

/-- Concrete two-bit (`k = 2`) non-vacuity specialization exhibiting strict interior inequalities in
both per-bit and block-averaged BER–BCE bounds. -/
theorem strict_two_sided_bound_two_bit_example :
    2 * mapAvgBitErrorRate (uniformBitPMF 2) zChannelHalfKernel (fun u ↦ u 0) <
      avgCondEntropy (uniformBitPMF 2) zChannelHalfKernel (fun u ↦ u 0) ∧
    avgCondEntropy (uniformBitPMF 2) zChannelHalfKernel (fun u ↦ u 0) <
      (2 : ℝ)⁻¹ * ∑ i : Fin 2,
        binEntropy2 (mapBitErrorRate (uniformBitPMF 2) zChannelHalfKernel (fun u ↦ u 0) i) := by
  have h0 := strict_two_sided_bound_zChannelHalfKernel (k := 2) 0
  have h1 := two_sided_bound_bitCondEntropy_uniform (k := 2) zChannelHalfKernel (fun u ↦ u 0) 1
  have hber_sum : mapAvgBitErrorRate (uniformBitPMF 2) zChannelHalfKernel (fun u ↦ u 0) =
      (2 : ℝ)⁻¹ * (mapBitErrorRate (uniformBitPMF 2) zChannelHalfKernel (fun u ↦ u 0) 0 +
        mapBitErrorRate (uniformBitPMF 2) zChannelHalfKernel (fun u ↦ u 0) 1) := by
    rw [mapAvgBitErrorRate_def, avgBitErrorRate_def, Fin.sum_univ_two, Nat.cast_ofNat,
      ← mapBitErrorRate_def, ← mapBitErrorRate_def]
  have hce_sum : avgCondEntropy (uniformBitPMF 2) zChannelHalfKernel (fun u ↦ u 0) =
      (2 : ℝ)⁻¹ * (bitCondEntropy (uniformBitPMF 2) zChannelHalfKernel (fun u ↦ u 0) 0 +
        bitCondEntropy (uniformBitPMF 2) zChannelHalfKernel (fun u ↦ u 0) 1) := by
    rw [avgCondEntropy_def, Fin.sum_univ_two, Nat.cast_ofNat]
  rw [hber_sum, hce_sum, Fin.sum_univ_two]
  exact ⟨by linarith [h0.2.1, h1.1], by linarith [h0.2.2, h1.2]⟩

end TightnessAndInterior

end Papers.arxiv_2305_04347
