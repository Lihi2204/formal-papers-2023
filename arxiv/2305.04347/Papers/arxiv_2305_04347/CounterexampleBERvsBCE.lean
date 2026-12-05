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

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Counterexample Separating BER/BLER Minimizers from Cross-Entropy Minimizers

Formalization of Appendix F of N. Devroye, A. Mulgund, R. Shekhar, Gy. Turán, M. Žefran, and
Y. Zhou, *Interpreting Training Aspects of Deep-Learned Error-Correcting Codes*
(`arXiv:2305.04347v1`), establishing that encoder and joint encoder-decoder global minimizers of
expected binary cross-entropy need not minimize bit error rate or block error rate.

## Main declarations

* `Papers.arxiv_2305_04347.blockErrorRate`, `Papers.arxiv_2305_04347.mapBlockErrorRate`,
  `Papers.arxiv_2305_04347.blockErrorRate_one_eq_avgBitErrorRate`,
  `Papers.arxiv_2305_04347.mapBlockErrorRate_one_eq_mapAvgBitErrorRate`: block error rate and
  its coincidence with average bit error rate at block length `k = 1`.
* `Papers.arxiv_2305_04347.encPair`, `Papers.arxiv_2305_04347.matrixChannelKernel`,
  `Papers.arxiv_2305_04347.isMarkovKernel_matrixChannelKernel`,
  `Papers.arxiv_2305_04347.mapAvgBitErrorRate_matrixChannelKernel`,
  `Papers.arxiv_2305_04347.avgCondEntropy_matrixChannelKernel`,
  `Papers.arxiv_2305_04347.avgCondEntropy_matrixChannelKernel_eq_sum_log`: one-bit encoder
  parameterization, 4-symbol discrete Markov channel kernel, and closed-form Bayes identities.
* `Papers.arxiv_2305_04347.printedCounterexampleMatrix`,
  `Papers.arxiv_2305_04347.sum_col_three_printedCounterexampleMatrix`,
  `Papers.arxiv_2305_04347.not_exists_markovKernel_printedCounterexampleMatrix`: verbatim printed
  4-by-4 transition matrix whose fourth column sums to `999 / 1000` and Markov-kernel disproof.
* `Papers.arxiv_2305_04347.repairedCounterexampleMatrix`,
  `Papers.arxiv_2305_04347.repairedCounterexampleKernel`,
  `Papers.arxiv_2305_04347.mapAvgBitErrorRate_repaired_min_iff`,
  `Papers.arxiv_2305_04347.avgCondEntropy_repaired_min_iff`,
  `Papers.arxiv_2305_04347.avgCrossEntropy_repaired_min_iff`,
  `Papers.arxiv_2305_04347.exists_channel_bce_minimizers_disjoint_ber_minimizers`,
  `Papers.arxiv_2305_04347.repairedCounterexample_joint_bce_min_not_ber_min`: repaired
  column-stochastic matrix (`p_{2,4} = 0.344`), exact rational BER table, 3-decimal conditional
  entropy bounds, 16-encoder minimizer classification, and disjointness of BCE and BER/BLER
  global minimizers.

## Source correspondence

From `ISIT2023-arxiv.tex` (`arXiv:2305.04347v1`, Appendix F,
`\label{ce_min:counterexample}`, lines 1438–1523):
* Line 1447 (`k = 1`, `BER = BLER`): `blockErrorRate_one_eq_avgBitErrorRate`,
  `mapBlockErrorRate_one_eq_mapAvgBitErrorRate`.
* Equations `\label{eq:cx_ber}`–`\label{eq:cx_ce}` and lines 1479–1491:
  `mapAvgBitErrorRate_one_eq_integral_min`, `avgCrossEntropy_one_softMAPDecoder`,
  `mapAvgBitErrorRate_matrixChannelKernel`, `avgCondEntropy_matrixChannelKernel`,
  `avgCondEntropy_matrixChannelKernel_eq_sum_log`.
* Lines 1503–1522 and Proposition 4 (`\label{thm:ce_min_counterexample}`):
  `mapAvgBitErrorRate_repaired_encPair_zero_one` through
  `mapAvgBitErrorRate_repaired_encPair_two_three`,
  `avgCondEntropy_repaired_encPair_zero_one_bounds` through
  `avgCondEntropy_repaired_encPair_zero_two`, `mapAvgBitErrorRate_repaired_min_iff`,
  `avgCondEntropy_repaired_min_iff`, `avgCrossEntropy_repaired_min_iff`,
  `exists_channel_bce_minimizers_disjoint_ber_minimizers`,
  `repairedCounterexample_joint_bce_min_not_ber_min`.
-/

public section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2305_04347

/-! ### Block error rate, one-bit channel setup, and closed-form matrix identities -/

section OneBitMatrixChannel

/-- Expected hard-thresholded block error rate `P[(1_{gᵢ(Y) > 1/2})ᵢ ≠ U]` of soft decoder `g`
for message prior `pU`, encoder `f`, and channel kernel `κ`. -/
noncomputable def blockErrorRate {k : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) : ℝ :=
  ∑ u : Fin k → Bool, (pU u : ℝ) *
    ∫ y, (if (fun i ↦ decide ((g y i : ℝ) > 1 / 2)) = u then (0 : ℝ) else 1) ∂(κ (f u))

theorem blockErrorRate_def {k : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin k → Bool) → 𝒳) (g : 𝒴 → Fin k → unitInterval) :
    blockErrorRate pU κ f g = ∑ u : Fin k → Bool, (pU u : ℝ) *
      ∫ y, (if (fun i ↦ decide ((g y i : ℝ) > 1 / 2)) = u then (0 : ℝ) else 1) ∂(κ (f u)) := by
  rfl

/-- Block error rate of the canonical soft-MAP decoder `softMAPDecoder pU κ f`. -/
noncomputable def mapBlockErrorRate {k : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴) (f : (Fin k → Bool) → 𝒳) : ℝ :=
  blockErrorRate pU κ f (softMAPDecoder pU κ f)

theorem mapBlockErrorRate_def {k : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (pU : (Fin k → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴) (f : (Fin k → Bool) → 𝒳) :
    mapBlockErrorRate pU κ f = blockErrorRate pU κ f (softMAPDecoder pU κ f) := by rfl

/-- For one-bit messages (`k = 1`), block error rate equals average bit error rate. -/
theorem blockErrorRate_one_eq_avgBitErrorRate {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (pU : (Fin 1 → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴)
    (f : (Fin 1 → Bool) → 𝒳) (g : 𝒴 → Fin 1 → unitInterval) :
    blockErrorRate pU κ f g = avgBitErrorRate pU κ f g := by
  rw [blockErrorRate_def, avgBitErrorRate_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
    bitErrorRate_def]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg ((pU u : ℝ) * ·) (integral_congr_ae ?_)
  refine Filter.Eventually.of_forall fun y ↦ ?_
  have hiff : ((fun i : Fin 1 ↦ decide ((g y i : ℝ) > 1 / 2)) = u) ↔
      decide ((g y 0 : ℝ) > 1 / 2) = u 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩
  simp only [hiff]

/-- For one-bit messages (`k = 1`), soft-MAP block error rate equals soft-MAP bit error rate. -/
theorem mapBlockErrorRate_one_eq_mapAvgBitErrorRate {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (pU : (Fin 1 → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴) (f : (Fin 1 → Bool) → 𝒳) :
    mapBlockErrorRate pU κ f = mapAvgBitErrorRate pU κ f := by
  rw [mapBlockErrorRate_def, mapAvgBitErrorRate_def, blockErrorRate_one_eq_avgBitErrorRate]

/-- One-bit encoder sending `(fun _ ↦ false)` to `a` and `(fun _ ↦ true)` to `b`. -/
def encPair {𝒳 : Type*} (a b : 𝒳) : (Fin 1 → Bool) → 𝒳 := fun u ↦ if u 0 then b else a

theorem encPair_def {𝒳 : Type*} (a b : 𝒳) : encPair a b = fun u ↦ if u 0 then b else a := by rfl

@[simp] theorem encPair_false {𝒳 : Type*} (a b : 𝒳) : encPair a b (fun _ ↦ false) = a := by rfl
@[simp] theorem encPair_true {𝒳 : Type*} (a b : 𝒳) : encPair a b (fun _ ↦ true) = b := by rfl

/-- Every one-bit encoder `f : (Fin 1 → Bool) → 𝒳` equals `encPair (f false) (f true)`. -/
theorem eq_encPair {𝒳 : Type*} (f : (Fin 1 → Bool) → 𝒳) :
    f = encPair (f (fun _ ↦ false)) (f (fun _ ↦ true)) := by
  funext u; dsimp only [encPair]
  cases hb : u 0
  · rw [show u = fun _ ↦ false from funext fun i ↦ by rw [Fin.eq_zero i, hb]]; rfl
  · rw [show u = fun _ ↦ true from funext fun i ↦ by rw [Fin.eq_zero i, hb]]; rfl

private lemma sum_fin_one_bool {M : Type*} [AddCommMonoid M] (φ : (Fin 1 → Bool) → M) :
    (∑ u : Fin 1 → Bool, φ u) = φ (fun _ ↦ false) + φ (fun _ ↦ true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    ⟨fun b _ ↦ b, fun u ↦ u 0, fun _ ↦ rfl, fun u ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
  rw [← Equiv.sum_comp e φ, Fintype.sum_bool, add_comm]; rfl

private lemma filter_fin_one_true :
    Finset.univ.filter (fun u : Fin 1 → Bool ↦ u 0 = true) = {fun _ ↦ true} := by
  ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h], fun h ↦ congrFun h 0⟩

private lemma bitCrossEntropy_eq_add_condEntropy {k : ℕ} {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (pU : (Fin k → Bool) → ℝ≥0)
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

/-- For `k = 1`, cross-entropy of `softMAPDecoder` equals `ENNReal.ofReal` of `avgCondEntropy`. -/
theorem avgCrossEntropy_one_softMAPDecoder {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (pU : (Fin 1 → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin 1 → Bool) → 𝒳) :
    avgCrossEntropy pU κ f (softMAPDecoder pU κ f) = ENNReal.ofReal (avgCondEntropy pU κ f) := by
  rw [avgCrossEntropy_def, avgCondEntropy_def, Fin.sum_univ_one, Fin.sum_univ_one, Nat.cast_one,
    Nat.cast_one, inv_one, inv_one, one_mul, one_mul,
    bitCrossEntropy_eq_add_condEntropy pU κ f (measurable_softMAPDecoder pU κ f) 0]
  simp only [softMAPDecoder_apply, binaryKL2_self, lintegral_zero, zero_add]

private lemma ofReal_avgCondEntropy_one_le_avgCrossEntropy {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (pU : (Fin 1 → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin 1 → Bool) → 𝒳)
    {g : 𝒴 → Fin 1 → unitInterval} (hg : Measurable g) :
    ENNReal.ofReal (avgCondEntropy pU κ f) ≤ avgCrossEntropy pU κ f g := by
  rw [avgCrossEntropy_def, avgCondEntropy_def, Fin.sum_univ_one, Fin.sum_univ_one, Nat.cast_one,
    Nat.cast_one, inv_one, inv_one, one_mul, one_mul, bitCrossEntropy_eq_add_condEntropy pU κ f hg]
  exact le_add_self

private lemma measurable_threshold_loss {𝒴 : Type*} [MeasurableSpace 𝒴] {q : 𝒴 → ℝ}
    (hq : Measurable q) (b : Bool) :
    Measurable fun y ↦ if decide (q y > 1 / 2) = b then (0 : ℝ) else 1 := by
  cases b
  · simp only [decide_eq_false_iff_not, gt_iff_lt, not_lt]
    exact Measurable.ite (measurableSet_le hq measurable_const) measurable_const measurable_const
  · simp only [decide_eq_true_eq, gt_iff_lt]
    exact Measurable.ite (measurableSet_lt measurable_const hq) measurable_const measurable_const

private lemma integrable_min_posteriorBitProb {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (pU : (Fin 1 → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin 1 → Bool) → 𝒳) :
    Integrable
      (fun y ↦ min (posteriorBitProb pU κ f 0 y : ℝ) (1 - (posteriorBitProb pU κ f 0 y : ℝ)))
      (channelMarginalMeasure pU κ f) := by
  have hq : Measurable fun y ↦ (posteriorBitProb pU κ f 0 y : ℝ) :=
    continuous_subtype_val.measurable.comp (measurable_posteriorBitProb pU κ f 0)
  refine Integrable.of_bound (hq.min (measurable_const.sub hq)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦ ?_)
  set q := posteriorBitProb pU κ f 0 y
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min q.2.1 (sub_nonneg.mpr q.2.2))]
  exact (min_le_left _ _).trans q.2.2

/-- For `k = 1`, soft-MAP bit error rate equals the marginal expectation of
`min(p(Y), 1 - p(Y))`. -/
theorem mapAvgBitErrorRate_one_eq_integral_min {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (pU : (Fin 1 → Bool) → ℝ≥0) (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin 1 → Bool) → 𝒳) :
    mapAvgBitErrorRate pU κ f =
      ∫ y, min (posteriorBitProb pU κ f 0 y : ℝ) (1 - (posteriorBitProb pU κ f 0 y : ℝ))
        ∂(channelMarginalMeasure pU κ f) := by
  rw [mapAvgBitErrorRate_def, avgBitErrorRate_def, Fin.sum_univ_one, Nat.cast_one, inv_one,
    one_mul, bitErrorRate_def]
  have hq : Measurable fun y ↦ (posteriorBitProb pU κ f 0 y : ℝ) :=
    continuous_subtype_val.measurable.comp (measurable_posteriorBitProb pU κ f 0)
  let ψ : Bool → 𝒴 → ℝ := fun b y ↦
    if decide ((posteriorBitProb pU κ f 0 y : ℝ) > 1 / 2) = b then 0 else 1
  have hdis := integral_posteriorBitProb_disintegration pU κ f 0 ψ
    (measurable_threshold_loss hq) 1 (fun b y ↦ by dsimp [ψ]; split_ifs <;> norm_num)
  refine (Finset.sum_congr rfl fun u _ ↦ by simp only [softMAPDecoder_apply]; rfl).trans
    (hdis.trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)))
  dsimp only [ψ]
  set q : ℝ := (posteriorBitProb pU κ f 0 y : ℝ)
  by_cases hgt : q > 1 / 2
  · simp only [decide_eq_true hgt, ↓reduceIte, Bool.true_eq_false, mul_zero, mul_one, zero_add]
    exact (min_eq_right (by linarith)).symm
  · simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero]
    exact (min_eq_left (by linarith)).symm

private lemma mapAvgBitErrorRate_one_le_avgBitErrorRate {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (pU : (Fin 1 → Bool) → ℝ≥0)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (f : (Fin 1 → Bool) → 𝒳)
    {g : 𝒴 → Fin 1 → unitInterval} (hg : Measurable g) :
    mapAvgBitErrorRate pU κ f ≤ avgBitErrorRate pU κ f g := by
  rw [mapAvgBitErrorRate_one_eq_integral_min, avgBitErrorRate_def, Fin.sum_univ_one, Nat.cast_one,
    inv_one, one_mul, bitErrorRate_def]
  have hg0 : Measurable fun y ↦ (g y 0 : ℝ) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply 0).comp hg)
  have hq : Measurable fun y ↦ (posteriorBitProb pU κ f 0 y : ℝ) :=
    continuous_subtype_val.measurable.comp (measurable_posteriorBitProb pU κ f 0)
  let ψ : Bool → 𝒴 → ℝ := fun b y ↦ if decide ((g y 0 : ℝ) > 1 / 2) = b then 0 else 1
  have hψ := measurable_threshold_loss hg0
  rw [integral_posteriorBitProb_disintegration pU κ f 0 ψ hψ 1
    (fun b y ↦ by dsimp [ψ]; split_ifs <;> norm_num)]
  refine integral_mono (integrable_min_posteriorBitProb pU κ f)
    (Integrable.of_bound ((hq.mul (hψ true)).add
        ((measurable_const.sub hq).mul (hψ false))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ by
        set q := posteriorBitProb pU κ f 0 y; dsimp only [ψ]
        cases decide ((g y 0 : ℝ) > 1 / 2)
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero]
          rw [Real.norm_eq_abs, abs_of_nonneg q.2.1]; exact q.2.2
        · simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, mul_one, zero_add]
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr q.2.2)]; linarith [q.2.1]))
    fun y ↦ by
      dsimp only [ψ]
      cases decide ((g y 0 : ℝ) > 1 / 2)
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero]
        exact min_le_left _ _
      · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, mul_one, zero_add]
        exact min_le_right _ _

/-- Discrete 4-symbol channel kernel sending `j : Fin 4` to
`∑ i : Fin 4, ENNReal.ofReal (P i j) • Measure.dirac i`, where `P i j` represents
`P(Y = i ∣ X = j)`. -/
noncomputable def matrixChannelKernel (P : Fin 4 → Fin 4 → ℝ) : Kernel (Fin 4) (Fin 4) where
  toFun j := ∑ i : Fin 4, ENNReal.ofReal (P i j) • Measure.dirac i
  measurable' := Measurable.of_discrete

theorem matrixChannelKernel_apply (P : Fin 4 → Fin 4 → ℝ) (j : Fin 4) :
    matrixChannelKernel P j = ∑ i : Fin 4, ENNReal.ofReal (P i j) • Measure.dirac i := by rfl

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (t : Set α) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Singleton transition mass `(matrixChannelKernel P j) {i}` equals `ENNReal.ofReal (P i j)`. -/
@[simp]
theorem matrixChannelKernel_singleton (P : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    matrixChannelKernel P j {i} = ENNReal.ofReal (P i j) := by
  rw [matrixChannelKernel_apply, finset_sum_measure_apply, Finset.sum_eq_single i]
  · rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton i), smul_eq_mul, mul_one]
  · intro k _ hki
    rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton i),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hki), smul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Every nonnegative column-stochastic 4-by-4 transition matrix defines a Markov kernel. -/
theorem isMarkovKernel_matrixChannelKernel {P : Fin 4 → Fin 4 → ℝ}
    (hnonneg : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i : Fin 4, P i j = 1) :
    IsMarkovKernel (matrixChannelKernel P) where
  isProbabilityMeasure j :=
    { measure_univ := by
        rw [matrixChannelKernel_apply, finset_sum_measure_apply]
        simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
          ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnonneg i j, hcol j, ENNReal.ofReal_one] }

private lemma channelMarginalMeasure_matrixChannelKernel_singleton {P : Fin 4 → Fin 4 → ℝ}
    (hnonneg : ∀ i j, 0 ≤ P i j) (a b i : Fin 4) :
    channelMarginalMeasure (uniformBitPMF 1) (matrixChannelKernel P) (encPair a b) {i} =
      ENNReal.ofReal ((1 / 2 : ℝ) * (P i a + P i b)) := by
  rw [channelMarginalMeasure_apply, sum_fin_one_bool]
  simp only [uniformBitPMF_apply, pow_one, encPair_false, encPair_true,
    matrixChannelKernel_singleton]
  have hhalf : (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal]; norm_num
  rw [hhalf, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hnonneg i a))
      (mul_nonneg (by positivity) (hnonneg i b)), ← mul_add]

private lemma coe_posteriorBitProb_matrixChannelKernel {P : Fin 4 → Fin 4 → ℝ}
    (hnonneg : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i : Fin 4, P i j = 1)
    {a b i : Fin 4} (hpos : 0 < P i a + P i b) :
    (posteriorBitProb (uniformBitPMF 1) (matrixChannelKernel P) (encPair a b) 0 i : ℝ) =
      P i b / (P i a + P i b) := by
  have : IsMarkovKernel (matrixChannelKernel P) := isMarkovKernel_matrixChannelKernel hnonneg hcol
  have hne : channelMarginalMeasure (uniformBitPMF 1) (matrixChannelKernel P) (encPair a b) {i} ≠
      0 := by
    rw [channelMarginalMeasure_matrixChannelKernel_singleton hnonneg]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [coe_posteriorBitProb_uniformBitPMF_eq_div_of_singleton (matrixChannelKernel P)
    (encPair a b) 0 hne, filter_fin_one_true, Finset.sum_singleton, sum_fin_one_bool]
  simp only [encPair_true, encPair_false, matrixChannelKernel_singleton,
    ENNReal.toReal_ofReal (hnonneg i b), ENNReal.toReal_ofReal (hnonneg i a)]

/-- Closed-form MAP bit error rate identity `B(f) = (1 / 2) * ∑ i, min (P i a) (P i b)`. -/
theorem mapAvgBitErrorRate_matrixChannelKernel {P : Fin 4 → Fin 4 → ℝ}
    (hnonneg : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i : Fin 4, P i j = 1) (a b : Fin 4) :
    mapAvgBitErrorRate (uniformBitPMF 1) (matrixChannelKernel P) (encPair a b) =
      (1 / 2 : ℝ) * ∑ i : Fin 4, min (P i a) (P i b) := by
  have : IsMarkovKernel (matrixChannelKernel P) := isMarkovKernel_matrixChannelKernel hnonneg hcol
  rw [mapAvgBitErrorRate_one_eq_integral_min,
    integral_fintype (integrable_min_posteriorBitProb _ _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.real_def, channelMarginalMeasure_matrixChannelKernel_singleton hnonneg,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (add_nonneg (hnonneg i a) (hnonneg i b))),
    smul_eq_mul]
  rcases (add_nonneg (hnonneg i a) (hnonneg i b)).eq_or_lt with hzero | hpos
  · have ha0 : P i a = 0 := le_antisymm (by linarith [hnonneg i b]) (hnonneg i a)
    have hb0 : P i b = 0 := le_antisymm (by linarith [hnonneg i a]) (hnonneg i b)
    simp [ha0, hb0]
  · rw [coe_posteriorBitProb_matrixChannelKernel hnonneg hcol hpos,
      show 1 - P i b / (P i a + P i b) = P i a / (P i a + P i b) by field_simp; ring]
    rcases le_total (P i b) (P i a) with hle | hle
    · rw [min_eq_left (div_le_div_of_nonneg_right hle hpos.le), min_eq_right hle]; field_simp
    · rw [min_eq_right (div_le_div_of_nonneg_right hle hpos.le), min_eq_left hle]; field_simp

/-- Closed-form conditional bit entropy identity in terms of `binEntropy2`. -/
theorem avgCondEntropy_matrixChannelKernel {P : Fin 4 → Fin 4 → ℝ}
    (hnonneg : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i : Fin 4, P i j = 1) (a b : Fin 4) :
    avgCondEntropy (uniformBitPMF 1) (matrixChannelKernel P) (encPair a b) =
      (1 / 2 : ℝ) * ∑ i : Fin 4, (P i a + P i b) * binEntropy2 (P i b / (P i a + P i b)) := by
  have : IsMarkovKernel (matrixChannelKernel P) := isMarkovKernel_matrixChannelKernel hnonneg hcol
  rw [avgCondEntropy_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, bitCondEntropy_def,
    integral_fintype (integrable_binEntropy2_posteriorBitProb _ _ _ 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.real_def, channelMarginalMeasure_matrixChannelKernel_singleton hnonneg,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (add_nonneg (hnonneg i a) (hnonneg i b))),
    smul_eq_mul, mul_assoc]
  rcases (add_nonneg (hnonneg i a) (hnonneg i b)).eq_or_lt with hzero | hpos
  · rw [← hzero]; ring
  · rw [coe_posteriorBitProb_matrixChannelKernel hnonneg hcol hpos]

/-- Expanded logarithm form of conditional bit entropy over a column-stochastic 4-by-4 matrix. -/
theorem avgCondEntropy_matrixChannelKernel_eq_sum_log {P : Fin 4 → Fin 4 → ℝ}
    (hnonneg : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i : Fin 4, P i j = 1) (a b : Fin 4) :
    avgCondEntropy (uniformBitPMF 1) (matrixChannelKernel P) (encPair a b) =
      -(1 / (2 * Real.log 2)) * ∑ i : Fin 4,
        (P i b * Real.log (P i b) + P i a * Real.log (P i a) -
          (P i b + P i a) * Real.log (P i b + P i a)) := by
  rw [avgCondEntropy_matrixChannelKernel hnonneg hcol a b,
    show -(1 / (2 * Real.log 2)) = (1 / 2 : ℝ) * (-1 / Real.log 2) by ring, mul_assoc,
    Finset.mul_sum Finset.univ _ (-1 / Real.log 2)]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rcases (hnonneg i a).eq_or_lt with ha0 | ha_pos
  · rw [← ha0]
    by_cases hb0 : P i b = 0 <;> simp [hb0]
  · rcases (hnonneg i b).eq_or_lt with hb0 | hb_pos
    · rw [← hb0]; simp
    · have hsum_pos : 0 < P i a + P i b := add_pos ha_pos hb_pos
      rw [binEntropy2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        show 1 - P i b / (P i a + P i b) = P i a / (P i a + P i b) by field_simp; ring]
      dsimp only [Real.negMulLog]
      rw [Real.log_div hb_pos.ne' hsum_pos.ne', Real.log_div ha_pos.ne' hsum_pos.ne',
        add_comm (P i b) (P i a)]
      field_simp; ring

/-- Any constant encoder `encPair a a` has soft-MAP bit error rate `1 / 2`. -/
theorem mapAvgBitErrorRate_matrixChannelKernel_self {P : Fin 4 → Fin 4 → ℝ}
    (hnonneg : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i : Fin 4, P i j = 1) (a : Fin 4) :
    mapAvgBitErrorRate (uniformBitPMF 1) (matrixChannelKernel P) (encPair a a) = 1 / 2 := by
  rw [mapAvgBitErrorRate_matrixChannelKernel hnonneg hcol]; simp [hcol a]

/-- Any constant encoder `encPair a a` has conditional bit entropy `1`. -/
theorem avgCondEntropy_matrixChannelKernel_self {P : Fin 4 → Fin 4 → ℝ}
    (hnonneg : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i : Fin 4, P i j = 1) (a : Fin 4) :
    avgCondEntropy (uniformBitPMF 1) (matrixChannelKernel P) (encPair a a) = 1 := by
  rw [avgCondEntropy_matrixChannelKernel hnonneg hcol]
  have hterm : ∀ i : Fin 4, (P i a + P i a) * binEntropy2 (P i a / (P i a + P i a)) = 2 * P i a :=
    fun i ↦ by
      rcases eq_or_ne (P i a) 0 with h0 | hne
      · simp [h0]
      · rw [show P i a / (P i a + P i a) = 1 / 2 by field_simp; ring, binEntropy2_half]; ring
  simp_rw [hterm, ← Finset.mul_sum, hcol a]; ring

/-- Swapping `0` and `1` codewords preserves soft-MAP bit error rate. -/
theorem mapAvgBitErrorRate_matrixChannelKernel_swap {P : Fin 4 → Fin 4 → ℝ}
    (hnonneg : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i : Fin 4, P i j = 1) (a b : Fin 4) :
    mapAvgBitErrorRate (uniformBitPMF 1) (matrixChannelKernel P) (encPair b a) =
      mapAvgBitErrorRate (uniformBitPMF 1) (matrixChannelKernel P) (encPair a b) := by
  simp only [mapAvgBitErrorRate_matrixChannelKernel hnonneg hcol, min_comm]

/-- Swapping `0` and `1` codewords preserves conditional bit entropy. -/
theorem avgCondEntropy_matrixChannelKernel_swap {P : Fin 4 → Fin 4 → ℝ}
    (hnonneg : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i : Fin 4, P i j = 1) (a b : Fin 4) :
    avgCondEntropy (uniformBitPMF 1) (matrixChannelKernel P) (encPair b a) =
      avgCondEntropy (uniformBitPMF 1) (matrixChannelKernel P) (encPair a b) := by
  rw [avgCondEntropy_matrixChannelKernel hnonneg hcol,
    avgCondEntropy_matrixChannelKernel hnonneg hcol]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rcases eq_or_ne (P i a + P i b) 0 with h0 | hne
  · rw [add_comm (P i b) (P i a), h0, zero_mul, zero_mul]
  · rw [add_comm (P i b) (P i a),
      show P i a / (P i a + P i b) = 1 - P i b / (P i a + P i b) by field_simp; ring,
      binEntropy2_one_sub]

end OneBitMatrixChannel

/-! ### Disproof of Markov-kernel realizability for the verbatim printed matrix -/

section PrintedMatrixDisproof

/-- The verbatim 4-by-4 transition matrix printed in Appendix F (`0`-indexed). -/
noncomputable def printedCounterexampleMatrix (i j : Fin 4) : ℝ :=
  match i.val, j.val with
  | 0, 0 => 24 / 100     | 0, 1 => 15 / 100 | 0, 2 => 24 / 100     | 0, _ => 56 / 1000
  | 1, 0 => 26 / 100     | 1, 1 => 15 / 100 | 1, 2 => 26 / 100     | 1, _ => 343 / 1000
  | 2, 0 => 2605 / 10000 | 2, 1 => 35 / 100 | 2, 2 => 2605 / 10000 | 2, _ => 25 / 100
  | _, 0 => 2395 / 10000 | _, 1 => 35 / 100 | _, 2 => 2395 / 10000 | _, _ => 35 / 100

theorem printedCounterexampleMatrix_def (i j : Fin 4) :
    printedCounterexampleMatrix i j =
      match i.val, j.val with
      | 0, 0 => 24 / 100     | 0, 1 => 15 / 100 | 0, 2 => 24 / 100     | 0, _ => 56 / 1000
      | 1, 0 => 26 / 100     | 1, 1 => 15 / 100 | 1, 2 => 26 / 100     | 1, _ => 343 / 1000
      | 2, 0 => 2605 / 10000 | 2, 1 => 35 / 100 | 2, 2 => 2605 / 10000 | 2, _ => 25 / 100
      | _, 0 => 2395 / 10000 | _, 1 => 35 / 100 | _, 2 => 2395 / 10000 | _, _ => 35 / 100 := by
  rfl

/-- Column `3` (the fourth column) of `printedCounterexampleMatrix` sums to `999 / 1000`. -/
theorem sum_col_three_printedCounterexampleMatrix :
    ∑ i : Fin 4, printedCounterexampleMatrix i 3 = 999 / 1000 := by
  rw [Fin.sum_univ_four]; norm_num [printedCounterexampleMatrix_def]

/-- No Markov kernel `κ : Kernel (Fin 4) (Fin 4)` realizes all sixteen entries of
`printedCounterexampleMatrix` as singleton transition probabilities `(κ j {i}).toReal`. -/
theorem not_exists_markovKernel_printedCounterexampleMatrix :
    ¬ ∃ κ : Kernel (Fin 4) (Fin 4),
      IsMarkovKernel κ ∧ ∀ i j : Fin 4, (κ j {i}).toReal = printedCounterexampleMatrix i j := by
  rintro ⟨κ, hκ, hP⟩
  have : IsProbabilityMeasure (κ 3) := hκ.isProbabilityMeasure 3
  have h1 : ∫ _ : Fin 4, (1 : ℝ) ∂(κ 3) = 1 := by simp
  have hint : Integrable (fun _ : Fin 4 ↦ (1 : ℝ)) (κ 3) :=
    Integrable.of_bound measurable_const.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by norm_num)
  rw [integral_fintype hint] at h1
  simp only [Measure.real_def, smul_eq_mul, mul_one, hP _ 3] at h1
  rw [sum_col_three_printedCounterexampleMatrix] at h1; norm_num at h1

end PrintedMatrixDisproof

/-! ### Repaired stochastic matrix, exact BER/BCE evaluations, and main separation theorems -/

section RepairedCounterexample

private lemma log_two_rational_bounds :
    (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 693148 / 1000000 := by
  have hlo := Real.sum_range_le_log_div (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) 7
  have hhi := Real.log_div_le_sum_range_add (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) 7
  rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at hlo hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlo hhi
  norm_num at hlo hhi; exact ⟨by linarith, by linarith⟩

private lemma binEntropy2_rational_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hs_half : (2 * p - 1) ^ 2 ≤ 1 / 2) :
    let s := (2 * p - 1) ^ 2
    1 - (s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 +
        3 * s ^ 7 / (1 - s)) / (2 * (693147 / 1000000)) ≤ binEntropy2 p ∧
      binEntropy2 p ≤ 1 - (s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 -
        s ^ 7 / (1 - s)) / (2 * (693148 / 1000000)) := by
  let t : ℝ := |2 * p - 1|
  let s : ℝ := (2 * p - 1) ^ 2
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have htsq : t ^ 2 = s := sq_abs (2 * p - 1)
  have hs0 : 0 ≤ s := sq_nonneg _
  have h1s : 0 < 1 - s := by linarith
  let φ : ℝ := (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)
  have hφ_eq : φ = t * Real.log ((1 + t) / (1 - t)) + Real.log (1 - s) := by
    dsimp [φ]
    rw [Real.log_div (by linarith) (by linarith), show 1 - s = (1 + t) * (1 - t) by
      rw [← htsq]; ring, Real.log_mul (by linarith) (by linarith)]
    ring
  have hdiv_lo := mul_le_mul_of_nonneg_left (Real.sum_range_le_log_div ht0 ht1 6)
    (by positivity : 0 ≤ 2 * t)
  have hdiv_hi := mul_le_mul_of_nonneg_left (Real.log_div_le_sum_range_add ht0 ht1 6)
    (by positivity : 0 ≤ 2 * t)
  have hlog_abs := abs_le.mp
    (Real.abs_log_sub_add_sum_range_le (x := s) (by rw [abs_of_nonneg hs0]; linarith) 6)
  rw [abs_of_nonneg hs0] at hlog_abs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hdiv_lo hdiv_hi hlog_abs
  have h2t_log : 2 * t * (1 / 2 * Real.log ((1 + t) / (1 - t))) =
      t * Real.log ((1 + t) / (1 - t)) := by ring
  have hp_lo : 2 * t * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11) =
      2 * s + 2 * s ^ 2 / 3 + 2 * s ^ 3 / 5 + 2 * s ^ 4 / 7 + 2 * s ^ 5 / 9 + 2 * s ^ 6 / 11 := by
    rw [← htsq]; ring
  have hp_hi : 2 * t * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11 +
      t ^ 13 / (1 - t ^ 2)) =
      2 * s + 2 * s ^ 2 / 3 + 2 * s ^ 3 / 5 + 2 * s ^ 4 / 7 + 2 * s ^ 5 / 9 + 2 * s ^ 6 / 11 +
        2 * (s ^ 7 / (1 - s)) := by
    rw [← htsq]; ring
  have h3s7 : 3 * (s ^ 7 / (1 - s)) = 3 * s ^ 7 / (1 - s) := by ring
  have hφ_lo : s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 -
      s ^ 7 / (1 - s) ≤ φ := by
    norm_num at hdiv_lo hlog_abs; linarith [hφ_eq, h2t_log, hp_lo]
  have hφ_hi : φ ≤ s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 +
      3 * s ^ 7 / (1 - s) := by
    norm_num at hdiv_hi hlog_abs; linarith [hφ_eq, h2t_log, hp_hi, h3s7]
  have hbin : binEntropy2 p = 1 - φ / (2 * Real.log 2) := by
    have hhalf : ∀ u : ℝ, 0 ≤ u → u < 1 →
        binEntropy2 ((1 + u) / 2) =
          1 - ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / (2 * Real.log 2) := by
      intro u hu0 hu1
      rw [binEntropy2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        show 1 - (1 + u) / 2 = (1 - u) / 2 by ring]
      dsimp only [Real.negMulLog]
      rw [Real.log_div (by linarith) two_ne_zero, Real.log_div (by linarith) two_ne_zero]
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp; ring
    rcases le_or_gt (1 / 2 : ℝ) p with hp | hp
    · rw [show p = (1 + t) / 2 by dsimp [t]; rw [abs_of_nonneg (by linarith)]; ring]
      exact hhalf t ht0 ht1
    · rw [← binEntropy2_one_sub p,
        show 1 - p = (1 + t) / 2 by dsimp [t]; rw [abs_of_neg (by linarith)]; ring]
      exact hhalf t ht0 ht1
  obtain ⟨hlog_lo, hlog_hi⟩ := log_two_rational_bounds
  have hlo_nonneg : 0 ≤ s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 -
      s ^ 7 / (1 - s) := by
    have hs6 : s ^ 6 ≤ 1 / 64 := by
      have := pow_le_pow_left₀ hs0 hs_half 6; norm_num at this; exact this
    have hrem : s ^ 7 / (1 - s) ≤ s := by
      rw [div_le_iff₀ h1s]; nlinarith
    have hrest : 0 ≤ s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 := by
      positivity
    linarith
  have h2log_pos : 0 < 2 * Real.log 2 := by linarith only [hlog_lo]
  have h1 : φ / (2 * Real.log 2) ≤
      (s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 +
        3 * s ^ 7 / (1 - s)) / (2 * (693147 / 1000000)) :=
    calc φ / (2 * Real.log 2)
      _ ≤ (s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 +
            3 * s ^ 7 / (1 - s)) / (2 * Real.log 2) :=
          div_le_div_of_nonneg_right hφ_hi h2log_pos.le
      _ ≤ (s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 +
            3 * s ^ 7 / (1 - s)) / (2 * (693147 / 1000000)) :=
          div_le_div_of_nonneg_left (hlo_nonneg.trans (hφ_lo.trans hφ_hi)) (by norm_num)
            (by linarith only [hlog_lo])
  have h2 : (s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 -
      s ^ 7 / (1 - s)) / (2 * (693148 / 1000000)) ≤ φ / (2 * Real.log 2) :=
    calc (s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 -
          s ^ 7 / (1 - s)) / (2 * (693148 / 1000000))
      _ ≤ (s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 -
            s ^ 7 / (1 - s)) / (2 * Real.log 2) :=
          div_le_div_of_nonneg_left hlo_nonneg h2log_pos (by linarith only [hlog_hi])
      _ ≤ φ / (2 * Real.log 2) :=
          div_le_div_of_nonneg_right hφ_lo h2log_pos.le
  dsimp only
  rw [hbin]
  exact ⟨sub_le_sub_left h1 1, sub_le_sub_left h2 1⟩

/-- Repaired 4-by-4 transition matrix agreeing with `printedCounterexampleMatrix` everywhere except
at `(1, 3)` (`p_{2,4}`), which is set to `344 / 1000` (`0.344`) so every column sums to `1`. -/
noncomputable def repairedCounterexampleMatrix (i j : Fin 4) : ℝ :=
  if i = 1 ∧ j = 3 then 344 / 1000 else printedCounterexampleMatrix i j

theorem repairedCounterexampleMatrix_def (i j : Fin 4) :
    repairedCounterexampleMatrix i j =
      if i = 1 ∧ j = 3 then 344 / 1000 else printedCounterexampleMatrix i j := by rfl

/-- Every entry of `repairedCounterexampleMatrix` is nonnegative. -/
theorem repairedCounterexampleMatrix_nonneg (i j : Fin 4) :
    0 ≤ repairedCounterexampleMatrix i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]

/-- Every entry of `repairedCounterexampleMatrix` is strictly positive. -/
theorem repairedCounterexampleMatrix_pos (i j : Fin 4) :
    0 < repairedCounterexampleMatrix i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]

/-- Every column of `repairedCounterexampleMatrix` sums to `1`. -/
theorem sum_col_repairedCounterexampleMatrix (j : Fin 4) :
    ∑ i : Fin 4, repairedCounterexampleMatrix i j = 1 := by
  fin_cases j <;> rw [Fin.sum_univ_four] <;>
    norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]

private lemma repairedCounterexampleMatrix_col_two_eq_col_zero (i : Fin 4) :
    repairedCounterexampleMatrix i 2 = repairedCounterexampleMatrix i 0 := by
  fin_cases i <;> norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]

/-- Discrete 4-symbol Markov kernel induced by `repairedCounterexampleMatrix`. -/
noncomputable def repairedCounterexampleKernel : Kernel (Fin 4) (Fin 4) :=
  matrixChannelKernel repairedCounterexampleMatrix

theorem repairedCounterexampleKernel_def :
    repairedCounterexampleKernel = matrixChannelKernel repairedCounterexampleMatrix := by rfl

/-- `repairedCounterexampleKernel` is a genuine Markov kernel on `Fin 4`. -/
instance instIsMarkovKernelRepairedCounterexampleKernel :
    IsMarkovKernel repairedCounterexampleKernel :=
  isMarkovKernel_matrixChannelKernel repairedCounterexampleMatrix_nonneg
    sum_col_repairedCounterexampleMatrix

/-- Exact soft-MAP bit error rate `2 / 5` (`0.4`) for encoder `[1, 2]` (`encPair 0 1`). -/
theorem mapAvgBitErrorRate_repaired_encPair_zero_one :
    mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 1) = 2 / 5 := by
  rw [repairedCounterexampleKernel_def, mapAvgBitErrorRate_matrixChannelKernel
    repairedCounterexampleMatrix_nonneg sum_col_repairedCounterexampleMatrix, Fin.sum_univ_four]
  norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]

/-- Exact soft-MAP bit error rate `1 / 2` (`0.5`) for encoder `[1, 3]` (`encPair 0 2`). -/
theorem mapAvgBitErrorRate_repaired_encPair_zero_two :
    mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 2) = 1 / 2 := by
  rw [repairedCounterexampleKernel_def, mapAvgBitErrorRate_matrixChannelKernel
    repairedCounterexampleMatrix_nonneg sum_col_repairedCounterexampleMatrix, Fin.sum_univ_four]
  norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]

/-- Exact soft-MAP bit error rate `1611 / 4000` (`0.40275`) for encoder `[1, 4]` (`encPair 0 3`). -/
theorem mapAvgBitErrorRate_repaired_encPair_zero_three :
    mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 3) =
      1611 / 4000 := by
  rw [repairedCounterexampleKernel_def, mapAvgBitErrorRate_matrixChannelKernel
    repairedCounterexampleMatrix_nonneg sum_col_repairedCounterexampleMatrix, Fin.sum_univ_four]
  norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]

/-- Exact soft-MAP bit error rate `2 / 5` (`0.4`) for encoder `[2, 3]` (`encPair 1 2`). -/
theorem mapAvgBitErrorRate_repaired_encPair_one_two :
    mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel (encPair 1 2) = 2 / 5 := by
  rw [repairedCounterexampleKernel_def, mapAvgBitErrorRate_matrixChannelKernel
    repairedCounterexampleMatrix_nonneg sum_col_repairedCounterexampleMatrix, Fin.sum_univ_four]
  norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]

/-- Exact soft-MAP bit error rate `403 / 1000` (`0.403`) for encoder `[2, 4]` (`encPair 1 3`). -/
theorem mapAvgBitErrorRate_repaired_encPair_one_three :
    mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel (encPair 1 3) =
      403 / 1000 := by
  rw [repairedCounterexampleKernel_def, mapAvgBitErrorRate_matrixChannelKernel
    repairedCounterexampleMatrix_nonneg sum_col_repairedCounterexampleMatrix, Fin.sum_univ_four]
  norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]

/-- Exact soft-MAP bit error rate `1611 / 4000` (`0.40275`) for encoder `[3, 4]` (`encPair 2 3`). -/
theorem mapAvgBitErrorRate_repaired_encPair_two_three :
    mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel (encPair 2 3) =
      1611 / 4000 := by
  rw [repairedCounterexampleKernel_def, mapAvgBitErrorRate_matrixChannelKernel
    repairedCounterexampleMatrix_nonneg sum_col_repairedCounterexampleMatrix, Fin.sum_univ_four]
  norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]

/-- Encoders `[2, 3]` (`encPair 1 2`) and `[1, 2]` (`encPair 0 1`) have equal conditional bit
entropy. -/
theorem avgCondEntropy_repaired_encPair_one_two_eq_zero_one :
    avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 1 2) =
      avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 1) := by
  rw [repairedCounterexampleKernel_def,
    ← avgCondEntropy_matrixChannelKernel_swap repairedCounterexampleMatrix_nonneg
      sum_col_repairedCounterexampleMatrix 1 2,
    avgCondEntropy_matrixChannelKernel repairedCounterexampleMatrix_nonneg
      sum_col_repairedCounterexampleMatrix 2 1,
    avgCondEntropy_matrixChannelKernel repairedCounterexampleMatrix_nonneg
      sum_col_repairedCounterexampleMatrix 0 1]
  simp_rw [repairedCounterexampleMatrix_col_two_eq_col_zero]

/-- Encoders `[3, 4]` (`encPair 2 3`) and `[1, 4]` (`encPair 0 3`) have equal conditional bit
entropy. -/
theorem avgCondEntropy_repaired_encPair_two_three_eq_zero_three :
    avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 2 3) =
      avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 3) := by
  rw [repairedCounterexampleKernel_def,
    avgCondEntropy_matrixChannelKernel repairedCounterexampleMatrix_nonneg
      sum_col_repairedCounterexampleMatrix 2 3,
    avgCondEntropy_matrixChannelKernel repairedCounterexampleMatrix_nonneg
      sum_col_repairedCounterexampleMatrix 0 3]
  simp_rw [repairedCounterexampleMatrix_col_two_eq_col_zero]

/-- Exact conditional bit entropy `1` (`1.0`) for encoder `[1, 3]` (`encPair 0 2`). -/
theorem avgCondEntropy_repaired_encPair_zero_two :
    avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 2) = 1 := by
  rw [repairedCounterexampleKernel_def,
    avgCondEntropy_matrixChannelKernel repairedCounterexampleMatrix_nonneg
      sum_col_repairedCounterexampleMatrix 0 2]
  simp_rw [repairedCounterexampleMatrix_col_two_eq_col_zero]
  rw [← avgCondEntropy_matrixChannelKernel repairedCounterexampleMatrix_nonneg
    sum_col_repairedCounterexampleMatrix 0 0]
  exact avgCondEntropy_matrixChannelKernel_self repairedCounterexampleMatrix_nonneg
    sum_col_repairedCounterexampleMatrix 0

private noncomputable def repairedEntTermLo (a b i : Fin 4) : ℝ :=
  let p := repairedCounterexampleMatrix i b /
    (repairedCounterexampleMatrix i a + repairedCounterexampleMatrix i b)
  let s := (2 * p - 1) ^ 2
  (repairedCounterexampleMatrix i a + repairedCounterexampleMatrix i b) *
    (1 - (s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 +
      3 * s ^ 7 / (1 - s)) / (2 * (693147 / 1000000)))

private noncomputable def repairedEntTermHi (a b i : Fin 4) : ℝ :=
  let p := repairedCounterexampleMatrix i b /
    (repairedCounterexampleMatrix i a + repairedCounterexampleMatrix i b)
  let s := (2 * p - 1) ^ 2
  (repairedCounterexampleMatrix i a + repairedCounterexampleMatrix i b) *
    (1 - (s + s ^ 2 / 6 + s ^ 3 / 15 + s ^ 4 / 28 + s ^ 5 / 45 + s ^ 6 / 66 -
      s ^ 7 / (1 - s)) / (2 * (693148 / 1000000)))

private lemma avgCondEntropy_repaired_sandwich (a b : Fin 4) :
    (1 / 2 : ℝ) * (∑ i : Fin 4, repairedEntTermLo a b i) ≤
        avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair a b) ∧
      avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair a b) ≤
        (1 / 2 : ℝ) * ∑ i : Fin 4, repairedEntTermHi a b i := by
  rw [repairedCounterexampleKernel_def,
    avgCondEntropy_matrixChannelKernel repairedCounterexampleMatrix_nonneg
      sum_col_repairedCounterexampleMatrix a b]
  have hterm : ∀ i : Fin 4,
      repairedEntTermLo a b i ≤ (repairedCounterexampleMatrix i a +
          repairedCounterexampleMatrix i b) *
        binEntropy2 (repairedCounterexampleMatrix i b /
          (repairedCounterexampleMatrix i a + repairedCounterexampleMatrix i b)) ∧
      (repairedCounterexampleMatrix i a + repairedCounterexampleMatrix i b) *
        binEntropy2 (repairedCounterexampleMatrix i b /
          (repairedCounterexampleMatrix i a + repairedCounterexampleMatrix i b)) ≤
        repairedEntTermHi a b i := fun i ↦ by
    have ha := repairedCounterexampleMatrix_pos i a
    have hb := repairedCounterexampleMatrix_pos i b
    have hs : (2 * (repairedCounterexampleMatrix i b /
        (repairedCounterexampleMatrix i a + repairedCounterexampleMatrix i b)) - 1) ^ 2 ≤
        1 / 2 := by
      fin_cases a <;> fin_cases b <;> fin_cases i <;>
        norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]
    obtain ⟨hlo, hhi⟩ := binEntropy2_rational_bounds (div_pos hb (add_pos ha hb))
      ((div_lt_one (add_pos ha hb)).mpr (by linarith)) hs
    exact ⟨mul_le_mul_of_nonneg_left hlo (add_pos ha hb).le,
      mul_le_mul_of_nonneg_left hhi (add_pos ha hb).le⟩
  exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hterm i).1) (by positivity),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hterm i).2) (by positivity)⟩

/-- Three-decimal conditional bit entropy bounds `0.969 < C([1, 2]) < 0.970` for `encPair 0 1`. -/
theorem avgCondEntropy_repaired_encPair_zero_one_bounds :
    969 / 1000 < avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 1) ∧
      avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 1) < 970 / 1000 := by
  obtain ⟨hlo, hhi⟩ := avgCondEntropy_repaired_sandwich 0 1
  rw [Fin.sum_univ_four] at hlo hhi
  dsimp only [repairedEntTermLo, repairedEntTermHi, repairedCounterexampleMatrix,
    printedCounterexampleMatrix] at hlo hhi
  exact ⟨lt_of_lt_of_le (by norm_num) hlo, lt_of_le_of_lt hhi (by norm_num)⟩

/-- Three-decimal conditional bit entropy bounds `0.943 < C([1, 4]) < 0.944` for `encPair 0 3`. -/
theorem avgCondEntropy_repaired_encPair_zero_three_bounds :
    943 / 1000 < avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 3) ∧
      avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 3) < 944 / 1000 := by
  obtain ⟨hlo, hhi⟩ := avgCondEntropy_repaired_sandwich 0 3
  rw [Fin.sum_univ_four] at hlo hhi
  dsimp only [repairedEntTermLo, repairedEntTermHi, repairedCounterexampleMatrix,
    printedCounterexampleMatrix] at hlo hhi
  exact ⟨lt_of_lt_of_le (by norm_num) hlo, lt_of_le_of_lt hhi (by norm_num)⟩

/-- Three-decimal conditional bit entropy bounds `0.949 < C([2, 4]) < 0.950` for `encPair 1 3`. -/
theorem avgCondEntropy_repaired_encPair_one_three_bounds :
    949 / 1000 < avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 1 3) ∧
      avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 1 3) <
        950 / 1000 := by
  obtain ⟨hlo, hhi⟩ := avgCondEntropy_repaired_sandwich 1 3
  rw [Fin.sum_univ_four] at hlo hhi
  dsimp only [repairedEntTermLo, repairedEntTermHi, repairedCounterexampleMatrix,
    printedCounterexampleMatrix] at hlo hhi
  exact ⟨lt_of_lt_of_le (by norm_num) hlo, lt_of_le_of_lt hhi (by norm_num)⟩

/-- Exact classification of soft-MAP bit error rate global minimizers across all 16 encoders
`f : (Fin 1 → Bool) → Fin 4` on `repairedCounterexampleKernel`. -/
theorem mapAvgBitErrorRate_repaired_min_iff (f : (Fin 1 → Bool) → Fin 4) :
    (∀ f' : (Fin 1 → Bool) → Fin 4,
      mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f ≤
        mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f') ↔
      (f (fun _ ↦ false), f (fun _ ↦ true)) ∈
        ({(0, 1), (1, 0), (1, 2), (2, 1)} : Set (Fin 4 × Fin 4)) := by
  have hge : ∀ c d : Fin 4, (2 / 5 : ℝ) ≤
      mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel (encPair c d) :=
    fun c d ↦ by
      rw [repairedCounterexampleKernel_def,
        mapAvgBitErrorRate_matrixChannelKernel repairedCounterexampleMatrix_nonneg
          sum_col_repairedCounterexampleMatrix, Fin.sum_univ_four]
      fin_cases c <;> fin_cases d <;>
        norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]
  have hle_iff : ∀ c d : Fin 4,
      mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel (encPair c d) ≤ 2 / 5 ↔
        (c, d) ∈ ({(0, 1), (1, 0), (1, 2), (2, 1)} : Set (Fin 4 × Fin 4)) :=
    fun c d ↦ by
      rw [repairedCounterexampleKernel_def,
        mapAvgBitErrorRate_matrixChannelKernel repairedCounterexampleMatrix_nonneg
          sum_col_repairedCounterexampleMatrix, Fin.sum_univ_four]
      fin_cases c <;> fin_cases d <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] <;>
        norm_num [repairedCounterexampleMatrix_def, printedCounterexampleMatrix_def]
  rw [eq_encPair f, ← hle_iff]
  exact ⟨fun h ↦ (h (encPair 0 1)).trans_eq mapAvgBitErrorRate_repaired_encPair_zero_one,
    fun h f' ↦ by rw [eq_encPair f']; exact h.trans (hge _ _)⟩

private lemma fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a <;> decide

private lemma avgCondEntropy_repaired_gt_of_not_mem {a b : Fin 4}
    (hnot : (a, b) ∉ ({(0, 3), (3, 0), (2, 3), (3, 2)} : Set (Fin 4 × Fin 4))) :
    avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 3) <
      avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair a b) := by
  have h03 := avgCondEntropy_repaired_encPair_zero_three_bounds.2
  have h01 := avgCondEntropy_repaired_encPair_zero_one_bounds.1
  have h13 := avgCondEntropy_repaired_encPair_one_three_bounds.1
  have h02 := avgCondEntropy_repaired_encPair_zero_two
  have h12 := avgCondEntropy_repaired_encPair_one_two_eq_zero_one
  have hself : ∀ c : Fin 4,
      avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair c c) = 1 := fun c ↦ by
    rw [repairedCounterexampleKernel_def]
    exact avgCondEntropy_matrixChannelKernel_self repairedCounterexampleMatrix_nonneg
      sum_col_repairedCounterexampleMatrix c
  have hswap : ∀ c d : Fin 4,
      avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair d c) =
        avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair c d) := fun c d ↦ by
    rw [repairedCounterexampleKernel_def]
    exact avgCondEntropy_matrixChannelKernel_swap repairedCounterexampleMatrix_nonneg
      sum_col_repairedCounterexampleMatrix c d
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl
  · linarith [hself 0]
  · linarith
  · linarith
  · exact absurd (by simp) hnot
  · linarith [hswap 0 1]
  · linarith [hself 1]
  · linarith
  · linarith
  · linarith [hswap 0 2]
  · linarith [hswap 1 2]
  · linarith [hself 2]
  · exact absurd (by simp) hnot
  · exact absurd (by simp) hnot
  · linarith [hswap 1 3]
  · exact absurd (by simp) hnot
  · linarith [hself 3]

private lemma avgCondEntropy_repaired_eq_of_mem {a b : Fin 4}
    (hmem : (a, b) ∈ ({(0, 3), (3, 0), (2, 3), (3, 2)} : Set (Fin 4 × Fin 4))) :
    avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair a b) =
      avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel (encPair 0 3) := by
  have hswap := fun c d : Fin 4 ↦ avgCondEntropy_matrixChannelKernel_swap
    repairedCounterexampleMatrix_nonneg sum_col_repairedCounterexampleMatrix c d
  rw [← repairedCounterexampleKernel_def] at hswap
  rcases hmem with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · rfl
  · exact hswap 0 3
  · exact avgCondEntropy_repaired_encPair_two_three_eq_zero_three
  · exact (hswap 2 3).trans avgCondEntropy_repaired_encPair_two_three_eq_zero_three

/-- Exact classification of conditional bit entropy global minimizers across all 16 encoders
`f : (Fin 1 → Bool) → Fin 4` on `repairedCounterexampleKernel`. -/
theorem avgCondEntropy_repaired_min_iff (f : (Fin 1 → Bool) → Fin 4) :
    (∀ f' : (Fin 1 → Bool) → Fin 4,
      avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel f ≤
        avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel f') ↔
      (f (fun _ ↦ false), f (fun _ ↦ true)) ∈
        ({(0, 3), (3, 0), (2, 3), (3, 2)} : Set (Fin 4 × Fin 4)) := by
  set a := f (fun _ ↦ false); set b := f (fun _ ↦ true)
  rw [eq_encPair f]
  constructor
  · intro h
    by_contra hnot
    exact (h (encPair 0 3)).not_gt (avgCondEntropy_repaired_gt_of_not_mem hnot)
  · intro hmem f'
    rw [avgCondEntropy_repaired_eq_of_mem hmem, eq_encPair f']
    by_cases h' : (f' (fun _ ↦ false), f' (fun _ ↦ true)) ∈
        ({(0, 3), (3, 0), (2, 3), (3, 2)} : Set (Fin 4 × Fin 4))
    · exact (avgCondEntropy_repaired_eq_of_mem h').symm.le
    · exact (avgCondEntropy_repaired_gt_of_not_mem h').le

/-- Exact classification of joint `(f, g)` global minimizers of `avgCrossEntropy` on
`repairedCounterexampleKernel`. -/
theorem avgCrossEntropy_repaired_min_iff (f : (Fin 1 → Bool) → Fin 4)
    {g : Fin 4 → Fin 1 → unitInterval} (hg : Measurable g) :
    (∀ (f' : (Fin 1 → Bool) → Fin 4) (g' : Fin 4 → Fin 1 → unitInterval), Measurable g' →
      avgCrossEntropy (uniformBitPMF 1) repairedCounterexampleKernel f g ≤
        avgCrossEntropy (uniformBitPMF 1) repairedCounterexampleKernel f' g') ↔
      (f (fun _ ↦ false), f (fun _ ↦ true)) ∈
        ({(0, 3), (3, 0), (2, 3), (3, 2)} : Set (Fin 4 × Fin 4)) ∧
      g = softMAPDecoder (uniformBitPMF 1) repairedCounterexampleKernel f := by
  constructor
  · intro hmin
    have hle_f : ∀ f' : (Fin 1 → Bool) → Fin 4,
        avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel f ≤
          avgCondEntropy (uniformBitPMF 1) repairedCounterexampleKernel f' := fun f' ↦ by
      have h1 := (ofReal_avgCondEntropy_one_le_avgCrossEntropy (uniformBitPMF 1)
        repairedCounterexampleKernel f hg).trans
        (hmin f' (softMAPDecoder (uniformBitPMF 1) repairedCounterexampleKernel f')
          (measurable_softMAPDecoder _ _ _))
      rw [avgCrossEntropy_one_softMAPDecoder] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (avgCondEntropy_nonneg _ _ _)).mp h1
    refine ⟨(avgCondEntropy_repaired_min_iff f).mp hle_f, ?_⟩
    have hself := hmin f (softMAPDecoder (uniformBitPMF 1) repairedCounterexampleKernel f)
      (measurable_softMAPDecoder _ _ _)
    rw [avgCrossEntropy_one_softMAPDecoder, avgCrossEntropy_def, Fin.sum_univ_one, Nat.cast_one,
      inv_one, one_mul, bitCrossEntropy_eq_add_condEntropy _ _ _ hg 0, avgCondEntropy_def,
      Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul] at hself
    have hkl : ∫⁻ y,
        binaryKL2 (posteriorBitProb (uniformBitPMF 1) repairedCounterexampleKernel f 0 y) (g y 0)
          ∂(channelMarginalMeasure (uniformBitPMF 1) repairedCounterexampleKernel f) = 0 :=
      nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
        (by simpa using hself))
    rw [lintegral_fintype, Finset.sum_eq_zero_iff] at hkl
    funext y j; rw [Fin.eq_zero j, softMAPDecoder_apply]
    have hμ_ne :
        channelMarginalMeasure (uniformBitPMF 1) repairedCounterexampleKernel f {y} ≠ 0 := by
      rw [eq_encPair f, repairedCounterexampleKernel_def,
        channelMarginalMeasure_matrixChannelKernel_singleton repairedCounterexampleMatrix_nonneg]
      have ha := repairedCounterexampleMatrix_pos y (f (fun _ ↦ false))
      have hb := repairedCounterexampleMatrix_pos y (f (fun _ ↦ true))
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact (binaryKL2_eq_zero_iff.mp
      ((mul_eq_zero.mp (hkl y (Finset.mem_univ y))).resolve_right hμ_ne)).symm
  · rintro ⟨hmem, rfl⟩ f' g' hg'
    rw [avgCrossEntropy_one_softMAPDecoder]
    exact (ENNReal.ofReal_le_ofReal ((avgCondEntropy_repaired_min_iff f).mpr hmem f')).trans
      (ofReal_avgCondEntropy_one_le_avgCrossEntropy _ _ f' hg')

/-- There exists a finite discrete Markov channel on `Fin 4` such that global minimizers of
conditional bit entropy and soft-MAP bit/block error rate both exist, yet every cross-entropy-
minimizing encoder fails to minimize bit error rate or block error rate. -/
theorem exists_channel_bce_minimizers_disjoint_ber_minimizers :
    ∃ κ : Kernel (Fin 4) (Fin 4), IsMarkovKernel κ ∧
      (∃ f : (Fin 1 → Bool) → Fin 4, ∀ f',
        avgCondEntropy (uniformBitPMF 1) κ f ≤ avgCondEntropy (uniformBitPMF 1) κ f') ∧
      (∃ f : (Fin 1 → Bool) → Fin 4, ∀ f',
        mapAvgBitErrorRate (uniformBitPMF 1) κ f ≤ mapAvgBitErrorRate (uniformBitPMF 1) κ f') ∧
      ∀ f : (Fin 1 → Bool) → Fin 4,
        (∀ f', avgCondEntropy (uniformBitPMF 1) κ f ≤ avgCondEntropy (uniformBitPMF 1) κ f') →
          ¬ (∀ f', mapAvgBitErrorRate (uniformBitPMF 1) κ f ≤
              mapAvgBitErrorRate (uniformBitPMF 1) κ f') ∧
          ¬ (∀ f', mapBlockErrorRate (uniformBitPMF 1) κ f ≤
              mapBlockErrorRate (uniformBitPMF 1) κ f') := by
  refine ⟨repairedCounterexampleKernel, inferInstance,
    ⟨encPair 0 3, (avgCondEntropy_repaired_min_iff (encPair 0 3)).mpr (by simp)⟩,
    ⟨encPair 0 1, (mapAvgBitErrorRate_repaired_min_iff (encPair 0 1)).mpr (by simp)⟩, ?_⟩
  intro f hf_bce
  have hmem_bce := (avgCondEntropy_repaired_min_iff f).mp hf_bce
  have hnot_ber : ¬ (∀ f', mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f ≤
      mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f') := by
    rw [mapAvgBitErrorRate_repaired_min_iff]
    rcases hmem_bce with h | h | h | h <;> rw [h] <;> decide
  refine ⟨hnot_ber, fun hbler ↦ hnot_ber fun f' ↦ ?_⟩
  simpa only [mapBlockErrorRate_one_eq_mapAvgBitErrorRate] using hbler f'

/-- For every joint encoder-decoder pair `(f, g)` with `Measurable g` that globally minimizes
`avgCrossEntropy` over `repairedCounterexampleKernel`, `f` does not minimize `mapAvgBitErrorRate`
and `(f, g)` does not globally minimize `avgBitErrorRate` or `blockErrorRate`. -/
theorem repairedCounterexample_joint_bce_min_not_ber_min (f : (Fin 1 → Bool) → Fin 4)
    {g : Fin 4 → Fin 1 → unitInterval} (hg : Measurable g)
    (hmin : ∀ (f' : (Fin 1 → Bool) → Fin 4) (g' : Fin 4 → Fin 1 → unitInterval), Measurable g' →
      avgCrossEntropy (uniformBitPMF 1) repairedCounterexampleKernel f g ≤
        avgCrossEntropy (uniformBitPMF 1) repairedCounterexampleKernel f' g') :
    ¬ (∀ f', mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f ≤
        mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f') ∧
    ¬ (∀ (f' : (Fin 1 → Bool) → Fin 4) (g' : Fin 4 → Fin 1 → unitInterval), Measurable g' →
        avgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f g ≤
          avgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f' g') ∧
    ¬ (∀ (f' : (Fin 1 → Bool) → Fin 4) (g' : Fin 4 → Fin 1 → unitInterval), Measurable g' →
        blockErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f g ≤
          blockErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f' g') := by
  obtain ⟨hmem_bce, _⟩ := (avgCrossEntropy_repaired_min_iff f hg).mp hmin
  have hnot_enc : ¬ (∀ f', mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f ≤
      mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f') := by
    rw [mapAvgBitErrorRate_repaired_min_iff]
    rcases hmem_bce with h | h | h | h <;> rw [h] <;> decide
  have hnot_pair : ¬ (∀ (f' : (Fin 1 → Bool) → Fin 4) (g' : Fin 4 → Fin 1 → unitInterval),
      Measurable g' →
        avgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f g ≤
          avgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f' g') := by
    intro hber; apply hnot_enc; intro f'
    calc mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f
        ≤ avgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f g :=
          mapAvgBitErrorRate_one_le_avgBitErrorRate _ _ f hg
      _ ≤ avgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f'
            (softMAPDecoder (uniformBitPMF 1) repairedCounterexampleKernel f') :=
          hber f' _ (measurable_softMAPDecoder _ _ _)
      _ = mapAvgBitErrorRate (uniformBitPMF 1) repairedCounterexampleKernel f' :=
          (mapAvgBitErrorRate_def _ _ _).symm
  refine ⟨hnot_enc, hnot_pair, fun hbler ↦ hnot_pair fun f' g' hg' ↦ ?_⟩
  simpa only [blockErrorRate_one_eq_avgBitErrorRate] using hbler f' g' hg'

end RepairedCounterexample

end Papers.arxiv_2305_04347
