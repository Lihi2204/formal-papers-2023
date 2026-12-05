module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotaro Takazawa, "Precomputable Trade-off
   Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions",
   arXiv:2309.10666, https://arxiv.org/abs/2309.10666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10666.DiscreteBounds
public import Papers.arxiv_2309_10666.LowerBounds

/-!
# Counterexamples for Section 5 Statement Discrepancies (`README.md#formalization-notes`)

Compiling counterexamples on genuine Borel probability measures in `ℝ` satisfying all standing
assumptions of Takazawa (2023), `arXiv:2309.10666` (positivity of cell probabilities
`HasPosCellProb` and finite first moment `Integrable id μ`), witnessing the two statement
discrepancies in Section 5:

1. **Equation (17) (`main.tex:837`, `879`, `937`)**: defining
   $N = \lceil \frac{\sqrt{2}}{2}\sqrt{W/\varepsilon} \rceil + 1$ makes
   $N > \frac{\sqrt{2}}{2}\sqrt{W/\varepsilon}$, reversing the required inequality
   $W / (2 N^2) > \varepsilon$. At $a = 0, b = 1, \varepsilon = 1/4$, we get $N = 3$, yet both
   a discrete measure (`erratum1DiscreteMeas`) and an atomless continuous measure
   (`erratum1ContinuousMeas`) admit a single-interval partition ($n = 1$) with
   `approxError ≤ 1 / 4`, refuting $n \ge N$ and $n > N/2$.
2. **Theorem 5.2 (`main.tex:884-895`)**: even when $2 \le N$ and
   $\varepsilon < W / (2 N^2)$ hold (at $a = 0, b = 1, N = 2, \varepsilon = 1/16 < 1/8$), the
   $N$-interval partition at the support atoms achieves `approxError = 0 ≤ 1 / 16` with
   $n = N = 2$, refuting the strict inequality $|\mathcal{I}| > N$ in favor of the repaired bound
   $N \le n$ (`discreteLower_breakpoints_ge`).

## Main declarations

* `singleIntervalPartition`, `twoIntervalPartition`: canonical 1- and 2-interval partitions.
* `natCeil_defN_counterexample`: proof that
  `⌈(Real.sqrt 2 / 2) * Real.sqrt ((1 - 0) / (1 / 4))⌉₊ + 1 = 3`.
* `erratum1_discrete_counterexample`: discrete counterexample to Equation (17) (`n = 1 < 3`).
* `erratum1_continuous_counterexample`: atomless continuous counterexample to Equation (17)
  (`n = 1 ≤ 3 / 2`).
* `erratum2_discrete_strict_ineq_counterexample`: counterexample to strict `N < n` in Theorem 5.2
  (`n = 2 = N` with `approxError = 0 ≤ 1 / 16`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2309.10666`):
* Section 5, Equation (17) (`main.tex:837`), Section 5.1 Theorem 5.2 (`main.tex:884-889`), and
  Section 5.2 Theorem 5.4 (`main.tex:942-947`).

## Formalization notes

See `README.md#formalization-notes` for detailed mathematical explanations and repaired
statements (`discreteLower_intervalError_gt`, `discreteLower_breakpoints_ge`,
`continuousLower_intervalError_gt`, `continuousLower_breakpoints_gt_half`).
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_10666

section PartitionsAndCeil

/-- Canonical 1-interval partition `(I_0, I_1, I_2)` of `ℝ` over `(a, b]` (`n = 1`). -/
noncomputable def singleIntervalPartition (a b : ℝ) (hab : a < b) : IntervalPartition a b 1 where
  one_le := le_rfl
  breakpoints := ![a, b]
  strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simpa using hab
  left_eq := rfl
  right_eq := rfl

@[simp]
theorem singleIntervalPartition_leftEnd_zero (a b : ℝ) (hab : a < b) :
    (singleIntervalPartition a b hab).leftEnd 0 = a := by
  rw [IntervalPartition.leftEnd_def]; rfl

@[simp]
theorem singleIntervalPartition_rightEnd_zero (a b : ℝ) (hab : a < b) :
    (singleIntervalPartition a b hab).rightEnd 0 = b := by
  rw [IntervalPartition.rightEnd_def]; rfl

/-- Canonical 2-interval partition `(I_0, I_1, I_2, I_3)` of `ℝ` over `(a, b]` with midpoint `m`. -/
noncomputable def twoIntervalPartition (a m b : ℝ) (ham : a < m) (hmb : m < b) :
    IntervalPartition a b 2 where
  one_le := by decide
  breakpoints := ![a, m, b]
  strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · simpa using ham
    · simpa using hmb
  left_eq := rfl
  right_eq := rfl

@[simp]
theorem twoIntervalPartition_leftEnd_zero (a m b : ℝ) (ham : a < m) (hmb : m < b) :
    (twoIntervalPartition a m b ham hmb).leftEnd 0 = a := by
  rw [IntervalPartition.leftEnd_def]; rfl

@[simp]
theorem twoIntervalPartition_rightEnd_zero (a m b : ℝ) (ham : a < m) (hmb : m < b) :
    (twoIntervalPartition a m b ham hmb).rightEnd 0 = m := by
  rw [IntervalPartition.rightEnd_def]; rfl

@[simp]
theorem twoIntervalPartition_leftEnd_one (a m b : ℝ) (ham : a < m) (hmb : m < b) :
    (twoIntervalPartition a m b ham hmb).leftEnd 1 = m := by
  rw [IntervalPartition.leftEnd_def]; rfl

@[simp]
theorem twoIntervalPartition_rightEnd_one (a m b : ℝ) (ham : a < m) (hmb : m < b) :
    (twoIntervalPartition a m b ham hmb).rightEnd 1 = b := by
  rw [IntervalPartition.rightEnd_def]; rfl

/-- Evaluation of Equation (17) (`main.tex:837`) at $W = 1 - 0 = 1$ and $\varepsilon = 1/4$:
$\lceil \frac{\sqrt{2}}{2} \sqrt{W / \varepsilon} \rceil + 1 = 3$. -/
theorem natCeil_defN_counterexample :
    ⌈(Real.sqrt 2 / 2) * Real.sqrt ((1 - 0) / (1 / 4 : ℝ))⌉₊ + 1 = 3 := by
  have hval : (Real.sqrt 2 / 2) * Real.sqrt ((1 - 0) / (1 / 4 : ℝ)) = Real.sqrt 2 := by
    have h4 : (1 - (0 : ℝ)) / (1 / 4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    ring
  rw [hval]
  have hceil : ⌈Real.sqrt 2⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  omega

end PartitionsAndCeil

section SharedTailHelpers

private noncomputable def withTailAtoms (μ : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 12) • Measure.dirac 0 +
  ENNReal.ofReal (5 / 6) • μ +
  ENNReal.ofReal (1 / 12) • Measure.dirac 2

private lemma isProbabilityMeasure_withTailAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (withTailAtoms μ) := by
  refine ⟨?_⟩
  simp only [withTailAtoms, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integrable_withTailAtoms {μ : Measure ℝ} (hμ : Integrable id μ) :
    Integrable id (withTailAtoms μ) := by
  rw [withTailAtoms]
  exact (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    (hμ.smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma pos_withTailAtoms_Iic_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < (withTailAtoms μ).real (Set.Iic 0) := by
  have h2 : (2 : ℝ) ∉ Set.Iic 0 := by norm_num
  simp only [measureReal_def, withTailAtoms, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl), Set.indicator_of_notMem h2,
    Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_ofReal (by norm_num)]
  linarith [ENNReal.toReal_nonneg (a := ENNReal.ofReal (5 / 6) * μ (Set.Iic 0))]

private lemma pos_withTailAtoms_Ioi_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < (withTailAtoms μ).real (Set.Ioi 1) := by
  have h0 : (0 : ℝ) ∉ Set.Ioi 1 := by norm_num
  simp only [measureReal_def, withTailAtoms, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
    Set.indicator_of_mem (by simp : (2 : ℝ) ∈ Set.Ioi 1), Set.indicator_of_notMem h0,
    Pi.one_apply, smul_eq_mul, mul_one, mul_zero, zero_add]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num)]
  linarith [ENNReal.toReal_nonneg (a := ENNReal.ofReal (5 / 6) * μ (Set.Ioi 1))]

private lemma withTailAtoms_real_Ioc (μ : Measure ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ 1) :
    (withTailAtoms μ).real (Set.Ioc u v) = (5 / 6 : ℝ) * μ.real (Set.Ioc u v) := by
  have h0 : (0 : ℝ) ∉ Set.Ioc u v := fun h ↦ by linarith [h.1]
  have h2 : (2 : ℝ) ∉ Set.Ioc u v := fun h ↦ by linarith [h.2]
  simp only [measureReal_def, withTailAtoms, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, Measure.dirac_apply' _ measurableSet_Ioc,
    h0, h2, not_false_eq_true, Set.indicator_of_notMem, smul_eq_mul, mul_zero,
    zero_add, add_zero, ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (by norm_num), ← measureReal_def]

private lemma withTailAtoms_Ioo (μ : Measure ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) :
    withTailAtoms μ (Set.Ioo u v) = ENNReal.ofReal (5 / 6) * μ (Set.Ioo u v) := by
  have h0 : (0 : ℝ) ∉ Set.Ioo u v := fun h ↦ by linarith [h.1]
  have h2 : (2 : ℝ) ∉ Set.Ioo u v := fun h ↦ by linarith [h.2]
  simp only [withTailAtoms, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ measurableSet_Ioo, h0, h2, not_false_eq_true,
    Set.indicator_of_notMem, smul_eq_mul, mul_zero, zero_add, add_zero]

end SharedTailHelpers

section Erratum1Discrete

/-- Discrete Borel probability measure on `ℝ` placing mass `1/12` at `0`, `5/18` at each of
`1/3, 2/3, 1`, and `1/12` at `2` (proportional on `(0, 1]` to `discreteLowerMeasure 0 1 3`,
while also giving positive probability to `(-∞, 0]` and `(1, ∞)`). -/
noncomputable def erratum1DiscreteMeas : Measure ℝ :=
  withTailAtoms (discreteLowerMeasure 0 1 3)

/-- `erratum1DiscreteMeas` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_erratum1DiscreteMeas :
    IsProbabilityMeasure erratum1DiscreteMeas := by
  have : IsProbabilityMeasure (discreteLowerMeasure 0 1 3) :=
    discreteLower_isProbabilityMeasure 0 1 (by decide)
  exact isProbabilityMeasure_withTailAtoms _

/-- `id` is integrable under `erratum1DiscreteMeas`. -/
theorem integrable_erratum1DiscreteMeas : Integrable id erratum1DiscreteMeas :=
  integrable_withTailAtoms (discreteLower_integrable 0 1 3)

/-- `erratum1DiscreteMeas` satisfies `HasPosCellProb` on `singleIntervalPartition 0 1 _`. -/
theorem hasPosCellProb_erratum1DiscreteMeas :
    HasPosCellProb erratum1DiscreteMeas (singleIntervalPartition 0 1 zero_lt_one) := by
  have : IsProbabilityMeasure (discreteLowerMeasure 0 1 3) :=
    discreteLower_isProbabilityMeasure 0 1 (by decide)
  let P := singleIntervalPartition 0 1 zero_lt_one
  rw [hasPosCellProb_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  refine ⟨?_, ?_, ?_⟩
  · change 0 < erratum1DiscreteMeas.real (P.fullInterval 0)
    rw [P.fullInterval_zero]
    exact pos_withTailAtoms_Iic_zero _
  · have hcell : P.fullInterval (0 : Fin 1).succ.castSucc = Set.Ioc 0 1 := by
      rw [P.fullInterval_succ_castSucc, IntervalPartition.innerInterval_def]
      dsimp [P]
      rw [singleIntervalPartition_leftEnd_zero, singleIntervalPartition_rightEnd_zero]
    have hIoc3 : (discreteLowerMeasure 0 1 3).real (Set.Ioc 0 1) = 1 := by
      rw [discreteLowerMeasure_real_eq zero_lt_one (N := 3) (by decide) (Set.Ioc 0 1)
        measurableSet_Ioc]
      have hfilt : {k : Fin 3 | gridPt 0 1 3 k ∈ Set.Ioc 0 1} = Set.univ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact gridPt_mem_Ioc zero_lt_one k
      rw [hfilt, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      norm_num
    change 0 < erratum1DiscreteMeas.real (P.fullInterval (0 : Fin 1).succ.castSucc)
    rw [hcell, erratum1DiscreteMeas, withTailAtoms_real_Ioc _ le_rfl le_rfl, hIoc3]
    norm_num
  · change 0 < erratum1DiscreteMeas.real (P.fullInterval (Fin.last 2))
    rw [P.fullInterval_last]
    exact pos_withTailAtoms_Ioi_one _

/-- Counterexample 1A (`main.tex:837, 879, 887`): with $a = 0, b = 1, \varepsilon = 1/4$ and
$N = \lceil \frac{\sqrt{2}}{2}\sqrt{(b - a)/\varepsilon} \rceil + 1 = 3$, the discrete probability
law `erratum1DiscreteMeas` satisfies `HasPosCellProb` and `approxError ≤ 1 / 4` on a 1-interval
partition (`n = 1 < 3 = N`), refuting the Section 5.1 discrete lower bound under Equation (17). -/
theorem erratum1_discrete_counterexample :
    let N := ⌈(Real.sqrt 2 / 2) * Real.sqrt ((1 - 0) / (1 / 4 : ℝ))⌉₊ + 1
    let P := singleIntervalPartition 0 1 zero_lt_one
    N = 3 ∧
      IsProbabilityMeasure erratum1DiscreteMeas ∧
      Integrable id erratum1DiscreteMeas ∧
      HasPosCellProb erratum1DiscreteMeas P ∧
      approxError erratum1DiscreteMeas P ≤ 1 / 4 ∧
      1 < N := by
  intro N P
  have hN : N = 3 := natCeil_defN_counterexample
  have hprob : IsProbabilityMeasure erratum1DiscreteMeas :=
    isProbabilityMeasure_erratum1DiscreteMeas
  have hint : Integrable id erratum1DiscreteMeas := integrable_erratum1DiscreteMeas
  have hpos : HasPosCellProb erratum1DiscreteMeas P := hasPosCellProb_erratum1DiscreteMeas
  have herr : approxError erratum1DiscreteMeas P ≤ 1 / 4 := by
    refine (approxError_le_max_quarter hint P hpos).trans ?_
    rw [Finset.sup'_le_iff]
    intro k _
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    dsimp only [P]
    rw [boundQuarter_def, singleIntervalPartition_leftEnd_zero,
      singleIntervalPartition_rightEnd_zero]
    have hle1 : erratum1DiscreteMeas.real (Set.Ioc 0 1) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    linarith
  exact ⟨hN, hprob, hint, hpos, herr, by omega⟩

end Erratum1Discrete

section Erratum1Continuous

/-- Atomless Borel probability measure on `ℝ` equal to `(5/6) • continuousLowerMeasure 0 1 3 (1/12)`
on `(0, 1]` plus Lebesgue mass `1/12` on `(-1, 0]` and `1/12` on `(1, 2]`. -/
noncomputable def erratum1ContinuousMeas : Measure ℝ :=
  ENNReal.ofReal (1 / 12) • volume.restrict (Set.Ioc (-1) 0) +
  ENNReal.ofReal (5 / 6) • continuousLowerMeasure 0 1 3 (1 / 12) +
  ENNReal.ofReal (1 / 12) • volume.restrict (Set.Ioc 1 2)

/-- `erratum1ContinuousMeas` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_erratum1ContinuousMeas :
    IsProbabilityMeasure erratum1ContinuousMeas := by
  have : IsProbabilityMeasure (continuousLowerMeasure 0 1 3 (1 / 12)) :=
    continuousLower_isProbabilityMeasure 0 1 (by decide) (by norm_num)
  refine ⟨?_⟩
  rw [erratum1ContinuousMeas, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, measure_univ,
    Real.volume_Ioc, Real.volume_Ioc, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

/-- `id` is integrable under `erratum1ContinuousMeas`. -/
theorem integrable_erratum1ContinuousMeas : Integrable id erratum1ContinuousMeas := by
  rw [erratum1ContinuousMeas]
  have hi1 : IntegrableOn id (Set.Ioc (-1 : ℝ) 0) volume :=
    continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi2 : IntegrableOn id (Set.Ioc (1 : ℝ) 2) volume :=
    continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  exact ((hi1.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((continuousLower_integrable 0 1 3 (1 / 12)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    (hi2.smul_measure ENNReal.ofReal_ne_top)

/-- `erratum1ContinuousMeas` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_erratum1ContinuousMeas :
    NullSingletonClass erratum1ContinuousMeas := by
  have h0 := (continuousLower_nullSingletonClass 0 1 3 (1 / 12)).measure_singleton
  refine ⟨fun x ↦ ?_⟩
  simp only [erratum1ContinuousMeas, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Measure.restrict_apply (measurableSet_singleton x),
    measure_mono_null Set.inter_subset_left Real.volume_singleton,
    h0 x, smul_zero, add_zero]

/-- `erratum1ContinuousMeas` satisfies `HasPosCellProb` on `singleIntervalPartition 0 1 _`. -/
theorem hasPosCellProb_erratum1ContinuousMeas :
    HasPosCellProb erratum1ContinuousMeas (singleIntervalPartition 0 1 zero_lt_one) := by
  have : IsProbabilityMeasure (continuousLowerMeasure 0 1 3 (1 / 12)) :=
    continuousLower_isProbabilityMeasure 0 1 (by decide) (by norm_num)
  let P := singleIntervalPartition 0 1 zero_lt_one
  rw [hasPosCellProb_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  refine ⟨?_, ?_, ?_⟩
  · have hsub1 : Set.Ioc (-1 : ℝ) 0 ⊆ Set.Iic 0 := fun _ hx ↦ hx.2
    have hdisj : Set.Iic (0 : ℝ) ∩ Set.Ioc 1 2 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; linarith
    change 0 < erratum1ContinuousMeas.real (P.fullInterval 0)
    rw [P.fullInterval_zero]
    simp only [measureReal_def, erratum1ContinuousMeas, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, Measure.restrict_apply measurableSet_Iic,
      Set.inter_eq_right.mpr hsub1, hdisj, measure_empty, Real.volume_Ioc,
      smul_eq_mul, mul_zero, add_zero]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    linarith [ENNReal.toReal_nonneg (a := ENNReal.ofReal (5 / 6) *
      continuousLowerMeasure 0 1 3 (1 / 12) (Set.Iic 0))]
  · have hcell : P.fullInterval (0 : Fin 1).succ.castSucc = Set.Ioc 0 1 := by
      rw [P.fullInterval_succ_castSucc, IntervalPartition.innerInterval_def]
      dsimp [P]
      rw [singleIntervalPartition_leftEnd_zero, singleIntervalPartition_rightEnd_zero]
    have hdisj1 : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc (-1) 0 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; linarith
    have hdisj2 : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc 1 2 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; linarith
    have hIoc_c := continuousLowerMeasure_real_Ioc_eq_one zero_lt_one (N := 3) (by decide)
      (w := 1 / 12) (by norm_num) (by norm_num)
    change 0 < erratum1ContinuousMeas.real (P.fullInterval (0 : Fin 1).succ.castSucc)
    rw [hcell, measureReal_def, erratum1ContinuousMeas]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.restrict_apply measurableSet_Ioc, hdisj1, hdisj2, measure_empty,
      smul_eq_mul, mul_zero, zero_add, add_zero, ENNReal.toReal_mul, ← measureReal_def, hIoc_c]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · have hsub2 : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 1 := fun _ hx ↦ hx.1
    have hdisj : Set.Ioi (1 : ℝ) ∩ Set.Ioc (-1) 0 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; linarith
    change 0 < erratum1ContinuousMeas.real (P.fullInterval (Fin.last 2))
    rw [P.fullInterval_last]
    simp only [measureReal_def, erratum1ContinuousMeas, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, Measure.restrict_apply measurableSet_Ioi,
      Set.inter_eq_right.mpr hsub2, hdisj, measure_empty, Real.volume_Ioc,
      smul_eq_mul, mul_zero, zero_add]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    linarith [ENNReal.toReal_nonneg (a := continuousLowerMeasure 0 1 3 (1 / 12) (Set.Ioi 1))]

/-- Counterexample 1B (`main.tex:837, 937, 945`): with $a = 0, b = 1, \varepsilon = 1/4$ and
$N = \lceil \frac{\sqrt{2}}{2}\sqrt{(b - a)/\varepsilon} \rceil + 1 = 3$, the atomless continuous
probability law `erratum1ContinuousMeas` satisfies `HasPosCellProb` and `approxError ≤ 1 / 4` on
a 1-interval partition (`n = 1 ≤ 3 / 2 = N / 2`), refuting the Section 5.2 continuous lower bound
under Equation (17). -/
theorem erratum1_continuous_counterexample :
    let N := ⌈(Real.sqrt 2 / 2) * Real.sqrt ((1 - 0) / (1 / 4 : ℝ))⌉₊ + 1
    let P := singleIntervalPartition 0 1 zero_lt_one
    N = 3 ∧
      IsProbabilityMeasure erratum1ContinuousMeas ∧
      Integrable id erratum1ContinuousMeas ∧
      NullSingletonClass erratum1ContinuousMeas ∧
      HasPosCellProb erratum1ContinuousMeas P ∧
      approxError erratum1ContinuousMeas P ≤ 1 / 4 ∧
      (1 : ℝ) ≤ (N : ℝ) / 2 := by
  intro N P
  have hN : N = 3 := natCeil_defN_counterexample
  have hprob : IsProbabilityMeasure erratum1ContinuousMeas :=
    isProbabilityMeasure_erratum1ContinuousMeas
  have hint : Integrable id erratum1ContinuousMeas := integrable_erratum1ContinuousMeas
  have hnull : NullSingletonClass erratum1ContinuousMeas :=
    nullSingletonClass_erratum1ContinuousMeas
  have hpos : HasPosCellProb erratum1ContinuousMeas P := hasPosCellProb_erratum1ContinuousMeas
  have herr : approxError erratum1ContinuousMeas P ≤ 1 / 4 := by
    refine (approxError_le_max_quarter hint P hpos).trans ?_
    rw [Finset.sup'_le_iff]
    intro k _
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    dsimp only [P]
    rw [boundQuarter_def, singleIntervalPartition_leftEnd_zero,
      singleIntervalPartition_rightEnd_zero]
    have hle1 : erratum1ContinuousMeas.real (Set.Ioc 0 1) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    linarith
  have hhalf : (1 : ℝ) ≤ (N : ℝ) / 2 := by rw [hN]; norm_num
  exact ⟨hN, hprob, hint, hnull, hpos, herr, hhalf⟩

end Erratum1Continuous

section Erratum2DiscreteStrictInequality

/-- Discrete Borel probability measure on `ℝ` placing mass `1/12` at `0`, `5/12` at `1/2`,
`5/12` at `1`, and `1/12` at `2` (proportional on `(0, 1]` to `discreteLowerMeasure 0 1 2`, with
strictly positive probability on every cell of `twoIntervalPartition 0 (1 / 2) 1`). -/
noncomputable def erratum2DiscreteMeas : Measure ℝ :=
  withTailAtoms (discreteLowerMeasure 0 1 2)

/-- `erratum2DiscreteMeas` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_erratum2DiscreteMeas :
    IsProbabilityMeasure erratum2DiscreteMeas := by
  have : IsProbabilityMeasure (discreteLowerMeasure 0 1 2) :=
    discreteLower_isProbabilityMeasure 0 1 (by decide)
  exact isProbabilityMeasure_withTailAtoms _

/-- `id` is integrable under `erratum2DiscreteMeas`. -/
theorem integrable_erratum2DiscreteMeas : Integrable id erratum2DiscreteMeas :=
  integrable_withTailAtoms (discreteLower_integrable 0 1 2)

/-- `erratum2DiscreteMeas` satisfies `HasPosCellProb` on `twoIntervalPartition 0 (1 / 2) 1`. -/
theorem hasPosCellProb_erratum2DiscreteMeas :
    HasPosCellProb erratum2DiscreteMeas
      (twoIntervalPartition 0 (1 / 2) 1 (by norm_num) (by norm_num)) := by
  have : IsProbabilityMeasure (discreteLowerMeasure 0 1 2) :=
    discreteLower_isProbabilityMeasure 0 1 (by decide)
  let P := twoIntervalPartition 0 (1 / 2) 1 (by norm_num) (by norm_num)
  rw [hasPosCellProb_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 < erratum2DiscreteMeas.real (P.fullInterval 0)
    rw [P.fullInterval_zero]
    exact pos_withTailAtoms_Iic_zero _
  · have hcell : P.fullInterval (0 : Fin 2).succ.castSucc = Set.Ioc 0 (1 / 2) := by
      rw [P.fullInterval_succ_castSucc, IntervalPartition.innerInterval_def]
      dsimp [P]
      rw [twoIntervalPartition_leftEnd_zero, twoIntervalPartition_rightEnd_zero]
    have hIoc1 : (discreteLowerMeasure 0 1 2).real (Set.Ioc 0 (1 / 2)) = 1 / 2 := by
      rw [discreteLowerMeasure_real_eq zero_lt_one (N := 2) (by decide)
        (Set.Ioc 0 (1 / 2)) measurableSet_Ioc]
      have hfilt : {k : Fin 2 | gridPt 0 1 2 k ∈ Set.Ioc 0 (1 / 2)} = {0} := by
        ext k
        fin_cases k <;> simp
      rw [hfilt, Set.ncard_singleton]
      norm_num
    change 0 < erratum2DiscreteMeas.real (P.fullInterval (0 : Fin 2).succ.castSucc)
    rw [hcell, erratum2DiscreteMeas, withTailAtoms_real_Ioc _ le_rfl (by norm_num), hIoc1]
    norm_num
  · have hcell : P.fullInterval (1 : Fin 2).succ.castSucc = Set.Ioc (1 / 2) 1 := by
      rw [P.fullInterval_succ_castSucc, IntervalPartition.innerInterval_def]
      dsimp [P]
      rw [twoIntervalPartition_leftEnd_one, twoIntervalPartition_rightEnd_one]
    have hIoc2 : (discreteLowerMeasure 0 1 2).real (Set.Ioc (1 / 2) 1) = 1 / 2 := by
      rw [discreteLowerMeasure_real_eq zero_lt_one (N := 2) (by decide)
        (Set.Ioc (1 / 2) 1) measurableSet_Ioc]
      have hfilt : {k : Fin 2 | gridPt 0 1 2 k ∈ Set.Ioc (1 / 2) 1} = {1} := by
        ext k
        fin_cases k
        · simp
        · simp; norm_num
      rw [hfilt, Set.ncard_singleton]
      norm_num
    change 0 < erratum2DiscreteMeas.real (P.fullInterval (1 : Fin 2).succ.castSucc)
    rw [hcell, erratum2DiscreteMeas, withTailAtoms_real_Ioc _ (by norm_num) le_rfl, hIoc2]
    norm_num
  · change 0 < erratum2DiscreteMeas.real (P.fullInterval (Fin.last 3))
    rw [P.fullInterval_last]
    exact pos_withTailAtoms_Ioi_one _

/-- Counterexample 2 (`main.tex:884-895`): with $a = 0, b = 1, N = 2, \varepsilon = 1/16$,
both $2 \le N$ and $\varepsilon = 1/16 < 1/8 = (b - a) / (2 N^2)$ hold, and `erratum2DiscreteMeas`
satisfies all standing assumptions (`IsProbabilityMeasure`, `Integrable id`, `HasPosCellProb`),
yet the `N`-interval partition `twoIntervalPartition 0 (1 / 2) 1` (`n = 2 = N`) achieves
`approxError = 0 ≤ 1 / 16`, refuting the strict inequality $|\mathcal{I}| > N$ in Theorem 5.2. -/
theorem erratum2_discrete_strict_ineq_counterexample :
    let P := twoIntervalPartition 0 (1 / 2) 1 (by norm_num) (by norm_num)
    (2 : ℝ) ≤ 2 ∧
      (1 / 16 : ℝ) < (1 - 0) / (2 * (2 : ℝ) ^ 2) ∧
      IsProbabilityMeasure erratum2DiscreteMeas ∧
      Integrable id erratum2DiscreteMeas ∧
      HasPosCellProb erratum2DiscreteMeas P ∧
      approxError erratum2DiscreteMeas P = 0 ∧
      approxError erratum2DiscreteMeas P ≤ 1 / 16 ∧
      ¬ (2 < 2) := by
  intro P
  have hprob : IsProbabilityMeasure erratum2DiscreteMeas :=
    isProbabilityMeasure_erratum2DiscreteMeas
  have hint : Integrable id erratum2DiscreteMeas := integrable_erratum2DiscreteMeas
  have hpos : HasPosCellProb erratum2DiscreteMeas P := hasPosCellProb_erratum2DiscreteMeas
  have hzero0 : erratum2DiscreteMeas (Set.Ioo 0 (1 / 2)) = 0 := by
    rw [erratum2DiscreteMeas, withTailAtoms_Ioo _ le_rfl (by norm_num)]
    simp [discreteLowerMeasure_def]
  have hzero1 : erratum2DiscreteMeas (Set.Ioo (1 / 2) 1) = 0 := by
    rw [erratum2DiscreteMeas, withTailAtoms_Ioo _ (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl]
    simp [discreteLowerMeasure_def]; norm_num
  have herr0 : approxError erratum2DiscreteMeas P = 0 := by
    rw [approxError_eq_max_intervalError hint P]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · intro _
        dsimp only [P]
        rw [twoIntervalPartition_leftEnd_zero, twoIntervalPartition_rightEnd_zero, ← boundExact_def]
        exact (boundExact_eq_zero_of_single_atom (by norm_num) hzero0).le
      · intro _
        dsimp only [P]
        rw [twoIntervalPartition_leftEnd_one, twoIntervalPartition_rightEnd_one, ← boundExact_def]
        exact (boundExact_eq_zero_of_single_atom (by norm_num) hzero1).le
    · have h0 := Finset.le_sup'
        (fun k : Fin 2 ↦ intervalError erratum2DiscreteMeas (P.leftEnd k) (P.rightEnd k))
        (Finset.mem_univ (0 : Fin 2))
      dsimp only [P] at h0
      rw [twoIntervalPartition_leftEnd_zero, twoIntervalPartition_rightEnd_zero, ← boundExact_def,
        boundExact_eq_zero_of_single_atom (by norm_num) hzero0] at h0
      exact h0
  exact ⟨le_rfl, by norm_num, hprob, hint, hpos, herr0, by linarith, by omega⟩

end Erratum2DiscreteStrictInequality

end Papers.arxiv_2309_10666
