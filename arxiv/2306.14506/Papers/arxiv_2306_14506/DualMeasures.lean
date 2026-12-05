module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Cosimo Munari, "An
   elementary proof of the dual representation of Expected Shortfall", arXiv:2306.14506 (v1),
   https://arxiv.org/abs/2306.14506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14506.Defs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Dual Probability Measures and Discrete Key Inequality

Properties of the dual probability set `𝒫_α`, explicit Expected Shortfall formula and
Neyman–Pearson witness construction for discrete random variables (Proposition 2, Step 1), and
uniform discrete upper approximation for bounded random variables from Martin Herdegen and
Cosimo Munari, *An elementary proof of the dual representation of Expected Shortfall*
(`arXiv:2306.14506v1`).

## Main declarations

- `Papers.«arxiv-2306.14506».self_isDualProbMeasure`: `P ∈ 𝒫_α` for `α ∈ (0, 1)`.
- `Papers.«arxiv-2306.14506».withDensity_isDualProbMeasure`: constructing `Q ∈ 𝒫_α` from a bounded
  nonnegative density `f ≤ α⁻¹` integrating to `1`.
- `Papers.«arxiv-2306.14506».integrable_of_isDualProbMeasure`: `P`-integrability implies
  `Q`-integrability for `Q ∈ 𝒫_α`.
- `Papers.«arxiv-2306.14506».integral_eq_integral_rnDeriv_mul`: change-of-measure formula
  `E_Q[X] = E_P[(dQ/dP) X]`.
- `Papers.«arxiv-2306.14506».integral_abs_le_of_isDualProbMeasure`: `L¹` domination
  `E_Q[|X|] ≤ α⁻¹ E_P[|X|]`.
- `Papers.«arxiv-2306.14506».dualExpectationSet_nonempty`: nonemptiness of `{E_Q[-X] | Q ∈ 𝒫_α}`.
- `Papers.«arxiv-2306.14506».dualExpectationSet_bddAbove`: upper boundedness of
  `{E_Q[-X] | Q ∈ 𝒫_α}` for `X ∈ L¹(P)`.
- `Papers.«arxiv-2306.14506».es_discrete_eq`: explicit formula for `ES_α(X)` on discrete `X`.
- `Papers.«arxiv-2306.14506».key_inequality_discrete_nonpos` and
  `Papers.«arxiv-2306.14506».key_inequality_discrete_pos`: Proposition 2, Step 1 (acceptance-set
  sign equivalence for discrete random variables).
- `Papers.«arxiv-2306.14506».exists_discrete_approx_above`: uniform discrete upper approximation
  for bounded measurable random variables.

## Source correspondence

- Section 1 (p. 2, eq. (2)): dual probability set `𝒫_α`.
- Section 2, Proposition 2, Step 1 (p. 4, eq. (3)–(4)): discrete formula and Neyman–Pearson
  witness.
- Section 2, Proposition 2, Step 2 (p. 4): uniform discrete upper approximation.
-/

namespace Papers.arxiv_2306_14506

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators

public section

section DualMeasures

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The reference probability measure `P` belongs to `𝒫_α` for every `α ∈ (0, 1)`. -/
theorem self_isDualProbMeasure {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) : IsDualProbMeasure P α P := by
  rw [isDualProbMeasure_iff]
  refine ⟨Measure.AbsolutelyContinuous.rfl, ?_⟩
  filter_upwards [P.rnDeriv_self] with ω hω
  rw [hω, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hα.1).mpr hα.2.le)

/-- A measurable density `f : Ω → ℝ` satisfying `0 ≤ f ω ≤ α⁻¹` and `∫ ω, f ω ∂P = 1` defines a
probability measure `Q = P.withDensity (ENNReal.ofReal ∘ f)` in `𝒫_α` with expectation formula
`∫ ω, g ω ∂Q = ∫ ω, f ω * g ω ∂P`. -/
theorem withDensity_isDualProbMeasure {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ α⁻¹)
    (hf_int : ∫ ω, f ω ∂P = 1) :
    let Q := P.withDensity (fun ω ↦ ENNReal.ofReal (f ω))
    IsProbabilityMeasure Q ∧ IsDualProbMeasure P α Q ∧
      ∀ g : Ω → ℝ, Integrable g P → ∫ ω, g ω ∂Q = ∫ ω, f ω * g ω ∂P := by
  intro Q
  have hf_enn : Measurable (fun ω ↦ ENNReal.ofReal (f ω)) := hf_meas.ennreal_ofReal
  have hf_lt_top : ∀ᵐ ω ∂P, ENNReal.ofReal (f ω) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hf_integrable : Integrable f P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable α⁻¹ (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nonneg ω)]
    exact hf_le ω
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [show Q = P.withDensity (fun ω ↦ ENNReal.ofReal (f ω)) from rfl,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_integrable (Eventually.of_forall hf_nonneg),
      hf_int, ENNReal.ofReal_one]
  have hQ_dual : IsDualProbMeasure P α Q := by
    rw [isDualProbMeasure_iff]
    refine ⟨withDensity_absolutelyContinuous P _, ?_⟩
    filter_upwards [Measure.rnDeriv_withDensity P hf_enn] with ω hω
    rw [hω]
    exact ENNReal.ofReal_le_ofReal (hf_le ω)
  refine ⟨hQ_prob, hQ_dual, fun g _ ↦ ?_⟩
  rw [show Q = P.withDensity (fun ω ↦ ENNReal.ofReal (f ω)) from rfl,
    integral_withDensity_eq_integral_toReal_smul hf_enn hf_lt_top g]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf_nonneg ω), smul_eq_mul]

/-- Every `P`-integrable random variable is `Q`-integrable for any `Q ∈ 𝒫_α`. -/
theorem integrable_of_isDualProbMeasure {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hQ : IsDualProbMeasure P α Q)
    {X : Ω → ℝ} (hX : Integrable X P) : Integrable X Q := by
  rw [isDualProbMeasure_iff] at hQ
  rw [← Q.withDensity_rnDeriv_eq P hQ.1,
    integrable_withDensity_iff (Q.measurable_rnDeriv P) (Q.rnDeriv_lt_top P)]
  refine (hX.norm.const_mul (max α⁻¹ 0)).mono'
    ((hX.aestronglyMeasurable.mul ((Q.measurable_rnDeriv P).ennreal_toReal.aestronglyMeasurable)))
    ?_
  filter_upwards [hQ.2] with ω hω
  have habs : |(Q.rnDeriv P ω).toReal| = (Q.rnDeriv P ω).toReal :=
    abs_of_nonneg ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_mul, habs, mul_comm |X ω|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (X ω))
  by_cases hα : α⁻¹ ≤ 0
  · have h0 : ENNReal.ofReal α⁻¹ = 0 := ENNReal.ofReal_of_nonpos hα
    rw [h0, nonpos_iff_eq_zero] at hω
    simp [hω]
  · push Not at hα
    calc (Q.rnDeriv P ω).toReal ≤ (ENNReal.ofReal α⁻¹).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hω
      _ = α⁻¹ := ENNReal.toReal_ofReal hα.le
      _ ≤ max α⁻¹ 0 := le_max_left _ _

/-- Change-of-measure formula `E_Q[X] = E_P[(dQ/dP) * X]` for `Q ∈ 𝒫_α`. -/
theorem integral_eq_integral_rnDeriv_mul {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hQ : IsDualProbMeasure P α Q) (X : Ω → ℝ) :
    ∫ ω, X ω ∂Q = ∫ ω, (Q.rnDeriv P ω).toReal * X ω ∂P := by
  rw [isDualProbMeasure_iff] at hQ
  conv_lhs => rw [← Q.withDensity_rnDeriv_eq P hQ.1]
  rw [integral_withDensity_eq_integral_toReal_smul (Q.measurable_rnDeriv P)
    (Q.rnDeriv_lt_top P) X]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul]

/-- `L¹` domination `E_Q[|X|] ≤ α⁻¹ * E_P[|X|]` for `Q ∈ 𝒫_α` with `0 < α`. -/
theorem integral_abs_le_of_isDualProbMeasure {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hQ : IsDualProbMeasure P α Q) (hα : 0 < α)
    {X : Ω → ℝ} (hX : Integrable X P) :
    ∫ ω, |X ω| ∂Q ≤ α⁻¹ * ∫ ω, |X ω| ∂P := by
  rw [integral_eq_integral_rnDeriv_mul hQ (fun ω ↦ |X ω|), ← integral_const_mul]
  rw [isDualProbMeasure_iff] at hQ
  refine integral_mono_ae ?_ (hX.abs.const_mul α⁻¹) ?_
  · have h_abs_int : Integrable (fun ω ↦ |X ω|) Q :=
      (integrable_of_isDualProbMeasure (isDualProbMeasure_iff.mpr hQ) hX).abs
    rw [← Q.withDensity_rnDeriv_eq P hQ.1,
      integrable_withDensity_iff (Q.measurable_rnDeriv P) (Q.rnDeriv_lt_top P)] at h_abs_int
    refine h_abs_int.congr (Eventually.of_forall fun ω ↦ ?_)
    ring
  · filter_upwards [hQ.2] with ω hω
    have hle : (Q.rnDeriv P ω).toReal ≤ α⁻¹ := by
      calc (Q.rnDeriv P ω).toReal ≤ (ENNReal.ofReal α⁻¹).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hω
        _ = α⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.mpr hα.le)
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- The dual expectation set `{E_Q[-X] | Q ∈ 𝒫_α}` is nonempty for `α ∈ (0, 1)`. -/
theorem dualExpectationSet_nonempty {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (X : Ω → ℝ) :
    (dualExpectationSet P α X).Nonempty :=
  ⟨∫ ω, -X ω ∂P, mem_dualExpectationSet_iff.mpr
    ⟨P, inferInstance, self_isDualProbMeasure hα, rfl⟩⟩

/-- The dual expectation set `{E_Q[-X] | Q ∈ 𝒫_α}` is bounded above for `α ∈ (0, 1)` and
`X ∈ L¹(P)`. -/
theorem dualExpectationSet_bddAbove {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    BddAbove (dualExpectationSet P α X) := by
  refine ⟨α⁻¹ * ∫ ω, |X ω| ∂P, ?_⟩
  intro r hr
  rcases mem_dualExpectationSet_iff.mp hr with ⟨Q, hQprob, hQ, rfl⟩
  have hXQ : Integrable X Q := integrable_of_isDualProbMeasure hQ hX
  calc ∫ ω, -X ω ∂Q ≤ ∫ ω, |-X ω| ∂Q :=
        integral_mono hXQ.neg hXQ.neg.abs (fun ω ↦ le_abs_self _)
    _ = ∫ ω, |X ω| ∂Q := by simp [abs_neg]
    _ ≤ α⁻¹ * ∫ ω, |X ω| ∂P := integral_abs_le_of_isDualProbMeasure hQ hα.1 hX

end DualMeasures

section DiscreteKeyInequality

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma discrete_atom_measurable {X : Ω → ℝ} (hX : Measurable X) (y : ℝ) :
    MeasurableSet {ω | X ω = y} :=
  hX (measurableSet_singleton y)

omit [MeasurableSpace Ω] in
private lemma discrete_atom_pairwiseDisjoint {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x)
    (X : Ω → ℝ) :
    Pairwise fun i j : Fin N ↦ Disjoint {ω | X ω = x i} {ω | X ω = x j} := by
  intro i j hij
  rw [Set.disjoint_left]
  intro ω hωi hωj
  exact hij (hx.injective (hωi.symm.trans hωj))

private lemma discrete_sum_prob_eq_one {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {x : Fin N → ℝ} {X : Ω → ℝ} (hX : Measurable X) (hx : StrictMono x)
    (h_supp : ∀ᵐ ω ∂P, ∃ k : Fin N, X ω = x k) :
    ∑ k : Fin N, P.real {ω | X ω = x k} = 1 := by
  have hunion : (⋃ k : Fin N, {ω | X ω = x k}) = {ω | ∃ k : Fin N, X ω = x k} := by
    ext ω; simp
  have hmeas : MeasurableSet {ω | ∃ k : Fin N, X ω = x k} := by
    rw [← hunion]
    exact MeasurableSet.iUnion fun k ↦ discrete_atom_measurable hX (x k)
  have hnull : P ({ω | ∃ k : Fin N, X ω = x k}ᶜ) = 0 := ae_iff.mp h_supp
  rw [← measureReal_iUnion_fintype (discrete_atom_pairwiseDisjoint hx X)
    (fun k ↦ discrete_atom_measurable hX (x k)), hunion, Measure.real,
    (prob_compl_eq_zero_iff hmeas).mp hnull, ENNReal.toReal_one]

private lemma discrete_cdfRV_eq_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {x : Fin N → ℝ} {X : Ω → ℝ} (hX : Measurable X) (hx : StrictMono x)
    (h_supp : ∀ᵐ ω ∂P, ∃ k : Fin N, X ω = x k) (y : ℝ) :
    cdfRV P X y = ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ x k ≤ y),
      P.real {ω | X ω = x k} := by
  have heq : P {ω | X ω ≤ y} = P (⋃ k ∈ Finset.univ.filter (fun k : Fin N ↦ x k ≤ y),
      {ω | X ω = x k}) := by
    apply measure_congr
    filter_upwards [h_supp] with ω ⟨k, hk⟩
    simp only [Set.mem_ofPred_eq, hk, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    exact ⟨fun h ↦ ⟨k, h, rfl⟩, fun ⟨i, hi, hki⟩ ↦ hki ▸ hi⟩
  rw [cdfRV_apply, Measure.real, heq, ← Measure.real,
    measureReal_biUnion_finset (fun _ _ _ _ hij ↦ discrete_atom_pairwiseDisjoint hx X hij)
      (fun k _ ↦ discrete_atom_measurable hX (x k))]

private lemma discrete_cdfRV_atom {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {x : Fin N → ℝ} {X : Ω → ℝ} (hX : Measurable X) (hx : StrictMono x)
    (h_supp : ∀ᵐ ω ∂P, ∃ k : Fin N, X ω = x k) (j : Fin N) :
    cdfRV P X (x j) = ∑ k ∈ Finset.Iic j, P.real {ω | X ω = x k} := by
  rw [discrete_cdfRV_eq_sum hX hx h_supp]
  congr 1
  ext k
  simp [hx.le_iff_le]

private lemma discrete_cdfRV_lt_atom {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {x : Fin N → ℝ} {X : Ω → ℝ} (hX : Measurable X) (hx : StrictMono x)
    (h_supp : ∀ᵐ ω ∂P, ∃ k : Fin N, X ω = x k) (j : Fin N) {y : ℝ} (hy : y < x j) :
    cdfRV P X y ≤ ∑ k ∈ Finset.Iio j, P.real {ω | X ω = x k} := by
  rw [discrete_cdfRV_eq_sum hX hx h_supp]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ measureReal_nonneg)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  simp only [Finset.mem_Iio]
  exact hx.lt_iff_lt.mp (lt_of_le_of_lt hk hy)

private lemma discrete_upperQuantile_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {x : Fin N → ℝ} {X : Ω → ℝ} (hX : Measurable X) (hx : StrictMono x)
    (h_supp : ∀ᵐ ω ∂P, ∃ k : Fin N, X ω = x k) {j : Fin N} {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1)
    (h_lo : ∑ k ∈ Finset.Iio j, P.real {ω | X ω = x k} ≤ β)
    (h_hi : β < ∑ k ∈ Finset.Iic j, P.real {ω | X ω = x k}) :
    upperQuantile P β X = x j := by
  apply le_antisymm
  · apply upperQuantile_le_of_lt_cdfRV hX.aemeasurable hβ.1
    rwa [discrete_cdfRV_atom hX hx h_supp j]
  · by_contra hlt
    push Not at hlt
    obtain ⟨y, hy₁, hy₂⟩ := exists_between hlt
    have h1 : β < cdfRV P X y := lt_cdfRV_of_upperQuantile_lt hX.aemeasurable hβ.2 hy₁
    have h2 : cdfRV P X y ≤ β :=
      le_trans (discrete_cdfRV_lt_atom hX hx h_supp j hy₂) h_lo
    exact not_lt_of_ge h2 h1

private lemma discrete_exists_least_ge {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (hp_sum : ∑ k : Fin N, p k = 1) {α : ℝ} (hα : α < 1) :
    ∃ K : Fin N,
      (α ≤ ∑ k ∈ Finset.Iic K, p k) ∧
      (∀ j < K, ∑ k ∈ Finset.Iic j, p k < α) := by
  classical
  have hlast : ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ∈
      Finset.univ.filter (fun h : Fin N ↦ α ≤ ∑ k ∈ Finset.Iic h, p k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have huniv : Finset.Iic (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) = Finset.univ := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
      omega
    rw [huniv, hp_sum]
    exact hα.le
  let S := Finset.univ.filter (fun h : Fin N ↦ α ≤ ∑ k ∈ Finset.Iic h, p k)
  refine ⟨S.min' ⟨_, hlast⟩, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem S ⟨_, hlast⟩)).2
  · intro j hj
    by_contra hge
    push Not at hge
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩
    exact not_le_of_gt hj (Finset.min'_le S j hjS)

private lemma discrete_sum_Iio_lt {N : ℕ} {p : Fin N → ℝ} {α : ℝ} (hα : 0 < α)
    {K : Fin N} (hK_min : ∀ j < K, ∑ k ∈ Finset.Iic j, p k < α) :
    ∑ k ∈ Finset.Iio K, p k < α := by
  rcases Nat.eq_zero_or_pos K.val with h0 | hpos
  · have hemp : Finset.Iio K = ∅ := by
      ext k
      simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, Fin.lt_def]
      omega
    rw [hemp, Finset.sum_empty]
    exact hα
  · let j : Fin N := ⟨K.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) K.isLt⟩
    have hjK : j < K := by simp [j, Fin.lt_def]; omega
    have heq : Finset.Iio K = Finset.Iic j := by
      ext k
      simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, j]
      omega
    rw [heq]
    exact hK_min j hjK

private lemma discrete_es_algebra {N : ℕ} (x p : Fin N → ℝ) (K : Fin N) {α : ℝ} (hα : α ≠ 0) :
    α⁻¹ * ((∑ j ∈ Finset.Iio K, p j * (-x j)) +
      (α - ∑ j ∈ Finset.Iio K, p j) * (-x K)) =
    (∑ k ∈ Finset.Iio K, (x K - x k) * (p k / α)) - x K := by
  have hsum :
      (∑ j ∈ Finset.Iio K, p j * (-x j)) - (∑ j ∈ Finset.Iio K, p j) * (-x K) =
      ∑ k ∈ Finset.Iio K, (x K - x k) * p k := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  calc α⁻¹ * ((∑ j ∈ Finset.Iio K, p j * (-x j)) +
        (α - ∑ j ∈ Finset.Iio K, p j) * (-x K))
      = α⁻¹ * (((∑ j ∈ Finset.Iio K, p j * (-x j)) -
          (∑ j ∈ Finset.Iio K, p j) * (-x K)) + α * (-x K)) := by ring
    _ = α⁻¹ * ((∑ k ∈ Finset.Iio K, (x K - x k) * p k) + α * (-x K)) := by rw [hsum]
    _ = (∑ k ∈ Finset.Iio K, α⁻¹ * ((x K - x k) * p k)) + α⁻¹ * (α * (-x K)) := by
          rw [mul_add, Finset.mul_sum]
    _ = (∑ k ∈ Finset.Iio K, (x K - x k) * (p k / α)) - x K := by
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
          · field_simp

/-- Explicit formula (eq. (3)) for Expected Shortfall of a discrete random variable `X` taking
values `x 0 < ... < x (N - 1)` with positive probabilities `p k = P(X = x k)`, where `K` is the
least index satisfying `α ≤ ∑ k ≤ K, p k`. -/
theorem es_discrete_eq {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} {N : ℕ} {x : Fin N → ℝ}
    (hX : Measurable X) (hx : StrictMono x)
    (hp_pos : ∀ k : Fin N, 0 < P.real {ω | X ω = x k})
    (h_supp : ∀ᵐ ω ∂P, ∃ k : Fin N, X ω = x k)
    {K : Fin N}
    (hK_le : α ≤ ∑ k ∈ Finset.Iic K, P.real {ω | X ω = x k})
    (hK_min : ∀ j < K, ∑ k ∈ Finset.Iic j, P.real {ω | X ω = x k} < α) :
    es P α X =
      (∑ k ∈ Finset.Iio K, (x K - x k) * (P.real {ω | X ω = x k} / α)) - x K := by
  let p : Fin N → ℝ := fun k ↦ P.real {ω | X ω = x k}
  let a : Fin N → ℝ := fun j ↦ ∑ k ∈ Finset.Iio j, p k
  let b : Fin N → ℝ := fun j ↦ ∑ k ∈ Finset.Iic j, p k
  let I : Fin N → Set ℝ := fun j ↦ Set.Ioo 0 α ∩ Set.Ico (a j) (b j)
  have hab_step : ∀ j : Fin N, a j + p j = b j := fun j ↦ by
    simp only [a, b]
    rw [← Finset.sum_Iio_add_eq_sum_Iic]
  have ha_nonneg : ∀ j : Fin N, 0 ≤ a j := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hb_le_a_of_lt : ∀ {i j : Fin N}, i < j → b i ≤ a j := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hij))
      (fun _ _ _ ↦ measureReal_nonneg)
  have hI_meas : ∀ j : Fin N, MeasurableSet (I j) := fun _ ↦
    measurableSet_Ioo.inter measurableSet_Ico
  have hI_disj : Pairwise fun i j : Fin N ↦ Disjoint (I i) (I j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro β hβi hβj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact not_lt_of_ge (le_trans (hb_le_a_of_lt hlt) hβj.2.1) hβi.2.2
    · exact not_lt_of_ge (le_trans (hb_le_a_of_lt hgt) hβi.2.1) hβj.2.2
  have hI_union : (⋃ j ∈ Finset.Iic K, I j) = Set.Ioo 0 α := by
    ext β
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_Iic, I, Set.mem_inter_iff, Set.mem_Ico]
    refine ⟨fun ⟨_, _, hβ, _⟩ ↦ hβ, fun hβ ↦ ?_⟩
    have hK_mem : K ∈ Finset.univ.filter (fun j : Fin N ↦ β < b j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le hβ.2 hK_le
    let S := Finset.univ.filter (fun j : Fin N ↦ β < b j)
    let j := S.min' ⟨K, hK_mem⟩
    have hj_mem : j ∈ S := Finset.min'_mem S ⟨K, hK_mem⟩
    have hjK : j ≤ K := Finset.min'_le S K hK_mem
    have hj_hi : β < b j := (Finset.mem_filter.mp hj_mem).2
    have hj_lo : a j ≤ β := by
      rcases Nat.eq_zero_or_pos j.val with h0 | hpos
      · have ha0 : a j = 0 := by
          have hemp : Finset.Iio j = ∅ := by
            ext k; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, Fin.lt_def]; omega
          simp [a, hemp]
        rw [ha0]
        exact hβ.1.le
      · let i : Fin N := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
        have hij : i < j := by simp [i, Fin.lt_def]; omega
        have hai : a j = b i := by
          simp only [a, b]
          congr 1
          ext k; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, i]; omega
        rw [hai]
        by_contra hgt
        push Not at hgt
        exact not_le_of_gt hij (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩))
    exact ⟨j, hjK, hβ, hj_lo, hj_hi⟩
  have hI_vol_lt : ∀ j ∈ Finset.Iio K, volume.real (I j) = p j := by
    intro j hj
    have hbj : b j < α := hK_min j (Finset.mem_Iio.mp hj)
    have hdiff : volume (I j) = volume (Set.Ioo (a j) (b j)) := by
      have hsub1 : Set.Ioo (a j) (b j) ⊆ I j := by
        intro β hβ
        exact ⟨⟨lt_of_le_of_lt (ha_nonneg j) hβ.1, lt_trans hβ.2 hbj⟩, hβ.1.le, hβ.2⟩
      have hsub2 : I j ⊆ Set.Ioo (a j) (b j) ∪ {a j} := by
        intro β ⟨_, hβ1, hβ2⟩
        rcases eq_or_lt_of_le hβ1 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hlt, hβ2⟩
      apply le_antisymm
      · calc volume (I j) ≤ volume (Set.Ioo (a j) (b j) ∪ {a j}) := measure_mono hsub2
          _ ≤ volume (Set.Ioo (a j) (b j)) + volume ({a j} : Set ℝ) := measure_union_le _ _
          _ = volume (Set.Ioo (a j) (b j)) := by simp
      · exact measure_mono hsub1
    rw [Measure.real, hdiff, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (by linarith [hab_step j, hp_pos j]))]
    linarith [hab_step j]
  have hI_vol_K : volume.real (I K) = α - a K := by
    have haK : a K < α := discrete_sum_Iio_lt hα.1 hK_min
    have hdiff : volume (I K) = volume (Set.Ioo (a K) α) := by
      have hsub1 : Set.Ioo (a K) α ⊆ I K := by
        intro β hβ
        exact ⟨⟨lt_of_le_of_lt (ha_nonneg K) hβ.1, hβ.2⟩, hβ.1.le, lt_of_lt_of_le hβ.2 hK_le⟩
      have hsub2 : I K ⊆ Set.Ioo (a K) α ∪ {a K} := by
        intro β ⟨hβ0, hβ1, _⟩
        rcases eq_or_lt_of_le hβ1 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hlt, hβ0.2⟩
      apply le_antisymm
      · calc volume (I K) ≤ volume (Set.Ioo (a K) α ∪ {a K}) := measure_mono hsub2
          _ ≤ volume (Set.Ioo (a K) α) + volume ({a K} : Set ℝ) := measure_union_le _ _
          _ = volume (Set.Ioo (a K) α) := by simp
      · exact measure_mono hsub1
    rw [Measure.real, hdiff, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr haK.le)]
  have h_congr : ∀ j : Fin N, EqOn (fun β ↦ vaR P β X) (fun _ ↦ -x j) (I j) := by
    intro j β hβ
    dsimp only
    have hβ01 : β ∈ Set.Ioo 0 1 := ⟨hβ.1.1, lt_trans hβ.1.2 hα.2⟩
    rw [vaR_apply, discrete_upperQuantile_eq hX hx h_supp hβ01 hβ.2.1 hβ.2.2]
  have h_int_piece : ∀ j ∈ Finset.Iic K, ∫ β in I j, vaR P β X = volume.real (I j) * (-x j) := by
    intro j _
    rw [setIntegral_congr_fun (hI_meas j) (h_congr j), setIntegral_const, smul_eq_mul]
  have hint_union :
      ∫ β in ⋃ j ∈ Finset.Iic K, I j, vaR P β X =
      ∑ j ∈ Finset.Iic K, ∫ β in I j, vaR P β X := by
    refine integral_biUnion_finset (Finset.Iic K) (fun _ _ ↦ hI_meas _)
      (fun _ _ _ _ hij ↦ hI_disj hij) (fun j _ ↦ ?_)
    have hfin : volume (I j) < ∞ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by simp)
    exact (integrableOn_const (C := -x j) (hs := hfin.ne)).congr_fun (h_congr j).symm (hI_meas j)
  rw [es_apply, ← hI_union, hint_union, ← Finset.sum_Iio_add_eq_sum_Iic,
    h_int_piece K (Finset.mem_Iic.mpr le_rfl), hI_vol_K]
  have hsum_lt :
      ∑ j ∈ Finset.Iio K, ∫ β in I j, vaR P β X = ∑ j ∈ Finset.Iio K, p j * (-x j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [h_int_piece j (Finset.mem_Iic.mpr (le_of_lt (Finset.mem_Iio.mp hj))), hI_vol_lt j hj]
  rw [hsum_lt]
  exact discrete_es_algebra x p K hα.1.ne'

private lemma discrete_integral_comp {Q : Measure Ω} [IsProbabilityMeasure Q]
    {N : ℕ} {x : Fin N → ℝ} {X : Ω → ℝ} (hX : Measurable X) (hx : StrictMono x)
    (h_supp : ∀ᵐ ω ∂Q, ∃ k : Fin N, X ω = x k) (g : ℝ → ℝ) :
    ∫ ω, g (X ω) ∂Q = ∑ k : Fin N, Q.real {ω | X ω = x k} * g (x k) := by
  let A : Fin N → Set Ω := fun k ↦ {ω | X ω = x k}
  have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin N)), A k) = {ω | ∃ k : Fin N, X ω = x k} := by
    ext ω; simp [A]
  have hcongr : ∀ k : Fin N, EqOn (fun ω ↦ g (X ω)) (fun _ ↦ g (x k)) (A k) := by
    intro k ω hω
    dsimp only [A] at hω ⊢
    rw [hω]
  have huniv_eq :
      ∫ ω, g (X ω) ∂Q = ∫ ω in ⋃ k ∈ (Finset.univ : Finset (Fin N)), A k, g (X ω) ∂Q := by
    rw [← setIntegral_univ, hunion]
    refine setIntegral_congr_set ?_
    exact (ae_eq_univ.mpr (ae_iff.mp h_supp)).symm
  rw [huniv_eq, integral_biUnion_finset Finset.univ
    (fun k _ ↦ discrete_atom_measurable hX (x k))
    (fun _ _ _ _ hij ↦ discrete_atom_pairwiseDisjoint hx X hij)
    (fun k _ ↦ (integrableOn_const (C := g (x k))).congr_fun
      (hcongr k).symm (discrete_atom_measurable hX (x k)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_congr_fun (discrete_atom_measurable hX (x k)) (hcongr k),
    setIntegral_const, smul_eq_mul]

private lemma discrete_dual_atom_le {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hQ : IsDualProbMeasure P α Q) {X : Ω → ℝ} (hX : Measurable X) (y : ℝ) :
    Q.real {ω | X ω = y} ≤ P.real {ω | X ω = y} / α := by
  rw [isDualProbMeasure_iff] at hQ
  have hA : MeasurableSet {ω | X ω = y} := discrete_atom_measurable hX y
  have hQA : Q {ω | X ω = y} ≤ ENNReal.ofReal α⁻¹ * P {ω | X ω = y} := by
    calc Q {ω | X ω = y} = (P.withDensity (Q.rnDeriv P)) {ω | X ω = y} := by
          rw [Q.withDensity_rnDeriv_eq P hQ.1]
      _ = ∫⁻ ω in {ω | X ω = y}, Q.rnDeriv P ω ∂P := withDensity_apply _ hA
      _ ≤ ∫⁻ _ in {ω | X ω = y}, ENNReal.ofReal α⁻¹ ∂P :=
          setLIntegral_mono_ae' hA (by filter_upwards [hQ.2] with ω hω _ using hω)
      _ = ENNReal.ofReal α⁻¹ * P {ω | X ω = y} := setLIntegral_const _ _
  calc Q.real {ω | X ω = y} = (Q {ω | X ω = y}).toReal := rfl
    _ ≤ (ENNReal.ofReal α⁻¹ * P {ω | X ω = y}).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)) hQA
    _ = α⁻¹ * P.real {ω | X ω = y} := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hα.1.le), Measure.real]
    _ = P.real {ω | X ω = y} / α := by ring

private lemma discrete_sum_split {N : ℕ} (f : Fin N → ℝ) (K : Fin N) :
    ∑ k : Fin N, f k =
      (∑ k ∈ Finset.Iio K, f k) + f K + (∑ k ∈ Finset.Ioi K, f k) := by
  have huniv : Finset.Iic K ∪ Finset.Ioi K = Finset.univ := by
    ext k
    simp [le_or_gt]
  rw [← huniv,
    Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      not_lt_of_ge (Finset.mem_Iic.mp hk1) (Finset.mem_Ioi.mp hk2)),
    ← Finset.sum_Iio_add_eq_sum_Iic]

/-- Proposition 2, Step 1(a): if `X` is a discrete random variable with `ES_α(X) ≤ 0`, then
`E_Q[X] ≥ 0` for every dual probability measure `Q ∈ 𝒫_α`. -/
theorem key_inequality_discrete_nonpos {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX_disc : IsDiscreteRV P X)
    (hes : es P α X ≤ 0) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQ : IsDualProbMeasure P α Q) :
    0 ≤ ∫ ω, X ω ∂Q := by
  rcases isDiscreteRV_iff.mp hX_disc with ⟨N, x, hN, hX, hx, hp_pos, h_supp⟩
  let p : Fin N → ℝ := fun k ↦ P.real {ω | X ω = x k}
  let q : Fin N → ℝ := fun k ↦ Q.real {ω | X ω = x k}
  obtain ⟨K, hK_le, hK_min⟩ :=
    discrete_exists_least_ge hN p (discrete_sum_prob_eq_one hX hx h_supp) hα.2
  have h_supp_Q : ∀ᵐ ω ∂Q, ∃ k : Fin N, X ω = x k :=
    ae_iff.mpr ((isDualProbMeasure_iff.mp hQ).1 (ae_iff.mp h_supp))
  have hq_sum : ∑ k : Fin N, q k = 1 := discrete_sum_prob_eq_one hX hx h_supp_Q
  have hqK : q K = 1 - (∑ k ∈ Finset.Iio K, q k) - (∑ k ∈ Finset.Ioi K, q k) := by
    have hsp := discrete_sum_split q K
    linarith
  have hEQ : ∫ ω, X ω ∂Q =
      x K - (∑ k ∈ Finset.Iio K, (x K - x k) * q k) +
        (∑ k ∈ Finset.Ioi K, (x k - x K) * q k) := by
    have hid : (fun ω ↦ X ω) = (fun ω ↦ id (X ω)) := rfl
    rw [hid, discrete_integral_comp hX hx h_supp_Q id]
    simp only [id_eq]
    rw [discrete_sum_split (fun k ↦ q k * x k) K, hqK]
    have h1 : ∑ k ∈ Finset.Iio K, q k * x k - (∑ k ∈ Finset.Iio K, q k) * x K =
        -(∑ k ∈ Finset.Iio K, (x K - x k) * q k) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have h2 : ∑ k ∈ Finset.Ioi K, q k * x k - (∑ k ∈ Finset.Ioi K, q k) * x K =
        ∑ k ∈ Finset.Ioi K, (x k - x K) * q k := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hdist : (1 - (∑ k ∈ Finset.Iio K, q k) - (∑ k ∈ Finset.Ioi K, q k)) * x K =
        x K - (∑ k ∈ Finset.Iio K, q k) * x K - (∑ k ∈ Finset.Ioi K, q k) * x K := by ring
    linarith
  have h_lo_sum :
      ∑ k ∈ Finset.Iio K, (x K - x k) * q k ≤
      ∑ k ∈ Finset.Iio K, (x K - x k) * (p k / α) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hxk : 0 ≤ x K - x k := sub_nonneg.mpr (hx (Finset.mem_Iio.mp hk)).le
    exact mul_le_mul_of_nonneg_left (discrete_dual_atom_le hα hQ hX (x k)) hxk
  have h_hi_sum : 0 ≤ ∑ k ∈ Finset.Ioi K, (x k - x K) * q k := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hxk : 0 ≤ x k - x K := sub_nonneg.mpr (hx (Finset.mem_Ioi.mp hk)).le
    exact mul_nonneg hxk measureReal_nonneg
  have hes_eq := es_discrete_eq hα hX hx hp_pos h_supp hK_le hK_min
  linarith

/-- Proposition 2, Step 1(b): if `X` is a discrete random variable with `ES_α(X) > 0`, then there
exists a dual probability measure `Q ∈ 𝒫_α` such that `E_Q[X] < 0`. -/
theorem key_inequality_discrete_pos {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX_disc : IsDiscreteRV P X)
    (hes : 0 < es P α X) :
    ∃ (Q : Measure Ω), IsProbabilityMeasure Q ∧ IsDualProbMeasure P α Q ∧
      ∫ ω, X ω ∂Q < 0 := by
  rcases isDiscreteRV_iff.mp hX_disc with ⟨N, x, hN, hX, hx, hp_pos, h_supp⟩
  let p : Fin N → ℝ := fun k ↦ P.real {ω | X ω = x k}
  obtain ⟨K, hK_le, hK_min⟩ :=
    discrete_exists_least_ge hN p (discrete_sum_prob_eq_one hX hx h_supp) hα.2
  let cK : ℝ := (α - ∑ k ∈ Finset.Iio K, p k) / (α * p K)
  let φ : ℝ → ℝ := fun y ↦ if y < x K then α⁻¹ else if y = x K then cK else 0
  let f : Ω → ℝ := fun ω ↦ φ (X ω)
  have hαpK : 0 < α * p K := mul_pos hα.1 (hp_pos K)
  have hrem_nonneg : 0 ≤ α - ∑ k ∈ Finset.Iio K, p k :=
    sub_nonneg.mpr (discrete_sum_Iio_lt hα.1 hK_min).le
  have hrem_le : α - ∑ k ∈ Finset.Iio K, p k ≤ p K := by
    have hstep : (∑ k ∈ Finset.Iio K, p k) + p K = ∑ k ∈ Finset.Iic K, p k :=
      Finset.sum_Iio_add_eq_sum_Iic K
    linarith
  have hcK_nonneg : 0 ≤ cK := div_nonneg hrem_nonneg hαpK.le
  have hcK_le : cK ≤ α⁻¹ := by
    calc cK = (α - ∑ k ∈ Finset.Iio K, p k) / (α * p K) := rfl
      _ ≤ p K / (α * p K) := div_le_div_of_nonneg_right hrem_le hαpK.le
      _ = α⁻¹ := by field_simp [hα.1.ne', (hp_pos K).ne']; exact div_self (hp_pos K).ne'
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurableSet_Iio) measurable_const
      (Measurable.ite (measurableSet_singleton (x K)) measurable_const measurable_const)
  have hf_meas : Measurable f := hφ_meas.comp hX
  have hf_nonneg : ∀ ω, 0 ≤ f ω := by
    intro ω
    dsimp only [f, φ]
    split_ifs
    · exact inv_nonneg.mpr hα.1.le
    · exact hcK_nonneg
    · exact le_rfl
  have hf_le : ∀ ω, f ω ≤ α⁻¹ := by
    intro ω
    dsimp only [f, φ]
    split_ifs
    · exact le_rfl
    · exact hcK_le
    · exact inv_nonneg.mpr hα.1.le
  have hφ_lt : ∀ k ∈ Finset.Iio K, φ (x k) = α⁻¹ := by
    intro k hk
    exact ite_eq_left_iff.mpr fun h ↦ absurd (hx (Finset.mem_Iio.mp hk)) h
  have hφ_eq : φ (x K) = cK := by
    simp [φ]
  have hφ_gt : ∀ k ∈ Finset.Ioi K, φ (x k) = 0 := by
    intro k hk
    have hlt : x K < x k := hx (Finset.mem_Ioi.mp hk)
    simp [φ, not_lt_of_gt hlt, ne_of_gt hlt]
  have hpKcK : p K * cK = (α - ∑ k ∈ Finset.Iio K, p k) * α⁻¹ := by
    dsimp only [cK]
    field_simp [hα.1.ne', (hp_pos K).ne']
    exact mul_div_cancel_left₀ _ (hp_pos K).ne'
  have hf_int : ∫ ω, f ω ∂P = 1 := by
    rw [discrete_integral_comp hX hx h_supp φ,
      discrete_sum_split (fun k ↦ p k * φ (x k)) K]
    have hs1 : ∑ k ∈ Finset.Iio K, p k * φ (x k) = (∑ k ∈ Finset.Iio K, p k) * α⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hφ_lt k hk]
    have hs3 : ∑ k ∈ Finset.Ioi K, p k * φ (x k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hφ_gt k hk, mul_zero]
    rw [hs1, hφ_eq, hpKcK, hs3]
    have htot : (∑ k ∈ Finset.Iio K, p k) * α⁻¹ + (α - ∑ k ∈ Finset.Iio K, p k) * α⁻¹ + 0 =
        α * α⁻¹ := by ring
    rw [htot, mul_inv_cancel₀ hα.1.ne']
  obtain ⟨hQ_prob, hQ_dual, hQ_exp⟩ := withDensity_isDualProbMeasure hf_meas hf_nonneg hf_le hf_int
  refine ⟨P.withDensity (fun ω ↦ ENNReal.ofReal (f ω)), hQ_prob, hQ_dual, ?_⟩
  have hX_int : Integrable X P := by
    refine Integrable.of_bound hX.aestronglyMeasurable (∑ k : Fin N, |x k|) ?_
    filter_upwards [h_supp] with ω ⟨k, hk⟩
    rw [hk, Real.norm_eq_abs]
    exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ k)
  rw [hQ_exp X hX_int]
  have hprod : (fun ω ↦ f ω * X ω) = (fun ω ↦ (fun y ↦ φ y * y) (X ω)) := rfl
  rw [hprod, discrete_integral_comp hX hx h_supp (fun y ↦ φ y * y),
    discrete_sum_split (fun k ↦ p k * (φ (x k) * x k)) K]
  have hs1 : ∑ k ∈ Finset.Iio K, p k * (φ (x k) * x k) =
      -(α⁻¹ * ∑ k ∈ Finset.Iio K, p k * (-x k)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hφ_lt k hk]
    ring
  have hs2 : p K * (φ (x K) * x K) =
      -(α⁻¹ * ((α - ∑ k ∈ Finset.Iio K, p k) * (-x K))) := by
    rw [hφ_eq]
    have : p K * (cK * x K) = (p K * cK) * x K := by ring
    rw [this, hpKcK]
    ring
  have hs3 : ∑ k ∈ Finset.Ioi K, p k * (φ (x k) * x k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hφ_gt k hk]; ring
  rw [hs1, hs2, hs3, add_zero, ← neg_add, ← mul_add,
    discrete_es_algebra x p K hα.1.ne', ← es_discrete_eq hα hX hx hp_pos h_supp hK_le hK_min]
  linarith

end DiscreteKeyInequality

section DiscreteApprox

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Proposition 2, Step 2 (uniform discrete upper approximation): every bounded measurable random
variable `X` admits a discrete random variable `X'` satisfying `X ≤ X' ≤ X + ε` everywhere. -/
theorem exists_discrete_approx_above {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {a b : ℝ}
    (hXa : ∀ ω, a ≤ X ω) (hXb : ∀ ω, X ω ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ X' : Ω → ℝ, IsDiscreteRV P X' ∧ (∀ ω, X ω ≤ X' ω) ∧ (∀ ω, X' ω ≤ X ω + ε) := by
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have huniv : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
    have h1 : P Set.univ = 1 := measure_univ
    rw [huniv, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  have hab : a ≤ b := le_trans (hXa ω₀) (hXb ω₀)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨fun _ ↦ a, isDiscreteRV_iff.mpr ?_,
      fun ω ↦ show X ω ≤ a from hXb ω,
      fun ω ↦ show a ≤ X ω + ε by linarith [hXa ω]⟩
    refine ⟨1, fun _ ↦ a, zero_lt_one, measurable_const, fun i j hij ↦ by omega,
      fun _ ↦ ?_, Eventually.of_forall fun _ ↦ ⟨0, rfl⟩⟩
    have huniv : {ω : Ω | (a : ℝ) = a} = Set.univ := by ext ω; simp
    rw [huniv]
    simp [Measure.real]
  · obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / ε)
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    have hM_real : 0 < (M : ℝ) := lt_trans (div_pos hba_pos hε) hM_gt
    have hM : 0 < M := Nat.cast_pos.mp hM_real
    have hMε : b - a < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_gt
    let δ : ℝ := (b - a) / (M : ℝ)
    have hδ_pos : 0 < δ := div_pos hba_pos hM_real
    have hδ_lt : δ < ε := (div_lt_iff₀ hM_real).mpr (by linarith)
    let y : Fin M → ℝ := fun j ↦ a + ((j.val : ℝ) + 1) * δ
    have hy_mono : StrictMono y := by
      intro i j hij
      dsimp only [y]
      have hij' : ((i.val : ℝ) + 1) < ((j.val : ℝ) + 1) := by
        exact_mod_cast Nat.succ_lt_succ hij
      exact add_lt_add_right (mul_lt_mul_of_pos_right hij' hδ_pos) a
    let toFin : ℕ → Fin M := fun n ↦
      ⟨min n (M - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM zero_lt_one)⟩
    let bin : Ω → Fin M := fun ω ↦ toFin (Nat.floor ((X ω - a) / δ))
    have hfl_mono : Monotone (fun z : ℝ ↦ Nat.floor ((z - a) / δ)) := fun u v huv ↦
      Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right huv a) hδ_pos.le)
    have hbin_meas : Measurable bin :=
      (measurable_of_countable toFin).comp (hfl_mono.measurable.comp hX)
    let X' : Ω → ℝ := fun ω ↦ y (bin ω)
    have hX'_meas : Measurable X' := (measurable_of_countable y).comp hbin_meas
    have hX'_bounds : ∀ ω, X ω ≤ X' ω ∧ X' ω ≤ X ω + ε := by
      intro ω
      dsimp only [X', y, bin, toFin]
      rcases le_or_gt ⌊(X ω - a) / δ⌋₊ (M - 1) with hle | hgt
      · rw [Nat.min_eq_left hle]
        have hnonneg : 0 ≤ (X ω - a) / δ :=
          div_nonneg (sub_nonneg.mpr (hXa ω)) hδ_pos.le
        have hfl_le : (⌊(X ω - a) / δ⌋₊ : ℝ) ≤ (X ω - a) / δ := Nat.floor_le hnonneg
        have hfl_gt : (X ω - a) / δ < (⌊(X ω - a) / δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 : (⌊(X ω - a) / δ⌋₊ : ℝ) * δ ≤ X ω - a := (le_div_iff₀ hδ_pos).mp hfl_le
        have h2 : X ω - a < ((⌊(X ω - a) / δ⌋₊ : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp hfl_gt
        refine ⟨by linarith, by linarith⟩
      · rw [Nat.min_eq_right hgt.le]
        have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
          have : (M - 1) + 1 = M := Nat.sub_add_cancel hM
          exact_mod_cast this
        have hMδ : (M : ℝ) * δ = b - a := mul_div_cancel₀ _ hM_real.ne'
        have hM_le_fl : M ≤ ⌊(X ω - a) / δ⌋₊ := by omega
        have hM_le_real : (M : ℝ) ≤ (X ω - a) / δ :=
          le_trans (Nat.cast_le.mpr hM_le_fl)
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr (hXa ω)) hδ_pos.le))
        have hba_le : b - a ≤ X ω - a := by
          rw [← hMδ]
          exact (le_div_iff₀ hδ_pos).mp hM_le_real
        rw [hM1, hMδ]
        refine ⟨by linarith [hXb ω], by linarith [hba_le, hε]⟩
    have hbin_sum : ∑ j : Fin M, P.real {ω | bin ω = j} = 1 := by
      have hunion : (⋃ j : Fin M, {ω | bin ω = j}) = Set.univ := by ext ω; simp
      have hdisj : Pairwise fun i j : Fin M ↦ Disjoint {ω | bin ω = i} {ω | bin ω = j} := by
        intro i j hij
        rw [Set.disjoint_left]
        intro ω hωi hωj
        exact hij (hωi.symm.trans hωj)
      rw [← measureReal_iUnion_fintype hdisj (fun j ↦ hbin_meas (measurableSet_singleton j)),
        hunion]
      simp [Measure.real]
    let S : Finset (Fin M) := Finset.univ.filter (fun j : Fin M ↦ 0 < P.real {ω | bin ω = j})
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∀ j : Fin M, P.real {ω | bin ω = j} = 0 := by
        intro j
        have hnot : j ∉ S := by simp [hempty]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot measureReal_nonneg
      simp [hzero] at hbin_sum
    let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
    let x : Fin S.card → ℝ := fun k ↦ y (e k).1
    have hx_mono : StrictMono x := fun i j hij ↦ hy_mono (e.strictMono hij)
    have h_supp' : ∀ᵐ ω ∂P, ∃ k : Fin S.card, X' ω = x k := by
      let Sc : Finset (Fin M) := Finset.univ.filter (fun j : Fin M ↦ j ∉ S)
      have hnull : P {ω | bin ω ∉ S} = 0 := by
        have hsub : {ω | bin ω ∉ S} = ⋃ j ∈ (Sc : Set (Fin M)), {ω | bin ω = j} := by
          ext ω; simp [Sc]
        rw [hsub, measure_biUnion_null_iff (Finset.countable_toSet Sc)]
        intro j hj
        simp only [Finset.mem_coe, Sc, Finset.mem_filter, Finset.mem_univ, true_and, S,
          not_lt] at hj
        exact (measureReal_eq_zero_iff).mp (le_antisymm hj measureReal_nonneg)
      have hae : ∀ᵐ ω ∂P, bin ω ∈ S := ae_iff.mpr hnull
      filter_upwards [hae] with ω hω
      refine ⟨e.symm ⟨bin ω, hω⟩, ?_⟩
      dsimp only [X', x]
      rw [OrderIso.apply_symm_apply]
    refine ⟨X', isDiscreteRV_iff.mpr ?_, fun ω ↦ (hX'_bounds ω).1, fun ω ↦ (hX'_bounds ω).2⟩
    refine ⟨S.card, x, Finset.card_pos.mpr hS_ne, hX'_meas, hx_mono, fun k ↦ ?_, h_supp'⟩
    have hatom : {ω | X' ω = x k} = {ω | bin ω = (e k).1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, X', x, hy_mono.injective.eq_iff]
    rw [hatom]
    exact (Finset.mem_filter.mp (e k).2).2

end DiscreteApprox

end

end Papers.arxiv_2306_14506
