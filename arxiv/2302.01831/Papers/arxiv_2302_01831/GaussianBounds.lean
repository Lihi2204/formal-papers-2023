module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Marie-Laure Martin,
   "Trade-off between predictive performance and FDR control for high-dimensional Gaussian model
   selection", arXiv:2302.01831, https://arxiv.org/abs/2302.01831. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01831.Model
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.GaussianTail.LatticeCoverage
import PaperLib.Probability.GaussianTail.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Explicit Gaussian and Chi-Squared Bounds for Nested Model Selection FDR

This module formalizes under standard Lean axioms the standard normal and chi-squared cumulative
distribution function wrappers, the explicit recursive lower-bound factors and chi-squared
upper-bound factors for the data-dependent selection probabilities `Q_r(K, β*, σ²)`, the general
FDR lower and upper bound functions `b(K, β*, σ²)` and `B(K, β*, σ²)` together with their
data-driven `m̂(4)` plug-in instantiation for hyperparameter calibration, the disjoint-event
recurrence for independent nonnegative variables, Kschischang's complementary error function
inequalities, the Laurent–Massart chi-squared exponential tail inequality, and the resulting
non-asymptotic exponential and large-`K` bounds from Perrine Lacroix and Marie-Laure Martin,
*Trade-off between predictive performance and FDR control for high-dimensional Gaussian model
selection* (`arXiv:2302.01831`, `Revision_ArXiv.tex`).

## Main declarations

- `stdNormalCDF`, `chiSqCDF`: standard normal CDF `Φ` and chi-squared CDF `F_{χ²(k)}`, with
  Gaussian square tail and shell probability formulas `probReal_sq_gt_of_hasLaw_gaussianReal` and
  `probReal_sq_Ioc_of_hasLaw_gaussianReal`, plus `one_sub_chiSqCDF_eq_measureReal_Ioi`.
- `lowerG`, `lowerH`, `lowerF`, `upperFNoiseMax`, `upperFSignalMax`, `upperF`, `fdrLowerBound`,
  `fdrUpperBound`, `estimatedFDRUpperBound`, `algoCalibratedSetI1`, `algoCalibrateKGrid`: explicit
  CDF-based quantities `G_l`, `H_l`, `f̲_l`, `f̅_r`, `b`, `B`, and data-driven plug-in calibration.
- `recurrenceLowerEvent`, `recurrenceLowerBound`, `recurrenceLowerEvent_disjoint`,
  `recurrenceLowerEvent_subset`, `prob_recurrenceLower_le`, `lowerF_le_termQ`, `termQ_le_upperF`:
  inductive disjoint-event lower bound and two-sided bounds `f̲_r ≤ Q_r ≤ f̅_r`.
- `erfc_eq_two_mul_one_sub_cdf_half`, `kschischang_erfc_lower`, `kschischang_erfc_upper`,
  `kschischang_le_lowerF`: Kschischang's `erfc` bounds and noise-free lower bound on `f̲_r`.
- `laurent_massart_chiSquaredMeasure_ge`, `laurent_massart_chiSquaredMeasure`,
  `laurent_massart_of_hasLaw_chiSquared`, `upperF_le_exp_sub_modelDim`, `upperF_le_exp_noise`,
  `upperF_le_exp_signal_tight`, `upperF_le_exp_signal`, `tendsto_lowerF_atTop`,
  `tendsto_upperF_atTop`: Laurent–Massart exponential bounds and `K → +∞` limits.

## Source correspondence

-  and  (Eq. (3.4)): `stdNormalCDF`, `stdNormalCDF_def`,
  `stdNormalCDF_nonneg`, `stdNormalCDF_pos`, `stdNormalCDF_lt_one`, `stdNormalCDF_le_one`,
  `strictMono_stdNormalCDF`, `monotone_stdNormalCDF`, `tendsto_stdNormalCDF_atTop`,
  `tendsto_stdNormalCDF_atBot`, `stdNormalCDF_neg`, `one_sub_stdNormalCDF_eq_erfc_div_two`,
  `chiSqCDF`, `chiSqCDF_def`, `chiSqCDF_nonneg`, `chiSqCDF_le_one`, `monotone_chiSqCDF`,
  `tendsto_chiSqCDF_atTop`, `tendsto_chiSqCDF_atBot`, `one_sub_chiSqCDF_eq_measureReal_Ioi`,
  `lowerG`, `lowerG_def`, `lowerG_of_le_modelDim`, `lowerG_of_modelDim_lt`, `lowerG_pos`,
  `lowerG_nonneg`, `lowerH`, `lowerH_def`, `lowerH_of_le_modelDim`, `lowerH_of_modelDim_lt`,
  `lowerH_nonneg`, `lowerF`, `lowerF_zero`, `lowerF_one`, `lowerF_add_two`, `lowerF_succ`,
  `lowerF_of_two_le`, `lowerF_pos`, `lowerF_nonneg`, `lowerG_le_lowerF`, `upperFNoiseMax`,
  `upperFNoiseMax_def`, `upperFSignalMax`, `upperFSignalMax_def`, `upperF`, `upperF_def`,
  `upperF_nonneg`, `upperF_le_one`, `upperF_eq_max_sup'`, `upperF_of_modelDim_eq_zero`,
  `upperF_le_one_sub_chiSqCDF_noise`, `upperF_le_one_sub_chiSqCDF_signal`, `fdrLowerBound`,
  `fdrLowerBound_def`, `fdrUpperBound`, `fdrUpperBound_def`.
-  and  (Algorithm 1): `estimatedFDRUpperBound`,
  `estimatedFDRUpperBound_def`, `algoCalibratedSetI1`, `algoCalibratedSetI1_def`,
  `mem_algoCalibratedSetI1_iff`, `algoCalibrateKGrid`, `algoCalibrateKGrid_def`,
  `algoCalibrateKGrid_of_inter_nonempty`, `algoCalibrateKGrid_of_inter_empty`.
- ,  (Eq. (6.2)), and
   (Eq. (6.6)): `probReal_sq_gt_of_hasLaw_gaussianReal`,
  `probReal_sq_Ioc_of_hasLaw_gaussianReal`, `recurrenceLowerEvent`, `recurrenceLowerEvent_zero`,
  `recurrenceLowerEvent_one`, `recurrenceLowerEvent_add_two`, `recurrenceLowerEvent_succ`,
  `recurrenceLowerBound`, `recurrenceLowerBound_zero`, `recurrenceLowerBound_one`,
  `recurrenceLowerBound_add_two`, `recurrenceLowerEvent_disjoint`, `recurrenceLowerEvent_subset`,
  `prob_recurrenceLower_le`, `lowerF_le_termQ`, `termQ_le_upperF`.
-  and  (Eq. (6.7)): `erfc_eq_two_mul_one_sub_cdf_half`,
  `kschischang_erfc_lower`, `kschischang_erfc_upper`, `kschischang_le_lowerF`.
- ,  (Eq. (6.9)),
  (Eq. (6.10)), and  (Eq. (6.11)): `laurent_massart_chiSquaredMeasure_ge`,
  `laurent_massart_chiSquaredMeasure`, `laurent_massart_of_hasLaw_chiSquared`,
  `upperF_le_exp_sub_modelDim`, `upperF_le_exp_noise`, `upperF_le_exp_signal_tight`,
  `upperF_le_exp_signal`, `tendsto_lowerG_atTop`, `tendsto_lowerH_atTop`, `tendsto_lowerF_atTop`,
  `tendsto_upperF_atTop`.

## Formalization Notes

- None in the scope of this module.
-/

public section

open MeasureTheory Matrix WithLp Module Submodule ProbabilityTheory Filter Set
open scoped RealInnerProductSpace Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2302_01831

section GaussianAndChiSqCDF

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Part 1: Standard Normal CDF `stdNormalCDF` and Chi-Squared CDF `chiSqCDF` -/

/-- Standard normal cumulative distribution function `Φ(x) = P(Z ≤ x)` for `Z ∼ 𝒩(0, 1)`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x
theorem stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl
theorem stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x := by
  rw [stdNormalCDF_def]; exact cdf_nonneg _ x
theorem stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  rw [stdNormalCDF_def]; exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x
theorem stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  rw [stdNormalCDF_def]; exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x
theorem stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 := by
  rw [stdNormalCDF_def]; exact cdf_le_one _ x
theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF := by
  rw [funext stdNormalCDF_def]; exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
theorem monotone_stdNormalCDF : Monotone stdNormalCDF := by
  rw [funext stdNormalCDF_def]; exact monotone_cdf (gaussianReal 0 1)
theorem tendsto_stdNormalCDF_atTop : Tendsto stdNormalCDF atTop (𝓝 1) := by
  rw [funext stdNormalCDF_def]; exact tendsto_cdf_atTop (gaussianReal 0 1)
theorem tendsto_stdNormalCDF_atBot : Tendsto stdNormalCDF atBot (𝓝 0) := by
  rw [funext stdNormalCDF_def]; exact tendsto_cdf_atBot (gaussianReal 0 1)

/-- Reflection symmetry `Φ(-x) = 1 - Φ(x)` of the standard normal CDF. -/
theorem stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  rw [stdNormalCDF_def, stdNormalCDF_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

private theorem one_sub_stdNormalCDF_eq_gaussianQ (x : ℝ) :
    1 - stdNormalCDF x = ProbabilityTheory.gaussianQ x := by
  rw [stdNormalCDF_def, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]

/-- Representation `1 - Φ(x) = erfc(x / √2) / 2` in terms of the complementary error function. -/
theorem one_sub_stdNormalCDF_eq_erfc_div_two (x : ℝ) :
    1 - stdNormalCDF x = TauCeti.Real.erfc (x / Real.sqrt 2) / 2 := by
  rw [one_sub_stdNormalCDF_eq_gaussianQ, ProbabilityTheory.gaussianQ_eq_erfc_div_two]

private theorem sq_le_mul_sq_iff_mem_Icc {a σ y : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ) :
    y ^ 2 ≤ a ^ 2 * σ ^ 2 ↔ y ∈ Set.Icc (-(a * σ)) (a * σ) := by
  have hmul : a ^ 2 * σ ^ 2 = (a * σ) ^ 2 := by ring
  rw [hmul, Set.mem_Icc, ← abs_le]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have habs := sq_le_sq.mp h; rwa [abs_of_nonneg (mul_nonneg ha hσ)] at habs
  · rw [sq_le_sq, abs_of_nonneg (mul_nonneg ha hσ)]; exact h

private theorem gaussianReal_real_Icc_symm (μ : ℝ) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a) :
    (gaussianReal μ (Real.toNNReal (σ ^ 2))).real (Set.Icc (-(a * σ)) (a * σ)) =
      stdNormalCDF (a - μ / σ) + stdNormalCDF (a + μ / σ) - 1 := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have : (v : ℝ) = 0 := by simp [hv0]
    linarith [sq_pos_of_pos hσ]
  have hsqrt : Real.sqrt (v : ℝ) = σ := by rw [hv_coe, Real.sqrt_sq hσ.le]
  have haσ : 0 ≤ a * σ := mul_nonneg ha hσ.le
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μ hv_ne
      (by linarith : -(a * σ) ≤ a * σ) Ioo_subset_Icc_self Subset.rfl,
    hsqrt, ← stdNormalCDF_def, ← stdNormalCDF_def]
  have harg1 : (a * σ - μ) / σ = a - μ / σ := by field_simp [hσ.ne']
  have harg2 : (-(a * σ) - μ) / σ = -(a + μ / σ) := by field_simp [hσ.ne']; ring
  rw [harg1, harg2, stdNormalCDF_neg]; ring

/-- For `W ∼ 𝒩(μ, σ²)` with `σ > 0` and `a ≥ 0`,
`P(W² > a² σ²) = 2 - (Φ(a - μ / σ) + Φ(a + μ / σ))`. -/
theorem probReal_sq_gt_of_hasLaw_gaussianReal {W : Ω → ℝ} {μ σ a : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a)
    (hW : HasLaw W (gaussianReal μ (Real.toNNReal (σ ^ 2))) P) :
    P.real {ω | a ^ 2 * σ ^ 2 < (W ω) ^ 2} =
      2 - (stdNormalCDF (a - μ / σ) + stdNormalCDF (a + μ / σ)) := by
  have hmeas : MeasurableSet {y : ℝ | a ^ 2 * σ ^ 2 < y ^ 2} :=
    measurableSet_lt measurable_const (continuous_pow 2).measurable
  rw [hW.measureReal_eq (p := fun y : ℝ ↦ a ^ 2 * σ ^ 2 < y ^ 2) hmeas]
  have hset : {y : ℝ | a ^ 2 * σ ^ 2 < y ^ 2} = (Set.Icc (-(a * σ)) (a * σ))ᶜ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ← sq_le_mul_sq_iff_mem_Icc ha hσ.le, not_le]
  rw [hset, probReal_compl_eq_one_sub measurableSet_Icc, gaussianReal_real_Icc_symm μ hσ ha]; ring

/-- For `W ∼ 𝒩(μ, σ²)` with `σ > 0` and `0 ≤ b ≤ a`,
`P(b² σ² < W² ≤ a² σ²) = Φ(a - μ / σ) + Φ(a + μ / σ) - (Φ(b - μ / σ) + Φ(b + μ / σ))`. -/
theorem probReal_sq_Ioc_of_hasLaw_gaussianReal {W : Ω → ℝ} {μ σ a b : ℝ} (hσ : 0 < σ)
    (hb : 0 ≤ b) (hba : b ≤ a) (hW : HasLaw W (gaussianReal μ (Real.toNNReal (σ ^ 2))) P) :
    P.real {ω | b ^ 2 * σ ^ 2 < (W ω) ^ 2 ∧ (W ω) ^ 2 ≤ a ^ 2 * σ ^ 2} =
      stdNormalCDF (a - μ / σ) + stdNormalCDF (a + μ / σ) -
        (stdNormalCDF (b - μ / σ) + stdNormalCDF (b + μ / σ)) := by
  have ha : 0 ≤ a := hb.trans hba
  have hmeas : MeasurableSet {y : ℝ | b ^ 2 * σ ^ 2 < y ^ 2 ∧ y ^ 2 ≤ a ^ 2 * σ ^ 2} :=
    (measurableSet_lt measurable_const (continuous_pow 2).measurable).inter
      (measurableSet_le (continuous_pow 2).measurable measurable_const)
  rw [hW.measureReal_eq (p := fun y : ℝ ↦ b ^ 2 * σ ^ 2 < y ^ 2 ∧ y ^ 2 ≤ a ^ 2 * σ ^ 2) hmeas]
  have hset : {y : ℝ | b ^ 2 * σ ^ 2 < y ^ 2 ∧ y ^ 2 ≤ a ^ 2 * σ ^ 2} =
      Set.Icc (-(a * σ)) (a * σ) \ Set.Icc (-(b * σ)) (b * σ) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, ← sq_le_mul_sq_iff_mem_Icc ha hσ.le,
      ← sq_le_mul_sq_iff_mem_Icc hb hσ.le, not_le, and_comm]
  have hmul : b * σ ≤ a * σ := mul_le_mul_of_nonneg_right hba hσ.le
  rw [hset, measureReal_sdiff (Set.Icc_subset_Icc (neg_le_neg hmul) hmul) measurableSet_Icc,
    gaussianReal_real_Icc_symm μ hσ ha, gaussianReal_real_Icc_symm μ hσ hb]; ring

/-- Chi-squared cumulative distribution function `F_{χ²(k)}(x)` with `k` degrees of freedom. -/
noncomputable def chiSqCDF (k : ℕ) (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) x
theorem chiSqCDF_def (k : ℕ) (x : ℝ) :
    chiSqCDF k x = ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) x := by
  rfl
theorem chiSqCDF_nonneg (k : ℕ) (x : ℝ) : 0 ≤ chiSqCDF k x := by
  rw [chiSqCDF_def]; exact cdf_nonneg _ x
theorem chiSqCDF_le_one (k : ℕ) (x : ℝ) : chiSqCDF k x ≤ 1 := by
  rw [chiSqCDF_def]; exact cdf_le_one _ x
theorem monotone_chiSqCDF (k : ℕ) : Monotone (chiSqCDF k) := by
  rw [funext (chiSqCDF_def k)]; exact monotone_cdf _
theorem tendsto_chiSqCDF_atTop (k : ℕ) : Tendsto (chiSqCDF k) atTop (𝓝 1) := by
  rw [funext (chiSqCDF_def k)]; exact tendsto_cdf_atTop _
theorem tendsto_chiSqCDF_atBot (k : ℕ) : Tendsto (chiSqCDF k) atBot (𝓝 0) := by
  rw [funext (chiSqCDF_def k)]; exact tendsto_cdf_atBot _

/-- Upper tail identity `1 - F_{χ²(k)}(x) = χ²(k)((x, ∞))` for all `k : ℕ` and `x : ℝ`. -/
theorem one_sub_chiSqCDF_eq_measureReal_Ioi (k : ℕ) (x : ℝ) :
    1 - chiSqCDF k x = (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).real (Set.Ioi x) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
  rw [chiSqCDF_def, ← Measure.measureReal_Ioi_eq_one_sub_cdf]

end GaussianAndChiSqCDF

section BoundFunctions

variable {n p : ℕ}

/-! ### Part 2: Explicit FDR Lower and Upper Bound Functions -/

/-- Single-coordinate Gaussian tail term `G_l` in the recursive FDR lower bound. -/
noncomputable def lowerG (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) : ℝ :=
  if hl : 1 ≤ l ∧ l ≤ modelDim (trueModel X βStar) then
    let idx : Fin n := ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩
    2 - (stdNormalCDF (Real.sqrt ((l : ℝ) * K) - ⟪designVec X βStar, u idx⟫ / σ) +
      stdNormalCDF (Real.sqrt ((l : ℝ) * K) + ⟪designVec X βStar, u idx⟫ / σ))
  else
    2 * (1 - stdNormalCDF (Real.sqrt ((l : ℝ) * K)))

theorem lowerG_def (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) :
    lowerG X u βStar σ K l =
      if hl : 1 ≤ l ∧ l ≤ modelDim (trueModel X βStar) then
        let idx : Fin n := ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩
        2 - (stdNormalCDF (Real.sqrt ((l : ℝ) * K) - ⟪designVec X βStar, u idx⟫ / σ) +
          stdNormalCDF (Real.sqrt ((l : ℝ) * K) + ⟪designVec X βStar, u idx⟫ / σ))
      else 2 * (1 - stdNormalCDF (Real.sqrt ((l : ℝ) * K))) := by rfl

theorem lowerG_of_le_modelDim (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ modelDim (trueModel X βStar)) :
    lowerG X u βStar σ K l =
      2 - (stdNormalCDF (Real.sqrt ((l : ℝ) * K) -
          ⟪designVec X βStar, u ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩⟫ / σ) +
        stdNormalCDF (Real.sqrt ((l : ℝ) * K) +
          ⟪designVec X βStar, u ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩⟫ / σ)) :=
  by rw [lowerG_def, dite_eq_left ⟨hl1, hl2⟩]

theorem lowerG_of_modelDim_lt (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl : modelDim (trueModel X βStar) < l) :
    lowerG X u βStar σ K l = 2 * (1 - stdNormalCDF (Real.sqrt ((l : ℝ) * K))) := by
  rw [lowerG_def, dite_eq_right (fun h : 1 ≤ l ∧ l ≤ modelDim (trueModel X βStar) ↦ by omega)]

theorem lowerG_pos (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) : 0 < lowerG X u βStar σ K l := by
  rw [lowerG_def]; split_ifs with hl
  · dsimp only
    set idx : Fin n := ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩
    linarith [stdNormalCDF_lt_one (Real.sqrt ((l : ℝ) * K) - ⟪designVec X βStar, u idx⟫ / σ),
      stdNormalCDF_lt_one (Real.sqrt ((l : ℝ) * K) + ⟪designVec X βStar, u idx⟫ / σ)]
  · linarith [stdNormalCDF_lt_one (Real.sqrt ((l : ℝ) * K))]

theorem lowerG_nonneg (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) : 0 ≤ lowerG X u βStar σ K l := (lowerG_pos X u βStar σ K l).le

/-- Single-coordinate Gaussian shell term `H_l` in the recursive FDR lower bound. -/
noncomputable def lowerH (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) : ℝ :=
  if hl : 2 ≤ l ∧ l ≤ modelDim (trueModel X βStar) then
    let idx : Fin n := ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩
    stdNormalCDF (Real.sqrt ((l : ℝ) * K) - ⟪designVec X βStar, u idx⟫ / σ) +
      stdNormalCDF (Real.sqrt ((l : ℝ) * K) + ⟪designVec X βStar, u idx⟫ / σ) -
      (stdNormalCDF (Real.sqrt K - ⟪designVec X βStar, u idx⟫ / σ) +
        stdNormalCDF (Real.sqrt K + ⟪designVec X βStar, u idx⟫ / σ))
  else
    2 * (stdNormalCDF (Real.sqrt ((l : ℝ) * K)) - stdNormalCDF (Real.sqrt K))

theorem lowerH_def (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) :
    lowerH X u βStar σ K l =
      if hl : 2 ≤ l ∧ l ≤ modelDim (trueModel X βStar) then
        let idx : Fin n := ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩
        stdNormalCDF (Real.sqrt ((l : ℝ) * K) - ⟪designVec X βStar, u idx⟫ / σ) +
          stdNormalCDF (Real.sqrt ((l : ℝ) * K) + ⟪designVec X βStar, u idx⟫ / σ) -
          (stdNormalCDF (Real.sqrt K - ⟪designVec X βStar, u idx⟫ / σ) +
            stdNormalCDF (Real.sqrt K + ⟪designVec X βStar, u idx⟫ / σ))
      else 2 * (stdNormalCDF (Real.sqrt ((l : ℝ) * K)) - stdNormalCDF (Real.sqrt K)) := by rfl

theorem lowerH_of_le_modelDim (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl1 : 2 ≤ l) (hl2 : l ≤ modelDim (trueModel X βStar)) :
    lowerH X u βStar σ K l =
      stdNormalCDF (Real.sqrt ((l : ℝ) * K) -
          ⟪designVec X βStar, u ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩⟫ / σ) +
        stdNormalCDF (Real.sqrt ((l : ℝ) * K) +
          ⟪designVec X βStar, u ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩⟫ / σ) -
        (stdNormalCDF (Real.sqrt K -
            ⟪designVec X βStar, u ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩⟫ / σ) +
          stdNormalCDF (Real.sqrt K +
            ⟪designVec X βStar, u ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩⟫ / σ))
    := by rw [lowerH_def, dite_eq_left ⟨hl1, hl2⟩]

theorem lowerH_of_modelDim_lt (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl : modelDim (trueModel X βStar) < l) :
    lowerH X u βStar σ K l =
      2 * (stdNormalCDF (Real.sqrt ((l : ℝ) * K)) - stdNormalCDF (Real.sqrt K)) := by
  rw [lowerH_def, dite_eq_right (fun h : 2 ≤ l ∧ l ≤ modelDim (trueModel X βStar) ↦ by omega)]

theorem lowerH_nonneg (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 0 ≤ K) {l : ℕ} (hl : 1 ≤ l) : 0 ≤ lowerH X u βStar σ K l := by
  have hle : Real.sqrt K ≤ Real.sqrt ((l : ℝ) * K) := by
    have hl_cast : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [lowerH_def]; split_ifs with hcond
  · dsimp only
    set c := ⟪designVec X βStar, u ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩⟫ / σ
    linarith [monotone_stdNormalCDF (by linarith : Real.sqrt K - c ≤ Real.sqrt ((l : ℝ) * K) - c),
      monotone_stdNormalCDF (by linarith : Real.sqrt K + c ≤ Real.sqrt ((l : ℝ) * K) + c)]
  · linarith [monotone_stdNormalCDF hle]

/-- Recursive factor `f̲_l(K, β*, σ²)` lower-bounding `Q_l(K, β*, σ²)`. -/
noncomputable def lowerF (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (βStar : Fin p → ℝ) (σ K : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => lowerG X u βStar σ K 1
  | l + 2 => lowerG X u βStar σ K (l + 2) +
      lowerH X u βStar σ K (l + 2) * lowerF X u βStar σ K (l + 1)

@[simp] theorem lowerF_zero (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ) :
    lowerF X u βStar σ K 0 = 0 := by rfl
@[simp] theorem lowerF_one (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ) :
    lowerF X u βStar σ K 1 = lowerG X u βStar σ K 1 := by rfl
theorem lowerF_add_two (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ)
    (σ K : ℝ) (l : ℕ) : lowerF X u βStar σ K (l + 2) =
      lowerG X u βStar σ K (l + 2) +
        lowerH X u βStar σ K (l + 2) * lowerF X u βStar σ K (l + 1) := by rfl

theorem lowerF_succ (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl : 1 ≤ l) : lowerF X u βStar σ K (l + 1) =
      lowerG X u βStar σ K (l + 1) + lowerH X u βStar σ K (l + 1) * lowerF X u βStar σ K l := by
  cases l with | zero => omega | succ _ => rfl

theorem lowerF_of_two_le (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ)
    {l : ℕ} (hl : 2 ≤ l) : lowerF X u βStar σ K l =
      lowerG X u βStar σ K l + lowerH X u βStar σ K l * lowerF X u βStar σ K (l - 1) := by
  rcases l with _ | _ | m <;> first | omega | rfl

theorem lowerF_nonneg (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 0 ≤ K) (l : ℕ) : 0 ≤ lowerF X u βStar σ K l := by
  induction l with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => exact lowerG_nonneg X u βStar σ K 1
    | succ k =>
      rw [lowerF_add_two]
      exact add_nonneg (lowerG_nonneg X u βStar σ K (k + 2))
        (mul_nonneg (lowerH_nonneg X u βStar σ hK (by omega)) ih)

theorem lowerF_pos (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 0 ≤ K) {l : ℕ} (hl : 1 ≤ l) : 0 < lowerF X u βStar σ K l := by
  rcases l with _ | _ | m
  · omega
  · exact lowerG_pos X u βStar σ K 1
  · rw [lowerF_add_two]
    exact add_pos_of_pos_of_nonneg (lowerG_pos X u βStar σ K (m + 2))
      (mul_nonneg (lowerH_nonneg X u βStar σ hK (by omega))
        (lowerF_nonneg X u βStar σ hK (m + 1)))

theorem lowerG_le_lowerF (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 0 ≤ K) {r : ℕ} (hr : 1 ≤ r) :
    lowerG X u βStar σ K r ≤ lowerF X u βStar σ K r := by
  rcases r with _ | _ | m
  · omega
  · exact le_rfl
  · rw [lowerF_add_two]
    exact le_add_of_nonneg_right (mul_nonneg (lowerH_nonneg X u βStar σ hK (by omega))
      (lowerF_nonneg X u βStar σ hK (m + 1)))

private theorem fold_max_le {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) {M : ℝ}
    (hb : b ≤ M) (hf : ∀ x ∈ s, f x ≤ M) : s.fold max b f ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem le_fold_max_of_mem {α : Type*} {s : Finset α} (b : ℝ) (f : α → ℝ) {a : α}
    (ha : a ∈ s) : f a ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | @insert c s hc ih =>
    rw [Finset.fold_insert hc]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact (ih has).trans (le_max_right _ _)

private theorem init_le_fold_max {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hc ih => rw [Finset.fold_insert hc]; exact ih.trans (le_max_right _ _)

private theorem fold_max_eq_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty) (b : ℝ)
    (f : α → ℝ) (hb : ∀ a ∈ s, b ≤ f a) : s.fold max b f = s.sup' hs f := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun a ha ↦ le_fold_max_of_mem b f ha)
  rcases hs with ⟨a₀, ha₀⟩
  exact fold_max_le s b f ((hb a₀ ha₀).trans (Finset.le_sup' f ha₀)) fun a ha ↦ Finset.le_sup' f ha

/-- Noise-regime chi-squared CDF maximum `max_{1 ≤ l ≤ r - d} F_{χ²(l)}(l K)`. -/
noncomputable def upperFNoiseMax (d r : ℕ) (K : ℝ) : ℝ :=
  (Finset.Icc 1 (r - d)).fold max 0 (fun l ↦ chiSqCDF l ((l : ℝ) * K))
theorem upperFNoiseMax_def (d r : ℕ) (K : ℝ) : upperFNoiseMax d r K =
    (Finset.Icc 1 (r - d)).fold max 0 (fun l ↦ chiSqCDF l ((l : ℝ) * K)) := by rfl

/-- Signal-regime chi-squared CDF maximum in the upper bound `f̅_r(K, β*, σ²)`. -/
noncomputable def upperFSignalMax (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (βStar : Fin p → ℝ) (σ K : ℝ) (r : ℕ) : ℝ :=
  (Finset.Icc (r - modelDim (trueModel X βStar) + 1) r).fold max 0 (fun l ↦
    chiSqCDF l ((l : ℝ) * K / 2 -
      ∑ k ∈ Finset.univ.filter
          (fun k : Fin n ↦ r ≤ (k : ℕ) + l ∧ (k : ℕ) < modelDim (trueModel X βStar)),
        ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2))

theorem upperFSignalMax_def (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (βStar : Fin p → ℝ) (σ K : ℝ) (r : ℕ) :
    upperFSignalMax X u βStar σ K r =
      (Finset.Icc (r - modelDim (trueModel X βStar) + 1) r).fold max 0 (fun l ↦
        chiSqCDF l ((l : ℝ) * K / 2 -
          ∑ k ∈ Finset.univ.filter
              (fun k : Fin n ↦ r ≤ (k : ℕ) + l ∧ (k : ℕ) < modelDim (trueModel X βStar)),
            ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2)) := by rfl

/-- Upper-bound factor `f̅_r(K, β*, σ²)` on `Q_r(K, β*, σ²)`. -/
noncomputable def upperF (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (βStar : Fin p → ℝ) (σ K : ℝ) (r : ℕ) : ℝ :=
  1 - max (upperFNoiseMax (modelDim (trueModel X βStar)) r K) (upperFSignalMax X u βStar σ K r)

theorem upperF_def (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (βStar : Fin p → ℝ) (σ K : ℝ) (r : ℕ) : upperF X u βStar σ K r =
      1 - max (upperFNoiseMax (modelDim (trueModel X βStar)) r K)
        (upperFSignalMax X u βStar σ K r) := by rfl

theorem upperF_nonneg (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (βStar : Fin p → ℝ) (σ K : ℝ) (r : ℕ) : 0 ≤ upperF X u βStar σ K r := by
  rw [upperF_def, sub_nonneg]; refine max_le ?_ ?_
  · rw [upperFNoiseMax_def]; exact fold_max_le _ 0 _ zero_le_one fun l _ ↦ chiSqCDF_le_one l _
  · rw [upperFSignalMax_def]; exact fold_max_le _ 0 _ zero_le_one fun l _ ↦ chiSqCDF_le_one l _

theorem upperF_le_one (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (βStar : Fin p → ℝ) (σ K : ℝ) (r : ℕ) : upperF X u βStar σ K r ≤ 1 := by
  rw [upperF_def]
  have h0 : 0 ≤ upperFNoiseMax (modelDim (trueModel X βStar)) r K := by
    rw [upperFNoiseMax_def]; exact init_le_fold_max _ 0 _
  linarith [le_max_left (upperFNoiseMax (modelDim (trueModel X βStar)) r K)
    (upperFSignalMax X u βStar σ K r)]

theorem upperF_eq_max_sup' (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ)
    {r : ℕ} (hd : 1 ≤ modelDim (trueModel X βStar)) (hdr : modelDim (trueModel X βStar) < r) :
    upperF X u βStar σ K r = 1 - max
      ((Finset.Icc 1 (r - modelDim (trueModel X βStar))).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun l ↦ chiSqCDF l ((l : ℝ) * K)))
      ((Finset.Icc (r - modelDim (trueModel X βStar) + 1) r).sup'
        ⟨r, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ (fun l ↦ chiSqCDF l ((l : ℝ) * K / 2 -
          ∑ k ∈ Finset.univ.filter
              (fun k : Fin n ↦ r ≤ (k : ℕ) + l ∧ (k : ℕ) < modelDim (trueModel X βStar)),
            ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2))) := by
  rw [upperF_def, upperFNoiseMax_def, upperFSignalMax_def,
    fold_max_eq_sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ 0 _ (fun l _ ↦ chiSqCDF_nonneg l _),
    fold_max_eq_sup' ⟨r, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ 0 _ (fun l _ ↦ chiSqCDF_nonneg l _)]

theorem upperF_of_modelDim_eq_zero (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ)
    {r : ℕ} (hd : modelDim (trueModel X βStar) = 0) (hr : 1 ≤ r) :
    upperF X u βStar σ K r = 1 - (Finset.Icc 1 r).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
      (fun l ↦ chiSqCDF l ((l : ℝ) * K)) := by
  have hempty : Finset.Icc (r - modelDim (trueModel X βStar) + 1) r = ∅ := by
    rw [hd, Nat.sub_zero, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self r)]
  have hsig : upperFSignalMax X u βStar σ K r = 0 := by
    rw [upperFSignalMax_def, hempty, Finset.fold_empty]
  have hnoise_nn : 0 ≤ upperFNoiseMax 0 r K := by
    rw [upperFNoiseMax_def]; exact init_le_fold_max _ 0 _
  rw [upperF_def, hd, hsig, max_eq_left hnoise_nn, upperFNoiseMax_def]
  simp only [Nat.sub_zero]
  rw [fold_max_eq_sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩ 0 _ (fun l _ ↦ chiSqCDF_nonneg l _)]

theorem upperF_le_one_sub_chiSqCDF_noise (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ)
    {r l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ r - modelDim (trueModel X βStar)) :
    upperF X u βStar σ K r ≤ 1 - chiSqCDF l ((l : ℝ) * K) := by
  rw [upperF_def]
  have hle : chiSqCDF l ((l : ℝ) * K) ≤ upperFNoiseMax (modelDim (trueModel X βStar)) r K := by
    rw [upperFNoiseMax_def]
    exact le_fold_max_of_mem 0 (fun m ↦ chiSqCDF m ((m : ℝ) * K)) (Finset.mem_Icc.mpr ⟨hl1, hl2⟩)
  linarith [le_max_left (upperFNoiseMax (modelDim (trueModel X βStar)) r K)
    (upperFSignalMax X u βStar σ K r)]

theorem upperF_le_one_sub_chiSqCDF_signal (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ)
    {r l : ℕ} (hl1 : r - modelDim (trueModel X βStar) + 1 ≤ l) (hl2 : l ≤ r) :
    upperF X u βStar σ K r ≤ 1 - chiSqCDF l ((l : ℝ) * K / 2 -
      ∑ k ∈ Finset.univ.filter
          (fun k : Fin n ↦ r ≤ (k : ℕ) + l ∧ (k : ℕ) < modelDim (trueModel X βStar)),
        ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2) := by
  rw [upperF_def]
  have hle : chiSqCDF l ((l : ℝ) * K / 2 -
      ∑ k ∈ Finset.univ.filter
          (fun k : Fin n ↦ r ≤ (k : ℕ) + l ∧ (k : ℕ) < modelDim (trueModel X βStar)),
        ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2) ≤ upperFSignalMax X u βStar σ K r := by
    rw [upperFSignalMax_def]
    exact le_fold_max_of_mem 0 (fun m ↦ chiSqCDF m ((m : ℝ) * K / 2 -
      ∑ k ∈ Finset.univ.filter
          (fun k : Fin n ↦ r ≤ (k : ℕ) + m ∧ (k : ℕ) < modelDim (trueModel X βStar)),
        ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2)) (Finset.mem_Icc.mpr ⟨hl1, hl2⟩)
  linarith [le_max_right (upperFNoiseMax (modelDim (trueModel X βStar)) r K)
    (upperFSignalMax X u βStar σ K r)]

/-- Explicit FDR lower bound `b(K, β*, σ²) = ∑_{r = D_{m*}+1}^q ((r - D_{m*}) / r) P_r(K) f̲_r`. -/
noncomputable def fdrLowerBound (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (βStar : Fin p → ℝ) (σ K : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
    (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
      termP (min n p) r K * lowerF X u βStar σ K r
theorem fdrLowerBound_def (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ) :
    fdrLowerBound X u βStar σ K =
      ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
        (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
          termP (min n p) r K * lowerF X u βStar σ K r := by rfl

/-- Explicit FDR upper bound `B(K, β*, σ²) = ∑_{r = D_{m*}+1}^q ((r - D_{m*}) / r) P_r(K) f̅_r`. -/
noncomputable def fdrUpperBound (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (βStar : Fin p → ℝ) (σ K : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
    (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
      termP (min n p) r K * upperF X u βStar σ K r
theorem fdrUpperBound_def (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ K : ℝ) :
    fdrUpperBound X u βStar σ K =
      ∑ r ∈ Finset.Icc (modelDim (trueModel X βStar) + 1) (min n p),
        (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) / (r : ℝ)) *
          termP (min n p) r K * upperF X u βStar σ K r := by rfl

/-- Observable plug-in FDR upper bound `B(K, β̂_{m̂(4)}, σ̂²)` substituting the penalized
least-squares estimator `olsEstimator X y (selectedModel X σHat 4 y)` and noise scale `σHat`. -/
noncomputable def estimatedFDRUpperBound (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σHat : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (K : ℝ) : ℝ :=
  fdrUpperBound X u (olsEstimator X y (selectedModel X σHat 4 y)) σHat K
theorem estimatedFDRUpperBound_def (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σHat : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (K : ℝ) :
    estimatedFDRUpperBound X u σHat y K =
      fdrUpperBound X u (olsEstimator X y (selectedModel X σHat 4 y)) σHat K := by rfl

/-- Concrete first calibration candidate set `I₁ = {K ≥ 2 : B(K, β̂_{m̂(4)}, σ̂²) ∈ (0, α)}`. -/
noncomputable def algoCalibratedSetI1 (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σHat α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  calibratedSetI1 (estimatedFDRUpperBound X u σHat y) α
theorem algoCalibratedSetI1_def (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σHat α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    algoCalibratedSetI1 X u σHat α y =
      calibratedSetI1 (estimatedFDRUpperBound X u σHat y) α := by rfl
@[simp, grind =] theorem mem_algoCalibratedSetI1_iff (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {σHat α K : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} :
    K ∈ algoCalibratedSetI1 X u σHat α y ↔ 2 ≤ K ∧ 0 < estimatedFDRUpperBound X u σHat y K ∧
        estimatedFDRUpperBound X u σHat y K < α := by
  rw [algoCalibratedSetI1_def, mem_calibratedSetI1_iff]

/-- Concrete finite-grid hyperparameter calibration rule using `B(K, β̂_{m̂(4)}, σ̂²)` and
`estimatedDiffPR`. -/
noncomputable def algoCalibrateKGrid (grid : Finset ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σHat α γ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Option ℝ :=
  calibrateKGrid grid (estimatedFDRUpperBound X u σHat y) X σHat α γ y
theorem algoCalibrateKGrid_def (grid : Finset ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (σHat α γ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    algoCalibrateKGrid grid X u σHat α γ y =
      calibrateKGrid grid (estimatedFDRUpperBound X u σHat y) X σHat α γ y := by rfl

/-- When the grid contains a parameter in `I₁ ∩ I₂`, `algoCalibrateKGrid` returns its minimum. -/
theorem algoCalibrateKGrid_of_inter_nonempty {grid : Finset ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {σHat α γ : ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (h : ∃ K ∈ grid, K ∈ algoCalibratedSetI1 X u σHat α y ∩ calibratedSetI2 X σHat γ y) :
    ∃ K₀, algoCalibrateKGrid grid X u σHat α γ y = some K₀ ∧
      K₀ ∈ grid ∧ K₀ ∈ algoCalibratedSetI1 X u σHat α y ∩ calibratedSetI2 X σHat γ y ∧
      ∀ K ∈ grid, K ∈ algoCalibratedSetI1 X u σHat α y ∩ calibratedSetI2 X σHat γ y → K₀ ≤ K := by
  rw [algoCalibrateKGrid_def, algoCalibratedSetI1_def]; exact calibrateKGrid_of_inter_nonempty h

/-- When `grid ∩ I₁ ∩ I₂` is empty and `grid ∩ I₁` is nonempty, `algoCalibrateKGrid` returns the
minimum of `grid ∩ I₁`. -/
theorem algoCalibrateKGrid_of_inter_empty {grid : Finset ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {σHat α γ : ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (hempty : ∀ K ∈ grid, K ∉ algoCalibratedSetI1 X u σHat α y ∩ calibratedSetI2 X σHat γ y)
    (h1_ex : ∃ K ∈ grid, K ∈ algoCalibratedSetI1 X u σHat α y) :
    ∃ K₀, algoCalibrateKGrid grid X u σHat α γ y = some K₀ ∧
      K₀ ∈ grid ∧ K₀ ∈ algoCalibratedSetI1 X u σHat α y ∧
      ∀ K ∈ grid, K ∈ algoCalibratedSetI1 X u σHat α y → K₀ ≤ K := by
  rw [algoCalibrateKGrid_def, algoCalibratedSetI1_def]
  exact calibrateKGrid_of_inter_empty hempty h1_ex

end BoundFunctions

section RecurrenceEvents

variable {Ω : Type*}

/-! ### Part 3: Disjoint-Event Recurrence and Two-Sided Bounds `f̲_r ≤ Q_r ≤ f̅_r` -/

/-- Recursive disjoint-union event `E_s ⊔ (F_s ⊓ (E_{s-1} ⊔ ⋯))` for 1-indexed random quantities
`c 1, …, c s`. -/
def recurrenceLowerEvent (c : ℕ → Ω → ℝ) (K σ : ℝ) : ℕ → Set Ω
  | 0 => ∅
  | 1 => {ω | K * σ ^ 2 < c 1 ω}
  | l + 2 =>
      {ω | ((l + 2 : ℕ) : ℝ) * K * σ ^ 2 < c (l + 2) ω} ∪
        ({ω | K * σ ^ 2 < c (l + 2) ω ∧ c (l + 2) ω ≤ ((l + 2 : ℕ) : ℝ) * K * σ ^ 2} ∩
          recurrenceLowerEvent c K σ (l + 1))

@[simp] theorem recurrenceLowerEvent_zero (c : ℕ → Ω → ℝ) (K σ : ℝ) :
    recurrenceLowerEvent c K σ 0 = ∅ := by rfl
@[simp] theorem recurrenceLowerEvent_one (c : ℕ → Ω → ℝ) (K σ : ℝ) :
    recurrenceLowerEvent c K σ 1 = {ω | K * σ ^ 2 < c 1 ω} := by rfl
theorem recurrenceLowerEvent_add_two (c : ℕ → Ω → ℝ) (K σ : ℝ) (l : ℕ) :
    recurrenceLowerEvent c K σ (l + 2) =
      {ω | ((l + 2 : ℕ) : ℝ) * K * σ ^ 2 < c (l + 2) ω} ∪
        ({ω | K * σ ^ 2 < c (l + 2) ω ∧ c (l + 2) ω ≤ ((l + 2 : ℕ) : ℝ) * K * σ ^ 2} ∩
          recurrenceLowerEvent c K σ (l + 1)) := by rfl

theorem recurrenceLowerEvent_succ (c : ℕ → Ω → ℝ) (K σ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    recurrenceLowerEvent c K σ (l + 1) =
      {ω | ((l + 1 : ℕ) : ℝ) * K * σ ^ 2 < c (l + 1) ω} ∪
        ({ω | K * σ ^ 2 < c (l + 1) ω ∧ c (l + 1) ω ≤ ((l + 1 : ℕ) : ℝ) * K * σ ^ 2} ∩
          recurrenceLowerEvent c K σ l) := by
  cases l with | zero => omega | succ _ => rfl

theorem recurrenceLowerEvent_disjoint (c : ℕ → Ω → ℝ) (K σ : ℝ) (l : ℕ) :
    Disjoint {ω | ((l + 1 : ℕ) : ℝ) * K * σ ^ 2 < c (l + 1) ω}
      ({ω | K * σ ^ 2 < c (l + 1) ω ∧ c (l + 1) ω ≤ ((l + 1 : ℕ) : ℝ) * K * σ ^ 2} ∩
        recurrenceLowerEvent c K σ l) :=
  Set.disjoint_left.mpr fun _ hE hF ↦ lt_irrefl _ (hE.trans_le hF.1.2)

/-- For nonnegative `c 1, …, c s` and `K ≥ 0`, `recurrenceLowerEvent c K σ s` is contained in the
simultaneous tail-sum event `⋂_{1 ≤ j ≤ s} {∑_{k = s - j + 1}^s c_k > j K σ²}`. -/
theorem recurrenceLowerEvent_subset {c : ℕ → Ω → ℝ} {K σ : ℝ} (hK : 0 ≤ K) {s : ℕ} (hs : 1 ≤ s)
    (hc : ∀ i, 1 ≤ i → i ≤ s → ∀ ω, 0 ≤ c i ω) :
    recurrenceLowerEvent c K σ s ⊆
      {ω | ∀ j ∈ Finset.Icc 1 s,
        (j : ℝ) * K * σ ^ 2 < ∑ k ∈ Finset.Icc (s - j + 1) s, c k ω} := by
  induction s with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro ω hω j hj
      have hj1 : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
      subst hj1; simpa using hω
    | succ l =>
      set s' := l + 1
      have hs' : 1 ≤ s' := Nat.succ_pos l
      have hsub_ih := ih hs' (fun i hi1 hi2 ↦ hc i hi1 (hi2.trans (Nat.le_succ s')))
      intro ω hω j hj
      rw [Finset.mem_Icc] at hj; rw [recurrenceLowerEvent_succ c K σ hs'] at hω
      rcases hω with hE | ⟨hF, hR⟩
      · have hj_le : (j : ℝ) * K * σ ^ 2 ≤ ((s' + 1 : ℕ) : ℝ) * K * σ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.2) hK) (sq_nonneg σ)
        have hsingle : c (s' + 1) ω ≤ ∑ k ∈ Finset.Icc (s' + 1 - j + 1) (s' + 1), c k ω :=
          Finset.single_le_sum (fun k hk ↦ hc k (by rw [Finset.mem_Icc] at hk; omega)
            (by rw [Finset.mem_Icc] at hk; exact hk.2) ω) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        exact (hj_le.trans_lt hE).trans_le hsingle
      · rcases eq_or_lt_of_le hj.1 with rfl | hj2
        · have hidx : s' + 1 - 1 + 1 = s' + 1 := by omega
          rw [hidx, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul]; exact hF.1
        · set j' := j - 1
          have hprev := hsub_ih hR j' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hlow : s' + 1 - j + 1 = s' - j' + 1 := by omega
          have hins : Finset.Icc (s' - j' + 1) (s' + 1) =
              insert (s' + 1) (Finset.Icc (s' - j' + 1) s') := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : s' + 1 ∉ Finset.Icc (s' - j' + 1) s' := by
            simp only [Finset.mem_Icc]; omega
          rw [hlow, hins, Finset.sum_insert hnotmem]
          have hj_cast : (j : ℝ) = (j' : ℝ) + 1 := by
            have hj_eq : j = j' + 1 := by omega
            rw [hj_eq, Nat.cast_add, Nat.cast_one]
          rw [hj_cast, add_one_mul, add_mul]; linarith [hF.1, hprev]

/-- Numerical sequence `r_1 = e_1`, `r_{l+1} = e_{l+1} + f_{l+1} r_l` matching the probability of
`recurrenceLowerEvent`. -/
def recurrenceLowerBound (e f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => e 1
  | l + 2 => e (l + 2) + f (l + 2) * recurrenceLowerBound e f (l + 1)

@[simp] theorem recurrenceLowerBound_zero (e f : ℕ → ℝ) : recurrenceLowerBound e f 0 = 0 := by rfl
@[simp] theorem recurrenceLowerBound_one (e f : ℕ → ℝ) : recurrenceLowerBound e f 1 = e 1 := by rfl
theorem recurrenceLowerBound_add_two (e f : ℕ → ℝ) (l : ℕ) :
    recurrenceLowerBound e f (l + 2) =
      e (l + 2) + f (l + 2) * recurrenceLowerBound e f (l + 1) := by rfl

end RecurrenceEvents

section RecurrenceAndTermQBounds

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def recurrenceLowerCoordSet (K σ : ℝ) : ℕ → Set (ℕ → ℝ)
  | 0 => ∅
  | 1 => {x | K * σ ^ 2 < x 1}
  | l + 2 =>
      {x | ((l + 2 : ℕ) : ℝ) * K * σ ^ 2 < x (l + 2)} ∪
        ({x | K * σ ^ 2 < x (l + 2) ∧ x (l + 2) ≤ ((l + 2 : ℕ) : ℝ) * K * σ ^ 2} ∩
          recurrenceLowerCoordSet K σ (l + 1))

private theorem measurableSet_recurrenceLowerCoordSet (K σ : ℝ) (l : ℕ) :
    MeasurableSet (recurrenceLowerCoordSet K σ l) := by
  induction l with
  | zero => exact MeasurableSet.empty
  | succ m ih =>
    cases m with
    | zero => exact measurableSet_lt measurable_const (measurable_pi_apply 1)
    | succ k =>
      exact (measurableSet_lt measurable_const (measurable_pi_apply (k + 2))).union
        (((measurableSet_lt measurable_const (measurable_pi_apply (k + 2))).inter
          (measurableSet_le (measurable_pi_apply (k + 2)) measurable_const)).inter ih)

private theorem mem_recurrenceLowerCoordSet_congr {K σ : ℝ} {l : ℕ} {x y : ℕ → ℝ}
    (h : ∀ k, 1 ≤ k → k ≤ l → x k = y k) :
    x ∈ recurrenceLowerCoordSet K σ l ↔ y ∈ recurrenceLowerCoordSet K σ l := by
  induction l with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => simp only [recurrenceLowerCoordSet, Set.mem_ofPred_eq, h 1 le_rfl le_rfl]
    | succ k =>
      simp only [recurrenceLowerCoordSet, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        h (k + 2) (by omega) le_rfl, ih (fun j hj1 hj2 ↦ h j hj1 (by omega))]

omit [MeasurableSpace Ω] in
private theorem mem_recurrenceLowerEvent_iff_coord (c : ℕ → Ω → ℝ) (K σ : ℝ) (l : ℕ) (ω : Ω) :
    ω ∈ recurrenceLowerEvent c K σ l ↔ (fun k ↦ c k ω) ∈ recurrenceLowerCoordSet K σ l := by
  induction l with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [recurrenceLowerEvent_add_two, recurrenceLowerCoordSet, Set.mem_union,
        Set.mem_inter_iff, Set.mem_ofPred_eq, ih]

private theorem prob_recurrenceLowerEvent_eq {c : ℕ → Ω → ℝ} {K σ : ℝ} {s : ℕ}
    (hindep : iIndepFun (fun i : Fin s ↦ c (i.1 + 1)) P)
    (hmeas : ∀ i : Fin s, AEMeasurable (c (i.1 + 1)) P) :
    ∀ l ≤ s, P.real (recurrenceLowerEvent c K σ l) =
      recurrenceLowerBound
        (fun m ↦ P.real {ω | (m : ℝ) * K * σ ^ 2 < c m ω})
        (fun m ↦ P.real {ω | K * σ ^ 2 < c m ω ∧ c m ω ≤ (m : ℝ) * K * σ ^ 2}) l := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  intro l hls
  induction l with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      set l' := k + 1
      let idx : Fin s := ⟨l', by omega⟩
      let T : Finset (Fin s) := Finset.univ.filter (fun i : Fin s ↦ (i : ℕ) < l')
      have hdisj_idx : Disjoint ({idx} : Finset (Fin s)) T := by
        rw [Finset.disjoint_singleton_left, Finset.mem_filter]; exact fun h ↦ lt_irrefl l' h.2
      have hind_coord : (c (l' + 1)) ⟂ᵢ[P] (fun ω (i : T) ↦ c (i.1.1 + 1) ω) := by
        simpa [Function.comp_def, idx] using
          (hindep.indepFun_finset₀ ({idx} : Finset (Fin s)) T hdisj_idx hmeas).comp
            (measurable_pi_apply ⟨idx, Finset.mem_singleton_self idx⟩) measurable_id
      let trunc : (T → ℝ) → (ℕ → ℝ) := fun z j ↦
        if hj : 1 ≤ j ∧ j ≤ l' then
          let jFin : Fin s := ⟨j - 1, by omega⟩
          z ⟨jFin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j - 1 < l'; omega⟩⟩
        else 0
      have htrunc_meas : Measurable trunc := by
        rw [measurable_pi_iff]; intro j
        by_cases hj : 1 ≤ j ∧ j ≤ l'
        · let jFin : Fin s := ⟨j - 1, by omega⟩
          have hfun : (fun z : T → ℝ ↦ trunc z j) = fun z ↦
              z ⟨jFin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j - 1 < l'; omega⟩⟩ :=
            funext fun _ ↦ dite_eq_left hj
          rw [hfun]; exact measurable_pi_apply _
        · have hfun : (fun z : T → ℝ ↦ trunc z j) = fun _ ↦ 0 := funext fun _ ↦ dite_eq_right hj
          rw [hfun]; exact measurable_const
      let B : Set (T → ℝ) := trunc ⁻¹' recurrenceLowerCoordSet K σ l'
      have hB_meas : MeasurableSet B :=
        (measurableSet_recurrenceLowerCoordSet K σ l').preimage htrunc_meas
      have hR_pre : recurrenceLowerEvent c K σ l' = (fun ω (i : T) ↦ c (i.1.1 + 1) ω) ⁻¹' B := by
        ext ω; rw [mem_recurrenceLowerEvent_iff_coord, Set.mem_preimage]
        exact mem_recurrenceLowerCoordSet_congr fun j hj1 hj2 ↦ by
          dsimp only [trunc]; rw [dite_eq_left ⟨hj1, hj2⟩]
          have hsub : j - 1 + 1 = j := by omega
          rw [hsub]
      let S_shell : Set ℝ := Set.Ioc (K * σ ^ 2) (((l' + 1 : ℕ) : ℝ) * K * σ ^ 2)
      let F_ev : Set Ω := c (l' + 1) ⁻¹' S_shell
      have hinter_meas : P (F_ev ∩ recurrenceLowerEvent c K σ l') =
          P F_ev * P (recurrenceLowerEvent c K σ l') := by
        rw [hR_pre]
        exact hind_coord.measure_inter_preimage_eq_mul S_shell B measurableSet_Ioc hB_meas
      have hinter_real : P.real (F_ev ∩ recurrenceLowerEvent c K σ l') =
          P.real F_ev * P.real (recurrenceLowerEvent c K σ l') := by
        simp only [measureReal_def, hinter_meas, ENNReal.toReal_mul]
      have hE_null : NullMeasurableSet {ω | ((l' + 1 : ℕ) : ℝ) * K * σ ^ 2 < c (l' + 1) ω} P :=
        (hmeas idx).nullMeasurable measurableSet_Ioi
      rw [recurrenceLowerEvent_add_two,
        measureReal_union₀' hE_null (recurrenceLowerEvent_disjoint c K σ l').aedisjoint]
      change P.real {ω | ((l' + 1 : ℕ) : ℝ) * K * σ ^ 2 < c (l' + 1) ω} +
          P.real (F_ev ∩ recurrenceLowerEvent c K σ l') = _
      rw [hinter_real, ih (by omega), recurrenceLowerBound_add_two]; rfl

/-- Recursive probability lower bound for the simultaneous tail sums of mutually independent
nonnegative random quantities `c 1, …, c s`. -/
theorem prob_recurrenceLower_le {c : ℕ → Ω → ℝ} {K σ : ℝ} (hK : 0 ≤ K) {s : ℕ} (hs : 1 ≤ s)
    (hindep : iIndepFun (fun i : Fin s ↦ c (i.1 + 1)) P)
    (hmeas : ∀ i : Fin s, AEMeasurable (c (i.1 + 1)) P)
    (hc : ∀ i, 1 ≤ i → i ≤ s → ∀ ω, 0 ≤ c i ω) {e f : ℕ → ℝ}
    (he : ∀ l, 1 ≤ l → l ≤ s → P.real {ω | (l : ℝ) * K * σ ^ 2 < c l ω} = e l)
    (hf : ∀ l, 2 ≤ l → l ≤ s →
      P.real {ω | K * σ ^ 2 < c l ω ∧ c l ω ≤ (l : ℝ) * K * σ ^ 2} = f l) :
    recurrenceLowerBound e f s ≤
      P.real {ω | ∀ j ∈ Finset.Icc 1 s,
        (j : ℝ) * K * σ ^ 2 < ∑ k ∈ Finset.Icc (s - j + 1) s, c k ω} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcongr : ∀ l, 1 ≤ l → l ≤ s →
      recurrenceLowerBound
        (fun m ↦ P.real {ω | (m : ℝ) * K * σ ^ 2 < c m ω})
        (fun m ↦ P.real {ω | K * σ ^ 2 < c m ω ∧ c m ω ≤ (m : ℝ) * K * σ ^ 2}) l =
        recurrenceLowerBound e f l := by
    intro l hl1 hls
    induction l with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => exact he 1 le_rfl hls
      | succ k =>
        rw [recurrenceLowerBound_add_two, recurrenceLowerBound_add_two,
          he (k + 2) (by omega) hls, hf (k + 2) (by omega) hls, ih (by omega) (by omega)]
  rw [← hcongr s hs le_rfl, ← prob_recurrenceLowerEvent_eq hindep hmeas s le_rfl]
  exact measureReal_mono (recurrenceLowerEvent_subset hK hs hc)

private theorem lowerF_eq_recurrenceLowerBound (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (βStar : Fin p → ℝ) (σ K : ℝ) (l : ℕ) :
    lowerF X u βStar σ K l =
      recurrenceLowerBound (lowerG X u βStar σ K) (lowerH X u βStar σ K) l := by
  induction l with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k => rw [lowerF_add_two, recurrenceLowerBound_add_two, ih]

/-- Explicit Gaussian CDF lower bound `f̲_r(K, β*, σ²) ≤ Q_r(K, β*, σ²)` for `D_{m*} + 1 ≤ r ≤ q`
and `K > 0`. -/
theorem lowerF_le_termQ {X : Matrix (Fin n) (Fin p) ℝ} {βStar : Fin p → ℝ}
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ}
    (hX : LinearIndependent ℝ (firstCol X)) (hu : IsAdaptedOrthonormalBasis X u)
    (hmStar : trueModel X βStar ∈ modelCollection X) (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω) (hK : 0 < K)
    {r : ℕ} (hr1 : modelDim (trueModel X βStar) + 1 ≤ r) (hr2 : r ≤ min n p) :
    lowerF X u βStar σ K r ≤ termQ P Y u σ K r := by
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hr_pos : 1 ≤ r := by omega
  have hrn : r ≤ n := hr2.trans (Nat.min_le_left n p)
  let c : ℕ → Ω → ℝ := fun l ω ↦
    if hl : 1 ≤ l ∧ l ≤ n then ⟪Y ω, u ⟨l - 1, by omega⟩⟫ ^ 2 else 0
  let emb : Fin r → Fin n := fun i ↦ ⟨i.1, i.2.trans_le hrn⟩
  have hemb_inj : Function.Injective emb := fun a b h ↦ Fin.ext (Fin.mk.inj h)
  have hind_sq := ((iIndepFun_inner_response hε u hY).precomp hemb_inj).comp
    (fun _ (x : ℝ) ↦ x ^ 2) (fun _ ↦ (continuous_pow 2).measurable)
  have hfun_c : (fun i : Fin r ↦ c (i.1 + 1)) =
      fun i : Fin r ↦ (fun x : ℝ ↦ x ^ 2) ∘ fun ω ↦ ⟪Y ω, u (emb i)⟫ := by
    ext i ω; dsimp only [c, emb, Function.comp_apply]
    rw [dite_eq_left ⟨by omega, by omega⟩]; rfl
  have hindep_c : iIndepFun (fun i : Fin r ↦ c (i.1 + 1)) P := by rwa [hfun_c]
  have hmeas_c : ∀ i : Fin r, AEMeasurable (c (i.1 + 1)) P := fun i ↦ by
    have hfun_i : c (i.1 + 1) = fun ω ↦ ⟪Y ω, u (emb i)⟫ ^ 2 :=
      funext fun ω ↦ congrFun (congrFun hfun_c i) ω
    rw [hfun_i]
    exact (continuous_pow 2).measurable.comp_aemeasurable
      (hasLaw_inner_response hε u hY (emb i)).aemeasurable
  have hc_nn : ∀ i, 1 ≤ i → i ≤ r → ∀ ω, 0 ≤ c i ω := fun i _ _ ω ↦ by
    dsimp only [c]; split_ifs <;> positivity
  have he_eq : ∀ l, 1 ≤ l → l ≤ r →
      P.real {ω | (l : ℝ) * K * σ ^ 2 < c l ω} = lowerG X u βStar σ K l := by
    intro l hl1 hlr
    have hln : 1 ≤ l ∧ l ≤ n := ⟨hl1, hlr.trans hrn⟩
    let idx : Fin n := ⟨l - 1, by omega⟩
    have hc_l : ∀ ω, c l ω = ⟪Y ω, u idx⟫ ^ 2 := fun _ ↦ dite_eq_left hln
    have hsq_l : (Real.sqrt ((l : ℝ) * K)) ^ 2 = (l : ℝ) * K :=
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg l) hK.le)
    have hset : {ω | (l : ℝ) * K * σ ^ 2 < c l ω} =
        {ω | (Real.sqrt ((l : ℝ) * K)) ^ 2 * σ ^ 2 < ⟪Y ω, u idx⟫ ^ 2} := by
      ext ω; simp only [Set.mem_ofPred_eq, hc_l, hsq_l]
    rw [hset, probReal_sq_gt_of_hasLaw_gaussianReal hσ (Real.sqrt_nonneg _)
      (hasLaw_inner_response hε u hY idx)]
    by_cases hld : l ≤ modelDim (trueModel X βStar)
    · rw [lowerG_of_le_modelDim X u βStar σ K hl1 hld]
    · push Not at hld
      have hzero := inner_designVec_eq_zero_of_modelDim_le hX hu hmStar
        (k := idx) (by change _ ≤ l - 1; omega)
      simp only [hzero, zero_div, sub_zero, add_zero, lowerG_of_modelDim_lt X u βStar σ K hld]; ring
  have hf_eq : ∀ l, 2 ≤ l → l ≤ r →
      P.real {ω | K * σ ^ 2 < c l ω ∧ c l ω ≤ (l : ℝ) * K * σ ^ 2} = lowerH X u βStar σ K l := by
    intro l hl2 hlr
    have hl1 : 1 ≤ l := by omega
    have hln : 1 ≤ l ∧ l ≤ n := ⟨hl1, hlr.trans hrn⟩
    let idx : Fin n := ⟨l - 1, by omega⟩
    have hc_l : ∀ ω, c l ω = ⟪Y ω, u idx⟫ ^ 2 := fun _ ↦ dite_eq_left hln
    have hsq_1 : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK.le
    have hsq_l : (Real.sqrt ((l : ℝ) * K)) ^ 2 = (l : ℝ) * K :=
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg l) hK.le)
    have hle_sqrt : Real.sqrt K ≤ Real.sqrt ((l : ℝ) * K) := by
      have hl_cast : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl1
      exact Real.sqrt_le_sqrt (by nlinarith [hK.le])
    have hset : {ω | K * σ ^ 2 < c l ω ∧ c l ω ≤ (l : ℝ) * K * σ ^ 2} =
        {ω | (Real.sqrt K) ^ 2 * σ ^ 2 < ⟪Y ω, u idx⟫ ^ 2 ∧
          ⟪Y ω, u idx⟫ ^ 2 ≤ (Real.sqrt ((l : ℝ) * K)) ^ 2 * σ ^ 2} := by
      ext ω; simp only [Set.mem_ofPred_eq, hc_l, hsq_1, hsq_l]
    rw [hset, probReal_sq_Ioc_of_hasLaw_gaussianReal hσ (Real.sqrt_nonneg K) hle_sqrt
      (hasLaw_inner_response hε u hY idx)]
    by_cases hld : l ≤ modelDim (trueModel X βStar)
    · rw [lowerH_of_le_modelDim X u βStar σ K hl2 hld]
    · push Not at hld
      have hzero := inner_designVec_eq_zero_of_modelDim_le hX hu hmStar
        (k := idx) (by change _ ≤ l - 1; omega)
      simp only [hzero, zero_div, sub_zero, add_zero, lowerH_of_modelDim_lt X u βStar σ K hld]; ring
  rw [lowerF_eq_recurrenceLowerBound]
  refine (prob_recurrenceLower_le hK.le hr_pos hindep_c hmeas_c hc_nn he_eq hf_eq).trans ?_
  rw [termQ_def]
  refine measureReal_mono fun ω hω m hm ↦ ?_
  set j := r - m
  have hstep := hω j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hj_cast : (j : ℝ) * K * σ ^ 2 = K * σ ^ 2 * ((r : ℝ) - (m : ℝ)) := by
    dsimp only [j]; rw [Nat.cast_sub hm.le]; ring
  have hlow : r - j + 1 = m + 1 := by omega
  rw [hj_cast, hlow] at hstep
  have hsum_eq : ∑ k ∈ Finset.Icc (m + 1) r, c k ω =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m ≤ (k : ℕ) ∧ (k : ℕ) < r), ⟪Y ω, u k⟫ ^ 2 := by
    refine Finset.sum_bij (fun k hk ↦ (⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩ : Fin n))
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change m ≤ k - 1 ∧ k - 1 < r; omega⟩
    · rw [Finset.mem_Icc] at hk₁ hk₂
      have hval := congrArg Fin.val hEq; change k₁ - 1 = k₂ - 1 at hval; omega
    · rw [Finset.mem_filter] at hk
      exact ⟨(k : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩
    · rw [Finset.mem_Icc] at hk; dsimp only [c]; rw [dite_eq_left ⟨by omega, by omega⟩]
  rwa [← hsum_eq]

private theorem card_filter_Ico_fin {n r l : ℕ} (hrn : r ≤ n) (hlr : l ≤ r) :
    (Finset.univ.filter (fun k : Fin n ↦ r - l ≤ (k : ℕ) ∧ (k : ℕ) < r)).card = l := by
  have hbij : (Finset.univ.filter (fun k : Fin n ↦ r - l ≤ (k : ℕ) ∧ (k : ℕ) < r)).card =
      (Finset.univ : Finset (Fin l)).card :=
    Finset.card_bij
      (fun k hk ↦ (⟨(k : ℕ) - (r - l), by rw [Finset.mem_filter] at hk; omega⟩ : Fin l))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by
        rw [Finset.mem_filter] at hk₁ hk₂
        have hval := congrArg Fin.val hEq
        change (k₁ : ℕ) - (r - l) = (k₂ : ℕ) - (r - l) at hval; exact Fin.ext (by omega))
      (fun i _ ↦ ⟨⟨r - l + i.1, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by change r - l ≤ r - l + i.1 ∧ r - l + i.1 < r; omega⟩, by
        ext; change r - l + i.1 - (r - l) = i.1; omega⟩)
  exact hbij.trans (Finset.card_fin l)

private theorem hasLaw_inner_noise_div {ε : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (k : Fin n) :
    HasLaw (fun ω ↦ ⟪ε ω, u k⟫ / σ) (gaussianReal 0 1) P := by
  have hmul := gaussianReal_const_mul (hasLaw_inner_noise hε u k) σ⁻¹
  have hvar : NNReal.mk (σ⁻¹ ^ 2) (sq_nonneg _) * Real.toNNReal (σ ^ 2) = 1 := by
    ext; simp [sq_nonneg σ, hσ.ne']
  rw [mul_zero, hvar] at hmul
  exact hmul.congr (Eventually.of_forall fun ω ↦ by dsimp only; rw [div_eq_inv_mul])

/-- Explicit chi-squared CDF upper bound `Q_r(K, β*, σ²) ≤ f̅_r(K, β*, σ²)` for
`D_{m*} + 1 ≤ r ≤ min n p`. -/
theorem termQ_le_upperF {X : Matrix (Fin n) (Fin p) ℝ} {βStar : Fin p → ℝ}
    {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {ε Y : Ω → EuclideanSpace ℝ (Fin n)} {σ K : ℝ}
    (hX : LinearIndependent ℝ (firstCol X)) (hu : IsAdaptedOrthonormalBasis X u)
    (hmStar : trueModel X βStar ∈ modelCollection X) (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianNoiseLaw n σ) P)
    (hY : ∀ ω, Y ω = designVec X βStar + ε ω)
    {r : ℕ} (hr1 : modelDim (trueModel X βStar) + 1 ≤ r) (hr2 : r ≤ min n p) :
    termQ P Y u σ K r ≤ upperF X u βStar σ K r := by
  have : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hrn : r ≤ n := hr2.trans (Nat.min_le_left n p)
  set D := modelDim (trueModel X βStar)
  have h1sub_nn : 0 ≤ 1 - termQ P Y u σ K r := sub_nonneg.mpr (termQ_le_one P Y u σ K r)
  rw [upperF_def, le_sub_comm]
  refine max_le ?_ ?_
  · rw [upperFNoiseMax_def]
    refine fold_max_le _ 0 _ h1sub_nn fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hlr : l ≤ r := hl.2.trans (Nat.sub_le r D)
    rw [le_sub_comm, one_sub_chiSqCDF_eq_measureReal_Ioi]
    let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ r - l ≤ (k : ℕ) ∧ (k : ℕ) < r)
    have hcard : Fintype.card S = l := (Fintype.card_coe S).trans (card_filter_Ico_fin hrn hlr)
    have hind_S : iIndepFun (fun (k : S) ω ↦ ⟪Y ω, u k.1⟫ / σ) P :=
      (iIndepFun_inner_response_div hε u hY).precomp Subtype.val_injective
    have hlaw_S : ∀ k : S, HasLaw (fun ω ↦ ⟪Y ω, u k.1⟫ / σ) (gaussianReal 0 1) P := fun k ↦ by
      have hk_mem := (Finset.mem_filter.mp k.2).2
      exact hasLaw_inner_response_div_of_modelDim_le hX hσ hε hu hmStar hY (by omega)
    have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hind_S hlaw_S
    rw [hcard] at hsum_law
    rw [← Set.Ioi_def,
      ← hsum_law.measureReal_eq (p := fun w : ℝ ↦ (l : ℝ) * K < w) measurableSet_Ioi, termQ_def]
    refine measureReal_mono fun ω hω ↦ ?_
    have hstep := hω (r - l) (by omega)
    have hsub_cast : (r : ℝ) - ((r - l : ℕ) : ℝ) = (l : ℝ) := by rw [Nat.cast_sub hlr]; ring
    rw [hsub_cast] at hstep
    change (l : ℝ) * K < ∑ k : S, (⟪Y ω, u k.1⟫ / σ) ^ 2
    have hsum_div : (∑ k : S, (⟪Y ω, u k.1⟫ / σ) ^ 2) = (∑ k ∈ S, ⟪Y ω, u k⟫ ^ 2) / σ ^ 2 := by
      rw [Finset.sum_coe_sort S (fun k ↦ (⟪Y ω, u k⟫ / σ) ^ 2), Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ div_pow _ _ 2
    rw [hsum_div, lt_div_iff₀ (sq_pos_of_pos hσ)]; linarith
  · rw [upperFSignalMax_def]
    refine fold_max_le _ 0 _ h1sub_nn fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hlr : l ≤ r := hl.2
    rw [le_sub_comm, one_sub_chiSqCDF_eq_measureReal_Ioi]
    let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ r - l ≤ (k : ℕ) ∧ (k : ℕ) < r)
    have hcard : Fintype.card S = l := (Fintype.card_coe S).trans (card_filter_Ico_fin hrn hlr)
    have hind_S : iIndepFun (fun (k : S) ω ↦ ⟪ε ω, u k.1⟫ / σ) P :=
      ((iIndepFun_inner_noise hε u).comp (fun _ t ↦ t / σ) (fun _ ↦ by fun_prop)).precomp
        Subtype.val_injective
    have hlaw_S : ∀ k : S, HasLaw (fun ω ↦ ⟪ε ω, u k.1⟫ / σ) (gaussianReal 0 1) P :=
      fun k ↦ hasLaw_inner_noise_div hσ hε u k.1
    have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hind_S hlaw_S
    rw [hcard] at hsum_law
    set sigSum : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) + l ∧ (k : ℕ) < D),
      ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2
    rw [← Set.Ioi_def,
      ← hsum_law.measureReal_eq (p := fun w : ℝ ↦ (l : ℝ) * K / 2 - sigSum < w) measurableSet_Ioi,
      termQ_def]
    refine measureReal_mono fun ω hω ↦ ?_
    have hstep := hω (r - l) (by omega)
    have hsub_cast : (r : ℝ) - ((r - l : ℕ) : ℝ) = (l : ℝ) := by rw [Nat.cast_sub hlr]; ring
    rw [hsub_cast] at hstep
    have hsum_le : ∑ k ∈ S, ⟪Y ω, u k⟫ ^ 2 ≤
        2 * ∑ k ∈ S, ⟪designVec X βStar, u k⟫ ^ 2 + 2 * ∑ k ∈ S, ⟪ε ω, u k⟫ ^ 2 := by
      calc
        ∑ k ∈ S, ⟪Y ω, u k⟫ ^ 2 ≤
            ∑ k ∈ S, (2 * ⟪designVec X βStar, u k⟫ ^ 2 + 2 * ⟪ε ω, u k⟫ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [hY ω, inner_add_left]; nlinarith [sq_nonneg (⟪designVec X βStar, u k⟫ - ⟪ε ω, u k⟫)]
        _ = 2 * ∑ k ∈ S, ⟪designVec X βStar, u k⟫ ^ 2 + 2 * ∑ k ∈ S, ⟪ε ω, u k⟫ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsig_eq : ∑ k ∈ S, ⟪designVec X βStar, u k⟫ ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ) + l ∧ (k : ℕ) < D),
          ⟪designVec X βStar, u k⟫ ^ 2 := by
      symm; refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hkS hknot ↦ ?_)
      · rw [Finset.mem_filter] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by omega, by omega⟩⟩
      · have hkS' : r - l ≤ (k : ℕ) ∧ (k : ℕ) < r := (Finset.mem_filter.mp hkS).2
        have hkD : D ≤ (k : ℕ) := by
          by_contra hlt
          exact hknot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨by omega, Nat.lt_of_not_ge hlt⟩⟩)
        rw [inner_designVec_eq_zero_of_modelDim_le hX hu hmStar hkD, zero_pow two_ne_zero]
    have hsig_div : sigSum = (∑ k ∈ S, ⟪designVec X βStar, u k⟫ ^ 2) / σ ^ 2 := by
      dsimp only [sigSum]; rw [hsig_eq, Finset.sum_div]
    have hnoise_div : (∑ k : S, (⟪ε ω, u k.1⟫ / σ) ^ 2) = (∑ k ∈ S, ⟪ε ω, u k⟫ ^ 2) / σ ^ 2 := by
      rw [Finset.sum_coe_sort S (fun k ↦ (⟪ε ω, u k⟫ / σ) ^ 2), Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ div_pow _ _ 2
    change (l : ℝ) * K / 2 - sigSum < ∑ k : S, (⟪ε ω, u k.1⟫ / σ) ^ 2
    rw [hsig_div, hnoise_div, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (sq_pos_of_pos hσ)]
    linarith

end RecurrenceAndTermQBounds

section KschischangBounds

variable {n p : ℕ}

/-! ### Part 4: Kschischang's Complementary Error Function Bounds and `lowerF` Lower Bound -/

/-- Representation `erfc(x) = 2 (1 - F_{𝒩(0, 1/2)}(x))` in terms of the centered Gaussian law of
variance `1 / 2`. -/
theorem erfc_eq_two_mul_one_sub_cdf_half (x : ℝ) :
    TauCeti.Real.erfc x =
      2 * (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 (1 / 2)) x) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [TauCeti.Probability.cdf_gaussianReal_eq 0 hv x, TauCeti.Real.erfc_def]
  have htwo : (2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) = 1 := by norm_num
  rw [htwo, Real.sqrt_one, sub_zero, div_one]; ring

/-- Kschischang's lower bound `2 e^{-x²} / (√π (x + √(x² + 2))) ≤ erfc(x)` for `x ≥ 0`. -/
theorem kschischang_erfc_lower {x : ℝ} (hx : 0 ≤ x) :
    2 * Real.exp (-x ^ 2) / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) ≤
      TauCeti.Real.erfc x := by
  have hbirn := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ
    (Real.sqrt 2 * x)
  rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two,
    mul_div_cancel_left₀ x (Real.sqrt_ne_zero'.mpr zero_lt_two)] at hbirn
  have hpdf : gaussianPDFReal 0 1 (Real.sqrt 2 * x) =
      (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sqrt_mul zero_le_two,
      mul_pow, Real.sq_sqrt zero_le_two]; congr 2; ring
  have hrad : Real.sqrt ((Real.sqrt 2 * x) ^ 2 + 4) + Real.sqrt 2 * x =
      Real.sqrt 2 * (x + Real.sqrt (x ^ 2 + 2)) := by
    have h4 : (Real.sqrt 2 * x) ^ 2 + 4 = 2 * (x ^ 2 + 2) := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
    rw [h4, Real.sqrt_mul zero_le_two]; ring
  rw [hpdf, hrad] at hbirn
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hden_pos : 0 < x + Real.sqrt (x ^ 2 + 2) :=
    add_pos_of_nonneg_of_pos hx (Real.sqrt_pos.mpr (by positivity))
  have hlhs : 2 * (2 * ((Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) /
      (Real.sqrt 2 * (x + Real.sqrt (x ^ 2 + 2)))) =
      2 * Real.exp (-x ^ 2) / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) := by
    field_simp [hs2, hspi, hden_pos.ne']; rw [Real.sq_sqrt zero_le_two]
  linarith

/-- Kschischang's upper bound `erfc(x) ≤ e^{-x²} / (√π x)` for `x > 0`. -/
theorem kschischang_erfc_upper {x : ℝ} (hx : 0 < x) :
    TauCeti.Real.erfc x ≤ Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) := by
  have hgord := ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal (Real.sqrt 2 * x)
  rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two,
    mul_div_cancel_left₀ x (Real.sqrt_ne_zero'.mpr zero_lt_two)] at hgord
  have hpdf : gaussianPDFReal 0 1 (Real.sqrt 2 * x) =
      (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sqrt_mul zero_le_two,
      mul_pow, Real.sq_sqrt zero_le_two]; congr 2; ring
  rw [hpdf] at hgord
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hspi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [le_div_iff₀ (mul_pos hspi_pos hx)]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hmul := mul_lt_mul_of_pos_left hgord (mul_pos hs2_pos hspi_pos)
  have hrhs : Real.sqrt 2 * Real.sqrt Real.pi *
      ((Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) = Real.exp (-x ^ 2) :=
    mul_inv_cancel_left₀ (mul_pos hs2_pos hspi_pos).ne' _
  have hlhs : Real.sqrt 2 * Real.sqrt Real.pi *
      (Real.sqrt 2 * x * (TauCeti.Real.erfc x / 2)) =
      TauCeti.Real.erfc x * (Real.sqrt Real.pi * x) := by
    linear_combination (Real.sqrt Real.pi * x * TauCeti.Real.erfc x / 2) * hsq2
  linarith

/-- Explicit noise-independent lower bound
`2 √2 / (√π (√(r K) + √(r K + 4))) e^{-r K / 2} ≤ f̲_r(K, β*, σ²)` for `D_{m*} + 1 ≤ r` and
`K > 0`. -/
theorem kschischang_le_lowerF (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 0 < K) {r : ℕ} (hr : modelDim (trueModel X βStar) + 1 ≤ r) :
    2 * Real.sqrt 2 /
        (Real.sqrt Real.pi * (Real.sqrt ((r : ℝ) * K) + Real.sqrt ((r : ℝ) * K + 4))) *
        Real.exp (-((r : ℝ) * K) / 2) ≤
      lowerF X u βStar σ K r := by
  have hg_le := lowerG_le_lowerF X u βStar σ hK.le (r := r) (by omega)
  rw [lowerG_of_modelDim_lt X u βStar σ K (Nat.lt_of_succ_le hr),
    one_sub_stdNormalCDF_eq_erfc_div_two, mul_div_cancel₀ _ two_ne_zero] at hg_le
  set z : ℝ := Real.sqrt ((r : ℝ) * K) / Real.sqrt 2
  refine le_trans ?_ ((kschischang_erfc_lower (div_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))).trans hg_le)
  apply le_of_eq
  have hrK_nn : 0 ≤ (r : ℝ) * K := mul_nonneg (Nat.cast_nonneg r) hK.le
  have hz_sq : -z ^ 2 = -((r : ℝ) * K) / 2 := by
    dsimp only [z]; rw [div_pow, Real.sq_sqrt hrK_nn, Real.sq_sqrt zero_le_two]; ring
  have hz_rad : z + Real.sqrt (z ^ 2 + 2) =
      (Real.sqrt ((r : ℝ) * K) + Real.sqrt ((r : ℝ) * K + 4)) / Real.sqrt 2 := by
    have hinner : z ^ 2 + 2 = ((r : ℝ) * K + 4) / 2 := by
      dsimp only [z]; rw [div_pow, Real.sq_sqrt hrK_nn, Real.sq_sqrt zero_le_two]; ring
    rw [hinner, Real.sqrt_div (by positivity : 0 ≤ (r : ℝ) * K + 4)]; dsimp only [z]; ring
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsum_ne : Real.sqrt ((r : ℝ) * K) + Real.sqrt ((r : ℝ) * K + 4) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by positivity))).ne'
  rw [hz_sq, hz_rad]; field_simp [hs2, hspi, hsum_ne]

end KschischangBounds

section LaurentMassartAndAsymptotics

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Part 5: Laurent–Massart Chi-Squared Inequality, Exponential Bounds, and `K → +∞` Limits -/

private theorem map_sum_sq_std_pi_eq_chiSquared (l : ℕ) :
    (Measure.pi fun _ : Fin l ↦ gaussianReal 0 1).map (fun v : Fin l → ℝ ↦ ∑ i : Fin l, v i ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (l : ℝ) := by
  have h := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin l) (1 : ℝ≥0)
  have hid : (fun y : ℝ ↦ ((1 : ℝ≥0) : ℝ) * y) = id := by ext y; simp
  rw [Fintype.card_fin, hid, Measure.map_id] at h; exact h

/-- Laurent–Massart closed upper-tail inequality `χ²(l)([l + 2 √(l x) + 2 x, ∞)) ≤ e^{-x}` for
`x ≥ 0`. -/
theorem laurent_massart_chiSquaredMeasure_ge (l : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (TauCeti.Probability.chiSquaredMeasure (l : ℝ)).real
        {w : ℝ | (l : ℝ) + 2 * Real.sqrt ((l : ℝ) * x) + 2 * x ≤ w} ≤ Real.exp (-x) := by
  have hmeas : Measurable (fun v : Fin l → ℝ ↦ ∑ i : Fin l, v i ^ 2) := by fun_prop
  change (TauCeti.Probability.chiSquaredMeasure (l : ℝ)).real
      (Set.Ici ((l : ℝ) + 2 * Real.sqrt ((l : ℝ) * x) + 2 * x)) ≤ Real.exp (-x)
  rw [← map_sum_sq_std_pi_eq_chiSquared l, map_measureReal_apply hmeas measurableSet_Ici]
  exact ProbabilityTheory.measureReal_sum_sq_ge_laurent_massart l hx

/-- Laurent–Massart strict upper-tail inequality `χ²(l)((l + 2 √(l x) + 2 x, ∞)) ≤ e^{-x}` for
`x ≥ 0`. -/
theorem laurent_massart_chiSquaredMeasure (l : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (TauCeti.Probability.chiSquaredMeasure (l : ℝ)).real
        {w : ℝ | (l : ℝ) + 2 * Real.sqrt ((l : ℝ) * x) + 2 * x < w} ≤ Real.exp (-x) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (l : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg l)
  exact (measureReal_mono Ioi_subset_Ici_self).trans (laurent_massart_chiSquaredMeasure_ge l hx)

/-- Random-variable form of the Laurent–Massart inequality: for `W ∼ χ²(l)` and `x ≥ 0`,
`P(W - l > 2 √(l x) + 2 x) ≤ e^{-x}`. -/
theorem laurent_massart_of_hasLaw_chiSquared {W : Ω → ℝ} {l : ℕ} {x : ℝ}
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure (l : ℝ)) P) (hx : 0 ≤ x) :
    P.real {ω | 2 * Real.sqrt ((l : ℝ) * x) + 2 * x < W ω - (l : ℝ)} ≤ Real.exp (-x) := by
  have hmeas : MeasurableSet {w : ℝ | 2 * Real.sqrt ((l : ℝ) * x) + 2 * x < w - (l : ℝ)} :=
    measurableSet_lt measurable_const (measurable_id.sub measurable_const)
  rw [hW.measureReal_eq (p := fun w : ℝ ↦ 2 * Real.sqrt ((l : ℝ) * x) + 2 * x < w - (l : ℝ)) hmeas]
  have hset : {w : ℝ | 2 * Real.sqrt ((l : ℝ) * x) + 2 * x < w - (l : ℝ)} =
      {w : ℝ | (l : ℝ) + 2 * Real.sqrt ((l : ℝ) * x) + 2 * x < w} := by
    ext w; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]; exact laurent_massart_chiSquaredMeasure l hx

private theorem one_sub_chiSqCDF_mul_le_exp {l : ℕ} (hl : 1 ≤ l) {K : ℝ} (hK : 1 < K) :
    1 - chiSqCDF l ((l : ℝ) * K) ≤
      Real.exp ((l : ℝ) * Real.sqrt (2 * K - 1) / 2) * Real.exp (-((l : ℝ) * K) / 2) := by
  rw [one_sub_chiSqCDF_eq_measureReal_Ioi]
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  set s : ℝ := Real.sqrt (2 * K - 1)
  have hs_gt : 1 < s := by dsimp only [s]; rw [Real.lt_sqrt zero_le_one]; linarith
  have hs_sq : s ^ 2 = 2 * K - 1 := Real.sq_sqrt (by linarith)
  set x : ℝ := (l : ℝ) / 4 * (1 - s) ^ 2
  have hx_nn : 0 ≤ x := by positivity
  have hlx : Real.sqrt ((l : ℝ) * x) = (l : ℝ) / 2 * (s - 1) := by
    have hprod : (l : ℝ) * x = ((l : ℝ) / 2 * (s - 1)) ^ 2 := by dsimp only [x]; ring
    rw [hprod, Real.sqrt_sq (mul_nonneg (by positivity) (by linarith))]
  have hquad : (l : ℝ) + 2 * Real.sqrt ((l : ℝ) * x) + 2 * x = (l : ℝ) * K := by
    rw [hlx]; dsimp only [x]; linear_combination ((l : ℝ) / 2) * hs_sq
  have hexp : -x = (l : ℝ) * s / 2 + -((l : ℝ) * K) / 2 := by
    dsimp only [x]; linear_combination -((l : ℝ) / 4) * hs_sq
  have hset : Set.Ioi ((l : ℝ) * K) =
      {w : ℝ | (l : ℝ) + 2 * Real.sqrt ((l : ℝ) * x) + 2 * x < w} := by rw [hquad]; rfl
  rw [hset, ← Real.exp_add, ← hexp]; exact laurent_massart_chiSquaredMeasure l hx_nn

/-- Exponential upper bound on `upperF` with exponent `(r - D_{m*})`: for `D_{m*} + 1 ≤ r` and
`1 < K`,
`f̅_r(K, β*, σ²) ≤ exp((r - D_{m*}) √(2K - 1) / 2) exp(-(r - D_{m*}) K / 2)`. -/
theorem upperF_le_exp_sub_modelDim (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 1 < K) {r : ℕ} (hr : modelDim (trueModel X βStar) + 1 ≤ r) :
    upperF X u βStar σ K r ≤
      Real.exp (((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) * Real.sqrt (2 * K - 1) / 2) *
        Real.exp (-(((r : ℝ) - (modelDim (trueModel X βStar) : ℝ)) * K) / 2) := by
  set m := r - modelDim (trueModel X βStar)
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (r : ℝ) - (modelDim (trueModel X βStar) : ℝ) := Nat.cast_sub (by omega)
  rw [← hm_cast]
  exact (upperF_le_one_sub_chiSqCDF_noise X u βStar σ K hm1 le_rfl).trans
    (one_sub_chiSqCDF_mul_le_exp hm1 hK)

/-- Noise-regime `l = 1` exponential upper bound on `upperF`: for `D_{m*} + 1 ≤ r` and `1 < K`,
`f̅_r(K, β*, σ²) ≤ exp(√(2K - 1) / 2) exp(-K / 2)`. -/
theorem upperF_le_exp_noise (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {K : ℝ} (hK : 1 < K) {r : ℕ} (hr : modelDim (trueModel X βStar) + 1 ≤ r) :
    upperF X u βStar σ K r ≤ Real.exp (Real.sqrt (2 * K - 1) / 2) * Real.exp (-K / 2) := by
  have h1 : 1 ≤ r - modelDim (trueModel X βStar) := by omega
  simpa using (upperF_le_one_sub_chiSqCDF_noise X u βStar σ K le_rfl h1).trans
    (one_sub_chiSqCDF_mul_le_exp le_rfl hK)

/-- Sharp signal-regime exponential upper bound on `upperF` at `l = r`. -/
theorem upperF_le_exp_signal_tight (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ)
    {σ K : ℝ} (hσ : 0 < σ) {r : ℕ} (hd : 1 ≤ modelDim (trueModel X βStar))
    (hr : modelDim (trueModel X βStar) + 1 ≤ r)
    (hK : 2 < K - 2 / (r : ℝ) *
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < modelDim (trueModel X βStar)),
        ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2) :
    upperF X u βStar σ K r ≤
      Real.exp ((1 / (2 * σ ^ 2)) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < modelDim (trueModel X βStar)),
            ⟪designVec X βStar, u k⟫ ^ 2) *
        Real.exp (((r : ℝ) / 2) *
          Real.sqrt (K - 1 - 2 / (r : ℝ) *
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < modelDim (trueModel X βStar)),
              ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2)) *
        Real.exp (-((r : ℝ) * K) / 4) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ2_ne : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  set S : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < modelDim (trueModel X βStar)),
    ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2
  have hfilter_eq : Finset.univ.filter
      (fun k : Fin n ↦ r ≤ (k : ℕ) + r ∧ (k : ℕ) < modelDim (trueModel X βStar)) =
      Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < modelDim (trueModel X βStar)) := by
    ext k; simp
  have hsig_le := upperF_le_one_sub_chiSqCDF_signal X u βStar σ K (l := r) (by omega) le_rfl
  rw [hfilter_eq] at hsig_le
  change upperF X u βStar σ K r ≤ 1 - chiSqCDF r ((r : ℝ) * K / 2 - S) at hsig_le
  rw [one_sub_chiSqCDF_eq_measureReal_Ioi] at hsig_le
  set A : ℝ := K - 1 - 2 / (r : ℝ) * S
  have hA_gt : 1 < A := by dsimp only [A]; linarith
  set s : ℝ := Real.sqrt A
  have hs_gt : 1 < s := by dsimp only [s]; rw [Real.lt_sqrt zero_le_one]; linarith
  have hs_sq : s ^ 2 = A := Real.sq_sqrt (by linarith)
  set x : ℝ := (r : ℝ) / 4 * (1 - s) ^ 2
  have hx_nn : 0 ≤ x := by positivity
  have hrx : Real.sqrt ((r : ℝ) * x) = (r : ℝ) / 2 * (s - 1) := by
    have hprod : (r : ℝ) * x = ((r : ℝ) / 2 * (s - 1)) ^ 2 := by dsimp only [x]; ring
    rw [hprod, Real.sqrt_sq (mul_nonneg (by positivity) (by linarith))]
  have hquad : (r : ℝ) + 2 * Real.sqrt ((r : ℝ) * x) + 2 * x = (r : ℝ) * K / 2 - S := by
    rw [hrx]; dsimp only [x]
    have h1 : (r : ℝ) + 2 * ((r : ℝ) / 2 * (s - 1)) + 2 * ((r : ℝ) / 4 * (1 - s) ^ 2) =
        (r : ℝ) / 2 * (s ^ 2 + 1) := by ring
    rw [h1, hs_sq]; dsimp only [A]; field_simp [hr_pos.ne']; ring
  have hS_half : S / 2 = (1 / (2 * σ ^ 2)) *
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < modelDim (trueModel X βStar)),
        ⟪designVec X βStar, u k⟫ ^ 2 := by
    dsimp only [S]; rw [← Finset.sum_div]; field_simp [hσ2_ne]
  have hexp : -x = ((1 / (2 * σ ^ 2)) *
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < modelDim (trueModel X βStar)),
        ⟪designVec X βStar, u k⟫ ^ 2) + ((r : ℝ) / 2 * s) + (-((r : ℝ) * K) / 4) := by
    rw [← hS_half]; dsimp only [x]
    have h1 : -((r : ℝ) / 4 * (1 - s) ^ 2) = -((r : ℝ) / 4 * (s ^ 2 - 2 * s + 1)) := by ring
    rw [h1, hs_sq]; dsimp only [A]; field_simp [hr_pos.ne']; ring
  have hset : Set.Ioi ((r : ℝ) * K / 2 - S) =
      {w : ℝ | (r : ℝ) + 2 * Real.sqrt ((r : ℝ) * x) + 2 * x < w} := by rw [hquad]; rfl
  refine hsig_le.trans ?_
  rw [hset, ← Real.exp_add, ← Real.exp_add, ← hexp]
  exact laurent_massart_chiSquaredMeasure r hx_nn

/-- Signal-regime exponential upper bound on `upperF`: for `1 ≤ D_{m*}`, `D_{m*} + 1 ≤ r`, `σ > 0`,
and `2 < K - (2 / r) ∑_{k < D_{m*}} ⟪X β*, u_k⟫² / σ²`,
`f̅_r(K, β*, σ²) ≤ exp((1 / (2 σ²)) ∑_{k < D_{m*}} ⟪X β*, u_k⟫²) exp((r / 2) √K) exp(-r K / 4)`. -/
theorem upperF_le_exp_signal (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ)
    {σ K : ℝ} (hσ : 0 < σ) {r : ℕ} (hd : 1 ≤ modelDim (trueModel X βStar))
    (hr : modelDim (trueModel X βStar) + 1 ≤ r)
    (hK : 2 < K - 2 / (r : ℝ) *
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < modelDim (trueModel X βStar)),
        ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2) :
    upperF X u βStar σ K r ≤
      Real.exp ((1 / (2 * σ ^ 2)) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < modelDim (trueModel X βStar)),
            ⟪designVec X βStar, u k⟫ ^ 2) *
        Real.exp (((r : ℝ) / 2) * Real.sqrt K) * Real.exp (-((r : ℝ) * K) / 4) := by
  refine (upperF_le_exp_signal_tight X u βStar hσ hd hr hK).trans ?_
  set S : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < modelDim (trueModel X βStar)),
    ⟪designVec X βStar, u k⟫ ^ 2 / σ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (sq_pos_of_pos hσ).le
  have hsub_nn : 0 ≤ 2 / (r : ℝ) * S := mul_nonneg (by positivity) hS_nn
  have hexp_le : Real.exp (((r : ℝ) / 2) * Real.sqrt (K - 1 - 2 / (r : ℝ) * S)) ≤
      Real.exp (((r : ℝ) / 2) * Real.sqrt K) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)) (Real.exp_nonneg _)

private theorem tendsto_sqrt_const_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun K : ℝ ↦ Real.sqrt (c * K)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop hc tendsto_id)

private theorem tendsto_stdNormalCDF_add_const {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) (c : ℝ) :
    Tendsto (fun K ↦ stdNormalCDF (f K + c)) atTop (𝓝 1) :=
  tendsto_stdNormalCDF_atTop.comp (tendsto_atTop_add_const_right atTop c hf)

private theorem tendsto_stdNormalCDF_sub_const {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) (c : ℝ) :
    Tendsto (fun K ↦ stdNormalCDF (f K - c)) atTop (𝓝 1) := by
  simpa only [sub_eq_add_neg] using tendsto_stdNormalCDF_add_const hf (-c)

theorem tendsto_lowerG_atTop (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {l : ℕ} (hl : 1 ≤ l) : Tendsto (fun K ↦ lowerG X u βStar σ K l) atTop (𝓝 0) := by
  have hsqrt := tendsto_sqrt_const_mul_atTop (Nat.cast_pos.mpr hl)
  by_cases hld : l ≤ modelDim (trueModel X βStar)
  · simp_rw [lowerG_of_le_modelDim X u βStar σ _ hl hld]
    set c := ⟪designVec X βStar, u ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩⟫ / σ
    have hlim := (tendsto_const_nhds (x := (2 : ℝ))).sub
      ((tendsto_stdNormalCDF_sub_const hsqrt c).add (tendsto_stdNormalCDF_add_const hsqrt c))
    rwa [show (2 : ℝ) - (1 + 1) = 0 by ring] at hlim
  · push Not at hld
    simp_rw [lowerG_of_modelDim_lt X u βStar σ _ hld]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_stdNormalCDF_atTop.comp hsqrt)).const_mul 2

theorem tendsto_lowerH_atTop (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {l : ℕ} (hl : 1 ≤ l) : Tendsto (fun K ↦ lowerH X u βStar σ K l) atTop (𝓝 0) := by
  have hsqrt_l := tendsto_sqrt_const_mul_atTop (Nat.cast_pos.mpr hl)
  have hsqrt_1 := Real.tendsto_sqrt_atTop
  by_cases hcond : 2 ≤ l ∧ l ≤ modelDim (trueModel X βStar)
  · simp_rw [lowerH_of_le_modelDim X u βStar σ _ hcond.1 hcond.2]
    set c := ⟪designVec X βStar, u ⟨l - 1, by have := modelDim_le (trueModel X βStar); omega⟩⟫ / σ
    simpa using ((tendsto_stdNormalCDF_sub_const hsqrt_l c).add
      (tendsto_stdNormalCDF_add_const hsqrt_l c)).sub
      ((tendsto_stdNormalCDF_sub_const hsqrt_1 c).add (tendsto_stdNormalCDF_add_const hsqrt_1 c))
  · have hfun : (fun K ↦ lowerH X u βStar σ K l) =
        fun K ↦ 2 * (stdNormalCDF (Real.sqrt ((l : ℝ) * K)) - stdNormalCDF (Real.sqrt K)) := by
      ext K; rw [lowerH_def, dite_eq_right hcond]
    rw [hfun]
    simpa using ((tendsto_stdNormalCDF_atTop.comp hsqrt_l).sub
      (tendsto_stdNormalCDF_atTop.comp hsqrt_1)).const_mul 2

/-- As `K → +∞`, `lowerF X u βStar σ K r → 0` for every index `r`. -/
theorem tendsto_lowerF_atTop (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    (r : ℕ) : Tendsto (fun K ↦ lowerF X u βStar σ K r) atTop (𝓝 0) := by
  induction r with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    cases m with
    | zero => exact tendsto_lowerG_atTop X u βStar σ le_rfl
    | succ k =>
      simp_rw [lowerF_add_two]
      simpa using (tendsto_lowerG_atTop X u βStar σ (by omega)).add
        ((tendsto_lowerH_atTop X u βStar σ (by omega)).mul ih)

/-- As `K → +∞`, `upperF X u βStar σ K r → 0` whenever `D_{m*} + 1 ≤ r`. -/
theorem tendsto_upperF_atTop (X : Matrix (Fin n) (Fin p) ℝ)
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (βStar : Fin p → ℝ) (σ : ℝ)
    {r : ℕ} (hr : modelDim (trueModel X βStar) + 1 ≤ r) :
    Tendsto (fun K ↦ upperF X u βStar σ K r) atTop (𝓝 0) := by
  have h1 : 1 ≤ r - modelDim (trueModel X βStar) := by omega
  have hmaj : Tendsto (fun K : ℝ ↦ 1 - chiSqCDF 1 K) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_chiSqCDF_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
    (fun K ↦ upperF_nonneg X u βStar σ K r) (fun K ↦ ?_)
  simpa using upperF_le_one_sub_chiSqCDF_noise X u βStar σ K le_rfl h1

end LaurentMassartAndAsymptotics

end Papers.arxiv_2302_01831
