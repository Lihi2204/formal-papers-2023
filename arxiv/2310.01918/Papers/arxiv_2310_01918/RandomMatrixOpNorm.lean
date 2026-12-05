module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2310_01918.Asymptotics
public import Papers.arxiv_2310_01918.MatrixHelpers

import PaperLib.Probability.SpikedSampleCovariance.EntryTruncation
import PaperLib.Probability.SpikedSampleCovariance.OperatorNormBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Operator-Norm Bounds for Rectangular i.i.d. Fourth-Moment Random Matrices

## Main declarations
* `IsIIDZeroMeanFourthMomentEntries`: Condition (III) predicate with transpose/submatrix closure.
* `measure_l2_opNorm_iid_gt_le`, `uniform_measure_l2_opNorm_iid_gt_le`: finite-size tail bounds.
* `l2_opNorm_iid_isBigOInProb_sqrt_add`, `l2_opNorm_iid_isBigOInProb_sqrt_cols`,
  `l2_opNorm_iid_isBigOInProb_sqrt_rows`: filter-asymptotic spectral-norm `O_P` bounds.

## Source correspondence
* Condition (III) (`aism.tex` Section 2) and noise norm bounds (`aism.tex` Section 6,
  `arXiv:2310.01918v2`).
* Note: `‖ε‖ = √n O_P(1)` holds when `m = O(n)` (`l2_opNorm_iid_isBigOInProb_sqrt_cols`),
  whereas unconditionally `‖ε‖ = O_P(√(m + n))` (`l2_opNorm_iid_isBigOInProb_sqrt_add`).
  See `README.md` (`## Formalization Notes`) for details.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

section ConditionIII

/-- Condition (III) for an `m × n` random matrix `E`: mutually independent, identically distributed,
almost-everywhere strongly measurable entries with zero mean and integrable fourth moment. -/
def IsIIDZeroMeanFourthMomentEntries {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m n : ℕ}
    (E : Ω → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  iIndepFun (fun ij : Fin m × Fin n ↦ fun ω ↦ E ω ij.1 ij.2) μ ∧
    (∀ i j, AEStronglyMeasurable (fun ω ↦ E ω i j) μ) ∧
    (∀ i₁ j₁ i₂ j₂, IdentDistrib (fun ω ↦ E ω i₁ j₁) (fun ω ↦ E ω i₂ j₂) μ μ) ∧
    (∀ i j, ∫ ω, E ω i j ∂μ = 0) ∧ (∀ i j, Integrable (fun ω ↦ (E ω i j) ^ 4) μ)

theorem isIIDZeroMeanFourthMomentEntries_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m n : ℕ} (E : Ω → Matrix (Fin m) (Fin n) ℝ) : IsIIDZeroMeanFourthMomentEntries μ E ↔
      iIndepFun (fun ij : Fin m × Fin n ↦ fun ω ↦ E ω ij.1 ij.2) μ ∧
        (∀ i j, AEStronglyMeasurable (fun ω ↦ E ω i j) μ) ∧
        (∀ i₁ j₁ i₂ j₂, IdentDistrib (fun ω ↦ E ω i₁ j₁) (fun ω ↦ E ω i₂ j₂) μ μ) ∧
        (∀ i j, ∫ ω, E ω i j ∂μ = 0) ∧ (∀ i j, Integrable (fun ω ↦ (E ω i j) ^ 4) μ) := by rfl

private lemma integrable_and_sq_of_pow_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hmeas : AEStronglyMeasurable f μ)
    (hf4 : Integrable (fun ω ↦ (f ω) ^ 4) μ) :
    Integrable f μ ∧ Integrable (fun ω ↦ (f ω) ^ 2) μ := by
  have hdom := hf4.add (integrable_const (1 : ℝ))
  refine ⟨Integrable.mono' hdom hmeas (ae_of_all _ fun ω ↦ ?_),
    Integrable.mono' hdom (hmeas.pow 2) (ae_of_all _ fun ω ↦ ?_)⟩
  · rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    have h1 : 2 * |f ω| ≤ (f ω) ^ 2 + 1 := by nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω)]
    nlinarith [sq_nonneg ((f ω) ^ 2 - 1), sq_nonneg ((f ω) ^ 2)]
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((f ω) ^ 2 - 1)]

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}
  {E : Ω → Matrix (Fin m) (Fin n) ℝ}

/-- Every entry of an `IsIIDZeroMeanFourthMomentEntries` matrix is integrable under finite `μ`. -/
theorem IsIIDZeroMeanFourthMomentEntries.integrable_entry [IsFiniteMeasure μ]
    (hE : IsIIDZeroMeanFourthMomentEntries μ E) (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ E ω i j) μ :=
  (integrable_and_sq_of_pow_four (hE.2.1 i j) (hE.2.2.2.2 i j)).1

/-- Every squared entry of an `IsIIDZeroMeanFourthMomentEntries` matrix is integrable. -/
theorem IsIIDZeroMeanFourthMomentEntries.integrable_sq_entry [IsFiniteMeasure μ]
    (hE : IsIIDZeroMeanFourthMomentEntries μ E) (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ (E ω i j) ^ 2) μ :=
  (integrable_and_sq_of_pow_four (hE.2.1 i j) (hE.2.2.2.2 i j)).2

/-- Transposing a random matrix preserves `IsIIDZeroMeanFourthMomentEntries`. -/
theorem IsIIDZeroMeanFourthMomentEntries.transpose (hE : IsIIDZeroMeanFourthMomentEntries μ E) :
    IsIIDZeroMeanFourthMomentEntries μ (fun ω ↦ (E ω)ᵀ) :=
  ⟨hE.1.precomp (fun _ _ hab ↦ Prod.ext (Prod.mk.inj hab).2 (Prod.mk.inj hab).1),
    fun i j ↦ hE.2.1 j i, fun i₁ j₁ i₂ j₂ ↦ hE.2.2.1 j₁ i₁ j₂ i₂,
    fun i j ↦ hE.2.2.2.1 j i, fun i j ↦ hE.2.2.2.2 j i⟩

/-- Extracting a submatrix along injective row and column maps preserves Condition (III). -/
theorem IsIIDZeroMeanFourthMomentEntries.submatrix {m' n' : ℕ}
    (hE : IsIIDZeroMeanFourthMomentEntries μ E) {r : Fin m' → Fin m} {c : Fin n' → Fin n}
    (hr : Function.Injective r) (hc : Function.Injective c) :
    IsIIDZeroMeanFourthMomentEntries μ (fun ω ↦ (E ω).submatrix r c) :=
  ⟨hE.1.precomp (fun _ _ hab ↦ Prod.ext (hr (Prod.mk.inj hab).1) (hc (Prod.mk.inj hab).2)),
    fun i j ↦ hE.2.1 (r i) (c j), fun i₁ j₁ i₂ j₂ ↦ hE.2.2.1 (r i₁) (c j₁) (r i₂) (c j₂),
    fun i j ↦ hE.2.2.2.1 (r i) (c j), fun i j ↦ hE.2.2.2.2 (r i) (c j)⟩

/-- Extracting rows along an injective map preserves `IsIIDZeroMeanFourthMomentEntries`. -/
theorem IsIIDZeroMeanFourthMomentEntries.submatrix_rows {m' : ℕ}
    (hE : IsIIDZeroMeanFourthMomentEntries μ E) {r : Fin m' → Fin m} (hr : Function.Injective r) :
    IsIIDZeroMeanFourthMomentEntries μ (fun ω ↦ (E ω).submatrix r id) :=
  hE.submatrix hr Function.injective_id

/-- Extracting columns along an injective map preserves `IsIIDZeroMeanFourthMomentEntries`. -/
theorem IsIIDZeroMeanFourthMomentEntries.submatrix_cols {n' : ℕ}
    (hE : IsIIDZeroMeanFourthMomentEntries μ E) {c : Fin n' → Fin n} (hc : Function.Injective c) :
    IsIIDZeroMeanFourthMomentEntries μ (fun ω ↦ (E ω).submatrix id c) :=
  hE.submatrix Function.injective_id hc

/-- All entries of an `IsIIDZeroMeanFourthMomentEntries` matrix share a common second moment. -/
theorem IsIIDZeroMeanFourthMomentEntries.entry_second_moment_eq
    (hE : IsIIDZeroMeanFourthMomentEntries μ E) (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m)
    (j₂ : Fin n) : ∫ ω, (E ω i₁ j₁) ^ 2 ∂μ = ∫ ω, (E ω i₂ j₂) ^ 2 ∂μ :=
  ((hE.2.2.1 i₁ j₁ i₂ j₂).comp (continuous_pow 2).measurable).integral_eq

/-- All entries of an `IsIIDZeroMeanFourthMomentEntries` matrix share a common fourth moment. -/
theorem IsIIDZeroMeanFourthMomentEntries.entry_fourth_moment_eq
    (hE : IsIIDZeroMeanFourthMomentEntries μ E) (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m)
    (j₂ : Fin n) : ∫ ω, (E ω i₁ j₁) ^ 4 ∂μ = ∫ ω, (E ω i₂ j₂) ^ 4 ∂μ :=
  ((hE.2.2.1 i₁ j₁ i₂ j₂).comp (continuous_pow 4).measurable).integral_eq
end

/-- Builds Condition (III) from mutual independence and a mean-zero `L⁴` reference variable `X₀`. -/
theorem isIIDZeroMeanFourthMomentEntries_of_identDistrib {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {μ : Measure Ω} {μ₀ : Measure Ω₀} {m n : ℕ}
    {E : Ω → Matrix (Fin m) (Fin n) ℝ} {X₀ : Ω₀ → ℝ}
    (hind : iIndepFun (fun ij : Fin m × Fin n ↦ fun ω ↦ E ω ij.1 ij.2) μ)
    (hid : ∀ i j, IdentDistrib (fun ω ↦ E ω i j) X₀ μ μ₀)
    (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0) (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀) :
    IsIIDZeroMeanFourthMomentEntries μ E :=
  ⟨hind, fun i j ↦ (hid i j).aemeasurable_fst.aestronglyMeasurable,
    fun i₁ j₁ i₂ j₂ ↦ (hid i₁ j₁).trans (hid i₂ j₂).symm,
    fun i j ↦ (hid i j).integral_eq.trans hX₀_mean,
    fun i j ↦ ((hid i j).comp (continuous_pow 4).measurable).integrable_iff.mpr hX₀_int4⟩

end ConditionIII

section FiniteSizeOpNorm

private noncomputable def refTruncMean {Ω₀ : Type*} [MeasurableSpace Ω₀] (X₀ : Ω₀ → ℝ)
    (μ₀ : Measure Ω₀) (n : ℕ) : ℝ := ∫ x, truncEntry (truncLevel n) (X₀ x) ∂μ₀
private noncomputable def refTruncVar {Ω₀ : Type*} [MeasurableSpace Ω₀] (X₀ : Ω₀ → ℝ)
    (μ₀ : Measure Ω₀) (n : ℕ) : ℝ :=
  ∫ x, (truncEntry (truncLevel n) (X₀ x) - refTruncMean X₀ μ₀ n) ^ 2 ∂μ₀
private noncomputable def tailFourthIntegrand {Ω₀ : Type*} (X₀ : Ω₀ → ℝ) (n : ℕ) (x : Ω₀) : ℝ :=
  if (40 : ℝ)⁻¹ * Real.sqrt (n : ℝ) < |X₀ x| then (X₀ x) ^ 4 else 0
private noncomputable def tailFourthMoment {Ω₀ : Type*} [MeasurableSpace Ω₀] (X₀ : Ω₀ → ℝ)
    (μ₀ : Measure Ω₀) (n : ℕ) : ℝ := ∫ x, tailFourthIntegrand X₀ n x ∂μ₀

private lemma tendsto_const_mul_rpow_inv_zero (C : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ C * ((n : ℝ) ^ α)⁻¹) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).div_atTop
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)

private lemma truncLevel_pow (n k : ℕ) : (truncLevel n) ^ k = (n : ℝ) ^ ((11 * k : ℝ) / 40) := by
  rw [truncLevel_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring

private lemma nat_log_two_le_rpow {N : ℕ} (hN : 0 < N) :
    (Nat.log 2 N : ℝ) ≤ 30 * (N : ℝ) ^ ((1 : ℝ) / 20) := by
  set t := Nat.log 2 N
  have h1 : (t : ℝ) / 30 ≤ (1 + 1 / 30 : ℝ) ^ t := by
    linarith [one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 30) t]
  have hpow : ((t : ℝ) / 30) ^ 20 ≤ (N : ℝ) := by
    calc ((t : ℝ) / 30) ^ 20 ≤ ((1 + 1 / 30 : ℝ) ^ t) ^ 20 := pow_le_pow_left₀ (by positivity) h1 20
      _ = ((1 + 1 / 30 : ℝ) ^ 20) ^ t := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 : ℝ) ^ t := pow_le_pow_left₀ (by positivity) (by norm_num) t
      _ ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hinv : (((t : ℝ) / 30) ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) = (t : ℝ) / 30 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  linarith [hinv.symm.le.trans (Real.rpow_le_rpow (by positivity) hpow (by norm_num))]

section
variable {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {μ : Measure Ω} {μ₀ : Measure Ω₀}
  {X₀ : Ω₀ → ℝ}

private lemma integrable_refTruncEntry [IsProbabilityMeasure μ₀]
    (hX₀_meas : AEStronglyMeasurable X₀ μ₀) {n : ℕ} (hn : 0 < n) :
    Integrable (fun x ↦ truncEntry (truncLevel n) (X₀ x)) μ₀ :=
  Integrable.of_bound
    (((measurable_truncEntry _).comp_aemeasurable hX₀_meas.aemeasurable).aestronglyMeasurable)
    (truncLevel n) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_truncEntry_le (truncLevel_pos hn).le (X₀ x))

private lemma abs_refTruncMean_le [IsProbabilityMeasure μ₀] (hX₀_meas : AEStronglyMeasurable X₀ μ₀)
    (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0) (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀) {n : ℕ}
    (hn : 0 < n) : |refTruncMean X₀ μ₀ n| ≤ (∫ x, (X₀ x) ^ 4 ∂μ₀) / (truncLevel n) ^ 3 := by
  have hsub : refTruncMean X₀ μ₀ n = -(∫ x, (X₀ x - truncEntry (truncLevel n) (X₀ x)) ∂μ₀) := by
    rw [refTruncMean, integral_sub (integrable_and_sq_of_pow_four hX₀_meas hX₀_int4).1
      (integrable_refTruncEntry hX₀_meas hn), hX₀_mean, zero_sub, neg_neg]
  rw [hsub, abs_neg]
  exact abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
    abs_nonneg _) (hX₀_int4.div_const _) (ae_of_all _ fun _ ↦
    abs_sub_truncEntry_le_div_cube (truncLevel_pos hn) _)).trans_eq (integral_div _ _))

private lemma refTruncVar_bounds [IsProbabilityMeasure μ₀] (hX₀_meas : AEStronglyMeasurable X₀ μ₀)
    (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀) {n : ℕ} (hn : 0 < n) :
    refTruncVar X₀ μ₀ n ≤ ∫ x, (X₀ x) ^ 2 ∂μ₀ ∧ (∫ x, (X₀ x) ^ 2 ∂μ₀) - refTruncVar X₀ μ₀ n ≤
      (∫ x, (X₀ x) ^ 4 ∂μ₀) / (truncLevel n) ^ 2 + (refTruncMean X₀ μ₀ n) ^ 2 := by
  have hL := truncLevel_pos hn; have hY_int := integrable_refTruncEntry (μ₀ := μ₀) hX₀_meas hn
  have hY2_int : Integrable (fun x ↦ (truncEntry (truncLevel n) (X₀ x)) ^ 2) μ₀ :=
    Integrable.of_bound (hY_int.aestronglyMeasurable.pow 2) ((truncLevel n) ^ 2) (ae_of_all _
      fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                 exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncEntry_le hL.le _) 2)
  have hX2_int := (integrable_and_sq_of_pow_four hX₀_meas hX₀_int4).2; set m := refTruncMean X₀ μ₀ n
  have hfun : (fun x ↦ (truncEntry (truncLevel n) (X₀ x) - m) ^ 2) = fun x ↦
      (truncEntry (truncLevel n) (X₀ x)) ^ 2 - (2 * m) * truncEntry (truncLevel n) (X₀ x) +
        m ^ 2 := by funext x; ring
  have h12 : Integrable (fun x ↦ (truncEntry (truncLevel n) (X₀ x)) ^ 2 -
      (2 * m) * truncEntry (truncLevel n) (X₀ x)) μ₀ := hY2_int.sub (hY_int.const_mul _)
  have hexp : refTruncVar X₀ μ₀ n = (∫ x, (truncEntry (truncLevel n) (X₀ x)) ^ 2 ∂μ₀) - m ^ 2 := by
    rw [refTruncVar, hfun, integral_add h12 (integrable_const _),
      integral_sub hY2_int (hY_int.const_mul _), integral_const_mul, integral_const, probReal_univ,
      one_smul]
    change (∫ x, (truncEntry (truncLevel n) (X₀ x)) ^ 2 ∂μ₀) - 2 * m * m + m ^ 2 = _; ring
  rw [hexp]
  have hle : ∫ x, (truncEntry (truncLevel n) (X₀ x)) ^ 2 ∂μ₀ ≤ ∫ x, (X₀ x) ^ 2 ∂μ₀ :=
    integral_mono hY2_int hX2_int fun x ↦ by
      rw [← sq_abs (truncEntry _ _), ← sq_abs (X₀ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncEntry_le_abs _ _) 2
  have hdiff : (∫ x, (X₀ x) ^ 2 ∂μ₀) - ∫ x, (truncEntry (truncLevel n) (X₀ x)) ^ 2 ∂μ₀ ≤
      (∫ x, (X₀ x) ^ 4 ∂μ₀) / (truncLevel n) ^ 2 := by
    rw [← integral_sub hX2_int hY2_int]
    exact (integral_mono (hX2_int.sub hY2_int) (hX₀_int4.div_const _)
      fun x ↦ sq_sub_truncEntry_sq_le_div_sq hL _).trans_eq (integral_div _ _)
  exact ⟨by nlinarith [sq_nonneg m], by linarith⟩

private lemma integrable_tailFourthIntegrand (hX₀_meas : AEStronglyMeasurable X₀ μ₀)
    (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀) (n : ℕ) :
    AEStronglyMeasurable (tailFourthIntegrand X₀ n) μ₀ ∧ Integrable (tailFourthIntegrand X₀ n) μ₀ ∧
      ∀ x, 0 ≤ tailFourthIntegrand X₀ n x ∧ ‖tailFourthIntegrand X₀ n x‖ ≤ (X₀ x) ^ 4 := by
  have hm : AEStronglyMeasurable (tailFourthIntegrand X₀ n) μ₀ :=
    ((Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (measurable_id.pow_const 4) measurable_const).comp_aemeasurable
        hX₀_meas.aemeasurable).aestronglyMeasurable
  have hbd : ∀ x, 0 ≤ tailFourthIntegrand X₀ n x ∧ ‖tailFourthIntegrand X₀ n x‖ ≤ (X₀ x) ^ 4 :=
    fun x ↦ by dsimp only [tailFourthIntegrand]; rw [Real.norm_eq_abs]; split_ifs
               · exact ⟨by positivity, by rw [abs_of_nonneg (by positivity)]⟩
               · exact ⟨le_rfl, by rw [abs_zero]; positivity⟩
  exact ⟨hm, Integrable.mono' hX₀_int4 hm (ae_of_all _ fun x ↦ (hbd x).2), hbd⟩

private lemma tendsto_tailFourthMoment_zero (hX₀_meas : AEStronglyMeasurable X₀ μ₀)
    (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀) :
    Tendsto (tailFourthMoment X₀ μ₀) atTop (𝓝 0) := by
  have hF := integrable_tailFourthIntegrand hX₀_meas hX₀_int4
  have hlim : ∀ᵐ x ∂μ₀, Tendsto (fun n ↦ tailFourthIntegrand X₀ n x) atTop (𝓝 0) :=
    ae_of_all _ fun x ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨Nat.ceil ((40 * |X₀ x|) ^ 2) + 1, fun n hn ↦ by
        have hle : 40 * |X₀ x| ≤ Real.sqrt (n : ℝ) := (Real.sqrt_sq (by positivity)).symm.le.trans
          (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)))
        have hnot : ¬ ((40 : ℝ)⁻¹ * Real.sqrt (n : ℝ) < |X₀ x|) := by linarith
        simp [tailFourthIntegrand, hnot]⟩)
  simpa [show tailFourthMoment X₀ μ₀ = fun n ↦ ∫ x, tailFourthIntegrand X₀ n x ∂μ₀ from rfl] using
    tendsto_integral_of_dominated_convergence (fun x ↦ (X₀ x) ^ 4) (fun n ↦ (hF n).1) hX₀_int4
      (fun n ↦ ae_of_all _ fun x ↦ ((hF n).2.2 x).2) hlim

private lemma centered_trunc_tail_le [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    (hX₀_meas : AEStronglyMeasurable X₀ μ₀) (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) (hσ : 0 < ∫ x, (X₀ x) ^ 2 ∂μ₀)
    (hvar_lb : (∫ x, (X₀ x) ^ 2 ∂μ₀) / 2 ≤ refTruncVar X₀ μ₀ n)
    (hmean_le : |refTruncMean X₀ μ₀ n| ≤ 1)
    (hstep : ((2 * Nat.log 2 n + 3 : ℝ) ^ 4 *
      (max (2 / Real.sqrt ((∫ x, (X₀ x) ^ 2 ∂μ₀) / 2)) 1 * truncLevel n) ^ 2) / (n : ℝ) ≤ 1 / 2)
    {E : Ω → Matrix (Fin m) (Fin n) ℝ} (hE : IsIIDZeroMeanFourthMomentEntries μ E)
    (hid : ∀ i j, IdentDistrib (fun ω ↦ E ω i j) X₀ μ μ₀) :
    μ.real {ω | Real.sqrt (32 * ∫ x, (X₀ x) ^ 2 ∂μ₀) * Real.sqrt (n : ℝ) <
        ‖Matrix.of fun i j ↦ truncEntry (truncLevel n) (E ω i j) - refTruncMean X₀ μ₀ n‖} ≤
      2 * (n : ℝ)⁻¹ := by
  set σSq := ∫ x, (X₀ x) ^ 2 ∂μ₀; set s_T := Real.sqrt (refTruncVar X₀ μ₀ n)
  have hs_lb : Real.sqrt (σSq / 2) ≤ s_T := Real.sqrt_le_sqrt hvar_lb
  have hs_pos : 0 < s_T := (Real.sqrt_pos.mpr (half_pos hσ)).trans_le hs_lb
  have hs_le : s_T ≤ Real.sqrt σSq := Real.sqrt_le_sqrt (refTruncVar_bounds hX₀_meas hX₀_int4 hn).1
  have hs_sq : s_T ^ 2 = refTruncVar X₀ μ₀ n := Real.sq_sqrt (by linarith)
  let φ : ℝ → ℝ := fun y ↦ (truncEntry (truncLevel n) y - refTruncMean X₀ μ₀ n) / s_T
  have hφ_meas : Measurable φ := ((measurable_truncEntry _).sub measurable_const).div_const _
  let φ2 : ℝ → ℝ := fun y ↦ (φ y) ^ 2
  let W : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ Matrix.of fun i j ↦ φ (E ω i j)
  set B := max (2 / Real.sqrt (σSq / 2)) 1 * truncLevel n; have hL1 := truncLevel_ge_one hn
  have hB1 : 1 ≤ B := (by ring : (1 : ℝ) = 1 * 1).trans_le
    (mul_le_mul (le_max_right _ _) hL1 zero_le_one (by positivity))
  have hbdd : ∀ y, |φ y| ≤ B := fun y ↦ by
    have hnum : |truncEntry (truncLevel n) y - refTruncMean X₀ μ₀ n| ≤ 2 * truncLevel n :=
      (abs_sub _ _).trans ((add_le_add (abs_truncEntry_le (truncLevel_pos hn).le y) hmean_le).trans
        (by linarith))
    rw [abs_div, abs_of_pos hs_pos]
    exact (div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr (half_pos hσ)) hs_lb).trans
      ((by ring : (2 * truncLevel n) / Real.sqrt (σSq / 2) =
        (2 / Real.sqrt (σSq / 2)) * truncLevel n).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hW_mean : ∀ i j, ∫ ω, W ω i j ∂μ = 0 := fun i j ↦ by
    refine ((hid i j).comp hφ_meas).integral_eq.trans ?_; simp only [Function.comp_apply, φ,
      integral_div, integral_sub (integrable_refTruncEntry hX₀_meas hn) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    change (refTruncMean X₀ μ₀ n - refTruncMean X₀ μ₀ n) / s_T = 0; simp
  have hW_var : ∀ i j, ∫ ω, (W ω i j) ^ 2 ∂μ = 1 := fun i j ↦ by
    refine ((hid i j).comp (hφ_meas.pow_const 2)).integral_eq.trans ?_
    have hfun : (fun x ↦ (φ2 ∘ X₀) x) = fun x ↦
        (truncEntry (truncLevel n) (X₀ x) - refTruncMean X₀ μ₀ n) ^ 2 / refTruncVar X₀ μ₀ n := by
      funext x; simp [φ2, φ, div_pow, hs_sq]
    rw [hfun, integral_div, ← refTruncVar, div_self (by linarith)]
  set k_pow : ℕ := 2 * Nat.log 2 n + 2
  have hstep' : ((k_pow + 1 : ℝ) ^ 4 * B ^ 2) / (n : ℝ) ≤ 1 / 2 := by
    convert hstep using 3; push_cast [k_pow]; ring
  have htail := measure_l2_opNorm_sampleCovariance_gt_le hm hn (Nat.succ_pos _) le_rfl
    (by simpa using hmn) hB1 (hE.1.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas))
    (fun i j ↦ (hφ_meas.comp_aemeasurable (hE.2.1 i j).aemeasurable).aestronglyMeasurable)
    hW_mean hW_var (fun _ _ _ ↦ hbdd _) hstep'
  have hN_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : {ω | Real.sqrt (32 * σSq) * Real.sqrt (n : ℝ) <
      ‖Matrix.of fun i j ↦ truncEntry (truncLevel n) (E ω i j) - refTruncMean X₀ μ₀ n‖} ⊆
      {ω | (32 * ((1 : ℕ) : ℝ)) < ‖((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)‖} := fun ω hω ↦ by
    have hscale : (Matrix.of fun i j ↦
        truncEntry (truncLevel n) (E ω i j) - refTruncMean X₀ μ₀ n) = s_T • W ω := by
      ext i j; simp [W, φ, mul_div_cancel₀ _ hs_pos.ne']
    have h1 : Real.sqrt σSq * (Real.sqrt 32 * Real.sqrt (n : ℝ)) < Real.sqrt σSq * ‖W ω‖ := by
      calc Real.sqrt σSq * (Real.sqrt 32 * Real.sqrt (n : ℝ))
          = Real.sqrt (32 * σSq) * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32)]; ring
        _ < ‖s_T • W ω‖ := by rwa [← hscale]
        _ ≤ Real.sqrt σSq * ‖W ω‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
          exact mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
    have hp := pow_lt_pow_left₀ (lt_of_mul_lt_mul_left h1 (Real.sqrt_nonneg _)) (by positivity)
      (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hN_pos.le] at hp
    change (32 * ((1 : ℕ) : ℝ)) < ‖((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)‖
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN_pos, l2_opNorm_mul_transpose_self]
    push_cast; exact (lt_inv_mul_iff₀ hN_pos).mpr (by linarith)
  have hinv : (2 : ℝ)⁻¹ ^ k_pow ≤ ((n : ℝ)⁻¹) ^ 2 := by
    rw [show k_pow = (Nat.log 2 n + 1) * 2 by simp [k_pow]; ring, pow_mul, inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hN_pos
      (by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le)) 2
  refine ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans htail)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans ?_
  calc 2 * ((1 : ℕ) : ℝ) * (n : ℝ) * (2 : ℝ)⁻¹ ^ k_pow
      ≤ 2 * 1 * (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by
        push_cast; exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * (n : ℝ)⁻¹ := by field_simp [hN_pos.ne']

private lemma family_sparse_tail_le [IsProbabilityMeasure μ]
    (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀) {m n : ℕ} (hn : 0 < n)
    {E : Ω → Matrix (Fin m) (Fin n) ℝ} (hE : IsIIDZeroMeanFourthMomentEntries μ E)
    (hid : ∀ i j, IdentDistrib (fun ω ↦ E ω i j) X₀ μ μ₀) {α β : Type*} [Fintype α] [Fintype β]
    (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n) (emb : α → β → Fin m × Fin n)
    (hemb : ∀ a, Function.Injective (emb a)) : μ.real {ω | ¬ ∀ a : α, (Finset.univ.filter
      (fun b : β ↦ truncLevel n < |E ω (emb a b).1 (emb a b).2|)).card ≤ 19} ≤
      ((∫ x, (X₀ x) ^ 4 ∂μ₀) + 1) ^ 20 * (n : ℝ)⁻¹ := by
  set C₄ := (∫ x, (X₀ x) ^ 4 ∂μ₀) + 1
  have hC₄_pos : 0 < C₄ :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ by positivity) zero_lt_one
  have hL := truncLevel_pos hn; have hN_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let g : ℝ → ℝ := fun y ↦ min 1 (y ^ 4 / (truncLevel n) ^ 4)
  have hg_meas : Measurable g := measurable_const.min ((measurable_id.pow_const 4).div_const _)
  have hg_nn : ∀ y, 0 ≤ g y := fun _ ↦ le_min zero_le_one (by positivity)
  have hprod_bd : ∀ (a : α) (T : Finset β), T.card = 20 →
      μ.real {ω | ∀ b : T, truncLevel n < |E ω (emb a b.1).1 (emb a b.1).2|} ≤
        (C₄ / (truncLevel n) ^ 4) ^ 20 := fun a T hTcard ↦ by
    let idx : T → Fin m × Fin n := fun b ↦ emb a b.1
    have hg_aem : ∀ b : T, AEStronglyMeasurable (fun ω ↦ g (E ω (idx b).1 (idx b).2)) μ :=
      fun b ↦ (hg_meas.comp_aemeasurable
        (hE.2.1 (idx b).1 (idx b).2).aemeasurable).aestronglyMeasurable
    have hprod_int : Integrable (fun ω ↦ ∏ b : T, g (E ω (idx b).1 (idx b).2)) μ :=
      Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod _ fun b _ ↦ hg_aem b) 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hg_nn _)]
          exact (Finset.prod_le_prod₀ (fun _ _ ↦ hg_nn _) fun _ _ ↦ min_le_left _ _).trans_eq
            (by simp))
    have hind_g : iIndepFun (fun b : T ↦ fun ω ↦ g (E ω (idx b).1 (idx b).2)) μ :=
      (hE.1.precomp (fun _ _ h ↦ Subtype.ext (hemb a h))).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hsub : {ω | ∀ b : T, truncLevel n < |E ω (idx b).1 (idx b).2|} ⊆
        {ω | (1 : ℝ) ≤ ∏ b : T, g (E ω (idx b).1 (idx b).2)} := fun ω hω ↦ by
      have h1 : ∀ b : T, g (E ω (idx b).1 (idx b).2) = 1 := fun b ↦ min_eq_left
        ((one_le_div (pow_pos hL 4)).mpr (by
          rw [show (E ω (idx b).1 (idx b).2) ^ 4 = |E ω (idx b).1 (idx b).2| ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
          exact pow_le_pow_left₀ hL.le (hω b).le 4))
      simp [h1]
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hg_nn _) hprod_int 1
    rw [one_mul, hind_g.integral_fun_prod_eq_prod_integral hg_aem] at hmk
    have hsingle : ∀ b : T, ∫ ω, g (E ω (idx b).1 (idx b).2) ∂μ ≤ C₄ / (truncLevel n) ^ 4 :=
      fun b ↦ ((hid (idx b).1 (idx b).2).comp hg_meas).integral_eq.trans_le
        ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ hg_nn _) (hX₀_int4.div_const _)
          (ae_of_all _ fun _ ↦ min_le_right _ _)).trans ((integral_div _ _).le.trans
            (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hL.le 4))))
    refine (measureReal_mono hsub).trans (hmk.trans ?_)
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ hg_nn _) fun b _ ↦
      hsingle b).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hTcard])
  have hL4_20 : ((truncLevel n) ^ 4) ^ 20 = (n : ℝ) ^ 22 := by
    rw [← pow_mul, truncLevel_pow n 80, show (11 * (80 : ℕ) : ℝ) / 40 = (22 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hsub : {ω | ¬ ∀ a : α, (Finset.univ.filter
      (fun b : β ↦ truncLevel n < |E ω (emb a b).1 (emb a b).2|)).card ≤ 19} ⊆
      ⋃ a : α, ⋃ T ∈ Finset.powersetCard 20 (Finset.univ : Finset β),
        {ω | ∀ b : T, truncLevel n < |E ω (emb a b.1).1 (emb a b.1).2|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω; obtain ⟨a, ha⟩ := hω
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt ha)
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
        fun b ↦ (Finset.mem_filter.mp (hTsub b.2)).2⟩⟩⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc ∑ a : α, μ.real (⋃ T ∈ Finset.powersetCard 20 (Finset.univ : Finset β),
        {ω | ∀ b : T, truncLevel n < |E ω (emb a b.1).1 (emb a b.1).2|})
      ≤ ∑ _a : α, (n : ℝ) ^ 20 * (C₄ / (truncLevel n) ^ 4) ^ 20 :=
        Finset.sum_le_sum fun a _ ↦ (measureReal_biUnion_finset_le _ _).trans
          ((Finset.sum_le_sum fun T hT ↦ hprod_bd a T (Finset.mem_powersetCard.mp hT).2).trans (by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Nat.choose_le_pow _ 20).trans (Nat.pow_le_pow_left hβ 20))
              (by positivity)))
    _ ≤ C₄ ^ 20 * (n : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, hL4_20]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hα) (by positivity)).trans_eq
          (by field_simp [hN_pos.ne'])

private lemma union_entry_gt_le [IsProbabilityMeasure μ] {m n : ℕ}
    {E : Ω → Matrix (Fin m) (Fin n) ℝ} (hid : ∀ i j, IdentDistrib (fun ω ↦ E ω i j) X₀ μ μ₀)
    (t : ℝ) : μ.real {ω | ¬ ∀ (i : Fin m) (j : Fin n), |E ω i j| ≤ t} ≤
      ((m * n : ℕ) : ℝ) * μ₀.real {x | t < |X₀ x|} := by
  have hsub : {ω | ¬ ∀ (i : Fin m) (j : Fin n), |E ω i j| ≤ t} ⊆
      ⋃ ij : Fin m × Fin n, {ω | t < |E ω ij.1 ij.2|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
    rcases hω with ⟨i, j, hij⟩; exact Set.mem_iUnion.mpr ⟨(i, j), hij⟩
  have heq : ∀ ij : Fin m × Fin n,
      μ.real {ω | t < |E ω ij.1 ij.2|} = μ₀.real {x | t < |X₀ x|} := fun ij ↦
    congrArg ENNReal.toReal ((hid ij.1 ij.2).measure_mem_eq
      (measurableSet_lt measurable_const continuous_abs.measurable))
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]; exact le_rfl

private lemma max_entry_tail_le [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    (hX₀_meas : AEStronglyMeasurable X₀ μ₀) (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
    {m n : ℕ} (hn : 0 < n) (hmn : m ≤ n) {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hid : ∀ i j, IdentDistrib (fun ω ↦ E ω i j) X₀ μ μ₀) :
    μ.real {ω | ¬ ∀ (i : Fin m) (j : Fin n), |E ω i j| ≤ (40 : ℝ)⁻¹ * Real.sqrt (n : ℝ)} ≤
      (40 : ℝ) ^ 4 * tailFourthMoment X₀ μ₀ n := by
  have hN_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨_, hf_int, hf_bd⟩ := integrable_tailFourthIntegrand hX₀_meas hX₀_int4 n
  set c := ((40 : ℝ)⁻¹ * Real.sqrt (n : ℝ)) ^ 4
  have hc_pos : 0 < c := pow_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hN_pos)) 4
  have hsingle : μ₀.real {x | (40 : ℝ)⁻¹ * Real.sqrt (n : ℝ) < |X₀ x|} ≤
      c⁻¹ * tailFourthMoment X₀ μ₀ n := by
    have hsub : {x | (40 : ℝ)⁻¹ * Real.sqrt (n : ℝ) < |X₀ x|} ⊆
        {x | c ≤ tailFourthIntegrand X₀ n x} := fun x hx ↦ by
      have hgt : (40 : ℝ)⁻¹ * Real.sqrt (n : ℝ) < |X₀ x| := hx
      simp only [Set.mem_ofPred_eq, tailFourthIntegrand, hgt, ↓reduceIte]
      rw [show (X₀ x) ^ 4 = |X₀ x| ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (by positivity) hgt.le 4
    exact (le_inv_mul_iff₀ hc_pos).mpr
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le).trans
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ (hf_bd x).1) hf_int c))
  have hc_eq : c = (40 : ℝ)⁻¹ ^ 4 * (n : ℝ) ^ 2 := by
    dsimp only [c]; rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul (Real.sqrt (n : ℝ)),
      Real.sq_sqrt hN_pos.le]
  refine (union_entry_gt_le hid _).trans ?_
  calc ((m * n : ℕ) : ℝ) * μ₀.real {x | (40 : ℝ)⁻¹ * Real.sqrt (n : ℝ) < |X₀ x|}
      ≤ (n : ℝ) ^ 2 * (c⁻¹ * tailFourthMoment X₀ μ₀ n) :=
        mul_le_mul (by rw [sq]; exact_mod_cast Nat.mul_le_mul_right n hmn) hsingle
          measureReal_nonneg (by positivity)
    _ = (40 : ℝ) ^ 4 * tailFourthMoment X₀ μ₀ n := by rw [hc_eq]; field_simp [hN_pos.ne']
end

private lemma sum_abs_sub_truncEntry_le {β : Type*} [Fintype β] {L B : ℝ} (hB : 0 ≤ B) (v : β → ℝ)
    (hcard : (Finset.univ.filter (fun b : β ↦ L < |v b|)).card ≤ 19) (hbdd : ∀ b, |v b| ≤ B) :
    ∑ b : β, |v b - truncEntry L (v b)| ≤ 19 * B := by
  let Bad := Finset.univ.filter (fun b : β ↦ L < |v b|)
  rw [← Finset.sum_subset (Finset.subset_univ Bad) (fun b _ hb ↦ by
    have hle : |v b| ≤ L := not_lt.mp fun hlt ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩)
    simp [truncEntry_def, hle])]
  calc ∑ b ∈ Bad, |v b - truncEntry L (v b)|
      ≤ ∑ _b ∈ Bad, B := Finset.sum_le_sum fun b hb ↦ by
        simp only [truncEntry_def, not_le.mpr (Finset.mem_filter.mp hb).2, ↓reduceIte, sub_zero]
        exact hbdd b
    _ = (Bad.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 19 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

/-- **Quantitative large-`n` spectral-norm tail bound** for `m × n` (`m ≤ n`) random matrices with
`IsIIDZeroMeanFourthMomentEntries` and common entry law `X₀`: for every `ε > 0`, there exists `N₀`
depending only on the law of `X₀` and `ε` such that for all `n ≥ N₀` and `m ≤ n`,
`μ.real {ω | (√(32 σ²) + 1) √n < ‖E ω‖} ≤ ε` where `σ² = ∫ (X₀ x)² ∂μ₀`. -/
theorem measure_l2_opNorm_iid_gt_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    [IsProbabilityMeasure μ₀] {X₀ : Ω₀ → ℝ} (hX₀_meas : AEStronglyMeasurable X₀ μ₀)
    (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0) (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {m n : ℕ}, N₀ ≤ n → m ≤ n → ∀ {E : Ω → Matrix (Fin m) (Fin n) ℝ},
        IsIIDZeroMeanFourthMomentEntries μ E → (∀ i j, IdentDistrib (fun ω ↦ E ω i j) X₀ μ μ₀) →
        μ.real {ω | (Real.sqrt (32 * ∫ x, (X₀ x) ^ 2 ∂μ₀) + 1) *
          Real.sqrt (n : ℝ) < ‖E ω‖} ≤ ε := by
  set σSq := ∫ x, (X₀ x) ^ 2 ∂μ₀
  rcases eq_or_lt_of_le (integral_nonneg fun x ↦ sq_nonneg (X₀ x)) with hσ0 | hσ_pos
  · refine ⟨0, fun {Ω} _ {μ} _ {m n} _ _ {E} hE hid ↦ ?_⟩
    have hae : ∀ᵐ ω ∂μ, E ω = 0 := by
      refine (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_).mono fun _ hω ↦ Matrix.ext hω
      have hint0 := ((hid i j).comp (continuous_pow 2).measurable).integral_eq.trans hσ0.symm
      exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hE.integrable_sq_entry i j)).mp hint0).mono fun _ ↦ sq_eq_zero_iff.mp
    have hnull : μ {ω | (Real.sqrt (32 * σSq) + 1) * Real.sqrt (n : ℝ) < ‖E ω‖} = 0 :=
      measure_mono_null (t := {ω | ¬ E ω = 0}) (fun ω hω hE0 ↦ by
        have hlt : (Real.sqrt (32 * σSq) + 1) * Real.sqrt (n : ℝ) < ‖E ω‖ := hω
        rw [hE0, norm_zero] at hlt; exact not_le_of_gt hlt (by positivity)) (ae_iff.mp hae)
    rw [Measure.real, hnull, ENNReal.toReal_zero]; exact hε.le
  · set c_σ := max (2 / Real.sqrt (σSq / 2)) 1; set M₄ := ∫ x, (X₀ x) ^ 4 ∂μ₀
    have hM₄_nn : 0 ≤ M₄ := integral_nonneg fun _ ↦ by positivity
    set C₄ := M₄ + 1
    have hev_mean : ∀ᶠ (n : ℕ) in atTop, Real.sqrt (n : ℝ) * |refTruncMean X₀ μ₀ n| ≤ 1 / 2 := by
      filter_upwards [eventually_gt_atTop 0, (tendsto_const_mul_rpow_inv_zero M₄
        (by norm_num : (0 : ℝ) < 13 / 40)).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hle
      have hN_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine (mul_le_mul_of_nonneg_left (abs_refTruncMean_le hX₀_meas hX₀_mean hX₀_int4 hn)
        (Real.sqrt_nonneg _)).trans (le_trans ?_ hle)
      rw [Real.sqrt_eq_rpow, truncLevel_pow n 3, mul_div_left_comm, ← Real.rpow_sub hN_pos,
        ← Real.rpow_neg hN_pos.le]; exact le_of_eq (by congr 2; norm_num)
    have hev_var : ∀ᶠ (n : ℕ) in atTop, σSq / 2 ≤ refTruncVar X₀ μ₀ n := by
      filter_upwards [eventually_gt_atTop 0, (tendsto_const_mul_rpow_inv_zero (M₄ + M₄ ^ 2)
        (by norm_num : (0 : ℝ) < 11 / 20)).eventually
          (Iic_mem_nhds (half_pos hσ_pos))] with n hn hle
      have hL2 : (truncLevel n) ^ 2 = (n : ℝ) ^ ((11 : ℝ) / 20) := by
        rw [truncLevel_pow n 2]; congr 1; norm_num
      have hmsq : (refTruncMean X₀ μ₀ n) ^ 2 ≤ M₄ ^ 2 / (truncLevel n) ^ 2 := by
        rw [← sq_abs (refTruncMean _ _ _)]
        exact (pow_le_pow_left₀ (abs_nonneg _)
          (abs_refTruncMean_le hX₀_meas hX₀_mean hX₀_int4 hn) 2).trans
          ((by ring : (M₄ / (truncLevel n) ^ 3) ^ 2 = M₄ ^ 2 / (truncLevel n) ^ 6).le.trans
            (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (truncLevel_pos hn) 2)
              (pow_le_pow_right₀ (truncLevel_ge_one hn) (by omega))))
      have hb := (refTruncVar_bounds hX₀_meas hX₀_int4 hn).2
      have hsum : M₄ / (truncLevel n) ^ 2 + M₄ ^ 2 / (truncLevel n) ^ 2 =
          (M₄ + M₄ ^ 2) * ((n : ℝ) ^ ((11 : ℝ) / 20))⁻¹ := by rw [hL2]; ring
      linarith
    have hev_step : ∀ᶠ (n : ℕ) in atTop,
        ((2 * Nat.log 2 n + 3 : ℝ) ^ 4 * (c_σ * truncLevel n) ^ 2) / (n : ℝ) ≤ 1 / 2 := by
      filter_upwards [eventually_gt_atTop 0, (tendsto_const_mul_rpow_inv_zero (63 ^ 4 * c_σ ^ 2)
        (by norm_num : (0 : ℝ) < 1 / 4)).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hle
      refine le_trans ?_ hle; have hN_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hk_le : (2 * Nat.log 2 n + 3 : ℝ) ≤ 63 * (n : ℝ) ^ ((1 : ℝ) / 20) := by
        linarith [nat_log_two_le_rpow hn,
          Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) (by norm_num : (0 : ℝ) ≤ 1 / 20)]
      have hr4 : ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ (4 : ℕ) = (n : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      have hk4 : (2 * Nat.log 2 n + 3 : ℝ) ^ 4 ≤ 63 ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 5) :=
        (pow_le_pow_left₀ (by positivity) hk_le 4).trans_eq (by rw [mul_pow, hr4])
      have hB2 : (c_σ * truncLevel n) ^ 2 = c_σ ^ 2 * (n : ℝ) ^ ((11 : ℝ) / 20) := by
        rw [mul_pow, truncLevel_pow n 2]; congr 2; norm_num
      have hprod : (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((11 : ℝ) / 20) / (n : ℝ) =
          ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
        rw [← Real.rpow_add hN_pos, show (n : ℝ) ^ ((1 : ℝ) / 5 + (11 : ℝ) / 20) / (n : ℝ) =
          (n : ℝ) ^ ((1 : ℝ) / 5 + (11 : ℝ) / 20) / (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hN_pos, ← Real.rpow_neg hN_pos.le]; congr 1; norm_num
      calc ((2 * Nat.log 2 n + 3 : ℝ) ^ 4 * (c_σ * truncLevel n) ^ 2) / (n : ℝ)
          ≤ (63 ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 5) * (c_σ ^ 2 * (n : ℝ) ^ ((11 : ℝ) / 20))) /
              (n : ℝ) := by
            rw [hB2]; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hk4 (by positivity)) hN_pos.le
        _ = (63 ^ 4 * c_σ ^ 2) * ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by rw [← hprod]; ring
    have hev_t12 : ∀ᶠ (n : ℕ) in atTop, (2 + 2 * C₄ ^ 20) * (n : ℝ)⁻¹ ≤ 2 * ε / 3 := by
      simpa [Real.rpow_one] using (tendsto_const_mul_rpow_inv_zero (2 + 2 * C₄ ^ 20)
        zero_lt_one).eventually (Iic_mem_nhds (by positivity))
    have hev_t3 : ∀ᶠ (n : ℕ) in atTop, (40 : ℝ) ^ 4 * tailFourthMoment X₀ μ₀ n ≤ ε / 3 := by
      have h0 := (tendsto_tailFourthMoment_zero hX₀_meas hX₀_int4).const_mul ((40 : ℝ) ^ 4)
      rw [mul_zero] at h0; exact h0.eventually (Iic_mem_nhds (by positivity))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_gt_atTop 0 |>.and
      (hev_var.and (hev_mean.and (hev_step.and (hev_t12.and hev_t3)))))
    refine ⟨N₀, fun {Ω} _ {μ} _ {m n} hnN₀ hmn {E} hE hid ↦ ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hempty : {ω | (Real.sqrt (32 * σSq) + 1) * Real.sqrt (n : ℝ) < ‖E ω‖} = ∅ := by
        ext ω; have hE0 : E ω = 0 := by ext i; exact Fin.elim0 i
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hE0, norm_zero]
        positivity
      rw [hempty]; simp [hε.le]
    · obtain ⟨hn_pos, hvar, hmean_sq, hstep, ht12, ht3⟩ := hN₀ n hnN₀
      have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn_pos)
      have hmean1 : |refTruncMean X₀ μ₀ n| ≤ 1 := by nlinarith [abs_nonneg (refTruncMean X₀ μ₀ n)]
      let M_const : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun _ _ ↦ refTruncMean X₀ μ₀ n
      let M_cent : Ω → Matrix (Fin m) (Fin n) ℝ :=
        fun ω ↦ Matrix.of fun i j ↦ truncEntry (truncLevel n) (E ω i j) - refTruncMean X₀ μ₀ n
      let M_tail : Ω → Matrix (Fin m) (Fin n) ℝ :=
        fun ω ↦ Matrix.of fun i j ↦ E ω i j - truncEntry (truncLevel n) (E ω i j)
      have hconst_le : ‖M_const‖ ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
        calc ‖M_const‖ ≤ Real.sqrt (m : ℝ) * (Real.sqrt (n : ℝ) * |refTruncMean X₀ μ₀ n|) := by
              simpa [Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc] using Matrix.l2_opNorm_const_le _
          _ ≤ Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * |refTruncMean X₀ μ₀ n|) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((Nat.cast_le (α := ℝ)).mpr hmn))
                (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
          _ ≤ Real.sqrt (n : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hmean_sq (Real.sqrt_nonneg _)
          _ = (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := mul_comm _ _
      let B₁ : Set Ω := {ω | Real.sqrt (32 * σSq) * Real.sqrt (n : ℝ) < ‖M_cent ω‖}
      let B₂r : Set Ω := {ω | ¬ ∀ i : Fin m,
        (Finset.univ.filter (fun j : Fin n ↦ truncLevel n < |E ω i j|)).card ≤ 19}
      let B₂c : Set Ω := {ω | ¬ ∀ j : Fin n,
        (Finset.univ.filter (fun i : Fin m ↦ truncLevel n < |E ω i j|)).card ≤ 19}
      let B₃ : Set Ω :=
        {ω | ¬ ∀ (i : Fin m) (j : Fin n), |E ω i j| ≤ (40 : ℝ)⁻¹ * Real.sqrt (n : ℝ)}
      have hsub : {ω | (Real.sqrt (32 * σSq) + 1) * Real.sqrt (n : ℝ) < ‖E ω‖} ⊆
          ((B₁ ∪ B₂r) ∪ B₂c) ∪ B₃ := fun ω hω ↦ by
        by_contra hnot
        simp only [Set.mem_union, B₁, B₂r, B₂c, B₃, Set.mem_ofPred_eq, not_or, not_lt,
          not_not] at hnot
        rcases hnot with ⟨⟨⟨hcent, hspr⟩, hspc⟩, hmx⟩
        have htail_le : ‖M_tail ω‖ ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) :=
          Matrix.l2_opNorm_le_of_row_col_sum (M_tail ω) (by positivity)
            (fun i ↦ (sum_abs_sub_truncEntry_le (by positivity) (fun j ↦ E ω i j) (hspr i)
              (hmx i)).trans (by linarith [Real.sqrt_nonneg (n : ℝ)]))
            (fun j ↦ (sum_abs_sub_truncEntry_le (by positivity) (fun i ↦ E ω i j) (hspc j)
              (fun i ↦ hmx i j)).trans (by linarith [Real.sqrt_nonneg (n : ℝ)]))
        have hdecomp : E ω = M_const + M_cent ω + M_tail ω := by
          ext i j; simp [M_const, M_cent, M_tail]
        have htri : ‖E ω‖ ≤ ‖M_const‖ + ‖M_cent ω‖ + ‖M_tail ω‖ := by
          rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        linarith [show (Real.sqrt (32 * σSq) + 1) * Real.sqrt (n : ℝ) < ‖E ω‖ from hω]
      have hB1 := centered_trunc_tail_le hX₀_meas hX₀_int4 hm_pos hn_pos hmn hσ_pos hvar hmean1
        hstep hE hid
      have hB2r : μ.real B₂r ≤ C₄ ^ 20 * (n : ℝ)⁻¹ := family_sparse_tail_le hX₀_int4 hn_pos hE hid
        (by simpa using hmn) (by simp) (fun i j ↦ (i, j)) (fun _ _ _ h ↦ (Prod.mk.inj h).2)
      have hB2c : μ.real B₂c ≤ C₄ ^ 20 * (n : ℝ)⁻¹ := family_sparse_tail_le hX₀_int4 hn_pos hE hid
        (by simp) (by simpa using hmn) (fun j i ↦ (i, j)) (fun _ _ _ h ↦ (Prod.mk.inj h).1)
      have hB3 : μ.real B₃ ≤ ε / 3 := (max_entry_tail_le hX₀_meas hX₀_int4 hn_pos hmn hid).trans ht3
      have hu : μ.real {ω | (Real.sqrt (32 * σSq) + 1) * Real.sqrt (n : ℝ) < ‖E ω‖} ≤
          μ.real B₁ + μ.real B₂r + μ.real B₂c + μ.real B₃ :=
        (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add
          ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
      linarith

/-- **Dimension-uniform spectral-norm tail bound**: for every `ε > 0`, there exists `M > 0`
(depending only on the law of `X₀` and `ε`) such that for every probability space `(Ω, μ)`, every
`m, n : ℕ`, and every `m × n` matrix `E` satisfying `IsIIDZeroMeanFourthMomentEntries μ E` with
common entry law `X₀`, `μ.real {ω | M * √(m + n) < ‖E ω‖} ≤ ε`. -/
theorem uniform_measure_l2_opNorm_iid_gt_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    [IsProbabilityMeasure μ₀] {X₀ : Ω₀ → ℝ} (hX₀_meas : AEStronglyMeasurable X₀ μ₀)
    (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0) (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}, IsIIDZeroMeanFourthMomentEntries μ E →
      (∀ i j, IdentDistrib (fun ω ↦ E ω i j) X₀ μ μ₀) →
      μ.real {ω | M * Real.sqrt ((m : ℝ) + (n : ℝ)) < ‖E ω‖} ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := measure_l2_opNorm_iid_gt_le hX₀_meas hX₀_mean hX₀_int4 hε
  set σSq := ∫ x, (X₀ x) ^ 2 ∂μ₀
  have hσ_nn : 0 ≤ σSq := integral_nonneg fun x ↦ sq_nonneg (X₀ x)
  let B : ℝ := Real.sqrt ((N₀ : ℝ) ^ 2 * σSq / ε) + 1; have hB_pos : 0 < B := by positivity
  let M₁ : ℝ := Real.sqrt (32 * σSq) + 1; let M₂ : ℝ := (Real.sqrt (N₀ : ℝ) + 1) * B
  let M : ℝ := max M₁ M₂
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < M₁) (le_max_left _ _)
  refine ⟨M, hM_pos, fun {Ω} _ {μ} _ {m n} {E} hE hid ↦ ?_⟩
  by_cases hbig : N₀ ≤ max m n
  · rcases le_total m n with hmn | hnm
    · refine (measureReal_mono fun ω hω ↦ lt_of_le_of_lt (mul_le_mul (le_max_left M₁ M₂)
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg m))) (Real.sqrt_nonneg _)
        hM_pos.le) (show M * Real.sqrt ((m : ℝ) + (n : ℝ)) < ‖E ω‖ from hω)).trans
          (hN₀ (by simpa [Nat.max_eq_right hmn] using hbig) hmn hE hid)
    · refine (measureReal_mono fun ω hω ↦ ?_).trans
        (hN₀ (by simpa [Nat.max_eq_left hnm] using hbig) hnm hE.transpose fun i j ↦ hid j i)
      change M₁ * Real.sqrt (m : ℝ) < ‖(E ω)ᵀ‖; rw [l2_opNorm_transpose]
      exact lt_of_le_of_lt (mul_le_mul (le_max_left M₁ M₂)
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg n)))
        (Real.sqrt_nonneg _) hM_pos.le) hω
  · push Not at hbig
    have hmN : (m : ℝ) ≤ N₀ := by exact_mod_cast (le_max_left m n).trans hbig.le
    have hnN : (n : ℝ) ≤ N₀ := by exact_mod_cast (le_max_right m n).trans hbig.le
    have hsub : {ω | M * Real.sqrt ((m : ℝ) + (n : ℝ)) < ‖E ω‖} ⊆
        {ω | ¬ ∀ (i : Fin m) (j : Fin n), |E ω i j| ≤ B} := fun ω hω hnot ↦ by
      have hsum : ∑ i : Fin m, ∑ j : Fin n, (E ω i j) ^ 2 ≤
          ((m : ℝ) + (n : ℝ)) * ((N₀ : ℝ) * B ^ 2) := by
        calc ∑ i : Fin m, ∑ j : Fin n, (E ω i j) ^ 2
            ≤ ∑ _i : Fin m, ∑ _j : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hnot i j) 2
          _ = ((m : ℝ) * (n : ℝ)) * B ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ ((m : ℝ) + (n : ℝ)) * ((N₀ : ℝ) * B ^ 2) := by
              have hmn_le : (m : ℝ) * (n : ℝ) ≤ ((m : ℝ) + (n : ℝ)) * (N₀ : ℝ) := by
                nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
              exact (mul_le_mul_of_nonneg_right hmn_le (sq_nonneg B)).trans_eq (by ring)
      have hnorm : ‖E ω‖ ≤ M * Real.sqrt ((m : ℝ) + (n : ℝ)) := by
        calc ‖E ω‖ ≤ Real.sqrt (((m : ℝ) + (n : ℝ)) * ((N₀ : ℝ) * B ^ 2)) :=
              (Matrix.l2_opNorm_le_frobenius (E ω)).trans (Real.sqrt_le_sqrt hsum)
          _ = (Real.sqrt (N₀ : ℝ) * B) * Real.sqrt ((m : ℝ) + (n : ℝ)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg _),
                Real.sqrt_sq hB_pos.le, mul_comm]
          _ ≤ M * Real.sqrt ((m : ℝ) + (n : ℝ)) := mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB_pos.le).trans
                (le_max_right M₁ M₂)) (Real.sqrt_nonneg _)
      exact not_lt_of_ge hnorm hω
    have hX2 := (integrable_and_sq_of_pow_four hX₀_meas hX₀_int4).2
    have hB_sq : {x | B < |X₀ x|} ⊆ {x | B ^ 2 ≤ (X₀ x) ^ 2} := fun x hx ↦ by
      change B ^ 2 ≤ (X₀ x) ^ 2; rw [← sq_abs (X₀ x)]
      exact pow_le_pow_left₀ hB_pos.le (le_of_lt (show B < |X₀ x| from hx)) 2
    have hsingle : B ^ 2 * μ₀.real {x | B < |X₀ x|} ≤ σSq :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hB_sq) (sq_nonneg B)).trans
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hX2 (B ^ 2))
    have hmn_N : ((m * n : ℕ) : ℝ) ≤ (N₀ : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    have hN_B : (N₀ : ℝ) ^ 2 * σSq ≤ ε * B ^ 2 := by
      have h1 : (N₀ : ℝ) ^ 2 * σSq / ε ≤ B ^ 2 := (Real.sq_sqrt (by positivity)).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
      linarith [(div_le_iff₀ hε).mp h1]
    have hu := (measureReal_mono hsub).trans (union_entry_gt_le hid B)
    refine le_of_mul_le_mul_left ?_ (pow_pos hB_pos 2)
    calc B ^ 2 * μ.real {ω | M * Real.sqrt ((m : ℝ) + (n : ℝ)) < ‖E ω‖}
        ≤ ((m * n : ℕ) : ℝ) * (B ^ 2 * μ₀.real {x | B < |X₀ x|}) :=
          (mul_le_mul_of_nonneg_left hu (sq_nonneg B)).trans_eq (by ring)
      _ ≤ (N₀ : ℝ) ^ 2 * σSq := mul_le_mul hmn_N hsingle (by positivity) (sq_nonneg _)
      _ ≤ B ^ 2 * ε := by linarith

end FiniteSizeOpNorm

section AsymptoticOpNorm

variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
  {μ : ∀ q, Measure (Ω q)} [∀ q, IsProbabilityMeasure (μ q)] {l : Filter ι} {m n : ι → ℕ}
  {E : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ}
  {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {X₀ : Ω₀ → ℝ}

/-- **General rectangular spectral-norm bound** (`‖E q‖ = O_P(√(m q + n q))`) along any filter `l`
for `m q × n q` matrices `E q` with `IsIIDZeroMeanFourthMomentEntries` and common entry law `X₀`. -/
theorem l2_opNorm_iid_isBigOInProb_sqrt_add (hX₀_meas : AEStronglyMeasurable X₀ μ₀)
    (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0) (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
    (hE : ∀ᶠ q in l, IsIIDZeroMeanFourthMomentEntries (μ q) (E q))
    (hid : ∀ᶠ q in l, ∀ i j, IdentDistrib (fun ω ↦ E q ω i j) X₀ (μ q) μ₀) :
    IsBigOInProb μ l (fun q ω ↦ ‖E q ω‖) (fun q ↦ Real.sqrt ((m q : ℝ) + (n q : ℝ))) := by
  rw [isBigOInProb_def]; intro ε hε
  obtain ⟨M, hM, htail⟩ := uniform_measure_l2_opNorm_iid_gt_le hX₀_meas hX₀_mean hX₀_int4 hε
  refine ⟨M, hM, ?_⟩; filter_upwards [hE, hid] with q hEq hidq
  simpa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _)] using htail hEq hidq

/-- **Column-dominated spectral-norm bound** (`‖E q‖ = O_P(√(n q))`) under `m q ≤ C * n q`. -/
theorem l2_opNorm_iid_isBigOInProb_sqrt_cols {C : ℝ} (hX₀_meas : AEStronglyMeasurable X₀ μ₀)
    (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0) (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
    (hm_le : ∀ᶠ q in l, (m q : ℝ) ≤ C * (n q : ℝ))
    (hE : ∀ᶠ q in l, IsIIDZeroMeanFourthMomentEntries (μ q) (E q))
    (hid : ∀ᶠ q in l, ∀ i j, IdentDistrib (fun ω ↦ E q ω i j) X₀ (μ q) μ₀) :
    IsBigOInProb μ l (fun q ω ↦ ‖E q ω‖) (fun q ↦ Real.sqrt (n q : ℝ)) := by
  refine (l2_opNorm_iid_isBigOInProb_sqrt_add hX₀_meas hX₀_mean hX₀_int4 hE hid).mono
    (C := Real.sqrt (max C 0 + 1)) ?_
  filter_upwards [hm_le] with q hq
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by
    linarith [mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg (n q))])

/-- **Row-dominated spectral-norm bound** (`‖E q‖ = O_P(√(m q))`) under `n q ≤ C * m q`. -/
theorem l2_opNorm_iid_isBigOInProb_sqrt_rows {C : ℝ} (hX₀_meas : AEStronglyMeasurable X₀ μ₀)
    (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0) (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
    (hn_le : ∀ᶠ q in l, (n q : ℝ) ≤ C * (m q : ℝ))
    (hE : ∀ᶠ q in l, IsIIDZeroMeanFourthMomentEntries (μ q) (E q))
    (hid : ∀ᶠ q in l, ∀ i j, IdentDistrib (fun ω ↦ E q ω i j) X₀ (μ q) μ₀) :
    IsBigOInProb μ l (fun q ω ↦ ‖E q ω‖) (fun q ↦ Real.sqrt (m q : ℝ)) := by
  refine (l2_opNorm_iid_isBigOInProb_sqrt_add hX₀_meas hX₀_mean hX₀_int4 hE hid).mono
    (C := Real.sqrt (max C 0 + 1)) ?_
  filter_upwards [hn_le] with q hq
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by
    linarith [mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg (m q))])

end AsymptoticOpNorm

end Papers.arxiv_2310_01918
