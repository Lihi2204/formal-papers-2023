module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Danil V. Davydov,
   Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, Mikhail E. Smorkalov, "About
   optimal loss function for training physics-informed neural networks under respecting
   causality", arXiv:2304.02282, https://arxiv.org/abs/2304.02282, DOI:
   https://doi.org/10.1134/S106456242460194X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_02282.Mollifiers

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Temporal Causal Loss Functions for Physics-Informed Neural Networks

Lean 4 formalization (under standard Lean axioms) of the temporal causal training loss functions,
continuum weight-collapse analysis, mean-cumulative modifications, and Heaviside and Dirac
mollified alternatives in Vasiliy A. Es'kin, Danil V. Davydov, Ekaterina D. Egorova,
Alexey O. Malkhanov, Mikhail A. Akhukov, and Mikhail E. Smorkalov, *About optimal loss function
for training physics-informed neural networks under respecting causality* (`arXiv:2304.02282v1`).

## Main declarations

* **Temporal slice & weighted losses**: `weightedTemporalLoss`, `weightedTemporalLoss_eq_zero_iff`,
  `continuousSliceLoss`, `continuousSliceLoss_nonneg`, `continuousSliceLoss_eq_zero_iff`,
  `discreteSliceLoss`, `discreteSliceLoss_eq_zero_iff`,
  `weightedTemporalLoss_discreteSliceLoss_eq_zero_iff`.
* **Cumulative weights & continuum collapse**: `vanillaCausalSum`, `vanillaCausalWeight`,
  `vanillaCausalWeight_antitone`, `vanillaCausalWeight_strict_lt_of_prev_pos`,
  `vanillaContinuousWeight`, `vanillaContinuousLoss`, `tendsto_vanillaContinuousWeight_zero`,
  `tendsto_vanillaContinuousLoss_zero`, `not_tendsto_vanillaContinuousLoss_zero_of_eps_zero`.
* **Modified, Heaviside & Dirac losses**: `meanCausalScore`, `modifiedCausalWeight`,
  `vanillaCausalWeight_le_modifiedCausalWeight`, `exp_neg_le_modifiedCausalWeight`,
  `continuousModifiedCausalLoss`, `continuousModifiedCausalLoss_pos`, `heavisideCausalWeight`,
  `heavisideCausalWeight_eq_one_sub_logisticHeaviside`,
  `heavisideCausalWeight_le_half_modifiedCausalWeight`, `tendsto_heavisideCausalWeight_atTop`,
  `exactHeavisideCausalLoss`, `exactHeavisideCausalLoss_nonneg`,
  `exactHeavisideCausalLoss_eq_zero_of_pos_at_zero`, `continuousHeavisideCausalLoss`,
  `continuousHeavisideCausalLoss_pos`, `tendsto_continuousHeavisideCausalLoss_atTop`,
  `timeWeightedCausalScore`, `diracCausalWeight`, `diracCausalWeight_grid_scaling`,
  `continuousDiracScore`, `continuousDiracCausalLoss`, `continuousDiracCausalLoss_pos`.
* **Separation witnesses**: `fin3_const_one_weight_witness`,
  `continuous_const_one_separation_witness`.

## Source correspondence

Section 3 of `Eskin_PINN_2023.tex` (lines 352–457): `\label{eq31}`, `\label{eq34}`
(`weightedTemporalLoss`, `continuousSliceLoss`, `continuousSliceLoss_eq_zero_iff`,
`discreteSliceLoss`); `\label{eq32}`,
`\label{eq36}` (`vanillaCausalSum`, `vanillaCausalWeight`, `vanillaCausalLoss`,
`vanillaContinuousWeight`, `vanillaContinuousLoss`, `tendsto_vanillaContinuousWeight_zero`,
`tendsto_vanillaContinuousLoss_zero`); `\label{eq37}`–`\label{eq40}`, `\label{eq42}`
(`meanCausalScore`, `modifiedCausalWeight`, `modifiedCausalLoss`, `continuousCausalScore`,
`continuousModifiedCausalLoss`); `\label{eq41}`, `\label{eq43}`–`\label{eq45}`
(`exactHeavisideCausalLoss`, `exactHeavisideCausalLoss_eq_zero_of_pos_at_zero`,
`heavisideCausalWeight`, `heavisideCausalWeight_eq_one_sub_logisticHeaviside`,
`tendsto_heavisideCausalWeight_atTop`, `continuousHeavisideCausalLoss`,
`tendsto_continuousHeavisideCausalLoss_atTop`); `\label{eq46}`–`\label{eq51}`
(`timeWeightedCausalScore`, `diracCausalWeight`, `diracCausalWeight_grid_scaling`,
`continuousDiracScore`, `continuousDiracCausalLoss`).

## Formalization Notes

None for the equations formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_02282

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### 1. Temporal Slice Losses (Continuous and Discrete) and Weighted Residual Loss -/
/-- Weighted temporal residual loss `(1 / N_t) * ∑ i, w i * L i` over `N_t + 1` time slices. -/
def weightedTemporalLoss (N_t : ℕ) (w L : Fin (N_t + 1) → ℝ) : ℝ :=
  (1 / (N_t : ℝ)) * ∑ i : Fin (N_t + 1), w i * L i
/-- Definitional expansion of `weightedTemporalLoss`. -/
theorem weightedTemporalLoss_def (N_t : ℕ) (w L : Fin (N_t + 1) → ℝ) :
    weightedTemporalLoss N_t w L = (1 / (N_t : ℝ)) * ∑ i : Fin (N_t + 1), w i * L i := by rfl
/-- Nonnegativity of `weightedTemporalLoss` under nonnegative weights and slice losses. -/
theorem weightedTemporalLoss_nonneg {N_t : ℕ} {w L : Fin (N_t + 1) → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hL : ∀ i, 0 ≤ L i) : 0 ≤ weightedTemporalLoss N_t w L :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hL i))
/-- For `0 < N_t`, positive weights, and nonnegative slice losses, `weightedTemporalLoss` vanishes
iff every slice loss vanishes. -/
theorem weightedTemporalLoss_eq_zero_iff {N_t : ℕ} {w L : Fin (N_t + 1) → ℝ}
    (hNt : 0 < N_t) (hw : ∀ i, 0 < w i) (hL : ∀ i, 0 ≤ L i) :
    weightedTemporalLoss N_t w L = 0 ↔ ∀ i, L i = 0 := by
  rw [weightedTemporalLoss_def, mul_eq_zero, or_iff_right (by positivity),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hw i).le (hL i))]
  exact ⟨fun h i ↦ (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (hw i).ne',
    fun h i _ ↦ by simp [h i]⟩
/-- Monotonicity of `weightedTemporalLoss` in the weights for nonnegative slice losses. -/
theorem weightedTemporalLoss_le_of_weights_le {N_t : ℕ} {w₁ w₂ L : Fin (N_t + 1) → ℝ}
    (hw : ∀ i, w₁ i ≤ w₂ i) (hL : ∀ i, 0 ≤ L i) :
    weightedTemporalLoss N_t w₁ L ≤ weightedTemporalLoss N_t w₂ L :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i) (hL i)) (by positivity)

private lemma sliceSummand_zero_eq_sq (c a b : ℝ) :
    a ^ 2 + (2 * c * |a * b| + c ^ 2 * b ^ 2) = (|a| + c * |b|) ^ 2 := by
  rw [abs_mul]; nlinarith [sq_abs a, sq_abs b]
/-- Pointwise nonnegativity of the temporal residual and initial-discrepancy bracket at slice `i`
and spatial point `x`. -/
theorem sliceBracket_nonneg {N_t : ℕ} {α : Type*} (T : ℝ)
    (R : Fin (N_t + 1) → α → ℝ) (D : α → ℝ) (i : Fin (N_t + 1)) (x : α) :
    0 ≤ (R i x) ^ 2 + if i.val = 0 then
      2 * ((N_t : ℝ) / T) * |R 0 x * D x| + ((N_t : ℝ) / T) ^ 2 * (D x) ^ 2 else 0 := by
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi; subst hi0
    simp only [Fin.val_zero, ↓reduceIte]; rw [sliceSummand_zero_eq_sq]; exact sq_nonneg _
  · simp [hi, sq_nonneg]

private lemma sliceBracket_eq_zero_iff {N_t : ℕ} {α : Type*} {T : ℝ} (hNt : 0 < N_t) (hT : 0 < T)
    (R : Fin (N_t + 1) → α → ℝ) (D : α → ℝ) (i : Fin (N_t + 1)) (x : α) :
    ((R i x) ^ 2 + if i.val = 0 then
      2 * ((N_t : ℝ) / T) * |R 0 x * D x| + ((N_t : ℝ) / T) ^ 2 * (D x) ^ 2 else 0) = 0 ↔
      R i x = 0 ∧ (i.val = 0 → D x = 0) := by
  by_cases hi : i = 0
  · subst hi; have hc : 0 < (N_t : ℝ) / T := by positivity
    simp only [Fin.val_zero, ↓reduceIte, true_implies]; rw [sliceSummand_zero_eq_sq, sq_eq_zero_iff]
    exact ⟨fun h ↦ ⟨abs_eq_zero.mp (le_antisymm
        (by linarith [mul_nonneg hc.le (abs_nonneg (D x))]) (abs_nonneg _)),
      abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right (by linarith [abs_nonneg (R 0 x)]) hc)
        (abs_nonneg _))⟩, fun ⟨hR, hD⟩ ↦ by simp [hR, hD]⟩
  · have hval : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hval]

/-- Continuous-space temporal residual slice loss at index `i` over spatial domain `Ω` under
measure `μ`, normalized by `(μ.real Ω)⁻¹` with initial discrepancies when `i.val = 0`. -/
def continuousSliceLoss {N_t : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X) (Ω : Set X)
    (T : ℝ) (R : Fin (N_t + 1) → X → ℝ) (D : X → ℝ) (i : Fin (N_t + 1)) : ℝ :=
  (μ.real Ω)⁻¹ * ∫ x in Ω, ((R i x) ^ 2 + if i.val = 0 then
    2 * ((N_t : ℝ) / T) * |R 0 x * D x| + ((N_t : ℝ) / T) ^ 2 * (D x) ^ 2 else 0) ∂μ
/-- Definitional expansion of `continuousSliceLoss`. -/
theorem continuousSliceLoss_def {N_t : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Ω : Set X) (T : ℝ) (R : Fin (N_t + 1) → X → ℝ) (D : X → ℝ) (i : Fin (N_t + 1)) :
    continuousSliceLoss μ Ω T R D i = (μ.real Ω)⁻¹ * ∫ x in Ω, ((R i x) ^ 2 + if i.val = 0 then
      2 * ((N_t : ℝ) / T) * |R 0 x * D x| + ((N_t : ℝ) / T) ^ 2 * (D x) ^ 2 else 0) ∂μ := by rfl
/-- `continuousSliceLoss` is everywhere nonnegative. -/
theorem continuousSliceLoss_nonneg {N_t : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Ω : Set X) (T : ℝ) (R : Fin (N_t + 1) → X → ℝ) (D : X → ℝ) (i : Fin (N_t + 1)) :
    0 ≤ continuousSliceLoss μ Ω T R D i :=
  mul_nonneg (by positivity) (integral_nonneg fun x ↦ sliceBracket_nonneg T R D i x)
/-- For `0 < N_t`, `0 < T`, and an open nonempty domain `Ω` of finite measure under an
open-positive measure `μ`, if `R i` and `D` are continuous and square-integrable on `Ω`, then
`continuousSliceLoss μ Ω T R D i = 0` holds iff `R i` vanishes on `Ω` and, when `i.val = 0`, `D`
vanishes on `Ω`. -/
theorem continuousSliceLoss_eq_zero_iff {N_t : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    {Ω : Set X} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hμ : μ Ω ≠ ⊤) {T : ℝ} (hNt : 0 < N_t)
    (hT : 0 < T) {R : Fin (N_t + 1) → X → ℝ} {D : X → ℝ} {i : Fin (N_t + 1)}
    (hR_cont : ContinuousOn (R i) Ω) (hD_cont : ContinuousOn D Ω)
    (hR_int : IntegrableOn (fun x ↦ (R i x) ^ 2) Ω μ)
    (hD_int : IntegrableOn (fun x ↦ (D x) ^ 2) Ω μ) :
    continuousSliceLoss μ Ω T R D i = 0 ↔
      (∀ x ∈ Ω, R i x = 0) ∧ (i.val = 0 → ∀ x ∈ Ω, D x = 0) := by
  have hvol : 0 < μ.real Ω := measureReal_def μ Ω ▸ ENNReal.toReal_pos (hΩ.measure_ne_zero μ hne) hμ
  rw [continuousSliceLoss_def, mul_eq_zero, or_iff_right (inv_ne_zero hvol.ne')]
  set g : X → ℝ := fun x ↦ (R i x) ^ 2 + if i.val = 0 then
    2 * ((N_t : ℝ) / T) * |R 0 x * D x| + ((N_t : ℝ) / T) ^ 2 * (D x) ^ 2 else 0
  have hg_cont : ContinuousOn g Ω := by
    by_cases hi : i = 0
    · subst hi; simpa only [g, Fin.val_zero, ↓reduceIte, Pi.add_def, Pi.mul_def, Pi.pow_def] using
        (hR_cont.pow 2).add ((continuousOn_const.mul (hR_cont.mul hD_cont).abs).add
          (continuousOn_const.mul (hD_cont.pow 2)))
    · simpa only [g, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h), ↓reduceIte, add_zero,
        Pi.pow_def] using hR_cont.pow 2
  have hg_int : IntegrableOn g Ω μ := by
    by_cases hi : i = 0
    · subst hi
      have habs : IntegrableOn (fun x ↦ |R 0 x * D x|) Ω μ :=
        ((hR_int.add hD_int).const_mul (1 / 2)).mono'
          ((hR_cont.mul hD_cont).abs.aestronglyMeasurable hΩ.measurableSet) (Eventually.of_forall
            fun x ↦ by
              simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs, abs_mul]
              nlinarith [sq_nonneg (|R 0 x| - |D x|), sq_abs (R 0 x), sq_abs (D x)])
      simpa only [g, Fin.val_zero, ↓reduceIte, Pi.add_def] using hR_int.add
        ((habs.const_mul (2 * ((N_t : ℝ) / T))).add (hD_int.const_mul (((N_t : ℝ) / T) ^ 2)))
    · simpa only [g, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h), ↓reduceIte, add_zero] using hR_int
  rw [setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x ↦ sliceBracket_nonneg T R D i x) hg_int]
  refine ⟨fun hae ↦ ?_, fun ⟨hR0, hD0⟩ ↦ ?_⟩
  · have hzero : EqOn g 0 Ω := Measure.eqOn_open_of_ae_eq hae hΩ hg_cont continuousOn_const
    exact ⟨fun x hx ↦ ((sliceBracket_eq_zero_iff hNt hT R D i x).mp (hzero hx)).1,
      fun hi x hx ↦ ((sliceBracket_eq_zero_iff hNt hT R D i x).mp (hzero hx)).2 hi⟩
  · filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact (sliceBracket_eq_zero_iff hNt hT R D i x).mpr ⟨hR0 x hx, fun hi ↦ hD0 hi x hx⟩
/-- Positively-weighted discrete spatial average of the temporal slice bracket vanishes iff every
spatial residual at slice `i` vanishes and, when `i.val = 0`, every initial discrepancy vanishes. -/
theorem weightedSpatialSliceSum_eq_zero_iff {N_t N_x : ℕ} {T : ℝ}
    (hNt : 0 < N_t) (hNx : 0 < N_x) (hT : 0 < T) {α : Fin (N_x + 1) → ℝ} (hα : ∀ n, 0 < α n)
    (R : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Fin (N_x + 1) → ℝ) (i : Fin (N_t + 1)) :
    (1 / (N_x : ℝ)) * ∑ n : Fin (N_x + 1), α n * ((R i n) ^ 2 + if i.val = 0 then
      2 * ((N_t : ℝ) / T) * |R 0 n * D n| + ((N_t : ℝ) / T) ^ 2 * (D n) ^ 2 else 0) = 0 ↔
      (∀ n, R i n = 0) ∧ (i.val = 0 → ∀ n, D n = 0) := by
  rw [mul_eq_zero, or_iff_right (by positivity), Finset.sum_eq_zero_iff_of_nonneg
    fun n _ ↦ mul_nonneg (hα n).le (sliceBracket_nonneg T R D i n)]
  exact ⟨fun h ↦ ⟨fun n ↦ ((sliceBracket_eq_zero_iff hNt hT R D i n).mp
      ((mul_eq_zero.mp (h n (Finset.mem_univ n))).resolve_left (hα n).ne')).1,
    fun hi n ↦ ((sliceBracket_eq_zero_iff hNt hT R D i n).mp
      ((mul_eq_zero.mp (h n (Finset.mem_univ n))).resolve_left (hα n).ne')).2 hi⟩,
    fun ⟨hR, hD⟩ n _ ↦ mul_eq_zero_of_right _
      ((sliceBracket_eq_zero_iff hNt hT R D i n).mpr ⟨hR n, fun hi ↦ hD hi n⟩)⟩

/-- Discrete 1D temporal residual slice loss at index `i` over `N_x + 1` spatial nodes and
horizon `T`, including initial-discrepancy terms when `i.val = 0`. -/
def discreteSliceLoss {N_t N_x : ℕ} (T : ℝ) (R : Fin (N_t + 1) → Fin (N_x + 1) → ℝ)
    (D : Fin (N_x + 1) → ℝ) (i : Fin (N_t + 1)) : ℝ :=
  (1 / (N_x : ℝ)) * ∑ n : Fin (N_x + 1), ((R i n) ^ 2 + if i.val = 0 then
    2 * ((N_t : ℝ) / T) * |R 0 n * D n| + ((N_t : ℝ) / T) ^ 2 * (D n) ^ 2 else 0)
/-- Definitional expansion of `discreteSliceLoss`. -/
theorem discreteSliceLoss_def {N_t N_x : ℕ} (T : ℝ) (R : Fin (N_t + 1) → Fin (N_x + 1) → ℝ)
    (D : Fin (N_x + 1) → ℝ) (i : Fin (N_t + 1)) :
    discreteSliceLoss T R D i = (1 / (N_x : ℝ)) * ∑ n : Fin (N_x + 1), ((R i n) ^ 2 +
      if i.val = 0 then
        2 * ((N_t : ℝ) / T) * |R 0 n * D n| + ((N_t : ℝ) / T) ^ 2 * (D n) ^ 2 else 0) := by rfl
/-- `discreteSliceLoss` is everywhere nonnegative. -/
theorem discreteSliceLoss_nonneg {N_t N_x : ℕ} (T : ℝ) (R : Fin (N_t + 1) → Fin (N_x + 1) → ℝ)
    (D : Fin (N_x + 1) → ℝ) (i : Fin (N_t + 1)) : 0 ≤ discreteSliceLoss T R D i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ sliceBracket_nonneg T R D i n)
/-- When `0 < N_t`, `0 < N_x`, and `0 < T`, `discreteSliceLoss T R D i = 0` holds iff all
residuals `R i n` vanish and, when `i.val = 0`, all initial discrepancies `D n` vanish. -/
theorem discreteSliceLoss_eq_zero_iff {N_t N_x : ℕ} {T : ℝ} (hNt : 0 < N_t) (hNx : 0 < N_x)
    (hT : 0 < T) (R : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Fin (N_x + 1) → ℝ)
    (i : Fin (N_t + 1)) :
    discreteSliceLoss T R D i = 0 ↔ (∀ n, R i n = 0) ∧ (i.val = 0 → ∀ n, D n = 0) := by
  simpa [discreteSliceLoss_def] using
    weightedSpatialSliceSum_eq_zero_iff hNt hNx hT (fun _ ↦ one_pos) R D i
/-- Under positive mesh counts, `0 < T`, and positive weights, `weightedTemporalLoss` of
`discreteSliceLoss` vanishes iff every residual `R i n` and initial discrepancy `D n` vanishes. -/
theorem weightedTemporalLoss_discreteSliceLoss_eq_zero_iff {N_t N_x : ℕ} {T : ℝ}
    (hNt : 0 < N_t) (hNx : 0 < N_x) (hT : 0 < T) {w : Fin (N_t + 1) → ℝ} (hw : ∀ i, 0 < w i)
    (R : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Fin (N_x + 1) → ℝ) :
    weightedTemporalLoss N_t w (discreteSliceLoss T R D) = 0 ↔
      (∀ i n, R i n = 0) ∧ (∀ n, D n = 0) := by
  rw [weightedTemporalLoss_eq_zero_iff hNt hw (fun i ↦ discreteSliceLoss_nonneg T R D i)]
  exact ⟨fun h ↦ ⟨fun i n ↦ ((discreteSliceLoss_eq_zero_iff hNt hNx hT R D i).mp (h i)).1 n,
    fun n ↦ ((discreteSliceLoss_eq_zero_iff hNt hNx hT R D 0).mp (h 0)).2 rfl n⟩,
    fun ⟨hR, hD⟩ i ↦ (discreteSliceLoss_eq_zero_iff hNt hNx hT R D i).mpr ⟨hR i, fun _ ↦ hD⟩⟩

/-! ### 2. Cumulative Causal Weights and Continuum Collapse -/

private lemma fin_Iio_zero (n : ℕ) : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext k; simp
/-- Cumulative sum `∑ k < i, L k` of prior temporal slice losses. -/
def vanillaCausalSum {N_t : ℕ} (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) : ℝ :=
  ∑ k ∈ Finset.Iio i, L k
/-- Definitional expansion of `vanillaCausalSum`. -/
theorem vanillaCausalSum_def {N_t : ℕ} (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    vanillaCausalSum L i = ∑ k ∈ Finset.Iio i, L k := by rfl
/-- At `i = 0`, `vanillaCausalSum L 0 = 0`. -/
@[simp, grind =] theorem vanillaCausalSum_zero {N_t : ℕ} (L : Fin (N_t + 1) → ℝ) :
    vanillaCausalSum L 0 = 0 := by rw [vanillaCausalSum_def, fin_Iio_zero, Finset.sum_empty]
/-- Nonnegativity of `vanillaCausalSum` for nonnegative slice losses. -/
theorem vanillaCausalSum_nonneg {N_t : ℕ} {L : Fin (N_t + 1) → ℝ}
    (hL : ∀ k, 0 ≤ L k) (i : Fin (N_t + 1)) : 0 ≤ vanillaCausalSum L i :=
  Finset.sum_nonneg fun k _ ↦ hL k
/-- Monotonicity of `vanillaCausalSum` in the slice index for nonnegative slice losses. -/
theorem vanillaCausalSum_mono {N_t : ℕ} {L : Fin (N_t + 1) → ℝ} (hL : ∀ k, 0 ≤ L k) :
    Monotone (vanillaCausalSum L) := fun _ _ hij ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iio_subset_Iio hij) fun k _ _ ↦ hL k

/-- Cumulative causal weight `exp (-ε * ∑ k < i, L k)` from unnormalized prior slice sums. -/
def vanillaCausalWeight {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) : ℝ :=
  Real.exp (-ε * vanillaCausalSum L i)
/-- Definitional expansion of `vanillaCausalWeight`. -/
theorem vanillaCausalWeight_def {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    vanillaCausalWeight ε L i = Real.exp (-ε * vanillaCausalSum L i) := by rfl
/-- At `i = 0`, `vanillaCausalWeight ε L 0 = 1`. -/
@[simp, grind =] theorem vanillaCausalWeight_zero {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) :
    vanillaCausalWeight ε L 0 = 1 := by simp [vanillaCausalWeight_def]
/-- Strict positivity of `vanillaCausalWeight`. -/
theorem vanillaCausalWeight_pos {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    0 < vanillaCausalWeight ε L i := Real.exp_pos _
/-- Upper bound `vanillaCausalWeight ε L i ≤ 1` when `0 ≤ ε` and `∀ k, 0 ≤ L k`. -/
theorem vanillaCausalWeight_le_one {N_t : ℕ} {ε : ℝ} {L : Fin (N_t + 1) → ℝ}
    (hε : 0 ≤ ε) (hL : ∀ k, 0 ≤ L k) (i : Fin (N_t + 1)) : vanillaCausalWeight ε L i ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε)
    (vanillaCausalSum_nonneg hL i))
/-- Antitonicity of `vanillaCausalWeight ε L` in the slice index for `0 ≤ ε` and `∀ k, 0 ≤ L k`. -/
theorem vanillaCausalWeight_antitone {N_t : ℕ} {ε : ℝ} {L : Fin (N_t + 1) → ℝ}
    (hε : 0 ≤ ε) (hL : ∀ k, 0 ≤ L k) : Antitone (vanillaCausalWeight ε L) := fun _ _ hij ↦
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (vanillaCausalSum_mono hL hij) (neg_nonpos.mpr hε))
/-- Strict weight decay `w i < w j` for `j < i` when `0 < ε`, `∀ k, 0 ≤ L k`, and `0 < L j`. -/
theorem vanillaCausalWeight_strict_lt_of_prev_pos {N_t : ℕ} {ε : ℝ} {L : Fin (N_t + 1) → ℝ}
    (hε : 0 < ε) (hL : ∀ k, 0 ≤ L k) {j i : Fin (N_t + 1)} (hji : j < i) (hj : 0 < L j) :
    vanillaCausalWeight ε L i < vanillaCausalWeight ε L j := by
  rw [vanillaCausalWeight_def, vanillaCausalWeight_def, Real.exp_lt_exp]
  refine mul_lt_mul_of_neg_left ?_ (neg_lt_zero.mpr hε)
  have hsub : insert j (Finset.Iio j) ⊆ Finset.Iio i := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_Iio.mpr hji
    · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hk').trans hji)
  calc vanillaCausalSum L j < L j + ∑ k ∈ Finset.Iio j, L k := lt_add_of_pos_left _ hj
    _ = ∑ k ∈ insert j (Finset.Iio j), L k := (Finset.sum_insert (by simp)).symm
    _ ≤ vanillaCausalSum L i := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hL k
/-- If `0 < ε`, `∀ k, 0 ≤ L k`, and `∃ k < i, 0 < L k`, then `vanillaCausalWeight ε L i < 1`. -/
theorem vanillaCausalWeight_lt_one_of_prev_pos {N_t : ℕ} {ε : ℝ} {L : Fin (N_t + 1) → ℝ}
    (hε : 0 < ε) (hL : ∀ k, 0 ≤ L k) {i : Fin (N_t + 1)} (hprev : ∃ k < i, 0 < L k) :
    vanillaCausalWeight ε L i < 1 := by
  obtain ⟨k, hki, hk⟩ := hprev
  exact (vanillaCausalWeight_strict_lt_of_prev_pos hε hL hki hk).trans_le
    (vanillaCausalWeight_le_one hε.le hL k)

/-- Discrete weighted residual loss using cumulative weights `vanillaCausalWeight`. -/
def vanillaCausalLoss {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) : ℝ :=
  weightedTemporalLoss N_t (vanillaCausalWeight ε L) L
/-- Definitional expansion of `vanillaCausalLoss`. -/
theorem vanillaCausalLoss_def {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) :
    vanillaCausalLoss ε L = weightedTemporalLoss N_t (vanillaCausalWeight ε L) L := by rfl
/-- For `0 < N_t` and nonnegative slice losses, `vanillaCausalLoss` vanishes iff all `L i = 0`. -/
theorem vanillaCausalLoss_eq_zero_iff {N_t : ℕ} {L : Fin (N_t + 1) → ℝ}
    (hNt : 0 < N_t) (ε : ℝ) (hL : ∀ i, 0 ≤ L i) : vanillaCausalLoss ε L = 0 ↔ ∀ i, L i = 0 :=
  weightedTemporalLoss_eq_zero_iff hNt (fun i ↦ vanillaCausalWeight_pos ε L i) hL
/-- Continuous-time cumulative weight `exp (-ε * (N_t / t) * ∫_0^t L(t') dt')` on `[0, t]`. -/
def vanillaContinuousWeight (N_t : ℕ) (ε t : ℝ) (L : ℝ → ℝ) : ℝ :=
  Real.exp (-ε * ((N_t : ℝ) / t) * ∫ t' in (0 : ℝ)..t, L t')
/-- Definitional expansion of `vanillaContinuousWeight`. -/
theorem vanillaContinuousWeight_def (N_t : ℕ) (ε t : ℝ) (L : ℝ → ℝ) :
    vanillaContinuousWeight N_t ε t L =
      Real.exp (-ε * ((N_t : ℝ) / t) * ∫ t' in (0 : ℝ)..t, L t') := by rfl

/-- Continuous-time cumulative-weighted residual loss at time-grid refinement `N_t`. -/
def vanillaContinuousLoss (N_t : ℕ) (T ε : ℝ) (L : ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, vanillaContinuousWeight N_t ε t L * L t
/-- Definitional expansion of `vanillaContinuousLoss`. -/
theorem vanillaContinuousLoss_def (N_t : ℕ) (T ε : ℝ) (L : ℝ → ℝ) :
    vanillaContinuousLoss N_t T ε L =
      (1 / T) * ∫ t in (0 : ℝ)..T, vanillaContinuousWeight N_t ε t L * L t := by rfl
/-- Pointwise collapse of `vanillaContinuousWeight` as `N_t → ∞` for `0 < ε`, `0 < t`, and
`0 < ∫ t' in 0..t, L t'`. -/
theorem tendsto_vanillaContinuousWeight_zero {ε t : ℝ} {L : ℝ → ℝ}
    (hε : 0 < ε) (ht : 0 < t) (hInt : 0 < ∫ t' in (0 : ℝ)..t, L t') :
    Tendsto (fun N_t : ℕ ↦ vanillaContinuousWeight N_t ε t L) atTop (𝓝 0) := by
  have hcoef : 0 < (ε / t) * ∫ t' in (0 : ℝ)..t, L t' := by positivity
  have h_eq : (fun N_t : ℕ ↦ vanillaContinuousWeight N_t ε t L) =
      fun N_t : ℕ ↦ Real.exp (-(((ε / t) * ∫ t' in (0 : ℝ)..t, L t') * (N_t : ℝ))) := by
    ext N_t; rw [vanillaContinuousWeight_def]; congr 1; ring
  exact h_eq ▸ Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hcoef tendsto_natCast_atTop_atTop))

private lemma intervalIntegral_pos_of_continuousOn_nonneg_exists {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t) (hfpos : ∃ t₀ ∈ Icc a b, 0 < f t₀) :
    0 < ∫ t in a..b, f t := by
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab continuousOn_const hfc (fun t ht ↦ hf0 t (Ioc_subset_Icc_self ht)) hfpos
/-- If `L` is continuous and nonnegative on `[0, T]` with `0 < L 0`, then
`0 < ∫ t' in 0..t, L t'` for every `t ∈ (0, T]`. -/
theorem integral_pos_on_Ioc_of_pos_at_zero {T : ℝ} {L : ℝ → ℝ}
    (hL_cont : ContinuousOn L (Icc 0 T)) (hL_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ L t)
    (hL0 : 0 < L 0) {t : ℝ} (ht : t ∈ Ioc 0 T) : 0 < ∫ t' in (0 : ℝ)..t, L t' :=
  intervalIntegral_pos_of_continuousOn_nonneg_exists ht.1
    (hL_cont.mono fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hL_nonneg s ⟨hs.1, hs.2.trans ht.2⟩) ⟨0, ⟨le_rfl, ht.1.le⟩, hL0⟩
/-- Integral collapse via Dominated Convergence: for `0 < T`, `0 < ε`, and continuous nonnegative
`L` on `[0, T]` with `0 < ∫ t' in 0..t, L t'` on `(0, T]`, `vanillaContinuousLoss N_t T ε L → 0`
as `N_t → ∞`. -/
theorem tendsto_vanillaContinuousLoss_zero {T ε : ℝ} {L : ℝ → ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hL_cont : ContinuousOn L (Icc 0 T)) (hL_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ L t)
    (hL_cum_pos : ∀ t ∈ Ioc 0 T, 0 < ∫ t' in (0 : ℝ)..t, L t') :
    Tendsto (fun N_t : ℕ ↦ vanillaContinuousLoss N_t T ε L) atTop (𝓝 0) := by
  have h_int : IntegrableOn L (uIcc 0 T) volume :=
    (uIcc_of_le hT.le).symm ▸ hL_cont.integrableOn_Icc
  have h_prim : ContinuousOn (fun t ↦ ∫ t' in (0 : ℝ)..t, L t') (Icc 0 T) := by
    simpa [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval h_int
  have h_meas : ∀ᶠ N_t : ℕ in atTop, AEStronglyMeasurable
      (fun t ↦ vanillaContinuousWeight N_t ε t L * L t) (volume.restrict (Ι 0 T)) :=
    Eventually.of_forall fun N_t ↦ by
      rw [uIoc_of_le hT.le]
      exact ((ContinuousOn.rexp ((continuousOn_const.mul (continuousOn_const.div continuousOn_id
        fun (t : ℝ) (ht : t ∈ Ioc 0 T) ↦ ne_of_gt ht.1)).mul (h_prim.mono Ioc_subset_Icc_self))).mul
        (hL_cont.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᶠ N_t : ℕ in atTop, ∀ᵐ t ∂volume,
      t ∈ Ι 0 T → ‖vanillaContinuousWeight N_t ε t L * L t‖ ≤ L t :=
    Eventually.of_forall fun N_t ↦ Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le hT.le] at ht
      have hL_nn := hL_nonneg t (Ioc_subset_Icc_self ht); have hInt := hL_cum_pos t ht
      have hw_le : vanillaContinuousWeight N_t ε t L ≤ 1 := by
        rw [vanillaContinuousWeight_def, Real.exp_le_one_iff]
        nlinarith [mul_nonneg hε.le (div_nonneg (Nat.cast_nonneg N_t) ht.1.le)]
      have hw_pos : 0 ≤ vanillaContinuousWeight N_t ε t L := (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg hw_pos hL_nn)]
      exact mul_le_of_le_one_left hL_nn hw_le
  have h_lim : ∀ᵐ t ∂volume, t ∈ Ι 0 T →
      Tendsto (fun N_t : ℕ ↦ vanillaContinuousWeight N_t ε t L * L t) atTop (𝓝 (0 : ℝ)) :=
    Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le hT.le] at ht
      simpa using (tendsto_vanillaContinuousWeight_zero hε ht.1 (hL_cum_pos t ht)).mul_const (L t)
  have h_dc := intervalIntegral.tendsto_integral_filter_of_dominated_convergence L
    h_meas h_bound (hL_cont.intervalIntegrable_of_Icc hT.le) h_lim
  simp only [intervalIntegral.integral_zero] at h_dc
  simpa [vanillaContinuousLoss_def] using (tendsto_const_nhds.mul h_dc :
    Tendsto (fun N_t : ℕ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, vanillaContinuousWeight N_t ε t L * L t)
      atTop (𝓝 ((1 / T) * 0)))
/-- At `ε = 0`, `vanillaContinuousLoss N_t T 0 L` is constantly `(1 / T) * ∫_0^T L`. -/
theorem vanillaContinuousLoss_zero_param (N_t : ℕ) (T : ℝ) (L : ℝ → ℝ) :
    vanillaContinuousLoss N_t T 0 L = (1 / T) * ∫ t in (0 : ℝ)..T, L t := by
  simp [vanillaContinuousLoss_def, vanillaContinuousWeight_def]
/-- Sharpness at `ε = 0`: for `0 < T` and continuous nonnegative `L` positive somewhere on `[0, T]`,
`vanillaContinuousLoss N_t T 0 L` does not tend to `0`. -/
theorem not_tendsto_vanillaContinuousLoss_zero_of_eps_zero {T : ℝ} {L : ℝ → ℝ}
    (hT : 0 < T) (hL_cont : ContinuousOn L (Icc 0 T)) (hL_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ L t)
    (hL_pos : ∃ t₀ ∈ Icc 0 T, 0 < L t₀) :
    ¬ Tendsto (fun N_t : ℕ ↦ vanillaContinuousLoss N_t T 0 L) atTop (𝓝 0) := by
  have h_pos : 0 < (1 / T) * ∫ t in (0 : ℝ)..T, L t := mul_pos (one_div_pos.mpr hT)
    (intervalIntegral_pos_of_continuousOn_nonneg_exists hT hL_cont hL_nonneg hL_pos)
  have h_const : Tendsto (fun N_t : ℕ ↦ vanillaContinuousLoss N_t T 0 L) atTop
      (𝓝 ((1 / T) * ∫ t in (0 : ℝ)..T, L t)) := by simp [vanillaContinuousLoss_zero_param]
  exact fun h0 ↦ h_pos.ne' (tendsto_nhds_unique h_const h0)

/-! ### 3. Modified Mean-Cumulative Causal Weights and Non-Degeneracy -/
/-- Mean cumulative temporal score `s_i = (1 / i) * ∑ k < i, L k` (with `s_0 = 0`). -/
def meanCausalScore {N_t : ℕ} (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) : ℝ :=
  (1 / (i.val : ℝ)) * ∑ k ∈ Finset.Iio i, L k
/-- Definitional expansion of `meanCausalScore`. -/
theorem meanCausalScore_def {N_t : ℕ} (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    meanCausalScore L i = (1 / (i.val : ℝ)) * ∑ k ∈ Finset.Iio i, L k := by rfl
/-- At `i = 0`, `meanCausalScore L 0 = 0`. -/
@[simp, grind =] theorem meanCausalScore_zero {N_t : ℕ} (L : Fin (N_t + 1) → ℝ) :
    meanCausalScore L 0 = 0 := by simp [meanCausalScore_def]
/-- Nonnegativity of `meanCausalScore` for nonnegative slice losses. -/
theorem meanCausalScore_nonneg {N_t : ℕ} {L : Fin (N_t + 1) → ℝ}
    (hL : ∀ k, 0 ≤ L k) (i : Fin (N_t + 1)) : 0 ≤ meanCausalScore L i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hL k)
/-- Comparison `meanCausalScore L i ≤ vanillaCausalSum L i` for nonnegative slice losses. -/
theorem meanCausalScore_le_vanillaCausalSum {N_t : ℕ} {L : Fin (N_t + 1) → ℝ}
    (hL : ∀ k, 0 ≤ L k) (i : Fin (N_t + 1)) : meanCausalScore L i ≤ vanillaCausalSum L i := by
  rw [meanCausalScore_def, vanillaCausalSum_def]
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · have hi0 : i = 0 := Fin.ext hi; subst hi0; rw [fin_Iio_zero, Finset.sum_empty, mul_zero]
  · exact mul_le_of_le_one_left (Finset.sum_nonneg fun k _ ↦ hL k)
      (div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity))
/-- Uniform upper bound `meanCausalScore L i ≤ M` when `0 ≤ M` and `∀ k, L k ≤ M`. -/
theorem meanCausalScore_le_of_le {N_t : ℕ} {L : Fin (N_t + 1) → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ k, L k ≤ M) (i : Fin (N_t + 1)) : meanCausalScore L i ≤ M := by
  rw [meanCausalScore_def]
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · simpa [hi] using hM0
  · have hi_pos : (0 : ℝ) < (i.val : ℝ) := by exact_mod_cast hi
    have hsum : ∑ k ∈ Finset.Iio i, L k ≤ (i.val : ℝ) * M :=
      (Finset.sum_le_sum fun k _ ↦ hM k).trans (by simp [Fin.card_Iio])
    calc (1 / (i.val : ℝ)) * ∑ k ∈ Finset.Iio i, L k
        ≤ (1 / (i.val : ℝ)) * ((i.val : ℝ) * M) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M := by field_simp

/-- Modified mean-cumulative causal weight `exp (-ε * s_i)`. -/
def modifiedCausalWeight {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) : ℝ :=
  Real.exp (-ε * meanCausalScore L i)
/-- Definitional expansion of `modifiedCausalWeight`. -/
theorem modifiedCausalWeight_def {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    modifiedCausalWeight ε L i = Real.exp (-ε * meanCausalScore L i) := by rfl
/-- At `i = 0`, `modifiedCausalWeight ε L 0 = 1`. -/
@[simp, grind =] theorem modifiedCausalWeight_zero {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) :
    modifiedCausalWeight ε L 0 = 1 := by simp [modifiedCausalWeight_def]
/-- Strict positivity of `modifiedCausalWeight`. -/
theorem modifiedCausalWeight_pos {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    0 < modifiedCausalWeight ε L i := Real.exp_pos _
/-- Upper bound `modifiedCausalWeight ε L i ≤ 1` when `0 ≤ ε` and `∀ k, 0 ≤ L k`. -/
theorem modifiedCausalWeight_le_one {N_t : ℕ} {ε : ℝ} {L : Fin (N_t + 1) → ℝ}
    (hε : 0 ≤ ε) (hL : ∀ k, 0 ≤ L k) (i : Fin (N_t + 1)) : modifiedCausalWeight ε L i ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε)
    (meanCausalScore_nonneg hL i))
/-- `modifiedCausalWeight` dominates `vanillaCausalWeight` when `0 ≤ ε` and `∀ k, 0 ≤ L k`. -/
theorem vanillaCausalWeight_le_modifiedCausalWeight {N_t : ℕ} {ε : ℝ} {L : Fin (N_t + 1) → ℝ}
    (hε : 0 ≤ ε) (hL : ∀ k, 0 ≤ L k) (i : Fin (N_t + 1)) :
    vanillaCausalWeight ε L i ≤ modifiedCausalWeight ε L i :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (meanCausalScore_le_vanillaCausalSum hL i) (neg_nonpos.mpr hε))
/-- Discrete uniform lower bound: when `0 ≤ ε`, `0 ≤ M`, and `∀ k, L k ≤ M`,
`Real.exp (-ε * M) ≤ modifiedCausalWeight ε L i` uniformly in `N_t` and `i`. -/
theorem exp_neg_le_modifiedCausalWeight {N_t : ℕ} {ε M : ℝ} {L : Fin (N_t + 1) → ℝ}
    (hε : 0 ≤ ε) (hM0 : 0 ≤ M) (hM : ∀ k, L k ≤ M) (i : Fin (N_t + 1)) :
    Real.exp (-ε * M) ≤ modifiedCausalWeight ε L i :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (meanCausalScore_le_of_le hM0 hM i)
    (neg_nonpos.mpr hε))
/-- Variant of the discrete uniform lower bound assuming `∀ k, 0 ≤ L k` and `∀ k, L k ≤ M`. -/
theorem exp_neg_le_modifiedCausalWeight_of_nonneg {N_t : ℕ} {ε M : ℝ} {L : Fin (N_t + 1) → ℝ}
    (hε : 0 ≤ ε) (hL : ∀ k, 0 ≤ L k) (hM : ∀ k, L k ≤ M) (i : Fin (N_t + 1)) :
    Real.exp (-ε * M) ≤ modifiedCausalWeight ε L i :=
  exp_neg_le_modifiedCausalWeight hε ((hL 0).trans (hM 0)) hM i
/-- Discrete modified weighted residual loss. -/
def modifiedCausalLoss {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) : ℝ :=
  weightedTemporalLoss N_t (modifiedCausalWeight ε L) L
/-- Definitional expansion of `modifiedCausalLoss`. -/
theorem modifiedCausalLoss_def {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) :
    modifiedCausalLoss ε L = weightedTemporalLoss N_t (modifiedCausalWeight ε L) L := by rfl
/-- For `0 < N_t` and nonnegative slice losses, `modifiedCausalLoss` vanishes iff all `L i = 0`. -/
theorem modifiedCausalLoss_eq_zero_iff {N_t : ℕ} {L : Fin (N_t + 1) → ℝ}
    (hNt : 0 < N_t) (ε : ℝ) (hL : ∀ i, 0 ≤ L i) : modifiedCausalLoss ε L = 0 ↔ ∀ i, L i = 0 :=
  weightedTemporalLoss_eq_zero_iff hNt (fun i ↦ modifiedCausalWeight_pos ε L i) hL
/-- Continuous mean-cumulative causal score `S(t) = (1 / t) * ∫_0^t L(t') dt'`. -/
def continuousCausalScore (L : ℝ → ℝ) (t : ℝ) : ℝ := (1 / t) * ∫ t' in (0 : ℝ)..t, L t'
/-- Definitional expansion of `continuousCausalScore`. -/
theorem continuousCausalScore_def (L : ℝ → ℝ) (t : ℝ) :
    continuousCausalScore L t = (1 / t) * ∫ t' in (0 : ℝ)..t, L t' := by rfl

/-- Continuous modified causal loss `(1 / T) * ∫_0^T exp (-ε * S(t)) * L(t) dt`. -/
def continuousModifiedCausalLoss (T ε : ℝ) (L : ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, Real.exp (-ε * continuousCausalScore L t) * L t
/-- Definitional expansion of `continuousModifiedCausalLoss`. -/
theorem continuousModifiedCausalLoss_def (T ε : ℝ) (L : ℝ → ℝ) :
    continuousModifiedCausalLoss T ε L =
      (1 / T) * ∫ t in (0 : ℝ)..T, Real.exp (-ε * continuousCausalScore L t) * L t := by rfl
/-- Nonnegativity of `continuousCausalScore` for `L` nonnegative on `[0, T]` and `t ∈ [0, T]`. -/
theorem continuousCausalScore_nonneg {T : ℝ} {L : ℝ → ℝ}
    (hL_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ L t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ continuousCausalScore L t :=
  mul_nonneg (one_div_nonneg.mpr ht.1)
    (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hL_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
/-- Upper bound `continuousCausalScore L t ≤ M` on `Ioc 0 T` when `L` is continuous and bounded by
`M` on `[0, T]`. -/
theorem continuousCausalScore_le_of_le {T M : ℝ} {L : ℝ → ℝ} (hL_cont : ContinuousOn L (Icc 0 T))
    (hL_le : ∀ t ∈ Icc 0 T, L t ≤ M) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    continuousCausalScore L t ≤ M := by
  rw [continuousCausalScore_def]
  have hsub : Icc 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hint : ∫ s in (0 : ℝ)..t, L s ≤ ∫ _ in (0 : ℝ)..t, M :=
    intervalIntegral.integral_mono_on ht.1.le ((hL_cont.mono hsub).intervalIntegrable_of_Icc
      ht.1.le) continuousOn_const.intervalIntegrable fun s hs ↦ hL_le s (hsub hs)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  have htpos := ht.1
  calc (1 / t) * ∫ s in (0 : ℝ)..t, L s
      ≤ (1 / t) * (t * M) := mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr htpos.le)
    _ = M := by field_simp

private lemma continuousOn_div_primitive {T : ℝ} {f : ℝ → ℝ}
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun t ↦ (1 / t) * ∫ t' in (0 : ℝ)..t, f t') (Ioc 0 T) := by
  have h_int : IntegrableOn f (uIcc 0 T) volume := (uIcc_of_le hT.le).symm ▸ hf.integrableOn_Icc
  have h_prim : ContinuousOn (fun t ↦ ∫ t' in (0 : ℝ)..t, f t') (Icc 0 T) := by
    simpa [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval h_int
  exact (continuousOn_const.div continuousOn_id fun (t : ℝ) (ht : t ∈ Ioc 0 T) ↦
    ne_of_gt ht.1).mul (h_prim.mono Ioc_subset_Icc_self)

private lemma continuous_weighted_loss_bounds (c C : ℝ) {T : ℝ} {w L : ℝ → ℝ}
    (hT : 0 < T) (hw_cont : ContinuousOn w (Ioc 0 T)) (hL_cont : ContinuousOn L (Icc 0 T))
    (hL_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ L t) (hw_nonneg : ∀ t ∈ Ioc 0 T, 0 ≤ w t)
    (hw_lower : ∀ t ∈ Ioc 0 T, c ≤ w t) (hw_upper : ∀ t ∈ Ioc 0 T, w t ≤ C) :
    c * ((1 / T) * ∫ t in (0 : ℝ)..T, L t) ≤ (1 / T) * ∫ t in (0 : ℝ)..T, w t * L t ∧
      (1 / T) * ∫ t in (0 : ℝ)..T, w t * L t ≤ C * ((1 / T) * ∫ t in (0 : ℝ)..T, L t) := by
  have hwL_int : IntervalIntegrable (fun t ↦ w t * L t) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine (hL_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm.const_mul C |>.mono'
      ((hw_cont.mul (hL_cont.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Real.norm_of_nonneg (hw_nonneg t ht)]
    exact mul_le_mul_of_nonneg_right (hw_upper t ht) (norm_nonneg _)
  have hL_int : IntervalIntegrable L volume 0 T := hL_cont.intervalIntegrable_of_Icc hT.le
  have hT_nn : 0 ≤ 1 / T := one_div_nonneg.mpr hT.le
  have h_lo : ∫ t in (0 : ℝ)..T, c * L t ≤ ∫ t in (0 : ℝ)..T, w t * L t := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_on (hL_int.1.const_mul c) hwL_int.1 measurableSet_Ioc fun t ht ↦
      mul_le_mul_of_nonneg_right (hw_lower t ht) (hL_nonneg t (Ioc_subset_Icc_self ht))
  have h_hi : ∫ t in (0 : ℝ)..T, w t * L t ≤ ∫ t in (0 : ℝ)..T, C * L t := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_on hwL_int.1 (hL_int.1.const_mul C) measurableSet_Ioc fun t ht ↦
      mul_le_mul_of_nonneg_right (hw_upper t ht) (hL_nonneg t (Ioc_subset_Icc_self ht))
  rw [intervalIntegral.integral_const_mul] at h_lo h_hi
  exact ⟨( by ring : c * ((1 / T) * ∫ t in (0 : ℝ)..T, L t) =
      (1 / T) * (c * ∫ t in (0 : ℝ)..T, L t)).trans_le (mul_le_mul_of_nonneg_left h_lo hT_nn),
    (mul_le_mul_of_nonneg_left h_hi hT_nn).trans_eq (by ring)⟩

private lemma continuous_weighted_loss_pos (c C : ℝ) {T : ℝ} {w L : ℝ → ℝ}
    (hT : 0 < T) (hw_cont : ContinuousOn w (Ioc 0 T)) (hL_cont : ContinuousOn L (Icc 0 T))
    (hL_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ L t) (hL_pos : ∃ t₀ ∈ Icc 0 T, 0 < L t₀)
    (hc : 0 < c) (hw_lower : ∀ t ∈ Ioc 0 T, c ≤ w t) (hw_upper : ∀ t ∈ Ioc 0 T, w t ≤ C) :
    0 < (1 / T) * ∫ t in (0 : ℝ)..T, w t * L t :=
  (mul_pos hc (mul_pos (one_div_pos.mpr hT) (intervalIntegral_pos_of_continuousOn_nonneg_exists hT
    hL_cont hL_nonneg hL_pos))).trans_le (continuous_weighted_loss_bounds c C hT hw_cont hL_cont
    hL_nonneg (fun t ht ↦ hc.le.trans (hw_lower t ht)) hw_lower hw_upper).1
/-- Lower comparison bound for `continuousModifiedCausalLoss` when `0 ≤ L t ≤ M` on `[0, T]`. -/
theorem exp_neg_mul_le_continuousModifiedCausalLoss {T ε M : ℝ} {L : ℝ → ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) (hL_cont : ContinuousOn L (Icc 0 T))
    (hL_bounds : ∀ t ∈ Icc 0 T, 0 ≤ L t ∧ L t ≤ M) :
    Real.exp (-ε * M) * ((1 / T) * ∫ t in (0 : ℝ)..T, L t) ≤
      continuousModifiedCausalLoss T ε L :=
  (continuous_weighted_loss_bounds (Real.exp (-ε * M)) 1 hT
    (ContinuousOn.rexp (continuousOn_const.mul (continuousOn_div_primitive hT hL_cont))) hL_cont
    (fun t ht ↦ (hL_bounds t ht).1) (fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ ht ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (continuousCausalScore_le_of_le hL_cont (fun s hs ↦ (hL_bounds s hs).2) ht)
      (neg_nonpos.mpr hε)))
    (fun _ ht ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε)
      (continuousCausalScore_nonneg (fun s hs ↦ (hL_bounds s hs).1)
        (Ioc_subset_Icc_self ht))))).1
/-- Upper bound `continuousModifiedCausalLoss T ε L ≤ (1 / T) * ∫_0^T L` for `0 ≤ ε` and
nonnegative continuous `L` on `[0, T]`. -/
theorem continuousModifiedCausalLoss_le {T ε : ℝ} {L : ℝ → ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) (hL_cont : ContinuousOn L (Icc 0 T))
    (hL_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ L t) :
    continuousModifiedCausalLoss T ε L ≤ (1 / T) * ∫ t in (0 : ℝ)..T, L t := by
  simpa [continuousModifiedCausalLoss_def, continuousCausalScore_def] using
    (continuous_weighted_loss_bounds 0 1 hT
      (ContinuousOn.rexp (continuousOn_const.mul (continuousOn_div_primitive hT hL_cont))) hL_cont
      hL_nonneg (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ (Real.exp_pos _).le)
      fun t ht ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε)
        (continuousCausalScore_nonneg hL_nonneg (Ioc_subset_Icc_self ht)))).2
/-- Strict positivity of `continuousModifiedCausalLoss` for continuous nonnegative `L` on `[0, T]`
that is positive at some point of `[0, T]`. -/
theorem continuousModifiedCausalLoss_pos {T : ℝ} (ε : ℝ) {L : ℝ → ℝ}
    (hT : 0 < T) (hL_cont : ContinuousOn L (Icc 0 T)) (hL_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ L t)
    (hL_pos : ∃ t₀ ∈ Icc 0 T, 0 < L t₀) : 0 < continuousModifiedCausalLoss T ε L := by
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩ hL_cont
  have hS : ∀ t ∈ Ioc 0 T, 0 ≤ continuousCausalScore L t ∧
      continuousCausalScore L t ≤ L t_max := fun t ht ↦
    ⟨continuousCausalScore_nonneg hL_nonneg (Ioc_subset_Icc_self ht),
      continuousCausalScore_le_of_le hL_cont (fun s hs ↦ ht_max hs) ht⟩
  refine continuous_weighted_loss_pos (Real.exp (-|ε| * L t_max)) (Real.exp (|ε| * L t_max))
    hT (ContinuousOn.rexp (continuousOn_const.mul (continuousOn_div_primitive hT hL_cont))) hL_cont
    hL_nonneg hL_pos (Real.exp_pos _) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_left (hS t ht).2 (neg_nonpos.mpr
      (abs_nonneg ε))).trans (mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self ε)) (hS t ht).1))
  · exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_abs ε) (hS t ht).1).trans
      (mul_le_mul_of_nonneg_left (hS t ht).2 (abs_nonneg ε)))

/-! ### 4. Heaviside-Weighted Causal Loss (Exact and Logistic-Smoothed) -/
/-- Discrete Heaviside-approximated causal weight `(1 + exp (2 * ε * s_i))⁻¹`. -/
def heavisideCausalWeight {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) : ℝ :=
  (1 + Real.exp (2 * ε * meanCausalScore L i))⁻¹
/-- Definitional expansion of `heavisideCausalWeight`. -/
theorem heavisideCausalWeight_def {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    heavisideCausalWeight ε L i = (1 + Real.exp (2 * ε * meanCausalScore L i))⁻¹ := by rfl
/-- At `i = 0`, `heavisideCausalWeight ε L 0 = 1 / 2`. -/
@[simp, grind =] theorem heavisideCausalWeight_zero {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) :
    heavisideCausalWeight ε L 0 = 1 / 2 := by simp [heavisideCausalWeight_def]; norm_num
/-- Strict positivity of `heavisideCausalWeight`. -/
theorem heavisideCausalWeight_pos {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ)
    (i : Fin (N_t + 1)) : 0 < heavisideCausalWeight ε L i := by
  rw [heavisideCausalWeight_def]; positivity
/-- Upper bound `heavisideCausalWeight ε L i ≤ 1 / 2` for `0 ≤ ε` and `∀ k, 0 ≤ L k`. -/
theorem heavisideCausalWeight_le_half {N_t : ℕ} {ε : ℝ} {L : Fin (N_t + 1) → ℝ}
    (hε : 0 ≤ ε) (hL : ∀ k, 0 ≤ L k) (i : Fin (N_t + 1)) :
    heavisideCausalWeight ε L i ≤ 1 / 2 := by
  rw [heavisideCausalWeight_def, one_div]
  have hexp : 1 ≤ Real.exp (2 * ε * meanCausalScore L i) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hε) (meanCausalScore_nonneg hL i))
  exact inv_anti₀ zero_lt_two (by linarith)

private lemma inv_one_add_exp_two_mul_eq_one_sub (ε s : ℝ) :
    (1 + Real.exp (2 * ε * s))⁻¹ = 1 - (1 + Real.exp (-2 * ε * s))⁻¹ := by
  rw [← logisticHeaviside_def, ← logisticHeaviside_neg, logisticHeaviside_def]; ring_nf
/-- Bridge identity expressing `heavisideCausalWeight` as `1 - logisticHeaviside` applied to
`meanCausalScore`. -/
theorem heavisideCausalWeight_eq_one_sub_logisticHeaviside {N_t : ℕ} (ε : ℝ)
    (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    heavisideCausalWeight ε L i = 1 - logisticHeaviside ε (meanCausalScore L i) := by
  rw [heavisideCausalWeight_def, inv_one_add_exp_two_mul_eq_one_sub, logisticHeaviside_def]
/-- Explicit logistic complement `heavisideCausalWeight ε L i = 1 - (1 + exp (-2 * ε * s_i))⁻¹`. -/
theorem heavisideCausalWeight_eq_one_sub_logistic {N_t : ℕ} (ε : ℝ)
    (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    heavisideCausalWeight ε L i = 1 - (1 + Real.exp (-2 * ε * meanCausalScore L i))⁻¹ :=
  inv_one_add_exp_two_mul_eq_one_sub ε (meanCausalScore L i)
/-- AM–GM comparison `heavisideCausalWeight ε L i ≤ (1 / 2) * modifiedCausalWeight ε L i`. -/
theorem heavisideCausalWeight_le_half_modifiedCausalWeight {N_t : ℕ} (ε : ℝ)
    (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    heavisideCausalWeight ε L i ≤ (1 / 2) * modifiedCausalWeight ε L i := by
  rw [heavisideCausalWeight_def, modifiedCausalWeight_def]
  set x : ℝ := ε * meanCausalScore L i
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add, two_mul]
  have hamgm : 2 * Real.exp x ≤ 1 + Real.exp (2 * x) := by nlinarith [sq_nonneg (Real.exp x - 1)]
  rw [show 2 * ε * meanCausalScore L i = 2 * x by ring, show -ε * meanCausalScore L i = -x by ring]
  calc (1 + Real.exp (2 * x))⁻¹ ≤ (2 * Real.exp x)⁻¹ := inv_anti₀ (by positivity) hamgm
    _ = (1 / 2) * Real.exp (-x) := by rw [Real.exp_neg, mul_inv, one_div]
/-- Asymptotic limit of `heavisideCausalWeight ε L i` as `ε → ∞`: converges to `1 / 2` when
`meanCausalScore L i = 0`, and to `0` when `0 < meanCausalScore L i`. -/
theorem tendsto_heavisideCausalWeight_atTop {N_t : ℕ} (L : Fin (N_t + 1) → ℝ)
    (i : Fin (N_t + 1)) (hL : ∀ k, 0 ≤ L k) :
    Tendsto (fun ε : ℝ ↦ heavisideCausalWeight ε L i) atTop
      (𝓝 (if meanCausalScore L i = 0 then (1 / 2 : ℝ) else 0)) := by
  have hlim : Tendsto (fun ε : ℝ ↦ heavisideCausalWeight ε L i) atTop
      (𝓝 (1 - heavisideStep (meanCausalScore L i))) := by
    simpa only [heavisideCausalWeight_eq_one_sub_logisticHeaviside] using
      tendsto_const_nhds.sub (tendsto_logisticHeaviside_atTop (meanCausalScore L i))
  by_cases h0 : meanCausalScore L i = 0
  · rw [h0, heavisideStep_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hlim
    simpa [h0] using hlim
  · simpa [h0, heavisideStep_of_pos (lt_of_le_of_ne (meanCausalScore_nonneg hL i) (Ne.symm h0))]
      using hlim

/-- Exact Heaviside-weighted continuous causal loss
`(1 / T) * ∫ t in 0..T, (1 - heavisideStep (continuousCausalScore L t)) * L t`. -/
def exactHeavisideCausalLoss (T : ℝ) (L : ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, (1 - heavisideStep (continuousCausalScore L t)) * L t
/-- Definitional expansion of `exactHeavisideCausalLoss`. -/
theorem exactHeavisideCausalLoss_def (T : ℝ) (L : ℝ → ℝ) :
    exactHeavisideCausalLoss T L =
      (1 / T) * ∫ t in (0 : ℝ)..T, (1 - heavisideStep (continuousCausalScore L t)) * L t := by rfl
/-- Nonnegativity of `exactHeavisideCausalLoss` when `0 ≤ T` and `L` is nonnegative on `[0, T]`. -/
theorem exactHeavisideCausalLoss_nonneg {T : ℝ} {L : ℝ → ℝ}
    (hT : 0 ≤ T) (hL : ∀ t ∈ Icc 0 T, 0 ≤ L t) : 0 ≤ exactHeavisideCausalLoss T L :=
  exactHeavisideCausalLoss_def T L ▸ mul_nonneg (one_div_nonneg.mpr hT)
    (intervalIntegral.integral_nonneg hT fun t ht ↦
      mul_nonneg (sub_nonneg.mpr (heavisideStep_le_one _)) (hL t ht))
/-- Degeneracy of the unsmoothed Heaviside causal loss under positive initial loss: when `0 < T`,
`L` is continuous and nonnegative on `[0, T]`, and `0 < L 0`, `continuousCausalScore L t > 0` on
`(0, T]`, so `1 - heavisideStep (continuousCausalScore L t) = 0` and
`exactHeavisideCausalLoss T L = 0`. -/
theorem exactHeavisideCausalLoss_eq_zero_of_pos_at_zero {T : ℝ} {L : ℝ → ℝ} (hT : 0 < T)
    (hL_cont : ContinuousOn L (Icc 0 T)) (hL_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ L t) (hL0 : 0 < L 0) :
    exactHeavisideCausalLoss T L = 0 := by
  rw [exactHeavisideCausalLoss_def, intervalIntegral.integral_of_le hT.le,
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      have hS : 0 < continuousCausalScore L t := mul_pos (one_div_pos.mpr ht.1)
        (integral_pos_on_Ioc_of_pos_at_zero hL_cont hL_nonneg hL0 ht)
      rw [heavisideStep_of_pos hS, sub_self, zero_mul], mul_zero]

/-- Continuous logistic-smoothed Heaviside causal loss. -/
def continuousHeavisideCausalLoss (T ε : ℝ) (L : ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, (1 + Real.exp (2 * ε * continuousCausalScore L t))⁻¹ * L t
/-- Definitional expansion of `continuousHeavisideCausalLoss`. -/
theorem continuousHeavisideCausalLoss_def (T ε : ℝ) (L : ℝ → ℝ) :
    continuousHeavisideCausalLoss T ε L =
      (1 / T) * ∫ t in (0 : ℝ)..T, (1 + Real.exp (2 * ε * continuousCausalScore L t))⁻¹ * L t := by
  rfl
/-- Two-sided comparison bounds for `continuousHeavisideCausalLoss` when `0 ≤ ε` and
`0 ≤ L t ≤ M` on `[0, T]`. -/
theorem continuousHeavisideCausalLoss_bounds {T ε M : ℝ} {L : ℝ → ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) (hL_cont : ContinuousOn L (Icc 0 T))
    (hL_bounds : ∀ t ∈ Icc 0 T, 0 ≤ L t ∧ L t ≤ M) :
    (1 + Real.exp (2 * ε * M))⁻¹ * ((1 / T) * ∫ t in (0 : ℝ)..T, L t) ≤
        continuousHeavisideCausalLoss T ε L ∧
      continuousHeavisideCausalLoss T ε L ≤ (1 / 2) * ((1 / T) * ∫ t in (0 : ℝ)..T, L t) := by
  have hw_cont : ContinuousOn (fun t ↦ (1 + Real.exp (2 * ε * continuousCausalScore L t))⁻¹)
      (Ioc 0 T) := ContinuousOn.inv₀ (continuousOn_const.add (ContinuousOn.rexp
    (continuousOn_const.mul (continuousOn_div_primitive hT hL_cont)))) fun _ _ ↦ by positivity
  have hL_nn : ∀ t ∈ Icc 0 T, 0 ≤ L t := fun t ht ↦ (hL_bounds t ht).1
  refine continuous_weighted_loss_bounds (1 + Real.exp (2 * ε * M))⁻¹ (1 / 2) hT hw_cont hL_cont
    hL_nn (fun _ _ ↦ by positivity)
    (fun _ ht ↦ inv_anti₀ (by positivity) (add_le_add_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (continuousCausalScore_le_of_le hL_cont
        (fun s hs ↦ (hL_bounds s hs).2) ht) (mul_nonneg zero_le_two hε))) 1))
    (fun _ ht ↦ one_div (2 : ℝ) ▸ inv_anti₀ zero_lt_two (by linarith [Real.one_le_exp (mul_nonneg
      (mul_nonneg zero_le_two hε) (continuousCausalScore_nonneg hL_nn (Ioc_subset_Icc_self ht)))]))
/-- Strict positivity of `continuousHeavisideCausalLoss` for continuous nonnegative `L` on `[0, T]`
that is positive at some point of `[0, T]`. -/
theorem continuousHeavisideCausalLoss_pos {T : ℝ} (ε : ℝ) {L : ℝ → ℝ}
    (hT : 0 < T) (hL_cont : ContinuousOn L (Icc 0 T)) (hL_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ L t)
    (hL_pos : ∃ t₀ ∈ Icc 0 T, 0 < L t₀) : 0 < continuousHeavisideCausalLoss T ε L := by
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩ hL_cont
  have hw_cont : ContinuousOn (fun t ↦ (1 + Real.exp (2 * ε * continuousCausalScore L t))⁻¹)
      (Ioc 0 T) := ContinuousOn.inv₀ (continuousOn_const.add (ContinuousOn.rexp
    (continuousOn_const.mul (continuousOn_div_primitive hT hL_cont)))) fun _ _ ↦ by positivity
  refine continuous_weighted_loss_pos (1 + Real.exp (2 * |ε| * L t_max))⁻¹ 1 hT hw_cont hL_cont
    hL_nonneg hL_pos (by positivity) (fun t ht ↦ ?_) (fun t _ ↦ ?_)
  · refine inv_anti₀ (by positivity) (add_le_add_right (Real.exp_le_exp.mpr ?_) 1)
    have h0 := continuousCausalScore_nonneg hL_nonneg (Ioc_subset_Icc_self ht)
    have hM := continuousCausalScore_le_of_le hL_cont (fun s hs ↦ ht_max hs) ht
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self ε) zero_le_two)
      h0).trans (mul_le_mul_of_nonneg_left hM (mul_nonneg zero_le_two (abs_nonneg ε)))
  · exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (2 * ε * continuousCausalScore L t)])
/-- Dominated Convergence limit as `ε → +∞`: for `0 < T` and `L` continuous on `[0, T]`,
`continuousHeavisideCausalLoss T ε L` converges to `exactHeavisideCausalLoss T L`. -/
theorem tendsto_continuousHeavisideCausalLoss_atTop {T : ℝ} {L : ℝ → ℝ}
    (hT : 0 < T) (hL_cont : ContinuousOn L (Icc 0 T)) :
    Tendsto (fun ε : ℝ ↦ continuousHeavisideCausalLoss T ε L) atTop
      (𝓝 (exactHeavisideCausalLoss T L)) := by
  have hS_cont : ContinuousOn (continuousCausalScore L) (Ioc 0 T) :=
    continuousOn_div_primitive hT hL_cont
  have h_meas : ∀ᶠ ε : ℝ in atTop, AEStronglyMeasurable
      (fun t ↦ (1 + Real.exp (2 * ε * continuousCausalScore L t))⁻¹ * L t)
      (volume.restrict (Ι 0 T)) :=
    Eventually.of_forall fun ε ↦ by
      rw [uIoc_of_le hT.le]
      have hw : ContinuousOn (fun t ↦ (1 + Real.exp (2 * ε * continuousCausalScore L t))⁻¹)
          (Ioc 0 T) := ContinuousOn.inv₀ (continuousOn_const.add (ContinuousOn.rexp
        (continuousOn_const.mul hS_cont))) fun _ _ ↦ by positivity
      exact (hw.mul (hL_cont.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᶠ ε : ℝ in atTop, ∀ᵐ t ∂volume,
      t ∈ Ι 0 T → ‖(1 + Real.exp (2 * ε * continuousCausalScore L t))⁻¹ * L t‖ ≤ ‖L t‖ :=
    Eventually.of_forall fun ε ↦ Eventually.of_forall fun t _ ↦ by
      have hw_nn : 0 ≤ (1 + Real.exp (2 * ε * continuousCausalScore L t))⁻¹ := by positivity
      rw [norm_mul, Real.norm_of_nonneg hw_nn]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (2 * ε * continuousCausalScore L t)]))
  have h_lim : ∀ᵐ t ∂volume, t ∈ Ι 0 T →
      Tendsto (fun ε : ℝ ↦ (1 + Real.exp (2 * ε * continuousCausalScore L t))⁻¹ * L t) atTop
        (𝓝 ((1 - heavisideStep (continuousCausalScore L t)) * L t)) :=
    Eventually.of_forall fun t _ ↦
      ((tendsto_const_nhds.sub
        (tendsto_logisticHeaviside_atTop (continuousCausalScore L t))).mul_const (L t)).congr
        fun ε ↦ by rw [← logisticHeaviside_neg, logisticHeaviside_def]; ring_nf
  simpa only [continuousHeavisideCausalLoss_def, exactHeavisideCausalLoss_def] using
    tendsto_const_nhds.mul (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ ‖L t‖) h_meas h_bound (hL_cont.norm.intervalIntegrable_of_Icc hT.le) h_lim)

/-! ### 5. Dirac-Weighted Causal Loss -/
/-- Time-weighted causal score `s̃_i = (1 / i) * ∑ k < i, k * L k` (with `s̃_0 = 0`). -/
def timeWeightedCausalScore {N_t : ℕ} (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) : ℝ :=
  (1 / (i.val : ℝ)) * ∑ k ∈ Finset.Iio i, (k.val : ℝ) * L k
/-- Definitional expansion of `timeWeightedCausalScore`. -/
theorem timeWeightedCausalScore_def {N_t : ℕ} (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    timeWeightedCausalScore L i =
      (1 / (i.val : ℝ)) * ∑ k ∈ Finset.Iio i, (k.val : ℝ) * L k := by rfl
/-- At `i = 0`, `timeWeightedCausalScore L 0 = 0`. -/
@[simp, grind =] theorem timeWeightedCausalScore_zero {N_t : ℕ} (L : Fin (N_t + 1) → ℝ) :
    timeWeightedCausalScore L 0 = 0 := by simp [timeWeightedCausalScore_def]
/-- Nonnegativity of `timeWeightedCausalScore` for nonnegative slice losses. -/
theorem timeWeightedCausalScore_nonneg {N_t : ℕ} {L : Fin (N_t + 1) → ℝ}
    (hL : ∀ k, 0 ≤ L k) (i : Fin (N_t + 1)) : 0 ≤ timeWeightedCausalScore L i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hL k))
/-- Discrete Dirac-approximated causal weight `exp (-ε * s̃_i^2)`. -/
def diracCausalWeight {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) : ℝ :=
  Real.exp (-ε * (timeWeightedCausalScore L i) ^ 2)
/-- Definitional expansion of `diracCausalWeight`. -/
theorem diracCausalWeight_def {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    diracCausalWeight ε L i = Real.exp (-ε * (timeWeightedCausalScore L i) ^ 2) := by rfl
/-- At `i = 0`, `diracCausalWeight ε L 0 = 1`. -/
@[simp, grind =] theorem diracCausalWeight_zero {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) :
    diracCausalWeight ε L 0 = 1 := by simp [diracCausalWeight_def]
/-- Strict positivity of `diracCausalWeight`. -/
theorem diracCausalWeight_pos {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    0 < diracCausalWeight ε L i := Real.exp_pos _
/-- Upper bound `diracCausalWeight ε L i ≤ 1` when `0 ≤ ε`. -/
theorem diracCausalWeight_le_one {N_t : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) : diracCausalWeight ε L i ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (sq_nonneg _))
/-- Mesh-scaling law for the Dirac weight: substituting `t_k = k * (T / N_t)` and step `T / N_t`
absorbs `(T / N_t) ^ 2` into `ε`. -/
theorem diracCausalWeight_grid_scaling {N_t : ℕ} {T : ℝ} (hNt : 0 < N_t) (hT : T ≠ 0)
    (ε : ℝ) (L : Fin (N_t + 1) → ℝ) (i : Fin (N_t + 1)) :
    Real.exp (-ε * ((1 / ((i.val : ℝ) * (T / N_t))) *
      ∑ k ∈ Finset.Iio i, ((k.val : ℝ) * (T / N_t)) * L k * (T / N_t)) ^ 2) =
      diracCausalWeight (ε * (T / N_t) ^ 2) L i := by
  rw [diracCausalWeight_def, timeWeightedCausalScore_def]
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · simp [hi]
  · have hdt : T / (N_t : ℝ) ≠ 0 := div_ne_zero hT (Nat.cast_ne_zero.mpr hNt.ne')
    have hi_ne : (i.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
    have hsum : ∑ k ∈ Finset.Iio i, ((k.val : ℝ) * (T / N_t)) * L k * (T / N_t) =
        (T / N_t) ^ 2 * ∑ k ∈ Finset.Iio i, (k.val : ℝ) * L k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; congr 1; field_simp

/-- Discrete Dirac-weighted residual loss. -/
def diracCausalLoss {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) : ℝ :=
  weightedTemporalLoss N_t (diracCausalWeight ε L) L
/-- Definitional expansion of `diracCausalLoss`. -/
theorem diracCausalLoss_def {N_t : ℕ} (ε : ℝ) (L : Fin (N_t + 1) → ℝ) :
    diracCausalLoss ε L = weightedTemporalLoss N_t (diracCausalWeight ε L) L := by rfl
/-- For `0 < N_t` and nonnegative slice losses, `diracCausalLoss` vanishes iff all `L i = 0`. -/
theorem diracCausalLoss_eq_zero_iff {N_t : ℕ} {L : Fin (N_t + 1) → ℝ}
    (hNt : 0 < N_t) (ε : ℝ) (hL : ∀ i, 0 ≤ L i) : diracCausalLoss ε L = 0 ↔ ∀ i, L i = 0 :=
  weightedTemporalLoss_eq_zero_iff hNt (fun i ↦ diracCausalWeight_pos ε L i) hL
/-- Continuous Dirac time-weighted score `(1 / t) * ∫_0^t t' * L(t') dt'`. -/
def continuousDiracScore (L : ℝ → ℝ) (t : ℝ) : ℝ := (1 / t) * ∫ t' in (0 : ℝ)..t, t' * L t'
/-- Definitional expansion of `continuousDiracScore`. -/
theorem continuousDiracScore_def (L : ℝ → ℝ) (t : ℝ) :
    continuousDiracScore L t = (1 / t) * ∫ t' in (0 : ℝ)..t, t' * L t' := by rfl

/-- Continuous Dirac-weighted causal loss. -/
def continuousDiracCausalLoss (T ε : ℝ) (L : ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, Real.exp (-ε * (continuousDiracScore L t) ^ 2) * L t
/-- Definitional expansion of `continuousDiracCausalLoss`. -/
theorem continuousDiracCausalLoss_def (T ε : ℝ) (L : ℝ → ℝ) :
    continuousDiracCausalLoss T ε L =
      (1 / T) * ∫ t in (0 : ℝ)..T, Real.exp (-ε * (continuousDiracScore L t) ^ 2) * L t := by rfl

private lemma continuousDiracScore_bounds {T M : ℝ} {L : ℝ → ℝ}
    (hL_cont : ContinuousOn L (Icc 0 T))
    (hL_bounds : ∀ t ∈ Icc 0 T, 0 ≤ L t ∧ L t ≤ M) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    0 ≤ continuousDiracScore L t ∧ continuousDiracScore L t ≤ T * M := by
  have hsub : Icc 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have htpos := ht.1
  refine ⟨mul_nonneg (one_div_nonneg.mpr htpos.le) (intervalIntegral.integral_nonneg htpos.le
    fun s hs ↦ mul_nonneg hs.1 (hL_bounds s (hsub hs)).1), ?_⟩
  have hint : ∫ s in (0 : ℝ)..t, s * L s ≤ ∫ _ in (0 : ℝ)..t, T * M :=
    intervalIntegral.integral_mono_on htpos.le
      ((continuousOn_id.mul (hL_cont.mono hsub)).intervalIntegrable_of_Icc htpos.le)
      continuousOn_const.intervalIntegrable fun s hs ↦
      mul_le_mul (hsub hs).2 (hL_bounds s (hsub hs)).2 (hL_bounds s (hsub hs)).1
        (htpos.le.trans ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  rw [continuousDiracScore_def]
  calc (1 / t) * ∫ s in (0 : ℝ)..t, s * L s
      ≤ (1 / t) * (t * (T * M)) := mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr htpos.le)
    _ = T * M := by field_simp
/-- Two-sided comparison bounds for `continuousDiracCausalLoss` when `0 ≤ ε` and `0 ≤ L t ≤ M`
on `[0, T]`. -/
theorem continuousDiracCausalLoss_bounds {T ε M : ℝ} {L : ℝ → ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) (hL_cont : ContinuousOn L (Icc 0 T))
    (hL_bounds : ∀ t ∈ Icc 0 T, 0 ≤ L t ∧ L t ≤ M) :
    Real.exp (-ε * (T * M) ^ 2) * ((1 / T) * ∫ t in (0 : ℝ)..T, L t) ≤
        continuousDiracCausalLoss T ε L ∧
      continuousDiracCausalLoss T ε L ≤ (1 / T) * ∫ t in (0 : ℝ)..T, L t := by
  have hw_cont : ContinuousOn (fun t ↦ Real.exp (-ε * (continuousDiracScore L t) ^ 2)) (Ioc 0 T) :=
    ContinuousOn.rexp (continuousOn_const.mul
      ((continuousOn_div_primitive hT (continuousOn_id.mul hL_cont)).pow 2))
  simpa [continuousDiracCausalLoss_def] using continuous_weighted_loss_bounds
    (Real.exp (-ε * (T * M) ^ 2)) 1 hT hw_cont hL_cont (fun t ht ↦ (hL_bounds t ht).1)
    (fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ ht ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by
      have hS := continuousDiracScore_bounds hL_cont hL_bounds ht; nlinarith [hS.1, hS.2])
      (neg_nonpos.mpr hε)))
    (fun _ _ ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε)
      (sq_nonneg _)))
/-- Strict positivity of `continuousDiracCausalLoss` for continuous nonnegative `L` on `[0, T]`
that is positive at some point of `[0, T]`. -/
theorem continuousDiracCausalLoss_pos {T : ℝ} (ε : ℝ) {L : ℝ → ℝ}
    (hT : 0 < T) (hL_cont : ContinuousOn L (Icc 0 T)) (hL_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ L t)
    (hL_pos : ∃ t₀ ∈ Icc 0 T, 0 < L t₀) : 0 < continuousDiracCausalLoss T ε L := by
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩ hL_cont
  have hw_cont : ContinuousOn (fun t ↦ Real.exp (-ε * (continuousDiracScore L t) ^ 2)) (Ioc 0 T) :=
    ContinuousOn.rexp (continuousOn_const.mul
      ((continuousOn_div_primitive hT (continuousOn_id.mul hL_cont)).pow 2))
  have hS_sq : ∀ t ∈ Ioc 0 T, (continuousDiracScore L t) ^ 2 ≤ (T * L t_max) ^ 2 := fun t ht ↦ by
    have hS := continuousDiracScore_bounds hL_cont (fun s hs ↦ ⟨hL_nonneg s hs, ht_max hs⟩) ht
    nlinarith [hS.1, hS.2]
  refine continuous_weighted_loss_pos (Real.exp (-|ε| * (T * L t_max) ^ 2))
    (Real.exp (|ε| * (T * L t_max) ^ 2)) hT hw_cont hL_cont hL_nonneg hL_pos (Real.exp_pos _)
    (fun t ht ↦ Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_left (hS_sq t ht)
      (neg_nonpos.mpr (abs_nonneg ε))).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self ε)) (sq_nonneg _))))
    (fun t ht ↦ Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_abs ε)
      (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (hS_sq t ht) (abs_nonneg ε))))

/-! ### 6. Concrete Separation and Non-Vacuity Witnesses -/
/-- Concrete `Fin 3` (`N_t = 2`) witness separating cumulative, modified, Heaviside, and Dirac
weights on constant unit slice losses `L = 1` at `ε = 1`. -/
theorem fin3_const_one_weight_witness :
    let L : Fin 3 → ℝ := fun _ ↦ 1
    vanillaCausalWeight 1 L 2 = Real.exp (-2) ∧ modifiedCausalWeight 1 L 2 = Real.exp (-1) ∧
      vanillaCausalWeight 1 L 2 < modifiedCausalWeight 1 L 2 ∧
      heavisideCausalWeight 1 L 2 = (1 + Real.exp 2)⁻¹ ∧
      heavisideCausalWeight 1 L 2 < (1 / 2) * modifiedCausalWeight 1 L 2 ∧
      diracCausalWeight 1 L 2 = Real.exp (-(1 / 4)) := by
  intro L; have hIio2 : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
  have hv : vanillaCausalWeight 1 L 2 = Real.exp (-2) := by
    simp [vanillaCausalWeight_def, vanillaCausalSum_def, hIio2, L]
  have hm : modifiedCausalWeight 1 L 2 = Real.exp (-1) := by
    simp [modifiedCausalWeight_def, meanCausalScore_def, hIio2, L]
  have hh : heavisideCausalWeight 1 L 2 = (1 + Real.exp 2)⁻¹ := by
    simp [heavisideCausalWeight_def, meanCausalScore_def, hIio2, L]
  have hd : diracCausalWeight 1 L 2 = Real.exp (-(1 / 4)) := by
    simp [diracCausalWeight_def, timeWeightedCausalScore_def, hIio2, L]; norm_num
  have hlt2 : heavisideCausalWeight 1 L 2 < (1 / 2) * modifiedCausalWeight 1 L 2 := by
    rw [hh, hm]; have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos))
    calc (1 + Real.exp 2)⁻¹ < (2 * Real.exp 1)⁻¹ := inv_strictAnti₀ (by positivity) (by nlinarith)
      _ = (1 / 2) * Real.exp (-1) := by rw [Real.exp_neg, mul_inv, one_div]
  exact ⟨hv, hm, by rw [hv, hm, Real.exp_lt_exp]; norm_num, hh, hlt2, hd⟩
/-- Continuum separation witness on `T = 1`, `ε = 1`, `L ≡ 1`: the cumulative-weight continuous
loss tends to `0` as `N_t → ∞` and `exactHeavisideCausalLoss` vanishes identically, whereas the
modified, logistic-smoothed Heaviside, and Dirac continuous losses stay strictly positive. -/
theorem continuous_const_one_separation_witness :
    Tendsto (fun N_t : ℕ ↦ vanillaContinuousLoss N_t 1 1 (fun _ ↦ 1)) atTop (𝓝 0) ∧
      exactHeavisideCausalLoss 1 (fun _ ↦ 1) = 0 ∧
      continuousModifiedCausalLoss 1 1 (fun _ ↦ 1) = Real.exp (-1) ∧
      0 < continuousModifiedCausalLoss 1 1 (fun _ ↦ 1) ∧
      continuousHeavisideCausalLoss 1 1 (fun _ ↦ 1) = (1 + Real.exp 2)⁻¹ ∧
      0 < continuousHeavisideCausalLoss 1 1 (fun _ ↦ 1) ∧
      0 < continuousDiracCausalLoss 1 1 (fun _ ↦ 1) := by
  have hcont : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) := continuousOn_const
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have h_van := tendsto_vanillaContinuousLoss_zero one_pos one_pos hcont hnn
    fun t ht ↦ integral_pos_on_Ioc_of_pos_at_zero hcont hnn one_pos ht
  have h_exact := exactHeavisideCausalLoss_eq_zero_of_pos_at_zero one_pos hcont hnn one_pos
  have hscore : ∀ t ∈ Ioc (0 : ℝ) 1, continuousCausalScore (fun _ ↦ 1) t = 1 := fun t ht ↦ by
    rw [continuousCausalScore_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    exact one_div_mul_cancel ht.1.ne'
  have h_mod : continuousModifiedCausalLoss 1 1 (fun _ ↦ 1) = Real.exp (-1) := by
    rw [continuousModifiedCausalLoss_def, one_div_one, one_mul,
      intervalIntegral.integral_of_le zero_le_one]
    have hc : ∫ t in Ioc (0 : ℝ) 1, Real.exp (-1 * continuousCausalScore (fun _ ↦ 1) t) * 1 =
        ∫ _ in Ioc (0 : ℝ) 1, Real.exp (-1) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [hscore t ht]
    rw [hc]; simp
  have h_heav : continuousHeavisideCausalLoss 1 1 (fun _ ↦ 1) = (1 + Real.exp 2)⁻¹ := by
    rw [continuousHeavisideCausalLoss_def, one_div_one, one_mul,
      intervalIntegral.integral_of_le zero_le_one]
    have hc : ∫ t in Ioc (0 : ℝ) 1,
        (1 + Real.exp (2 * 1 * continuousCausalScore (fun _ ↦ 1) t))⁻¹ * 1 =
        ∫ _ in Ioc (0 : ℝ) 1, (1 + Real.exp 2)⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [hscore t ht]
    rw [hc]; simp
  exact ⟨h_van, h_exact, h_mod, h_mod ▸ Real.exp_pos _, h_heav, h_heav ▸ by positivity,
    continuousDiracCausalLoss_pos 1 one_pos hcont hnn ⟨0, ⟨le_rfl, zero_le_one⟩, zero_lt_one⟩⟩

end Papers.arxiv_2304_02282

end

end
