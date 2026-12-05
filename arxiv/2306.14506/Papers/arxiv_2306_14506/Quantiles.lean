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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Properties of Upper Quantile Functions (Appendix A)

Formalization of Appendix A (`\label{lem: quantiles}`, Lemma 5(a)–(e)) of Martin Herdegen and
Cosimo Munari, *An elementary proof of the dual representation of Expected Shortfall*
(`arXiv:2306.14506v1`).

## Main statements

- `Papers.«arxiv-2306.14506».upperQuantile_nonneg_of_nonneg_ae`: nonnegativity of `q^+_α(X)` when
  `X ≥ 0` `P`-a.s.
- `Papers.«arxiv-2306.14506».integral_eq_setIntegral_upperQuantile`: Fubini identity
  `E_P[X] = ∫_0^1 q^+_β(X) dβ` for `X ≥ 0` `P`-a.s. with `X ∈ L^1(P)`.
- `Papers.«arxiv-2306.14506».upperQuantile_mono_ae`: monotonicity of `q^+_α` under `P`-a.s.
  inequality (Lemma 5(b)).
- `Papers.«arxiv-2306.14506».upperQuantile_add_const`: translation equivariance
  `q^+_α(X + c) = q^+_α(X) + c` (Lemma 5(c)).
- `Papers.«arxiv-2306.14506».abs_upperQuantile_le`: pointwise bound
  `|q^+_β(X)| ≤ q^+_β(|X|) + q^+_{1 - β}(|X|)` for `β ∈ (0, 1)`.
- `Papers.«arxiv-2306.14506».integrableOn_upperQuantile`: integrability of `β ↦ q^+_β(X)` and
  `β ↦ |q^+_β(X)|` on `(0, 1)` for `X ∈ L^1(P)` (Lemma 5(a)).
- `Papers.«arxiv-2306.14506».tendsto_upperQuantile_of_tendsto_ae`: downward continuity
  `q^+_α(X_n) ↓ q^+_α(Y)` when `X_n ↓ Y` `P`-a.s. (Lemma 5(d)).
- `Papers.«arxiv-2306.14506».exists_nat_upperQuantile_min_eq`: truncation invariance
  `q^+_β(X) = q^+_β(min{X, m})` for all `β ∈ (0, α)` and `m ≥ k` (Lemma 5(e)).
- `Papers.«arxiv-2306.14506».counterexample_abs_upperQuantile_le_two_mul`: explicit counterexample
  refuting `|q^+_β(X)| ≤ 2 q^+_β(|X|)` in the proof of Lemma 5(a).

## Source correspondence

- Appendix A, Lemma 5(a)–(e) (p. 7, `\label{lem: quantiles}`).

## Formalization notes

- In the proof of Lemma 5(a) (Appendix A, p. 7), the paper states
  `|q^+_β(X)| = q^+_β(X^+) - q^+_β(-X^-) ≤ 2 q^+_β(|X|)`. While
  `|q^+_β(X)| = q^+_β(X^+) - q^+_β(-X^-)` holds, `-q^+_β(-X^-)` is bounded by
  `q^+_{1 - β}(X^-) ≤ q^+_{1 - β}(|X|)` rather than `q^+_β(|X|)` (for example, when `X` takes
  values `-10` and `-1` with probabilities `0.1` and `0.9` at `β = 0.05`,
  `|q^+_{0.05}(X)| = 10 > 2 = 2 q^+_{0.05}(|X|)`). Integrating
  `|q^+_β(X)| ≤ q^+_β(|X|) + q^+_{1 - β}(|X|)` over `β ∈ (0, 1)` still yields
  `∫_0^1 |q^+_β(X)| dβ ≤ 2 ∫_0^1 q^+_β(|X|) dβ = 2 E_P[|X|] < ∞`, so Lemma 5(a) itself holds.
-/

namespace Papers.arxiv_2306_14506

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

public section

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma bddBelow_setOf_lt_cdfRV {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {α : ℝ} (hα : 0 < α) :
    BddBelow {x : ℝ | α < cdfRV P X x} := by
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hset : {x : ℝ | α < cdfRV P X x} = {x : ℝ | α < cdf (P.map X) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, cdfRV_eq_cdf_map hX]
  rw [hset]
  exact Measure.bddBelow_setOf_lt_cdf (P.map X) hα

private lemma nonempty_setOf_lt_cdfRV {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {α : ℝ} (hα : α < 1) :
    {x : ℝ | α < cdfRV P X x}.Nonempty := by
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hset : {x : ℝ | α < cdfRV P X x} = {x : ℝ | α < cdf (P.map X) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, cdfRV_eq_cdf_map hX]
  rw [hset]
  exact Measure.nonempty_setOf_lt_cdf (P.map X) hα

end Helpers

section NonnegAndFubini

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If `0 ≤ᵐ[P] X` and `α ∈ (0, 1)`, then `0 ≤ upperQuantile P α X`. -/
theorem upperQuantile_nonneg_of_nonneg_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    0 ≤ upperQuantile P α X := by
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hbound : ∀ᵐ x ∂(P.map X), x ∈ Set.Ici (0 : ℝ) :=
    (ae_map_iff hX measurableSet_Ici).mpr hX0
  exact ordConnected_Ici.upperQuantile_mem hbound hα.1 hα.2

private lemma one_sub_cdfRV_ofReal {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    ENNReal.ofReal (1 - cdfRV P X x) = P {ω | x < X ω} := by
  have hm : MeasurableSet {ω | hX.mk X ω ≤ x} :=
    measurableSet_Iic.preimage hX.measurable_mk
  have h1 : P {ω | X ω ≤ x} = P {ω | hX.mk X ω ≤ x} := by
    apply measure_congr
    filter_upwards [hX.ae_eq_mk] with ω hω
    simp [hω]
  have h2 : P {ω | x < X ω} = P {ω | hX.mk X ω ≤ x}ᶜ := by
    apply measure_congr
    filter_upwards [hX.ae_eq_mk] with ω hω
    simp [hω, not_le]
  have hsum : P {ω | hX.mk X ω ≤ x} + P {ω | hX.mk X ω ≤ x}ᶜ = 1 := by
    rw [measure_add_measure_compl hm, measure_univ]
  rw [cdfRV_apply, Measure.real, h1, h2,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (measure_ne_top P _), ← hsum,
    ENNReal.add_sub_cancel_left (measure_ne_top P _)]

private lemma lintegral_indicator_Ici_cdfRV {P : Measure Ω}
    (X : Ω → ℝ) (x : ℝ) :
    ∫⁻ β in Set.Ioo (0 : ℝ) 1,
      (Set.Ici (cdfRV P X x)).indicator (1 : ℝ → ℝ≥0∞) β =
      ENNReal.ofReal (1 - cdfRV P X x) := by
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have h0 : 0 ≤ cdfRV P X x := cdfRV_nonneg P X x
  rcases eq_or_lt_of_le h0 with hc0 | hc0
  · have hinter : Set.Ici (cdfRV P X x) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
      rw [← hc0]
      ext β
      simp only [mem_inter_iff, mem_Ici, mem_Ioo, and_iff_right_iff_imp]
      exact fun h ↦ h.1.le
    rw [hinter]
    simp only [Pi.one_apply, setLIntegral_const, Real.volume_Ioo, ← hc0, sub_zero,
      ENNReal.ofReal_one, one_mul]
  · have hinter : Set.Ici (cdfRV P X x) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ico (cdfRV P X x) 1 := by
      ext β
      simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      exact ⟨fun ⟨h1', _, h2'⟩ ↦ ⟨h1', h2'⟩, fun ⟨h1', h2'⟩ ↦ ⟨h1', hc0.trans_le h1', h2'⟩⟩
    rw [hinter]
    simp only [Pi.one_apply, setLIntegral_const, Real.volume_Ico, one_mul]

private lemma lintegral_indicator_Ioi_upperQuantile {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    ∫⁻ x in Set.Ioi (0 : ℝ),
      (Set.Ici (cdfRV P X x)).indicator (1 : ℝ → ℝ≥0∞) β =
      ENNReal.ofReal (upperQuantile P β X) := by
  have hmeas : MeasurableSet {x : ℝ | cdfRV P X x ≤ β} :=
    measurableSet_Iic.preimage (monotone_cdfRV P X).measurable
  have hrew :
      (fun x : ℝ ↦ (Set.Ici (cdfRV P X x)).indicator (1 : ℝ → ℝ≥0∞) β) =
      {x : ℝ | cdfRV P X x ≤ β}.indicator 1 := by
    ext x
    by_cases hx : cdfRV P X x ≤ β <;> simp [indicator_apply]
  rw [hrew, lintegral_indicator hmeas, Measure.restrict_restrict hmeas]
  simp only [Pi.one_apply, setLIntegral_const, one_mul]
  have hq0 : 0 ≤ upperQuantile P β X := upperQuantile_nonneg_of_nonneg_ae hX hX0 hβ
  have hsub1 : Set.Ioo (0 : ℝ) (upperQuantile P β X) ⊆
      {x : ℝ | cdfRV P X x ≤ β} ∩ Set.Ioi 0 := by
    rintro x ⟨hx0, hxq⟩
    exact ⟨cdfRV_le_of_lt_upperQuantile hX hβ.1 hxq, hx0⟩
  have hsub2 : {x : ℝ | cdfRV P X x ≤ β} ∩ Set.Ioi 0 ⊆
      Set.Ioc (0 : ℝ) (upperQuantile P β X) := by
    rintro x ⟨hxc, hx0⟩
    refine ⟨hx0, le_of_not_gt fun hlt ↦ ?_⟩
    exact not_lt_of_ge hxc (lt_cdfRV_of_upperQuantile_lt hX hβ.2 hlt)
  refine le_antisymm ?_ ?_
  · calc volume ({x : ℝ | cdfRV P X x ≤ β} ∩ Set.Ioi 0)
        ≤ volume (Set.Ioc (0 : ℝ) (upperQuantile P β X)) := measure_mono hsub2
      _ = ENNReal.ofReal (upperQuantile P β X) := by simp [Real.volume_Ioc]
  · calc ENNReal.ofReal (upperQuantile P β X)
        = volume (Set.Ioo (0 : ℝ) (upperQuantile P β X)) := by simp [Real.volume_Ioo]
      _ ≤ volume ({x : ℝ | cdfRV P X x ≤ β} ∩ Set.Ioi 0) := measure_mono hsub1

private lemma lintegral_eq_lintegral_upperQuantile {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X) :
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂P =
      ∫⁻ β in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (upperQuantile P β X) := by
  rw [lintegral_eq_lintegral_meas_lt P hX0 hX]
  have hstep1 :
      ∫⁻ x in Set.Ioi (0 : ℝ), P {ω | x < X ω} =
        ∫⁻ x in Set.Ioi (0 : ℝ),
          ∫⁻ β in Set.Ioo (0 : ℝ) 1,
            (Set.Ici (cdfRV P X x)).indicator (1 : ℝ → ℝ≥0∞) β := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [← one_sub_cdfRV_ofReal hX x, lintegral_indicator_Ici_cdfRV]
  rw [hstep1]
  have hjoint :
      Measurable (Function.uncurry fun x β : ℝ ↦
        (Set.Ici (cdfRV P X x)).indicator (1 : ℝ → ℝ≥0∞) β) := by
    have hset : MeasurableSet {p : ℝ × ℝ | cdfRV P X p.1 ≤ p.2} :=
      measurableSet_le ((monotone_cdfRV P X).measurable.comp measurable_fst) measurable_snd
    have heq :
        (Function.uncurry fun x β : ℝ ↦
          (Set.Ici (cdfRV P X x)).indicator (1 : ℝ → ℝ≥0∞) β) =
        {p : ℝ × ℝ | cdfRV P X p.1 ≤ p.2}.indicator 1 := by
      ext ⟨x, β⟩
      by_cases h : cdfRV P X x ≤ β <;> simp [Function.uncurry, indicator_apply]
    rw [heq]
    exact measurable_const.indicator hset
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
  exact lintegral_indicator_Ioi_upperQuantile hX hX0 hβ

/-- Integrability of `β ↦ upperQuantile P β X` on `(0, 1)` when `0 ≤ᵐ[P] X` and `Integrable X P`. -/
theorem integrableOn_upperQuantile_of_nonneg_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[P] X) (hX : Integrable X P) :
    IntegrableOn (fun β ↦ upperQuantile P β X) (Set.Ioo 0 1) := by
  have hfin : ∫⁻ β in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (upperQuantile P β X) < ⊤ := by
    rw [← lintegral_eq_lintegral_upperQuantile hX.aemeasurable hX0,
      ← ofReal_integral_eq_lintegral_ofReal hX hX0]
    exact ENNReal.ofReal_lt_top
  have hae_nn : ∀ᵐ β ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 ≤ upperQuantile P β X := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun β hβ ↦ upperQuantile_nonneg_of_nonneg_ae hX.aemeasurable hX0 hβ
  have hhas : HasFiniteIntegral (fun β ↦ upperQuantile P β X) (volume.restrict (Set.Ioo 0 1)) := by
    rw [HasFiniteIntegral]
    have hcongr : (fun β ↦ (‖upperQuantile P β X‖ₑ : ℝ≥0∞)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        fun β ↦ ENNReal.ofReal (upperQuantile P β X) := by
      filter_upwards [hae_nn] with β hβ
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hβ]
    rwa [lintegral_congr_ae hcongr]
  exact ⟨(measurable_upperQuantile P X).aestronglyMeasurable, hhas⟩

/-- Fubini representation `E_P[X] = ∫_0^1 q^+_β(X) dβ` for nonnegative integrable random
variables. -/
theorem integral_eq_setIntegral_upperQuantile {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[P] X) (hX : Integrable X P) :
    ∫ ω, X ω ∂P = ∫ β in Set.Ioo 0 1, upperQuantile P β X := by
  have hnn_int : 0 ≤ ∫ ω, X ω ∂P := integral_nonneg_of_ae hX0
  have hae_nn : ∀ᵐ β ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 ≤ upperQuantile P β X := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun β hβ ↦ upperQuantile_nonneg_of_nonneg_ae hX.aemeasurable hX0 hβ
  have hnn_q : 0 ≤ ∫ β in Set.Ioo 0 1, upperQuantile P β X := integral_nonneg_of_ae hae_nn
  rw [← ENNReal.ofReal_eq_ofReal_iff hnn_int hnn_q,
    ofReal_integral_eq_lintegral_ofReal hX hX0,
    ofReal_integral_eq_lintegral_ofReal
      (integrableOn_upperQuantile_of_nonneg_ae hX0 hX) hae_nn,
    lintegral_eq_lintegral_upperQuantile hX.aemeasurable hX0]

end NonnegAndFubini

section MonotonicityAndShift

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Lemma 5(b)**: monotonicity of the upper quantile under `P`-almost-everywhere inequality. -/
theorem upperQuantile_mono_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hYX : Y ≤ᵐ[P] X)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    upperQuantile P α Y ≤ upperQuantile P α X := by
  rw [upperQuantile_eq_sInf hY α, upperQuantile_eq_sInf hX α]
  refine csInf_le_csInf (bddBelow_setOf_lt_cdfRV hY hα.1)
    (nonempty_setOf_lt_cdfRV hX hα.2) fun x hx ↦ ?_
  have hcdf : cdfRV P X x ≤ cdfRV P Y x := by
    simp only [cdfRV_apply, Measure.real]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hYX] with ω hω (hxω : X ω ≤ x)
    exact le_trans hω hxω
  exact lt_of_lt_of_le hx hcdf

/-- **Lemma 5(c)**: translation equivariance `q^+_α(X + c) = q^+_α(X) + c`. -/
theorem upperQuantile_add_const {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (c : ℝ) :
    upperQuantile P α (fun ω ↦ X ω + c) = upperQuantile P α X + c := by
  have hXc : AEMeasurable (fun ω ↦ X ω + c) P := hX.add_const c
  rw [upperQuantile_eq_sInf hXc α, upperQuantile_eq_sInf hX α]
  have hcdf : ∀ x : ℝ, cdfRV P (fun ω ↦ X ω + c) x = cdfRV P X (x - c) := by
    intro x
    simp only [cdfRV_apply]
    congr 1
    ext ω
    simp [le_sub_iff_add_le]
  have hset : {x : ℝ | α < cdfRV P (fun ω ↦ X ω + c) x} =
      (OrderIso.addRight c) '' {y : ℝ | α < cdfRV P X y} := by
    ext x
    simp only [Set.mem_ofPred_eq, hcdf, mem_image, OrderIso.addRight_apply]
    refine ⟨fun hx ↦ ⟨x - c, hx, sub_add_cancel x c⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa using hy
  rw [hset, ← OrderIso.map_csInf' (OrderIso.addRight c)
    (nonempty_setOf_lt_cdfRV hX hα.2) (bddBelow_setOf_lt_cdfRV hX hα.1)]
  rfl

end MonotonicityAndShift

section Integrability

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma upperQuantile_zero_rv {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    upperQuantile P β (fun _ : Ω ↦ (0 : ℝ)) = 0 := by
  rw [upperQuantile_eq_sInf aemeasurable_const β]
  have hset : {x : ℝ | β < cdfRV P (fun _ : Ω ↦ (0 : ℝ)) x} = Set.Ici 0 := by
    ext x
    simp only [Set.mem_ofPred_eq, cdfRV_apply, mem_Ici]
    by_cases hx : 0 ≤ x
    · simp [hx, hβ.2]
    · simp [hx, not_lt.mpr hβ.1.le]
  rw [hset, csInf_Ici]

private lemma upperQuantile_eq_posPart_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (hq : 0 ≤ upperQuantile P β X) :
    upperQuantile P β X = upperQuantile P β (fun ω ↦ max (X ω) 0) := by
  have hpos_meas : AEMeasurable (fun ω ↦ max (X ω) 0) P := hX.sup aemeasurable_const
  refine le_antisymm
    (upperQuantile_mono_ae hpos_meas hX (ae_of_all _ fun ω ↦ le_max_left _ _) hβ) ?_
  rw [upperQuantile_eq_sInf hpos_meas β, upperQuantile_eq_sInf hX β]
  refine le_csInf (nonempty_setOf_lt_cdfRV hX hβ.2) fun x hx ↦ ?_
  have hx0 : 0 ≤ x :=
    hq.trans ((upperQuantile_eq_sInf hX β).symm ▸ upperQuantile_le_of_lt_cdfRV hX hβ.1 hx)
  refine csInf_le (bddBelow_setOf_lt_cdfRV hpos_meas hβ.1) ?_
  have heq : cdfRV P (fun ω ↦ max (X ω) 0) x = cdfRV P X x := by
    simp only [cdfRV_apply]
    congr 1
    ext ω
    simp [hx0]
  rwa [Set.mem_ofPred_eq, heq]

private lemma upperQuantile_eq_negPart_of_neg {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (hq : upperQuantile P β X < 0) :
    upperQuantile P β X = upperQuantile P β (fun ω ↦ -max (-X ω) 0) := by
  have hneg_meas : AEMeasurable (fun ω ↦ -max (-X ω) 0) P :=
    (hX.neg.sup aemeasurable_const).neg
  refine le_antisymm ?_
    (upperQuantile_mono_ae hX hneg_meas
      (ae_of_all _ fun ω ↦ by simp [neg_le]) hβ)
  refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
  by_cases hx0 : 0 ≤ x
  · exact hq.le.trans hx0
  · push Not at hx0
    have hcdf_neg : β < cdfRV P (fun ω ↦ -max (-X ω) 0) x :=
      lt_cdfRV_of_upperQuantile_lt hneg_meas hβ.2 hx
    have heq : cdfRV P (fun ω ↦ -max (-X ω) 0) x = cdfRV P X x := by
      simp only [cdfRV_apply]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, neg_le, le_max_iff, neg_le_neg_iff]
      exact ⟨fun h ↦ h.resolve_right (not_le.mpr (neg_pos.mpr hx0)), fun h ↦ Or.inl h⟩
    rw [heq] at hcdf_neg
    exact upperQuantile_le_of_lt_cdfRV hX hβ.1 hcdf_neg

/-- Decomposition `|q^+_β(X)| = q^+_β(X^+) - q^+_β(-X^-)` for `β ∈ (0, 1)`. -/
theorem abs_upperQuantile_eq_pos_sub_neg {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    |upperQuantile P β X| =
      upperQuantile P β (fun ω ↦ max (X ω) 0) -
        upperQuantile P β (fun ω ↦ -max (-X ω) 0) := by
  have hpos_meas : AEMeasurable (fun ω ↦ max (X ω) 0) P := hX.sup aemeasurable_const
  have hneg_meas : AEMeasurable (fun ω ↦ -max (-X ω) 0) P :=
    (hX.neg.sup aemeasurable_const).neg
  set q := upperQuantile P β X
  set qp := upperQuantile P β (fun ω ↦ max (X ω) 0)
  set qn := upperQuantile P β (fun ω ↦ -max (-X ω) 0)
  have hpos_nn : 0 ≤ qp :=
    upperQuantile_nonneg_of_nonneg_ae hpos_meas (ae_of_all _ fun _ ↦ le_max_right _ _) hβ
  have hneg_np : qn ≤ 0 := by
    calc qn ≤ upperQuantile P β (fun _ : Ω ↦ (0 : ℝ)) :=
          upperQuantile_mono_ae aemeasurable_const hneg_meas
            (ae_of_all _ fun ω ↦ by simp) hβ
      _ = 0 := upperQuantile_zero_rv hβ
  rcases le_or_gt 0 q with hq | hq
  · have hq_eq : q = qp := upperQuantile_eq_posPart_of_nonneg hX hβ hq
    have hqn_nn : 0 ≤ qn := by
      change 0 ≤ upperQuantile P β (fun ω ↦ -max (-X ω) 0)
      rw [upperQuantile_eq_sInf hneg_meas β]
      refine le_csInf (nonempty_setOf_lt_cdfRV hneg_meas hβ.2) fun x hx ↦ ?_
      by_contra hx0
      push Not at hx0
      have heq : cdfRV P (fun ω ↦ -max (-X ω) 0) x = cdfRV P X x := by
        simp only [cdfRV_apply]
        congr 1
        ext ω
        simp only [Set.mem_ofPred_eq, neg_le, le_max_iff, neg_le_neg_iff]
        exact ⟨fun h ↦ h.resolve_right (not_le.mpr (neg_pos.mpr hx0)), fun h ↦ Or.inl h⟩
      rw [Set.mem_ofPred_eq, heq] at hx
      have hqx : q ≤ x := upperQuantile_le_of_lt_cdfRV hX hβ.1 hx
      linarith
    have hqn_zero : qn = 0 := le_antisymm hneg_np hqn_nn
    rw [abs_of_nonneg hq, hq_eq, hqn_zero, sub_zero]
  · have hq_eq : q = qn := upperQuantile_eq_negPart_of_neg hX hβ hq
    have hqp_np : qp ≤ 0 := by
      have hlt0 : β < cdfRV P X 0 := lt_cdfRV_of_upperQuantile_lt hX hβ.2 hq
      have heq0 : cdfRV P (fun ω ↦ max (X ω) 0) 0 = cdfRV P X 0 := by
        simp only [cdfRV_apply]
        congr 1
        ext ω
        simp
      exact upperQuantile_le_of_lt_cdfRV hpos_meas hβ.1 (heq0.symm ▸ hlt0)
    have hqp_zero : qp = 0 := le_antisymm hqp_np hpos_nn
    rw [abs_of_neg hq, hq_eq, hqp_zero, zero_sub]

/-- Reflection inequality `-q^+_β(-Y) ≤ q^+_{1 - β}(Y)` for `β ∈ (0, 1)`. -/
theorem neg_upperQuantile_neg_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    -upperQuantile P β (fun ω ↦ -Y ω) ≤ upperQuantile P (1 - β) Y := by
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
  have hneg_lt : upperQuantile P β (fun ω ↦ -Y ω) < -x := lt_neg.mp hx
  have hcdf_neg : β < cdfRV P (fun ω ↦ -Y ω) (-x) :=
    lt_cdfRV_of_upperQuantile_lt hY.neg hβ.2 hneg_lt
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  have hcdf_y : 1 - β < cdfRV P Y y := lt_cdfRV_of_upperQuantile_lt hY h1β.2 hy
  by_contra hxy
  push Not at hxy
  have hdisj : Disjoint {ω | hY.mk Y ω ≤ y} {ω | -hY.mk Y ω ≤ -x} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq, neg_le_neg_iff] at h1 h2
    linarith
  have hm_neg : MeasurableSet {ω | -hY.mk Y ω ≤ -x} :=
    measurableSet_Iic.preimage hY.measurable_mk.neg
  have hneg_ae : (fun ω ↦ -Y ω) =ᵐ[P] fun ω ↦ -hY.mk Y ω := by
    filter_upwards [hY.ae_eq_mk] with ω hω
    simp [hω]
  have hsum : cdfRV P Y y + cdfRV P (fun ω ↦ -Y ω) (-x) ≤ 1 := by
    rw [cdfRV_congr_ae hY.ae_eq_mk y, cdfRV_congr_ae hneg_ae (-x),
      cdfRV_apply, cdfRV_apply, ← measureReal_union hdisj hm_neg]
    exact measureReal_le_one
  linarith

/-- Pointwise bound `|q^+_β(X)| ≤ q^+_β(|X|) + q^+_{1 - β}(|X|)` for `β ∈ (0, 1)`. -/
theorem abs_upperQuantile_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    |upperQuantile P β X| ≤
      upperQuantile P β (fun ω ↦ |X ω|) + upperQuantile P (1 - β) (fun ω ↦ |X ω|) := by
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have habs_meas : AEMeasurable (fun ω ↦ |X ω|) P := hX.norm
  have hpos_meas : AEMeasurable (fun ω ↦ max (X ω) 0) P := hX.sup aemeasurable_const
  have hneg_meas : AEMeasurable (fun ω ↦ max (-X ω) 0) P := hX.neg.sup aemeasurable_const
  rw [abs_upperQuantile_eq_pos_sub_neg hX hβ, sub_eq_add_neg]
  refine add_le_add ?_ ?_
  · exact upperQuantile_mono_ae habs_meas hpos_meas
      (ae_of_all _ fun ω ↦ max_le (le_abs_self _) (abs_nonneg _)) hβ
  · calc -upperQuantile P β (fun ω ↦ -max (-X ω) 0)
        ≤ upperQuantile P (1 - β) (fun ω ↦ max (-X ω) 0) :=
          neg_upperQuantile_neg_le hneg_meas hβ
      _ ≤ upperQuantile P (1 - β) (fun ω ↦ |X ω|) :=
          upperQuantile_mono_ae habs_meas hneg_meas
            (ae_of_all _ fun ω ↦ max_le (neg_le_abs _) (abs_nonneg _)) h1β

/-- **Lemma 5(a) (absolute value)**: `β ↦ |q^+_β(X)|` is integrable on `(0, 1)` for
`X ∈ L^1(P)`. -/
theorem integrableOn_abs_upperQuantile {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) :
    IntegrableOn (fun β ↦ |upperQuantile P β X|) (Set.Ioo 0 1) := by
  have habs_int : Integrable (fun ω ↦ |X ω|) P := hX.norm
  have hq_int : IntegrableOn (fun β ↦ upperQuantile P β (fun ω ↦ |X ω|)) (Set.Ioo 0 1) :=
    integrableOn_upperQuantile_of_nonneg_ae (ae_of_all _ fun ω ↦ abs_nonneg _) habs_int
  have hq_ii : IntervalIntegrable (fun β ↦ upperQuantile P β (fun ω ↦ |X ω|)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hq_int
  have hq_sub_ii :
      IntervalIntegrable (fun β ↦ upperQuantile P (1 - β) (fun ω ↦ |X ω|)) volume 0 1 := by
    simpa using (hq_ii.comp_sub_left 1).symm
  have hq_sub_int :
      IntegrableOn (fun β ↦ upperQuantile P (1 - β) (fun ω ↦ |X ω|)) (Set.Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hq_sub_ii
  refine (hq_int.add hq_sub_int).mono'
    (measurable_upperQuantile P X).norm.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine ae_of_all _ fun β hβ ↦ ?_
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_upperQuantile_le hX.aemeasurable hβ

/-- **Lemma 5(a)**: `β ↦ q^+_β(X)` is integrable on `(0, 1)` for `X ∈ L^1(P)`. -/
theorem integrableOn_upperQuantile {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) :
    IntegrableOn (fun β ↦ upperQuantile P β X) (Set.Ioo 0 1) := by
  refine (integrableOn_abs_upperQuantile hX).mono'
    (measurable_upperQuantile P X).aestronglyMeasurable ?_
  exact ae_of_all _ fun β ↦ le_rfl

end Integrability

section ConvergenceAndTruncation

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measureReal_eq_zero_of_continuousAt_cdfRV {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) {x : ℝ} (hc : ContinuousAt (cdfRV P Y) x) :
    P.real {ω | Y ω = x} = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  have hsub : Tendsto (fun ε : ℝ ↦ x - ε) (𝓝[>] 0) (𝓝 x) := by
    have h0 : Tendsto (fun ε : ℝ ↦ x - ε) (𝓝 0) (𝓝 (x - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ ↦ cdfRV P Y x - cdfRV P Y (x - ε)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ cdfRV P Y x - cdfRV P Y (x - ε))
        (𝓝[>] 0) (𝓝 (cdfRV P Y x - cdfRV P Y x)) :=
      tendsto_const_nhds.sub (hc.tendsto.comp hsub)
    rwa [sub_self] at h1
  have hcongr_eq : P.real {ω | Y ω = x} = P.real {ω | hY.mk Y ω = x} := by
    apply measureReal_congr
    filter_upwards [hY.ae_eq_mk] with ω hω
    simp [hω]
  rw [hcongr_eq]
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hsub_set : {ω | hY.mk Y ω = x} ⊆ {ω | hY.mk Y ω ≤ x} \ {ω | hY.mk Y ω ≤ x - ε} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le]
    exact ⟨hω.le, by linarith⟩
  have hmono : {ω | hY.mk Y ω ≤ x - ε} ⊆ {ω | hY.mk Y ω ≤ x} :=
    fun ω (h : hY.mk Y ω ≤ x - ε) ↦ show hY.mk Y ω ≤ x by linarith
  have hm_le : MeasurableSet {ω | hY.mk Y ω ≤ x - ε} :=
    measurableSet_Iic.preimage hY.measurable_mk
  calc P.real {ω | hY.mk Y ω = x}
      ≤ P.real ({ω | hY.mk Y ω ≤ x} \ {ω | hY.mk Y ω ≤ x - ε}) := measureReal_mono hsub_set
    _ = cdfRV P Y x - cdfRV P Y (x - ε) := by
        rw [measureReal_sdiff hmono hm_le, cdfRV_congr_ae hY.ae_eq_mk x,
          cdfRV_congr_ae hY.ae_eq_mk (x - ε), cdfRV_apply, cdfRV_apply]

private lemma cdfRV_eq_integral_indicator_mk {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (x : ℝ) :
    cdfRV P Z x = ∫ ω, ({ω | hZ.mk Z ω ≤ x}).indicator (1 : Ω → ℝ) ω ∂P := by
  have hmeas : MeasurableSet {ω | hZ.mk Z ω ≤ x} :=
    measurableSet_Iic.preimage hZ.measurable_mk
  rw [integral_indicator_one hmeas, cdfRV_congr_ae hZ.ae_eq_mk, cdfRV_apply]

private lemma tendsto_cdfRV_of_tendsto_ae_of_continuousAt {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P) (hY : AEMeasurable Y P)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (nhds (Y ω)))
    {x : ℝ} (hc : ContinuousAt (cdfRV P Y) x) :
    Tendsto (fun n ↦ cdfRV P (X n) x) atTop (nhds (cdfRV P Y x)) := by
  let f : ℕ → Ω → ℝ := fun n ↦ ({ω | (hX n).mk (X n) ω ≤ x}).indicator (1 : Ω → ℝ)
  let g : Ω → ℝ := ({ω | hY.mk Y ω ≤ x}).indicator (1 : Ω → ℝ)
  simp_rw [cdfRV_eq_integral_indicator_mk (hX _), cdfRV_eq_integral_indicator_mk hY]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (aestronglyMeasurable_const.indicator
      (measurableSet_Iic.preimage (hX n).measurable_mk)))
    (integrable_const (1 : ℝ))
    (fun n ↦ ae_of_all _ fun ω ↦ by
      by_cases h : (hX n).mk (X n) ω ≤ x <;> simp [h]) ?_
  have hne_x : ∀ᵐ ω ∂P, Y ω ≠ x := by
    rw [ae_iff]
    have h0 : P.real {ω | Y ω = x} = 0 := measureReal_eq_zero_of_continuousAt_cdfRV hY hc
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    simpa [not_ne_iff] using h0.resolve_right (measure_ne_top P _)
  have hall_mk : ∀ᵐ ω ∂P, ∀ n, X n ω = (hX n).mk (X n) ω :=
    ae_all_iff.mpr fun n ↦ (hX n).ae_eq_mk
  filter_upwards [htend, hne_x, hY.ae_eq_mk, hall_mk] with ω hω hne hYmk hXmk
  change Tendsto (fun n ↦ f n ω) atTop (nhds (g ω))
  have hYmk_ne : hY.mk Y ω ≠ x := hYmk ▸ hne
  rcases lt_or_gt_of_ne hYmk_ne with hlt | hgt
  · have hlt' : Y ω < x := hYmk.symm ▸ hlt
    have hg1 : g ω = 1 := by
      dsimp only [g]
      exact Set.indicator_of_mem (s := {ω | hY.mk Y ω ≤ x}) (Set.mem_ofPred_eq.mpr hlt.le) 1
    rw [hg1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (eventually_lt_nhds hlt')] with n hn
    have hn' : (hX n).mk (X n) ω ≤ x := (hXmk n) ▸ hn.le
    dsimp only [f]
    exact (Set.indicator_of_mem (s := {ω | (hX n).mk (X n) ω ≤ x})
      (Set.mem_ofPred_eq.mpr hn') 1).symm
  · have hgt' : x < Y ω := hYmk.symm ▸ hgt
    have hg0 : g ω = 0 := by
      dsimp only [g]
      exact Set.indicator_of_notMem (s := {ω | hY.mk Y ω ≤ x}) (not_le.mpr hgt) 1
    rw [hg0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (eventually_gt_nhds hgt')] with n hn
    have hn' : ¬(hX n).mk (X n) ω ≤ x := not_le.mpr ((hXmk n) ▸ hn)
    dsimp only [f]
    exact (Set.indicator_of_notMem (s := {ω | (hX n).mk (X n) ω ≤ x}) hn' 1).symm

/-- **Lemma 5(d) (monotonicity)**: `n ↦ q^+_α(X_n)` is antitone when `X_{n+1} ≤ X_n`. -/
theorem antitone_upperQuantile_of_antitone {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P)
    (hanti : ∀ n, X (n + 1) ≤ X n)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Antitone (fun n ↦ upperQuantile P α (X n)) := by
  have hX_anti : Antitone X := antitone_nat_of_succ_le hanti
  exact fun m n hmn ↦ upperQuantile_mono_ae (hX m) (hX n) (ae_of_all _ fun ω ↦ hX_anti hmn ω) hα

/-- **Lemma 5(d)**: downward continuity `q^+_α(X_n) ↓ q^+_α(Y)` when `X_{n+1} ≤ X_n` and
`X_n → Y` `P`-almost surely. -/
theorem tendsto_upperQuantile_of_tendsto_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P) (hY : AEMeasurable Y P)
    (hanti : ∀ n, X (n + 1) ≤ X n)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (nhds (Y ω)))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ upperQuantile P α (X n)) atTop (nhds (upperQuantile P α Y)) := by
  have hX_anti : Antitone X := antitone_nat_of_succ_le hanti
  have hq_anti : Antitone (fun n ↦ upperQuantile P α (X n)) :=
    antitone_upperQuantile_of_antitone hX hanti hα
  have hY_le : ∀ n, Y ≤ᵐ[P] X n := by
    intro n
    filter_upwards [htend] with ω hω
    exact le_of_tendsto' (hω.comp (tendsto_add_atTop_nat n)) fun k ↦
      hX_anti (Nat.le_add_left n k) ω
  have hq_lower : ∀ n, upperQuantile P α Y ≤ upperQuantile P α (X n) := fun n ↦
    upperQuantile_mono_ae (hX n) hY (hY_le n) hα
  have hbdd : BddBelow (Set.range fun n ↦ upperQuantile P α (X n)) :=
    ⟨upperQuantile P α Y, by rintro _ ⟨n, rfl⟩; exact hq_lower n⟩
  have hlim := tendsto_atTop_ciInf hq_anti hbdd
  have hinf_eq : (⨅ n, upperQuantile P α (X n)) = upperQuantile P α Y := by
    refine le_antisymm ?_ (le_ciInf hq_lower)
    by_contra hlt
    push Not at hlt
    have hcount : {z : ℝ | ¬ContinuousAt (cdfRV P Y) z}.Countable :=
      (monotone_cdfRV P Y).countable_not_continuousAt
    have hvol_pos : 0 < volume (Set.Ioo (upperQuantile P α Y) (⨅ n, upperQuantile P α (X n))) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    have hnonempty :
        (Set.Ioo (upperQuantile P α Y) (⨅ n, upperQuantile P α (X n)) \
          {z : ℝ | ¬ContinuousAt (cdfRV P Y) z}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have hvol_zero : volume (Set.Ioo (upperQuantile P α Y) (⨅ n, upperQuantile P α (X n))) = 0 :=
        measure_mono_null hemp (hcount.measure_zero volume)
      exact hvol_pos.ne' hvol_zero
    obtain ⟨x, ⟨hx1, hx2⟩, hxc⟩ := hnonempty
    simp only [Set.mem_ofPred_eq, not_not] at hxc
    have hα_lt : α < cdfRV P Y x := lt_cdfRV_of_upperQuantile_lt hY hα.2 hx1
    have hle_α : ∀ n, cdfRV P (X n) x ≤ α := fun n ↦
      cdfRV_le_of_lt_upperQuantile (hX n) hα.1 (hx2.trans_le (ciInf_le hbdd n))
    have hc_tend := tendsto_cdfRV_of_tendsto_ae_of_continuousAt hX hY htend hxc
    exact not_lt_of_ge (le_of_tendsto' hc_tend hle_α) hα_lt
  rwa [hinf_eq] at hlim

/-- **Lemma 5(e)**: for `α ∈ (0, 1)`, there exists `k : ℕ` such that
`q^+_β(X) = q^+_β(min{X, m})` for all `β ∈ (0, α)` and `m ≥ k`. -/
theorem exists_nat_upperQuantile_min_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∃ k : ℕ, ∀ β ∈ Set.Ioo 0 α, ∀ m : ℝ, (k : ℝ) ≤ m →
      upperQuantile P β X = upperQuantile P β (fun ω ↦ min (X ω) m) := by
  let γ : ℝ := (α + 1) / 2
  have hγ : γ ∈ Set.Ioo 0 1 := by
    dsimp [γ]
    exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hαγ : α < γ := by
    dsimp [γ]
    linarith [hα.2]
  obtain ⟨k, hk⟩ := exists_nat_gt (upperQuantile P γ X)
  refine ⟨k, fun β hβ m hm ↦ ?_⟩
  have hβ1 : β ∈ Set.Ioo 0 1 := ⟨hβ.1, hβ.2.trans hα.2⟩
  have hmin_meas : AEMeasurable (fun ω ↦ min (X ω) m) P := hX.inf aemeasurable_const
  have hq_lt_m : upperQuantile P β X < m :=
    (monotoneOn_upperQuantile P X hβ1 hγ (hβ.2.trans hαγ).le).trans_lt (hk.trans_le hm)
  refine le_antisymm ?_
    (upperQuantile_mono_ae hX hmin_meas (ae_of_all _ fun ω ↦ min_le_left _ _) hβ1)
  rw [upperQuantile_eq_sInf hmin_meas β]
  refine le_csInf (nonempty_setOf_lt_cdfRV hmin_meas hβ1.2) fun x hx ↦ ?_
  rcases le_or_gt m x with hmx | hxm
  · exact hq_lt_m.le.trans hmx
  · have hcdf_eq : cdfRV P X x = cdfRV P (fun ω ↦ min (X ω) m) x := by
      simp only [cdfRV_apply]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, min_le_iff]
      exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right (not_le.mpr hxm)⟩
    rw [Set.mem_ofPred_eq, ← hcdf_eq] at hx
    exact upperQuantile_le_of_lt_cdfRV hX hβ1.1 hx

end ConvergenceAndTruncation

section ErratumCounterexample

/-- Counterexample to the intermediate step `|q^+_β(X)| ≤ 2 q^+_β(|X|)` in the proof of
Lemma 5(a): for `P = (1 / 10) δ_{-10} + (9 / 10) δ_{-1}` on `ℝ`, `X = id`, and `β = 5 / 100`,
`X ∈ L¹(P)` and `2 * q^+_β(|X|) < |q^+_β(X)|`. -/
theorem counterexample_abs_upperQuantile_le_two_mul :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℝ → ℝ) (β : ℝ),
      Measurable X ∧ Integrable X P ∧ β ∈ Set.Ioo 0 1 ∧
      2 * upperQuantile P β (fun ω ↦ |X ω|) < |upperQuantile P β X| := by
  let P : Measure ℝ :=
    ENNReal.ofReal (1 / 10) • Measure.dirac (-10) +
      ENNReal.ofReal (9 / 10) • Measure.dirac (-1)
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hX_int : Integrable (id : ℝ → ℝ) P := by
    have h1 : Integrable (id : ℝ → ℝ) (Measure.dirac (-10)) := integrable_dirac (by norm_num)
    have h2 : Integrable (id : ℝ → ℝ) (Measure.dirac (-1)) := integrable_dirac (by norm_num)
    exact (h1.smul_measure (by simp)).add_measure (h2.smul_measure (by simp))
  refine ⟨P, hP, id, 5 / 100, measurable_id, hX_int, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hcdf_neg10 : 5 / 100 < cdfRV P id (-10) := by
    simp [cdfRV_apply, Measure.real, P, add_apply, smul_apply]
    norm_num
  have hq_id_le : upperQuantile P (5 / 100) id ≤ -10 :=
    upperQuantile_le_of_lt_cdfRV measurable_id.aemeasurable (by norm_num) hcdf_neg10
  have hq_abs_le : upperQuantile P (5 / 100) (fun ω ↦ |id ω|) ≤ 1 := by
    have hcdf_abs1 : 5 / 100 < cdfRV P (fun ω ↦ |id ω|) 1 := by
      simp [cdfRV_apply, Measure.real, P, add_apply, smul_apply]
      norm_num
    exact upperQuantile_le_of_lt_cdfRV measurable_id.norm.aemeasurable (by norm_num) hcdf_abs1
  have habs_id : 10 ≤ |upperQuantile P (5 / 100) id| := by
    rw [abs_of_nonpos (hq_id_le.trans (by norm_num))]
    linarith
  linarith

end ErratumCounterexample

end

end Papers.arxiv_2306_14506
