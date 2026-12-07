module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonhun Lee, Myeongho Jeon, Myungjoo Kang,
   Kyunghyun Park, "Feature-aligned N-BEATS with Sinkhorn divergence", arXiv:2305.15196 (v3),
   https://arxiv.org/abs/2305.15196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.MeasureTheory.OptimalTransport.IntegralProbabilityMetric.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Papers.arxiv_2305_15196.Defs

/-!
# Forecasting Evaluation Metrics and Distribution Discrepancy Measures

This module formalizes the forecasting evaluation metrics (`sMAPE` and `MASE`) and the
distribution discrepancy baselines (Kullback–Leibler divergence and Maximum Mean Discrepancy) from
Joonhun Lee, Myeongho Jeon, Myungjoo Kang, and Kyunghyun Park, *Feature-aligned N-BEATS with
Sinkhorn divergence* (`arXiv:2305.15196v3`), Section 4, Appendix D, and Appendix E.

## Main declarations

* `smapeMetric`, `smapeLoss`: symmetric mean absolute percentage error (`sMAPE`) on `Fin H → ℝ`
  and `EuclideanSpace ℝ (Fin β)`, with symmetry, nonnegativity, positivity for distinct vectors
  (`smapeMetric_pos_of_ne`, `smapeLoss_pos_of_ne`), and upper bound `≤ 2`.
* `maseMetric`: mean absolute scaled error (`MASE`) on `Fin H → ℝ` (`2 ≤ H`), with nonnegativity
  and positivity for non-constant targets and distinct predictions.
* `klDiscrepancy`: real-valued Kullback–Leibler divergence `(InformationTheory.klDiv μ ν).toReal`,
  with self-vanishing, nonnegativity, zero-iff-equality characterization, and log-likelihood ratio
  integral formula.
* `mmdDiscrepancy`: supremum-of-integral-differences MMD discrepancy over a function class
  `Fclass`, bridged to `MeasureTheory.ipmDist` for symmetric finite-IPM classes and to `RKHS.mmd`
  for the RKHS unit ball `MeasureTheory.rkhsUnitBall`.
* `exists_nontrivial_evaluation_metrics_witness`, `exists_nontrivial_rkhs_mmd_witness`: explicit
  non-degenerate witnesses inhabiting positive `sMAPE`, `MASE`, and `KL` discrepancy simultaneously,
  and a positive `RKHS.mmd` matching `mmdDiscrepancy` on `MeasureTheory.rkhsUnitBall`.

## Source correspondence

From `iclr2024_final.tex` (`arXiv:2305.15196v3`):
* Section 4 (line 347) and Appendix D (lines 654–659): `smapeMetric`, `smapeLoss`, `maseMetric`.
* Appendix E (lines 719–732): `klDiscrepancy`,
  `mmdDiscrepancy`, `mmdDiscrepancy_eq_ipmDist_of_symmetric`, `mmdDiscrepancy_rkhsUnitBall_eq_mmd`.

## Formalization notes

* `maseMetric` uses real division, which totalizes to `0` on constant series;
  `maseMetric_pos_of_nonconst` requires a strictly non-constant series.
* `klDiscrepancy μ ν := (InformationTheory.klDiv μ ν).toReal` maps infinite KL divergence `⊤` to
  `0 : ℝ`; `klDiscrepancy_eq_zero_iff` guards with `InformationTheory.klDiv μ ν ≠ ∞`, while
  `klDiscrepancy_eq_integral_llr` matches Mathlib's `InformationTheory.toReal_klDiv_of_measure_eq`.
* `mmdDiscrepancy` takes `Real.sSup` of Bochner integral differences; downstream bridges
  `mmdDiscrepancy_eq_ipmDist_of_symmetric` and `mmdDiscrepancy_rkhsUnitBall_eq_mmd` guard with
  `MeasureTheory.ipmEDist Fclass μ ν ≠ ⊤` and `Integrable (RKHS.featureMap H)`.
-/

public section

namespace Papers.arxiv_2305_15196

open MeasureTheory BigOperators
open scoped ENNReal

/-! ### Forecasting evaluation metrics (`sMAPE` and `MASE`) -/

/-- Symmetric mean absolute percentage error (`sMAPE`) on `H`-step real vectors `y, yhat`:
`(2 / H) ∑_{i=1}^H |y_i - yhat_i| / (|y_i| + |yhat_i|)`. -/
@[nolint defsWithUnderscore]
noncomputable def smapeMetric {H : ℕ} (y yhat : Fin H → ℝ) : ℝ :=
  (2 / (H : ℝ)) * ∑ i : Fin H, |y i - yhat i| / (|y i| + |yhat i|)

theorem smapeMetric_def {H : ℕ} (y yhat : Fin H → ℝ) :
    smapeMetric y yhat = (2 / (H : ℝ)) * ∑ i : Fin H, |y i - yhat i| / (|y i| + |yhat i|) := by
  rfl

@[simp] theorem smapeMetric_self {H : ℕ} (y : Fin H → ℝ) : smapeMetric y y = 0 := by
  simp [smapeMetric_def]

theorem smapeMetric_symm {H : ℕ} (y yhat : Fin H → ℝ) :
    smapeMetric y yhat = smapeMetric yhat y := by
  simp only [smapeMetric_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_sub_comm, add_comm (|y i|)]

theorem smapeMetric_nonneg {H : ℕ} (y yhat : Fin H → ℝ) : 0 ≤ smapeMetric y yhat := by
  rw [smapeMetric_def]
  refine mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg H)) ?_
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact div_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem smapeMetric_le_two {H : ℕ} (y yhat : Fin H → ℝ) : smapeMetric y yhat ≤ 2 := by
  rw [smapeMetric_def]
  by_cases hH : H = 0
  · subst hH; simp
  · have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH)
    have hsum : ∑ i : Fin H, |y i - yhat i| / (|y i| + |yhat i|) ≤ (H : ℝ) := by
      calc
        ∑ i : Fin H, |y i - yhat i| / (|y i| + |yhat i|)
            ≤ ∑ _i : Fin H, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact div_le_one_of_le₀ (abs_sub _ _)
                (add_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (H : ℝ) := by simp
    calc
      (2 / (H : ℝ)) * ∑ i : Fin H, |y i - yhat i| / (|y i| + |yhat i|)
          ≤ (2 / (H : ℝ)) * (H : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_two hH_pos.le)
      _ = 2 := div_mul_cancel₀ 2 hH_pos.ne'

theorem smapeMetric_pos_of_ne {H : ℕ} {y yhat : Fin H → ℝ} (hne : y ≠ yhat) :
    0 < smapeMetric y yhat := by
  rw [smapeMetric_def]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hnum_pos : 0 < |y i - yhat i| := abs_pos.mpr (sub_ne_zero.mpr hi)
  have hden_ne : |y i| + |yhat i| ≠ 0 := by
    intro h0
    rcases (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp h0 with ⟨hy0, hyhat0⟩
    exact hi ((abs_eq_zero.mp hy0).trans (abs_eq_zero.mp hyhat0).symm)
  have hden_pos : 0 < |y i| + |yhat i| :=
    lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) hden_ne.symm
  refine mul_pos (div_pos zero_lt_two hH_pos) ?_
  refine Finset.sum_pos'
    (fun j _ ↦ div_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    ⟨i, Finset.mem_univ i, div_pos hnum_pos hden_pos⟩

/-- Training and evaluation `sMAPE` loss on `EuclideanSpace ℝ (Fin β)`, taking `(yhat, y)` in
the loss convention `l(𝔉(x), y)` of `forecastingRisk`. -/
@[nolint defsWithUnderscore]
noncomputable def smapeLoss {β : ℕ} (yhat y : EuclideanSpace ℝ (Fin β)) : ℝ :=
  smapeMetric y.ofLp yhat.ofLp

theorem smapeLoss_def {β : ℕ} (yhat y : EuclideanSpace ℝ (Fin β)) :
    smapeLoss yhat y = smapeMetric y.ofLp yhat.ofLp := by rfl

@[simp] theorem smapeLoss_self {β : ℕ} (y : EuclideanSpace ℝ (Fin β)) : smapeLoss y y = 0 :=
  smapeMetric_self y.ofLp

theorem smapeLoss_nonneg {β : ℕ} (yhat y : EuclideanSpace ℝ (Fin β)) : 0 ≤ smapeLoss yhat y :=
  smapeMetric_nonneg y.ofLp yhat.ofLp

theorem smapeLoss_le_two {β : ℕ} (yhat y : EuclideanSpace ℝ (Fin β)) : smapeLoss yhat y ≤ 2 :=
  smapeMetric_le_two y.ofLp yhat.ofLp

theorem smapeLoss_pos_of_ne {β : ℕ} {yhat y : EuclideanSpace ℝ (Fin β)} (hne : yhat ≠ y) :
    0 < smapeLoss yhat y := by
  rw [smapeLoss_def]
  exact smapeMetric_pos_of_ne fun h ↦ hne (WithLp.ofLp_injective _ h.symm)

/-- Mean absolute scaled error (`MASE`) on `H`-step real vectors `y, yhat` with `2 ≤ H`:
`((1 / H) ∑_{i=1}^H |y_i - yhat_i|) / ((1 / (H - 1)) ∑_{i=1}^{H-1} |y_{i+1} - y_i|)`. -/
@[nolint defsWithUnderscore]
noncomputable def maseMetric {H : ℕ} (_hH : 2 ≤ H) (y yhat : Fin H → ℝ) : ℝ :=
  ((1 / (H : ℝ)) * ∑ i : Fin H, |y i - yhat i|) /
    ((1 / ((H - 1 : ℕ) : ℝ)) *
      ∑ i : Fin (H - 1), |y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩|)

theorem maseMetric_def {H : ℕ} (hH : 2 ≤ H) (y yhat : Fin H → ℝ) :
    maseMetric hH y yhat =
      ((1 / (H : ℝ)) * ∑ i : Fin H, |y i - yhat i|) /
        ((1 / ((H - 1 : ℕ) : ℝ)) *
          ∑ i : Fin (H - 1), |y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩|) := by
  rfl

@[simp] theorem maseMetric_self {H : ℕ} (hH : 2 ≤ H) (y : Fin H → ℝ) :
    maseMetric hH y y = 0 := by
  simp [maseMetric_def]

theorem maseMetric_nonneg {H : ℕ} (hH : 2 ≤ H) (y yhat : Fin H → ℝ) :
    0 ≤ maseMetric hH y yhat := by
  rw [maseMetric_def]
  refine div_nonneg ?_ ?_
  · exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg H))
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  · exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg (H - 1)))
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)

theorem maseMetric_pos_of_nonconst {H : ℕ} (hH : 2 ≤ H) {y yhat : Fin H → ℝ}
    (hnonconst : ∃ i : Fin (H - 1), y ⟨i.val + 1, by omega⟩ ≠ y ⟨i.val, by omega⟩)
    (hne : y ≠ yhat) : 0 < maseMetric hH y yhat := by
  rw [maseMetric_def]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  obtain ⟨k, hk⟩ := hnonconst
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  have hHm1_pos : (0 : ℝ) < ((H - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_sum : 0 < ∑ i : Fin H, |y i - yhat i| := by
    refine Finset.sum_pos' (fun i _ ↦ abs_nonneg _) ⟨j, Finset.mem_univ j, ?_⟩
    exact abs_pos.mpr (sub_ne_zero.mpr hj)
  have hden_sum : 0 < ∑ i : Fin (H - 1), |y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩| := by
    refine Finset.sum_pos' (fun i _ ↦ abs_nonneg _) ⟨k, Finset.mem_univ k, ?_⟩
    exact abs_pos.mpr (sub_ne_zero.mpr hk)
  exact div_pos (mul_pos (div_pos zero_lt_one hH_pos) hnum_sum)
    (mul_pos (div_pos zero_lt_one hHm1_pos) hden_sum)

/-! ### Kullback–Leibler divergence -/

/-- Real-valued Kullback–Leibler divergence `(InformationTheory.klDiv μ ν).toReal`. -/
@[nolint defsWithUnderscore]
noncomputable def klDiscrepancy {E : Type*} [MeasurableSpace E] (μ ν : Measure E) : ℝ :=
  (InformationTheory.klDiv μ ν).toReal

theorem klDiscrepancy_def {E : Type*} [MeasurableSpace E] (μ ν : Measure E) :
    klDiscrepancy μ ν = (InformationTheory.klDiv μ ν).toReal := by rfl

@[simp] theorem klDiscrepancy_self {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [SigmaFinite μ] : klDiscrepancy μ μ = 0 := by
  rw [klDiscrepancy_def, InformationTheory.klDiv_self, ENNReal.toReal_zero]

theorem klDiscrepancy_nonneg {E : Type*} [MeasurableSpace E] (μ ν : Measure E) :
    0 ≤ klDiscrepancy μ ν :=
  ENNReal.toReal_nonneg

theorem klDiscrepancy_eq_zero_iff {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hfin : InformationTheory.klDiv μ ν ≠ ∞) :
    klDiscrepancy μ ν = 0 ↔ μ = ν := by
  rw [klDiscrepancy_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    InformationTheory.klDiv_eq_zero_iff]

theorem klDiscrepancy_eq_integral_llr {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hac : μ ≪ ν) :
    klDiscrepancy μ ν = ∫ x, MeasureTheory.llr μ ν x ∂μ := by
  rw [klDiscrepancy_def]
  exact InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)

/-! ### Maximum mean discrepancy (`MMD`) and IPM / RKHS bridges -/

/-- Maximum mean discrepancy `sup_{f ∈ Fclass} (𝔼_μ[f] - 𝔼_ν[f])` over a class of real-valued
functions `Fclass : Set (E → ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def mmdDiscrepancy {E : Type*} [MeasurableSpace E]
    (Fclass : Set (E → ℝ)) (μ ν : Measure E) : ℝ :=
  sSup ((fun f : E → ℝ ↦ ∫ x, f x ∂μ - ∫ y, f y ∂ν) '' Fclass)

theorem mmdDiscrepancy_def {E : Type*} [MeasurableSpace E]
    (Fclass : Set (E → ℝ)) (μ ν : Measure E) :
    mmdDiscrepancy Fclass μ ν = sSup ((fun f : E → ℝ ↦ ∫ x, f x ∂μ - ∫ y, f y ∂ν) '' Fclass) :=
  by rfl

@[simp] theorem mmdDiscrepancy_self {E : Type*} [MeasurableSpace E]
    (Fclass : Set (E → ℝ)) (μ : Measure E) : mmdDiscrepancy Fclass μ μ = 0 := by
  rw [mmdDiscrepancy_def]
  by_cases hne : Fclass.Nonempty
  · have himg : ((fun f : E → ℝ ↦ ∫ x, f x ∂μ - ∫ y, f y ∂μ) '' Fclass) = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff, sub_self]
      constructor
      · rintro ⟨f, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨f, hf⟩ := hne; exact ⟨f, hf, rfl⟩
    rw [himg, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]

/-- When `Fclass` is symmetric (`f ∈ Fclass → -f ∈ Fclass`) and `ipmEDist Fclass μ ν ≠ ⊤`,
`mmdDiscrepancy Fclass μ ν` agrees with `MeasureTheory.ipmDist Fclass μ ν`. -/
theorem mmdDiscrepancy_eq_ipmDist_of_symmetric {E : Type*} [MeasurableSpace E]
    {Fclass : Set (E → ℝ)} {μ ν : Measure E} (hsym : ∀ f ∈ Fclass, -f ∈ Fclass)
    (hfin : MeasureTheory.ipmEDist Fclass μ ν ≠ ⊤) :
    mmdDiscrepancy Fclass μ ν = MeasureTheory.ipmDist Fclass μ ν := by
  by_cases hne : Fclass.Nonempty
  · rw [mmdDiscrepancy_def]
    set S : Set ℝ := (fun f : E → ℝ ↦ ∫ x, f x ∂μ - ∫ y, f y ∂ν) '' Fclass
    have hS_ne : S.Nonempty := hne.image _
    have hle : sSup S ≤ MeasureTheory.ipmDist Fclass μ ν := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨hμf, hνf⟩ := MeasureTheory.integrable_of_ipmEDist_ne_top hfin hf
      exact le_trans (le_abs_self _) (MeasureTheory.abs_integral_sub_le_ipmDist hf hμf hνf hfin)
    have hS_bdd : BddAbove S := ⟨MeasureTheory.ipmDist Fclass μ ν, by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨hμf, hνf⟩ := MeasureTheory.integrable_of_ipmEDist_ne_top hfin hf
      exact le_trans (le_abs_self _) (MeasureTheory.abs_integral_sub_le_ipmDist hf hμf hνf hfin)⟩
    have hS_nonneg : 0 ≤ sSup S := by
      obtain ⟨f, hf⟩ := hne
      have hf_mem : ∫ x, f x ∂μ - ∫ y, f y ∂ν ∈ S := ⟨f, hf, rfl⟩
      have hnf_mem : -(∫ x, f x ∂μ - ∫ y, f y ∂ν) ∈ S := by
        refine ⟨-f, hsym f hf, ?_⟩
        simp only [Pi.neg_apply, integral_neg]
        ring
      have h1 : ∫ x, f x ∂μ - ∫ y, f y ∂ν ≤ sSup S := le_csSup hS_bdd hf_mem
      have h2 : -(∫ x, f x ∂μ - ∫ y, f y ∂ν) ≤ sSup S := le_csSup hS_bdd hnf_mem
      linarith
    have hge : MeasureTheory.ipmDist Fclass μ ν ≤ sSup S := by
      refine MeasureTheory.ipmDist_le hS_nonneg fun f hf ↦ ?_
      obtain ⟨hμf, hνf⟩ := MeasureTheory.integrable_of_ipmEDist_ne_top hfin hf
      refine ⟨hμf, hνf, ?_⟩
      have hf_mem : ∫ x, f x ∂μ - ∫ y, f y ∂ν ∈ S := ⟨f, hf, rfl⟩
      have hnf_mem : -(∫ x, f x ∂μ - ∫ y, f y ∂ν) ∈ S := by
        refine ⟨-f, hsym f hf, ?_⟩
        simp only [Pi.neg_apply, integral_neg]
        ring
      exact abs_le.mpr ⟨neg_le.mp (le_csSup hS_bdd hnf_mem), le_csSup hS_bdd hf_mem⟩
    exact le_antisymm hle hge
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, mmdDiscrepancy_def, Set.image_empty,
      Real.sSup_empty, MeasureTheory.ipmDist_empty]

/-- For an RKHS `H` on `E` in which `RKHS.featureMap H` is integrable under `μ` and `ν`,
`mmdDiscrepancy` over the RKHS closed unit ball `MeasureTheory.rkhsUnitBall` equals
`RKHS.mmd H μ ν`. -/
theorem mmdDiscrepancy_rkhsUnitBall_eq_mmd {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    {μ ν : Measure E} (hμ : Integrable (RKHS.featureMap H) μ)
    (hν : Integrable (RKHS.featureMap H) ν) :
    mmdDiscrepancy (MeasureTheory.rkhsUnitBall (X := E) (H := H)) μ ν = RKHS.mmd H μ ν := by
  rw [mmdDiscrepancy_def]
  set S : Set ℝ := (fun f : E → ℝ ↦ ∫ x, f x ∂μ - ∫ y, f y ∂ν) ''
    MeasureTheory.rkhsUnitBall (X := E) (H := H)
  have hS_ne : S.Nonempty := by
    refine ⟨0, 0, ?_, by simp⟩
    exact MeasureTheory.mem_rkhsUnitBall_iff.mpr ⟨0, by simp,
      by ext x; rw [← RKHS.inner_featureMap]; simp⟩
  have hS_ub : ∀ r ∈ S, r ≤ RKHS.mmd H μ ν := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨f, hf_norm, rfl⟩ := MeasureTheory.mem_rkhsUnitBall_iff.mp hg
    have hle : |∫ x, f x ∂μ - ∫ y, f y ∂ν| ≤ ‖f‖ * RKHS.mmd H μ ν :=
      RKHS.abs_integral_sub_le_norm_mul_mmd f hμ hν
    calc
      ∫ x, f x ∂μ - ∫ y, f y ∂ν ≤ |∫ x, f x ∂μ - ∫ y, f y ∂ν| := le_abs_self _
      _ ≤ ‖f‖ * RKHS.mmd H μ ν := hle
      _ ≤ 1 * RKHS.mmd H μ ν :=
        mul_le_mul_of_nonneg_right hf_norm (RKHS.mmd_nonneg μ ν)
      _ = RKHS.mmd H μ ν := one_mul _
  have hle : sSup S ≤ RKHS.mmd H μ ν := csSup_le hS_ne hS_ub
  have hS_bdd : BddAbove S := ⟨RKHS.mmd H μ ν, hS_ub⟩
  have hge : RKHS.mmd H μ ν ≤ sSup S := by
    rw [RKHS.mmd_eq_sSup_unitBall hμ hν]
    refine csSup_le ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf_norm : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
    have hnf_norm : ‖-f‖ ≤ 1 := by simpa [norm_neg] using hf_norm
    have hf_mem : ∫ x, f x ∂μ - ∫ y, f y ∂ν ∈ S :=
      ⟨⇑f, MeasureTheory.mem_rkhsUnitBall_iff.mpr ⟨f, hf_norm, rfl⟩, rfl⟩
    have hnf_coe : ∀ x : E, ((-f : H) : E → ℝ) x = -(f x) := fun x ↦ by
      rw [← RKHS.inner_featureMap, ← RKHS.inner_featureMap, inner_neg_left]
    have hnf_mem : -(∫ x, f x ∂μ - ∫ y, f y ∂ν) ∈ S := by
      refine ⟨⇑(-f), MeasureTheory.mem_rkhsUnitBall_iff.mpr ⟨-f, hnf_norm, rfl⟩, ?_⟩
      simp_rw [hnf_coe, integral_neg]
      ring
    exact abs_le.mpr ⟨neg_le.mp (le_csSup hS_bdd hnf_mem), le_csSup hS_bdd hf_mem⟩
  exact le_antisymm hle hge

/-! ### Non-degeneracy witness -/

/-- Explicit non-degenerate witness showing that `smapeMetric`, `maseMetric`, and `klDiscrepancy`
are simultaneously positive and well-behaved on concrete 2-step time series and Borel probability
measures on `ℝ`. -/
theorem exists_nontrivial_evaluation_metrics_witness :
    ∃ (y yhat : Fin 2 → ℝ) (μ ν : Measure ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        0 < smapeMetric y yhat ∧ smapeMetric y yhat ≤ 2 ∧
        0 < maseMetric (by decide : 2 ≤ 2) y yhat ∧ 0 < klDiscrepancy μ ν := by
  let y : Fin 2 → ℝ := ![1, 3]
  let yhat : Fin 2 → ℝ := ![2, 3]
  let μ : Measure ℝ := Measure.dirac 0
  let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hsmape_pos : 0 < smapeMetric y yhat := by
    rw [smapeMetric_def]
    refine mul_pos (by norm_num) ?_
    refine Finset.sum_pos' (fun i _ ↦ div_nonneg (abs_nonneg _)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))) ⟨0, Finset.mem_univ 0, ?_⟩
    simp [y, yhat]
    norm_num
  have hsmape_le : smapeMetric y yhat ≤ 2 := smapeMetric_le_two y yhat
  have hmase_pos : 0 < maseMetric (by decide : 2 ≤ 2) y yhat := by
    refine maseMetric_pos_of_nonconst (by decide : 2 ≤ 2) ⟨0, ?_⟩ ?_
    · simp [y]
    · intro h
      have h0 := congrFun h 0
      simp [y, yhat] at h0
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    have h0 : (1 / 2 : ℝ≥0∞) * Measure.dirac (0 : ℝ) s +
        (1 / 2 : ℝ≥0∞) * Measure.dirac (1 : ℝ) s = 0 := by
      simpa [ν] using hs
    have h1 : (1 / 2 : ℝ≥0∞) * Measure.dirac (0 : ℝ) s = 0 := by
      exact (add_eq_zero.mp h0).1
    rcases mul_eq_zero.mp h1 with hhalf | hdir
    · norm_num at hhalf
    · exact hdir
  have hne : μ ≠ ν := by
    intro h
    have h1 := congrArg (fun m : Measure ℝ ↦ m {1}) h
    simp [μ, ν] at h1
    exact ENNReal.inv_ne_zero.mpr (by norm_num) h1.symm
  have hfin : InformationTheory.klDiv μ ν ≠ ∞ := by
    refine InformationTheory.klDiv_ne_top hac ?_
    exact integrable_dirac eNorm_lt_top
  have hkl_ne_zero : InformationTheory.klDiv μ ν ≠ 0 := by
    intro h
    exact hne (InformationTheory.klDiv_eq_zero_iff.mp h)
  have hkl_pos : 0 < klDiscrepancy μ ν := by
    rw [klDiscrepancy_def]
    exact ENNReal.toReal_pos hkl_ne_zero hfin
  exact ⟨y, yhat, μ, ν, hμ_prob, hν_prob, hsmape_pos, hsmape_le, hmase_pos, hkl_pos⟩

@[instance_reducible]
private noncomputable def linearRKHS : RKHS ℝ ℝ ℝ ℝ where
  coeCLM := ContinuousLinearMap.pi fun x : ℝ ↦ x • ContinuousLinearMap.id ℝ ℝ
  coeCLM_injective f g hfg := by
    have h1 := congrFun hfg 1
    simpa using h1

/-- Explicit non-degenerate RKHS witness showing `mmdDiscrepancy` on `rkhsUnitBall` agrees with
strictly positive `RKHS.mmd` for distinct Dirac probability measures on `ℝ`. -/
theorem exists_nontrivial_rkhs_mmd_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ℝ ℝ) (μ ν : Measure ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Integrable (RKHS.featureMap H) μ ∧ Integrable (RKHS.featureMap H) ν ∧
        mmdDiscrepancy (MeasureTheory.rkhsUnitBall (X := ℝ) (H := H)) μ ν =
          RKHS.mmd H μ ν ∧
        0 < RKHS.mmd H μ ν := by
  let inst : RKHS ℝ ℝ ℝ ℝ := linearRKHS
  let μ : Measure ℝ := Measure.dirac 0
  let ν : Measure ℝ := Measure.dirac 1
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hμ_int : Integrable (RKHS.featureMap ℝ) μ := integrable_dirac eNorm_lt_top
  have hν_int : Integrable (RKHS.featureMap ℝ) ν := integrable_dirac eNorm_lt_top
  have heq : mmdDiscrepancy (MeasureTheory.rkhsUnitBall (X := ℝ) (H := ℝ)) μ ν =
      RKHS.mmd ℝ μ ν :=
    mmdDiscrepancy_rkhsUnitBall_eq_mmd hμ_int hν_int
  have hne : RKHS.featureMap ℝ 0 ≠ RKHS.featureMap ℝ 1 := by
    intro h
    have h0 : inner ℝ (RKHS.featureMap ℝ 0) (1 : ℝ) =
        inner ℝ (RKHS.featureMap ℝ 1) (1 : ℝ) := by
      rw [h]
    rw [RKHS.featureMap_inner, RKHS.featureMap_inner] at h0
    change (0 : ℝ) * 1 = (1 : ℝ) * 1 at h0
    norm_num at h0
  have hmmd_pos : 0 < RKHS.mmd ℝ μ ν := by
    rw [RKHS.mmd_def, RKHS.meanEmbedding_dirac, RKHS.meanEmbedding_dirac]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, inst, μ, ν,
    hμ_prob, hν_prob, hμ_int, hν_int, heq, hmmd_pos⟩

end Papers.arxiv_2305_15196
