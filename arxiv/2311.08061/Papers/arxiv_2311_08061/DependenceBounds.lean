module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital Saha and Suchandan Kayal,
"Copula-based extropy measures, properties and dependence in bivariate distributions",
arXiv:2311.08061 (v1), https://arxiv.org/abs/2311.08061.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.08061/README.md.
-/

public import PaperLib.Statistics.Dependence.Concordance.ArchimedeanKendall
public import Papers.arxiv_2311_08061.ExtropyDefs
public import Papers.arxiv_2311_08061.SingularFamilies

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Papers.arxiv_2311_08061.CumCopulaExtropy

/-!
# Dependence Bounds and Concordance-Ordered Characterizations for Copula Extropy

This module formalizes Part I of Section 5 ("Dependence measures") of Saha and Kayal
(`arXiv:2311.08061v1`), connecting cumulative copula extropy (`CCEx`) and survival copula extropy
(`SCEx`) to quadrant dependence (`PQD` / `NQD`), concordance-ordered family characterizations, and
parametric family evaluations (extended FGM, Cuadras--Augé, and Nelsen polynomial). Rank-correlation
representations and bounds via `ρ`, `τ`, and `η` are formalized in
[BlestKendallRepresentations.lean](BlestKendallRepresentations.lean),
[RankCorrelationBounds.lean](RankCorrelationBounds.lean),
[DurbinStuartBounds.lean](DurbinStuartBounds.lean), and
[ExtropyRankBounds.lean](ExtropyRankBounds.lean).

## Main declarations

* `Papers.«arxiv-2311.08061».Copula.one_div_36_le_cumExtropy_of_indep_le`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_le_one_div_36_of_le_indep`,
  `Papers.«arxiv-2311.08061».Copula.one_div_36_le_survExtropy_of_indep_le`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_le_one_div_36_of_le_indep`,
  `Papers.«arxiv-2311.08061».one_div_36_le_cumCopulaExtropy_of_isPosQuadrantDep`,
  `Papers.«arxiv-2311.08061».cumCopulaExtropy_le_one_div_36_of_isNegQuadrantDep`:
  `1 / 36` `PQD`/`NQD` bounds for `CCEx` and `SCEx`.
* `Papers.«arxiv-2311.08061».IsConcordanceOrdered.cumExtropy_le_iff`,
  `Papers.«arxiv-2311.08061».IsConcordanceOrdered.survExtropy_le_iff`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_extendedFgm_le_fgm`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_cuadrasAuge`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_nelsenPoly`:
  concordance-ordered class characterizations and exact family evaluations.

## Source correspondence

* `\label{eq5.1}`, `\label{prop5.1}`, `\label{rem5.1}` in
  `paper-ss-modified.tex`:
  `Copula.one_div_36_le_cumExtropy_of_indep_le`, `Copula.cumExtropy_le_one_div_36_of_le_indep`,
  `Copula.one_div_36_le_survExtropy_of_indep_le`, `Copula.survExtropy_le_one_div_36_of_le_indep`.
* `\label{pro5.3}`, `\label{prop5.4}`, `\label{ex5.1}`, `\label{ex5.2}`, `\label{eq5.2}`,
  `\label{pro5.4}` (second), `\label{eq5.3*}`:
  `IsConcordanceOrdered.cumExtropy_le_iff`, `IsConcordanceOrdered.survExtropy_le_iff`,
  `Copula.cumExtropy_extendedFgm_le_fgm`, `Copula.survExtropy_cuadrasAuge_mono`,
  `Copula.survExtropy_cuadrasAuge`, `IsPositivelyOrderedFamily.cumExtropy_mono`,
  `Copula.cumExtropy_nelsenPoly`.

-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula
open scoped ENNReal MeasureTheory ProbabilityTheory

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_unitInterval_eq_setIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [← unitInterval.measurePreserving_coe.map_eq,
    unitInterval.measurableEmbedding_coe.integral_map]

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_unitInterval_eq_setIntegral, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma integral_prod_unitInterval_eq_setIntegral (F : ℝ × ℝ → ℝ) :
    (∫ p : unitInterval × unitInterval, F (p.1, p.2)) =
      ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, F z := by
  have hmp : MeasurePreserving (Prod.map ((↑) : unitInterval → ℝ) ((↑) : unitInterval → ℝ))
      (volume : Measure (unitInterval × unitInterval))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod unitInterval unitInterval, Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict]
    exact unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
  have hme := unitInterval.measurableEmbedding_coe.prodMap unitInterval.measurableEmbedding_coe
  rw [← hmp.map_eq, hme.integral_map]; rfl

private lemma integral_prod_unitInterval_eq_iterated (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun z : ℝ × ℝ ↦ F z.1 z.2)) :
    (∫ p : unitInterval × unitInterval, F p.1 p.2) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, F u v := by
  have hc : Continuous (fun p : unitInterval × unitInterval ↦ F p.1 p.2) :=
    hF.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  rw [Measure.volume_eq_prod unitInterval unitInterval,
    MeasureTheory.integral_prod _ (integrable_of_continuous_compact hc)]
  have h1 (x : unitInterval) :
      (∫ y : unitInterval, F x y) = ∫ y in (0 : ℝ)..1, F x y :=
    integral_unitInterval_eq_intervalIntegral (fun y ↦ F x y)
  simp_rw [h1]
  exact integral_unitInterval_eq_intervalIntegral (fun x ↦ ∫ y in (0 : ℝ)..1, F x y)

private lemma integral_prod_unitInterval_symm (F : unitInterval × unitInterval → ℝ) :
    (∫ p : unitInterval × unitInterval, F (unitInterval.symm p.1, unitInterval.symm p.2)) =
      ∫ p : unitInterval × unitInterval, F p := by
  have hmp : MeasurePreserving
      (Prod.map unitInterval.symmMeasurableEquiv unitInterval.symmMeasurableEquiv)
      volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact unitInterval.measurePreserving_symm.prod unitInterval.measurePreserving_symm
  have hme := unitInterval.symmMeasurableEquiv.measurableEmbedding.prodMap
    unitInterval.symmMeasurableEquiv.measurableEmbedding
  exact (hme.integral_map (μ := volume) F).symm.trans (by rw [hmp.map_eq])

private lemma integral_poly6 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (∫ t in (0 : ℝ)..1,
      (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6)) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 + c₅ / 6 + c₆ / 7 := by
  have h₀ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 1 := intervalIntegrable_const
  have hi (k : ℕ) (c : ℝ) : IntervalIntegrable (fun t : ℝ ↦ c * t ^ k) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c * t ^ k).intervalIntegrable 0 1
  have h1 : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₁ * t).intervalIntegrable 0 1
  have ha1 := h₀.add h1
  have ha2 := ha1.add (hi 2 c₂)
  have ha3 := ha2.add (hi 3 c₃)
  have ha4 := ha3.add (hi 4 c₄)
  have ha5 := ha4.add (hi 5 c₅)
  rw [intervalIntegral.integral_add ha5 (hi 6 c₆),
    intervalIntegral.integral_add ha4 (hi 5 c₅),
    intervalIntegral.integral_add ha3 (hi 4 c₄),
    intervalIntegral.integral_add ha2 (hi 3 c₃),
    intervalIntegral.integral_add ha1 (hi 2 c₂),
    intervalIntegral.integral_add h₀ h1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id,
    integral_pow, integral_pow, integral_pow, integral_pow, integral_pow]
  simp only [smul_eq_mul]; ring

private lemma integral_rpow_unit {r : ℝ} (hr : -1 < r) :
    (∫ x in (0 : ℝ)..1, x ^ r) = 1 / (r + 1) := by
  have hr_ne : r + 1 ≠ 0 := by linarith
  rw [integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow hr_ne, sub_zero]

/-! ### 1. Quadrant Dependence Bounds (Proposition 5.1 and Remark 5.1) -/

namespace Copula

private theorem cumExtropy_mono {C₁ C₂ : Copula} (h : C₁ ≤ C₂) : cumExtropy C₁ ≤ cumExtropy C₂ := by
  rw [cumExtropy_def, cumExtropy_def]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (integrable_of_continuous_compact (C₁.continuous_uncurry.pow 2))
    (integrable_of_continuous_compact (C₂.continuous_uncurry.pow 2)) fun p ↦ ?_) (by norm_num)
  exact pow_le_pow_left₀ (C₁.nonneg p.1 p.2) (h p.1 p.2) 2

private theorem survExtropy_mono {C₁ C₂ : Copula} (h : C₁ ≤ C₂) :
    survExtropy C₁ ≤ survExtropy C₂ := by
  rw [survExtropy_def, survExtropy_def]
  exact cumExtropy_mono (by simpa only [survivalOrderIso_apply] using survivalOrderIso.monotone h)

private theorem survExtropy_indep : survExtropy ProbabilityTheory.Copula.indep = 1 / 36 := by
  rw [survExtropy_def, survival_indep, cumExtropy_indep]

/-- **Proposition 5.1 (`PQD` lower bound on `CCEx`)**: if `indep ≤ C`, then
`1 / 36 ≤ cumExtropy C`. -/
theorem one_div_36_le_cumExtropy_of_indep_le {C : Copula}
    (h : ProbabilityTheory.Copula.indep ≤ C) : (1 / 36 : ℝ) ≤ cumExtropy C :=
  cumExtropy_indep ▸ cumExtropy_mono h

/-- **Proposition 5.1 (`NQD` upper bound on `CCEx`)**: if `C ≤ indep`, then
`cumExtropy C ≤ 1 / 36`. -/
theorem cumExtropy_le_one_div_36_of_le_indep {C : Copula}
    (h : C ≤ ProbabilityTheory.Copula.indep) : cumExtropy C ≤ 1 / 36 :=
  cumExtropy_indep ▸ cumExtropy_mono h

/-- **Remark 5.1 (`PQD` lower bound on `SCEx`)**: if `indep ≤ C`, then
`1 / 36 ≤ survExtropy C`. -/
theorem one_div_36_le_survExtropy_of_indep_le {C : Copula}
    (h : ProbabilityTheory.Copula.indep ≤ C) : (1 / 36 : ℝ) ≤ survExtropy C :=
  survExtropy_indep ▸ survExtropy_mono h

/-- **Remark 5.1 (`NQD` upper bound on `SCEx`)**: if `C ≤ indep`, then
`survExtropy C ≤ 1 / 36`. -/
theorem survExtropy_le_one_div_36_of_le_indep {C : Copula}
    (h : C ≤ ProbabilityTheory.Copula.indep) : survExtropy C ≤ 1 / 36 :=
  survExtropy_indep ▸ survExtropy_mono h

end Copula

/-- **Proposition 5.1 (`PQD` measure form)**: if `π` is positively quadrant dependent with
atomless marginals, then `1 / 36 ≤ cumCopulaExtropy π`. -/
theorem one_div_36_le_cumCopulaExtropy_of_isPosQuadrantDep (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (h : IsPosQuadrantDep π) : (1 / 36 : ℝ) ≤ cumCopulaExtropy π := by
  rw [cumCopulaExtropy_def]
  exact Copula.one_div_36_le_cumExtropy_of_indep_le
    (isPosQuadrantDep_iff_indep_le_sklarCopula.mp h)

/-- **Proposition 5.1 (`NQD` measure form)**: if `π` is negatively quadrant dependent with
atomless marginals, then `cumCopulaExtropy π ≤ 1 / 36`. -/
theorem cumCopulaExtropy_le_one_div_36_of_isNegQuadrantDep (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (h : IsNegQuadrantDep π) : cumCopulaExtropy π ≤ 1 / 36 := by
  rw [cumCopulaExtropy_def]
  exact Copula.cumExtropy_le_one_div_36_of_le_indep
    (isNegQuadrantDep_iff_sklarCopula_le_indep.mp h)

/-- **Remark 5.1 (`PQD` measure form)**: if `π` is positively quadrant dependent with atomless
marginals, then `1 / 36 ≤ survCopulaExtropy π`. -/
theorem one_div_36_le_survCopulaExtropy_of_isPosQuadrantDep (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (h : IsPosQuadrantDep π) : (1 / 36 : ℝ) ≤ survCopulaExtropy π := by
  rw [survCopulaExtropy_def]
  exact Copula.one_div_36_le_survExtropy_of_indep_le
    (isPosQuadrantDep_iff_indep_le_sklarCopula.mp h)

/-- **Remark 5.1 (`NQD` measure form)**: if `π` is negatively quadrant dependent with atomless
marginals, then `survCopulaExtropy π ≤ 1 / 36`. -/
theorem survCopulaExtropy_le_one_div_36_of_isNegQuadrantDep (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (h : IsNegQuadrantDep π) : survCopulaExtropy π ≤ 1 / 36 := by
  rw [survCopulaExtropy_def]
  exact Copula.survExtropy_le_one_div_36_of_le_indep
    (isNegQuadrantDep_iff_sklarCopula_le_indep.mp h)

/-- **Proposition 5.1 (`PQD` random-variable form)**: if `(X, Y)` is `PQD` with atomless marginal
laws, then `1 / 36 ≤ cumCopulaExtropyFun X Y μ hX hY`. -/
theorem one_div_36_le_cumCopulaExtropyFun_of_isPosQuadrantDepFun {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    (h : IsPosQuadrantDepFun X Y μ) : (1 / 36 : ℝ) ≤ cumCopulaExtropyFun X Y μ hX hY := by
  rw [cumCopulaExtropyFun_def]
  exact @one_div_36_le_cumCopulaExtropy_of_isPosQuadrantDep (μ.map fun ω ↦ (X ω, Y ω))
    ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
    (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)
    ((isPosQuadrantDepFun_iff_map hX hY).mp h)

/-- **Proposition 5.1 (`NQD` random-variable form)**: if `(X, Y)` is `NQD` with atomless marginal
laws, then `cumCopulaExtropyFun X Y μ hX hY ≤ 1 / 36`. -/
theorem cumCopulaExtropyFun_le_one_div_36_of_isNegQuadrantDepFun {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    (h : IsNegQuadrantDepFun X Y μ) : cumCopulaExtropyFun X Y μ hX hY ≤ 1 / 36 := by
  rw [cumCopulaExtropyFun_def]
  exact @cumCopulaExtropy_le_one_div_36_of_isNegQuadrantDep (μ.map fun ω ↦ (X ω, Y ω))
    ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
    (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)
    ((isNegQuadrantDepFun_iff_map hX hY).mp h)

/-- **Remark 5.1 (`PQD` random-variable form)**: if `(X, Y)` is `PQD` with atomless marginal
laws, then `1 / 36 ≤ survCopulaExtropyFun X Y μ hX hY`. -/
theorem one_div_36_le_survCopulaExtropyFun_of_isPosQuadrantDepFun {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    (h : IsPosQuadrantDepFun X Y μ) : (1 / 36 : ℝ) ≤ survCopulaExtropyFun X Y μ hX hY := by
  rw [survCopulaExtropyFun_def]
  exact @one_div_36_le_survCopulaExtropy_of_isPosQuadrantDep (μ.map fun ω ↦ (X ω, Y ω))
    ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
    (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)
    ((isPosQuadrantDepFun_iff_map hX hY).mp h)

/-- **Remark 5.1 (`NQD` random-variable form)**: if `(X, Y)` is `NQD` with atomless marginal
laws, then `survCopulaExtropyFun X Y μ hX hY ≤ 1 / 36`. -/
theorem survCopulaExtropyFun_le_one_div_36_of_isNegQuadrantDepFun {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    (h : IsNegQuadrantDepFun X Y μ) : survCopulaExtropyFun X Y μ hX hY ≤ 1 / 36 := by
  rw [survCopulaExtropyFun_def]
  exact @survCopulaExtropy_le_one_div_36_of_isNegQuadrantDep (μ.map fun ω ↦ (X ω, Y ω))
    ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
    (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)
    ((isNegQuadrantDepFun_iff_map hX hY).mp h)

/-! ### 2. Concordance-Ordered Families and Parametric Examples (5.1–5.3) -/

namespace Copula

/-- Strict concordance monotonicity of `Copula.cumExtropy`: if `C₁ ≤ C₂` and `C₁ ≠ C₂`, then
`cumExtropy C₁ < cumExtropy C₂`. -/
theorem cumExtropy_strictMono_of_le {C₁ C₂ : Copula} (h : C₁ ≤ C₂) (hne : C₁ ≠ C₂) :
    cumExtropy C₁ < cumExtropy C₂ := by
  refine lt_of_le_of_ne (cumExtropy_mono h) fun heq ↦ hne ?_
  let f : unitInterval × unitInterval → ℝ := fun p ↦ (C₂ p.1 p.2) ^ 2 - (C₁ p.1 p.2) ^ 2
  have hf_cont : Continuous f :=
    (C₂.continuous_uncurry.pow 2).sub (C₁.continuous_uncurry.pow 2)
  have hf_nn : ∀ p : unitInterval × unitInterval, 0 ≤ f p := fun p ↦
    sub_nonneg.mpr (pow_le_pow_left₀ (C₁.nonneg p.1 p.2) (h p.1 p.2) 2)
  have hint0 : (∫ p : unitInterval × unitInterval, f p) = 0 := by
    rw [cumExtropy_def, cumExtropy_def] at heq
    have hint_eq : (∫ p : unitInterval × unitInterval, (C₂ p.1 p.2) ^ 2) =
        ∫ p : unitInterval × unitInterval, (C₁ p.1 p.2) ^ 2 := by linarith
    dsimp only [f]
    rw [integral_sub
      (integrable_of_continuous_compact (C₂.continuous_uncurry.pow 2))
      (integrable_of_continuous_compact (C₁.continuous_uncurry.pow 2))
      (f := fun p : unitInterval × unitInterval ↦ (C₂ p.1 p.2) ^ 2)
      (g := fun p : unitInterval × unitInterval ↦ (C₁ p.1 p.2) ^ 2), hint_eq, sub_self]
  have hae0 : ∀ᵐ p : unitInterval × unitInterval, f p = 0 :=
    (integral_eq_zero_iff_of_nonneg hf_nn (integrable_of_continuous_compact hf_cont)).mp hint0
  have hzero : ∀ p : unitInterval × unitInterval, f p = 0 := by
    intro p₀
    by_contra hne0
    have hpos : 0 < f p₀ := lt_of_le_of_ne (hf_nn p₀) (Ne.symm hne0)
    have hcont_at : ContinuousAt f p₀ := hf_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ_pos, hball⟩ := hcont_at (f p₀ / 2) (half_pos hpos)
    let r : ℝ := min (δ / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
    let a₁ : unitInterval := ⟨max 0 ((p₀.1 : ℝ) - r), le_max_left _ _,
      max_le zero_le_one (by linarith [unitInterval.le_one p₀.1])⟩
    let b₁ : unitInterval := ⟨min 1 ((p₀.1 : ℝ) + r),
      le_min zero_le_one (by linarith [unitInterval.nonneg p₀.1]), min_le_left _ _⟩
    let a₂ : unitInterval := ⟨max 0 ((p₀.2 : ℝ) - r), le_max_left _ _,
      max_le zero_le_one (by linarith [unitInterval.le_one p₀.2])⟩
    let b₂ : unitInterval := ⟨min 1 ((p₀.2 : ℝ) + r),
      le_min zero_le_one (by linarith [unitInterval.nonneg p₀.2]), min_le_left _ _⟩
    have hp1_le : (p₀.1 : ℝ) ≤ 1 := unitInterval.le_one p₀.1
    have hp2_le : (p₀.2 : ℝ) ≤ 1 := unitInterval.le_one p₀.2
    have hab1 : a₁ < b₁ := by
      rw [← Subtype.coe_lt_coe]
      change max 0 ((p₀.1 : ℝ) - r) < min 1 ((p₀.1 : ℝ) + r)
      rcases le_or_gt ((p₀.1 : ℝ) - r) 0 with h1 | h1
      · rw [max_eq_left h1]
        exact lt_min zero_lt_one (by linarith [unitInterval.nonneg p₀.1])
      · rw [max_eq_right h1.le]
        exact lt_min (by linarith) (by linarith)
    have hab2 : a₂ < b₂ := by
      rw [← Subtype.coe_lt_coe]
      change max 0 ((p₀.2 : ℝ) - r) < min 1 ((p₀.2 : ℝ) + r)
      rcases le_or_gt ((p₀.2 : ℝ) - r) 0 with h2 | h2
      · rw [max_eq_left h2]
        exact lt_min zero_lt_one (by linarith [unitInterval.nonneg p₀.2])
      · rw [max_eq_right h2.le]
        exact lt_min (by linarith) (by linarith)
    let B : Set (unitInterval × unitInterval) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    have hB_sub : B ⊆ {p : unitInterval × unitInterval | f p ≠ 0} := by
      intro p hp
      have hd1 : dist p.1 p₀.1 < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hlo : (a₁ : ℝ) ≤ p.1 := hp.1.1
        have hhi : (p.1 : ℝ) ≤ b₁ := hp.1.2
        have ha1 : (p₀.1 : ℝ) - r ≤ a₁ := le_max_right _ _
        have hb1 : (b₁ : ℝ) ≤ (p₀.1 : ℝ) + r := min_le_right _ _
        have hr_le : r ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith
      have hd2 : dist p.2 p₀.2 < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hlo : (a₂ : ℝ) ≤ p.2 := hp.2.1
        have hhi : (p.2 : ℝ) ≤ b₂ := hp.2.2
        have ha2 : (p₀.2 : ℝ) - r ≤ a₂ := le_max_right _ _
        have hb2 : (b₂ : ℝ) ≤ (p₀.2 : ℝ) + r := min_le_right _ _
        have hr_le : r ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith
      have hd : dist p p₀ < δ := max_lt hd1 hd2
      have hfp := hball hd
      rw [Real.dist_eq, abs_lt] at hfp
      exact ne_of_gt (by linarith)
    have hB_pos : 0 < volume B := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, unitInterval.volume_Icc a₁ b₁,
        unitInterval.volume_Icc a₂ b₂]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab1)).ne'
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab2)).ne'
    have hnull : volume {p : unitInterval × unitInterval | f p ≠ 0} = 0 := ae_iff.mp hae0
    exact (measure_mono_null hB_sub hnull).not_gt hB_pos
  ext u v
  have hfz : f (u, v) = 0 := hzero (u, v)
  dsimp only [f] at hfz
  have hsq : C₁ u v = C₂ u v ∨ C₁ u v = -C₂ u v :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hfz).symm
  rcases hsq with h1 | h2
  · exact h1
  · linarith [C₁.nonneg u v, C₂.nonneg u v]

/-- Strict concordance monotonicity of `Copula.survExtropy`: if `C₁ ≤ C₂` and `C₁ ≠ C₂`, then
`survExtropy C₁ < survExtropy C₂`. -/
theorem survExtropy_strictMono_of_le {C₁ C₂ : Copula} (h : C₁ ≤ C₂) (hne : C₁ ≠ C₂) :
    survExtropy C₁ < survExtropy C₂ := by
  rw [survExtropy_def, survExtropy_def]
  refine cumExtropy_strictMono_of_le
    (by simpa only [survivalOrderIso_apply] using survivalOrderIso.monotone h) fun hsurv ↦ hne ?_
  calc C₁ = C₁.survival.survival := (survival_survival C₁).symm
    _ = C₂.survival.survival := congrArg survival hsurv
    _ = C₂ := survival_survival C₂

end Copula

/-- **Proposition 5.3 (`\label{pro5.3}`)**: inside any concordance-ordered class `ℱ`,
`C₁ ≤ C₂ ↔ Copula.cumExtropy C₁ ≤ Copula.cumExtropy C₂`. -/
theorem IsConcordanceOrdered.cumExtropy_le_iff {ℱ : Set Copula} (hℱ : IsConcordanceOrdered ℱ)
    {C₁ C₂ : Copula} (h₁ : C₁ ∈ ℱ) (h₂ : C₂ ∈ ℱ) :
    C₁ ≤ C₂ ↔ Copula.cumExtropy C₁ ≤ Copula.cumExtropy C₂ := by
  refine ⟨Copula.cumExtropy_mono, fun hle ↦ ?_⟩
  rcases isConcordanceOrdered_iff.mp hℱ h₁ h₂ with h12 | h21
  · exact h12
  · have heq : Copula.cumExtropy C₂ = Copula.cumExtropy C₁ :=
      le_antisymm (Copula.cumExtropy_mono h21) hle
    by_cases hne : C₂ = C₁
    · exact hne.ge
    · exact False.elim ((Copula.cumExtropy_strictMono_of_le h21 hne).ne heq)

/-- Strict inequality equivalence in a concordance-ordered class `ℱ`. -/
theorem IsConcordanceOrdered.cumExtropy_lt_iff {ℱ : Set Copula} (hℱ : IsConcordanceOrdered ℱ)
    {C₁ C₂ : Copula} (h₁ : C₁ ∈ ℱ) (h₂ : C₂ ∈ ℱ) :
    C₁ < C₂ ↔ Copula.cumExtropy C₁ < Copula.cumExtropy C₂ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hℱ.cumExtropy_le_iff h₁ h₂, hℱ.cumExtropy_le_iff h₂ h₁]

/-- **Proposition 5.4 (`\label{prop5.4}`)**: inside any concordance-ordered class `ℱ`,
`C₁ ≤ C₂ ↔ Copula.survExtropy C₁ ≤ Copula.survExtropy C₂`. -/
theorem IsConcordanceOrdered.survExtropy_le_iff {ℱ : Set Copula} (hℱ : IsConcordanceOrdered ℱ)
    {C₁ C₂ : Copula} (h₁ : C₁ ∈ ℱ) (h₂ : C₂ ∈ ℱ) :
    C₁ ≤ C₂ ↔ Copula.survExtropy C₁ ≤ Copula.survExtropy C₂ := by
  refine ⟨Copula.survExtropy_mono, fun hle ↦ ?_⟩
  rcases isConcordanceOrdered_iff.mp hℱ h₁ h₂ with h12 | h21
  · exact h12
  · have heq : Copula.survExtropy C₂ = Copula.survExtropy C₁ :=
      le_antisymm (Copula.survExtropy_mono h21) hle
    by_cases hne : C₂ = C₁
    · exact hne.ge
    · exact False.elim ((Copula.survExtropy_strictMono_of_le h21 hne).ne heq)

namespace Copula

/-- **Example 5.1 (`\label{ex5.1}` monotonicity in `p`)**: for `1 ≤ p₁ ≤ p₂` and `0 ≤ θ ≤ 1`,
`cumExtropy (extendedFgm p₂ θ hp₂ hθ) ≤ cumExtropy (extendedFgm p₁ θ hp₁ hθ)`. -/
theorem cumExtropy_extendedFgm_anti_left {p₁ p₂ θ : ℝ} {hp₁ : 1 ≤ p₁} {hp₂ : 1 ≤ p₂}
    {hθ : θ ∈ Set.Icc (-1 : ℝ) 1} (hp12 : p₁ ≤ p₂) (h0 : 0 ≤ θ) :
    cumExtropy (extendedFgm p₂ θ hp₂ hθ) ≤ cumExtropy (extendedFgm p₁ θ hp₁ hθ) :=
  cumExtropy_mono (extendedFgm_anti_left hp12 h0)

/-- **Example 5.1 (`\label{ex5.1}` comparison with FGM)**: for `1 ≤ p` and `0 ≤ θ ≤ 1`,
`cumExtropy (extendedFgm p θ hp hθ) ≤ cumExtropy (ProbabilityTheory.Copula.fgm θ hθ)`. -/
theorem cumExtropy_extendedFgm_le_fgm {p θ : ℝ} (hp : 1 ≤ p)
    {hθ : θ ∈ Set.Icc (-1 : ℝ) 1} (h0 : 0 ≤ θ) :
    cumExtropy (extendedFgm p θ hp hθ) ≤ cumExtropy (ProbabilityTheory.Copula.fgm θ hθ) :=
  cumExtropy_mono (extendedFgm_le_fgm hp h0)

/-- **Example 5.1 (`\label{ex5.1}` exact algebraic verification)**: for `1 ≤ p` and `θ ∈ [-1, 1]`,
the formula displayed in Example 5.1 agrees identically with `cumExtropy_extendedFgm`. -/
theorem cumExtropy_extendedFgm_example5_1 (p θ : ℝ) (hp : 1 ≤ p)
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    cumExtropy (extendedFgm p θ hp hθ) =
      (1 / 4 : ℝ) *
        (1 / 9 +
          8 * θ * (1 / (2 + p) ^ 2 - (p ^ 2 + 4 * p + 2) / ((1 + p) ^ 2 * (3 + p) ^ 2)) +
          θ ^ 2 *
            (1 / (1 + p) ^ 2 -
              8 * (2 * p ^ 2 + 4 * p + 1) / ((1 + 2 * p) ^ 2 * (3 + 2 * p) ^ 2))) := by
  rw [cumExtropy_extendedFgm]
  have h1p : (1 : ℝ) + p ≠ 0 := by linarith
  have h2p : (2 : ℝ) + p ≠ 0 := by linarith
  have h3p : (3 : ℝ) + p ≠ 0 := by linarith
  have h12p : (1 : ℝ) + 2 * p ≠ 0 := by linarith
  have h32p : (3 : ℝ) + 2 * p ≠ 0 := by linarith
  have hp1 : p + 1 ≠ 0 := by linarith
  have hp2 : p + 2 ≠ 0 := by linarith
  have hp3 : p + 3 ≠ 0 := by linarith
  have h2p1 : 2 * p + 1 ≠ 0 := by linarith
  have h2p3 : 2 * p + 3 ≠ 0 := by linarith
  field_simp; ring

/-- **Example 5.2 (`\label{ex5.2}` monotonicity)**: for `0 ≤ α₁ ≤ α₂ ≤ 1`,
`survExtropy (cuadrasAuge α₁ h₁) ≤ survExtropy (cuadrasAuge α₂ h₂)`. -/
theorem survExtropy_cuadrasAuge_mono {α₁ α₂ : ℝ} {h₁ : α₁ ∈ Set.Icc (0 : ℝ) 1}
    {h₂ : α₂ ∈ Set.Icc (0 : ℝ) 1} (h12 : α₁ ≤ α₂) :
    survExtropy (cuadrasAuge α₁ h₁) ≤ survExtropy (cuadrasAuge α₂ h₂) :=
  survExtropy_mono (cuadrasAuge_mono h12)

private lemma integral_unitSquare_split_diag (g : ℝ → ℝ → ℝ)
    (hg : Continuous (fun z : ℝ × ℝ ↦ g z.1 z.2)) :
    (∫ p : unitInterval × unitInterval, g p.1 p.2) =
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, g u v) +
        (∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..v, g u v) := by
  rw [integral_prod_unitInterval_eq_iterated g hg]
  have hsplit : ∀ u : ℝ, (∫ v in (0 : ℝ)..1, g u v) =
      (∫ v in (0 : ℝ)..u, g u v) + (∫ v in u..1, g u v) := fun u ↦
    (intervalIntegral.integral_add_adjacent_intervals
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 u)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable u 1)).symm
  simp_rw [hsplit]
  have hcont_lower : Continuous (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, g u v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0) hg continuous_id
  have hcont_upper : Continuous (fun u : ℝ ↦ ∫ v in u..1, g u v) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 1)
      hg continuous_id).neg.congr
      fun u ↦ by dsimp only [Pi.neg_apply, id_eq]; rw [intervalIntegral.integral_symm, neg_neg]
  rw [intervalIntegral.integral_add (hcont_lower.intervalIntegrable 0 1)
    (hcont_upper.intervalIntegrable 0 1)]
  congr 1
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  let E : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ≤ z.2}
  have hE : MeasurableSet E := measurableSet_le measurable_fst measurable_snd
  let Φ : ℝ × ℝ → ℝ := E.indicator (fun z ↦ g z.1 z.2)
  have hprod : μ₀.prod μ₀ = volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    dsimp only [μ₀]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint_sq : Integrable (fun z : ℝ × ℝ ↦ g z.1 z.2) (μ₀.prod μ₀) := by
    rw [hprod]
    exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hΦ_int : Integrable Φ (μ₀.prod μ₀) := hint_sq.indicator hE
  have hleft : (∫ u in (0 : ℝ)..1, ∫ v in u..1, g u v) = ∫ z, Φ z ∂(μ₀.prod μ₀) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_prod Φ hΦ_int]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    change (∫ v in u..1, g u v) = ∫ v in Set.Icc (0 : ℝ) 1, Φ (u, v)
    rw [intervalIntegral.integral_of_le hu.2, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1; ext v
    by_cases hv : v ∈ Set.Icc (0 : ℝ) 1
    · by_cases huv : u ≤ v
      · have hmem1 : v ∈ Set.Icc u 1 := ⟨huv, hv.2⟩
        have hmem2 : (u, v) ∈ E := huv
        simp [Φ, hv, hmem1, hmem2]
      · have hnmem1 : v ∉ Set.Icc u 1 := fun h ↦ huv h.1
        have hnmem2 : (u, v) ∉ E := huv
        simp [Φ, hv, hnmem1, hnmem2]
    · have hnmem1 : v ∉ Set.Icc u 1 := fun h ↦ hv ⟨hu.1.trans h.1, h.2⟩
      simp [hv, hnmem1]
  have hright : (∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..v, g u v) = ∫ z, Φ z ∂(μ₀.prod μ₀) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_prod_symm Φ hΦ_int]
    refine setIntegral_congr_fun measurableSet_Icc fun v hv ↦ ?_
    change (∫ u in (0 : ℝ)..v, g u v) = ∫ u in Set.Icc (0 : ℝ) 1, Φ (u, v)
    rw [intervalIntegral.integral_of_le hv.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1; ext u
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · by_cases huv : u ≤ v
      · have hmem1 : u ∈ Set.Icc 0 v := ⟨hu.1, huv⟩
        have hmem2 : (u, v) ∈ E := huv
        simp [Φ, hu, hmem1, hmem2]
      · have hnmem1 : u ∉ Set.Icc 0 v := fun h ↦ huv h.2
        have hnmem2 : (u, v) ∉ E := huv
        simp [Φ, hu, hnmem1, hnmem2]
    · have hnmem1 : u ∉ Set.Icc 0 v := fun h ↦ hu ⟨h.1, h.2.trans hv.2⟩
      simp [hu, hnmem1]
  rw [hleft, hright]

private lemma integral_symm_unitSquare_eq_two_mul_lower (g : ℝ → ℝ → ℝ)
    (hg : Continuous (fun z : ℝ × ℝ ↦ g z.1 z.2))
    (hsymm : ∀ u v : ℝ, g v u = g u v) :
    (∫ p : unitInterval × unitInterval, g p.1 p.2) =
      2 * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..u, g u v := by
  rw [integral_unitSquare_split_diag g hg]
  simp_rw [hsymm]
  ring

/-- **Example 5.2 (`\label{eq5.2}` exact closed form)**: for `α ∈ [0, 1]`,
`survExtropy (cuadrasAuge α hα) = (1 / 12) * (1 / 2 + 2 * (2 * α - 5) / ((4 - α) * (5 - α)) +
1 / (3 - α))`. -/
theorem survExtropy_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    survExtropy (cuadrasAuge α hα) =
      (1 / 12 : ℝ) * (1 / 2 + 2 * (2 * α - 5) / ((4 - α) * (5 - α)) + 1 / (3 - α)) := by
  let g : ℝ → ℝ → ℝ := fun u v ↦
    (1 - u - v + min (u ^ (1 - α) * v) (u * v ^ (1 - α))) ^ 2
  have hg_cont : Continuous (fun z : ℝ × ℝ ↦ g z.1 z.2) := by
    have h1 : Continuous (fun z : ℝ × ℝ ↦ z.1 ^ (1 - α) * z.2) :=
      (continuous_fst.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα.2)).mul continuous_snd
    have h2 : Continuous (fun z : ℝ × ℝ ↦ z.1 * z.2 ^ (1 - α)) :=
      continuous_fst.mul (continuous_snd.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα.2))
    exact (((continuous_const.sub continuous_fst).sub continuous_snd).add (h1.min h2)).pow 2
  have hsymm : ∀ u v : ℝ, g v u = g u v := fun u v ↦ by
    dsimp only [g]; rw [min_comm]; ring_nf
  have hval : ∀ p : unitInterval × unitInterval,
      ((cuadrasAuge α hα).survival (unitInterval.symm p.1) (unitInterval.symm p.2)) ^ 2 =
        g p.1 p.2 := fun p ↦ by
    rw [survival_apply, cuadrasAuge_eq_min, unitInterval.symm_symm, unitInterval.symm_symm,
      unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    dsimp only [g]; congr 1; ring
  rw [survExtropy_def, cumExtropy_def,
    ← integral_prod_unitInterval_symm
      (fun p : unitInterval × unitInterval ↦ ((cuadrasAuge α hα).survival p.1 p.2) ^ 2)]
  simp_rw [hval]
  rw [integral_symm_unitSquare_eq_two_mul_lower g hg_cont hsymm]
  have hinner : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (∫ v in (0 : ℝ)..u, g u v) =
        (u - 3 * u ^ 2 + 7 / 3 * u ^ 3) + (u ^ (3 - α) - 5 / 3 * u ^ (4 - α)) +
          (1 / 3) * u ^ (5 - 2 * α) := fun u hu ↦ by
    have hcongr : EqOn (fun v ↦ g u v)
        (fun v ↦ (1 - u) ^ 2 + (-2 * (1 - u) * (1 - u ^ (1 - α))) * v +
          (1 - u ^ (1 - α)) ^ 2 * v ^ 2) (Set.uIcc 0 u) := fun v hv ↦ by
      rw [Set.uIcc_of_le hu.1] at hv
      have hv0 : 0 ≤ v := hv.1
      have hmin : min (u ^ (1 - α) * v) (u * v ^ (1 - α)) = u ^ (1 - α) * v := by
        refine min_eq_left ?_
        rcases eq_or_lt_of_le hv0 with rfl | hv_pos
        · simp [mul_nonneg hu.1 (Real.rpow_nonneg le_rfl _)]
        · have hu_pos : 0 < u := lt_of_lt_of_le hv_pos hv.2
          have h1 : u ^ (1 - α) * v = u ^ (1 - α) * (v ^ (1 - α) * v ^ α) := by
            rw [← Real.rpow_add hv_pos, sub_add_cancel, Real.rpow_one]
          have h2 : u * v ^ (1 - α) = u ^ (1 - α) * (v ^ (1 - α) * u ^ α) := by
            calc u * v ^ (1 - α) = (u ^ (1 - α) * u ^ α) * v ^ (1 - α) := by
                  rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
              _ = u ^ (1 - α) * (v ^ (1 - α) * u ^ α) := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv0 hv.2 hα.1)
              (Real.rpow_nonneg hv0 _))
            (Real.rpow_nonneg hu.1 _)
      dsimp only [g]; rw [hmin]; ring
    rw [intervalIntegral.integral_congr hcongr]
    let A : ℝ := (1 - u) ^ 2
    let B : ℝ := -2 * (1 - u) * (1 - u ^ (1 - α))
    let C : ℝ := (1 - u ^ (1 - α)) ^ 2
    have hi0 : IntervalIntegrable (fun _ : ℝ ↦ A) volume 0 u := intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun v : ℝ ↦ B * v) volume 0 u :=
      (by fun_prop : Continuous fun v : ℝ ↦ B * v).intervalIntegrable 0 u
    have hi2 : IntervalIntegrable (fun v : ℝ ↦ C * v ^ 2) volume 0 u :=
      (by fun_prop : Continuous fun v : ℝ ↦ C * v ^ 2).intervalIntegrable 0 u
    rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
    dsimp only [A, B, C]
    have hp1 : u ^ (1 - α) * u ^ 3 = u ^ (4 - α) := by
      calc u ^ (1 - α) * u ^ 3 = u ^ (1 - α) * u ^ (3 : ℝ) := by norm_cast
        _ = u ^ ((1 - α) + 3) := (Real.rpow_add' hu.1 (by linarith [hα.2])).symm
        _ = u ^ (4 - α) := by ring_nf
    have hp2 : (u ^ (1 - α)) ^ 2 * u ^ 3 = u ^ (5 - 2 * α) := by
      calc (u ^ (1 - α)) ^ 2 * u ^ 3 = (u ^ (1 - α)) ^ (2 : ℝ) * u ^ (3 : ℝ) := by norm_cast
        _ = u ^ ((1 - α) * 2) * u ^ (3 : ℝ) := by rw [← Real.rpow_mul hu.1]
        _ = u ^ ((1 - α) * 2 + 3) := (Real.rpow_add' hu.1 (by linarith [hα.2])).symm
        _ = u ^ (5 - 2 * α) := by ring_nf
    have hp3 : u ^ (1 - α) * u ^ 2 = u ^ (3 - α) := by
      calc u ^ (1 - α) * u ^ 2 = u ^ (1 - α) * u ^ (2 : ℝ) := by norm_cast
        _ = u ^ ((1 - α) + 2) := (Real.rpow_add' hu.1 (by linarith [hα.2])).symm
        _ = u ^ (3 - α) := by ring_nf
    calc u * (1 - u) ^ 2 + -2 * (1 - u) * (1 - u ^ (1 - α)) * (u ^ 2 / 2) +
          (1 - u ^ (1 - α)) ^ 2 * (u ^ 3 / 3)
        = (u - 3 * u ^ 2 + 7 / 3 * u ^ 3) + (u ^ (1 - α) * u ^ 2) -
            (5 / 3) * (u ^ (1 - α) * u ^ 3) + (1 / 3) * ((u ^ (1 - α)) ^ 2 * u ^ 3) := by ring
      _ = (u - 3 * u ^ 2 + 7 / 3 * u ^ 3) + (u ^ (3 - α) - 5 / 3 * u ^ (4 - α)) +
            (1 / 3) * u ^ (5 - 2 * α) := by rw [hp1, hp2, hp3]; ring
  have hcongr_out : EqOn (fun u ↦ ∫ v in (0 : ℝ)..u, g u v)
      (fun u ↦ (u - 3 * u ^ 2 + 7 / 3 * u ^ 3) + (u ^ (3 - α) - 5 / 3 * u ^ (4 - α)) +
        (1 / 3) * u ^ (5 - 2 * α)) (Set.uIcc 0 1) := fun u hu ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact hinner u hu
  rw [intervalIntegral.integral_congr hcongr_out]
  have hi_poly : IntervalIntegrable (fun u : ℝ ↦ u - 3 * u ^ 2 + 7 / 3 * u ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ u - 3 * u ^ 2 + 7 / 3 * u ^ 3).intervalIntegrable 0 1
  have hi_r1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (3 - α)) volume 0 1 :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hα.2])).intervalIntegrable 0 1
  have hi_r2 : IntervalIntegrable (fun u : ℝ ↦ (5 / 3 : ℝ) * u ^ (4 - α)) volume 0 1 :=
    ((continuous_const.mul (continuous_id.rpow_const
      fun _ ↦ Or.inr (by linarith [hα.2]))).intervalIntegrable 0 1)
  have hi_r3 : IntervalIntegrable (fun u : ℝ ↦ (1 / 3 : ℝ) * u ^ (5 - 2 * α)) volume 0 1 :=
    ((continuous_const.mul (continuous_id.rpow_const
      fun _ ↦ Or.inr (by linarith [hα.2]))).intervalIntegrable 0 1)
  have hr1 : (∫ u in (0 : ℝ)..1, u ^ (3 - α)) = 1 / (4 - α) := by
    rw [integral_rpow_unit (by linarith [hα.2]), show 3 - α + 1 = 4 - α by ring]
  have hr2 : (∫ u in (0 : ℝ)..1, u ^ (4 - α)) = 1 / (5 - α) := by
    rw [integral_rpow_unit (by linarith [hα.2]), show 4 - α + 1 = 5 - α by ring]
  have hr3 : (∫ u in (0 : ℝ)..1, u ^ (5 - 2 * α)) = 1 / (2 * (3 - α)) := by
    rw [integral_rpow_unit (by linarith [hα.2]), show 5 - 2 * α + 1 = 2 * (3 - α) by ring]
  rw [intervalIntegral.integral_add (hi_poly.add (hi_r1.sub hi_r2)) hi_r3,
    intervalIntegral.integral_add hi_poly (hi_r1.sub hi_r2),
    intervalIntegral.integral_sub hi_r1 hi_r2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hr1, hr2, hr3]
  have hpoly_val : (∫ u in (0 : ℝ)..1, (u - 3 * u ^ 2 + 7 / 3 * u ^ 3)) = 1 / 12 := by
    have hf : (fun u : ℝ ↦ u - 3 * u ^ 2 + 7 / 3 * u ^ 3) = fun u ↦
        0 + 1 * u + (-3 : ℝ) * u ^ 2 + (7 / 3 : ℝ) * u ^ 3 + 0 * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6 := by
      ext u; ring
    rw [hf, integral_poly6]; norm_num
  rw [hpoly_val]
  have h4a : 4 - α ≠ 0 := by linarith [hα.2]
  have h5a : 5 - α ≠ 0 := by linarith [hα.2]
  have h3a : 3 - α ≠ 0 := by linarith [hα.2]
  field_simp; ring

/-- Refutation of Example 5.2's printed formula in `\label{eq5.2}` at `α = 1 / 2`. -/
theorem survExtropy_cuadrasAuge_ne_printed (hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    survExtropy (cuadrasAuge (1 / 2) hhalf) ≠
      (1 / 12 : ℝ) *
        (1 / 2 + (2 * (1 / 2 : ℝ) - 3) / ((2 - 1 / 2) * (3 - 1 / 2)) + 1 / (3 - 2 * (1 / 2))) := by
  rw [survExtropy_cuadrasAuge (1 / 2) hhalf]
  norm_num

/-- **Second Proposition 5.4 (`\label{pro5.4}` at L1015, positively ordered family)**:
for a positively ordered family `C : Θ → Copula`, `θ₁ ≤ θ₂ → cumExtropy (C θ₁) ≤ cumExtropy (C θ₂)`.
-/
theorem IsPositivelyOrderedFamily.cumExtropy_mono {Θ : Type*} [Preorder Θ] {C : Θ → Copula}
    (hC : IsPositivelyOrderedFamily C) {θ₁ θ₂ : Θ} (h12 : θ₁ ≤ θ₂) :
    cumExtropy (C θ₁) ≤ cumExtropy (C θ₂) :=
  Copula.cumExtropy_mono (isPositivelyOrderedFamily_iff.mp hC h12)

/-- **Second Proposition 5.4 (`\label{pro5.4}` at L1015, negatively ordered family)**:
for a negatively ordered family `C : Θ → Copula`, `θ₁ ≤ θ₂ → cumExtropy (C θ₂) ≤ cumExtropy (C θ₁)`.
-/
theorem IsNegativelyOrderedFamily.cumExtropy_anti {Θ : Type*} [Preorder Θ] {C : Θ → Copula}
    (hC : IsNegativelyOrderedFamily C) {θ₁ θ₂ : Θ} (h12 : θ₁ ≤ θ₂) :
    cumExtropy (C θ₂) ≤ cumExtropy (C θ₁) :=
  Copula.cumExtropy_mono (isNegativelyOrderedFamily_iff.mp hC h12)

/-- **Remark 5.2 (positively ordered family for `SCEx`)**: for a positively ordered family
`C : Θ → Copula`, `θ₁ ≤ θ₂ → survExtropy (C θ₁) ≤ survExtropy (C θ₂)`. -/
theorem IsPositivelyOrderedFamily.survExtropy_mono {Θ : Type*} [Preorder Θ] {C : Θ → Copula}
    (hC : IsPositivelyOrderedFamily C) {θ₁ θ₂ : Θ} (h12 : θ₁ ≤ θ₂) :
    survExtropy (C θ₁) ≤ survExtropy (C θ₂) :=
  Copula.survExtropy_mono (isPositivelyOrderedFamily_iff.mp hC h12)

/-- **Remark 5.2 (negatively ordered family for `SCEx`)**: for a negatively ordered family
`C : Θ → Copula`, `θ₁ ≤ θ₂ → survExtropy (C θ₂) ≤ survExtropy (C θ₁)`. -/
theorem IsNegativelyOrderedFamily.survExtropy_anti {Θ : Type*} [Preorder Θ] {C : Θ → Copula}
    (hC : IsNegativelyOrderedFamily C) {θ₁ θ₂ : Θ} (h12 : θ₁ ≤ θ₂) :
    survExtropy (C θ₂) ≤ survExtropy (C θ₁) :=
  Copula.survExtropy_mono (isNegativelyOrderedFamily_iff.mp hC h12)

/-- **Example 5.3 (`\label{eq5.3*}` monotonicity)**: for `-1 / 2 ≤ θ₁ ≤ θ₂ ≤ 1 / 4`,
`cumExtropy (nelsenPoly θ₁ h₁) ≤ cumExtropy (nelsenPoly θ₂ h₂)`. -/
theorem cumExtropy_nelsenPoly_mono {θ₁ θ₂ : ℝ} {h₁ : θ₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)}
    {h₂ : θ₂ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)} (h12 : θ₁ ≤ θ₂) :
    cumExtropy (nelsenPoly θ₁ h₁) ≤ cumExtropy (nelsenPoly θ₂ h₂) :=
  cumExtropy_mono (nelsenPoly_mono h12)

/-- **Example 5.3 (`\label{eq5.3*}` exact closed form)**: for `θ ∈ [-1 / 2, 1 / 4]`,
`cumExtropy (nelsenPoly θ hθ) = (1 / 4) * (1 / 9 + 37 / 900 * θ + 221 / 22050 * θ ^ 2)`. -/
theorem cumExtropy_nelsenPoly (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)) :
    cumExtropy (nelsenPoly θ hθ) =
      (1 / 4 : ℝ) * (1 / 9 + 37 / 900 * θ + 221 / 22050 * θ ^ 2) := by
  rw [cumExtropy_def]
  simp_rw [nelsenPoly_apply]
  rw [integral_prod_unitInterval_eq_iterated
    (fun u v : ℝ ↦ (u * v * (1 + 2 * θ * (1 - u) * (1 - v) * (1 + u + v - 2 * u * v))) ^ 2)
    (by fun_prop)]
  have hinner : ∀ u : ℝ,
      (∫ v in (0 : ℝ)..1,
        (u * v * (1 + 2 * θ * (1 - u) * (1 - v) * (1 + u + v - 2 * u * v))) ^ 2) =
      u ^ 2 / 3 + θ * (4 * u ^ 2 * (1 - u) * (8 - u) / 60) +
        θ ^ 2 * (4 * u ^ 2 * (1 - u) ^ 2 * (16 - u + u ^ 2) / 210) := fun u ↦ by
    let a : ℝ := u
    let b : ℝ := 2 * θ * u * (1 - u)
    let p : ℝ := 1 + u
    let q : ℝ := 1 - 2 * u
    have hfun : (fun v : ℝ ↦
        (u * v * (1 + 2 * θ * (1 - u) * (1 - v) * (1 + u + v - 2 * u * v))) ^ 2) =
      fun v ↦ 0 + 0 * v +
        (a ^ 2 + 2 * a * b * p + b ^ 2 * p ^ 2) * v ^ 2 +
        (2 * a * b * (q - p) + 2 * b ^ 2 * p * (q - p)) * v ^ 3 +
        (-2 * a * b * q + b ^ 2 * (q ^ 2 - 4 * p * q + p ^ 2)) * v ^ 4 +
        (2 * b ^ 2 * q * (p - q)) * v ^ 5 +
        (b ^ 2 * q ^ 2) * v ^ 6 := by
      ext v
      have h1 : u * v * (1 + 2 * θ * (1 - u) * (1 - v) * (1 + u + v - 2 * u * v)) =
          a * v + b * v * (1 - v) * (p + q * v) := by
        dsimp only [a, b, p, q]; ring
      rw [h1]; ring
    rw [hfun, integral_poly6]
    dsimp only [a, b, p, q]; ring
  simp_rw [hinner]
  have houter : (fun u : ℝ ↦
      u ^ 2 / 3 + θ * (4 * u ^ 2 * (1 - u) * (8 - u) / 60) +
        θ ^ 2 * (4 * u ^ 2 * (1 - u) ^ 2 * (16 - u + u ^ 2) / 210)) =
    fun u ↦ 0 + 0 * u +
      (1 / 3 + 8 / 15 * θ + 32 / 105 * θ ^ 2) * u ^ 2 +
      (-3 / 5 * θ - 22 / 35 * θ ^ 2) * u ^ 3 +
      (1 / 15 * θ + 38 / 105 * θ ^ 2) * u ^ 4 +
      (-2 / 35 * θ ^ 2) * u ^ 5 +
      (2 / 105 * θ ^ 2) * u ^ 6 := by
    ext u; ring
  rw [houter, integral_poly6]; ring

/-- Refutation of Example 5.3's printed coefficients `0.1389` and `2.58` in `\label{eq5.3*}`. -/
theorem cumExtropy_nelsenPoly_ne_printed (hq : (1 / 4 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 4)) :
    cumExtropy (nelsenPoly (1 / 4) hq) ≠
      (1 / 4 : ℝ) * (1 / 9 + 0.1389 * (1 / 4) + 2.58 * (1 / 4 : ℝ) ^ 2) := by
  rw [cumExtropy_nelsenPoly (1 / 4) hq]
  norm_num

end Copula

end Papers.arxiv_2311_08061

end

end
