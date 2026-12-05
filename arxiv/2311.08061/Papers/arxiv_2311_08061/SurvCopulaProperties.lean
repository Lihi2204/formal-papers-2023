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

public import Papers.arxiv_2311_08061.SurvCopulaExtropy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Survival Copula Transformations, Co-Copula Extropy, and Concordance Properties

This module continues the formalization of Section 4 of Saha and Kayal (`arXiv:2311.08061v1`),
covering:
* survival copula pushforward identities and transformation laws for `survCopulaExtropy` and
  `survCopulaExtropyFun` under all four strict monotone/antitone coordinate regimes
  (`\label{eq2.5}`, Theorem 4.1), together with counterexamples to the swapped mixed-monotone
  branches printed in both `\label{eq2.5}` and Theorem 4.1;
* radial symmetry equality (`survCopulaExtropy = cumCopulaExtropy`, Remark 4.1) and a rational
  counterexample (`Copula.asymPolyCopula`) showing `SCEx ≠ CCEx` in general;
* co-copula extropy (`J_{C̄*}`), its exact bridge identity with `SCEx` and `survLinearMomentR`,
  and closed forms for the independence, Marshall--Olkin, Cuadras--Augé, and `FGM` families
  (Table 7, `\label{prop4.1}`, Example 4.1);
* concordance monotonicity of `SCEx`, failure of its converse, recovery of concordance order on
  concordance-ordered classes, and the linear Spearman family equivalence (`\label{prop4.2}`,
  Example 4.2, `\label{prop4.3}`, Example 4.3).

## Main declarations

* `Papers.«arxiv-2311.08061».survCopulaExtropy_map_prodMap_of_strictMono`,
  `Papers.«arxiv-2311.08061».survCopulaExtropy_map_prodMap_of_strictAnti`,
  `Papers.«arxiv-2311.08061».survCopulaExtropy_map_prodMap_of_strictAnti_strictMono`,
  `Papers.«arxiv-2311.08061».survCopulaExtropy_map_prodMap_of_strictMono_strictAnti`,
  `Papers.«arxiv-2311.08061».survivalCopula_map_exp_neg_id_asymPolyCopula_ne_swapped`,
  `Papers.«arxiv-2311.08061».survivalCopula_map_id_exp_neg_asymPolyCopula_ne_swapped`,
  `Papers.«arxiv-2311.08061».survCopulaExtropy_map_exp_neg_id_asymPolyCopula_ne_swapped`,
  `Papers.«arxiv-2311.08061».survCopulaExtropy_map_id_exp_neg_asymPolyCopula_ne_swapped`:
  monotone-transformation laws for `SCEx` and mixed-monotone counterexamples.
* `Papers.«arxiv-2311.08061».IsRadiallySymmetric.survCopulaExtropy_eq_cumCopulaExtropy`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_asymPolyCopula_ne_cumExtropy`: radial symmetry
  equality and general inequality of `SCEx` and `CCEx`.
* `Papers.«arxiv-2311.08061».Copula.survExtropy_eq_coCopulaExtropy`,
  `Papers.«arxiv-2311.08061».Copula.coCopulaExtropy_indep`,
  `Papers.«arxiv-2311.08061».Copula.coCopulaExtropy_marshallOlkin`,
  `Papers.«arxiv-2311.08061».Copula.survLinearMomentR_fgm`,
  `Papers.«arxiv-2311.08061».Copula.coCopulaExtropy_fgm`: co-copula extropy bridge, Table 7, and
  Example 4.1.
* `Papers.«arxiv-2311.08061».Copula.survExtropy_mono_of_survival_le`,
  `Papers.«arxiv-2311.08061».Copula.exists_survExtropy_le_not_survival_le`,
  `Papers.«arxiv-2311.08061».IsConcordanceOrdered.survival_le_of_survExtropy_le`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_linearSpearman`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_linearSpearman_le_iff`: concordance ordering and
  linear Spearman characterization.

## Source correspondence

* `\label{eq2.5}` and Theorem 4.1 in `paper-ss-modified.tex`:
  `survivalCopula_map_prodMap_*`, `survCopulaExtropy_map_prodMap_*`,
  `survCopulaExtropyFun_comp_*`.
* Remark 4.1: `IsRadiallySymmetric.survCopulaExtropy_eq_cumCopulaExtropy`,
  `Copula.survExtropy_fgm_eq_cumExtropy`, `Copula.survExtropy_asymPolyCopula_ne_cumExtropy`.
* `\label{eq4.2}`, `\label{eq4.3}`, Table 7, `\label{prop4.1}`, `\label{eq4.4}`, `\label{eq4.5*}`,
  and Example 4.1 (`\label{eq4.6}`, `\label{eq4.7}`): `Copula.survExtropy_eq_coCopulaExtropy`,
  `survCopulaExtropy_eq_coCopulaExtropy`, `Copula.coCopulaExtropy_indep`,
  `Copula.coCopulaExtropy_marshallOlkin`, `Copula.survLinearMomentR_fgm`,
  `Copula.coCopulaExtropy_fgm`.
* `\label{prop4.2}`, Example 4.2, `\label{prop4.3}`, and Example 4.3 (`\label{eq4.8}`,
  `\label{eq4.11}`): `Copula.survExtropy_mono_of_survival_le`, `Copula.survExtropy_mono`,
  `Copula.survExtropy_fgm_mono`, `Copula.exists_survExtropy_le_not_survival_le`,
  `IsConcordanceOrdered.survival_le_of_survExtropy_lt`,
  `IsConcordanceOrdered.survival_le_of_survExtropy_le`, `Copula.survExtropy_linearSpearman`,
  `Copula.survExtropy_linearSpearman_le_iff`.

## Formalization notes

* **Mixed-monotone branches in `\label{eq2.5}` and Theorem 4.1**: both `\label{eq2.5}` and the
  display in Theorem 4.1 swap $u - \bar{C}(u, 1 - v)$ and $v - \bar{C}(1 - u, v)$ between the
  $(\phi\text{ s.d.}, \psi\text{ s.i.})$ and $(\phi\text{ s.i.}, \psi\text{ s.d.})$ branches;
  refuted on `Copula.asymPolyCopula.measure` by
  `survivalCopula_map_exp_neg_id_asymPolyCopula_ne_swapped`,
  `survivalCopula_map_id_exp_neg_asymPolyCopula_ne_swapped`,
  `survCopulaExtropy_map_exp_neg_id_asymPolyCopula_ne_swapped`, and
  `survCopulaExtropy_map_id_exp_neg_asymPolyCopula_ne_swapped`.
* **Marshall--Olkin entry in Table 7 and FGM `ℛ*` in Example 4.1 (`\label{eq4.6}`)**: Table 7
  prints uncombined piecewise expressions with $(2 - \theta)^{-1}$ and $3^{-1}(3 - 2\theta)^{-1}$
  (`Copula.coCopulaExtropy_marshallOlkin_ne_printed`), and `\label{eq4.6}` prints
  $(\theta + 5) / 36$ instead of $(\theta + 12) / 36$ (`Copula.survLinearMomentR_fgm_ne_printed`).
* **Linear Spearman `SCEx` and branch labels in Example 4.3 (`\label{eq4.8}`, `\label{eq4.11}`)**:
  `\label{eq4.8}` prints $(\alpha^2 + \alpha + 1) / 36$ instead of $(\alpha^2 + 4\alpha + 10) / 360$
  (`Copula.survExtropy_linearSpearman_ne_printed`), and `\label{eq4.11}` swaps the $u < v$ and
  $u > v$ branch labels (`Copula.survival_linearSpearman_of_le`,
  `Copula.survival_linearSpearman_of_ge`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula
open scoped ENNReal MeasureTheory ProbabilityTheory

/-! ### Private Integration Utilities -/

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

private lemma integral_prod_unitInterval_eq_iterated {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ p : unitInterval × unitInterval, F (p.1, p.2)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y) := by
  have hint : Integrable (fun p : unitInterval × unitInterval ↦ F (p.1, p.2)) volume :=
    integrable_of_continuous_compact
      (hF.comp (continuous_subtype_val.prodMap continuous_subtype_val))
  rw [Measure.volume_eq_prod unitInterval unitInterval] at hint ⊢
  rw [integral_prod _ hint]
  have h1 (x : unitInterval) :
      (∫ y : unitInterval, F (x, y)) = ∫ y in (0 : ℝ)..1, F (x, y) :=
    integral_unitInterval_eq_intervalIntegral (fun y ↦ F (x, y))
  simp_rw [h1]
  exact integral_unitInterval_eq_intervalIntegral (fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y))

private lemma integral_prod_unitInterval_eq_iterated₂ {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    (∫ p : unitInterval × unitInterval, f p.1 p.2) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y :=
  integral_prod_unitInterval_eq_iterated hf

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

private lemma integral_poly6_zero_one (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (∫ t in (0 : ℝ)..1,
        (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6)) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 + c₅ / 6 + c₆ / 7 := by
  have h₀ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 1 := intervalIntegrable_const
  have h₁ : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₁ * t).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₂ * t ^ 2).intervalIntegrable 0 1
  have h₃ : IntervalIntegrable (fun t : ℝ ↦ c₃ * t ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₃ * t ^ 3).intervalIntegrable 0 1
  have h₄ : IntervalIntegrable (fun t : ℝ ↦ c₄ * t ^ 4) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₄ * t ^ 4).intervalIntegrable 0 1
  have h₅ : IntervalIntegrable (fun t : ℝ ↦ c₅ * t ^ 5) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₅ * t ^ 5).intervalIntegrable 0 1
  have h₆ : IntervalIntegrable (fun t : ℝ ↦ c₆ * t ^ 6) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₆ * t ^ 6).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅) h₆,
    intervalIntegral.integral_add ((((h₀.add h₁).add h₂).add h₃).add h₄) h₅,
    intervalIntegral.integral_add (((h₀.add h₁).add h₂).add h₃) h₄,
    intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow,
    integral_pow, integral_pow, integral_pow]
  simp only [smul_eq_mul]; ring

private lemma integral_poly3_ab (c₀ c₁ c₂ c₃ a b : ℝ) :
    (∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)) =
      c₀ * (b - a) + c₁ / 2 * (b ^ 2 - a ^ 2) + c₂ / 3 * (b ^ 3 - a ^ 3) +
        c₃ / 4 * (b ^ 4 - a ^ 4) := by
  have h₀ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b := intervalIntegrable_const
  have h₁ : IntervalIntegrable (fun t : ℝ ↦ c₁ * t) volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₁ * t).intervalIntegrable a b
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₂ * t ^ 2).intervalIntegrable a b
  have h₃ : IntervalIntegrable (fun t : ℝ ↦ c₃ * t ^ 3) volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₃ * t ^ 3).intervalIntegrable a b
  rw [intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  simp only [smul_eq_mul]; ring


/-! ### 2. Monotone Coordinate Transformations (`\label{eq2.5}`, Theorem 4.1) -/

private lemma strictAnti_exp_neg : StrictAnti (fun x : ℝ ↦ Real.exp (-x)) :=
  fun _ _ hxy ↦ Real.exp_lt_exp.mpr (neg_lt_neg hxy)

/-- **Counterexample to the swapped `(StrictAnti, StrictMono)` survival-copula formula in
`\label{eq2.5}`**: on `π = Copula.asymPolyCopula.measure`, under `φ(x) = exp(-x)` and `ψ = id`,
`survivalCopula (π.map (Prod.map φ ψ)) u v` differs from `u - survivalCopula π u (1 - v)` at
`(u, v) = (1 / 4, 3 / 4)`. -/
theorem survivalCopula_map_exp_neg_id_asymPolyCopula_ne_swapped :
    let π := Copula.asymPolyCopula.measure
    let φ : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let ψ : ℝ → ℝ := id
    StrictAnti φ ∧ StrictMono ψ ∧ (∀ x : ℝ, 0 < φ x) ∧
      ∃ u v : unitInterval,
        @survivalCopula (π.map (Prod.map φ ψ)) inferInstance
          (nullSingletonClass_fst_map_prodMap π
            (Real.continuous_exp.comp continuous_neg).measurable
            (Real.exp_injective.comp neg_injective) measurable_id)
          (nullSingletonClass_snd_map_prodMap π
            (Real.continuous_exp.comp continuous_neg).measurable
            measurable_id Function.injective_id) u v ≠
        (u : ℝ) - survivalCopula π u (unitInterval.symm v) := by
  let C := Copula.asymPolyCopula
  refine ⟨strictAnti_exp_neg, strictMono_id, fun x ↦ Real.exp_pos (-x), ?_⟩
  let u : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let v : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  refine ⟨u, v, ?_⟩
  have hsurv : @survivalCopula (C.measure.map (Prod.map (fun x : ℝ ↦ Real.exp (-x)) id))
      inferInstance
      (nullSingletonClass_fst_map_prodMap C.measure
        (Real.continuous_exp.comp continuous_neg).measurable
        (Real.exp_injective.comp neg_injective) measurable_id)
      (nullSingletonClass_snd_map_prodMap C.measure
        (Real.continuous_exp.comp continuous_neg).measurable
        measurable_id Function.injective_id) = Copula.flipSnd C := by
    rw [survivalCopula_map_prodMap_of_strictAnti_strictMono C.measure strictAnti_exp_neg
      strictMono_id, survivalCopula_def, C.sklarCopula_measure, Copula.flipFst_survival]
  rw [hsurv, Copula.flipSnd_apply, survivalCopula_def, C.sklarCopula_measure, survival_apply,
    unitInterval.symm_symm, unitInterval.coe_symm_eq]
  intro heq
  simp only [C, Copula.asymPolyCopula_apply, unitInterval.coe_symm_eq] at heq
  norm_num [u, v] at heq

/-- **Counterexample to the swapped `(StrictMono, StrictAnti)` survival-copula formula in
`\label{eq2.5}`**: on `π = Copula.asymPolyCopula.measure`, under `φ = id` and `ψ(y) = exp(-y)`,
`survivalCopula (π.map (Prod.map φ ψ)) u v` differs from `v - survivalCopula π (1 - u) v` at
`(u, v) = (1 / 4, 3 / 4)`. -/
theorem survivalCopula_map_id_exp_neg_asymPolyCopula_ne_swapped :
    let π := Copula.asymPolyCopula.measure
    let φ : ℝ → ℝ := id
    let ψ : ℝ → ℝ := fun y ↦ Real.exp (-y)
    StrictMono φ ∧ StrictAnti ψ ∧ (∀ y : ℝ, 0 < ψ y) ∧
      ∃ u v : unitInterval,
        @survivalCopula (π.map (Prod.map φ ψ)) inferInstance
          (nullSingletonClass_fst_map_prodMap π measurable_id Function.injective_id
            (Real.continuous_exp.comp continuous_neg).measurable)
          (nullSingletonClass_snd_map_prodMap π measurable_id
            (Real.continuous_exp.comp continuous_neg).measurable
            (Real.exp_injective.comp neg_injective)) u v ≠
        (v : ℝ) - survivalCopula π (unitInterval.symm u) v := by
  let C := Copula.asymPolyCopula
  refine ⟨strictMono_id, strictAnti_exp_neg, fun y ↦ Real.exp_pos (-y), ?_⟩
  let u : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let v : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  refine ⟨u, v, ?_⟩
  have hsurv : @survivalCopula (C.measure.map (Prod.map id (fun y : ℝ ↦ Real.exp (-y))))
      inferInstance
      (nullSingletonClass_fst_map_prodMap C.measure measurable_id Function.injective_id
        (Real.continuous_exp.comp continuous_neg).measurable)
      (nullSingletonClass_snd_map_prodMap C.measure measurable_id
        (Real.continuous_exp.comp continuous_neg).measurable
        (Real.exp_injective.comp neg_injective)) = Copula.flipFst C := by
    rw [survivalCopula_map_prodMap_of_strictMono_strictAnti C.measure strictMono_id
      strictAnti_exp_neg, survivalCopula_def, C.sklarCopula_measure, Copula.flipSnd_survival]
  rw [hsurv, Copula.flipFst_apply, survivalCopula_def, C.sklarCopula_measure, survival_apply,
    unitInterval.symm_symm, unitInterval.coe_symm_eq]
  intro heq
  simp only [C, Copula.asymPolyCopula_apply, unitInterval.coe_symm_eq] at heq
  norm_num [u, v] at heq

/-- **Theorem 4.1, Branch 1 (`StrictMono, StrictMono`)**: strictly increasing coordinate maps
preserve `survCopulaExtropy`. -/
theorem survCopulaExtropy_map_prodMap_of_strictMono (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    @survCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.monotone.measurable
        hψ.injective) = survCopulaExtropy π := by
  rw [survCopulaExtropy_def, survCopulaExtropy_def, sklarCopula_map_prodMap π hφ hψ]

/-- **Theorem 4.1, Branch 2 (`StrictAnti, StrictAnti`)**: strictly decreasing coordinate maps
send `survCopulaExtropy π` to `cumCopulaExtropy π`. -/
theorem survCopulaExtropy_map_prodMap_of_strictAnti (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictAnti φ) (hψ : StrictAnti ψ) :
    @survCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.antitone.measurable
        hψ.injective) = cumCopulaExtropy π := by
  rw [survCopulaExtropy_eq_cumExtropy_survivalCopula,
    survivalCopula_map_prodMap_of_strictAnti π hφ hψ, cumCopulaExtropy_def]

/-- **Theorem 4.1, Branch 3 (`StrictAnti, StrictMono`)** in terms of `survivalCopula π`:
`(1 / 4) * ∫ (v - (survivalCopula π)(1 - u, v))^2 du dv`. -/
theorem survCopulaExtropy_map_prodMap_of_strictAnti_strictMono (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    @survCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.monotone.measurable
        hψ.injective) =
      (1 / 4 : ℝ) *
        ∫ p : unitInterval × unitInterval,
          ((p.2 : ℝ) - survivalCopula π (unitInterval.symm p.1) p.2) ^ 2 := by
  rw [survCopulaExtropy_eq_cumExtropy_survivalCopula,
    survivalCopula_map_prodMap_of_strictAnti_strictMono π hφ hψ, Copula.cumExtropy_def]
  simp only [Copula.flipFst_apply]

/-- **Theorem 4.1, Branch 3 (`StrictAnti, StrictMono`)** in terms of `sklarCopula π`:
`(1 / 4) * ∫ (u - (sklarCopula π)(u, 1 - v))^2 du dv`. -/
theorem survCopulaExtropy_map_prodMap_of_strictAnti_strictMono_eq_sklarIntegral
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    @survCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.monotone.measurable
        hψ.injective) =
      (1 / 4 : ℝ) *
        ∫ p : unitInterval × unitInterval,
          ((p.1 : ℝ) - sklarCopula π p.1 (unitInterval.symm p.2)) ^ 2 := by
  rw [survCopulaExtropy_map_prodMap_of_strictAnti_strictMono π hφ hψ]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [survivalCopula_apply, unitInterval.symm_symm, unitInterval.coe_symm_eq]
  ring_nf

/-- **Theorem 4.1, Branch 4 (`StrictMono, StrictAnti`)** in terms of `survivalCopula π`:
`(1 / 4) * ∫ (u - (survivalCopula π)(u, 1 - v))^2 du dv`. -/
theorem survCopulaExtropy_map_prodMap_of_strictMono_strictAnti (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    @survCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.antitone.measurable
        hψ.injective) =
      (1 / 4 : ℝ) *
        ∫ p : unitInterval × unitInterval,
          ((p.1 : ℝ) - survivalCopula π p.1 (unitInterval.symm p.2)) ^ 2 := by
  rw [survCopulaExtropy_eq_cumExtropy_survivalCopula,
    survivalCopula_map_prodMap_of_strictMono_strictAnti π hφ hψ, Copula.cumExtropy_def]
  simp only [Copula.flipSnd_apply]

/-- **Theorem 4.1, Branch 4 (`StrictMono, StrictAnti`)** in terms of `sklarCopula π`:
`(1 / 4) * ∫ (v - (sklarCopula π)(1 - u, v))^2 du dv`. -/
theorem survCopulaExtropy_map_prodMap_of_strictMono_strictAnti_eq_sklarIntegral
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    @survCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.antitone.measurable
        hψ.injective) =
      (1 / 4 : ℝ) *
        ∫ p : unitInterval × unitInterval,
          ((p.2 : ℝ) - sklarCopula π (unitInterval.symm p.1) p.2) ^ 2 := by
  rw [survCopulaExtropy_map_prodMap_of_strictMono_strictAnti π hφ hψ]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [survivalCopula_apply, unitInterval.symm_symm, unitInterval.coe_symm_eq]
  ring_nf

/-- Post-composing an `AEMeasurable` random variable with atomless law by a strictly monotone map
preserves `NullSingletonClass`. -/
theorem nullSingletonClass_map_comp_of_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) [NullSingletonClass (μ.map X)]
    {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    NullSingletonClass (μ.map (φ ∘ X)) := by
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.monotone.measurable.aemeasurable hX]
  exact MeasureTheory.Measure.nullSingletonClass_map_of_strictMono (μ.map X) hφ

/-- Post-composing an `AEMeasurable` random variable with atomless law by a strictly antitone map
preserves `NullSingletonClass`. -/
theorem nullSingletonClass_map_comp_of_strictAnti {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) [NullSingletonClass (μ.map X)]
    {φ : ℝ → ℝ} (hφ : StrictAnti φ) :
    NullSingletonClass (μ.map (φ ∘ X)) := by
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.antitone.measurable.aemeasurable hX]
  exact MeasureTheory.Measure.nullSingletonClass_map_of_strictAnti (μ.map X) hφ

private lemma survCopulaExtropyFun_comp_eq_map_prodMap {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hφ_inj : Function.Injective φ)
    (hψ : Measurable ψ) (hψ_inj : Function.Injective ψ)
    (hfst_comp : NullSingletonClass (μ.map (φ ∘ X)))
    (hsnd_comp : NullSingletonClass (μ.map (ψ ∘ Y))) :
    @survCopulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.comp_aemeasurable hX) (hψ.comp_aemeasurable hY) hfst_comp hsnd_comp =
      @survCopulaExtropy ((μ.map fun ω ↦ (X ω, Y ω)).map (Prod.map φ ψ))
        ((Measure.isProbabilityMeasure_map_iff (hφ.prodMap hψ).aemeasurable).mpr
          ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance))
        (@nullSingletonClass_fst_map_prodMap (μ.map fun ω ↦ (X ω, Y ω))
          (nullSingletonClass_fst_map_prodMk hX hY) φ ψ hφ hφ_inj hψ)
        (@nullSingletonClass_snd_map_prodMap (μ.map fun ω ↦ (X ω, Y ω))
          (nullSingletonClass_snd_map_prodMk hX hY) φ ψ hφ hψ hψ_inj) := by
  have hmap : (μ.map fun ω ↦ ((φ ∘ X) ω, (ψ ∘ Y) ω)) =
      (μ.map fun ω ↦ (X ω, Y ω)).map (Prod.map φ ψ) :=
    (AEMeasurable.map_map_of_aemeasurable (hφ.prodMap hψ).aemeasurable (hX.prodMk hY)).symm
  rw [survCopulaExtropyFun_def, survCopulaExtropy_def, survCopulaExtropy_def]
  congr 1; congr 1

/-- **Theorem 4.1 for random variables, Branch 1 (`StrictMono, StrictMono`)**. -/
theorem survCopulaExtropyFun_comp_of_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    @survCopulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.monotone.measurable.comp_aemeasurable hX)
      (hψ.monotone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_strictMono hX hφ)
      (nullSingletonClass_map_comp_of_strictMono hY hψ) =
    survCopulaExtropyFun X Y μ hX hY := by
  rw [survCopulaExtropyFun_comp_eq_map_prodMap hX hY
      hφ.monotone.measurable hφ.injective hψ.monotone.measurable hψ.injective _ _,
    @survCopulaExtropy_map_prodMap_of_strictMono (μ.map fun ω ↦ (X ω, Y ω)) _
      (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)
      φ ψ hφ hψ,
    survCopulaExtropyFun_def]

/-- **Theorem 4.1 for random variables, Branch 2 (`StrictAnti, StrictAnti`)**. -/
theorem survCopulaExtropyFun_comp_of_strictAnti {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictAnti ψ) :
    @survCopulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.antitone.measurable.comp_aemeasurable hX)
      (hψ.antitone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_strictAnti hX hφ)
      (nullSingletonClass_map_comp_of_strictAnti hY hψ) =
    cumCopulaExtropyFun X Y μ hX hY := by
  rw [survCopulaExtropyFun_comp_eq_map_prodMap hX hY
      hφ.antitone.measurable hφ.injective hψ.antitone.measurable hψ.injective _ _,
    @survCopulaExtropy_map_prodMap_of_strictAnti (μ.map fun ω ↦ (X ω, Y ω)) _
      (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)
      φ ψ hφ hψ,
    cumCopulaExtropyFun_def]

/-- **Theorem 4.1 for random variables, Branch 3 (`StrictAnti, StrictMono`)**. -/
theorem survCopulaExtropyFun_comp_of_strictAnti_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    @survCopulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.antitone.measurable.comp_aemeasurable hX)
      (hψ.monotone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_strictAnti hX hφ)
      (nullSingletonClass_map_comp_of_strictMono hY hψ) =
    (1 / 4 : ℝ) *
      ∫ p : unitInterval × unitInterval,
        ((p.2 : ℝ) -
          @survivalCopula (μ.map fun ω ↦ (X ω, Y ω))
            ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
            (nullSingletonClass_fst_map_prodMk hX hY)
            (nullSingletonClass_snd_map_prodMk hX hY) (unitInterval.symm p.1) p.2) ^ 2 := by
  rw [survCopulaExtropyFun_comp_eq_map_prodMap hX hY
      hφ.antitone.measurable hφ.injective hψ.monotone.measurable hψ.injective _ _,
    @survCopulaExtropy_map_prodMap_of_strictAnti_strictMono (μ.map fun ω ↦ (X ω, Y ω)) _
      (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)
      φ ψ hφ hψ]

/-- **Theorem 4.1 for random variables, Branch 4 (`StrictMono, StrictAnti`)**. -/
theorem survCopulaExtropyFun_comp_of_strictMono_strictAnti {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    @survCopulaExtropyFun Ω _ (φ ∘ X) (ψ ∘ Y) μ inferInstance
      (hφ.monotone.measurable.comp_aemeasurable hX)
      (hψ.antitone.measurable.comp_aemeasurable hY)
      (nullSingletonClass_map_comp_of_strictMono hX hφ)
      (nullSingletonClass_map_comp_of_strictAnti hY hψ) =
    (1 / 4 : ℝ) *
      ∫ p : unitInterval × unitInterval,
        ((p.1 : ℝ) -
          @survivalCopula (μ.map fun ω ↦ (X ω, Y ω))
            ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
            (nullSingletonClass_fst_map_prodMk hX hY)
            (nullSingletonClass_snd_map_prodMk hX hY) p.1 (unitInterval.symm p.2)) ^ 2 := by
  rw [survCopulaExtropyFun_comp_eq_map_prodMap hX hY
      hφ.monotone.measurable hφ.injective hψ.antitone.measurable hψ.injective _ _,
    @survCopulaExtropy_map_prodMap_of_strictMono_strictAnti (μ.map fun ω ↦ (X ω, Y ω)) _
      (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)
      φ ψ hφ hψ]

private lemma integral_prod_unitInterval_symm_fst (F : unitInterval × unitInterval → ℝ) :
    (∫ p : unitInterval × unitInterval, F (unitInterval.symm p.1, p.2)) =
      ∫ p : unitInterval × unitInterval, F p := by
  let e : (unitInterval × unitInterval) ≃ᵐ (unitInterval × unitInterval) :=
    unitInterval.symmMeasurableEquiv.prodCongr (MeasurableEquiv.refl unitInterval)
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact unitInterval.measurePreserving_symm.prod (MeasurePreserving.id volume)
  exact (e.measurableEmbedding.integral_map (μ := volume) F).symm.trans (by rw [hmp.map_eq])

private lemma integral_prod_unitInterval_symm_snd (F : unitInterval × unitInterval → ℝ) :
    (∫ p : unitInterval × unitInterval, F (p.1, unitInterval.symm p.2)) =
      ∫ p : unitInterval × unitInterval, F p := by
  let e : (unitInterval × unitInterval) ≃ᵐ (unitInterval × unitInterval) :=
    (MeasurableEquiv.refl unitInterval).prodCongr unitInterval.symmMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact (MeasurePreserving.id volume).prod unitInterval.measurePreserving_symm
  exact (e.measurableEmbedding.integral_map (μ := volume) F).symm.trans (by rw [hmp.map_eq])

private lemma integral_fst_sub_asymPolyCopula_sq :
    ((1 / 4 : ℝ) *
      ∫ p : unitInterval × unitInterval, ((p.1 : ℝ) - Copula.asymPolyCopula p.1 p.2) ^ 2) =
      683 / 25200 := by
  simp_rw [Copula.asymPolyCopula_apply]
  rw [integral_prod_unitInterval_eq_iterated
    (F := fun z : ℝ × ℝ ↦ (z.1 - z.1 * z.2 * (1 + (1 / 2) * (1 - z.1) ^ 2 * (1 - z.2))) ^ 2)
    (by fun_prop)]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (x - x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) =
      (1 / 3 - (1 - x) ^ 2 / 12 + (1 - x) ^ 4 / 120) * x ^ 2 := fun x ↦ by
    let a : ℝ := (1 / 2 : ℝ) * (1 - x) ^ 2
    have hfun : (fun y : ℝ ↦ (x - x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) =
        fun y ↦ (x ^ 2) + (-2 * x ^ 2 * (1 + a)) * y +
          (x ^ 2 * ((1 + a) ^ 2 + 2 * a)) * y ^ 2 + (-2 * x ^ 2 * a * (1 + a)) * y ^ 3 +
          (x ^ 2 * a ^ 2) * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
      ext y; dsimp only [a]; ring
    rw [hfun, integral_poly6_zero_one]; dsimp only [a]; ring
  have hexp : ∀ x : ℝ,
      ((1 / 3 - (1 - x) ^ 2 / 12 + (1 - x) ^ 4 / 120) * x ^ 2) =
      0 + 0 * x + (31 / 120 : ℝ) * x ^ 2 + (2 / 15 : ℝ) * x ^ 3 +
        (-1 / 30 : ℝ) * x ^ 4 + (-1 / 30 : ℝ) * x ^ 5 + (1 / 120 : ℝ) * x ^ 6 := fun x ↦ by ring
  simp_rw [hinner, hexp, integral_poly6_zero_one]; norm_num

private lemma integral_snd_sub_asymPolyCopula_sq :
    ((1 / 4 : ℝ) *
      ∫ p : unitInterval × unitInterval, ((p.2 : ℝ) - Copula.asymPolyCopula p.1 p.2) ^ 2) =
      899 / 33600 := by
  simp_rw [Copula.asymPolyCopula_apply]
  rw [integral_prod_unitInterval_eq_iterated
    (F := fun z : ℝ × ℝ ↦ (z.2 - z.1 * z.2 * (1 + (1 / 2) * (1 - z.1) ^ 2 * (1 - z.2))) ^ 2)
    (by fun_prop)]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (y - x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) =
      (1 / 3 : ℝ) + (-3 / 4 : ℝ) * x + (71 / 120 : ℝ) * x ^ 2 + (-17 / 60 : ℝ) * x ^ 3 +
        (2 / 15 : ℝ) * x ^ 4 + (-1 / 30 : ℝ) * x ^ 5 + (1 / 120 : ℝ) * x ^ 6 := fun x ↦ by
    let a : ℝ := (1 / 2 : ℝ) * (1 - x) ^ 2
    have hfun : (fun y : ℝ ↦ (y - x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) =
        fun y ↦ 0 + 0 * y + ((1 - x * (1 + a)) ^ 2) * y ^ 2 +
          (2 * x * a * (1 - x * (1 + a))) * y ^ 3 +
          (x ^ 2 * a ^ 2) * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
      ext y; dsimp only [a]; ring
    rw [hfun, integral_poly6_zero_one]; dsimp only [a]; ring
  simp_rw [hinner, integral_poly6_zero_one]; norm_num

/-- **Counterexample to Theorem 4.1's `(StrictAnti, StrictMono)` formula**: on
`π = Copula.asymPolyCopula.measure` with `φ(x) = exp(-x)` and `ψ = id`, `survCopulaExtropy`
of the pushed-forward law equals `683 / 25200` and differs from Theorem 4.1's printed
`(1 / 4) * ∫ (u - C̄(u, 1 - v))^2 du dv` (`= 899 / 33600`). -/
theorem survCopulaExtropy_map_exp_neg_id_asymPolyCopula_ne_swapped :
    let π := Copula.asymPolyCopula.measure
    let φ : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let ψ : ℝ → ℝ := id
    StrictAnti φ ∧ StrictMono ψ ∧ (∀ x : ℝ, 0 < φ x) ∧
      @survCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
        (nullSingletonClass_fst_map_prodMap π
          (Real.continuous_exp.comp continuous_neg).measurable
          (Real.exp_injective.comp neg_injective) measurable_id)
        (nullSingletonClass_snd_map_prodMap π
          (Real.continuous_exp.comp continuous_neg).measurable
          measurable_id Function.injective_id) ≠
      (1 / 4 : ℝ) *
        ∫ p : unitInterval × unitInterval,
          ((p.1 : ℝ) - survivalCopula π p.1 (unitInterval.symm p.2)) ^ 2 := by
  let C := Copula.asymPolyCopula
  refine ⟨strictAnti_exp_neg, strictMono_id, fun x ↦ Real.exp_pos (-x), ?_⟩
  have hlhs :
      @survCopulaExtropy (C.measure.map (Prod.map (fun x : ℝ ↦ Real.exp (-x)) id)) inferInstance
        (nullSingletonClass_fst_map_prodMap C.measure
          (Real.continuous_exp.comp continuous_neg).measurable
          (Real.exp_injective.comp neg_injective) measurable_id)
        (nullSingletonClass_snd_map_prodMap C.measure
          (Real.continuous_exp.comp continuous_neg).measurable
          measurable_id Function.injective_id) = 683 / 25200 := by
    rw [survCopulaExtropy_map_prodMap_of_strictAnti_strictMono_eq_sklarIntegral C.measure
        strictAnti_exp_neg strictMono_id,
      C.sklarCopula_measure,
      integral_prod_unitInterval_symm_snd (fun p ↦ ((p.1 : ℝ) - C p.1 p.2) ^ 2),
      integral_fst_sub_asymPolyCopula_sq]
  have hrhs :
      (1 / 4 : ℝ) *
        ∫ p : unitInterval × unitInterval,
          ((p.1 : ℝ) - survivalCopula C.measure p.1 (unitInterval.symm p.2)) ^ 2 =
        899 / 33600 := by
    have hcongr :
        (∫ p : unitInterval × unitInterval,
          ((p.1 : ℝ) - survivalCopula C.measure p.1 (unitInterval.symm p.2)) ^ 2) =
        ∫ p : unitInterval × unitInterval,
          ((p.2 : ℝ) - C (unitInterval.symm p.1) p.2) ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [survivalCopula_def, C.sklarCopula_measure, survival_apply,
        unitInterval.symm_symm, unitInterval.coe_symm_eq]
      ring_nf
    rw [hcongr, integral_prod_unitInterval_symm_fst (fun p ↦ ((p.2 : ℝ) - C p.1 p.2) ^ 2),
      integral_snd_sub_asymPolyCopula_sq]
  rw [hlhs, hrhs]; norm_num

/-- **Counterexample to Theorem 4.1's `(StrictMono, StrictAnti)` formula**: on
`π = Copula.asymPolyCopula.measure` with `φ = id` and `ψ(y) = exp(-y)`, `survCopulaExtropy`
of the pushed-forward law equals `899 / 33600` and differs from Theorem 4.1's printed
`(1 / 4) * ∫ (v - C̄(1 - u, v))^2 du dv` (`= 683 / 25200`). -/
theorem survCopulaExtropy_map_id_exp_neg_asymPolyCopula_ne_swapped :
    let π := Copula.asymPolyCopula.measure
    let φ : ℝ → ℝ := id
    let ψ : ℝ → ℝ := fun y ↦ Real.exp (-y)
    StrictMono φ ∧ StrictAnti ψ ∧ (∀ y : ℝ, 0 < ψ y) ∧
      @survCopulaExtropy (π.map (Prod.map φ ψ)) inferInstance
        (nullSingletonClass_fst_map_prodMap π measurable_id Function.injective_id
          (Real.continuous_exp.comp continuous_neg).measurable)
        (nullSingletonClass_snd_map_prodMap π measurable_id
          (Real.continuous_exp.comp continuous_neg).measurable
          (Real.exp_injective.comp neg_injective)) ≠
      (1 / 4 : ℝ) *
        ∫ p : unitInterval × unitInterval,
          ((p.2 : ℝ) - survivalCopula π (unitInterval.symm p.1) p.2) ^ 2 := by
  let C := Copula.asymPolyCopula
  refine ⟨strictMono_id, strictAnti_exp_neg, fun y ↦ Real.exp_pos (-y), ?_⟩
  have hlhs :
      @survCopulaExtropy (C.measure.map (Prod.map id (fun y : ℝ ↦ Real.exp (-y)))) inferInstance
        (nullSingletonClass_fst_map_prodMap C.measure measurable_id Function.injective_id
          (Real.continuous_exp.comp continuous_neg).measurable)
        (nullSingletonClass_snd_map_prodMap C.measure measurable_id
          (Real.continuous_exp.comp continuous_neg).measurable
          (Real.exp_injective.comp neg_injective)) = 899 / 33600 := by
    rw [survCopulaExtropy_map_prodMap_of_strictMono_strictAnti_eq_sklarIntegral C.measure
        strictMono_id strictAnti_exp_neg,
      C.sklarCopula_measure,
      integral_prod_unitInterval_symm_fst (fun p ↦ ((p.2 : ℝ) - C p.1 p.2) ^ 2),
      integral_snd_sub_asymPolyCopula_sq]
  have hrhs :
      (1 / 4 : ℝ) *
        ∫ p : unitInterval × unitInterval,
          ((p.2 : ℝ) - survivalCopula C.measure (unitInterval.symm p.1) p.2) ^ 2 =
        683 / 25200 := by
    have hcongr :
        (∫ p : unitInterval × unitInterval,
          ((p.2 : ℝ) - survivalCopula C.measure (unitInterval.symm p.1) p.2) ^ 2) =
        ∫ p : unitInterval × unitInterval,
          ((p.1 : ℝ) - C p.1 (unitInterval.symm p.2)) ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [survivalCopula_def, C.sklarCopula_measure, survival_apply,
        unitInterval.symm_symm, unitInterval.coe_symm_eq]
      ring_nf
    rw [hcongr, integral_prod_unitInterval_symm_snd (fun p ↦ ((p.1 : ℝ) - C p.1 p.2) ^ 2),
      integral_fst_sub_asymPolyCopula_sq]
  rw [hlhs, hrhs]; norm_num

/-! ### 3. Radial Symmetry Equality and General Inequality (Remark 4.1) -/

/-- **Remark 4.1 (radial symmetry about a center)**: if `π` is radially symmetric about `a` with
atomless marginals, then `survCopulaExtropy π = cumCopulaExtropy π`. -/
theorem IsRadiallySymmetricAbout.survCopulaExtropy_eq_cumCopulaExtropy {π : Measure (ℝ × ℝ)}
    {a : ℝ × ℝ} [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (h : IsRadiallySymmetricAbout π a) :
    survCopulaExtropy π = cumCopulaExtropy π := by
  rw [survCopulaExtropy_def, Copula.survExtropy_def, h.sklarCopula_survival_eq,
    cumCopulaExtropy_def]

/-- **Remark 4.1 (radial symmetry)**: if `π` is radially symmetric with atomless marginals, then
`survCopulaExtropy π = cumCopulaExtropy π`. -/
theorem IsRadiallySymmetric.survCopulaExtropy_eq_cumCopulaExtropy {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (h : IsRadiallySymmetric π) :
    survCopulaExtropy π = cumCopulaExtropy π := by
  rw [isRadiallySymmetric_iff] at h
  rcases h with ⟨a, ha⟩
  exact ha.survCopulaExtropy_eq_cumCopulaExtropy

namespace Copula

/-- **Remark 4.1 (FGM instance)**: `survExtropy (fgm θ hθ) = cumExtropy (fgm θ hθ)` for all
`θ ∈ [-1, 1]`. -/
theorem survExtropy_fgm_eq_cumExtropy (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    survExtropy (ProbabilityTheory.Copula.fgm θ hθ) =
      cumExtropy (ProbabilityTheory.Copula.fgm θ hθ) :=
  survExtropy_eq_cumExtropy_of_survival_eq (survival_fgm θ hθ)

/-- Exact evaluation `Copula.cumExtropy Copula.asymPolyCopula = 359 / 12600`. -/
theorem cumExtropy_asymPolyCopula : cumExtropy asymPolyCopula = 359 / 12600 := by
  simp only [cumExtropy_def, asymPolyCopula_apply]
  rw [integral_prod_unitInterval_eq_iterated₂
    (f := fun x y : ℝ ↦ (x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) (by fun_prop)]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) =
        (1 / 3 : ℝ) * x ^ 2 + (1 / 12 : ℝ) * x ^ 2 * (1 - x) ^ 2 +
          (1 / 120 : ℝ) * x ^ 2 * (1 - x) ^ 4 := fun x ↦ by
    let a : ℝ := (1 / 2 : ℝ) * x * (1 - x) ^ 2
    have hfun : (fun y : ℝ ↦ (x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) = fun y ↦
        0 + 0 * y + (x + a) ^ 2 * y ^ 2 + (-2 * a * (x + a)) * y ^ 3 +
          a ^ 2 * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
      ext y; dsimp only [a]; ring
    rw [hfun, integral_poly6_zero_one]; dsimp only [a]; ring
  have houter : (fun x : ℝ ↦
      ∫ y in (0 : ℝ)..1, (x * y * (1 + (1 / 2) * (1 - x) ^ 2 * (1 - y))) ^ 2) = fun x ↦
        0 + 0 * x + (1 / 3 + 1 / 12 + 1 / 120) * x ^ 2 +
          (-1 / 6 - 1 / 30) * x ^ 3 + (1 / 12 + 1 / 20) * x ^ 4 +
          (-1 / 30 : ℝ) * x ^ 5 + (1 / 120 : ℝ) * x ^ 6 := by
    ext x; rw [hinner x]; ring
  rw [houter, integral_poly6_zero_one]; norm_num

/-- Exact evaluation `Copula.survExtropy Copula.asymPolyCopula = 323 / 11200`. -/
theorem survExtropy_asymPolyCopula : survExtropy asymPolyCopula = 323 / 11200 := by
  rw [survExtropy_eq_integral]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (x * y + (1 / 2) * x ^ 2 * (1 - x) * y * (1 - y)) ^ 2) =
        (1 / 3 : ℝ) * x ^ 2 + (1 / 12 : ℝ) * x ^ 3 * (1 - x) +
          (1 / 120 : ℝ) * x ^ 4 * (1 - x) ^ 2 := fun x ↦ by
    let a : ℝ := (1 / 2 : ℝ) * x ^ 2 * (1 - x)
    have hfun : (fun y : ℝ ↦ (x * y + (1 / 2) * x ^ 2 * (1 - x) * y * (1 - y)) ^ 2) = fun y ↦
        0 + 0 * y + (x + a) ^ 2 * y ^ 2 + (-2 * a * (x + a)) * y ^ 3 +
          a ^ 2 * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
      ext y; dsimp only [a]; ring
    rw [hfun, integral_poly6_zero_one]; dsimp only [a]; ring
  have houter : (fun x : ℝ ↦
      ∫ y in (0 : ℝ)..1, (x * y + (1 / 2) * x ^ 2 * (1 - x) * y * (1 - y)) ^ 2) = fun x ↦
        0 + 0 * x + (1 / 3 : ℝ) * x ^ 2 + (1 / 12 : ℝ) * x ^ 3 +
          (-1 / 12 + 1 / 120) * x ^ 4 + (-1 / 60 : ℝ) * x ^ 5 + (1 / 120 : ℝ) * x ^ 6 := by
    ext x; rw [hinner x]; ring
  have heq_f : (fun p : unitInterval × unitInterval ↦ (asymPolyCopula.survival p.1 p.2) ^ 2) =
      fun p ↦ ((p.1 : ℝ) * p.2 + (1 / 2) * (p.1 : ℝ) ^ 2 * (1 - p.1) * p.2 * (1 - p.2)) ^ 2 := by
    ext p
    simp only [survival_apply, asymPolyCopula_apply, unitInterval.coe_symm_eq]
    ring_nf
  rw [heq_f, integral_prod_unitInterval_eq_iterated₂
    (f := fun x y : ℝ ↦ (x * y + (1 / 2) * x ^ 2 * (1 - x) * y * (1 - y)) ^ 2) (by fun_prop),
    houter, integral_poly6_zero_one]
  norm_num

/-- **Remark 4.1 (general inequality)**: `survExtropy` and `cumExtropy` differ on
`Copula.asymPolyCopula` (`323 / 11200 ≠ 359 / 12600`). -/
theorem survExtropy_asymPolyCopula_ne_cumExtropy :
    survExtropy asymPolyCopula ≠ cumExtropy asymPolyCopula := by
  rw [survExtropy_asymPolyCopula, cumExtropy_asymPolyCopula]; norm_num

end Copula

/-- Measure-level witness of Remark 4.1: on `Copula.asymPolyCopula.measure`,
`survCopulaExtropy π ≠ cumCopulaExtropy π`. -/
theorem survCopulaExtropy_measure_asymPolyCopula_ne_cumCopulaExtropy :
    survCopulaExtropy Copula.asymPolyCopula.measure ≠
      cumCopulaExtropy Copula.asymPolyCopula.measure := by
  rw [survCopulaExtropy_def, cumCopulaExtropy_def, Copula.asymPolyCopula.sklarCopula_measure]
  exact Copula.survExtropy_asymPolyCopula_ne_cumExtropy

/-! ### 4. Co-Copula Extropy, Table 7, Proposition 4.1, and Example 4.1 -/

namespace Copula

/-- Identity relating `Copula.cumExtropy`, `Copula.dualExtropy`, and `Copula.linearMomentR`:
`J_C(C) = J_{C*}(C) + (1 / 2) ℛ(C) - 7 / 24`. -/
theorem cumExtropy_eq_dualExtropy (C : Copula) :
    cumExtropy C = dualExtropy C + (1 / 2 : ℝ) * linearMomentR C - 7 / 24 := by
  rw [dualExtropy_def, cumExtropy_def, linearMomentR_def]
  have h1 : Integrable (fun p : unitInterval × unitInterval ↦ ((p.1 : ℝ) + p.2) ^ 2) volume :=
    integrable_of_continuous_compact
      (((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).pow 2)
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦
      2 * (((p.1 : ℝ) + p.2) * C p.1 p.2)) volume :=
    (integrable_of_continuous_compact
      (((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).mul C.continuous_uncurry)).const_mul 2
  have h3 : Integrable (fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact (C.continuous_uncurry.pow 2)
  have hexp : (fun p : unitInterval × unitInterval ↦ (C.dual p.1 p.2) ^ 2) =
      fun p ↦ (((p.1 : ℝ) + p.2) ^ 2 - 2 * (((p.1 : ℝ) + p.2) * C p.1 p.2)) + (C p.1 p.2) ^ 2 := by
    ext p; simp only [dual_apply]; ring
  have hsum_sq : (∫ p : unitInterval × unitInterval, ((p.1 : ℝ) + p.2) ^ 2) = 7 / 6 := by
    rw [integral_prod_unitInterval_eq_iterated (F := fun z : ℝ × ℝ ↦ (z.1 + z.2) ^ 2) (by fun_prop)]
    have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (x + y) ^ 2) =
        x ^ 2 + (2 * x) / 2 + 1 / 3 + 0 / 4 + 0 / 5 + 0 / 6 + 0 / 7 := fun x ↦ by
      have hfun : (fun y : ℝ ↦ (x + y) ^ 2) = fun y ↦
          x ^ 2 + (2 * x) * y + 1 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
        ext y; ring
      rw [hfun, integral_poly6_zero_one]
    have houter : (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, (x + y) ^ 2) = fun x ↦
        (1 / 3 : ℝ) + 1 * x + 1 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 := by
      ext x; rw [hinner x]; ring
    rw [houter, integral_poly6_zero_one]; norm_num
  rw [hexp,
    integral_add (f := fun p : unitInterval × unitInterval ↦
        ((p.1 : ℝ) + p.2) ^ 2 - 2 * (((p.1 : ℝ) + p.2) * C p.1 p.2))
      (g := fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2) (h1.sub h2) h3,
    integral_sub (f := fun p : unitInterval × unitInterval ↦ ((p.1 : ℝ) + p.2) ^ 2)
      (g := fun p : unitInterval × unitInterval ↦ 2 * (((p.1 : ℝ) + p.2) * C p.1 p.2)) h1 h2,
    integral_const_mul, hsum_sq]
  ring

/-- **Proposition 4.1 (`\label{prop4.1}`, `\label{eq4.4}`)**:
`J_{C̄}(C) = J_{C̄*}(C) + (1 / 2) ℛ*(C) - 7 / 24` for every bivariate copula `C`. -/
theorem survExtropy_eq_coCopulaExtropy (C : Copula) :
    survExtropy C = coCopulaExtropy C + (1 / 2 : ℝ) * survLinearMomentR C - 7 / 24 := by
  rw [survExtropy_def, coCopulaExtropy_eq_dualExtropy_survival, survLinearMomentR_def]
  exact cumExtropy_eq_dualExtropy C.survival

end Copula

/-- **Proposition 4.1** for a bivariate probability law `π` with atomless marginals:
`survCopulaExtropy π = coCopulaExtropy π + (1 / 2) survLinearMomentR π - 7 / 24`. -/
theorem survCopulaExtropy_eq_coCopulaExtropy (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    survCopulaExtropy π = coCopulaExtropy π + (1 / 2 : ℝ) * survLinearMomentR π - 7 / 24 := by
  rw [survCopulaExtropy_def, coCopulaExtropy_def, survLinearMomentR_def]
  exact Copula.survExtropy_eq_coCopulaExtropy (sklarCopula π)

namespace Copula

/-- Reflection integral representation `J_{C̄*}(C) = (1 / 4) ∫_{[0, 1]^2} (1 - C(u, v))^2 du dv`. -/
theorem coCopulaExtropy_eq_integral_one_sub (C : Copula) :
    coCopulaExtropy C =
      (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (1 - C p.1 p.2) ^ 2 := by
  rw [coCopulaExtropy_def]
  congr 1
  rw [← integral_prod_unitInterval_symm (fun p : unitInterval × unitInterval ↦
    (C.coCopula p.1 p.2) ^ 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [coCopula_apply, unitInterval.symm_symm]

private lemma coCopulaExtropy_eq_moments (C : Copula) :
    coCopulaExtropy C =
      (1 / 4 : ℝ) *
        (1 - 2 * (∫ p : unitInterval × unitInterval, C p.1 p.2) +
          ∫ p : unitInterval × unitInterval, (C p.1 p.2) ^ 2) := by
  rw [coCopulaExtropy_eq_integral_one_sub]
  have h1 : Integrable (fun _ : unitInterval × unitInterval ↦ (1 : ℝ)) volume := integrable_const _
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦ 2 * C p.1 p.2) volume :=
    (integrable_of_continuous_compact C.continuous_uncurry).const_mul 2
  have h3 : Integrable (fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact (C.continuous_uncurry.pow 2)
  have hexp : (fun p : unitInterval × unitInterval ↦ (1 - C p.1 p.2) ^ 2) =
      fun p ↦ ((1 : ℝ) - 2 * C p.1 p.2) + (C p.1 p.2) ^ 2 := by ext p; ring
  have hone : (∫ _ : unitInterval × unitInterval, (1 : ℝ)) = 1 := by
    rw [integral_prod_unitInterval_eq_iterated continuous_const]; simp
  rw [hexp,
    integral_add (f := fun p : unitInterval × unitInterval ↦ (1 : ℝ) - 2 * C p.1 p.2)
      (g := fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2) (h1.sub h2) h3,
    integral_sub (f := fun _ : unitInterval × unitInterval ↦ (1 : ℝ))
      (g := fun p : unitInterval × unitInterval ↦ 2 * C p.1 p.2) h1 h2,
    integral_const_mul, hone]

/-- **Product copula co-copula extropy** (Table 7): `J_{C̄*}(Π) = 11 / 72`. -/
@[simp] theorem coCopulaExtropy_indep :
    coCopulaExtropy ProbabilityTheory.Copula.indep = 11 / 72 := by
  have hind : (∫ p : unitInterval × unitInterval, ProbabilityTheory.Copula.indep p.1 p.2) =
      1 / 4 := by
    simp only [indep_apply]
    rw [integral_prod_unitInterval_eq_iterated₂ (f := fun x y : ℝ ↦ x * y) (by fun_prop)]
    have h1 : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, x * y) = x / 2 := fun x ↦ by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    simp_rw [h1, intervalIntegral.integral_div, integral_id]; norm_num
  have hsq : (∫ p : unitInterval × unitInterval,
      (ProbabilityTheory.Copula.indep p.1 p.2) ^ 2) = 1 / 9 := by
    simp only [indep_apply]
    rw [integral_prod_unitInterval_eq_iterated₂ (f := fun x y : ℝ ↦ (x * y) ^ 2) (by fun_prop)]
    have h1 : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (x * y) ^ 2) = x ^ 2 / 3 := fun x ↦ by
      have hfun : (fun y : ℝ ↦ (x * y) ^ 2) = fun y ↦ x ^ 2 * y ^ 2 := by ext y; ring
      rw [hfun, intervalIntegral.integral_const_mul, integral_pow]; ring
    simp_rw [h1, intervalIntegral.integral_div, integral_pow]; norm_num
  rw [coCopulaExtropy_eq_moments, hind, hsq]; norm_num

/-- **Marshall--Olkin co-copula extropy** (Table 7): exact rational closed form for
`(α, β) ∈ [0, 1]^2 \ {(0, 0)}` (at `(0, 0)`, `coCopulaExtropy indep = 11 / 72`). -/
theorem coCopulaExtropy_marshallOlkin {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hne : (α, β) ≠ (0, 0)) :
    coCopulaExtropy (marshallOlkin α β hα hβ) =
      (1 / 4 : ℝ) *
        (1 - (α + β) / (2 * α + 2 * β - α * β) +
          (α + β) / (3 * (3 * α + 3 * β - 2 * α * β))) := by
  have hd1 : 2 * α + 2 * β - α * β ≠ 0 := by
    have : 0 < α * (2 - β) + 2 * β := by
      rcases eq_or_lt_of_le hα.1 with rfl | hαp
      · have hβp : 0 < β := lt_of_le_of_ne hβ.1 fun h ↦ hne (Prod.ext rfl h.symm)
        linarith
      · nlinarith [hβ.1, hβ.2]
    linarith
  have hd4 : 3 * α + 3 * β - 2 * α * β ≠ 0 := by
    have : 0 < α * (3 - 2 * β) + 3 * β := by
      rcases eq_or_lt_of_le hα.1 with rfl | hαp
      · have hβp : 0 < β := lt_of_le_of_ne hβ.1 fun h ↦ hne (Prod.ext rfl h.symm)
        linarith
      · nlinarith [hβ.1, hβ.2]
    linarith
  rw [coCopulaExtropy_eq_moments, integral_marshallOlkin hα hβ hne,
    integral_sq_marshallOlkin hα hβ hne]
  field_simp [hd1, hd4]

/-- Refutation of Table 7's printed Marshall--Olkin co-copula extropy expression at
`α = β = 1 / 2`. -/
theorem coCopulaExtropy_marshallOlkin_ne_printed :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    coCopulaExtropy (marshallOlkin (1 / 2) (1 / 2) hhalf hhalf) ≠
      (1 / 4 : ℝ) * (1 - 1 / (2 - (1 / 2 : ℝ)) + 1 / (3 * (3 - 2 * (1 / 2)))) := by
  dsimp only
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [coCopulaExtropy_marshallOlkin hhalf hhalf (by norm_num)]
  norm_num

/-- **Cuadras--Augé co-copula extropy**: for all `α ∈ [0, 1]`,
`J_{C̄*}(C_α) = (1 / 4) * (1 - 2 / (4 - α) + 1 / (3 * (3 - α)))`. -/
theorem coCopulaExtropy_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    coCopulaExtropy (cuadrasAuge α hα) =
      (1 / 4 : ℝ) * (1 - 2 / (4 - α) + 1 / (3 * (3 - α))) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · rw [cuadrasAuge_zero, coCopulaExtropy_indep]; norm_num
  · rw [cuadrasAuge_def, coCopulaExtropy_marshallOlkin hα hα
      (fun h ↦ ne_of_gt hα_pos (congrArg Prod.fst h))]
    have h4 : (4 : ℝ) - α ≠ 0 := by linarith [hα.2]
    have h3 : (3 : ℝ) - α ≠ 0 := by linarith [hα.2]
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    have hd1 : 2 * α + 2 * α - α * α = α * (4 - α) := by ring
    have hd3 : 3 * (3 * α + 3 * α - 2 * α * α) = 6 * α * (3 - α) := by ring
    rw [hd1, hd3]
    field_simp [hα_ne, h4, h3]; ring

/-- **Example 4.1 (`\label{eq4.6}`, corrected)**: for the `FGM` copula (`θ ∈ [-1, 1]`),
`ℛ*(C_θ) = (θ + 12) / 36`. -/
theorem survLinearMomentR_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    survLinearMomentR (ProbabilityTheory.Copula.fgm θ hθ) = (θ + 12) / 36 := by
  simp only [survLinearMomentR_def, survival_fgm, linearMomentR_def, fgm_apply]
  rw [integral_prod_unitInterval_eq_iterated₂
    (f := fun x y : ℝ ↦ (x + y) * (x * y + θ * x * y * (1 - x) * (1 - y))) (by fun_prop)]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (x + y) * (x * y + θ * x * y * (1 - x) * (1 - y))) =
        (1 / 2 : ℝ) * x ^ 2 + (1 / 3 : ℝ) * x +
          (θ / 6 : ℝ) * x ^ 2 * (1 - x) + (θ / 12 : ℝ) * x * (1 - x) := fun x ↦ by
    let a : ℝ := θ * x * (1 - x)
    have hfun : (fun y : ℝ ↦ (x + y) * (x * y + θ * x * y * (1 - x) * (1 - y))) = fun y ↦
        0 + x * (x + a) * y + (x + a - x * a) * y ^ 2 + (-a) * y ^ 3 +
          0 * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
      ext y; dsimp only [a]; ring
    rw [hfun, integral_poly6_zero_one]; dsimp only [a]; ring
  have houter : (fun x : ℝ ↦
      ∫ y in (0 : ℝ)..1, (x + y) * (x * y + θ * x * y * (1 - x) * (1 - y))) = fun x ↦
        0 + (1 / 3 + θ / 12) * x + (1 / 2 + θ / 12) * x ^ 2 +
          (-θ / 6 : ℝ) * x ^ 3 + 0 * x ^ 4 + 0 * x ^ 5 + 0 * x ^ 6 := by
    ext x; rw [hinner x]; ring
  rw [houter, integral_poly6_zero_one]; ring

/-- Refutation of Example 4.1's printed expression `(θ + 5) / 36` (`\label{eq4.6}`) at `θ = 0`. -/
theorem survLinearMomentR_fgm_ne_printed :
    let h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    survLinearMomentR (ProbabilityTheory.Copula.fgm 0 h0) ≠ ((0 : ℝ) + 5) / 36 := by
  dsimp only
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [survLinearMomentR_fgm 0 h0]; norm_num

/-- **Example 4.1 (`\label{eq4.7}`, via Proposition 4.1)**: exact co-copula extropy of `FGM` for
`θ ∈ [-1, 1]`. -/
theorem coCopulaExtropy_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    coCopulaExtropy (ProbabilityTheory.Copula.fgm θ hθ) =
      (1 / 4 : ℝ) * (1 / 9 + θ / 72 + θ ^ 2 / 900) - (1 / 2 : ℝ) * ((θ + 12) / 36) + 7 / 24 := by
  linarith [survExtropy_eq_coCopulaExtropy (ProbabilityTheory.Copula.fgm θ hθ),
    survExtropy_fgm θ hθ, survLinearMomentR_fgm θ hθ]

end Copula

/-! ### 5. Concordance Ordering for SCEx (Propositions 4.2–4.3, Examples 4.2–4.3) -/

namespace Copula

/-- **Proposition 4.2 (`\label{prop4.2}`, survival-copula form)**:
`C₁.survival ≤ C₂.survival → Copula.survExtropy C₁ ≤ Copula.survExtropy C₂`. -/
theorem survExtropy_mono_of_survival_le {C₁ C₂ : Copula} (h : C₁.survival ≤ C₂.survival) :
    survExtropy C₁ ≤ survExtropy C₂ := by
  rw [survExtropy_eq_integral, survExtropy_eq_integral]
  have h1 : Integrable (fun p : unitInterval × unitInterval ↦ (C₁.survival p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact (C₁.survival.continuous_uncurry.pow 2)
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦ (C₂.survival p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact (C₂.survival.continuous_uncurry.pow 2)
  refine mul_le_mul_of_nonneg_left (integral_mono h1 h2 fun p ↦ ?_) (by norm_num)
  exact pow_le_pow_left₀ (C₁.survival.nonneg p.1 p.2) (h p.1 p.2) 2

/-- **Proposition 4.2 (`\label{prop4.2}`, concordance-order form)**:
`C₁ ≤ C₂ → Copula.survExtropy C₁ ≤ Copula.survExtropy C₂`. -/
theorem survExtropy_mono {C₁ C₂ : Copula} (h : C₁ ≤ C₂) :
    survExtropy C₁ ≤ survExtropy C₂ := by
  refine survExtropy_mono_of_survival_le ?_
  simpa only [survivalOrderIso_apply] using survivalOrderIso.monotone h

/-- Monotonicity of `Copula.survExtropy` with respect to the concordance order. -/
theorem monotone_survExtropy : Monotone survExtropy := fun _ _ h ↦ survExtropy_mono h

/-- **Example 4.2 (FGM survival concordance monotonicity)**:
`θ₁ ≤ θ₂ → (fgm θ₁ h₁).survival ≤ (fgm θ₂ h₂).survival`. -/
theorem survival_fgm_mono {θ₁ θ₂ : ℝ} {h₁ : θ₁ ∈ Set.Icc (-1 : ℝ) 1}
    {h₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1} (h12 : θ₁ ≤ θ₂) :
    (ProbabilityTheory.Copula.fgm θ₁ h₁).survival ≤
      (ProbabilityTheory.Copula.fgm θ₂ h₂).survival := by
  rw [survival_fgm, survival_fgm]; exact fgm_mono h12

/-- **Example 4.2 (FGM `SCEx` monotonicity)**:
`θ₁ ≤ θ₂ → Copula.survExtropy (fgm θ₁ h₁) ≤ Copula.survExtropy (fgm θ₂ h₂)`. -/
theorem survExtropy_fgm_mono {θ₁ θ₂ : ℝ} {h₁ : θ₁ ∈ Set.Icc (-1 : ℝ) 1}
    {h₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1} (h12 : θ₁ ≤ θ₂) :
    survExtropy (ProbabilityTheory.Copula.fgm θ₁ h₁) ≤
      survExtropy (ProbabilityTheory.Copula.fgm θ₂ h₂) :=
  survExtropy_mono (fgm_mono h12)

/-- **Counterexample to the converse of Proposition 4.2**: `C₁ = fgm 1` and
`C₂ = linearSpearman (1 / 2)` satisfy `survExtropy C₁ ≤ survExtropy C₂`, yet
`¬ C₁.survival ≤ C₂.survival`. -/
theorem exists_survExtropy_le_not_survival_le :
    ∃ C₁ C₂ : Copula, survExtropy C₁ ≤ survExtropy C₂ ∧ ¬ C₁.survival ≤ C₂.survival := by
  let h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨ProbabilityTheory.Copula.fgm 1 h1, linearSpearman (1 / 2) hhalf, ?_, ?_⟩
  · rw [survExtropy_fgm 1 h1, survExtropy_linearSpearman (1 / 2) hhalf]; norm_num
  · intro hle
    let u : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let v : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    have hpt := hle u v
    simp only [survival_fgm, survival_linearSpearman, fgm_apply, linearSpearman_apply,
      u, v] at hpt
    norm_num at hpt

end Copula

/-- **Proposition 4.3 (`\label{prop4.3}`, strict-inequality form)**: on a concordance-ordered
class `𝒢`, `Copula.survExtropy C₁ < Copula.survExtropy C₂` implies `C₁.survival ≤ C₂.survival`. -/
theorem IsConcordanceOrdered.survival_le_of_survExtropy_lt {𝒢 : Set Copula}
    (h𝒢 : IsConcordanceOrdered 𝒢) {C₁ C₂ : Copula} (hC₁ : C₁ ∈ 𝒢) (hC₂ : C₂ ∈ 𝒢)
    (hlt : Copula.survExtropy C₁ < Copula.survExtropy C₂) :
    C₁.survival ≤ C₂.survival := by
  rw [isConcordanceOrdered_iff] at h𝒢
  rcases h𝒢 hC₁ hC₂ with h12 | h21
  · simpa only [survivalOrderIso_apply] using survivalOrderIso.monotone h12
  · exact absurd (Copula.survExtropy_mono h21) (not_le_of_gt hlt)

/-- **Proposition 4.3 (`\label{prop4.3}`, concordance-order conclusion)**: on a
concordance-ordered class `𝒢`, `Copula.survExtropy C₁ < Copula.survExtropy C₂` implies
`C₁ ≤ C₂`. -/
theorem IsConcordanceOrdered.le_of_survExtropy_lt {𝒢 : Set Copula}
    (h𝒢 : IsConcordanceOrdered 𝒢) {C₁ C₂ : Copula} (hC₁ : C₁ ∈ 𝒢) (hC₂ : C₂ ∈ 𝒢)
    (hlt : Copula.survExtropy C₁ < Copula.survExtropy C₂) :
    C₁ ≤ C₂ := by
  simpa only [survivalOrderIso_apply, survival_survival] using
    survivalOrderIso.monotone (h𝒢.survival_le_of_survExtropy_lt hC₁ hC₂ hlt)

/-- **Proposition 4.3 (`\label{prop4.3}`, weak-inequality form)**: on a concordance-ordered class
`𝒢`, `Copula.survExtropy C₁ ≤ Copula.survExtropy C₂` implies `C₁.survival ≤ C₂.survival`. -/
theorem IsConcordanceOrdered.survival_le_of_survExtropy_le {𝒢 : Set Copula}
    (h𝒢 : IsConcordanceOrdered 𝒢) {C₁ C₂ : Copula} (hC₁ : C₁ ∈ 𝒢) (hC₂ : C₂ ∈ 𝒢)
    (hle : Copula.survExtropy C₁ ≤ Copula.survExtropy C₂) :
    C₁.survival ≤ C₂.survival := by
  rw [isConcordanceOrdered_iff] at h𝒢
  rcases h𝒢 hC₁ hC₂ with h12 | h21
  · simpa only [survivalOrderIso_apply] using survivalOrderIso.monotone h12
  · have hsurv21 : C₂.survival ≤ C₁.survival := by
      simpa only [survivalOrderIso_apply] using survivalOrderIso.monotone h21
    have hdiff_cont : Continuous (fun p : unitInterval × unitInterval ↦
        (C₁.survival p.1 p.2) ^ 2 - (C₂.survival p.1 p.2) ^ 2) :=
      (C₁.survival.continuous_uncurry.pow 2).sub (C₂.survival.continuous_uncurry.pow 2)
    have hdiff_nn : ∀ p : unitInterval × unitInterval,
        0 ≤ (C₁.survival p.1 p.2) ^ 2 - (C₂.survival p.1 p.2) ^ 2 := fun p ↦
      sub_nonneg.mpr (pow_le_pow_left₀ (C₂.survival.nonneg p.1 p.2) (hsurv21 p.1 p.2) 2)
    have h1_int : Integrable (fun p : unitInterval × unitInterval ↦
        (C₁.survival p.1 p.2) ^ 2) volume :=
      integrable_of_continuous_compact (C₁.survival.continuous_uncurry.pow 2)
    have h2_int : Integrable (fun p : unitInterval × unitInterval ↦
        (C₂.survival p.1 p.2) ^ 2) volume :=
      integrable_of_continuous_compact (C₂.survival.continuous_uncurry.pow 2)
    have hint_eq : (∫ p : unitInterval × unitInterval,
        ((C₁.survival p.1 p.2) ^ 2 - (C₂.survival p.1 p.2) ^ 2)) = 0 := by
      rw [integral_sub h1_int h2_int]
      have hge := Copula.survExtropy_mono_of_survival_le hsurv21
      rw [Copula.survExtropy_eq_integral, Copula.survExtropy_eq_integral] at hle hge
      linarith
    have hae_zero : (fun p : unitInterval × unitInterval ↦
        (C₁.survival p.1 p.2) ^ 2 - (C₂.survival p.1 p.2) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hdiff_nn
        (integrable_of_continuous_compact hdiff_cont)).mp hint_eq
    have hpos_unit : (volume : Measure unitInterval).IsOpenPosMeasure := by
      refine ⟨fun U hU hne ↦ ?_⟩
      rcases isOpen_induced_iff.mp hU with ⟨W, hW, rfl⟩
      rw [unitInterval.volume_def, Measure.comap_apply _ Subtype.val_injective
        (fun s hs ↦ measurableSet_Icc.subtype_image hs) _
        (hW.preimage continuous_subtype_val).measurableSet]
      obtain ⟨⟨x, hx⟩, hxW⟩ := hne
      have hcl : x ∈ closure (Set.Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]; exact hx
      obtain ⟨y, hyIoo, hyW⟩ := mem_closure_iff.mp hcl W hW hxW
      have hpos : 0 < volume (W ∩ Set.Ioo (0 : ℝ) 1) :=
        (hW.inter isOpen_Ioo).measure_pos volume ⟨y, hyIoo, hyW⟩
      exact ne_of_gt (lt_of_lt_of_le hpos
        (measure_mono fun z hz ↦ ⟨⟨z, Set.Ioo_subset_Icc_self hz.2⟩, hz.1, rfl⟩))
    have heq_all : ∀ p : unitInterval × unitInterval,
        (C₁.survival p.1 p.2) ^ 2 - (C₂.survival p.1 p.2) ^ 2 = 0 := by
      rw [Measure.volume_eq_prod unitInterval unitInterval] at hae_zero
      exact congrFun ((hdiff_cont.ae_eq_iff_eq (volume.prod volume) continuous_const).mp hae_zero)
    intro u v
    have hsq := sub_eq_zero.mp (heq_all (u, v))
    have hle_pt := hsurv21 u v
    have hge_pt : C₁.survival u v ≤ C₂.survival u v := by
      nlinarith [C₁.survival.nonneg u v, C₂.survival.nonneg u v]
    exact hge_pt

/-- **Proposition 4.3 (`\label{prop4.3}`, weak-inequality concordance conclusion)**: on a
concordance-ordered class `𝒢`, `Copula.survExtropy C₁ ≤ Copula.survExtropy C₂` implies
`C₁ ≤ C₂`. -/
theorem IsConcordanceOrdered.le_of_survExtropy_le {𝒢 : Set Copula}
    (h𝒢 : IsConcordanceOrdered 𝒢) {C₁ C₂ : Copula} (hC₁ : C₁ ∈ 𝒢) (hC₂ : C₂ ∈ 𝒢)
    (hle : Copula.survExtropy C₁ ≤ Copula.survExtropy C₂) :
    C₁ ≤ C₂ := by
  simpa only [survivalOrderIso_apply, survival_survival] using
    survivalOrderIso.monotone (h𝒢.survival_le_of_survExtropy_le hC₁ hC₂ hle)

namespace Copula

/-- **Example 4.3 (`\label{eq4.11}`)**: pointwise evaluation of the linear Spearman survival
copula. -/
theorem survival_linearSpearman_apply (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (u v : unitInterval) :
    (linearSpearman α hα).survival u v = (1 - α) * ((u : ℝ) * v) + α * min (u : ℝ) v := by
  rw [survival_linearSpearman, linearSpearman_apply]

/-- **Example 4.3 (`\label{eq4.11}`, upper triangle `u ≤ v`)**:
`(linearSpearman α hα).survival u v = (1 - α) u v + α u`. -/
theorem survival_linearSpearman_of_le (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) {u v : unitInterval}
    (huv : u ≤ v) :
    (linearSpearman α hα).survival u v = (1 - α) * ((u : ℝ) * v) + α * u := by
  rw [survival_linearSpearman_apply, min_eq_left (Subtype.coe_le_coe.mpr huv)]

/-- **Example 4.3 (`\label{eq4.11}`, lower triangle `v ≤ u`)**:
`(linearSpearman α hα).survival u v = (1 - α) u v + α v`. -/
theorem survival_linearSpearman_of_ge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) {u v : unitInterval}
    (hvu : v ≤ u) :
    (linearSpearman α hα).survival u v = (1 - α) * ((u : ℝ) * v) + α * v := by
  rw [survival_linearSpearman_apply, min_eq_right (Subtype.coe_le_coe.mpr hvu)]

/-- Refutation of Example 4.3's printed formula `(1 / 36) * (α ^ 2 + α + 1)` (`\label{eq4.8}`) at
`α = 1`. -/
theorem survExtropy_linearSpearman_ne_printed :
    let h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    survExtropy (linearSpearman 1 h1) ≠ (1 / 36 : ℝ) * ((1 : ℝ) ^ 2 + 1 + 1) := by
  dsimp only
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  rw [survExtropy_linearSpearman 1 h1]; norm_num

/-- **Example 4.3 (`SCEx` ordering equivalence)**: for `α₁, α₂ ∈ [0, 1]`,
`α₁ ≤ α₂ ↔
  Copula.survExtropy (linearSpearman α₁ h₁) ≤ Copula.survExtropy (linearSpearman α₂ h₂)`. -/
theorem survExtropy_linearSpearman_le_iff {α₁ α₂ : ℝ} {h₁ : α₁ ∈ Set.Icc (0 : ℝ) 1}
    {h₂ : α₂ ∈ Set.Icc (0 : ℝ) 1} :
    α₁ ≤ α₂ ↔ survExtropy (linearSpearman α₁ h₁) ≤ survExtropy (linearSpearman α₂ h₂) := by
  rw [survExtropy_linearSpearman α₁ h₁, survExtropy_linearSpearman α₂ h₂]
  have hpos : 0 < α₁ + α₂ + 4 := by linarith [h₁.1, h₂.1]
  have hdiff : (α₂ ^ 2 + 4 * α₂ + 10) / 360 - (α₁ ^ 2 + 4 * α₁ + 10) / 360 =
      (α₂ - α₁) * (α₁ + α₂ + 4) / 360 := by ring
  constructor
  · intro h12
    have hnn : 0 ≤ (α₂ - α₁) * (α₁ + α₂ + 4) / 360 :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr h12) hpos.le) (by norm_num)
    linarith
  · intro hle
    have hnn : 0 ≤ (α₂ - α₁) * (α₁ + α₂ + 4) := by linarith
    have hsub : 0 ≤ α₂ - α₁ := nonneg_of_mul_nonneg_left hnn hpos
    linarith

/-- **Example 4.3 (survival concordance ordering equivalence)**: for `α₁, α₂ ∈ [0, 1]`,
`α₁ ≤ α₂ ↔ (linearSpearman α₁ h₁).survival ≤ (linearSpearman α₂ h₂).survival`. -/
theorem survival_linearSpearman_le_iff {α₁ α₂ : ℝ} {h₁ : α₁ ∈ Set.Icc (0 : ℝ) 1}
    {h₂ : α₂ ∈ Set.Icc (0 : ℝ) 1} :
    α₁ ≤ α₂ ↔ (linearSpearman α₁ h₁).survival ≤ (linearSpearman α₂ h₂).survival := by
  rw [survival_linearSpearman, survival_linearSpearman]
  refine ⟨fun h12 ↦ linearSpearman_mono h12, fun hle ↦ ?_⟩
  exact survExtropy_linearSpearman_le_iff.mpr (survExtropy_mono hle)

end Copula

end Papers.arxiv_2311_08061

end

end
