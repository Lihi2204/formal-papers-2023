module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Mikhail V. Inyakin,
   "Properties of moments of density for nonlocal mean field game equations with a quadratic cost
   function", arXiv:2301.07076, https://arxiv.org/abs/2301.07076. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2301.07076/README.md.
-/

public import Papers.arxiv_2301_07076.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Papers.arxiv_2301_07076.FourierKFFP
import Papers.arxiv_2301_07076.MomentODEs
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Moments from Characteristic Functions for Nonlocal Mean Field Games

Formalization of Section 4 (Lemma 2 `\label{T1E}`, `\label{T1V}`) of Olga S. Rozanova and
Mikhail V. Inyakin, *Properties of moments of density for nonlocal mean field game equations with a
quadratic cost function* (`arXiv:2301.07076`, `main.tex`,
lines 252–280), establishing Fréchet-derivative and Laplacian formulas at zero frequency for
probability measures, jump densities, `fundCharFun`, and `solCharFun`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2301.07076»`:

- **Characteristic-function moments at zero (`Measure` and `IsJumpDensity`)**:
  `hasFDerivAt_measureMfgFourier_zero`, `fderiv_measureMfgFourier_zero`,
  `laplacian_measureMfgFourier_zero`, `variance_eq_neg_laplacian_sub_norm_sq_measureMfgFourier`,
  `memLp_id_two_jumpMeasure_of_isJumpDensity`, `integral_id_jumpMeasure`,
  `integral_norm_sq_jumpMeasure`, `fderiv_mfgFourier_zero_of_isJumpDensity`,
  `laplacian_mfgFourier_zero_of_isJumpDensity`.
- **Moment extraction for `fundCharFun` and `solCharFun` (Section 4, Lemma 2)**:
  `hasFDerivAt_fundCharFun_zero`, `fderiv_fundCharFun_zero`, `laplacian_fundCharFun_zero`,
  `fundVar_eq_neg_laplacian_sub_norm_sq_fundCharFun`, `hasFDerivAt_solCharFun_zero`,
  `fderiv_solCharFun_zero`, `solVar_eq_neg_laplacian_sub_norm_sq_solCharFun`,
  `fderiv_solCharFun_zero_jumpMeasure`,
  `solVar_eq_neg_laplacian_sub_norm_sq_solCharFun_jumpMeasure`.

## Source correspondence

- `main.tex`, Section 4 (lines 252–280, Lemma 2, `\label{T1E}`,
  `\label{T1V}`): `fderiv_fundCharFun_zero`,
  `fundVar_eq_neg_laplacian_sub_norm_sq_fundCharFun`, `fderiv_solCharFun_zero`,
  `solVar_eq_neg_laplacian_sub_norm_sq_solCharFun`, `fderiv_solCharFun_zero_jumpMeasure`,
  `solVar_eq_neg_laplacian_sub_norm_sq_solCharFun_jumpMeasure`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07076

open Filter MeasureTheory InnerProductSpace Laplacian
open scoped Gradient FourierTransform Topology


section MeasureMoments

private lemma memLp_id_one_of_two {n : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ₀] (hμ₀ : MemLp id 2 μ₀) : MemLp id 1 μ₀ :=
  hμ₀.mono_exponent one_le_two

private lemma integrable_id_of_memLp_one {n : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₀ : MemLp id 1 μ₀) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) μ₀ :=
  memLp_one_iff_integrable.mp hμ₀

private lemma integrable_norm_sq_of_memLp_two {n : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₀ : MemLp id 2 μ₀) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) μ₀ :=
  (memLp_two_iff_integrable_sq_norm hμ₀.aestronglyMeasurable).mp hμ₀

private lemma integral_inner_eq {n : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₀ : MemLp id 1 μ₀) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ⟪x, v⟫_ℝ ∂μ₀ = ⟪∫ x, x ∂μ₀, v⟫_ℝ := by
  have hL := (innerSL ℝ v).integral_comp_comm (integrable_id_of_memLp_one hμ₀)
  simp only [innerSL_apply_apply] at hL
  have hcongr : ∫ x, ⟪x, v⟫_ℝ ∂μ₀ = ∫ x, ⟪v, x⟫_ℝ ∂μ₀ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (real_inner_comm x v).symm)
  rw [hcongr, hL, real_inner_comm]

/-- First Fréchet derivative of `measureMfgFourier μ₀` at `0`: `HasFDerivAt (measureMfgFourier μ₀)`
with derivative `(-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ (∫ x, x ∂μ₀))`. -/
theorem hasFDerivAt_measureMfgFourier_zero {n : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ₀] (hμ₀ : MemLp id 1 μ₀) :
    HasFDerivAt (measureMfgFourier μ₀)
      ((-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ (∫ x, x ∂μ₀))) 0 := by
  have hμ₀' : MemLp id (1 : ℕ) μ₀ := by simpa using hμ₀
  have hcd : ContDiff ℝ 1 (MeasureTheory.charFun μ₀) :=
    MeasureTheory.contDiff_charFun hμ₀'
  have hcf : HasFDerivAt (MeasureTheory.charFun μ₀)
      (fderiv ℝ (MeasureTheory.charFun μ₀) 0) 0 :=
    (hcd.differentiable (by decide) 0).hasFDerivAt
  let negL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hneg : HasFDerivAt (⇑negL) negL 0 := negL.hasFDerivAt
  have hcomp_fun : measureMfgFourier μ₀ = (MeasureTheory.charFun μ₀) ∘ ⇑negL :=
    funext fun ω ↦ measureMfgFourier_apply μ₀ ω
  have hcf' : HasFDerivAt (MeasureTheory.charFun μ₀)
      (fderiv ℝ (MeasureTheory.charFun μ₀) 0) (negL 0) := by
    simpa [negL] using hcf
  have hcomp : HasFDerivAt (measureMfgFourier μ₀)
      ((fderiv ℝ (MeasureTheory.charFun μ₀) 0).comp negL) 0 := by
    rw [hcomp_fun]
    exact hcf'.comp 0 hneg
  refine hcomp.congr_fderiv ?_
  ext v
  have h1 := MeasureTheory.iteratedFDeriv_charFun (n := 1) (t := 0) (μ := μ₀) hμ₀' ![v]
  rw [iteratedFDeriv_one_apply] at h1
  simp only [pow_one, Fin.prod_univ_one, Matrix.cons_val_zero, inner_zero_right,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h1
  have hint_c : (∫ y, (⟪y, v⟫_ℝ : ℂ) ∂μ₀) = ((∫ y, ⟪y, v⟫_ℝ ∂μ₀ : ℝ) : ℂ) := integral_ofReal
  simp only [negL, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg, smul_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  rw [h1, hint_c, integral_inner_eq hμ₀ v, real_inner_comm v]
  ring

/-- First Fréchet derivative formula `Complex.I * fderiv ℝ (measureMfgFourier μ₀) 0 v =
⟪∫ x, x ∂μ₀, v⟫_ℝ` for a finite measure with finite first moment. -/
theorem fderiv_measureMfgFourier_zero {n : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ₀] (hμ₀ : MemLp id 1 μ₀) (v : EuclideanSpace ℝ (Fin n)) :
    Complex.I * fderiv ℝ (measureMfgFourier μ₀) 0 v = (⟪∫ x, x ∂μ₀, v⟫_ℝ : ℂ) := by
  rw [(hasFDerivAt_measureMfgFourier_zero hμ₀).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_comm v]
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- Second iterated Fréchet derivative of `measureMfgFourier μ₀` at `0`. -/
private lemma iteratedFDeriv_two_measureMfgFourier_zero {n : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ₀] (hμ₀ : MemLp id 2 μ₀)
    (v w : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 (measureMfgFourier μ₀) 0 ![v, w] =
      -((∫ x, ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ ∂μ₀ : ℝ) : ℂ) := by
  have hμ₀' : MemLp id (2 : ℕ) μ₀ := by simpa using hμ₀
  have hcd : ContDiff ℝ 2 (MeasureTheory.charFun μ₀) := MeasureTheory.contDiff_charFun hμ₀'
  have hcomp_eq : measureMfgFourier μ₀ =
      (MeasureTheory.charFun μ₀) ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
    ext ω; simp [measureMfgFourier_apply]
  rw [hcomp_eq, ContinuousLinearMap.iteratedFDeriv_comp_right _ hcd 0 le_rfl]
  simp only [neg_apply, ContinuousLinearMap.id_apply, neg_zero]
  change iteratedFDeriv ℝ 2 (MeasureTheory.charFun μ₀) 0 (fun i : Fin 2 ↦ -(![v, w] i)) = _
  have heven : iteratedFDeriv ℝ 2 (MeasureTheory.charFun μ₀) 0 (fun i : Fin 2 ↦ -(![v, w] i)) =
      iteratedFDeriv ℝ 2 (MeasureTheory.charFun μ₀) 0 ![v, w] := by
    have hsmul : (fun i : Fin 2 ↦ -(![v, w] i)) = fun i ↦ (-1 : ℝ) • ![v, w] i := by
      ext i; simp
    rw [hsmul, ContinuousMultilinearMap.map_smul_univ]
    simp
  rw [heven, MeasureTheory.iteratedFDeriv_charFun (n := 2) (t := 0) (μ := μ₀) hμ₀' ![v, w]]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_zero_right,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Complex.I_sq]
  have hint_c : (∫ y, ((⟪y, v⟫_ℝ * ⟪y, w⟫_ℝ : ℝ) : ℂ) ∂μ₀) =
      ((∫ y, ⟪y, v⟫_ℝ * ⟪y, w⟫_ℝ ∂μ₀ : ℝ) : ℂ) := integral_ofReal
  rw [hint_c]
  ring

/-- Laplacian of `measureMfgFourier μ₀` at `0`:
`Δ (measureMfgFourier μ₀) 0 = -((∫ x, ‖x‖ ^ 2 ∂μ₀ : ℝ) : ℂ)`. -/
theorem laplacian_measureMfgFourier_zero {n : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ₀] (hμ₀ : MemLp id 2 μ₀) :
    Δ (measureMfgFourier μ₀) 0 = -((∫ x, ‖x‖ ^ 2 ∂μ₀ : ℝ) : ℂ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hint_sq : ∀ i : Fin n,
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, b i⟫_ℝ ^ 2) μ₀ := by
    intro i
    refine (integrable_norm_sq_of_memLp_two hμ₀).mono
      (((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hle : |⟪x, b i⟫_ℝ| ≤ ‖x‖ := by
      simpa [b.orthonormal.norm_eq_one i] using abs_real_inner_le_norm x (b i)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  have hterm : ∀ i : Fin n,
      iteratedFDeriv ℝ 2 (measureMfgFourier μ₀) 0 ![b i, b i] =
        -((∫ x, ⟪x, b i⟫_ℝ ^ 2 ∂μ₀ : ℝ) : ℂ) := fun i ↦ by
    rw [iteratedFDeriv_two_measureMfgFourier_zero hμ₀]
    simp only [sq]
  simp_rw [hterm, Finset.sum_neg_distrib, ← Complex.ofReal_sum,
    ← integral_finsetSum _ fun i _ ↦ hint_sq i]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact b.sum_sq_inner_left x

/-- For a probability measure `μ₀` with `MemLp id 2 μ₀`, the total trace variance
`∫ x, ‖x - ∫ y, y ∂μ₀‖ ^ 2 ∂μ₀` equals `-Δ (measureMfgFourier μ₀) 0 - ‖∫ x, x ∂μ₀‖ ^ 2`. -/
theorem variance_eq_neg_laplacian_sub_norm_sq_measureMfgFourier {n : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ₀]
    (hμ₀ : MemLp id 2 μ₀) :
    ((∫ x, ‖x - ∫ y, y ∂μ₀‖ ^ 2 ∂μ₀ : ℝ) : ℂ) =
      -Δ (measureMfgFourier μ₀) 0 - (‖∫ x, x ∂μ₀‖ ^ 2 : ℂ) := by
  let E₀ : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂μ₀
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) μ₀ :=
    integrable_id_of_memLp_one (memLp_id_one_of_two hμ₀)
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) μ₀ :=
    integrable_norm_sq_of_memLp_two hμ₀
  have hinner : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪x, E₀⟫_ℝ) μ₀ := by
    have hi := ((innerSL ℝ E₀).integrable_comp h1).const_mul 2
    refine hi.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [real_inner_comm]
  have hint_sub : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 - 2 * ⟪x, E₀⟫_ℝ) μ₀ :=
    h2.sub hinner
  have hexp : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - E₀‖ ^ 2) =
      fun x ↦ (‖x‖ ^ 2 - 2 * ⟪x, E₀⟫_ℝ) + ‖E₀‖ ^ 2 := by
    ext x; rw [norm_sub_sq_real]
  have hvar_eq : ∫ x, ‖x - E₀‖ ^ 2 ∂μ₀ = (∫ x, ‖x‖ ^ 2 ∂μ₀) - ‖E₀‖ ^ 2 := by
    rw [hexp, integral_add hint_sub (integrable_const (‖E₀‖ ^ 2)), integral_sub h2 hinner,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_inner_eq (memLp_id_one_of_two hμ₀) E₀, real_inner_self_eq_norm_sq]
    ring
  rw [laplacian_measureMfgFourier_zero hμ₀, hvar_eq]
  push_cast; ring

/-- Any jump probability density `p` induces a `jumpMeasure p` with finite second moment
`MemLp id 2 (jumpMeasure p)`. -/
theorem memLp_id_two_jumpMeasure_of_isJumpDensity {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : MemLp id 2 (jumpMeasure p) := by
  have hmeas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (p z)) volume :=
    hp.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hsq : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) (jumpMeasure p) := by
    rw [jumpMeasure_def, integrable_withDensity_iff_integrable_smul₀' hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hp.integrable_norm_sq_mul.congr (Filter.Eventually.of_forall fun z ↦ by
      simp [ENNReal.toReal_ofReal (hp.nonneg z), smul_eq_mul, mul_comm])
  exact (memLp_two_iff_integrable_sq_norm
    (continuous_id.aestronglyMeasurable (μ := jumpMeasure p))).2 hsq

/-- Expectation of the identity under `jumpMeasure p` equals `jumpFirstMoment p`. -/
theorem integral_id_jumpMeasure {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : ∫ z, z ∂jumpMeasure p = jumpFirstMoment p := by
  have hmeas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (p z)) volume :=
    hp.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [jumpMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), jumpFirstMoment_eq_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    simp [ENNReal.toReal_ofReal (hp.nonneg z)])

/-- Second moment of `jumpMeasure p` equals `jumpSecondMoment p`. -/
theorem integral_norm_sq_jumpMeasure {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : ∫ z, ‖z‖ ^ 2 ∂jumpMeasure p = jumpSecondMoment p := by
  have hmeas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (p z)) volume :=
    hp.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [jumpMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), jumpSecondMoment_eq_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    simp [ENNReal.toReal_ofReal (hp.nonneg z), smul_eq_mul, mul_comm])

/-- First derivative of `mfgFourier p` at `0` for any jump density `p`:
`fderiv ℝ (mfgFourier p) 0 v = -Complex.I * (⟪jumpFirstMoment p, v⟫_ℝ : ℂ)`. -/
theorem fderiv_mfgFourier_zero_of_isJumpDensity {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (mfgFourier p) 0 v = -Complex.I * (⟪jumpFirstMoment p, v⟫_ℝ : ℂ) := by
  have _ := isProbabilityMeasure_jumpMeasure hp
  have h2 := memLp_id_two_jumpMeasure_of_isJumpDensity hp
  have h1 := memLp_id_one_of_two h2
  have hfun : mfgFourier p = measureMfgFourier (jumpMeasure p) :=
    funext fun ω ↦ mfgFourier_eq_measureMfgFourier_jumpMeasure hp ω
  have hfd := fderiv_measureMfgFourier_zero h1 v
  rw [← hfun, integral_id_jumpMeasure hp] at hfd
  have hmul := congrArg (fun z ↦ -Complex.I * z) hfd
  have hleft : -Complex.I * (Complex.I * fderiv ℝ (mfgFourier p) 0 v) =
      fderiv ℝ (mfgFourier p) 0 v := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [hleft] at hmul
  exact hmul

/-- Laplacian of `mfgFourier p` at `0` for any jump density `p`:
`Δ (mfgFourier p) 0 = -(jumpSecondMoment p : ℂ)`. -/
theorem laplacian_mfgFourier_zero_of_isJumpDensity {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) :
    Δ (mfgFourier p) 0 = -(jumpSecondMoment p : ℂ) := by
  have _ := isProbabilityMeasure_jumpMeasure hp
  have h2 := memLp_id_two_jumpMeasure_of_isJumpDensity hp
  have hfun : mfgFourier p = measureMfgFourier (jumpMeasure p) :=
    funext fun ω ↦ mfgFourier_eq_measureMfgFourier_jumpMeasure hp ω
  rw [hfun, laplacian_measureMfgFourier_zero h2, integral_norm_sq_jumpMeasure hp]

end MeasureMoments

/-! ### 2. Lemma 2 (`\label{T1E}`, `\label{T1V}`): Moment extraction -/

section Lemma2Moments

private def complexInnerCLM {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ u)

private lemma complexInnerCLM_map_add {n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n)) :
    complexInnerCLM (u₁ + u₂) = complexInnerCLM u₁ + complexInnerCLM u₂ := by
  ext w; simp [complexInnerCLM]

private lemma complexInnerCLM_map_smul {n : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    complexInnerCLM (r • u) = r • complexInnerCLM u := by
  ext w; simp [complexInnerCLM, Complex.real_smul]; ring

private def complexInnerCLML {n : ℕ} :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := complexInnerCLM
      map_add' := complexInnerCLM_map_add
      map_smul' := complexInnerCLM_map_smul }
    1
    fun u ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, complexInnerCLM, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact abs_real_inner_le_norm u w

private lemma hasFDerivAt_complex_norm_sq {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 : ℂ))
      (Complex.ofRealCLM ∘L (2 • innerSL ℝ r)) r := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp r (hasStrictFDerivAt_norm_sq r).hasFDerivAt
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [Complex.ofRealCLM_apply]

private lemma fderiv_mfgSymbol_zero {n : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p) (δ lam η : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (mfgSymbol B p δ lam η) 0 v =
      Complex.I * (⟪B η + lam • jumpFirstMoment p, v⟫_ℝ : ℂ) := by
  have h1 : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin n) ↦ (δ ^ 2 / 2 : ℂ) * (‖r‖ ^ 2 : ℂ))
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) 0 := by
    refine ((hasFDerivAt_complex_norm_sq (0 : EuclideanSpace ℝ (Fin n))).const_mul
      (δ ^ 2 / 2 : ℂ)).congr_fderiv ?_
    ext w; simp
  have h2 : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin n) ↦ Complex.I * (⟪B η, r⟫_ℝ : ℂ))
      (Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η))) 0 := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η))
    rw [show (fun r : EuclideanSpace ℝ (Fin n) ↦ Complex.I * (⟪B η, r⟫_ℝ : ℂ)) = ⇑L from
      funext fun r ↦ by simp [L]]
    exact L.hasFDerivAt
  have h3 : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin n) ↦ (mfgFourier p r - 1) * (lam : ℂ))
      ((lam : ℂ) • fderiv ℝ (mfgFourier p) 0) 0 :=
    (((hp.differentiable_mfgFourier 0).hasFDerivAt.sub_const 1).mul_const (lam : ℂ)).congr_fderiv
      (by ext w; simp)
  have hsym : mfgSymbol B p δ lam η = (fun r ↦ (δ ^ 2 / 2 : ℂ) * (‖r‖ ^ 2 : ℂ)) +
      (fun r ↦ Complex.I * (⟪B η, r⟫_ℝ : ℂ)) -
      (fun r ↦ (mfgFourier p r - 1) * (lam : ℂ)) :=
    funext fun r ↦ mfgSymbol_apply B p δ lam η r
  rw [hsym, ((h1.add h2).sub h3).fderiv]
  simp only [zero_add, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
    fderiv_mfgFourier_zero_of_isJumpDensity hp v, inner_add_left, real_inner_smul_left]
  push_cast; ring

/-- First Fréchet derivative of `fundCharFun A B p δ lam t` at `0`:
`HasFDerivAt (fundCharFun A B p δ lam t)` with derivative
`(-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ (fundMean A B p lam t))`. -/
theorem hasFDerivAt_fundCharFun_zero {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) (ht : t ∈ Set.Icc 0 T) :
    HasFDerivAt (fundCharFun A B p δ lam t)
      ((-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ (fundMean A B p lam t))) 0 := by
  have hf := hasFDerivAt_fundCharFun (δ := δ) (lam := lam) hA hB hp ht 0
  rw [fundCharFun_zero_right A B hp δ lam t] at hf
  refine hf.congr_fderiv ?_
  ext v
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset h0 ht
  have hR : ContinuousOn (fun η ↦ riccatiExponent A t η) (Set.Icc 0 T) :=
    continuousOn_riccatiExponent_right hA ht
  have hint_c : IntervalIntegrable (fun η ↦ Real.exp (2 * riccatiExponent A t η) •
      fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η 0)) volume 0 t := by
    have hcont : ContinuousOn (fun η ↦ Real.exp (2 * riccatiExponent A t η) •
        fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η 0)) (Set.Icc 0 T) := by
      have hfn : Set.EqOn
          (fun η ↦ Real.exp (2 * riccatiExponent A t η) •
            fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η 0))
          (fun η ↦ Real.exp (2 * riccatiExponent A t η) •
            complexInnerCLML (B η + lam • jumpFirstMoment p)) (Set.Icc 0 T) := fun η _ ↦
        congrArg (Real.exp (2 * riccatiExponent A t η) • ·) (by
          ext w
          simp only [riccatiExponent_apply, charFlow_apply, smul_zero, complexInnerCLML,
            complexInnerCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
            smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
            innerSL_apply_apply, smul_eq_mul,
            fderiv_mfgSymbol_zero B hp δ lam η w, inner_add_left, real_inner_smul_left])
      refine ContinuousOn.congr ?_ hfn
      exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hR)).smul
        (complexInnerCLML.continuous.comp_continuousOn (hB.add continuousOn_const))
    exact (hcont.mono hsub).intervalIntegrable
  have hint_r : IntervalIntegrable (fun η ↦ Real.exp (2 * riccatiExponent A t η) •
      (B η + lam • jumpFirstMoment p)) volume 0 t :=
    (((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hR)).smul
      (hB.add continuousOn_const)).mono hsub).intervalIntegrable
  have heval := ((ContinuousLinearMap.apply ℝ ℂ v).intervalIntegral_comp_comm hint_c).symm
  simp only [ContinuousLinearMap.apply_apply, smul_apply] at heval
  simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, neg_one_smul]
  rw [heval]
  have hcongr : ∫ η in (0 : ℝ)..t, Real.exp (2 * riccatiExponent A t η) •
      fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η 0) v =
      Complex.I * ((⟪fundMean A B p lam t, v⟫_ℝ : ℝ) : ℂ) := by
    have hcomm : ⟪fundMean A B p lam t, v⟫_ℝ =
        ⟪v, ∫ η in (0 : ℝ)..t, Real.exp (2 * riccatiExponent A t η) •
          (B η + lam • jumpFirstMoment p)⟫_ℝ := by
      rw [fundMean_apply, real_inner_comm]
    have hinner := (innerSL ℝ v).intervalIntegral_comp_comm hint_r
    simp only [innerSL_apply_apply] at hinner
    rw [hcomm, ← hinner]
    have hint_inner : IntervalIntegrable (fun η ↦
        ⟪v, Real.exp (2 * riccatiExponent A t η) • (B η + lam • jumpFirstMoment p)⟫_ℝ)
        volume 0 t :=
      ((continuousOn_const.inner
        ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hR)).smul
          (hB.add continuousOn_const))).mono hsub).intervalIntegrable
    rw [show ((∫ η in (0 : ℝ)..t,
          ⟪v, Real.exp (2 * riccatiExponent A t η) • (B η + lam • jumpFirstMoment p)⟫_ℝ : ℝ) : ℂ) =
        ∫ η in (0 : ℝ)..t,
          (⟪v, Real.exp (2 * riccatiExponent A t η) • (B η + lam • jumpFirstMoment p)⟫_ℝ : ℂ) from
      (Complex.ofRealCLM.intervalIntegral_comp_comm hint_inner).symm,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    simp only [charFlow_apply, smul_zero, fderiv_mfgSymbol_zero B hp δ lam η v,
      Complex.real_smul]
    rw [real_inner_comm v, real_inner_smul_right]
    push_cast; ring
  rw [hcongr, real_inner_comm v]
  ring

/-- First Fréchet derivative of the fundamental characteristic function at zero frequency:
`Complex.I * fderiv ℝ (fundCharFun A B p δ lam t) 0 v = (⟪fundMean A B p lam t, v⟫_ℝ : ℂ)`. -/
theorem fderiv_fundCharFun_zero {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) (ht : t ∈ Set.Icc 0 T) (v : EuclideanSpace ℝ (Fin n)) :
    Complex.I * fderiv ℝ (fundCharFun A B p δ lam t) 0 v =
      (⟪fundMean A B p lam t, v⟫_ℝ : ℂ) := by
  rw [(hasFDerivAt_fundCharFun_zero hA hB hp ht).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_comm v]
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

private lemma fderiv_mfgSymbol_eq {n : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p) (δ lam η : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (mfgSymbol B p δ lam η) r =
      (δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ r) +
        Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η)) -
        (lam : ℂ) • fderiv ℝ (mfgFourier p) r := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (δ ^ 2 / 2 : ℂ) * (‖y‖ ^ 2 : ℂ))
      ((δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ r)) r := by
    refine ((hasFDerivAt_complex_norm_sq r).const_mul (δ ^ 2 / 2 : ℂ)).congr_fderiv ?_
    ext v; simp; ring
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Complex.I * (⟪B η, y⟫_ℝ : ℂ))
      (Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η))) r := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η))
    rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ Complex.I * (⟪B η, y⟫_ℝ : ℂ)) = ⇑L from
      funext fun y ↦ by simp [L]]
    exact L.hasFDerivAt
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (mfgFourier p y - 1) * (lam : ℂ))
      ((lam : ℂ) • fderiv ℝ (mfgFourier p) r) r :=
    (((hp.differentiable_mfgFourier r).hasFDerivAt.sub_const 1).mul_const (lam : ℂ)).congr_fderiv
      (by ext v; simp)
  have hsym : mfgSymbol B p δ lam η = (fun y ↦ (δ ^ 2 / 2 : ℂ) * (‖y‖ ^ 2 : ℂ)) +
      (fun y ↦ Complex.I * (⟪B η, y⟫_ℝ : ℂ)) -
      (fun y ↦ (mfgFourier p y - 1) * (lam : ℂ)) :=
    funext fun y ↦ mfgSymbol_apply B p δ lam η y
  rw [hsym, ((h1.add h2).sub h3).fderiv]

private lemma hasFDerivAt_fderiv_mfgSymbol {n : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p) (δ lam η : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ fderiv ℝ (mfgSymbol B p δ lam η) y)
      (((δ ^ 2 : ℂ) • (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) ℝ ℂ
          Complex.ofRealCLM ∘L innerSL ℝ)) -
        ((lam : ℂ) • fderiv ℝ (fderiv ℝ (mfgFourier p)) r))
      r := by
  have hfn : (fun y ↦ fderiv ℝ (mfgSymbol B p δ lam η) y) =
      (fun y ↦ (δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ y)) +
        (fun _ ↦ Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η))) -
        (fun y ↦ (lam : ℂ) • fderiv ℝ (mfgFourier p) y) :=
    funext (fderiv_mfgSymbol_eq B hp δ lam η)
  rw [hfn]
  let E := EuclideanSpace ℝ (Fin n)
  let post := ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM
  let L₁ : E →L[ℝ] (E →L[ℝ] ℂ) := (δ ^ 2 : ℂ) • (post ∘L innerSL ℝ)
  have h1 : HasFDerivAt (fun y ↦ (δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ y)) L₁ r := by
    rw [show (fun y ↦ (δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ y)) = ⇑L₁ from
      funext fun y ↦ rfl]
    exact L₁.hasFDerivAt
  have h2 : HasFDerivAt (fun _ : E ↦ Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η)))
      (0 : E →L[ℝ] (E →L[ℝ] ℂ)) r :=
    hasFDerivAt_const (E := E) (Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η))) r
  have h3_diff : DifferentiableAt ℝ (fderiv ℝ (mfgFourier p)) r :=
    (hp.contDiff_mfgFourier.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero r
  have h3 : HasFDerivAt (fun y : E ↦ (lam : ℂ) • fderiv ℝ (mfgFourier p) y)
      ((lam : ℂ) • fderiv ℝ (fderiv ℝ (mfgFourier p)) r) r :=
    h3_diff.hasFDerivAt.const_smul (lam : ℂ)
  refine ((h1.add h2).sub h3).congr_fderiv ?_
  dsimp only [L₁, post, E]
  simp

private lemma continuousOn_charFlow_prod {n : ℕ} {A : ℝ → ℝ} {T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ charFlow A t q.2 q.1)
      (Set.univ ×ˢ Set.Icc 0 T) := by
  have hR : ContinuousOn (fun η ↦ riccatiExponent A t η) (Set.Icc 0 T) :=
    continuousOn_riccatiExponent_right hA ht
  have hexp : ContinuousOn (fun η ↦ Real.exp (2 * riccatiExponent A t η)) (Set.Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hR)
  exact (hexp.comp continuousOn_snd
    (fun _ (hq : _ ∈ Set.univ ×ˢ Set.Icc 0 T) ↦ hq.2)).smul continuousOn_fst

private lemma continuousOn_symbol_deriv_apply {n : ℕ} {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (v : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (Real.exp (2 * riccatiExponent A t q.2) : ℂ) *
        fderiv ℝ (mfgSymbol B p δ lam q.2) (charFlow A t q.2 q.1) v)
      (Set.univ ×ˢ Set.uIcc 0 t) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset h0 ht
  have hq_sub : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      q ∈ Set.univ ×ˢ Set.uIcc 0 t → q.2 ∈ Set.Icc 0 T := fun _ hq ↦ hsub hq.2
  have hcf := (continuousOn_charFlow_prod (n := n) hA ht).mono (Set.prod_mono_right hsub)
  have hR := continuousOn_riccatiExponent_right hA ht
  have hexp := (Real.continuous_exp.comp_continuousOn
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Icc 0 T)).mul hR)).comp
    continuousOn_snd hq_sub
  have h1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (δ ^ 2 : ℂ) * (⟪charFlow A t q.2 q.1, v⟫_ℝ : ℂ)) (Set.univ ×ˢ Set.uIcc 0 t) :=
    (Complex.continuous_ofReal.comp_continuousOn (hcf.inner continuousOn_const)).const_mul _
  have h2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Complex.I * (⟪B q.2, v⟫_ℝ : ℂ)) (Set.univ ×ˢ Set.uIcc 0 t) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((hB.comp continuousOn_snd hq_sub).inner continuousOn_const)).const_mul _
  have h3 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (lam : ℂ) * fderiv ℝ (mfgFourier p) (charFlow A t q.2 q.1) v)
      (Set.univ ×ˢ Set.uIcc 0 t) :=
    (((ContinuousLinearMap.apply ℝ ℂ v).continuous.comp
      (hp.contDiff_mfgFourier.continuous_fderiv (by decide))).comp_continuousOn hcf).const_mul _
  refine (Complex.continuous_ofReal.comp_continuousOn hexp).mul (((h1.add h2).sub h3).congr ?_)
  intro q _
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [fderiv_mfgSymbol_eq B hp δ lam q.2 (charFlow A t q.2 q.1)]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]

private lemma hasFDerivAt_symbol_deriv_apply {n : ℕ} (A : ℝ → ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin n)) {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p)
    (δ lam t η : ℝ) (v ω : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ (Real.exp (2 * riccatiExponent A t η) : ℂ) *
        fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η y) v)
      (Real.exp (4 * riccatiExponent A t η) •
        ((δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ v) -
          (lam : ℂ) • (fderiv ℝ (fderiv ℝ (mfgFourier p)) (charFlow A t η ω)).flip v))
      ω := by
  let L_cf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Real.exp (2 * riccatiExponent A t η) • ContinuousLinearMap.id ℝ _
  have hcf_d : HasFDerivAt (fun y ↦ charFlow A t η y) L_cf ω := by
    rw [show (fun y ↦ charFlow A t η y) = ⇑L_cf from funext fun y ↦ by simp [L_cf, charFlow_apply]]
    exact L_cf.hasFDerivAt
  have hsym_d := ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (charFlow A t η ω)
    (hasFDerivAt_fderiv_mfgSymbol B hp δ lam η (charFlow A t η ω))).comp ω hcf_d
  refine (hsym_d.const_mul (Real.exp (2 * riccatiExponent A t η) : ℂ)).congr_fderiv ?_
  ext w
  simp only [L_cf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    sub_apply, smul_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, ContinuousLinearMap.compL_apply]
  have h_lin : ∀ a : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ (fderiv ℝ (mfgFourier p)) (charFlow A t η ω))
        (Real.exp (2 * riccatiExponent A t η) • a) v =
      Real.exp (2 * riccatiExponent A t η) •
        ((fderiv ℝ (fderiv ℝ (mfgFourier p)) (charFlow A t η ω)) a v) := fun a ↦ by
    rw [map_smul, smul_apply]
  rw [h_lin w]
  change (Real.exp (2 * riccatiExponent A t η) : ℂ) *
      ((δ ^ 2 : ℂ) * (⟪Real.exp (2 * riccatiExponent A t η) • w, v⟫_ℝ : ℂ) -
        (lam : ℂ) * (Real.exp (2 * riccatiExponent A t η) •
          ((fderiv ℝ (fderiv ℝ (mfgFourier p)) (charFlow A t η ω) w) v))) =
      Real.exp (4 * riccatiExponent A t η) •
        ((δ ^ 2 : ℂ) * (⟪v, w⟫_ℝ : ℂ) -
          (lam : ℂ) * (fderiv ℝ (fderiv ℝ (mfgFourier p)) (charFlow A t η ω) w) v)
  rw [real_inner_smul_left, real_inner_comm v w]
  simp only [Complex.real_smul]
  have h4 : Real.exp (4 * riccatiExponent A t η) =
      Real.exp (2 * riccatiExponent A t η) * Real.exp (2 * riccatiExponent A t η) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h4]
  push_cast; ring

private lemma continuousOn_symbol_hessian_apply {n : ℕ} {A : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p) (δ lam : ℝ) {T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) (v : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.exp (4 * riccatiExponent A t q.2) •
        ((δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ v) -
          (lam : ℂ) • (fderiv ℝ (fderiv ℝ (mfgFourier p)) (charFlow A t q.2 q.1)).flip v))
      (Set.univ ×ˢ Set.uIcc 0 t) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset h0 ht
  have hcf := (continuousOn_charFlow_prod (n := n) hA ht).mono (Set.prod_mono_right hsub)
  have hR := continuousOn_riccatiExponent_right hA ht
  have h4 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.exp (4 * riccatiExponent A t q.2)) (Set.univ ×ˢ Set.uIcc 0 t) :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (4 : ℝ)) (Set.Icc 0 T)).mul hR)).comp
      continuousOn_snd (fun _ (hq : _ ∈ Set.univ ×ˢ Set.uIcc 0 t) ↦ hsub hq.2)
  let E := EuclideanSpace ℝ (Fin n)
  let Φ : (E →L[ℝ] (E →L[ℝ] ℂ)) →L[ℝ] (E →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℂ) ℂ) (ContinuousLinearMap.apply ℝ ℂ v)
  have hff_cont : Continuous (fun r : E ↦
      (fderiv ℝ (fderiv ℝ (mfgFourier p)) r).flip v) := by
    have heq : (fun r : E ↦ (fderiv ℝ (fderiv ℝ (mfgFourier p)) r).flip v) =
        fun r ↦ Φ (fderiv ℝ (fderiv ℝ (mfgFourier p)) r) := by
      ext r w; simp [Φ]
    rw [heq]
    exact Φ.continuous.comp
      ((hp.contDiff_mfgFourier.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
  have hconst : ContinuousOn (fun _ : E × ℝ ↦
      (δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ v)) (Set.univ ×ˢ Set.uIcc 0 t) :=
    continuousOn_const
  exact h4.smul (hconst.sub ((hff_cont.comp_continuousOn hcf).const_smul (lam : ℂ)))

private lemma hasDerivAt_fderiv_fundCharFun_apply {n : ℕ} {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (v : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun ω ↦ fderiv ℝ (fundCharFun A B p δ lam t) ω v)
      (((-Complex.I * (⟪fundMean A B p lam t, v⟫_ℝ : ℂ)) •
          ((-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ (fundMean A B p lam t)))) -
        (∫ η in (0 : ℝ)..t, Real.exp (4 * riccatiExponent A t η) •
          ((δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ v) -
            (lam : ℂ) • (fderiv ℝ (fderiv ℝ (mfgFourier p)) 0).flip v)))
      0 := by
  let u := fundCharFun A B p δ lam t
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℂ := fun ω η ↦
    (Real.exp (2 * riccatiExponent A t η) : ℂ) *
      fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η ω) v
  let F' : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) := fun ω η ↦
    Real.exp (4 * riccatiExponent A t η) •
      ((δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ v) -
        (lam : ℂ) • (fderiv ℝ (fderiv ℝ (mfgFourier p)) (charFlow A t η ω)).flip v)
  let ψ : EuclideanSpace ℝ (Fin n) → ℂ := fun ω ↦ ∫ η in (0 : ℝ)..t, F ω η
  have hψ_deriv : HasFDerivAt ψ (∫ η in (0 : ℝ)..t, F' 0 η) 0 := by
    have hD_cont : ContinuousOn (Function.uncurry F') (Set.univ ×ˢ Set.uIcc 0 t) :=
      continuousOn_symbol_hessian_apply hp δ lam hA ht v
    have hD_fderiv : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ (fun y ↦ F y x.2) x.1) (Set.univ ×ˢ Set.uIcc 0 t) :=
      hD_cont.congr fun q _ ↦
        (hasFDerivAt_symbol_deriv_apply A B hp δ lam t q.2 v q.1).fderiv
    have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (a := 0) (b := t)
      (f := F) (μ := volume) (x₀ := (0 : EuclideanSpace ℝ (Fin n))) Filter.univ_mem
      (continuousOn_symbol_deriv_apply hA hB hp ht v)
      (fun η _ ω _ ↦
        (hasFDerivAt_symbol_deriv_apply A B hp δ lam t η
          v ω).differentiableAt.differentiableWithinAt)
      hD_fderiv
    exact h.congr_fderiv (intervalIntegral.integral_congr fun η _ ↦
      (hasFDerivAt_symbol_deriv_apply A B hp δ lam t η v 0).fderiv)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset h0 ht
  have hR_cont : ContinuousOn (fun η ↦ riccatiExponent A t η) (Set.Icc 0 T) :=
    continuousOn_riccatiExponent_right hA ht
  have hexp_cont : ContinuousOn (fun η ↦ Real.exp (2 * riccatiExponent A t η)) (Set.Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hR_cont)
  have hu_fd : ∀ ω, fderiv ℝ u ω v = -(u ω) * ψ ω := fun ω ↦ by
    have hω := (hasFDerivAt_fundCharFun (δ := δ) (lam := lam) hA hB hp ht ω).fderiv
    have hint_ω : IntervalIntegrable (fun η ↦ Real.exp (2 * riccatiExponent A t η) •
        fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η ω)) volume 0 t := by
      have hcont : ContinuousOn (fun η ↦ Real.exp (2 * riccatiExponent A t η) •
          fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η ω)) (Set.Icc 0 T) := by
        have h1 : ContinuousOn (fun η ↦
            (δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ (charFlow A t η ω))) (Set.Icc 0 T) :=
          ((ContinuousLinearMap.compL ℝ _ ℝ ℂ Complex.ofRealCLM ∘L
            innerSL ℝ).continuous.comp_continuousOn
            (hexp_cont.smul continuousOn_const)).const_smul (δ ^ 2 : ℂ)
        have h2 : ContinuousOn (fun η ↦
            Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η))) (Set.Icc 0 T) :=
          (complexInnerCLML.continuous.comp_continuousOn hB).congr fun η _ ↦ rfl
        have h3 : ContinuousOn (fun η ↦
            (lam : ℂ) • fderiv ℝ (mfgFourier p) (charFlow A t η ω)) (Set.Icc 0 T) :=
          ((hp.contDiff_mfgFourier.continuous_fderiv (by decide)).comp_continuousOn
            (hexp_cont.smul continuousOn_const)).const_smul (lam : ℂ)
        refine hexp_cont.smul (((h1.add h2).sub h3).congr fun η _ ↦ ?_)
        exact fderiv_mfgSymbol_eq B hp δ lam η (charFlow A t η ω)
      exact (hcont.mono hsub).intervalIntegrable
    have hev := ((ContinuousLinearMap.apply ℝ ℂ v).intervalIntegral_comp_comm hint_ω).symm
    simp only [ContinuousLinearMap.apply_apply, smul_apply, Complex.real_smul] at hev
    rw [hω, smul_apply, smul_eq_mul, hev]
  have hfn_eq : (fun ω ↦ fderiv ℝ u ω v) = fun ω ↦ -(u ω) * ψ ω := funext hu_fd
  have hu0 : u 0 = 1 := fundCharFun_zero_right A B hp δ lam t
  have hu0_d : HasFDerivAt (fun ω ↦ -(u ω))
      (-((-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ (fundMean A B p lam t)))) 0 :=
    (hasFDerivAt_fundCharFun_zero hA hB hp ht).neg
  have hψ0 : ψ 0 = Complex.I * (⟪fundMean A B p lam t, v⟫_ℝ : ℂ) := by
    have hfd := (hasFDerivAt_fundCharFun_zero (δ := δ) (lam := lam) hA hB hp ht).fderiv
    have hfdv := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ ↦ L v) hfd
    rw [hu_fd 0, hu0] at hfdv
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul, neg_one_mul] at hfdv
    linear_combination -hfdv
  rw [hfn_eq]
  refine (hu0_d.mul hψ_deriv).congr_fderiv ?_
  ext w
  rw [hu0, hψ0]
  simp only [F', charFlow_apply, smul_zero, add_apply, neg_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_comm v, real_inner_comm w]
  ring

private lemma differentiableAt_fderiv_fundCharFun_zero {n : ℕ} {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    DifferentiableAt ℝ (fderiv ℝ (fundCharFun A B p δ lam t)) 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hrecon : fderiv ℝ (fundCharFun A B p δ lam t) =
      fun ω ↦ ∑ i : Fin n, (fderiv ℝ (fundCharFun A B p δ lam t) ω (b i)) •
        (Complex.ofRealCLM ∘L innerSL ℝ (b i)) := by
    ext ω v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Complex.real_smul, mul_comm]
  rw [hrecon]
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  exact (hasDerivAt_fderiv_fundCharFun_apply hA hB hp ht (b i)).differentiableAt.smul_const _

/-- Laplacian of `fundCharFun A B p δ lam t` at `0`: `Δ (fundCharFun A B p δ lam t) 0 =
-(‖fundMean A B p lam t‖ ^ 2 : ℂ) - (fundVar A p δ lam t : ℂ)`. -/
theorem laplacian_fundCharFun_zero {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) (ht : t ∈ Set.Icc 0 T) :
    Δ (fundCharFun A B p δ lam t) 0 =
      -(‖fundMean A B p lam t‖ ^ 2 : ℂ) - (fundVar A p δ lam t : ℂ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    (differentiableAt_fderiv_fundCharFun_zero hA hB hp ht)]
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ (fundCharFun A B p δ lam t) y (b i)) 0 (b i) =
        -((⟪fundMean A B p lam t, b i⟫_ℝ ^ 2 : ℝ) : ℂ) -
          ((∫ η in (0 : ℝ)..t, Real.exp (4 * riccatiExponent A t η) : ℝ) : ℂ) *
            ((δ ^ 2 : ℂ) - (lam : ℂ) * fderiv ℝ (fderiv ℝ (mfgFourier p)) 0 (b i) (b i)) := by
    intro i
    rw [(hasDerivAt_fderiv_fundCharFun_apply hA hB hp ht (b i)).fderiv]
    have hint_raw := intervalIntegrable_exp_four_mul_riccatiExponent hA ht
    have hint_i : IntervalIntegrable (fun η ↦ Real.exp (4 * riccatiExponent A t η) •
        ((δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ (b i)) -
          (lam : ℂ) • (fderiv ℝ (fderiv ℝ (mfgFourier p)) 0).flip (b i))) volume 0 t :=
      ⟨hint_raw.1.smul_const _, hint_raw.2.smul_const _⟩
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
    have hev := ((ContinuousLinearMap.apply ℝ ℂ (b i)).intervalIntegral_comp_comm hint_i).symm
    simp only [ContinuousLinearMap.apply_apply] at hev
    rw [hev]
    have hconst_int : ∫ η in (0 : ℝ)..t, (Real.exp (4 * riccatiExponent A t η) •
        ((δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ (b i)) -
          (lam : ℂ) • (fderiv ℝ (fderiv ℝ (mfgFourier p)) 0).flip (b i))) (b i) =
        ((∫ η in (0 : ℝ)..t, Real.exp (4 * riccatiExponent A t η) : ℝ) : ℂ) *
          ((δ ^ 2 : ℂ) - (lam : ℂ) * fderiv ℝ (fderiv ℝ (mfgFourier p)) 0 (b i) (b i)) := by
      have hcongr : ∀ η, (Real.exp (4 * riccatiExponent A t η) •
          ((δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ (b i)) -
            (lam : ℂ) • (fderiv ℝ (fderiv ℝ (mfgFourier p)) 0).flip (b i))) (b i) =
          (Real.exp (4 * riccatiExponent A t η) : ℂ) *
            ((δ ^ 2 : ℂ) - (lam : ℂ) * fderiv ℝ (fderiv ℝ (mfgFourier p)) 0 (b i) (b i)) := by
        intro η
        simp [sub_apply, smul_apply, b.orthonormal.norm_eq_one i, Complex.real_smul]
      simp_rw [hcongr, intervalIntegral.integral_mul_const]
      congr 1
      simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.intervalIntegral_comp_comm hint_raw
    rw [hconst_int]
    push_cast
    have hsqI : (-Complex.I * (⟪fundMean A B p lam t, b i⟫_ℝ : ℂ)) *
        (-Complex.I * (⟪fundMean A B p lam t, b i⟫_ℝ : ℂ)) =
        -(⟪fundMean A B p lam t, b i⟫_ℝ : ℂ) ^ 2 := by
      rw [show (-Complex.I * (⟪fundMean A B p lam t, b i⟫_ℝ : ℂ)) *
          (-Complex.I * (⟪fundMean A B p lam t, b i⟫_ℝ : ℂ)) =
          Complex.I ^ 2 * (⟪fundMean A B p lam t, b i⟫_ℝ : ℂ) ^ 2 by ring, Complex.I_sq]
      ring
    rw [hsqI]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hmean_sum : ∑ i : Fin n, ⟪fundMean A B p lam t, b i⟫_ℝ ^ 2 =
      ‖fundMean A B p lam t‖ ^ 2 :=
    b.sum_sq_inner_left (fundMean A B p lam t)
  have hΔp : ∑ i : Fin n, fderiv ℝ (fderiv ℝ (mfgFourier p)) 0 (b i) (b i) =
      -(jumpSecondMoment p : ℂ) := by
    rw [← laplacian_mfgFourier_zero_of_isJumpDensity hp,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    simp_rw [iteratedFDeriv_two_apply]
    simp
  rw [hmean_sum, hΔp, fundVar_apply]
  push_cast; ring

/-- Fundamental variance formula at zero frequency: for `A` and `B` continuous on `Set.Icc 0 T`,
a jump density `p`, and `t ∈ Set.Icc 0 T`, `(fundVar A p δ lam t : ℂ)` equals
`-Δ (fundCharFun A B p δ lam t) 0 - (‖fundMean A B p lam t‖ ^ 2 : ℂ)`. -/
theorem fundVar_eq_neg_laplacian_sub_norm_sq_fundCharFun {n : ℕ} {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) (ht : t ∈ Set.Icc 0 T) :
    (fundVar A p δ lam t : ℂ) =
      -Δ (fundCharFun A B p δ lam t) 0 - (‖fundMean A B p lam t‖ ^ 2 : ℂ) := by
  rw [laplacian_fundCharFun_zero hA hB hp ht]
  ring

/-- First Fréchet derivative of `solCharFun A B p δ lam μ₀ t` at `0` with derivative
`(-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ (solMean A B p lam (∫ x, x ∂μ₀) t))`. -/
theorem hasFDerivAt_solCharFun_zero {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T t : ℝ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ₀] (hμ₀ : MemLp id 1 μ₀)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) (ht : t ∈ Set.Icc 0 T) :
    HasFDerivAt (solCharFun A B p δ lam μ₀ t)
      ((-Complex.I) • (Complex.ofRealCLM ∘L
        innerSL ℝ (solMean A B p lam (∫ x, x ∂μ₀) t))) 0 := by
  have hfun : solCharFun A B p δ lam μ₀ t =
      fun ω ↦ fundCharFun A B p δ lam t ω * measureMfgFourier μ₀ (charFlow A t 0 ω) :=
    funext fun ω ↦ solCharFun_apply A B p δ lam μ₀ t ω
  have hf1 := hasFDerivAt_fundCharFun_zero (δ := δ) (lam := lam) hA hB hp ht
  let L_cf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Real.exp (2 * riccatiExponent A t 0) • ContinuousLinearMap.id ℝ _
  have hf2_flow : HasFDerivAt (⇑L_cf) L_cf 0 := L_cf.hasFDerivAt
  have hf2' : HasFDerivAt (measureMfgFourier μ₀)
      ((-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ (∫ x, x ∂μ₀))) (L_cf 0) := by
    simpa [L_cf] using hasFDerivAt_measureMfgFourier_zero hμ₀
  have hf2 : HasFDerivAt (fun ω ↦ measureMfgFourier μ₀ (charFlow A t 0 ω))
      (((-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ (∫ x, x ∂μ₀))).comp L_cf) 0 := by
    have hcomp_eq : (fun ω ↦ measureMfgFourier μ₀ (charFlow A t 0 ω)) =
        (measureMfgFourier μ₀) ∘ ⇑L_cf := funext fun ω ↦ by simp [L_cf, charFlow_apply]
    rw [hcomp_eq]
    exact hf2'.comp 0 hf2_flow
  have hprod := hf1.mul hf2
  rw [fundCharFun_zero_right A B hp δ lam t, show charFlow A t 0 0 = 0 by simp,
    measureMfgFourier_zero μ₀, one_smul, one_smul] at hprod
  rw [hfun]
  refine hprod.congr_fderiv ?_
  ext v
  simp only [L_cf, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
    solMean_apply]
  rw [real_inner_smul_right, inner_add_left, real_inner_smul_left]
  push_cast; ring

/-- Directional first moment formula from `solCharFun A B p δ lam μ₀ t` at zero frequency: for a
probability measure `μ₀` with `MemLp id 1 μ₀`, continuous `A` and `B` on `Set.Icc 0 T`, a jump
density `p`, `t ∈ Set.Icc 0 T`, and `v`, `Complex.I * fderiv ℝ (solCharFun A B p δ lam μ₀ t) 0 v`
equals `(⟪solMean A B p lam (∫ x, x ∂μ₀) t, v⟫_ℝ : ℂ)`. -/
theorem fderiv_solCharFun_zero {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T t : ℝ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ₀] (hμ₀ : MemLp id 1 μ₀)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) (ht : t ∈ Set.Icc 0 T) (v : EuclideanSpace ℝ (Fin n)) :
    Complex.I * fderiv ℝ (solCharFun A B p δ lam μ₀ t) 0 v =
      (⟪solMean A B p lam (∫ x, x ∂μ₀) t, v⟫_ℝ : ℂ) := by
  rw [(hasFDerivAt_solCharFun_zero hμ₀ hA hB hp ht).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_comm v]
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- Total trace variance formula from `solCharFun A B p δ lam μ₀ t` at zero frequency: for a
probability measure `μ₀` with `MemLp id 2 μ₀`, continuous `A` and `B` on `Set.Icc 0 T`, a jump
density `p`, and `t ∈ Set.Icc 0 T`,
`(solVar A p δ lam (∫ x, ‖x - ∫ y, y ∂μ₀‖ ^ 2 ∂μ₀) t : ℂ)` equals
`-Δ (solCharFun A B p δ lam μ₀ t) 0 - (‖solMean A B p lam (∫ x, x ∂μ₀) t‖ ^ 2 : ℂ)`. -/
theorem solVar_eq_neg_laplacian_sub_norm_sq_solCharFun {n : ℕ} {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T t : ℝ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ₀] (hμ₀ : MemLp id 2 μ₀)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) (ht : t ∈ Set.Icc 0 T) :
    (solVar A p δ lam (∫ x, ‖x - ∫ y, y ∂μ₀‖ ^ 2 ∂μ₀) t : ℂ) =
      -Δ (solCharFun A B p δ lam μ₀ t) 0 -
        (‖solMean A B p lam (∫ x, x ∂μ₀) t‖ ^ 2 : ℂ) := by
  let E₀ : EuclideanSpace ℝ (Fin n) := ∫ x, x ∂μ₀
  let V₀ : ℝ := ∫ x, ‖x - E₀‖ ^ 2 ∂μ₀
  let u : EuclideanSpace ℝ (Fin n) → ℂ := fundCharFun A B p δ lam t
  let w : EuclideanSpace ℝ (Fin n) → ℂ := fun ω ↦ measureMfgFourier μ₀ (charFlow A t 0 ω)
  let c : ℝ := Real.exp (2 * riccatiExponent A t 0)
  have hu1 : HasFDerivAt u
      ((-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ (fundMean A B p lam t))) 0 :=
    hasFDerivAt_fundCharFun_zero hA hB hp ht
  have hfd_u : ∀ ω, DifferentiableAt ℝ u ω := fun ω ↦
    (hasFDerivAt_fundCharFun hA hB hp ht ω).differentiableAt
  have hμ₀_2 : MemLp id (2 : ℕ) μ₀ := by simpa using hμ₀
  let L_cf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hw_comp : w = (measureMfgFourier μ₀) ∘ ⇑L_cf := by
    ext ω; simp [w, L_cf, charFlow_apply, c]
  have hw_cd : ContDiff ℝ 2 w := by
    rw [hw_comp]
    exact (contDiff_measureMfgFourier hμ₀_2).comp L_cf.contDiff
  have hfd_w : ∀ ω, DifferentiableAt ℝ w ω := fun ω ↦ hw_cd.differentiable (by decide) ω
  have hprod_eq : fderiv ℝ (solCharFun A B p δ lam μ₀ t) =
      fun ω ↦ u ω • fderiv ℝ w ω + w ω • fderiv ℝ u ω := funext fun ω ↦ by
    have hfn : solCharFun A B p δ lam μ₀ t = fun y ↦ u y * w y :=
      funext fun y ↦ solCharFun_apply A B p δ lam μ₀ t y
    rw [hfn]
    exact ((hfd_u ω).hasFDerivAt.mul (hfd_w ω).hasFDerivAt).fderiv
  have hu0 : u 0 = 1 := fundCharFun_zero_right A B hp δ lam t
  have hw0 : w 0 = 1 := by simp [w, charFlow_apply]
  have hfd_u2 : DifferentiableAt ℝ (fderiv ℝ u) 0 :=
    differentiableAt_fderiv_fundCharFun_zero hA hB hp ht
  have hfd_w2 : DifferentiableAt ℝ (fderiv ℝ w) 0 :=
    (hw_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero 0
  have hdiff_sol : DifferentiableAt ℝ (fderiv ℝ (solCharFun A B p δ lam μ₀ t)) 0 := by
    rw [hprod_eq]
    exact ((hfd_u 0).smul hfd_w2).add ((hfd_w 0).smul hfd_u2)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ (solCharFun A B p δ lam μ₀ t) y (b i)) 0 (b i) =
        fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) 0 (b i) +
          2 * (fderiv ℝ u 0 (b i) * fderiv ℝ w 0 (b i)) +
          fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) 0 (b i) := fun i ↦ by
    have hfn : (fun y ↦ fderiv ℝ (solCharFun A B p δ lam μ₀ t) y (b i)) =
        (u * fun y ↦ fderiv ℝ w y (b i)) + (w * fun y ↦ fderiv ℝ u y (b i)) := by
      ext y; rw [hprod_eq]; simp [smul_eq_mul]
    have hwi : HasFDerivAt (fun y ↦ fderiv ℝ w y (b i))
        (fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) 0) 0 :=
      (((ContinuousLinearMap.apply ℝ ℂ (b i)).hasFDerivAt.comp 0
        hfd_w2.hasFDerivAt)).differentiableAt.hasFDerivAt
    have hui : HasFDerivAt (fun y ↦ fderiv ℝ u y (b i))
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) 0) 0 :=
      (((ContinuousLinearMap.apply ℝ ℂ (b i)).hasFDerivAt.comp 0
        hfd_u2.hasFDerivAt)).differentiableAt.hasFDerivAt
    have hd := ((hfd_u 0).hasFDerivAt.mul hwi).add ((hfd_w 0).hasFDerivAt.mul hui)
    have hfn' : (fun y ↦ fderiv ℝ (solCharFun A B p δ lam μ₀ t) y (b i)) =
        (u * fun y ↦ fderiv ℝ w y (b i)) + (w * fun y ↦ fderiv ℝ u y (b i)) := hfn
    rw [hfn', hd.fderiv]
    simp only [add_apply, smul_apply, hu0, hw0, one_smul, smul_eq_mul]
    ring
  have hΔ_uw : Δ (solCharFun A B p δ lam μ₀ t) 0 =
      Δ u 0 + Δ w 0 + 2 * ∑ i : Fin n, fderiv ℝ u 0 (b i) * fderiv ℝ w 0 (b i) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff_sol,
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_u2,
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_w2]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hΔ_w : Δ w 0 = -(c ^ 2 : ℂ) * ((∫ x, ‖x‖ ^ 2 ∂μ₀ : ℝ) : ℂ) := by
    have hmcd : ContDiff ℝ 2 (measureMfgFourier μ₀) := contDiff_measureMfgFourier hμ₀_2
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    have hterm_w : ∀ i : Fin n,
        iteratedFDeriv ℝ 2 w 0 ![b i, b i] =
          (c ^ 2 : ℂ) * iteratedFDeriv ℝ 2 (measureMfgFourier μ₀) 0 ![b i, b i] := fun i ↦ by
      rw [hw_comp, ContinuousLinearMap.iteratedFDeriv_comp_right _ hmcd 0 le_rfl]
      simp only [L_cf, smul_apply, ContinuousLinearMap.id_apply, smul_zero]
      change iteratedFDeriv ℝ 2 (measureMfgFourier μ₀) 0 (fun j : Fin 2 ↦ c • ![b i, b i] j) = _
      rw [ContinuousMultilinearMap.map_smul_univ]
      simp [Complex.real_smul, pow_two]
    simp_rw [hterm_w, ← Finset.mul_sum]
    rw [← congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (measureMfgFourier μ₀) b) 0, laplacian_measureMfgFourier_zero hμ₀]
    ring
  have hΔ_u : Δ u 0 = -(‖fundMean A B p lam t‖ ^ 2 : ℂ) - (fundVar A p δ lam t : ℂ) :=
    laplacian_fundCharFun_zero hA hB hp ht
  have hcross : ∑ i : Fin n, fderiv ℝ u 0 (b i) * fderiv ℝ w 0 (b i) =
      -((⟪fundMean A B p lam t, c • E₀⟫_ℝ : ℝ) : ℂ) := by
    have hw_fderiv : ∀ i, fderiv ℝ w 0 (b i) = -Complex.I * (⟪b i, c • E₀⟫_ℝ : ℂ) := fun i ↦ by
      have hf2' : HasFDerivAt (measureMfgFourier μ₀)
          ((-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ E₀)) (L_cf 0) := by
        simpa [L_cf] using hasFDerivAt_measureMfgFourier_zero (memLp_id_one_of_two hμ₀)
      have hf2 : HasFDerivAt w
          (((-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ E₀)).comp L_cf) 0 := by
        rw [hw_comp]
        exact hf2'.comp 0 L_cf.hasFDerivAt
      rw [hf2.fderiv]
      simp only [L_cf, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_right,
        real_inner_comm (b i) E₀]
    have hu_fderiv : ∀ i, fderiv ℝ u 0 (b i) = -Complex.I * (⟪fundMean A B p lam t, b i⟫_ℝ : ℂ) :=
      fun i ↦ by
        rw [hu1.fderiv]
        simp [Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm (b i)]
    have hterm_c : ∀ i : Fin n, fderiv ℝ u 0 (b i) * fderiv ℝ w 0 (b i) =
        -((⟪fundMean A B p lam t, b i⟫_ℝ * ⟪b i, c • E₀⟫_ℝ : ℝ) : ℂ) := fun i ↦ by
      rw [hu_fderiv i, hw_fderiv i]
      push_cast
      rw [show (-Complex.I * (⟪fundMean A B p lam t, b i⟫_ℝ : ℂ)) *
          (-Complex.I * (⟪b i, c • E₀⟫_ℝ : ℂ)) =
          Complex.I * Complex.I *
            ((⟪fundMean A B p lam t, b i⟫_ℝ : ℂ) * (⟪b i, c • E₀⟫_ℝ : ℂ)) by ring,
        Complex.I_mul_I]
      ring
    simp_rw [hterm_c, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
    congr 2
    exact b.sum_inner_mul_inner (fundMean A B p lam t) (c • E₀)
  have hV₀_eq : ((∫ x, ‖x‖ ^ 2 ∂μ₀ : ℝ) : ℂ) = (V₀ : ℂ) + (‖E₀‖ ^ 2 : ℂ) := by
    have hv := variance_eq_neg_laplacian_sub_norm_sq_measureMfgFourier hμ₀
    rw [laplacian_measureMfgFourier_zero hμ₀] at hv
    simp only [neg_neg] at hv
    change (V₀ : ℂ) = ((∫ x, ‖x‖ ^ 2 ∂μ₀ : ℝ) : ℂ) - (‖E₀‖ ^ 2 : ℂ) at hv
    linear_combination -hv
  rw [hΔ_uw, hΔ_u, hΔ_w, hcross, hV₀_eq]
  change (solVar A p δ lam V₀ t : ℂ) =
    -(-(‖fundMean A B p lam t‖ ^ 2 : ℂ) - (fundVar A p δ lam t : ℂ) +
      -(c ^ 2 : ℂ) * ((V₀ : ℂ) + (‖E₀‖ ^ 2 : ℂ)) +
      2 * -((⟪fundMean A B p lam t, c • E₀⟫_ℝ : ℝ) : ℂ)) -
      (‖solMean A B p lam E₀ t‖ ^ 2 : ℂ)
  have hnorm : ((‖fundMean A B p lam t + Real.exp (2 * riccatiExponent A t 0) • E₀‖ : ℂ) ^ 2) =
      ((‖fundMean A B p lam t‖ ^ 2 +
        2 * ⟪fundMean A B p lam t, Real.exp (2 * riccatiExponent A t 0) • E₀⟫_ℝ +
        (Real.exp (2 * riccatiExponent A t 0) * ‖E₀‖) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  rw [solMean_apply, solVar_apply, hnorm]
  have h4c : c ^ 2 = Real.exp (4 * riccatiExponent A t 0) := by
    dsimp only [c]; rw [← Real.exp_nat_mul]; congr 1; ring
  have h2c : Real.exp (2 * riccatiExponent A t 0) = c := rfl
  rw [h2c]
  push_cast
  simp only [mul_pow, ← Complex.ofReal_pow, h4c]
  push_cast; ring

/-- Directional first moment formula for `solCharFun` with initial measure `jumpMeasure m₀`:
for `m₀` and `p` satisfying `IsJumpDensity`, continuous `A` and `B` on `Set.Icc 0 T`,
`t ∈ Set.Icc 0 T`, and `v`, `Complex.I * fderiv ℝ (solCharFun A B p δ lam (jumpMeasure m₀) t) 0 v`
equals `(⟪solMean A B p lam (jumpFirstMoment m₀) t, v⟫_ℝ : ℂ)`. -/
theorem fderiv_solCharFun_zero_jumpMeasure {n : ℕ} {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p m₀ : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T t : ℝ}
    (hm₀ : IsJumpDensity m₀) (hA : ContinuousOn A (Set.Icc 0 T))
    (hB : ContinuousOn B (Set.Icc 0 T)) (hp : IsJumpDensity p) (ht : t ∈ Set.Icc 0 T)
    (v : EuclideanSpace ℝ (Fin n)) :
    Complex.I * fderiv ℝ (solCharFun A B p δ lam (jumpMeasure m₀) t) 0 v =
      (⟪solMean A B p lam (jumpFirstMoment m₀) t, v⟫_ℝ : ℂ) := by
  have _ := isProbabilityMeasure_jumpMeasure hm₀
  have h1 := memLp_id_one_of_two (memLp_id_two_jumpMeasure_of_isJumpDensity hm₀)
  have hfd := fderiv_solCharFun_zero (δ := δ) (lam := lam) h1 hA hB hp ht v
  rwa [integral_id_jumpMeasure hm₀] at hfd

/-- Total trace variance formula for `solCharFun` with initial measure `jumpMeasure m₀`: for
`m₀` and `p` satisfying `IsJumpDensity`, continuous `A` and `B` on `Set.Icc 0 T`, and
`t ∈ Set.Icc 0 T`, `(solVar A p δ lam (jumpSecondMoment m₀ - ‖jumpFirstMoment m₀‖ ^ 2) t : ℂ)`
equals `-Δ (solCharFun A B p δ lam (jumpMeasure m₀) t) 0 -
(‖solMean A B p lam (jumpFirstMoment m₀) t‖ ^ 2 : ℂ)`. -/
theorem solVar_eq_neg_laplacian_sub_norm_sq_solCharFun_jumpMeasure {n : ℕ} {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p m₀ : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T t : ℝ}
    (hm₀ : IsJumpDensity m₀) (hA : ContinuousOn A (Set.Icc 0 T))
    (hB : ContinuousOn B (Set.Icc 0 T)) (hp : IsJumpDensity p) (ht : t ∈ Set.Icc 0 T) :
    (solVar A p δ lam (jumpSecondMoment m₀ - ‖jumpFirstMoment m₀‖ ^ 2) t : ℂ) =
      -Δ (solCharFun A B p δ lam (jumpMeasure m₀) t) 0 -
        (‖solMean A B p lam (jumpFirstMoment m₀) t‖ ^ 2 : ℂ) := by
  have _ := isProbabilityMeasure_jumpMeasure hm₀
  have h2 := memLp_id_two_jumpMeasure_of_isJumpDensity hm₀
  have hsol := solVar_eq_neg_laplacian_sub_norm_sq_solCharFun (δ := δ) (lam := lam) h2 hA hB hp ht
  have hv_eq : ∫ x, ‖x - jumpFirstMoment m₀‖ ^ 2 ∂jumpMeasure m₀ =
      jumpSecondMoment m₀ - ‖jumpFirstMoment m₀‖ ^ 2 := by
    have hv := variance_eq_neg_laplacian_sub_norm_sq_measureMfgFourier h2
    rw [laplacian_measureMfgFourier_zero h2, integral_norm_sq_jumpMeasure hm₀,
      integral_id_jumpMeasure hm₀] at hv
    exact Complex.ofReal_injective (by simpa using hv)
  rwa [integral_id_jumpMeasure hm₀, hv_eq] at hsol

end Lemma2Moments

end Papers.arxiv_2301_07076

end
