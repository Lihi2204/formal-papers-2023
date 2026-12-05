/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobst Ziebell, "$\theta$-splitting
   Densities and Reflection Positivity", arXiv:2308.01051, https://arxiv.org/abs/2308.01051v1,
   DOI: https://doi.org/10.1007/s11005-024-01799-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Papers.arxiv_2308_01051.GaussianReflectionPositivity

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# $\theta$-Splitting Densities and Reflection Positivity

Formalization of Definition 3.4 (`def:ThetaSplitting`) and the main theorem Theorem 3.5
(`thm:ReflectionPositivity`) of Ziebell (*$\theta$-splitting Densities and Reflection Positivity*,
`arXiv:2308.01051v1`).

Given a $\theta$-invariant reflection positive centered Gaussian measure $\mu$ on
$\mathcal{D}^*_\beta$, we construct the Minlos disintegration $\nu = (P \times P) * (\Delta_* Q)$
of $j_* \mu$ (where $j(T) = (\pi_+ T, \pi_+ \theta T)$) using `PaperLib`'s Gaussian Minlos
theorem on nuclear duals, establish measurability and square-integrability of the factor functions
$H_m(L) = \int \exp(-i (T + L)(\phi_m) + G(T + L)) \, dP(T)$, and deduce that the exponentially
tilted finite Borel measure $\omega = \exp[F] \cdot \mu$ is reflection positive for every
$\mu$-measurable $\theta$-splitting function $F : \mathcal{D}^*_\beta \to [-\infty, \infty]$
satisfying $\int \exp(F) \, d\mu < \infty$.

## Main declarations

* `Papers.arxiv_2308_01051.IsThetaSplitting`,
  `Papers.arxiv_2308_01051.isThetaSplitting_def`: $\theta$-splitting functions
  $F : \mathcal{D}^*_\beta \to [-\infty, \infty]$ of the form
  $F(T) = G(\pi_+ T) + G(\pi_+ \theta T)$.
* `Papers.arxiv_2308_01051.isFiniteMeasure_withDensity_exp`: finiteness of
  $\omega = \exp[F] \cdot \mu$ when $\int^- \exp(F) \, d\mu < \infty$.
* `Papers.arxiv_2308_01051.isReflectionPositive_withDensity_exp_of_isThetaSplitting`: Theorem 3.5
  (`thm:ReflectionPositivity`).

## Source correspondence

* `document.tex`, Section 3 (`Reflection Positivity`):
  * `\label{def:ThetaSplitting}` (`lines 285–292`): `IsThetaSplitting`, `isThetaSplitting_def`.
  * `\label{thm:ReflectionPositivity}` (`lines 294–431`):
    `isReflectionPositive_withDensity_exp_of_isThetaSplitting`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_01051

open Complex Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ComplexConjugate ComplexOrder Distributions ENNReal Matrix Papers.arxiv_2308_01051
  TestFunction Topology

section ThetaSplittingDef

/-- A function $F : \mathcal{D}^*_\beta \to [-\infty, \infty]$ is **$\theta$-splitting** if
there exists $G : (\mathcal{D}_+)^*_\beta \to [-\infty, \infty]$ such that
$F(T) = G(\pi_+ T) + G(\pi_+ \theta T)$ for all $T \in \mathcal{D}^*_\beta$. -/
@[expose] def IsThetaSplitting {d : ℕ} (F : DistSpace d → EReal) : Prop :=
  ∃ G : PosDistSpace d → EReal, ∀ T : DistSpace d,
    F T = G (piPlus d T) + G (piPlus d (thetaDual d T))

/-- Definitional unfolding of `Papers.arxiv_2308_01051.IsThetaSplitting`. -/
theorem isThetaSplitting_def {d : ℕ} (F : DistSpace d → EReal) :
    IsThetaSplitting F =
      (∃ G : PosDistSpace d → EReal, ∀ T : DistSpace d,
        F T = G (piPlus d T) + G (piPlus d (thetaDual d T))) :=
  rfl

/-- Characterization of `Papers.arxiv_2308_01051.IsThetaSplitting`. -/
@[simp, grind =]
theorem isThetaSplitting_iff {d : ℕ} (F : DistSpace d → EReal) :
    IsThetaSplitting F ↔
      ∃ G : PosDistSpace d → EReal, ∀ T : DistSpace d,
        F T = G (piPlus d T) + G (piPlus d (thetaDual d T)) :=
  Iff.rfl

/-- Every $\theta$-splitting function is invariant under $\theta$. -/
theorem IsThetaSplitting.comp_thetaDual {d : ℕ} {F : DistSpace d → EReal}
    (hF : IsThetaSplitting F) (T : DistSpace d) :
    F (thetaDual d T) = F T := by
  obtain ⟨G, hG⟩ := hF
  rw [hG, hG, thetaDual_thetaDual, add_comm]

/-- The exponential tilt $\omega = \exp[F] \cdot \mu$ is a finite measure whenever
$\int^- \exp(F) \, d\mu < \infty$. -/
theorem isFiniteMeasure_withDensity_exp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → EReal} (hF_int : ∫⁻ x, EReal.exp (F x) ∂μ < ∞) :
    IsFiniteMeasure (μ.withDensity fun x ↦ EReal.exp (F x)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hF_int⟩

end ThetaSplittingDef

section MinlosDisintegration

/-- The continuous linear map $j : \mathcal{D}^*_\beta \to (\mathcal{D}_+)^*_\beta \times
(\mathcal{D}_+)^*_\beta$, $T \mapsto (\pi_+ T, \pi_+ \theta T)$. -/
private def splitMap (d : ℕ) : DistSpace d →L[ℝ] PosDistSpace d × PosDistSpace d :=
  (piPlus d).prod ((piPlus d).comp (thetaDual d).toContinuousLinearMap)

private lemma splitMap_apply (d : ℕ) (T : DistSpace d) :
    splitMap d T = (piPlus d T, piPlus d (thetaDual d T)) :=
  rfl

/-- The diagonal map $\Delta : (\mathcal{D}_+)^*_\beta \to (\mathcal{D}_+)^*_\beta \times
(\mathcal{D}_+)^*_\beta$, $T \mapsto (T, T)$. -/
private def diagMap (d : ℕ) : PosDistSpace d →L[ℝ] PosDistSpace d × PosDistSpace d :=
  (ContinuousLinearMap.id ℝ (PosDistSpace d)).prod (ContinuousLinearMap.id ℝ (PosDistSpace d))

private lemma diagMap_apply (d : ℕ) (T : PosDistSpace d) :
    diagMap d T = (T, T) :=
  rfl

/-- Continuous linear evaluation functional `(T, K) ↦ T φ + K ψ` on
`PosDistSpace d × PosDistSpace d`. -/
private def prodEvalCLM (d : ℕ) (φ ψ : PosTestSpace d) :
    StrongDual ℝ (PosDistSpace d × PosDistSpace d) :=
  (StrongDual.evalCLM ℝ (PosTestSpace d) φ).comp (ContinuousLinearMap.fst ℝ _ _) +
    (StrongDual.evalCLM ℝ (PosTestSpace d) ψ).comp (ContinuousLinearMap.snd ℝ _ _)

private lemma prodEvalCLM_apply (d : ℕ) (φ ψ : PosTestSpace d)
    (p : PosDistSpace d × PosDistSpace d) :
    prodEvalCLM d φ ψ p = p.1 φ + p.2 ψ :=
  rfl

/-- The covariance inequality $0 \le (\phi, \theta\phi)_{L^2(\mu)} \le (\phi, \phi)_{L^2(\mu)}$
for a $\theta$-invariant reflection positive centered Gaussian measure. -/
private lemma cov_bounds_of_isReflectionPositive {d : ℕ} {μ : Measure (DistSpace d)}
    [IsCenteredGaussian μ] (hTheta : IsThetaInvariant μ) (hRP : IsReflectionPositive μ)
    (φ : PosTestSpace d) :
    0 ≤ ∫ T : DistSpace d, T (inclPos d φ) * T (thetaTest d (inclPos d φ)) ∂μ ∧
      ∫ T : DistSpace d, T (inclPos d φ) * T (thetaTest d (inclPos d φ)) ∂μ ≤
        ∫ T : DistSpace d, (T (inclPos d φ)) ^ 2 ∂μ := by
  have hnonneg :
      0 ≤ ∫ T : DistSpace d, T (inclPos d φ) * T (thetaTest d (inclPos d φ)) ∂μ :=
    ((isReflectionPositive_iff_of_isCenteredGaussian_of_isThetaInvariant hTheta).mp hRP) φ
  refine ⟨hnonneg, ?_⟩
  have hmem1 : MemLp (fun T : DistSpace d ↦ T (inclPos d φ)) 2 μ :=
    IsGaussian.memLp_dual_of_opensMeasurableSpace μ
      (StrongDual.evalCLM ℝ (TestSpace d) (inclPos d φ)) 2 (by simp)
  have hmem2 : MemLp (fun T : DistSpace d ↦ T (thetaTest d (inclPos d φ))) 2 μ :=
    IsGaussian.memLp_dual_of_opensMeasurableSpace μ
      (StrongDual.evalCLM ℝ (TestSpace d) (thetaTest d (inclPos d φ))) 2 (by simp)
  have hint1 : Integrable (fun T : DistSpace d ↦ (T (inclPos d φ)) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hmem1.integrable_norm_pow (by norm_num)
  have hint2 : Integrable (fun T : DistSpace d ↦ (T (thetaTest d (inclPos d φ))) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hmem2.integrable_norm_pow (by norm_num)
  have hint12 : Integrable (fun T : DistSpace d ↦
      T (inclPos d φ) * T (thetaTest d (inclPos d φ))) μ :=
    memLp_one_iff_integrable.mp (show MemLp (fun T : DistSpace d ↦
      T (inclPos d φ) * T (thetaTest d (inclPos d φ))) 1 μ from hmem1.mul hmem2)
  have hdiff_nonneg :
      0 ≤ ∫ T : DistSpace d,
        (T (inclPos d φ) - T (thetaTest d (inclPos d φ))) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hfun :
      (fun T : DistSpace d ↦ (T (inclPos d φ) - T (thetaTest d (inclPos d φ))) ^ 2) =
        fun T : DistSpace d ↦
          ((T (inclPos d φ)) ^ 2 -
            2 * (T (inclPos d φ) * T (thetaTest d (inclPos d φ)))) +
            (T (thetaTest d (inclPos d φ))) ^ 2 := funext fun _ ↦ by ring
  have hsub_int : Integrable (fun T : DistSpace d ↦
      (T (inclPos d φ)) ^ 2 - 2 * (T (inclPos d φ) * T (thetaTest d (inclPos d φ)))) μ :=
    hint1.sub (hint12.const_mul 2)
  rw [hfun, integral_add hsub_int hint2, integral_sub hint1 (hint12.const_mul 2),
    integral_const_mul, hTheta.integral_sq_thetaTest (inclPos d φ)] at hdiff_nonneg
  linarith

/-- Positive semidefinite quadratic forms on `PosTestSpace d` constructed from a symmetric
bilinear pairing `B` with `0 ≤ B φ φ ≤ ‖φ‖²_{L²(μ)}` yield continuous Hilbert seminorms. -/
private lemma seminorm_of_posSemidef_bilinear {d : ℕ} {μ : Measure (DistSpace d)}
    [IsCenteredGaussian μ] (B : PosTestSpace d → PosTestSpace d → ℝ)
    (hB_add_left : ∀ φ₁ φ₂ ψ, B (φ₁ + φ₂) ψ = B φ₁ ψ + B φ₂ ψ)
    (hB_smul_left : ∀ (c : ℝ) φ ψ, B (c • φ) ψ = c * B φ ψ)
    (hB_symm : ∀ φ ψ, B φ ψ = B ψ φ)
    (hB_nonneg : ∀ φ, 0 ≤ B φ φ)
    (hB_le : ∀ φ, B φ φ ≤ ∫ T : DistSpace d, (T (inclPos d φ)) ^ 2 ∂μ) :
    ∃ q : Seminorm ℝ (PosTestSpace d),
      Continuous q ∧ q.IsHilbert ∧ ∀ φ : PosTestSpace d, q φ ^ 2 = B φ φ := by
  have hB_add_right : ∀ φ ψ₁ ψ₂, B φ (ψ₁ + ψ₂) = B φ ψ₁ + B φ ψ₂ := fun φ ψ₁ ψ₂ ↦ by
    rw [hB_symm, hB_add_left, hB_symm ψ₁ φ, hB_symm ψ₂ φ]
  have hB_smul_right : ∀ (c : ℝ) φ ψ, B φ (c • ψ) = c * B φ ψ := fun c φ ψ ↦ by
    rw [hB_symm, hB_smul_left, hB_symm ψ φ]
  have hB_zero_left : ∀ ψ, B 0 ψ = 0 := fun ψ ↦ by
    simpa using hB_smul_left 0 0 ψ
  have hB_neg_left : ∀ φ ψ, B (-φ) ψ = -B φ ψ := fun φ ψ ↦ by
    simpa using hB_smul_left (-1) φ ψ
  have hB_neg_right : ∀ φ ψ, B φ (-ψ) = -B φ ψ := fun φ ψ ↦ by
    simpa using hB_smul_right (-1) φ ψ
  have hCS : ∀ φ ψ, B φ ψ ^ 2 ≤ B φ φ * B ψ ψ := fun φ ψ ↦ by
    by_cases hψ : B ψ ψ = 0
    · have h0 : B φ ψ = 0 := by
        by_contra hne
        let t : ℝ := -B φ φ / (2 * B φ ψ) - B φ ψ
        have hquad : 0 ≤ B (φ + t • ψ) (φ + t • ψ) := hB_nonneg (φ + t • ψ)
        rw [hB_add_left, hB_add_right, hB_add_right, hB_smul_left, hB_smul_right,
          hB_smul_right, hB_smul_left, hB_symm ψ φ, hψ] at hquad
        have hsimp : B φ φ + 2 * t * B φ ψ = -2 * B φ ψ ^ 2 := by
          dsimp only [t]
          field_simp [hne]
          ring
        have hpos : 0 < B φ ψ ^ 2 := sq_pos_of_ne_zero hne
        nlinarith
      rw [h0, hψ]
      simp
    · have hψ_pos : 0 < B ψ ψ := lt_of_le_of_ne (hB_nonneg ψ) (Ne.symm hψ)
      let t : ℝ := -B φ ψ / B ψ ψ
      have hquad : 0 ≤ B (φ + t • ψ) (φ + t • ψ) := hB_nonneg (φ + t • ψ)
      rw [hB_add_left, hB_add_right, hB_add_right, hB_smul_left, hB_smul_right,
        hB_smul_right, hB_smul_left, hB_symm ψ φ] at hquad
      have hmul := mul_nonneg hquad hψ_pos.le
      have halg :
          (B φ φ + t * B φ ψ + (t * B φ ψ + t * (t * B ψ ψ))) * B ψ ψ =
            B φ φ * B ψ ψ - B φ ψ ^ 2 := by
        dsimp only [t]
        field_simp [hψ]
        ring
      linarith
  let q : Seminorm ℝ (PosTestSpace d) :=
    { toFun := fun φ ↦ √(B φ φ)
      map_zero' := by rw [hB_zero_left, Real.sqrt_zero]
      add_le' := fun φ ψ ↦ by
        have hsq : B (φ + ψ) (φ + ψ) ≤ (√(B φ φ) + √(B ψ ψ)) ^ 2 := by
          rw [hB_add_left, hB_add_right, hB_add_right, hB_symm ψ φ, add_sq,
            Real.sq_sqrt (hB_nonneg φ), Real.sq_sqrt (hB_nonneg ψ)]
          have hble : B φ ψ ≤ √(B φ φ) * √(B ψ ψ) := by
            have h1 : B φ ψ ≤ |B φ ψ| := le_abs_self _
            have h2 : |B φ ψ| = √(B φ ψ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            have h3 : √(B φ ψ ^ 2) ≤ √(B φ φ * B ψ ψ) := Real.sqrt_le_sqrt (hCS φ ψ)
            rw [Real.sqrt_mul (hB_nonneg φ)] at h3
            exact h1.trans (h2 ▸ h3)
          linarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq
          (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      neg' := fun φ ↦ by rw [hB_neg_left, hB_neg_right, neg_neg]
      smul' := fun c φ ↦ by
        rw [hB_smul_left, hB_smul_right, ← mul_assoc, ← sq,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, Real.norm_eq_abs] }
  have hq_sq : ∀ φ : PosTestSpace d, q φ ^ 2 = B φ φ := fun φ ↦
    Real.sq_sqrt (hB_nonneg φ)
  have hq_hilb : q.IsHilbert := fun φ ψ ↦ by
    change q (φ + ψ) * q (φ + ψ) + q (φ - ψ) * q (φ - ψ) =
      2 * (q φ * q φ + q ψ * q ψ)
    simp only [← sq, hq_sq, sub_eq_add_neg, hB_add_left, hB_add_right, hB_neg_left, hB_neg_right,
      hB_symm ψ φ]
    ring
  have hq_le : q ≤ (l2DualSeminorm μ).comp (inclPos d).toLinearMap := fun φ ↦ by
    change √(B φ φ) ≤ l2DualSeminorm μ (inclPos d φ)
    rw [l2DualSeminorm_apply_of_isGaussian]
    exact Real.sqrt_le_sqrt (hB_le φ)
  have hl2_cont : Continuous (l2DualSeminorm μ) :=
    continuous_l2DualSeminorm_of_isGaussian_of_isSuslinSpace
  have hcomp_cont : Continuous ((l2DualSeminorm μ).comp (inclPos d).toLinearMap) :=
    hl2_cont.comp (inclPos d).continuous
  exact ⟨q, Seminorm.continuous_of_le hcomp_cont hq_le, hq_hilb, hq_sq⟩

/-- Existence of the Minlos Gaussian disintegration $\nu = (P \times P) * (\Delta_* Q)$ for
$\nu = j_* \mu$ when $\mu$ is a $\theta$-invariant reflection positive centered Gaussian measure on
$\mathcal{D}^*_\beta$. -/
private lemma exists_minlos_disintegration {d : ℕ} {μ : Measure (DistSpace d)}
    [IsCenteredGaussian μ] (hTheta : IsThetaInvariant μ) (hRP : IsReflectionPositive μ) :
    ∃ (P Q : Measure (PosDistSpace d)),
      IsCenteredGaussian P ∧ IsCenteredGaussian Q ∧
        μ.map (splitMap d) = (P.prod P) ∗ (Q.map (diagMap d)) := by
  have _ : IsNuclearSpace ℝ (PosTestSpace d) := TestFunction.isNuclearSpace (posHalfSpace d)
  have hmem (ψ : TestSpace d) : MemLp (fun T : DistSpace d ↦ T ψ) 2 μ :=
    IsGaussian.memLp_dual_of_opensMeasurableSpace μ (StrongDual.evalCLM ℝ (TestSpace d) ψ) 2
      (by simp)
  have hint_prod (ψ₁ ψ₂ : TestSpace d) :
      Integrable (fun T : DistSpace d ↦ T ψ₁ * T ψ₂) μ :=
    memLp_one_iff_integrable.mp (show MemLp (fun T : DistSpace d ↦ T ψ₁ * T ψ₂) 1 μ from
      (hmem ψ₁).mul (hmem ψ₂))
  let Bq : PosTestSpace d → PosTestSpace d → ℝ := fun φ ψ ↦
    ∫ T : DistSpace d, T (inclPos d φ) * T (thetaTest d (inclPos d ψ)) ∂μ
  let Bp : PosTestSpace d → PosTestSpace d → ℝ := fun φ ψ ↦
    (∫ T : DistSpace d, T (inclPos d φ) * T (inclPos d ψ) ∂μ) - Bq φ ψ
  have hBq_add : ∀ φ₁ φ₂ ψ, Bq (φ₁ + φ₂) ψ = Bq φ₁ ψ + Bq φ₂ ψ := fun φ₁ φ₂ ψ ↦ by
    dsimp only [Bq]
    have hfun :
        (fun T : DistSpace d ↦
          T (inclPos d (φ₁ + φ₂)) * T (thetaTest d (inclPos d ψ))) =
          fun T : DistSpace d ↦
            T (inclPos d φ₁) * T (thetaTest d (inclPos d ψ)) +
              T (inclPos d φ₂) * T (thetaTest d (inclPos d ψ)) := funext fun T ↦ by
      rw [map_add, map_add, add_mul]
    rw [hfun]
    exact integral_add (hint_prod _ _) (hint_prod _ _)
  have hBq_smul : ∀ (c : ℝ) φ ψ, Bq (c • φ) ψ = c * Bq φ ψ := fun c φ ψ ↦ by
    dsimp only [Bq]
    have hfun :
        (fun T : DistSpace d ↦ T (inclPos d (c • φ)) * T (thetaTest d (inclPos d ψ))) =
          fun T : DistSpace d ↦ c * (T (inclPos d φ) * T (thetaTest d (inclPos d ψ))) :=
      funext fun T ↦ by rw [map_smul, map_smul, smul_eq_mul, mul_assoc]
    rw [hfun, integral_const_mul]
  have hBq_symm : ∀ φ ψ, Bq φ ψ = Bq ψ φ := fun φ ψ ↦
    hTheta.integral_mul_thetaTest_symm (inclPos d φ) (inclPos d ψ)
  have hBq_bounds : ∀ φ, 0 ≤ Bq φ φ ∧ Bq φ φ ≤ ∫ T : DistSpace d, (T (inclPos d φ)) ^ 2 ∂μ :=
    fun φ ↦ cov_bounds_of_isReflectionPositive hTheta hRP φ
  obtain ⟨qQ, hqQ_cont, hqQ_hilb, hqQ_sq⟩ :=
    seminorm_of_posSemidef_bilinear (μ := μ) Bq hBq_add hBq_smul hBq_symm
      (fun φ ↦ (hBq_bounds φ).1) (fun φ ↦ (hBq_bounds φ).2)
  have hBp_add : ∀ φ₁ φ₂ ψ, Bp (φ₁ + φ₂) ψ = Bp φ₁ ψ + Bp φ₂ ψ := fun φ₁ φ₂ ψ ↦ by
    dsimp only [Bp]
    have hfun :
        (fun T : DistSpace d ↦ T (inclPos d (φ₁ + φ₂)) * T (inclPos d ψ)) =
          fun T : DistSpace d ↦
            T (inclPos d φ₁) * T (inclPos d ψ) + T (inclPos d φ₂) * T (inclPos d ψ) :=
      funext fun T ↦ by rw [map_add, map_add, add_mul]
    rw [hfun, integral_add (hint_prod _ _) (hint_prod _ _), hBq_add]
    ring
  have hBp_smul : ∀ (c : ℝ) φ ψ, Bp (c • φ) ψ = c * Bp φ ψ := fun c φ ψ ↦ by
    dsimp only [Bp]
    have hfun :
        (fun T : DistSpace d ↦ T (inclPos d (c • φ)) * T (inclPos d ψ)) =
          fun T : DistSpace d ↦ c * (T (inclPos d φ) * T (inclPos d ψ)) :=
      funext fun T ↦ by rw [map_smul, map_smul, smul_eq_mul, mul_assoc]
    rw [hfun, integral_const_mul, hBq_smul]
    ring
  have hBp_symm : ∀ φ ψ, Bp φ ψ = Bp ψ φ := fun φ ψ ↦ by
    dsimp only [Bp]
    rw [hBq_symm]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun T ↦ mul_comm _ _)
  have hBp_diag : ∀ φ, Bp φ φ = (∫ T : DistSpace d, (T (inclPos d φ)) ^ 2 ∂μ) - Bq φ φ :=
    fun φ ↦ by
      dsimp only [Bp]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun T ↦ (sq _).symm)
  obtain ⟨qP, hqP_cont, hqP_hilb, hqP_sq⟩ :=
    seminorm_of_posSemidef_bilinear (μ := μ) Bp hBp_add hBp_smul hBp_symm
      (fun φ ↦ by rw [hBp_diag]; linarith [(hBq_bounds φ).2])
      (fun φ ↦ by rw [hBp_diag]; linarith [(hBq_bounds φ).1])
  obtain ⟨P, hP_cg, hP_char, -⟩ :=
    exists_isCenteredGaussian_strongDual_of_isNuclearSpace hqP_cont hqP_hilb
  obtain ⟨Q, hQ_cg, hQ_char, -⟩ :=
    exists_isCenteredGaussian_strongDual_of_isNuclearSpace hqQ_cont hqQ_hilb
  refine ⟨P, Q, hP_cg, hQ_cg, ?_⟩
  let F : Submodule ℝ (StrongDual ℝ (PosDistSpace d × PosDistSpace d)) :=
    { carrier := {L | ∃ φ ψ : PosTestSpace d, L = prodEvalCLM d φ ψ}
      add_mem' := by
        rintro _ _ ⟨φ₁, ψ₁, rfl⟩ ⟨φ₂, ψ₂, rfl⟩
        refine ⟨φ₁ + φ₂, ψ₁ + ψ₂, ?_⟩
        refine ContinuousLinearMap.ext fun p ↦ ?_
        simp [prodEvalCLM_apply]
        ring
      zero_mem' := ⟨0, 0, ContinuousLinearMap.ext fun p ↦ by simp [prodEvalCLM_apply]⟩
      smul_mem' := by
        rintro c _ ⟨φ, ψ, rfl⟩
        refine ⟨c • φ, c • ψ, ?_⟩
        refine ContinuousLinearMap.ext fun p ↦ ?_
        simp [prodEvalCLM_apply, mul_add] }
  have hF_sep : ∀ p₁ p₂ : PosDistSpace d × PosDistSpace d,
      (∀ L ∈ F, L p₁ = L p₂) → p₁ = p₂ := by
    intro p₁ p₂ h
    refine Prod.ext (ContinuousLinearMap.ext fun φ ↦ ?_) (ContinuousLinearMap.ext fun ψ ↦ ?_)
    · have h1 := h (prodEvalCLM d φ 0) ⟨φ, 0, rfl⟩
      simpa [prodEvalCLM_apply] using h1
    · have h2 := h (prodEvalCLM d 0 ψ) ⟨0, ψ, rfl⟩
      simpa [prodEvalCLM_apply] using h2
  refine Measure.ext_of_charFunStrongDual_separating_of_isSuslinSpace F hF_sep ?_
  rintro _ ⟨φ, ψ, rfl⟩
  have hLHS :
      charFunStrongDual (μ.map (splitMap d)) (prodEvalCLM d φ ψ) =
        Complex.exp (-((∫ T : DistSpace d,
          (T (inclPos d φ + thetaTest d (inclPos d ψ))) ^ 2 ∂μ : ℝ) : ℂ) / 2) := by
    rw [charFunStrongDual_map μ (splitMap d) (prodEvalCLM d φ ψ)]
    have hcomp :
        (prodEvalCLM d φ ψ).comp (splitMap d) =
          StrongDual.evalCLM ℝ (TestSpace d) (inclPos d φ + thetaTest d (inclPos d ψ)) := by
      ext T
      simp [prodEvalCLM_apply, splitMap_apply]
    rw [hcomp, centeredGaussian_charFunStrongDual]
  have hRHS :
      charFunStrongDual ((P.prod P) ∗ (Q.map (diagMap d))) (prodEvalCLM d φ ψ) =
        Complex.exp (-((qP φ ^ 2 + qP ψ ^ 2 + qQ (φ + ψ) ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFunStrongDual_conv]
    have hPP :
        charFunStrongDual (P.prod P) (prodEvalCLM d φ ψ) =
          charFunStrongDual P (StrongDual.evalCLM ℝ (PosTestSpace d) φ) *
            charFunStrongDual P (StrongDual.evalCLM ℝ (PosTestSpace d) ψ) := by
      rw [charFunStrongDual_def, charFunStrongDual_def, charFunStrongDual_def]
      have hfun :
          (fun p : PosDistSpace d × PosDistSpace d ↦
            Complex.exp ((prodEvalCLM d φ ψ p : ℂ) * Complex.I)) =
            fun p ↦
              Complex.exp ((p.1 φ : ℂ) * Complex.I) * Complex.exp ((p.2 ψ : ℂ) * Complex.I) := by
        ext p
        rw [prodEvalCLM_apply, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hfun]
      exact integral_prod_mul (μ := P) (ν := P)
        (fun T : PosDistSpace d ↦ Complex.exp ((T φ : ℂ) * Complex.I))
        (fun K : PosDistSpace d ↦ Complex.exp ((K ψ : ℂ) * Complex.I))
    have hDQ :
        charFunStrongDual (Q.map (diagMap d)) (prodEvalCLM d φ ψ) =
          charFunStrongDual Q (StrongDual.evalCLM ℝ (PosTestSpace d) (φ + ψ)) := by
      rw [charFunStrongDual_map Q (diagMap d) (prodEvalCLM d φ ψ)]
      have hcomp :
          (prodEvalCLM d φ ψ).comp (diagMap d) =
            StrongDual.evalCLM ℝ (PosTestSpace d) (φ + ψ) := by
        ext T
        simp [prodEvalCLM_apply, diagMap_apply]
      rw [hcomp]
    rw [hPP, hDQ, hP_char φ, hP_char ψ, hQ_char (φ + ψ), ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hLHS, hRHS]
  congr 1
  have hexp_eq :
      ∫ T : DistSpace d, (T (inclPos d φ + thetaTest d (inclPos d ψ))) ^ 2 ∂μ =
        qP φ ^ 2 + qP ψ ^ 2 + qQ (φ + ψ) ^ 2 := by
    rw [hqP_sq φ, hqP_sq ψ, hqQ_sq (φ + ψ), hBp_diag φ, hBp_diag ψ, hBq_add,
      hBq_symm φ (φ + ψ), hBq_add, hBq_symm ψ (φ + ψ), hBq_add, hBq_symm ψ φ]
    have hfun :
        (fun T : DistSpace d ↦ (T (inclPos d φ + thetaTest d (inclPos d ψ))) ^ 2) =
          fun T : DistSpace d ↦
            ((T (inclPos d φ)) ^ 2 +
              2 * (T (inclPos d φ) * T (thetaTest d (inclPos d ψ)))) +
              (T (thetaTest d (inclPos d ψ))) ^ 2 := funext fun T ↦ by
      rw [map_add]
      ring
    have hint1 : Integrable (fun T : DistSpace d ↦ (T (inclPos d φ)) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (hmem (inclPos d φ)).integrable_norm_pow (by norm_num)
    have hint2 :
        Integrable (fun T : DistSpace d ↦ (T (thetaTest d (inclPos d ψ))) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (hmem (thetaTest d (inclPos d ψ))).integrable_norm_pow (by norm_num)
    have hadd_int : Integrable (fun T : DistSpace d ↦
        (T (inclPos d φ)) ^ 2 + 2 * (T (inclPos d φ) * T (thetaTest d (inclPos d ψ)))) μ :=
      hint1.add ((hint_prod _ _).const_mul 2)
    rw [hfun, integral_add hadd_int hint2, integral_add hint1 ((hint_prod _ _).const_mul 2),
      integral_const_mul, hTheta.integral_sq_thetaTest (inclPos d ψ)]
    dsimp only [Bq]
    ring
  rw [hexp_eq]

end MinlosDisintegration

section FactorMeasurability

private lemma ae_swap_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {p : X × Y → Prop}
    (h : ∀ᵐ z ∂(μ.prod ν), p z) : ∀ᵐ z ∂(ν.prod μ), p z.swap := by
  have hq : QuasiMeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving
  exact hq.ae h

private lemma ae_aemeasurable_right_of_prod {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] {f : X × Y → Z} (hf : AEMeasurable f (μ.prod ν)) :
    ∀ᵐ y ∂ν, AEMeasurable (fun x ↦ f (x, y)) μ := by
  obtain ⟨g, hg_meas, hfg⟩ := hf
  have hswap : (fun z : Y × X ↦ f z.swap) =ᵐ[ν.prod μ] fun z ↦ g z.swap :=
    ae_swap_prod hfg
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hswap] with y hy
  exact ⟨fun x ↦ g (x, y), hg_meas.comp (measurable_id.prodMk measurable_const), hy⟩

/-- If a nonnegative function `u : X → ℝ≥0∞` satisfies `u x * u y = w (x, y)` for `(P × P)`-a.e.
`(x, y)` where `w` is `(P × P)`-a.e. measurable with finite integral, then `u` is `P`-a.e.
measurable and `(∫⁻ x, u x ∂P) ^ 2 = ∫⁻ p, w p ∂(P × P)`. -/
private lemma aemeasurable_and_sq_lintegral_of_prod_mul {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsFiniteMeasure P] {u : X → ℝ≥0∞} {w : X × X → ℝ≥0∞}
    (hw_meas : AEMeasurable w (P.prod P)) (hw_fin : ∫⁻ p, w p ∂(P.prod P) < ∞)
    (heq : ∀ᵐ p ∂(P.prod P), u p.1 * u p.2 = w p) :
    AEMeasurable u P ∧ (∫⁻ x, u x ∂P) ^ 2 = ∫⁻ p, w p ∂(P.prod P) := by
  have hw_ae_fin : ∀ᵐ p ∂(P.prod P), w p ≠ ∞ :=
    (ae_lt_top' hw_meas hw_fin.ne).mono fun _ hp ↦ hp.ne
  have hgood : ∀ᵐ y ∂P,
      AEMeasurable (fun x ↦ w (x, y)) P ∧
        (∀ᵐ x ∂P, u x * u y = w (x, y)) ∧
        (∀ᵐ x ∂P, w (x, y) ≠ ∞) := by
    have h1 : ∀ᵐ y ∂P, AEMeasurable (fun x ↦ w (x, y)) P :=
      ae_aemeasurable_right_of_prod hw_meas
    have h2 : ∀ᵐ y ∂P, ∀ᵐ x ∂P, u x * u y = w (x, y) :=
      Measure.ae_ae_of_ae_prod (ae_swap_prod heq)
    have h3 : ∀ᵐ y ∂P, ∀ᵐ x ∂P, w (x, y) ≠ ∞ :=
      Measure.ae_ae_of_ae_prod (ae_swap_prod hw_ae_fin)
    filter_upwards [h1, h2, h3] with y h1y h2y h3y
    exact ⟨h1y, h2y, h3y⟩
  have hu_meas : AEMeasurable u P := by
    by_cases hpos : ∃ y : X, u y ≠ 0 ∧
        AEMeasurable (fun x ↦ w (x, y)) P ∧
        (∀ᵐ x ∂P, u x * u y = w (x, y)) ∧
        (∀ᵐ x ∂P, w (x, y) ≠ ∞)
    · obtain ⟨y₀, hy₀_ne, hwy₀_meas, hwy₀_eq, hwy₀_fin⟩ := hpos
      by_cases hy₀_top : u y₀ = ∞
      · have hu_zero : u =ᵐ[P] fun _ ↦ 0 := by
          filter_upwards [hwy₀_eq, hwy₀_fin] with x hxeq hxfin
          by_contra hx0
          have htop : u x * u y₀ = ∞ := by rw [hy₀_top, ENNReal.mul_top hx0]
          exact hxfin (hxeq.symm.trans htop)
        exact aemeasurable_const.congr hu_zero.symm
      · have hu_eq : u =ᵐ[P] fun x ↦ w (x, y₀) * (u y₀)⁻¹ := by
          filter_upwards [hwy₀_eq] with x hxeq
          rw [← hxeq, mul_assoc, ENNReal.mul_inv_cancel hy₀_ne hy₀_top, mul_one]
        exact (hwy₀_meas.mul_const (u y₀)⁻¹).congr hu_eq.symm
    · push Not at hpos
      have hu_zero : u =ᵐ[P] fun _ ↦ 0 := by
        filter_upwards [hgood] with y ⟨h1y, h2y, h3y⟩
        by_contra hy_ne
        exact hpos y hy_ne h1y h2y h3y
      exact aemeasurable_const.congr hu_zero.symm
  refine ⟨hu_meas, ?_⟩
  have hprod_meas : AEMeasurable (fun p : X × X ↦ u p.1 * u p.2) (P.prod P) :=
    (hu_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hu_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [← lintegral_congr_ae heq, lintegral_prod _ hprod_meas]
  simp_rw [lintegral_const_mul'' _ hu_meas, lintegral_mul_const'' _ hu_meas, sq]

end FactorMeasurability

section Theorem35

/-- **Reflection positivity under $\theta$-splitting densities**: let $\mu$ be a $\theta$-invariant
reflection positive centered Gaussian measure on $\mathcal{D}^*_\beta$, and let
$F : \mathcal{D}^*_\beta \to [-\infty, \infty]$ be a $\mu$-measurable $\theta$-splitting function
with $\int^- \exp(F) \, d\mu < \infty$. Then the exponentially tilted measure
$\omega = \exp[F] \cdot \mu$ is reflection positive. -/
theorem isReflectionPositive_withDensity_exp_of_isThetaSplitting {d : ℕ}
    {μ : Measure (DistSpace d)} [IsCenteredGaussian μ] (hTheta : IsThetaInvariant μ)
    (hRP : IsReflectionPositive μ) {F : DistSpace d → EReal}
    (hF_meas : NullMeasurable F μ) (hF_split : IsThetaSplitting F)
    (hF_int : ∫⁻ T, EReal.exp (F T) ∂μ < ∞) :
    IsReflectionPositive (μ.withDensity fun T ↦ EReal.exp (F T)) := by
  have _ : BorelSpace ((PosDistSpace d × PosDistSpace d) × PosDistSpace d) :=
    BorelSpace.prod_of_isSuslinSpace
  have _ : BorelSpace ((PosDistSpace d × PosDistSpace d) × (PosDistSpace d × PosDistSpace d)) :=
    BorelSpace.prod_of_isSuslinSpace
  obtain ⟨G, hG⟩ := hF_split
  obtain ⟨P, Q, hP_cg, hQ_cg, hdisint⟩ := exists_minlos_disintegration hTheta hRP
  let ν : Measure (PosDistSpace d × PosDistSpace d) := μ.map (splitMap d)
  let F₂ : PosDistSpace d × PosDistSpace d → EReal := fun p ↦ G p.1 + G p.2
  have hF₂_comp : F₂ ∘ splitMap d = F := funext fun T ↦ (hG T).symm
  have hF₂_null : NullMeasurable F₂ ν :=
    nullMeasurable_of_comp_continuous (splitMap d).continuous (hF₂_comp.symm ▸ hF_meas)
  have hF₂_ae : AEMeasurable F₂ ν := hF₂_null.aemeasurable
  have hexpF_ae : AEMeasurable (fun T : DistSpace d ↦ EReal.exp (F T)) μ :=
    EReal.measurable_exp.comp_aemeasurable hF_meas.aemeasurable
  have hexpF₂_ae : AEMeasurable (fun p ↦ EReal.exp (F₂ p)) ν :=
    EReal.measurable_exp.comp_aemeasurable hF₂_ae
  have hexpF_lt_top : ∀ᵐ T ∂μ, EReal.exp (F T) < ∞ :=
    ae_lt_top' hexpF_ae hF_int.ne
  have hexpF₂_int : ∫⁻ p, EReal.exp (F₂ p) ∂ν < ∞ := by
    rw [lintegral_map' hexpF₂_ae (splitMap d).continuous.measurable.aemeasurable]
    have hfun : (fun T : DistSpace d ↦ EReal.exp (F₂ (splitMap d T))) =
        fun T ↦ EReal.exp (F T) := funext fun T ↦ by rw [← Function.comp_apply (f := F₂), hF₂_comp]
    rw [hfun]
    exact hF_int
  let shift : (PosDistSpace d × PosDistSpace d) × PosDistSpace d →
      PosDistSpace d × PosDistSpace d := fun q ↦ (q.1.1 + q.2, q.1.2 + q.2)
  have hshift_cont : Continuous shift :=
    ((continuous_fst.comp continuous_fst).add continuous_snd).prodMk
      ((continuous_snd.comp continuous_fst).add continuous_snd)
  have hν_eq_map : ν = ((P.prod P).prod Q).map shift := by
    have hadd_eq :
        ν = ((P.prod P).prod (Q.map (diagMap d))).map
          (fun p : (PosDistSpace d × PosDistSpace d) × (PosDistSpace d × PosDistSpace d) ↦
            p.1 + p.2) := hdisint
    have hprod_map :
        (P.prod P).prod (Q.map (diagMap d)) =
          ((P.prod P).prod Q).map (Prod.map id (diagMap d)) := by
      rw [← Measure.map_prod_map (P.prod P) Q measurable_id (diagMap d).continuous.measurable,
        Measure.map_id]
    rw [hadd_eq, hprod_map, Measure.map_map continuous_add.measurable
      (measurable_id.prodMap (diagMap d).continuous.measurable)]
    rfl
  let w : (PosDistSpace d × PosDistSpace d) × PosDistSpace d → ℝ≥0∞ :=
    fun q ↦ EReal.exp (G (q.1.1 + q.2)) * EReal.exp (G (q.1.2 + q.2))
  have hw_eq_comp : w = (fun p ↦ EReal.exp (F₂ p)) ∘ shift := funext fun q ↦ by
    simp only [w, Function.comp_apply, F₂, shift, EReal.exp_add]
  have hw_ae : AEMeasurable w ((P.prod P).prod Q) := by
    rw [hw_eq_comp]
    have h_ae_map : AEMeasurable (fun p ↦ EReal.exp (F₂ p)) (((P.prod P).prod Q).map shift) :=
      hν_eq_map ▸ hexpF₂_ae
    exact h_ae_map.comp_aemeasurable hshift_cont.measurable.aemeasurable
  have hw_int : ∫⁻ q, w q ∂((P.prod P).prod Q) < ∞ := by
    have h1 : ∫⁻ p, EReal.exp (F₂ p) ∂ν = ∫⁻ q, w q ∂((P.prod P).prod Q) := by
      rw [hν_eq_map, lintegral_map' (hν_eq_map ▸ hexpF₂_ae) hshift_cont.measurable.aemeasurable]
      simp only [hw_eq_comp, Function.comp_def]
    exact h1 ▸ hexpF₂_int
  have hslice_all : ∀ᵐ L ∂Q,
      AEMeasurable (fun T : PosDistSpace d ↦ EReal.exp (G (T + L))) P ∧
        (∫⁻ T : PosDistSpace d, EReal.exp (G (T + L)) ∂P) ^ 2 =
          ∫⁻ p : PosDistSpace d × PosDistSpace d, w (p, L) ∂(P.prod P) ∧
        ∫⁻ p : PosDistSpace d × PosDistSpace d, w (p, L) ∂(P.prod P) < ∞ := by
    have hcurry : ∀ᵐ L ∂Q, AEMeasurable (fun p ↦ w (p, L)) (P.prod P) :=
      ae_aemeasurable_right_of_prod hw_ae
    have htonelli : ∫⁻ L, ∫⁻ p, w (p, L) ∂(P.prod P) ∂Q < ∞ := by
      rw [← lintegral_prod_symm w hw_ae]
      exact hw_int
    have hfin_L : ∀ᵐ L ∂Q, ∫⁻ p, w (p, L) ∂(P.prod P) < ∞ :=
      ae_lt_top' hw_ae.lintegral_prod_left htonelli.ne
    filter_upwards [hcurry, hfin_L] with L hL_meas hL_fin
    obtain ⟨hu_meas, hu_sq⟩ := aemeasurable_and_sq_lintegral_of_prod_mul
      (u := fun T : PosDistSpace d ↦ EReal.exp (G (T + L))) hL_meas hL_fin
      (ae_of_all _ fun _ ↦ rfl)
    exact ⟨hu_meas, hu_sq, hL_fin⟩
  rw [isReflectionPositive_iff_fin]
  intro N φ c
  let H : Fin N → PosDistSpace d → ℂ := fun m L ↦
    ∫ T : PosDistSpace d,
      ((EReal.exp (G (T + L))).toReal : ℂ) *
        Complex.exp (-((T + L) (φ m) : ℂ) * Complex.I) ∂P
  have hchar_and_int : ∀ m n : Fin N,
      Integrable (fun L : PosDistSpace d ↦ star (H m L) * H n L) Q ∧
      charFunStrongDual (μ.withDensity fun T ↦ EReal.exp (F T))
          (StrongDual.evalCLM ℝ (TestSpace d) (inclPos d (φ m) - thetaTest d (inclPos d (φ n)))) =
        ∫ L : PosDistSpace d, star (H m L) * H n L ∂Q := by
    intro m n
    let g : PosDistSpace d × PosDistSpace d → ℂ := fun p ↦
      ((EReal.exp (F₂ p)).toReal : ℂ) *
        Complex.exp (((p.1 (φ m) - p.2 (φ n) : ℝ) : ℂ) * Complex.I)
    have hg_comp :
        (fun T : DistSpace d ↦
          (EReal.exp (F T)).toReal •
            Complex.exp ((T (inclPos d (φ m) - thetaTest d (inclPos d (φ n))) : ℂ) * Complex.I)) =
          fun T ↦ g (splitMap d T) := funext fun T ↦ by
      simp only [g, Complex.real_smul, F₂, splitMap_apply, hG T, piPlus_apply, thetaDual_apply,
        map_sub]
    have hg_meas_ν : AEStronglyMeasurable g ν := by
      have h1 : AEStronglyMeasurable (fun p ↦ ((EReal.exp (F₂ p)).toReal : ℂ)) ν :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          hexpF₂_ae.ennreal_toReal.aestronglyMeasurable
      have h2 : Continuous fun p : PosDistSpace d × PosDistSpace d ↦
          Complex.exp (((p.1 (φ m) - p.2 (φ n) : ℝ) : ℂ) * Complex.I) := by
        have hc1 : Continuous fun p : PosDistSpace d × PosDistSpace d ↦ p.1 (φ m) :=
          (continuous_eval_const (φ m)).comp continuous_fst
        have hc2 : Continuous fun p : PosDistSpace d × PosDistSpace d ↦ p.2 (φ n) :=
          (continuous_eval_const (φ n)).comp continuous_snd
        fun_prop
      exact h1.mul h2.aestronglyMeasurable
    have hg_shift_int : Integrable (fun q ↦ g (shift q)) ((P.prod P).prod Q) := by
      have hmeas : AEStronglyMeasurable (fun q ↦ g (shift q)) ((P.prod P).prod Q) :=
        (hν_eq_map ▸ hg_meas_ν).comp_aemeasurable hshift_cont.measurable.aemeasurable
      refine ⟨hmeas, ?_⟩
      have hnorm : (fun q ↦ ‖g (shift q)‖ₑ) =ᵐ[(P.prod P).prod Q] w := by
        filter_upwards [ae_lt_top' hw_ae hw_int.ne] with q hq_lt
        have hnorm_eq :
            ‖g (shift q)‖ = (w q).toReal := by
          simp only [g, shift, F₂, EReal.exp_add, w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ENNReal.toReal_nonneg, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [← ofReal_norm, hnorm_eq, ENNReal.ofReal_toReal hq_lt.ne]
      rw [HasFiniteIntegral, lintegral_congr_ae hnorm]
      exact hw_int
    have hae_slice :
        (fun L : PosDistSpace d ↦
          ∫ p : PosDistSpace d × PosDistSpace d, g (shift (p, L)) ∂(P.prod P)) =ᵐ[Q]
          fun L : PosDistSpace d ↦ star (H m L) * H n L := by
      filter_upwards [hslice_all] with L ⟨hL_meas, hL_sq, hL_fin⟩
      have hL_int_lt : ∫⁻ T : PosDistSpace d, EReal.exp (G (T + L)) ∂P < ∞ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_pow (by norm_num : 2 ≠ 0)] at hL_sq
        exact hL_fin.ne hL_sq.symm
      have hL_ae_lt : ∀ᵐ T ∂P, EReal.exp (G (T + L)) < ∞ :=
        ae_lt_top' hL_meas hL_int_lt.ne
      let u₁ : PosDistSpace d → ℂ := fun T ↦
        ((EReal.exp (G (T + L))).toReal : ℂ) * Complex.exp (((T + L) (φ m) : ℂ) * Complex.I)
      let u₂ : PosDistSpace d → ℂ := fun K ↦
        ((EReal.exp (G (K + L))).toReal : ℂ) * Complex.exp (-((K + L) (φ n) : ℂ) * Complex.I)
      have hprod_ae :
          (fun p : PosDistSpace d × PosDistSpace d ↦ g (shift (p, L))) =ᵐ[P.prod P]
            fun p ↦ u₁ p.1 * u₂ p.2 := by
        have h1 : ∀ᵐ p ∂(P.prod P), EReal.exp (G (p.1 + L)) < ∞ :=
          Measure.quasiMeasurePreserving_fst.ae hL_ae_lt
        have h2 : ∀ᵐ p ∂(P.prod P), EReal.exp (G (p.2 + L)) < ∞ :=
          Measure.quasiMeasurePreserving_snd.ae hL_ae_lt
        filter_upwards [h1, h2] with p hp1 hp2
        simp only [g, shift, F₂, EReal.exp_add, u₁, u₂, ENNReal.toReal_mul, Complex.ofReal_mul]
        have hexp_eq :
            Complex.exp ((((p.1 + L) (φ m) - (p.2 + L) (φ n) : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((p.1 + L) (φ m) : ℂ) * Complex.I) *
                Complex.exp (-((p.2 + L) (φ n) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp_eq]
        ring
      rw [integral_congr_ae hprod_ae, integral_prod_mul]
      have hconj : ∫ T : PosDistSpace d, u₁ T ∂P = star (H m L) := by
        dsimp only [H]
        rw [Complex.star_def, ← integral_conj]
        refine integral_congr_ae (ae_of_all _ fun T ↦ ?_)
        dsimp only [u₁]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2
        rw [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hconj]
    have hint_prod_L : Integrable (fun L : PosDistSpace d ↦ star (H m L) * H n L) Q :=
      (hg_shift_int.integral_prod_right).congr hae_slice
    refine ⟨hint_prod_L, ?_⟩
    rw [charFunStrongDual_def, integral_withDensity_eq_integral_toReal_smul₀ hexpF_ae hexpF_lt_top]
    have hstep1 :
        ∫ T : DistSpace d,
            (EReal.exp (F T)).toReal •
              Complex.exp
                (((StrongDual.evalCLM ℝ (TestSpace d)
                  (inclPos d (φ m) - thetaTest d (inclPos d (φ n)))) T : ℂ) * Complex.I) ∂μ =
          ∫ p : PosDistSpace d × PosDistSpace d, g p ∂ν := by
      simp only [StrongDual.evalCLM_apply]
      rw [hg_comp, ← integral_map (splitMap d).continuous.measurable.aemeasurable hg_meas_ν]
    rw [hstep1, hν_eq_map,
      integral_map hshift_cont.measurable.aemeasurable (hν_eq_map ▸ hg_meas_ν),
      integral_prod_symm _ hg_shift_int]
    exact integral_congr_ae hae_slice
  have hprod_int : ∀ m n : Fin N, Integrable (fun L : PosDistSpace d ↦ star (H m L) * H n L) Q :=
    fun m n ↦ (hchar_and_int m n).1
  have hchar_factor : ∀ m n : Fin N,
      charFunStrongDual (μ.withDensity fun T ↦ EReal.exp (F T))
          (StrongDual.evalCLM ℝ (TestSpace d) (inclPos d (φ m) - thetaTest d (inclPos d (φ n)))) =
        ∫ L : PosDistSpace d, star (H m L) * H n L ∂Q :=
    fun m n ↦ (hchar_and_int m n).2
  have hsum_eq :
      (∑ m : Fin N, ∑ n : Fin N,
        star (c m) *
          charFunStrongDual (μ.withDensity fun T ↦ EReal.exp (F T))
            (StrongDual.evalCLM ℝ (TestSpace d)
              (inclPos d (φ m) - thetaTest d (inclPos d (φ n)))) * c n) =
        ∫ L : PosDistSpace d,
          ((‖∑ n : Fin N, c n * H n L‖ ^ 2 : ℝ) : ℂ) ∂Q := by
    simp_rw [hchar_factor]
    have hfun :
        (fun L : PosDistSpace d ↦ ((‖∑ n : Fin N, c n * H n L‖ ^ 2 : ℝ) : ℂ)) =
          fun L ↦ ∑ m : Fin N, ∑ n : Fin N, star (c m) * (star (H m L) * H n L) * c n := by
      ext L
      have hsq : ((‖∑ n : Fin N, c n * H n L‖ ^ 2 : ℝ) : ℂ) =
          star (∑ n : Fin N, c n * H n L) * (∑ n : Fin N, c n * H n L) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hsq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_mul']
      ring
    rw [hfun]
    rw [integral_finsetSum Finset.univ (f := fun (m : Fin N) (L : PosDistSpace d) ↦
        ∑ n : Fin N, star (c m) * (star (H m L) * H n L) * c n)]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_finsetSum Finset.univ (f := fun (n : Fin N) (L : PosDistSpace d) ↦
          star (c m) * (star (H m L) * H n L) * c n)]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_mul_const, integral_const_mul]
      · exact fun n _ ↦ ((hprod_int m n).const_mul _).mul_const _
    · exact fun m _ ↦ integrable_finsetSum Finset.univ fun n _ ↦
        ((hprod_int m n).const_mul _).mul_const _
  rw [hsum_eq, integral_complex_ofReal, Complex.nonneg_iff]
  exact ⟨integral_nonneg fun _ ↦ sq_nonneg _, rfl⟩

end Theorem35

end Papers.arxiv_2308_01051
