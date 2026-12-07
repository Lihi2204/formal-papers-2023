/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobst Ziebell, "$\theta$-splitting
   Densities and Reflection Positivity", arXiv:2308.01051, https://arxiv.org/abs/2308.01051v2,
   DOI: https://doi.org/10.1007/s11005-024-01799-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01051.ThetaSplitting

import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# $\theta$-Model Spaces, General $\theta$-Splitting Corollary, and $\phi^4$ Example

Formalization of $\theta$-model spaces, Example 3.6 & Remark 3.7, Definition 3.8
(`def:ThetaSplittingGeneral`), Corollary 3.9, and Example 3.10 ($\phi^4$ Euclidean interaction on
Schwartz space) of Ziebell (*$\theta$-splitting Densities and Reflection Positivity*,
`arXiv:2308.01051v2`).

## Main declarations

* `Papers.arxiv_2308_01051.ThetaModelSpace`: $\theta$-model space $(X, j, \theta_X)$ on a
  locally convex real topological vector space $X$ with $\theta \circ j = j \circ \theta_X$.
* `Papers.arxiv_2308_01051.ThetaModelSpace.posKerSubmodule`,
  `Papers.arxiv_2308_01051.ThetaModelSpace.PosQuotient`,
  `Papers.arxiv_2308_01051.ThetaModelSpace.piPlusQuotient`: canonical quotient map
  $\pi^X_+ : X \to X / j^{-1}(\ker \pi_+)$.
* `Papers.arxiv_2308_01051.IsThetaSplittingOn`,
  `Papers.arxiv_2308_01051.isThetaSplittingOn_def`: $\theta$-splitting functions
  $F = G \circ \pi^X_+ + G \circ \pi^X_+ \circ \theta_X$ on a $\theta$-model space
  (`def:ThetaSplittingGeneral`).
* `Papers.arxiv_2308_01051.isReflectionPositive_withDensity_exp_of_isGaussian`: extension of
  Theorem 3.5 to arbitrary (possibly uncentered) $\theta$-invariant reflection positive Gaussian
  Borel measures on $\mathcal{D}^*_\beta$.
* `Papers.arxiv_2308_01051.isReflectionPositive_map_withDensity_exp_of_isThetaSplittingOn`:
  Corollary 3.9 (valid for every Gaussian Borel measure $\mu$ on a Suslin $\theta$-model space,
  centered or uncentered, via barrelled construction of the distributional mean and translation
  reduction to Theorem 3.5).
* `Papers.arxiv_2308_01051.testThetaModelSpace`,
  `Papers.arxiv_2308_01051.schwartzThetaModelSpace`,
  `Papers.arxiv_2308_01051.latticeThetaModelSpace`: the three Example 3.6 $\theta$-model
  spaces ($\mathcal{D}$, $\mathcal{S}$, and $\mathbb{R}^\Lambda$ on a $\theta$-symmetric discrete
  subset $\Lambda \subseteq \mathbb{R}^{d+1}$) along with Remark 3.7 Suslinness theorems.
* `Papers.arxiv_2308_01051.phi4Interaction`,
  `Papers.arxiv_2308_01051.isThetaSplittingOn_phi4Interaction`,
  `Papers.arxiv_2308_01051.isReflectionPositive_phi4_schwartz`: Example 3.10 ($\phi^4$ Euclidean
  field theory on Schwartz space).

## Source correspondence

* `document.tex`, Section 3 (`Reflection Positivity`):
  * $\theta$-model spaces (`lines 433–435`): `ThetaModelSpace`.
  * Example 3.6 & Remark 3.7 (`lines 436–441`): `testThetaModelSpace`,
    `schwartzThetaModelSpace`, `latticeThetaModelSpace`,
    `isSuslinSpace_testSpace`, `isSuslinSpace_schwartzSpace`, `isSuslinSpace_latticeSpace`.
  * `\label{def:ThetaSplittingGeneral}` (`lines 445–454`): `ThetaModelSpace.PosQuotient`,
    `ThetaModelSpace.piPlusQuotient`, `IsThetaSplittingOn`.
  * Corollary 3.9 (`lines 456–486`):
    `isReflectionPositive_map_withDensity_exp_of_isThetaSplittingOn`.
  * Example 3.10 (`lines 490–508`): `phi4Interaction`, `isThetaSplittingOn_phi4Interaction`,
    `isReflectionPositive_phi4_schwartz`.

## Formalization Notes

* Definition 3.8 (`def:ThetaSplittingGeneral`, lines 447–453) writes $G : X \to [-\infty, \infty]$
  while immediately composing $G \circ \pi^X_+$ with the quotient map
  $\pi^X_+ : X \to X / j^{-1}(\ker \pi_+)$ (used as such in line 472 of Corollary 3.9's proof);
  `IsThetaSplittingOn` types $G$ on `M.PosQuotient := X ⧸ j⁻¹(ker π_+)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_01051

open Bornology Complex Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ComplexConjugate ComplexOrder Distributions ENNReal Matrix Papers.arxiv_2308_01051
  SchwartzMap TestFunction Topology

section ThetaModelSpaceDefs

/-- A **$\theta$-model space** over $\mathbb{R}^{d+1}$ consists of a locally convex real
topological vector space $X$ equipped with a continuous linear map $j : X \to \mathcal{D}^*_\beta$
and a continuous linear operator $\theta_X : X \to X$ intertwining time reflection:
$\theta \circ j = j \circ \theta_X$. -/
@[ext]
structure ThetaModelSpace (d : ℕ) (X : Type*) [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] where
  /-- Continuous linear map $j : X \to \mathcal{D}^*_\beta$. -/
  toDist : X →L[ℝ] DistSpace d
  /-- Continuous linear operator $\theta_X : X \to X$. -/
  theta : X →L[ℝ] X
  /-- Intertwining identity $\theta(j(x)) = j(\theta_X(x))$ for all $x \in X$. -/
  thetaDual_toDist : ∀ x : X, thetaDual d (toDist x) = toDist (theta x)

namespace ThetaModelSpace

variable {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  (M : ThetaModelSpace d X)

/-- Composition form of the intertwining identity $\theta \circ j = j \circ \theta_X$. -/
theorem thetaDual_comp_toDist :
    (thetaDual d).toContinuousLinearMap.comp M.toDist = M.toDist.comp M.theta := by
  ext x φ
  exact DFunLike.congr_fun (M.thetaDual_toDist x) φ

/-- The submodule $j^{-1}(\ker \pi_+) = \ker(\pi_+ \circ j) \le X$. -/
@[expose] def posKerSubmodule : Submodule ℝ X :=
  LinearMap.ker ((piPlus d).comp M.toDist).toLinearMap

@[simp, grind =]
theorem mem_posKerSubmodule_iff {x : X} :
    x ∈ M.posKerSubmodule ↔ piPlus d (M.toDist x) = 0 :=
  Iff.rfl

/-- The quotient space $X / j^{-1}(\ker \pi_+)$. -/
abbrev PosQuotient : Type _ :=
  X ⧸ M.posKerSubmodule

/-- The canonical quotient linear map $\pi^X_+ : X \to X / j^{-1}(\ker \pi_+)$. -/
@[expose] def piPlusQuotient : X →ₗ[ℝ] M.PosQuotient :=
  M.posKerSubmodule.mkQ

@[simp, grind =]
theorem piPlusQuotient_apply (x : X) :
    M.piPlusQuotient x = Submodule.Quotient.mk x :=
  rfl

/-- Two elements of $X$ have equal images under $\pi^X_+$ if and only if their distributional
images agree on $\mathcal{D}_+$. -/
theorem piPlusQuotient_eq_iff {x y : X} :
    M.piPlusQuotient x = M.piPlusQuotient y ↔
      piPlus d (M.toDist x) = piPlus d (M.toDist y) := by
  rw [piPlusQuotient_apply, piPlusQuotient_apply, Submodule.Quotient.eq, mem_posKerSubmodule_iff,
    map_sub, map_sub, sub_eq_zero]

end ThetaModelSpace

/-- A function $F : X \to [-\infty, \infty]$ on a $\theta$-model space $M = (X, j, \theta_X)$ is
**$\theta$-splitting** if there exists a function
$G : X / j^{-1}(\ker \pi_+) \to [-\infty, \infty]$ such that
$F(x) = G(\pi^X_+ x) + G(\pi^X_+ (\theta_X x))$ for all $x \in X$. -/
@[expose] def IsThetaSplittingOn {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    (M : ThetaModelSpace d X) (F : X → EReal) : Prop :=
  ∃ G : M.PosQuotient → EReal, ∀ x : X,
    F x = G (M.piPlusQuotient x) + G (M.piPlusQuotient (M.theta x))

/-- Definitional unfolding of `Papers.arxiv_2308_01051.IsThetaSplittingOn`. -/
theorem isThetaSplittingOn_def {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    (M : ThetaModelSpace d X) (F : X → EReal) :
    IsThetaSplittingOn M F =
      (∃ G : M.PosQuotient → EReal, ∀ x : X,
        F x = G (M.piPlusQuotient x) + G (M.piPlusQuotient (M.theta x))) :=
  rfl

/-- Characterization of `Papers.arxiv_2308_01051.IsThetaSplittingOn`. -/
@[simp, grind =]
theorem isThetaSplittingOn_iff {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    (M : ThetaModelSpace d X) (F : X → EReal) :
    IsThetaSplittingOn M F ↔
      ∃ G : M.PosQuotient → EReal, ∀ x : X,
        F x = G (M.piPlusQuotient x) + G (M.piPlusQuotient (M.theta x)) :=
  Iff.rfl

/-- The strong dual $\mathcal{D}^*_\beta$ is locally convex. -/
scoped instance instLocallyConvexSpaceDistSpace (d : ℕ) : LocallyConvexSpace ℝ (DistSpace d) :=
  ContinuousLinearMap.instLocallyConvexSpace

/-- The tautological $\theta$-model space structure on $\mathcal{D}^*_\beta$ itself, on which
`IsThetaSplittingOn` coincides with `IsThetaSplitting`. -/
def distThetaModelSpace (d : ℕ) : ThetaModelSpace d (DistSpace d) where
  toDist := ContinuousLinearMap.id ℝ (DistSpace d)
  theta := (thetaDual d).toContinuousLinearMap
  thetaDual_toDist _ := rfl

end ThetaModelSpaceDefs

section UncenteredGaussianReductionAndGeneralSplitting

/-- Every Gaussian Borel measure $\nu$ on `DistSpace d` admits a continuous linear mean
distribution $m_0 \in \mathcal{D}^*_\beta$ satisfying $m_0(\phi) = \int T(\phi) \, d\nu(T)$ for all
$\phi \in \mathcal{D}$. -/
private lemma exists_mean_distSpace_of_isGaussian {d : ℕ} (ν : Measure (DistSpace d))
    [IsGaussian ν] :
    ∃ m₀ : DistSpace d, ∀ φ : TestSpace d, m₀ φ = ∫ T : DistSpace d, T φ ∂ν := by
  have hint (φ : TestSpace d) : Integrable (fun T : DistSpace d ↦ T φ) ν :=
    IsGaussian.integrable_dual_of_opensMeasurableSpace ν (StrongDual.evalCLM ℝ (TestSpace d) φ)
  let mLM : TestSpace d →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ ∫ T : DistSpace d, T φ ∂ν
      map_add' := fun φ ψ ↦ by
        have hfun : (fun T : DistSpace d ↦ T (φ + ψ)) = fun T ↦ T φ + T ψ :=
          funext fun T ↦ map_add T φ ψ
        rw [hfun]
        exact integral_add (hint φ) (hint ψ)
      map_smul' := fun c φ ↦ by
        have hfun : (fun T : DistSpace d ↦ T (c • φ)) = fun T ↦ c * T φ :=
          funext fun T ↦ by rw [map_smul, smul_eq_mul]
        simp only [RingHom.id_apply, smul_eq_mul, hfun]
        exact integral_const_mul c _ }
  let mSeminorm : Seminorm ℝ (TestSpace d) := (normSeminorm ℝ ℝ).comp mLM
  have hm_le : mSeminorm ≤ l2DualSeminorm ν := fun φ ↦ by
    change |∫ T : DistSpace d, T φ ∂ν| ≤ l2DualSeminorm ν φ
    rw [l2DualSeminorm_apply_of_isGaussian]
    have hmem : MemLp (StrongDual.evalCLM ℝ (TestSpace d) φ) 2 ν :=
      IsGaussian.memLp_dual_of_opensMeasurableSpace ν (StrongDual.evalCLM ℝ (TestSpace d) φ) 2
        (by simp)
    have hsq : (∫ T : DistSpace d, T φ ∂ν) ^ 2 ≤ ∫ T : DistSpace d, (T φ) ^ 2 ∂ν := by
      have hvar : 0 ≤ Var[StrongDual.evalCLM ℝ (TestSpace d) φ; ν] := variance_nonneg _ _
      rw [variance_eq_sub hmem] at hvar
      change 0 ≤ (∫ T : DistSpace d, T φ ^ 2 ∂ν) - (∫ T : DistSpace d, T φ ∂ν) ^ 2 at hvar
      linarith
    exact (Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hsq
  have hl2_cont : Continuous (l2DualSeminorm ν) :=
    continuous_l2DualSeminorm_of_isGaussian_of_isSuslinSpace
  have hm_cont_norm : Continuous mSeminorm := Seminorm.continuous_of_le hl2_cont hm_le
  have hm_cont : Continuous mLM := by
    refine continuous_of_continuousAt_zero mLM ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(hm_cont_norm.tendsto' 0 0 (map_zero _)) (Iio_mem_nhds hε)] with φ hφ
    simpa [Real.dist_eq, mSeminorm] using hφ
  exact ⟨⟨mLM, hm_cont⟩, fun _ ↦ rfl⟩

/-- Translating a Gaussian measure $\nu$ on `DistSpace d` by the negation of its mean distribution
produces a centered Gaussian measure. -/
private lemma isCenteredGaussian_map_sub_mean {d : ℕ} (ν : Measure (DistSpace d)) [IsGaussian ν]
    {m₀ : DistSpace d} (hm₀ : ∀ φ : TestSpace d, m₀ φ = ∫ T : DistSpace d, T φ ∂ν) :
    IsCenteredGaussian (ν.map fun T : DistSpace d ↦ T - m₀) := by
  let ν₀ : Measure (DistSpace d) := ν.map fun T : DistSpace d ↦ T - m₀
  have hsub_meas : Measurable (fun T : DistSpace d ↦ T - m₀) :=
    (continuous_id.sub continuous_const).measurable
  have _ : IsFiniteMeasure ν₀ := inferInstance
  have hchar_eval : ∀ φ : TestSpace d,
      charFunStrongDual ν₀ (StrongDual.evalCLM ℝ (TestSpace d) φ) =
        Complex.exp (-((Var[StrongDual.evalCLM ℝ (TestSpace d) φ; ν] : ℝ) : ℂ) / 2) := fun φ ↦ by
    rw [charFunStrongDual_def, integral_map hsub_meas.aemeasurable (by fun_prop)]
    simp only [StrongDual.evalCLM_apply, sub_apply]
    have hfun :
        (fun T : DistSpace d ↦ Complex.exp (((T φ - m₀ φ : ℝ) : ℂ) * Complex.I)) =
          fun T : DistSpace d ↦
            Complex.exp (-((m₀ φ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((T φ : ℝ) : ℂ) * Complex.I) := funext fun T ↦ by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hfun, integral_const_mul]
    have hg := IsGaussian.charFunStrongDual_eq (μ := ν) (StrongDual.evalCLM ℝ (TestSpace d) φ)
    rw [charFunStrongDual_def] at hg
    simp only [StrongDual.evalCLM_apply] at hg
    have hm_int : ∫ x : DistSpace d, ((x φ : ℝ) : ℂ) ∂ν = (m₀ φ : ℂ) := by
      rw [integral_complex_ofReal, hm₀ φ]
    rw [hg, hm_int, ← Complex.exp_add]
    congr 1
    ring
  have hq_cont : Continuous (l2DualSeminorm ν) :=
    continuous_l2DualSeminorm_of_isGaussian_of_isSuslinSpace
  let hmem_c : ∀ η : TestSpace d, MemLp (fun T : DistSpace d ↦ T η - m₀ η) 2 ν := fun η ↦
    (IsGaussian.memLp_dual_of_opensMeasurableSpace ν
      (StrongDual.evalCLM ℝ (TestSpace d) η) 2 (by simp)).sub (memLp_const _)
  have hvar_eq : ∀ η : TestSpace d,
      Var[StrongDual.evalCLM ℝ (TestSpace d) η; ν] =
        ‖(hmem_c η).toLp (fun T : DistSpace d ↦ T η - m₀ η)‖ ^ 2 := fun η ↦ by
    rw [MemLp.norm_toLp_sq,
      variance_eq_integral
        (StrongDual.evalCLM ℝ (TestSpace d) η).continuous.measurable.aemeasurable]
    have hm : ν[StrongDual.evalCLM ℝ (TestSpace d) η] = m₀ η := (hm₀ η).symm
    rw [hm]
    refine integral_congr_ae (ae_of_all _ fun T ↦ ?_)
    simp [StrongDual.evalCLM_apply]
  let qVar : Seminorm ℝ (TestSpace d) :=
    { toFun := fun φ ↦ √(Var[StrongDual.evalCLM ℝ (TestSpace d) φ; ν])
      map_zero' := by
        have h0 : (StrongDual.evalCLM ℝ (TestSpace d) 0 : DistSpace d → ℝ) = fun _ ↦ 0 := by
          ext T; simp
        change √(Var[⇑(StrongDual.evalCLM ℝ (TestSpace d) 0); ν]) = 0
        rw [h0, variance_eq_integral aemeasurable_const]
        simp
      add_le' := fun φ ψ ↦ by
        rw [hvar_eq (φ + ψ), hvar_eq φ, hvar_eq ψ, Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        have hadd_lp :
            (hmem_c (φ + ψ)).toLp (fun T : DistSpace d ↦ T (φ + ψ) - m₀ (φ + ψ)) =
              (hmem_c φ).toLp (fun T : DistSpace d ↦ T φ - m₀ φ) +
                (hmem_c ψ).toLp (fun T : DistSpace d ↦ T ψ - m₀ ψ) := by
          apply Lp.ext
          filter_upwards [(hmem_c (φ + ψ)).coeFn_toLp,
            Lp.coeFn_add ((hmem_c φ).toLp (fun T : DistSpace d ↦ T φ - m₀ φ))
              ((hmem_c ψ).toLp (fun T : DistSpace d ↦ T ψ - m₀ ψ)),
            (hmem_c φ).coeFn_toLp, (hmem_c ψ).coeFn_toLp] with T h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4, map_add, map_add]
          ring
        rw [hadd_lp]
        exact norm_add_le _ _
      neg' := fun φ ↦ by
        have hneg : (StrongDual.evalCLM ℝ (TestSpace d) (-φ) : DistSpace d → ℝ) =
            -(StrongDual.evalCLM ℝ (TestSpace d) φ : DistSpace d → ℝ) := by
          ext T; simp
        change √(Var[⇑(StrongDual.evalCLM ℝ (TestSpace d) (-φ)); ν]) =
          √(Var[⇑(StrongDual.evalCLM ℝ (TestSpace d) φ); ν])
        rw [hneg, variance_neg]
      smul' := fun c φ ↦ by
        have hsmul : (StrongDual.evalCLM ℝ (TestSpace d) (c • φ) : DistSpace d → ℝ) =
            c • (StrongDual.evalCLM ℝ (TestSpace d) φ : DistSpace d → ℝ) := by
          ext T; simp
        change √(Var[⇑(StrongDual.evalCLM ℝ (TestSpace d) (c • φ)); ν]) =
          ‖c‖ * √(Var[⇑(StrongDual.evalCLM ℝ (TestSpace d) φ); ν])
        rw [hsmul, variance_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
          Real.norm_eq_abs] }
  have hqVar_sq (φ : TestSpace d) :
      qVar φ ^ 2 = Var[StrongDual.evalCLM ℝ (TestSpace d) φ; ν] :=
    Real.sq_sqrt (variance_nonneg _ _)
  have hqVar_hilb : qVar.IsHilbert := by
    have hvar_lp (η : TestSpace d) :
        qVar η = ‖(hmem_c η).toLp (fun T : DistSpace d ↦ T η - m₀ η)‖ := by
      change √(Var[StrongDual.evalCLM ℝ (TestSpace d) η; ν]) = _
      rw [hvar_eq η, Real.sqrt_sq (norm_nonneg _)]
    intro φ ψ
    simp only [hvar_lp]
    have hadd_lp :
        (hmem_c (φ + ψ)).toLp (fun T : DistSpace d ↦ T (φ + ψ) - m₀ (φ + ψ)) =
          (hmem_c φ).toLp (fun T : DistSpace d ↦ T φ - m₀ φ) +
            (hmem_c ψ).toLp (fun T : DistSpace d ↦ T ψ - m₀ ψ) := by
      apply Lp.ext
      filter_upwards [(hmem_c (φ + ψ)).coeFn_toLp,
        Lp.coeFn_add ((hmem_c φ).toLp (fun T : DistSpace d ↦ T φ - m₀ φ))
          ((hmem_c ψ).toLp (fun T : DistSpace d ↦ T ψ - m₀ ψ)),
        (hmem_c φ).coeFn_toLp, (hmem_c ψ).coeFn_toLp] with T h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4, map_add, map_add]
      ring
    have hsub_lp :
        (hmem_c (φ - ψ)).toLp (fun T : DistSpace d ↦ T (φ - ψ) - m₀ (φ - ψ)) =
          (hmem_c φ).toLp (fun T : DistSpace d ↦ T φ - m₀ φ) -
            (hmem_c ψ).toLp (fun T : DistSpace d ↦ T ψ - m₀ ψ) := by
      apply Lp.ext
      filter_upwards [(hmem_c (φ - ψ)).coeFn_toLp,
        Lp.coeFn_sub ((hmem_c φ).toLp (fun T : DistSpace d ↦ T φ - m₀ φ))
          ((hmem_c ψ).toLp (fun T : DistSpace d ↦ T ψ - m₀ ψ)),
        (hmem_c φ).coeFn_toLp, (hmem_c ψ).coeFn_toLp] with T h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4, map_sub, map_sub]
      ring
    rw [hadd_lp, hsub_lp]
    exact parallelogram_law_with_norm_mul ℝ _ _
  have hqVar_le : qVar ≤ l2DualSeminorm ν := fun φ ↦ by
    change √(Var[StrongDual.evalCLM ℝ (TestSpace d) φ; ν]) ≤ l2DualSeminorm ν φ
    rw [l2DualSeminorm_apply_of_isGaussian]
    have hmem : MemLp (StrongDual.evalCLM ℝ (TestSpace d) φ) 2 ν :=
      IsGaussian.memLp_dual_of_opensMeasurableSpace ν (StrongDual.evalCLM ℝ (TestSpace d) φ) 2
        (by simp)
    exact Real.sqrt_le_sqrt (variance_le_expectation_sq hmem.aestronglyMeasurable)
  have hqVar_cont : Continuous qVar := Seminorm.continuous_of_le hq_cont hqVar_le
  have _ : IsNuclearSpace ℝ (TestSpace d) := TestFunction.isNuclearSpace ⊤
  exact (isCenteredGaussian_of_charFunStrongDual_eval_eq_of_isNuclearSpace hqVar_cont hqVar_hilb
    fun φ ↦ by rw [hchar_eval φ, hqVar_sq φ]).1

/-- **Reflection positivity under $\theta$-splitting densities (general Gaussian case)**: for any
(possibly uncentered) $\theta$-invariant reflection positive Gaussian Borel measure $\nu$ on
$\mathcal{D}^*_\beta$, translating by the $\theta$-fixed distributional mean $m_0$ reduces to the
centered case while preserving reflection positivity and $\theta$-splitting. -/
theorem isReflectionPositive_withDensity_exp_of_isGaussian {d : ℕ}
    {ν : Measure (DistSpace d)} [IsGaussian ν] (hTheta : IsThetaInvariant ν)
    (hRP : IsReflectionPositive ν) {F : DistSpace d → EReal}
    (hF_meas : NullMeasurable F ν) (hF_split : IsThetaSplitting F)
    (hF_int : ∫⁻ T, EReal.exp (F T) ∂ν < ∞) :
    IsReflectionPositive (ν.withDensity fun T ↦ EReal.exp (F T)) := by
  obtain ⟨m₀, hm₀⟩ := exists_mean_distSpace_of_isGaussian ν
  have hm₀_theta : thetaDual d m₀ = m₀ := by
    ext φ
    rw [thetaDual_apply, hm₀ (thetaTest d φ), hm₀ φ]
    have hcont : Continuous fun T : DistSpace d ↦ T φ := continuous_eval_const φ
    have hmap : ∫ T : DistSpace d, T φ ∂(ν.map (thetaDual d)) =
        ∫ T : DistSpace d, thetaDual d T φ ∂ν :=
      integral_map (thetaDual d : DistSpace d →L[ℝ] DistSpace d).continuous.measurable.aemeasurable
        hcont.aestronglyMeasurable
    rw [hTheta] at hmap
    exact hmap.symm
  let subM : DistSpace d → DistSpace d := fun T ↦ T - m₀
  let addM : DistSpace d → DistSpace d := fun T ↦ T + m₀
  have hsub_cont : Continuous subM := continuous_id.sub continuous_const
  have hadd_cont : Continuous addM := continuous_id.add continuous_const
  let ν₀ : Measure (DistSpace d) := ν.map subM
  have _ : IsCenteredGaussian ν₀ := isCenteredGaussian_map_sub_mean ν hm₀
  have hν₀_theta : IsThetaInvariant ν₀ := by
    let td : DistSpace d → DistSpace d := thetaDual d
    have htd : Measurable td := (thetaDual d : DistSpace d →L[ℝ] DistSpace d).continuous.measurable
    change ν₀.map td = ν₀
    dsimp only [ν₀]
    rw [Measure.map_map htd hsub_cont.measurable]
    have hcomp : td ∘ subM = subM ∘ td := funext fun T ↦ by
      ext φ
      simp [td, subM, map_sub, hm₀_theta]
    rw [hcomp, ← Measure.map_map hsub_cont.measurable htd]
    have hTheta' : ν.map td = ν := hTheta
    rw [hTheta']
  have hchar_shift : ∀ (μ' : Measure (DistSpace d)) [IsFiniteMeasure μ']
      (φ ψ : PosTestSpace d),
      charFunStrongDual (μ'.map addM)
          (StrongDual.evalCLM ℝ (TestSpace d) (inclPos d φ - thetaTest d (inclPos d ψ))) =
        Complex.exp (((m₀ (inclPos d φ) : ℝ) : ℂ) * Complex.I) *
          charFunStrongDual μ'
            (StrongDual.evalCLM ℝ (TestSpace d) (inclPos d φ - thetaTest d (inclPos d ψ))) *
          star (Complex.exp (((m₀ (inclPos d ψ) : ℝ) : ℂ) * Complex.I)) := by
    intro μ' _ φ ψ
    rw [charFunStrongDual_def, charFunStrongDual_def,
      integral_map hadd_cont.measurable.aemeasurable (by fun_prop)]
    simp only [StrongDual.evalCLM_apply]
    have hm_theta : m₀ (thetaTest d (inclPos d ψ)) = m₀ (inclPos d ψ) := by
      calc
        m₀ (thetaTest d (inclPos d ψ)) = thetaDual d m₀ (inclPos d ψ) := rfl
        _ = m₀ (inclPos d ψ) := by rw [hm₀_theta]
    have hstar_exp :
        star (Complex.exp (((m₀ (inclPos d ψ) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-((m₀ (inclPos d ψ) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal, Complex.conj_I]
    rw [hstar_exp, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun T ↦ ?_)
    dsimp only [addM]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [add_apply, map_sub, hm_theta]
    push_cast
    ring
  have hRP_shift_iff : ∀ (μ' : Measure (DistSpace d)) [IsFiniteMeasure μ'],
      IsReflectionPositive (μ'.map addM) ↔ IsReflectionPositive μ' := by
    intro μ' _
    simp only [isReflectionPositive_iff_fin]
    have hnorm1_left (a : ℝ) :
        Complex.exp (-((a : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((a : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have harg : -((a : ℝ) : ℂ) * Complex.I + ((a : ℝ) : ℂ) * Complex.I = 0 := by ring
      rw [harg, Complex.exp_zero]
    have hstar_plus (a : ℝ) :
        star (Complex.exp (((a : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-((a : ℝ) : ℂ) * Complex.I) := by
      have heq : (a : ℂ) * -Complex.I = -((a : ℝ) : ℂ) * Complex.I := by ring
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        heq]
    have hstar_minus (a : ℝ) :
        star (Complex.exp (-((a : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((a : ℝ) : ℂ) * Complex.I) := by
      have h := hstar_plus (-a)
      have heq1 : (((-a : ℝ) : ℂ) * Complex.I) = -((a : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have heq2 : -((-a : ℝ) : ℂ) * Complex.I = ((a : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      simpa only [heq1, heq2] using h
    constructor
    · intro h N φ c
      let c' : Fin N → ℂ := fun m ↦
        Complex.exp (((m₀ (inclPos d (φ m)) : ℝ) : ℂ) * Complex.I) * c m
      have h0 := h N φ c'
      refine le_of_le_of_eq h0 ?_
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hchar_shift μ' (φ m) (φ n)]
      dsimp only [c']
      rw [star_mul']
      simp only [hstar_plus]
      have h1 := hnorm1_left (m₀ (inclPos d (φ m)))
      have h2 := hnorm1_left (m₀ (inclPos d (φ n)))
      set em := Complex.exp (((m₀ (inclPos d (φ m)) : ℝ) : ℂ) * Complex.I)
      set em_neg := Complex.exp (-((m₀ (inclPos d (φ m)) : ℝ) : ℂ) * Complex.I)
      set en := Complex.exp (((m₀ (inclPos d (φ n)) : ℝ) : ℂ) * Complex.I)
      set en_neg := Complex.exp (-((m₀ (inclPos d (φ n)) : ℝ) : ℂ) * Complex.I)
      set ch := charFunStrongDual μ'
        (StrongDual.evalCLM ℝ (TestSpace d) (inclPos d (φ m) - thetaTest d (inclPos d (φ n))))
      calc
        em_neg * star (c m) * (em * ch * en_neg) * (en * c n)
          = (star (c m) * (em_neg * em)) * ch * ((en_neg * en) * c n) := by ring
        _ = star (c m) * ch * c n := by rw [h1, h2, mul_one, one_mul]
    · intro h N φ c
      let c' : Fin N → ℂ := fun m ↦
        Complex.exp (-((m₀ (inclPos d (φ m)) : ℝ) : ℂ) * Complex.I) * c m
      have h0 := h N φ c'
      refine le_of_le_of_eq h0 ?_
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hchar_shift μ' (φ m) (φ n)]
      dsimp only [c']
      rw [star_mul']
      simp only [hstar_minus, hstar_plus]
      set em := Complex.exp (((m₀ (inclPos d (φ m)) : ℝ) : ℂ) * Complex.I)
      set en_neg := Complex.exp (-((m₀ (inclPos d (φ n)) : ℝ) : ℂ) * Complex.I)
      set ch := charFunStrongDual μ'
        (StrongDual.evalCLM ℝ (TestSpace d) (inclPos d (φ m) - thetaTest d (inclPos d (φ n))))
      have halg :
          em * star (c m) * ch * (en_neg * c n) =
            star (c m) * (em * ch * en_neg) * c n := by
        ring
      exact halg
  have hν_eq : ν₀.map addM = ν := by
    dsimp only [ν₀]
    rw [Measure.map_map hadd_cont.measurable hsub_cont.measurable]
    have hid : addM ∘ subM = id := funext fun T ↦ sub_add_cancel T m₀
    rw [hid, Measure.map_id]
  have hν₀_RP : IsReflectionPositive ν₀ :=
    (hRP_shift_iff ν₀).mp (hν_eq.symm ▸ hRP)
  let F₀ : DistSpace d → EReal := F ∘ addM
  have hF₀_comp_sub : F₀ ∘ subM = F := funext fun T ↦ by
    simp [F₀, addM, subM]
  have hF₀_meas : NullMeasurable F₀ ν₀ :=
    nullMeasurable_of_comp_continuous hsub_cont (hF₀_comp_sub.symm ▸ hF_meas)
  have hF₀_split : IsThetaSplitting F₀ := by
    obtain ⟨G, hG⟩ := hF_split
    refine ⟨fun S ↦ G (S + piPlus d m₀), fun T ↦ ?_⟩
    simp only [F₀, Function.comp_apply, addM, hG (T + m₀), map_add, hm₀_theta]
  have hexpF₀_ae : AEMeasurable (fun T ↦ EReal.exp (F₀ T)) ν₀ :=
    EReal.measurable_exp.comp_aemeasurable hF₀_meas.aemeasurable
  have hF₀_int : ∫⁻ T, EReal.exp (F₀ T) ∂ν₀ < ∞ := by
    rw [lintegral_map' hexpF₀_ae hsub_cont.measurable.aemeasurable]
    have hfun : (fun T : DistSpace d ↦ EReal.exp (F₀ (subM T))) = fun T ↦ EReal.exp (F T) :=
      funext fun T ↦ by rw [← Function.comp_apply (f := F₀), hF₀_comp_sub]
    rw [hfun]
    exact hF_int
  have hRP₀ := isReflectionPositive_withDensity_exp_of_isThetaSplitting hν₀_theta hν₀_RP
    hF₀_meas hF₀_split hF₀_int
  have _ : IsFiniteMeasure (ν₀.withDensity fun T ↦ EReal.exp (F₀ T)) :=
    isFiniteMeasure_withDensity_exp hF₀_int
  have hRP_mapped : IsReflectionPositive ((ν₀.withDensity fun T ↦ EReal.exp (F₀ T)).map addM) :=
    (hRP_shift_iff _).mpr hRP₀
  have hmap_wd :
      (ν₀.withDensity fun T ↦ EReal.exp (F₀ T)).map addM =
        ν.withDensity fun T ↦ EReal.exp (F T) := by
    ext B hB
    rw [Measure.map_apply hadd_cont.measurable hB,
      withDensity_apply _ (hadd_cont.measurable hB),
      withDensity_apply _ hB]
    have h1 :
        ∫⁻ T in addM ⁻¹' B, EReal.exp (F₀ T) ∂ν₀ =
          ∫⁻ T, (addM ⁻¹' B).indicator (fun S ↦ EReal.exp (F₀ S)) T ∂ν₀ :=
      lintegral_indicator (hadd_cont.measurable hB) _ |>.symm
    have h2 :
        ∫⁻ T in B, EReal.exp (F T) ∂ν =
          ∫⁻ T, B.indicator (fun S ↦ EReal.exp (F S)) T ∂ν :=
      lintegral_indicator hB _ |>.symm
    rw [h1, h2]
    have hind_ae : AEMeasurable ((addM ⁻¹' B).indicator fun S ↦ EReal.exp (F₀ S)) ν₀ :=
      hexpF₀_ae.indicator (hadd_cont.measurable hB)
    rw [lintegral_map' hind_ae hsub_cont.measurable.aemeasurable]
    refine lintegral_congr fun T ↦ ?_
    have hsub_add : addM (subM T) = T := sub_add_cancel T m₀
    by_cases hTB : T ∈ B
    · have hmem : subM T ∈ addM ⁻¹' B := by simpa [mem_preimage, hsub_add] using hTB
      simp [hTB, hmem, F₀, hsub_add]
    · have hnot : subM T ∉ addM ⁻¹' B := by simpa [mem_preimage, hsub_add] using hTB
      simp [hTB, hnot]
  exact hmap_wd ▸ hRP_mapped

/-- **General $\theta$-splitting pushforward theorem**: let $(X, j)$ be a Suslin $\theta$-model
space and let $\mu$ be a Gaussian Borel measure on $X$ such that $j_* \mu$ is $\theta$-invariant
and reflection positive. Then for every $\mu$-measurable $\theta$-splitting function
$F : X \to [-\infty, \infty]$ on $(X, j)$ with $\int^- \exp(F) \, d\mu < \infty$, the pushforward
measure $\omega = j_*(\exp[F] \cdot \mu)$ on $\mathcal{D}^*_\beta$ is reflection positive. -/
theorem isReflectionPositive_map_withDensity_exp_of_isThetaSplittingOn {d : ℕ} {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [IsSuslinSpace X]
    [MeasurableSpace X] [BorelSpace X] (M : ThetaModelSpace d X)
    {μ : Measure X} [IsGaussian μ]
    (hTheta : IsThetaInvariant (μ.map M.toDist))
    (hRP : IsReflectionPositive (μ.map M.toDist))
    {F : X → EReal} (hF_meas : NullMeasurable F μ)
    (hF_split : IsThetaSplittingOn M F)
    (hF_int : ∫⁻ x, EReal.exp (F x) ∂μ < ∞) :
    IsReflectionPositive ((μ.withDensity fun x ↦ EReal.exp (F x)).map M.toDist) := by
  classical
  obtain ⟨G, hG⟩ := hF_split
  let G₂ : PosDistSpace d → EReal := fun T ↦
    if h : ∃ x : X, T = piPlus d (M.toDist x) then
      G (M.piPlusQuotient h.choose)
    else 0
  have hG₂_eval : ∀ x : X, G₂ (piPlus d (M.toDist x)) = G (M.piPlusQuotient x) := fun x ↦ by
    have hex : ∃ y : X, piPlus d (M.toDist x) = piPlus d (M.toDist y) := ⟨x, rfl⟩
    have hd : G₂ (piPlus d (M.toDist x)) = G (M.piPlusQuotient hex.choose) := dite_eq_left hex
    rw [hd]
    have hquot : M.piPlusQuotient hex.choose = M.piPlusQuotient x :=
      M.piPlusQuotient_eq_iff.mpr hex.choose_spec.symm
    rw [hquot]
  let F₂ : DistSpace d → EReal := fun T ↦ G₂ (piPlus d T) + G₂ (piPlus d (thetaDual d T))
  have hF₂_split : IsThetaSplitting F₂ := ⟨G₂, fun _ ↦ rfl⟩
  have hF₂_comp : F₂ ∘ M.toDist = F := funext fun x ↦ by
    simp only [Function.comp_apply, F₂, M.thetaDual_toDist, hG₂_eval, hG x]
  let ν : Measure (DistSpace d) := μ.map M.toDist
  have _ : IsGaussian ν := isGaussian_map_of_measurable M.toDist.continuous.measurable
  have hF₂_meas : NullMeasurable F₂ ν :=
    nullMeasurable_of_comp_continuous M.toDist.continuous (hF₂_comp.symm ▸ hF_meas)
  have hexpF₂_ae : AEMeasurable (fun T ↦ EReal.exp (F₂ T)) ν :=
    EReal.measurable_exp.comp_aemeasurable hF₂_meas.aemeasurable
  have hF₂_int : ∫⁻ T, EReal.exp (F₂ T) ∂ν < ∞ := by
    rw [lintegral_map' hexpF₂_ae M.toDist.continuous.measurable.aemeasurable]
    have hfun : (fun x : X ↦ EReal.exp (F₂ (M.toDist x))) = fun x ↦ EReal.exp (F x) :=
      funext fun x ↦ by rw [← Function.comp_apply (f := F₂), hF₂_comp]
    rw [hfun]
    exact hF_int
  have hRP_ν := isReflectionPositive_withDensity_exp_of_isGaussian hTheta hRP hF₂_meas
    hF₂_split hF₂_int
  have hmap_eq :
      (μ.withDensity fun x ↦ EReal.exp (F x)).map M.toDist =
        ν.withDensity fun T ↦ EReal.exp (F₂ T) := by
    ext B hB
    rw [Measure.map_apply M.toDist.continuous.measurable hB,
      withDensity_apply _ (M.toDist.continuous.measurable hB),
      withDensity_apply _ hB,
      ← lintegral_indicator (M.toDist.continuous.measurable hB),
      ← lintegral_indicator hB]
    have hind_ae : AEMeasurable (B.indicator fun T ↦ EReal.exp (F₂ T)) ν :=
      hexpF₂_ae.indicator hB
    rw [lintegral_map' hind_ae M.toDist.continuous.measurable.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : M.toDist x ∈ B
    · have hpre : x ∈ M.toDist ⁻¹' B := hx
      have hFx : F₂ (M.toDist x) = F x := congrFun hF₂_comp x
      simp [hx, hpre, hFx]
    · have hpre : x ∉ M.toDist ⁻¹' B := hx
      simp [hx, hpre]
  rwa [hmap_eq]

end UncenteredGaussianReductionAndGeneralSplitting

section ModelSpaceExamplesAndSuslin

/-- The test-function space $\mathcal{D}(\mathbb{R}^{d+1})$ with its canonical $L^2$-pairing
injection into $\mathcal{D}^*_\beta$ and time reflection $\theta$ as a $\theta$-model space. -/
def testThetaModelSpace (d : ℕ) : ThetaModelSpace d (TestSpace d) where
  toDist := TestFunction.toStrongDualCLM (E := SpaceTime d) volume
  theta := (thetaTest d).toContinuousLinearMap
  thetaDual_toDist φ := by
    ext ψ
    rw [thetaDual_apply]
    change (TestFunction.toStrongDualCLM (E := SpaceTime d) (volume : Measure (SpaceTime d)) φ)
        (thetaTest d ψ) =
      (TestFunction.toStrongDualCLM (E := SpaceTime d) (volume : Measure (SpaceTime d))
        (thetaTest d φ)) ψ
    rw [TestFunction.toStrongDualCLM_apply (volume : Measure (SpaceTime d)),
      TestFunction.toStrongDualCLM_apply (volume : Measure (SpaceTime d))]
    have heq :
        ∫ x : SpaceTime d, thetaTest d ψ x * φ x =
          ∫ x : SpaceTime d, ψ x * φ (timeReflectionCLE d x) := by
      calc
        ∫ x : SpaceTime d, thetaTest d ψ x * φ x
          = ∫ x : SpaceTime d,
              (fun y ↦ ψ y * φ (timeReflectionCLE d y)) (timeReflectionCLE d x) := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            simp
        _ = ∫ y : SpaceTime d, ψ y * φ (timeReflectionCLE d y)
              ∂((volume : Measure (SpaceTime d)).map (timeReflectionCLE d)) := by
            symm
            exact integral_map (timeReflectionCLE d).continuous.measurable.aemeasurable
              (ψ.continuous.mul (φ.continuous.comp (timeReflectionCLE d).continuous)
                ).aestronglyMeasurable
        _ = ∫ y : SpaceTime d, ψ y * φ (timeReflectionCLE d y) := by
            rw [measure_map_timeReflectionCLE]
    rw [heq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp

@[simp, grind =]
theorem testThetaModelSpace_toDist (d : ℕ) :
    (testThetaModelSpace d).toDist =
      TestFunction.toStrongDualCLM (E := SpaceTime d) volume := by
  rfl

@[simp, grind =]
theorem testThetaModelSpace_theta (d : ℕ) :
    (testThetaModelSpace d).theta = (thetaTest d).toContinuousLinearMap := by
  rfl

/-- Continuous linear time-reflection operator $\theta : \mathcal{S}(\mathbb{R}^{d+1}) \to
\mathcal{S}(\mathbb{R}^{d+1})$ on Schwartz functions. -/
@[expose] def thetaSchwartz (d : ℕ) : 𝓢(SpaceTime d, ℝ) →L[ℝ] 𝓢(SpaceTime d, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (timeReflectionCLE d)

@[simp, grind =]
theorem thetaSchwartz_apply (d : ℕ) (φ : 𝓢(SpaceTime d, ℝ)) (x : SpaceTime d) :
    thetaSchwartz d φ x = φ (timeReflectionCLE d x) :=
  rfl

/-- The Schwartz space $\mathcal{S}(\mathbb{R}^{d+1})$ with its canonical $L^2$-pairing injection
into $\mathcal{D}^*_\beta$ and time reflection `thetaSchwartz d` as a $\theta$-model space. -/
@[expose] def schwartzThetaModelSpace (d : ℕ) : ThetaModelSpace d 𝓢(SpaceTime d, ℝ) where
  toDist := SchwartzMap.toTestFunctionDualCLM (E := SpaceTime d) volume
  theta := thetaSchwartz d
  thetaDual_toDist φ := by
    ext ψ
    rw [thetaDual_apply]
    change (SchwartzMap.toTestFunctionDualCLM (E := SpaceTime d) (volume : Measure (SpaceTime d))
        φ) (thetaTest d ψ) =
      (SchwartzMap.toTestFunctionDualCLM (E := SpaceTime d) (volume : Measure (SpaceTime d))
        (thetaSchwartz d φ)) ψ
    rw [SchwartzMap.toTestFunctionDualCLM_apply (volume : Measure (SpaceTime d)),
      SchwartzMap.toTestFunctionDualCLM_apply (volume : Measure (SpaceTime d))]
    calc
      ∫ x : SpaceTime d, thetaTest d ψ x * φ x
        = ∫ x : SpaceTime d,
            (fun y ↦ ψ y * φ (timeReflectionCLE d y)) (timeReflectionCLE d x) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp
      _ = ∫ y : SpaceTime d, ψ y * φ (timeReflectionCLE d y)
            ∂((volume : Measure (SpaceTime d)).map (timeReflectionCLE d)) := by
          symm
          exact integral_map (timeReflectionCLE d).continuous.measurable.aemeasurable
            (ψ.continuous.mul (φ.continuous.comp (timeReflectionCLE d).continuous)
              ).aestronglyMeasurable
      _ = ∫ y : SpaceTime d, ψ y * thetaSchwartz d φ y := by
          rw [measure_map_timeReflectionCLE]
          rfl

@[simp, grind =]
theorem schwartzThetaModelSpace_toDist (d : ℕ) :
    (schwartzThetaModelSpace d).toDist =
      SchwartzMap.toTestFunctionDualCLM (E := SpaceTime d) volume :=
  rfl

@[simp, grind =]
theorem schwartzThetaModelSpace_theta (d : ℕ) :
    (schwartzThetaModelSpace d).theta = thetaSchwartz d :=
  rfl

/-- On any closed discrete subset $\Lambda \subseteq \mathbb{R}^{d+1}$, every compact subset
intersects $\Lambda$ in a finite set, so point-evaluation sums $\sum_{x \in \Lambda} f(x) \psi(x)$
have finite support for every test function $\psi \in \mathcal{D}$. -/
private lemma finite_inter_tsupport_of_closed_discrete {d : ℕ} {Λ : Set (SpaceTime d)}
    (hΛ_closed : IsClosed Λ) (hΛ_disc : IsDiscrete Λ) (K : Set (SpaceTime d))
    (hK : IsCompact K) : (K ∩ Λ).Finite :=
  (hK.inter_right hΛ_closed).finite (hΛ_disc.mono inter_subset_right)

private lemma lattice_test_finite_support {d : ℕ} {Λ : Set (SpaceTime d)}
    (hΛ_closed : IsClosed Λ) (hΛ_disc : IsDiscrete Λ) (ψ : TestSpace d) :
    ({x : Λ | ψ (x : SpaceTime d) ≠ 0}).Finite := by
  have hK : (tsupport (ψ : SpaceTime d → ℝ) ∩ Λ).Finite :=
    finite_inter_tsupport_of_closed_discrete hΛ_closed hΛ_disc _ ψ.hasCompactSupport
  refine (hK.preimage Subtype.val_injective.injOn).subset fun x hx ↦ ?_
  exact ⟨subset_tsupport _ hx, x.2⟩

/-- Canonical continuous linear distributional injection $j_\Lambda : (\Lambda \to \mathbb{R}) \to
\mathcal{D}^*_\beta$ sending a lattice configuration $f : \Lambda \to \mathbb{R}$ on a closed
discrete subset $\Lambda \subseteq \mathbb{R}^{d+1}$ to $j_\Lambda(f)(\psi) =
\sum_{x \in \Lambda} f(x) \psi(x)$. -/
def latticeToDistCLM {d : ℕ} (Λ : Set (SpaceTime d)) (hΛ_closed : IsClosed Λ)
    (hΛ_disc : IsDiscrete Λ) : (Λ → ℝ) →L[ℝ] DistSpace d := by
  classical
  let hfin_supp := lattice_test_finite_support hΛ_closed hΛ_disc
  let evalAt (f : Λ → ℝ) : TestSpace d →ₗ[ℝ] ℝ :=
    { toFun := fun ψ ↦ ∑ x ∈ (hfin_supp ψ).toFinset, f x * ψ (x : SpaceTime d)
      map_add' := fun ψ₁ ψ₂ ↦ by
        let F : Finset Λ := (hfin_supp ψ₁).toFinset ∪ (hfin_supp ψ₂).toFinset ∪
          (hfin_supp (ψ₁ + ψ₂)).toFinset
        have h1 : ∑ x ∈ (hfin_supp (ψ₁ + ψ₂)).toFinset, f x * (ψ₁ + ψ₂) (x : SpaceTime d) =
            ∑ x ∈ F, f x * (ψ₁ + ψ₂) (x : SpaceTime d) := by
          refine Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ ?_
          have h0 : (ψ₁ + ψ₂) (x : SpaceTime d) = 0 := by
            simpa [Set.Finite.mem_toFinset] using hx
          rw [h0, mul_zero]
        have h2 : ∑ x ∈ (hfin_supp ψ₁).toFinset, f x * ψ₁ (x : SpaceTime d) =
            ∑ x ∈ F, f x * ψ₁ (x : SpaceTime d) := by
          refine Finset.sum_subset
            (Finset.subset_union_left.trans Finset.subset_union_left) fun x _ hx ↦ ?_
          have h0 : ψ₁ (x : SpaceTime d) = 0 := by simpa [Set.Finite.mem_toFinset] using hx
          rw [h0, mul_zero]
        have h3 : ∑ x ∈ (hfin_supp ψ₂).toFinset, f x * ψ₂ (x : SpaceTime d) =
            ∑ x ∈ F, f x * ψ₂ (x : SpaceTime d) := by
          refine Finset.sum_subset
            (Finset.subset_union_right.trans Finset.subset_union_left) fun x _ hx ↦ ?_
          have h0 : ψ₂ (x : SpaceTime d) = 0 := by simpa [Set.Finite.mem_toFinset] using hx
          rw [h0, mul_zero]
        rw [h1, h2, h3, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [mul_add]
      map_smul' := fun c ψ ↦ by
        let F : Finset Λ := (hfin_supp ψ).toFinset ∪ (hfin_supp (c • ψ)).toFinset
        have h1 : ∑ x ∈ (hfin_supp (c • ψ)).toFinset, f x * (c • ψ) (x : SpaceTime d) =
            ∑ x ∈ F, f x * (c • ψ) (x : SpaceTime d) := by
          refine Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ ?_
          have h0 : (c • ψ) (x : SpaceTime d) = 0 := by
            by_contra hne
            exact hx ((Set.Finite.mem_toFinset _).mpr hne)
          rw [h0, mul_zero]
        have h2 : ∑ x ∈ (hfin_supp ψ).toFinset, f x * ψ (x : SpaceTime d) =
            ∑ x ∈ F, f x * ψ (x : SpaceTime d) := by
          refine Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ ?_
          have h0 : ψ (x : SpaceTime d) = 0 := by simpa [Set.Finite.mem_toFinset] using hx
          rw [h0, mul_zero]
        simp only [RingHom.id_apply, smul_eq_mul, h1, h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hsm : (c • ψ) (x : SpaceTime d) = c * ψ (x : SpaceTime d) := rfl
        rw [hsm]
        ring }
  have heval_cont (f : Λ → ℝ) : Continuous (evalAt f) := by
    let p : Seminorm ℝ (TestSpace d) := (normSeminorm ℝ ℝ).comp (evalAt f)
    have hp_cont : Continuous p.toLocalCompletion := by
      rw [TestFunction.continuous_iff_continuous_comp]
      intro C hC
      have hC_fin : ((C : Set (SpaceTime d)) ∩ Λ).Finite :=
        finite_inter_tsupport_of_closed_discrete hΛ_closed hΛ_disc C C.isCompact
      let FC : Finset Λ := (hC_fin.preimage Subtype.val_injective.injOn).toFinset
      let pC : 𝓓_{C}(SpaceTime d, ℝ) → ℝ := fun g ↦
        |∑ x ∈ FC, f x * g (x : SpaceTime d)|
      have hpC_cont : Continuous pC := by
        dsimp only [pC]
        fun_prop
      refine continuous_of_continuousAt_zero
        (p.toLocalCompletion.comp (TestFunction.ofSupportedInCLM ℝ hC).toLinearMap) ?_
      rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
      intro ε hε
      have hpC0 : pC 0 = 0 := by simp [pC]
      filter_upwards [(hpC_cont.tendsto' 0 0 hpC0) (Iio_mem_nhds hε)] with g hg
      rw [dist_zero_right, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        Seminorm.norm_toLocalCompletion]
      have hsum_eq :
          evalAt f (TestFunction.ofSupportedIn hC g) =
            ∑ x ∈ FC, f x * g (x : SpaceTime d) := by
        change ∑ x ∈ (hfin_supp (TestFunction.ofSupportedIn hC g)).toFinset,
            f x * g (x : SpaceTime d) = ∑ x ∈ FC, f x * g (x : SpaceTime d)
        refine Finset.sum_subset ?_ fun x _ hx ↦ ?_
        · intro x hx
          have hne : g (x : SpaceTime d) ≠ 0 := by
            simpa [Set.Finite.mem_toFinset] using hx
          have hxC : (x : SpaceTime d) ∈ (C : Set (SpaceTime d)) :=
            g.tsupport_subset (subset_tsupport _ hne)
          exact (Set.Finite.mem_toFinset _).mpr ⟨hxC, x.2⟩
        · have h0 : g (x : SpaceTime d) = 0 := by
            simpa [Set.Finite.mem_toFinset] using hx
          rw [h0, mul_zero]
      change |evalAt f (TestFunction.ofSupportedIn hC g)| < ε
      rwa [hsum_eq]
    have hp_norm_cont : Continuous p := by
      simpa only [Function.comp_def, Seminorm.norm_toLocalCompletion] using
        continuous_norm.comp hp_cont
    refine continuous_of_continuousAt_zero (evalAt f) ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(hp_norm_cont.tendsto' 0 0 (map_zero _)) (Iio_mem_nhds hε)] with ψ hψ
    simpa [Real.dist_eq, p] using hψ
  let jLM : (Λ → ℝ) →ₗ[ℝ] DistSpace d :=
    { toFun := fun f ↦ ⟨evalAt f, heval_cont f⟩
      map_add' := fun f₁ f₂ ↦ by
        ext ψ
        change ∑ x ∈ (hfin_supp ψ).toFinset, (f₁ x + f₂ x) * ψ x =
          (∑ x ∈ (hfin_supp ψ).toFinset, f₁ x * ψ x) +
            ∑ x ∈ (hfin_supp ψ).toFinset, f₂ x * ψ x
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext ψ
        change ∑ x ∈ (hfin_supp ψ).toFinset, (c * f x) * ψ x =
          c * ∑ x ∈ (hfin_supp ψ).toFinset, f x * ψ x
        simp [Finset.mul_sum, mul_assoc] }
  have hj_cont : Continuous jLM := by
    refine continuous_of_continuousAt_zero jLM ?_
    rw [ContinuousAt, map_zero, ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
    rintro ⟨S, V⟩ ⟨hS_bdd, hV_nhds⟩
    rw [Metric.mem_nhds_iff] at hV_nhds
    obtain ⟨ε, hε, hball⟩ := hV_nhds
    obtain ⟨m, B, hB_bdd, hSB⟩ :=
      TestFunction.isVonNBounded_iff_exists_subset_ofSupportedIn.mp hS_bdd
    let Km : Compacts (SpaceTime d) := TestFunction.openExhaustion ⊤ m
    have hKm_fin : ((Km : Set (SpaceTime d)) ∩ Λ).Finite :=
      finite_inter_tsupport_of_closed_discrete hΛ_closed hΛ_disc Km Km.isCompact
    let Fm : Finset Λ := (hKm_fin.preimage Subtype.val_injective.injOn).toFinset
    obtain ⟨M₀, hM₀⟩ :=
      (ContDiffMapSupportedIn.withSeminorms ℝ (SpaceTime d) ℝ ⊤ Km
        ).isVonNBounded_iff_seminorm_bddAbove.mp hB_bdd 0
    let M : ℝ := max M₀ 0 + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := ε / ((Fm.card : ℝ) + 1) / M
    have hδ_pos : 0 < δ := div_pos (div_pos hε (by positivity)) hM_pos
    have hU : {f : Λ → ℝ | ∀ x ∈ Fm, |f x| < δ} ∈ 𝓝 (0 : Λ → ℝ) := by
      have heq : {f : Λ → ℝ | ∀ x ∈ Fm, |f x| < δ} =
          ⋂ x ∈ Fm, (fun f : Λ → ℝ ↦ f x) ⁻¹' Metric.ball 0 δ := by
        ext f
        simp [Metric.mem_ball]
      rw [heq]
      exact (Finset.finite_toSet Fm).isOpen_biInter
        (fun x _ ↦ Metric.isOpen_ball.preimage (continuous_apply x))
        |>.mem_nhds (by simp [hδ_pos])
    filter_upwards [hU] with f hf ψ hψS
    obtain ⟨g, hgB, rfl⟩ := hSB hψS
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have hsum_Fm :
        jLM f (TestFunction.ofSupportedIn (TestFunction.openExhaustion_subset_opens ⊤ m) g) =
          ∑ x ∈ Fm, f x * g (x : SpaceTime d) := by
      let ψg := TestFunction.ofSupportedIn (TestFunction.openExhaustion_subset_opens ⊤ m) g
      change ∑ x ∈ (hfin_supp ψg).toFinset, f x * g (x : SpaceTime d) =
        ∑ x ∈ Fm, f x * g (x : SpaceTime d)
      refine Finset.sum_subset ?_ fun x _ hx ↦ ?_
      · intro x hx
        have hne : g (x : SpaceTime d) ≠ 0 := by simpa [Set.Finite.mem_toFinset, ψg] using hx
        have hxKm : (x : SpaceTime d) ∈ (Km : Set (SpaceTime d)) :=
          g.tsupport_subset (subset_tsupport _ hne)
        exact (Set.Finite.mem_toFinset _).mpr ⟨hxKm, x.2⟩
      · have h0 : g (x : SpaceTime d) = 0 := by simpa [Set.Finite.mem_toFinset, ψg] using hx
        rw [h0, mul_zero]
    rw [hsum_Fm]
    have hg_bound : ∀ y : SpaceTime d, |g y| ≤ M := fun y ↦ by
      have h1 : |g y| ≤ N[ℝ]_{Km, (⊤ : ℕ∞), 0} g :=
        ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ (f := g) (x := y)
      have h2 : N[ℝ]_{Km, (⊤ : ℕ∞), 0} g ≤ M₀ := hM₀ ⟨g, hgB, rfl⟩
      have h3 : M₀ ≤ M := (le_max_left M₀ 0).trans (by dsimp [M]; linarith)
      exact h1.trans (h2.trans h3)
    have hterm_le : ∀ x ∈ Fm, |f x * g (x : SpaceTime d)| ≤ δ * M := fun x hx ↦ by
      rw [abs_mul]
      exact mul_le_mul (hf x hx).le (hg_bound x) (abs_nonneg _) hδ_pos.le
    calc
      |∑ x ∈ Fm, f x * g (x : SpaceTime d)|
        ≤ ∑ x ∈ Fm, |f x * g (x : SpaceTime d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Fm, δ * M := Finset.sum_le_sum hterm_le
      _ = (Fm.card : ℝ) * (δ * M) := by simp
      _ = (Fm.card : ℝ) * (ε / ((Fm.card : ℝ) + 1)) := by
        dsimp only [δ]
        rw [div_mul_cancel₀ _ hM_pos.ne']
      _ < ((Fm.card : ℝ) + 1) * (ε / ((Fm.card : ℝ) + 1)) := by
        refine mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact ⟨jLM, hj_cont⟩

@[simp, grind =]
theorem latticeToDistCLM_apply {d : ℕ} (Λ : Set (SpaceTime d)) (hΛ_closed : IsClosed Λ)
    (hΛ_disc : IsDiscrete Λ) (f : Λ → ℝ) (ψ : TestSpace d) :
    latticeToDistCLM Λ hΛ_closed hΛ_disc f ψ = ∑' x : Λ, f x * ψ (x : SpaceTime d) := by
  classical
  change ∑ x ∈ (lattice_test_finite_support hΛ_closed hΛ_disc ψ).toFinset,
      f x * ψ (x : SpaceTime d) =
    ∑' x : Λ, f x * ψ (x : SpaceTime d)
  symm
  refine tsum_eq_sum fun x hx ↦ ?_
  have h0 : ψ (x : SpaceTime d) = 0 := by simpa [Set.Finite.mem_toFinset] using hx
  rw [h0, mul_zero]

private def latticeThetaEquiv {d : ℕ} {Λ : Set (SpaceTime d)}
    (hΛ_symm : MapsTo (timeReflectionCLE d) Λ Λ) : Λ ≃ Λ where
  toFun x := ⟨timeReflectionCLE d x.1, hΛ_symm x.2⟩
  invFun x := ⟨timeReflectionCLE d x.1, hΛ_symm x.2⟩
  left_inv x := Subtype.ext (timeReflectionCLE_self d x.1)
  right_inv x := Subtype.ext (timeReflectionCLE_self d x.1)

private def latticeThetaCLM {d : ℕ} {Λ : Set (SpaceTime d)}
    (hΛ_symm : MapsTo (timeReflectionCLE d) Λ Λ) : (Λ → ℝ) →L[ℝ] (Λ → ℝ) where
  toFun f x := f (latticeThetaEquiv hΛ_symm x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun x ↦ continuous_apply (latticeThetaEquiv hΛ_symm x)

/-- For any closed discrete $\theta$-symmetric subset $\Lambda \subseteq \mathbb{R}^{d+1}$
(`MapsTo (timeReflectionCLE d) Λ Λ`, e.g. any lattice), the product space $\Lambda \to \mathbb{R}$
equipped with `latticeToDistCLM` and time reflection as a $\theta$-model space. -/
def latticeThetaModelSpace {d : ℕ} (Λ : Set (SpaceTime d)) (hΛ_closed : IsClosed Λ)
    (hΛ_disc : IsDiscrete Λ) (hΛ_symm : MapsTo (timeReflectionCLE d) Λ Λ) :
    ThetaModelSpace d (Λ → ℝ) where
  toDist := latticeToDistCLM Λ hΛ_closed hΛ_disc
  theta := latticeThetaCLM hΛ_symm
  thetaDual_toDist f := by
    classical
    ext ψ
    rw [thetaDual_apply]
    change latticeToDistCLM Λ hΛ_closed hΛ_disc f (thetaTest d ψ) =
      latticeToDistCLM Λ hΛ_closed hΛ_disc (latticeThetaCLM hΛ_symm f) ψ
    rw [latticeToDistCLM_apply, latticeToDistCLM_apply]
    refine (latticeThetaEquiv hΛ_symm).tsum_eq (fun y ↦ f y * thetaTest d ψ (y : SpaceTime d))
      |>.symm.trans (tsum_congr fun y ↦ ?_)
    simp [latticeThetaCLM, latticeThetaEquiv]

@[simp, grind =]
theorem latticeThetaModelSpace_toDist {d : ℕ} (Λ : Set (SpaceTime d)) (hΛ_closed : IsClosed Λ)
    (hΛ_disc : IsDiscrete Λ) (hΛ_symm : MapsTo (timeReflectionCLE d) Λ Λ) :
    (latticeThetaModelSpace Λ hΛ_closed hΛ_disc hΛ_symm).toDist =
      latticeToDistCLM Λ hΛ_closed hΛ_disc := by
  rfl

@[simp, grind =]
theorem latticeThetaModelSpace_theta_apply {d : ℕ} (Λ : Set (SpaceTime d))
    (hΛ_closed : IsClosed Λ) (hΛ_disc : IsDiscrete Λ)
    (hΛ_symm : MapsTo (timeReflectionCLE d) Λ Λ) (f : Λ → ℝ) (x : Λ) :
    (latticeThetaModelSpace Λ hΛ_closed hΛ_disc hΛ_symm).theta f x =
      f ⟨timeReflectionCLE d x.1, hΛ_symm x.2⟩ := by
  rfl

/-- $\mathcal{D}(\mathbb{R}^{d+1})$ is a Suslin space. -/
theorem isSuslinSpace_testSpace (d : ℕ) : IsSuslinSpace (TestSpace d) :=
  inferInstance

/-- $\mathcal{S}(\mathbb{R}^{d+1})$ is a Suslin space. -/
theorem isSuslinSpace_schwartzSpace (d : ℕ) : IsSuslinSpace 𝓢(SpaceTime d, ℝ) :=
  inferInstance

/-- For any discrete subset $\Lambda \subseteq \mathbb{R}^{d+1}$, the configuration space
$\Lambda \to \mathbb{R}$ is a Polish (hence Suslin) space. -/
theorem isSuslinSpace_latticeSpace {d : ℕ} (Λ : Set (SpaceTime d)) (hΛ_disc : IsDiscrete Λ) :
    IsSuslinSpace (Λ → ℝ) := by
  have hcount : Λ.Countable :=
    (HereditarilyLindelofSpace.isLindelof Λ).countable_of_isDiscrete hΛ_disc
  have _ : Countable Λ := hcount.to_subtype
  exact IsSuslinSpace.of_polishSpace (Λ → ℝ)

end ModelSpaceExamplesAndSuslin

section Phi4InteractionExample

/-- The **$\phi^4$ Euclidean interaction** on Schwartz space: for coupling $\lambda \in \mathbb{R}$,
$F_\lambda : \mathcal{S}(\mathbb{R}^{d+1}) \to [-\infty, \infty]$ is defined by
$F_\lambda(\phi) = -\lambda \int_{\mathbb{R}^{d+1}} \phi(x)^4 \, dx$. -/
@[expose] def phi4Interaction (d : ℕ) (lam : ℝ) (φ : 𝓢(SpaceTime d, ℝ)) : EReal :=
  ((-lam * ∫ x : SpaceTime d, (φ x) ^ 4 : ℝ) : EReal)

@[simp, grind =]
theorem phi4Interaction_apply (d : ℕ) (lam : ℝ) (φ : 𝓢(SpaceTime d, ℝ)) :
    phi4Interaction d lam φ = ((-lam * ∫ x : SpaceTime d, (φ x) ^ 4 : ℝ) : EReal) :=
  rfl

private lemma integrable_pow_four_schwartz (d : ℕ) (φ : 𝓢(SpaceTime d, ℝ)) :
    Integrable (fun x : SpaceTime d ↦ (φ x) ^ 4) volume := by
  have h4 := (φ.memLp 4 volume).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  refine h4.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, show |φ x| ^ 4 = (|φ x| ^ 2) ^ 2 by ring, sq_abs]
  ring

/-- Continuity of the $L^4$-integral functional $\phi \mapsto \int \phi^4$ on Schwartz space. -/
theorem continuous_integral_pow_four_schwartz (d : ℕ) :
    Continuous (fun φ : 𝓢(SpaceTime d, ℝ) ↦ ∫ x : SpaceTime d, (φ x) ^ 4) := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h1 : Continuous (fun φ : 𝓢(SpaceTime d, ℝ) ↦ SchwartzMap.toLpCLM ℝ ℝ 4 volume φ) :=
    (SchwartzMap.toLpCLM ℝ ℝ 4 (volume : Measure (SpaceTime d))).continuous
  have hnorm : Continuous (fun φ : 𝓢(SpaceTime d, ℝ) ↦
      ‖SchwartzMap.toLpCLM ℝ ℝ 4 (volume : Measure (SpaceTime d)) φ‖ ^ 4) :=
    (continuous_norm.comp h1).pow 4
  refine hnorm.congr fun φ ↦ ?_
  have heq := (φ.memLp 4 volume).eLpNorm_eq_integral_rpow_norm (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    (by simp : (4 : ℝ≥0∞) ≠ ∞)
  have hnorm_lp : ‖SchwartzMap.toLpCLM ℝ ℝ 4 (volume : Measure (SpaceTime d)) φ‖ =
      (eLpNorm (φ : SpaceTime d → ℝ) 4 volume).toReal :=
    Lp.norm_toLp _ (φ.memLp 4 volume)
  rw [hnorm_lp, heq]
  simp only [ENNReal.toReal_ofNat]
  have hrpow : (∫ x : SpaceTime d, ‖φ x‖ ^ (4 : ℝ)) = ∫ x : SpaceTime d, (φ x) ^ 4 := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h4 : (‖φ x‖ : ℝ) ^ (4 : ℝ) = ((|φ x| ^ 2) ^ 2) := by
      rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    calc
      ‖φ x‖ ^ (4 : ℝ) = (|φ x| ^ 2) ^ 2 := h4
      _ = ((φ x) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (φ x) ^ 4 := by ring
  rw [hrpow]
  have hnn : 0 ≤ ∫ x : SpaceTime d, (φ x) ^ 4 :=
    integral_nonneg fun x ↦ by positivity
  have hrpow_eq :
      ((∫ x : SpaceTime d, (φ x) ^ 4) ^ (4 : ℝ)⁻¹) ^ (4 : ℕ) = ∫ x : SpaceTime d, (φ x) ^ 4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_inv_rpow hnn (by norm_num)
  rw [ENNReal.toReal_ofReal (by positivity), hrpow_eq]

/-- Continuity of the $\phi^4$-interaction functional `phi4Interaction d lam` on Schwartz space. -/
theorem continuous_phi4Interaction (d : ℕ) (lam : ℝ) :
    Continuous (phi4Interaction d lam) :=
  continuous_coe_real_ereal.comp
    (continuous_const.mul (continuous_integral_pow_four_schwartz d))

/-- Two Schwartz functions whose distributional pairings agree on $\mathcal{D}_+$ coincide
pointwise throughout the open positive-time half-space $\mathbb{R}_{>0} \times \mathbb{R}^d$. -/
private lemma eqOn_posHalfSpace_of_piPlus_schwartz_eq {d : ℕ} {φ₁ φ₂ : 𝓢(SpaceTime d, ℝ)}
    (h : piPlus d ((schwartzThetaModelSpace d).toDist φ₁) =
      piPlus d ((schwartzThetaModelSpace d).toDist φ₂)) :
    EqOn (φ₁ : SpaceTime d → ℝ) (φ₂ : SpaceTime d → ℝ) (posHalfSpace d) := by
  intro x₀ hx₀
  by_contra hne
  let f : SpaceTime d → ℝ := fun x ↦ φ₁ x - φ₂ x
  have hf_ne : f x₀ ≠ 0 := sub_ne_zero.mpr hne
  let s : ℝ := f x₀
  have hs_ne : s ≠ 0 := hf_ne
  let U : Set (SpaceTime d) := {x : SpaceTime d | x ∈ posHalfSpace d ∧ 0 < s * f x}
  have hU_open : IsOpen U :=
    (posHalfSpace d).isOpen.inter (isOpen_lt continuous_const
      (continuous_const.mul (φ₁.continuous.sub φ₂.continuous)))
  have hx₀U : x₀ ∈ U := ⟨hx₀, mul_self_pos.mpr hf_ne⟩
  obtain ⟨χ, hχ_supp, hχ_x₀⟩ := TestFunction.exists_tsupport_subset_apply_eq
    (E := SpaceTime d) (Ω := posHalfSpace d) (n := ⊤) (x := x₀)
    (hU_open.mem_nhds hx₀U) (fun _ hx ↦ hx.1) (1 : ℝ)
  have hsupp_psi : HasCompactSupport (fun x ↦ s * (χ x * χ x)) :=
    (χ.hasCompactSupport.mul_right (f' := (χ : SpaceTime d → ℝ))).mul_left (f := fun _ ↦ s)
  have htsupp_sub : tsupport (fun x ↦ s * (χ x * χ x)) ⊆ posHalfSpace d := by
    refine (tsupport_mul_subset_right (f := fun _ ↦ s) (g := fun x ↦ χ x * χ x)).trans ?_
    exact (tsupport_mul_subset_left (f := (χ : SpaceTime d → ℝ)) (g := χ)).trans χ.tsupport_subset
  let ψ : PosTestSpace d :=
    ⟨fun x ↦ s * (χ x * χ x),
      contDiff_const.mul (χ.contDiff.mul χ.contDiff),
      hsupp_psi,
      htsupp_sub⟩
  have hzero : ∫ x : SpaceTime d, inclPos d ψ x * f x = 0 := by
    have hsub :
        piPlus d ((schwartzThetaModelSpace d).toDist φ₁) ψ -
          piPlus d ((schwartzThetaModelSpace d).toDist φ₂) ψ = 0 := by
      rw [h, sub_self]
    simp only [piPlus_apply, schwartzThetaModelSpace] at hsub
    rw [SchwartzMap.toTestFunctionDualCLM_apply (volume : Measure (SpaceTime d)),
      SchwartzMap.toTestFunctionDualCLM_apply (volume : Measure (SpaceTime d))] at hsub
    have hint1 : Integrable (fun x : SpaceTime d ↦ inclPos d ψ x * φ₁ x) volume := by
      have h1 := ((TestFunction.toSchwartzRealCLM (inclPos d ψ)).memLp 2 volume).mul
        (φ₁.memLp 2 volume) (p := 2) (q := 2) (r := 1)
      have h1' : MemLp (fun x : SpaceTime d ↦ inclPos d ψ x * φ₁ x) 1 volume :=
        h1.ae_eq (ae_of_all _ fun x ↦ by
          simp only [Pi.mul_apply, TestFunction.toSchwartzRealCLM_apply])
      exact memLp_one_iff_integrable.mp h1'
    have hint2 : Integrable (fun x : SpaceTime d ↦ inclPos d ψ x * φ₂ x) volume := by
      have h1 := ((TestFunction.toSchwartzRealCLM (inclPos d ψ)).memLp 2 volume).mul
        (φ₂.memLp 2 volume) (p := 2) (q := 2) (r := 1)
      have h1' : MemLp (fun x : SpaceTime d ↦ inclPos d ψ x * φ₂ x) 1 volume :=
        h1.ae_eq (ae_of_all _ fun x ↦ by
          simp only [Pi.mul_apply, TestFunction.toSchwartzRealCLM_apply])
      exact memLp_one_iff_integrable.mp h1'
    rw [← integral_sub hint1 hint2] at hsub
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hsub
    dsimp only [f]
    ring
  have hnonneg : ∀ x : SpaceTime d, 0 ≤ inclPos d ψ x * f x := fun x ↦ by
    rw [inclPos_apply]
    by_cases hxU : x ∈ U
    · change 0 ≤ s * (χ x * χ x) * f x
      have heq : s * (χ x * χ x) * f x = (χ x * χ x) * (s * f x) := by ring
      rw [heq]
      exact mul_nonneg (mul_self_nonneg _) hxU.2.le
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxU (hχ_supp hmem)
      change 0 ≤ s * (χ x * χ x) * f x
      simp [hχ0]
  have hx₀_ne : inclPos d ψ x₀ * f x₀ ≠ 0 := by
    rw [inclPos_apply]
    change s * (χ x₀ * χ x₀) * f x₀ ≠ 0
    rw [hχ_x₀, mul_one, mul_one]
    exact mul_ne_zero hs_ne hf_ne
  have hint_f : Integrable (fun x : SpaceTime d ↦ inclPos d ψ x * f x) volume := by
    have h1 := ((TestFunction.toSchwartzRealCLM (inclPos d ψ)).memLp 2 volume).mul
      ((φ₁ - φ₂).memLp 2 volume) (p := 2) (q := 2) (r := 1)
    have h1' : MemLp (fun x : SpaceTime d ↦ inclPos d ψ x * f x) 1 volume :=
      h1.ae_eq (ae_of_all _ fun x ↦ by
        simp only [Pi.mul_apply, TestFunction.toSchwartzRealCLM_apply]
        change inclPos d ψ x * (φ₁ x - φ₂ x) = inclPos d ψ x * f x
        rfl)
    exact memLp_one_iff_integrable.mp h1'
  have hpos : 0 < ∫ x : SpaceTime d, inclPos d ψ x * f x :=
    integral_pos_of_integrable_nonneg_ne_zero
      ((inclPos d ψ).continuous.mul (φ₁.continuous.sub φ₂.continuous)) hint_f hnonneg hx₀_ne
  exact hpos.ne' hzero

/-- **$\theta$-splitting of the $\phi^4$ interaction**: for any $\lambda \in \mathbb{R}$,
`phi4Interaction d lam` is $\theta$-splitting on `schwartzThetaModelSpace d`, decomposed via
$G([\phi]) = -\lambda \int_{\mathbb{R}_{>0} \times \mathbb{R}^d} \phi(x)^4 \, dx$. -/
theorem isThetaSplittingOn_phi4Interaction (d : ℕ) (lam : ℝ) :
    IsThetaSplittingOn (schwartzThetaModelSpace d) (phi4Interaction d lam) := by
  let M := schwartzThetaModelSpace d
  let gRaw : 𝓢(SpaceTime d, ℝ) → EReal := fun φ ↦
    ((-lam * ∫ x in (posHalfSpace d : Set (SpaceTime d)), (φ x) ^ 4 : ℝ) : EReal)
  have hgRaw_wellDef : ∀ φ₁ φ₂ : 𝓢(SpaceTime d, ℝ),
      M.piPlusQuotient φ₁ = M.piPlusQuotient φ₂ → gRaw φ₁ = gRaw φ₂ := by
    intro φ₁ φ₂ hq
    have heqOn := eqOn_posHalfSpace_of_piPlus_schwartz_eq (M.piPlusQuotient_eq_iff.mp hq)
    dsimp only [gRaw]
    congr 2
    exact setIntegral_congr_fun (posHalfSpace d).isOpen.measurableSet fun x hx ↦ by rw [heqOn hx]
  let G : M.PosQuotient → EReal :=
    Quotient.lift gRaw fun φ₁ φ₂ hrel ↦
      hgRaw_wellDef φ₁ φ₂ ((Submodule.Quotient.eq M.posKerSubmodule).mpr (by
        simpa [Submodule.quotientRel_def] using hrel))
  refine ⟨G, fun φ ↦ ?_⟩
  change ((-lam * ∫ x : SpaceTime d, (φ x) ^ 4 : ℝ) : EReal) =
    gRaw φ + gRaw (thetaSchwartz d φ)
  dsimp only [gRaw]
  rw [← EReal.coe_add]
  congr 1
  let Ppos : Set (SpaceTime d) := {x : SpaceTime d | 0 < x 0}
  let Pneg : Set (SpaceTime d) := {x : SpaceTime d | x 0 < 0}
  let Pzero : Set (SpaceTime d) := {x : SpaceTime d | x 0 = 0}
  have hPpos_meas : MeasurableSet Ppos := (posHalfSpace d).isOpen.measurableSet
  have hPneg_meas : MeasurableSet Pneg :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet
  have hPzero_null : (volume : Measure (SpaceTime d)) Pzero = 0 := by
    let H : Submodule ℝ (SpaceTime d) :=
      LinearMap.ker (EuclideanSpace.proj (0 : Fin (d + 1))).toLinearMap
    have hH_eq : (H : Set (SpaceTime d)) = Pzero := by
      ext x
      simp [H, Pzero]
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      have hmem : (EuclideanSpace.single 0 (1 : ℝ) : SpaceTime d) ∈ H := htop ▸ trivial
      simp [H] at hmem
    rw [← hH_eq]
    exact Measure.addHaar_submodule volume H hH_ne_top
  have hrefl_int :
      ∫ x in Ppos, (thetaSchwartz d φ x) ^ 4 = ∫ x in Pneg, (φ x) ^ 4 := by
    have hpre : timeReflectionCLE d ⁻¹' Pneg = Ppos := by
      ext x
      simp [Pneg, Ppos]
    have hset := setIntegral_map hPneg_meas
      ((φ.continuous.pow 4).aestronglyMeasurable)
      (timeReflectionCLE d).continuous.measurable.aemeasurable
      (μ := (volume : Measure (SpaceTime d)))
    rw [measure_map_timeReflectionCLE, hpre] at hset
    exact hset.symm
  have hpos_eq : (posHalfSpace d : Set (SpaceTime d)) = Ppos := rfl
  rw [hpos_eq, hrefl_int]
  have hint : Integrable (fun x : SpaceTime d ↦ (φ x) ^ 4) volume :=
    integrable_pow_four_schwartz d φ
  have hdisj : Disjoint Ppos Pneg := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [Ppos, Pneg, mem_ofPred_eq] at hx1 hx2
    linarith
  have hunion_ae : (Ppos ∪ Pneg : Set (SpaceTime d)) =ᵐ[volume] Set.univ := by
    have hcompl : (Ppos ∪ Pneg)ᶜ = Pzero := by
      ext x
      simp only [mem_compl_iff, mem_union, Ppos, Pneg, Pzero, mem_ofPred_eq, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
    rw [eventuallyEqSet_univ, mem_ae_iff, hcompl, hPzero_null]
  have hfull :
      ∫ x : SpaceTime d, (φ x) ^ 4 = (∫ x in Ppos, (φ x) ^ 4) + ∫ x in Pneg, (φ x) ^ 4 := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion_ae,
      setIntegral_union hdisj hPneg_meas hint.integrableOn hint.integrableOn]
  rw [hfull]
  ring

/-- **Reflection positivity of the $\phi^4$ perturbation on Schwartz space**: let $\mu$ be a
Gaussian Borel measure on $\mathcal{S}(\mathbb{R}^{d+1})$ whose distributional pushforward
$j_* \mu$ is $\theta$-invariant and reflection positive, and let $\lambda \ge 0$. Then the
$\phi^4$-perturbed pushforward measure $\omega = j_*(\exp[-\lambda \int \phi^4] \cdot \mu)$ on
$\mathcal{D}^*_\beta$ is reflection positive. -/
theorem isReflectionPositive_phi4_schwartz {d : ℕ} {μ : Measure 𝓢(SpaceTime d, ℝ)}
    [IsGaussian μ] (hTheta : IsThetaInvariant (μ.map (schwartzThetaModelSpace d).toDist))
    (hRP : IsReflectionPositive (μ.map (schwartzThetaModelSpace d).toDist))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsReflectionPositive
      ((μ.withDensity fun φ ↦ EReal.exp (phi4Interaction d lam φ)).map
        (schwartzThetaModelSpace d).toDist) := by
  have hmeas : NullMeasurable (phi4Interaction d lam) μ :=
    (continuous_phi4Interaction d lam).measurable.nullMeasurable
  have hint : ∫⁻ φ, EReal.exp (phi4Interaction d lam φ) ∂μ < ∞ := by
    have hle : ∀ φ : 𝓢(SpaceTime d, ℝ), EReal.exp (phi4Interaction d lam φ) ≤ 1 := fun φ ↦ by
      rw [EReal.exp_le_one_iff]
      dsimp only [phi4Interaction]
      rw [EReal.coe_nonpos]
      have hnn : 0 ≤ ∫ x : SpaceTime d, (φ x) ^ 4 := integral_nonneg fun _ ↦ by positivity
      nlinarith
    calc
      ∫⁻ φ, EReal.exp (phi4Interaction d lam φ) ∂μ
        ≤ ∫⁻ _ : 𝓢(SpaceTime d, ℝ), (1 : ℝ≥0∞) ∂μ := lintegral_mono hle
      _ = μ Set.univ := by simp
      _ < ∞ := measure_lt_top μ Set.univ
  exact isReflectionPositive_map_withDensity_exp_of_isThetaSplittingOn
    (schwartzThetaModelSpace d) hTheta hRP hmeas (isThetaSplittingOn_phi4Interaction d lam) hint

end Phi4InteractionExample

end Papers.arxiv_2308_01051
