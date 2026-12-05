module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Peter Oswald, "Convergence
   analysis of online algorithms for vector-valued kernel regression", arXiv:2309.07779 (v5),
   https://arxiv.org/abs/2309.07779v5. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2309_07779.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.MetricSpace.Polish
import all Papers.arxiv_2309_07779.Defs

/-!
# Covariance Operator, Least-Squares Minimization, and Noise Disintegration

This module defines the covariance operator `P_ρ` (`covOp`), the covariance null-subspace
reduction onto `ker(P_ρ)ᗮ`, the regression residual, the noise variance `σ_H^2`, the
least-squares risk `J(v)`, and the conditional regression function `f_μ(ω)` for
`arXiv:2309.07779v5` (*Convergence analysis of online algorithms for vector-valued kernel
regression*, Michael Griebel & Peter Oswald), and establishes the quadratic optimality,
square-root range membership, and noise-variance identities from Section 2.

## Main declarations

* `Papers.arxiv_2309_07779.covOp`: the Bochner covariance operator `P_ρ = ∫ P_ω ∂ρ` on `V`,
  with positivity, operator-norm bound `‖P_ρ‖ ≤ Λ`, and induced kernel injectivity.
* `Papers.arxiv_2309_07779.covNullSubspace`,
  `Papers.arxiv_2309_07779.mem_covNullSubspace_iff`,
  `Papers.arxiv_2309_07779.covReducedFeatureMap`,
  `Papers.arxiv_2309_07779.isBoundedFeature_covReducedFeatureMap`,
  `Papers.arxiv_2309_07779.isWeaklyMeasurableFeature_covReducedFeatureMap`,
  `Papers.arxiv_2309_07779.injective_covOp_covReducedFeatureMap`:
  covariance null subspace `ker(P_ρ) = {v ∈ V : ‖f_v‖_{L^2_ρ(Ω, Y)} = 0}` and orthogonal
  reduction of `R` onto `ker(P_ρ)ᗮ`, yielding an injective reduced covariance operator while
  preserving uniform boundedness, weak measurability, and `L^2_ρ` feature evaluations.
* `Papers.arxiv_2309_07779.meanFeatureOutput`, `Papers.arxiv_2309_07779.regResidual`,
  `Papers.arxiv_2309_07779.noiseVar`, `Papers.arxiv_2309_07779.lsqRisk`,
  `Papers.arxiv_2309_07779.regFn`: mean feature output `E(R_ω y)`, residual `y - R_ω^* u`,
  noise variance `σ_H^2`, risk functional `J(v)`, and conditional regression function
  `f_μ(ω) = E(y | ω)`.
* `Papers.arxiv_2309_07779.covOp_eq_meanFeatureOutput_iff_isMin`,
  `Papers.arxiv_2309_07779.mem_range_covOp_iff_exists_isMin`,
  `Papers.arxiv_2309_07779.meanFeatureOutput_mem_range_posSqrt`,
  `Papers.arxiv_2309_07779.integral_feature_regResidual_eq_zero`,
  `Papers.arxiv_2309_07779.memLp_regFn`,
  `Papers.arxiv_2309_07779.integral_norm_sq_eq_integral_condKernel`,
  `Papers.arxiv_2309_07779.integral_sub_sq_eq_add_cond`,
  `Papers.arxiv_2309_07779.regFn_isMin_L2`,
  `Papers.arxiv_2309_07779.meanFeatureOutput_eq_integral_regFn`,
  `Papers.arxiv_2309_07779.noiseVar_eq_add_cond`: characterization of `P_ρ u = E(R_ω y)` as
  minimizing `J`, unconditional square-root range
  membership `E(R_ω y) ∈ ran(P_ρ^{1/2})` under `E(‖y‖^2) < ∞`, `L^2_ρ` membership and exact
  optimality of `f_μ`, and orthogonal conditional decomposition.

## Source correspondence

Corresponds to `CA_LearningPaper_Revision_Accepted_final.tex` lines 242–445 and 990
(`\label{Min}`, and the display at
line 990), including the general square-root range membership `E(R_ω y) ∈ ran(P_ρ^{1/2})`
(line 378) and the orthogonal reduction to `{v ∈ V : ‖f_v‖_{L^2_ρ(Ω, Y)} = 0}ᗮ` (line 396).

## Formalization notes

None for the covariance and least-squares identities in this module.
-/

public section

namespace Papers.arxiv_2309_07779

open Filter MeasureTheory TopologicalSpace Topology
open scoped ENNReal RealInnerProductSpace

section CovOperator

variable {Ω Y V : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]

/-- Covariance operator `P_ρ v := ∫ ω, R_ω (R_ω^* v) ∂ρ` on the feature space `V`. -/
noncomputable def covOp (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] : V →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ ω, pointCovOp R ω v ∂ρ
      map_add' := fun v w ↦ by
        simp only [map_add]
        exact integral_add (integrable_pointCovOp_apply hmeas hbdd ρ v)
          (integrable_pointCovOp_apply hmeas hbdd ρ w)
      map_smul' := fun c v ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c (fun ω ↦ pointCovOp R ω v) }
    (max Λ 0 * ρ.real Set.univ)
    fun v ↦ by
      have hint := integrable_pointCovOp_apply hmeas hbdd ρ v
      calc ‖∫ ω, pointCovOp R ω v ∂ρ‖
          ≤ ∫ ω, ‖pointCovOp R ω v‖ ∂ρ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Ω, (max Λ 0 * ‖v‖) ∂ρ := by
            refine integral_mono hint.norm (integrable_const _) fun ω ↦ ?_
            exact ((pointCovOp R ω).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right ((norm_pointCovOp_le hbdd ω).trans (le_max_left Λ 0))
                (norm_nonneg v))
        _ = (max Λ 0 * ρ.real Set.univ) * ‖v‖ := by
            simp [integral_const, smul_eq_mul]; ring

/-- Action of the Bochner covariance operator `covOp` on `v : V`. -/
theorem covOp_apply (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] (v : V) :
    covOp R ρ hmeas hbdd v = ∫ ω, pointCovOp R ω v ∂ρ := by
  rw [covOp]
  rfl

/-- Bilinear inner-product identity `⟪P_ρ v, w⟫ = ∫ ω, ⟪R_ω^* v, R_ω^* w⟫ ∂ρ`. -/
theorem inner_covOp (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] (v w : V) :
    ⟪covOp R ρ hmeas hbdd v, w⟫ =
      ∫ ω, ⟪(R ω).adjoint v, (R ω).adjoint w⟫ ∂ρ := by
  rw [covOp_apply, real_inner_comm]
  rw [← integral_inner (integrable_pointCovOp_apply hmeas hbdd ρ v) w]
  refine integral_congr_ae (ae_of_all ρ fun ω ↦ ?_)
  dsimp only
  rw [real_inner_comm, pointCovOp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Quadratic form identity `⟪P_ρ v, v⟫ = ∫ ω, ‖R_ω^* v‖^2 ∂ρ`. -/
theorem inner_covOp_self (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] (v : V) :
    ⟪covOp R ρ hmeas hbdd v, v⟫ = ∫ ω, ‖(R ω).adjoint v‖ ^ 2 ∂ρ := by
  rw [inner_covOp]
  refine integral_congr_ae (ae_of_all ρ fun ω ↦ ?_)
  exact real_inner_self_eq_norm_sq _

/-- Positivity (self-adjoint positive semidefiniteness) of `covOp`. -/
theorem isPositive_covOp (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] :
    0 ≤ covOp R ρ hmeas hbdd := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def',
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · change ⟪covOp R ρ hmeas hbdd u, v⟫ = ⟪u, covOp R ρ hmeas hbdd v⟫
    rw [inner_covOp]
    conv_rhs => rw [real_inner_comm, inner_covOp]
    refine integral_congr_ae (ae_of_all ρ fun ω ↦ ?_)
    exact real_inner_comm _ _
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, inner_covOp_self]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Operator norm bound `‖P_ρ‖ ≤ Λ` under `IsBoundedFeature R Λ` for probability `ρ`. -/
theorem norm_covOp_le (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    (hΛ : 0 ≤ Λ) [IsProbabilityMeasure ρ] :
    ‖covOp R ρ hmeas hbdd‖ ≤ Λ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hΛ fun v ↦ ?_
  calc ‖covOp R ρ hmeas hbdd v‖
      = ‖∫ ω, pointCovOp R ω v ∂ρ‖ := by rw [covOp_apply]
    _ ≤ ∫ ω, ‖pointCovOp R ω v‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, (Λ * ‖v‖) ∂ρ := by
        refine integral_mono (integrable_pointCovOp_apply hmeas hbdd ρ v).norm
          (integrable_const _) fun ω ↦ ?_
        exact ((pointCovOp R ω).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (norm_pointCovOp_le hbdd ω) (norm_nonneg v))
    _ = Λ * ‖v‖ := by simp

/-- Quadratic form bound `⟪P_ρ v, v⟫ ≤ Λ * ‖v‖^2` for probability `ρ`. -/
theorem inner_covOp_self_le (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    (hΛ : 0 ≤ Λ) [IsProbabilityMeasure ρ] (v : V) :
    ⟪covOp R ρ hmeas hbdd v, v⟫ ≤ Λ * ‖v‖ ^ 2 := by
  calc ⟪covOp R ρ hmeas hbdd v, v⟫
      ≤ ‖covOp R ρ hmeas hbdd v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ (‖covOp R ρ hmeas hbdd‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
    _ ≤ (Λ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_covOp_le R ρ hmeas hbdd hΛ) (norm_nonneg v))
          (norm_nonneg v)
    _ = Λ * ‖v‖ ^ 2 := by ring

/-- Pointwise variance inequality `∫ ω, ‖P_ω v‖^2 ∂ρ ≤ Λ * ⟪P_ρ v, v⟫`. -/
theorem integral_norm_pointCovOp_sq_le (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] (v : V) :
    ∫ ω, ‖pointCovOp R ω v‖ ^ 2 ∂ρ ≤ Λ * ⟪covOp R ρ hmeas hbdd v, v⟫ := by
  have hint1 : Integrable (fun ω ↦ ‖pointCovOp R ω v‖ ^ 2) ρ :=
    integrable_pointCovOp_norm_sq hmeas hbdd ρ v
  have hint2 : Integrable (fun ω ↦ Λ * ⟪pointCovOp R ω v, v⟫) ρ := by
    simpa only [inner_pointCovOp_self] using
      (integrable_evalFeature_norm_sq hmeas hbdd ρ v).const_mul Λ
  calc ∫ ω, ‖pointCovOp R ω v‖ ^ 2 ∂ρ
      ≤ ∫ ω, Λ * ⟪pointCovOp R ω v, v⟫ ∂ρ :=
        integral_mono hint1 hint2 fun ω ↦ norm_pointCovOp_apply_sq_le hbdd ω v
    _ = Λ * ∫ ω, ⟪pointCovOp R ω v, v⟫ ∂ρ := integral_const_mul Λ _
    _ = Λ * ⟪covOp R ρ hmeas hbdd v, v⟫ := by
        congr 1
        rw [inner_covOp_self]
        refine integral_congr_ae (ae_of_all ρ fun ω ↦ inner_pointCovOp_self R ω v)

/-- Injectivity of `covOp` implies injectivity of `evalFeature R`. -/
theorem injective_evalFeature_of_injective_covOp {R : Ω → Y →L[ℝ] V} {ρ : Measure Ω} {Λ : ℝ}
    {hmeas : IsWeaklyMeasurableFeature R} {hbdd : IsBoundedFeature R Λ} [IsFiniteMeasure ρ]
    (hinj : Function.Injective (covOp R ρ hmeas hbdd)) :
    Function.Injective (evalFeature R) := by
  intro u₁ u₂ hu
  refine eq_of_sub_eq_zero ?_
  set v := u₁ - u₂
  have hv : ∀ ω : Ω, (R ω).adjoint v = 0 := fun ω ↦ by
    have hω : (R ω).adjoint u₁ = (R ω).adjoint u₂ := by
      simpa only [evalFeature_apply] using congrFun hu ω
    rw [map_sub, hω, sub_self]
  have hinner : ⟪covOp R ρ hmeas hbdd v, v⟫ = 0 := by
    rw [inner_covOp_self]
    have hz : (fun ω ↦ ‖(R ω).adjoint v‖ ^ 2) = 0 := by
      funext ω
      simp [hv ω]
    simp [hz]
  have hpos : (covOp R ρ hmeas hbdd).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (isPositive_covOp R ρ hmeas hbdd)
  have hP : covOp R ρ hmeas hbdd v = 0 := by
    rcases isEmpty_or_nonempty Ω with hΩ | ⟨ω₀⟩
    · rw [covOp_apply]
      have : ρ = 0 := Measure.eq_zero_of_isEmpty ρ
      simp [this]
    · have hsq : ‖covOp R ρ hmeas hbdd v‖ ^ 2 ≤
          (Λ * ρ.real Set.univ) * ⟪covOp R ρ hmeas hbdd v, v⟫ := by
        have hle : ∀ y : V, ⟪covOp R ρ hmeas hbdd y, y⟫ ≤ (Λ * ρ.real Set.univ) * ‖y‖ ^ 2 := by
          intro y
          rw [inner_covOp_self]
          calc ∫ ω, ‖(R ω).adjoint y‖ ^ 2 ∂ρ
              ≤ ∫ _ : Ω, (Λ * ‖y‖ ^ 2) ∂ρ := by
                  refine integral_mono (integrable_evalFeature_norm_sq hmeas hbdd ρ y)
                    (integrable_const _) fun ω ↦ ?_
                  rw [← inner_pointCovOp_self]
                  exact inner_pointCovOp_self_le hbdd ω y
            _ = (Λ * ρ.real Set.univ) * ‖y‖ ^ 2 := by
                simp [integral_const, smul_eq_mul]; ring
        exact ContinuousLinearMap.IsPositive.norm_apply_sq_le_mul_re_inner hpos hle v
      rw [hinner, mul_zero] at hsq
      have h0 : ‖covOp R ρ hmeas hbdd v‖ = 0 := by
        nlinarith [norm_nonneg (covOp R ρ hmeas hbdd v)]
      exact norm_eq_zero.mp h0
  exact hinj (by simpa using hP)

/-- If `V` is nontrivial, `ρ` is a probability measure, and `P_ρ` is injective, then any upper
bound `Λ` satisfying `IsBoundedFeature R Λ` is strictly positive. -/
theorem pos_bound_of_injective_covOp [Nontrivial V] {R : Ω → Y →L[ℝ] V} {ρ : Measure Ω} {Λ : ℝ}
    {hmeas : IsWeaklyMeasurableFeature R} {hbdd : IsBoundedFeature R Λ} [IsProbabilityMeasure ρ]
    (hinj : Function.Injective (covOp R ρ hmeas hbdd)) :
    0 < Λ := by
  rcases isEmpty_or_nonempty Ω with hΩ | hne
  · exfalso
    exact IsProbabilityMeasure.ne_zero (μ := ρ) (Measure.eq_zero_of_isEmpty ρ)
  · obtain ⟨ω₀⟩ := hne
    have hΛ : 0 ≤ Λ := (sq_nonneg ‖R ω₀‖).trans (norm_feature_sq_le hbdd ω₀)
    refine lt_of_le_of_ne hΛ fun h0 ↦ ?_
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hle : ‖covOp R ρ hmeas hbdd‖ ≤ 0 := by
      simpa [← h0] using norm_covOp_le R ρ hmeas hbdd hΛ
    have hzero : covOp R ρ hmeas hbdd = 0 := by
      ext x
      change covOp R ρ hmeas hbdd x = 0
      rw [← norm_eq_zero]
      refine le_antisymm ?_ (norm_nonneg _)
      calc ‖covOp R ρ hmeas hbdd x‖ ≤ ‖covOp R ρ hmeas hbdd‖ * ‖x‖ :=
            (covOp R ρ hmeas hbdd).le_opNorm x
        _ ≤ 0 * ‖x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg x)
        _ = 0 := zero_mul _
    have hPv : covOp R ρ hmeas hbdd v = covOp R ρ hmeas hbdd 0 := by simp [hzero]
    exact hv (hinj hPv)

/-- Covariance null subspace `ker(P_ρ) = {v ∈ V : ‖f_v‖_{L^2_ρ(Ω, Y)} = 0}` on `V`. -/
noncomputable def covNullSubspace (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] : Submodule ℝ V :=
  LinearMap.ker (covOp R ρ hmeas hbdd : V →ₗ[ℝ] V)

/-- Definitional unfolding of `covNullSubspace`. -/
theorem covNullSubspace_def (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] :
    covNullSubspace R ρ hmeas hbdd = LinearMap.ker (covOp R ρ hmeas hbdd : V →ₗ[ℝ] V) := by
  rw [covNullSubspace]

/-- Membership in `covNullSubspace` is equivalent to vanishing `L^2_ρ(Ω, Y)` seminorm
`∫ ω, ‖R_ω^* v‖^2 ∂ρ = 0`. -/
theorem mem_covNullSubspace_iff {R : Ω → Y →L[ℝ] V} {ρ : Measure Ω} {Λ : ℝ}
    {hmeas : IsWeaklyMeasurableFeature R} {hbdd : IsBoundedFeature R Λ}
    [IsFiniteMeasure ρ] {v : V} :
    v ∈ covNullSubspace R ρ hmeas hbdd ↔ ∫ ω, ‖(R ω).adjoint v‖ ^ 2 ∂ρ = 0 := by
  rw [covNullSubspace_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hv
    rw [← inner_covOp_self R ρ hmeas hbdd v, hv, inner_zero_left]
  · intro hint
    have hpos : 0 ≤ covOp R ρ hmeas hbdd := isPositive_covOp R ρ hmeas hbdd
    have hsq : ‖(covOp R ρ hmeas hbdd).posSqrt v‖ ^ 2 = 0 := by
      have h1 := ContinuousLinearMap.norm_posSqrt_apply_sq hpos v
      rw [RCLike.re_to_real, inner_covOp_self] at h1
      exact h1.trans hint
    have hsqrt0 : (covOp R ρ hmeas hbdd).posSqrt v = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [← ContinuousLinearMap.posSqrt_posSqrt_apply hpos v, hsqrt0, map_zero]

/-- Orthogonal-complement reduction of `R` onto `(covNullSubspace R ρ hmeas hbdd)ᗮ`, obtained by
composing each `R ω : Y →L[ℝ] V` with the orthogonal projection onto `ker(P_ρ)ᗮ`. -/
noncomputable def covReducedFeatureMap (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] (ω : Ω) :
    Y →L[ℝ] (covNullSubspace R ρ hmeas hbdd)ᗮ :=
  (covNullSubspace R ρ hmeas hbdd)ᗮ.orthogonalProjectionOnto ∘L R ω

/-- Evaluation of `covReducedFeatureMap R ρ hmeas hbdd ω y`. -/
@[simp]
theorem covReducedFeatureMap_apply (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] (ω : Ω) (y : Y) :
    covReducedFeatureMap R ρ hmeas hbdd ω y =
      (covNullSubspace R ρ hmeas hbdd)ᗮ.orthogonalProjectionOnto (R ω y) := by
  rw [covReducedFeatureMap, ContinuousLinearMap.comp_apply]

/-- Adjoint of `covReducedFeatureMap` coincides with `(R ω).adjoint` on `ker(P_ρ)ᗮ`. -/
@[simp]
theorem adjoint_covReducedFeatureMap_apply (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] (v : (covNullSubspace R ρ hmeas hbdd)ᗮ) (ω : Ω) :
    (covReducedFeatureMap R ρ hmeas hbdd ω).adjoint v = (R ω).adjoint v := by
  rw [covReducedFeatureMap, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    Submodule.adjoint_orthogonalProjectionOnto, Submodule.subtypeL_apply]

/-- Feature evaluation of `covReducedFeatureMap` equals `evalFeature R` on `ker(P_ρ)ᗮ`. -/
theorem evalFeature_covReducedFeatureMap_eq (R : Ω → Y →L[ℝ] V) (ρ : Measure Ω) {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] (v : (covNullSubspace R ρ hmeas hbdd)ᗮ) (ω : Ω) :
    evalFeature (covReducedFeatureMap R ρ hmeas hbdd) v ω = evalFeature R (v : V) ω := by
  rw [evalFeature_apply, evalFeature_apply, adjoint_covReducedFeatureMap_apply]

/-- Uniform boundedness of the feature map is preserved under orthogonal reduction onto
`ker(P_ρ)ᗮ`. -/
theorem isBoundedFeature_covReducedFeatureMap {R : Ω → Y →L[ℝ] V} {ρ : Measure Ω} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] :
    IsBoundedFeature (covReducedFeatureMap R ρ hmeas hbdd) Λ := fun ω ↦ by
  have h1 : ‖covReducedFeatureMap R ρ hmeas hbdd ω‖ ≤ ‖R ω‖ := by
    calc ‖(covNullSubspace R ρ hmeas hbdd)ᗮ.orthogonalProjectionOnto ∘L R ω‖
        ≤ ‖(covNullSubspace R ρ hmeas hbdd)ᗮ.orthogonalProjectionOnto‖ * ‖R ω‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖R ω‖ :=
          mul_le_mul_of_nonneg_right
            (Submodule.orthogonalProjectionOnto_norm_le (covNullSubspace R ρ hmeas hbdd)ᗮ)
            (norm_nonneg _)
      _ = ‖R ω‖ := one_mul _
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (norm_feature_sq_le hbdd ω)

/-- Weak Borel measurability of the feature map is preserved under orthogonal reduction onto
`ker(P_ρ)ᗮ`. -/
theorem isWeaklyMeasurableFeature_covReducedFeatureMap {R : Ω → Y →L[ℝ] V} {ρ : Measure Ω} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] :
    IsWeaklyMeasurableFeature (covReducedFeatureMap R ρ hmeas hbdd) := fun y v ↦ by
  have heq : (fun ω ↦ ⟪covReducedFeatureMap R ρ hmeas hbdd ω y, v⟫) =
      fun ω ↦ ⟪R ω y, (v : V)⟫ := by
    funext ω
    rw [covReducedFeatureMap_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [heq]
  exact hmeas y (v : V)

/-- On `ker(P_ρ)ᗮ`, the covariance operator of `covReducedFeatureMap` has the same quadratic form
as `covOp R ρ hmeas hbdd`. -/
theorem inner_covOp_covReducedFeatureMap {R : Ω → Y →L[ℝ] V} {ρ : Measure Ω} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] (v w : (covNullSubspace R ρ hmeas hbdd)ᗮ) :
    ⟪covOp (covReducedFeatureMap R ρ hmeas hbdd) ρ
      (isWeaklyMeasurableFeature_covReducedFeatureMap hmeas hbdd)
      (isBoundedFeature_covReducedFeatureMap hmeas hbdd) v, w⟫ =
      ⟪covOp R ρ hmeas hbdd (v : V), (w : V)⟫ := by
  rw [inner_covOp, inner_covOp]
  refine integral_congr_ae (ae_of_all ρ fun ω ↦ ?_)
  dsimp only
  rw [← evalFeature_apply, ← evalFeature_apply,
    evalFeature_covReducedFeatureMap_eq, evalFeature_covReducedFeatureMap_eq,
    evalFeature_apply, evalFeature_apply]

/-- The covariance operator of the reduced feature map on `ker(P_ρ)ᗮ` is injective. -/
theorem injective_covOp_covReducedFeatureMap {R : Ω → Y →L[ℝ] V} {ρ : Measure Ω} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    [IsFiniteMeasure ρ] :
    Function.Injective
      (covOp (covReducedFeatureMap R ρ hmeas hbdd) ρ
        (isWeaklyMeasurableFeature_covReducedFeatureMap hmeas hbdd)
        (isBoundedFeature_covReducedFeatureMap hmeas hbdd)) := by
  intro v₁ v₂ h
  refine eq_of_sub_eq_zero ?_
  set v : (covNullSubspace R ρ hmeas hbdd)ᗮ := v₁ - v₂
  have hv0 :
      covOp (covReducedFeatureMap R ρ hmeas hbdd) ρ
        (isWeaklyMeasurableFeature_covReducedFeatureMap hmeas hbdd)
        (isBoundedFeature_covReducedFeatureMap hmeas hbdd) v = 0 := by
    rw [map_sub, h, sub_self]
  have hint : ∫ ω, ‖(R ω).adjoint (v : V)‖ ^ 2 ∂ρ = 0 := by
    rw [← inner_covOp_self R ρ hmeas hbdd (v : V),
      ← inner_covOp_covReducedFeatureMap hmeas hbdd v v, hv0, inner_zero_left]
  have hker : (v : V) ∈ covNullSubspace R ρ hmeas hbdd :=
    mem_covNullSubspace_iff.mpr hint
  have hmem : (v : V) = 0 :=
    (Submodule.disjoint_def.mp (covNullSubspace R ρ hmeas hbdd).orthogonal_disjoint) _
      hker v.property
  exact Subtype.ext hmem

end CovOperator

section Helpers

private lemma integral_comp_fst_eq {Ω Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (Ω × Y)} {f : Ω → E}
    (hf : AEStronglyMeasurable f μ.fst) :
    ∫ z : Ω × Y, f z.1 ∂μ = ∫ ω : Ω, f ω ∂μ.fst := by
  change ∫ z : Ω × Y, f (Prod.fst z) ∂μ = ∫ ω : Ω, f ω ∂(μ.map Prod.fst)
  exact (integral_map measurable_fst.aemeasurable hf).symm

end Helpers

section RegressionRiskAndNoise

variable {Ω Y V : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]

/-- Mean feature output `E(R_ω y) := ∫ (ω, y), R_ω y ∂μ`. -/
noncomputable def meanFeatureOutput (R : Ω → Y →L[ℝ] V) (μ : Measure (Ω × Y)) : V :=
  ∫ z : Ω × Y, R z.1 z.2 ∂μ

omit [CompleteSpace Y] [SeparableSpace Y] [BorelSpace Y] [CompleteSpace V]
  [SeparableSpace V] in
/-- Definitional unfolding of `meanFeatureOutput`. -/
theorem meanFeatureOutput_def (R : Ω → Y →L[ℝ] V) (μ : Measure (Ω × Y)) :
    meanFeatureOutput R μ = ∫ z : Ω × Y, R z.1 z.2 ∂μ := by
  rw [meanFeatureOutput]

/-- Regression residual `ε_ω(y) := y - R_ω^* u`. -/
noncomputable def regResidual (R : Ω → Y →L[ℝ] V) (u : V) (z : Ω × Y) : Y :=
  z.2 - (R z.1).adjoint u

omit [MeasurableSpace Ω] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SeparableSpace V] in
/-- Evaluation of `regResidual R u z`. -/
@[simp]
theorem regResidual_apply (R : Ω → Y →L[ℝ] V) (u : V) (z : Ω × Y) :
    regResidual R u z = z.2 - (R z.1).adjoint u := by
  rw [regResidual]

/-- Noise variance `σ_H^2 := E(‖y - R_ω^* u‖^2)` with respect to `u ∈ V`. -/
noncomputable def noiseVar (R : Ω → Y →L[ℝ] V) (μ : Measure (Ω × Y)) (u : V) : ℝ :=
  ∫ z : Ω × Y, ‖regResidual R u z‖ ^ 2 ∂μ

omit [SeparableSpace Y] [BorelSpace Y] [SeparableSpace V] in
/-- Definitional unfolding of `noiseVar`. -/
theorem noiseVar_def (R : Ω → Y →L[ℝ] V) (μ : Measure (Ω × Y)) (u : V) :
    noiseVar R μ u = ∫ z : Ω × Y, ‖regResidual R u z‖ ^ 2 ∂μ := by
  rw [noiseVar]

omit [SeparableSpace Y] [BorelSpace Y] [SeparableSpace V] in
/-- Nonnegativity of `noiseVar R μ u`. -/
theorem noiseVar_nonneg (R : Ω → Y →L[ℝ] V) (μ : Measure (Ω × Y)) (u : V) :
    0 ≤ noiseVar R μ u := by
  rw [noiseVar_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Least-squares risk `J(v) := E(‖R_ω^* v - y‖^2)` on `V`. -/
noncomputable def lsqRisk (R : Ω → Y →L[ℝ] V) (μ : Measure (Ω × Y)) (v : V) : ℝ :=
  ∫ z : Ω × Y, ‖(R z.1).adjoint v - z.2‖ ^ 2 ∂μ

omit [SeparableSpace Y] [BorelSpace Y] [SeparableSpace V] in
/-- Definitional unfolding of `lsqRisk`. -/
theorem lsqRisk_def (R : Ω → Y →L[ℝ] V) (μ : Measure (Ω × Y)) (v : V) :
    lsqRisk R μ v = ∫ z : Ω × Y, ‖(R z.1).adjoint v - z.2‖ ^ 2 ∂μ := by
  rw [lsqRisk]

/-- Conditional regression function `f_μ(ω) := E(y | ω) = ∫ y, y ∂(μ.condKernel ω)`. -/
noncomputable def regFn (μ : Measure (Ω × Y)) [IsFiniteMeasure μ] (ω : Ω) : Y :=
  ∫ y : Y, y ∂(μ.condKernel ω)

/-- Definitional unfolding of `regFn`. -/
theorem regFn_def (μ : Measure (Ω × Y)) [IsFiniteMeasure μ] (ω : Ω) :
    regFn μ ω = ∫ y : Y, y ∂(μ.condKernel ω) := by
  rw [regFn]

omit [SeparableSpace Y] [BorelSpace Y] [SeparableSpace V] in
/-- Equality of least-squares risk `lsqRisk` and `noiseVar` at the same point `u : V`. -/
theorem lsqRisk_eq_noiseVar (R : Ω → Y →L[ℝ] V) (μ : Measure (Ω × Y)) (u : V) :
    lsqRisk R μ u = noiseVar R μ u := by
  rw [lsqRisk_def, noiseVar_def]
  refine integral_congr_ae (ae_of_all μ fun z ↦ ?_)
  dsimp only
  rw [regResidual_apply, norm_sub_rev]

omit [InnerProductSpace ℝ Y] [CompleteSpace Y] [CompleteSpace V] [SeparableSpace V] in
/-- First-moment integrability of `‖z.2‖` from finite second moment `hy2`. -/
theorem integrable_norm_snd_of_integrable_sq {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) :
    Integrable (fun z : Ω × Y ↦ ‖z.2‖) μ := by
  refine Integrable.mono' (hy2.add (integrable_const (1 : ℝ)))
    ((continuous_id.stronglyMeasurable.comp_measurable measurable_snd).norm.aestronglyMeasurable)
    (ae_of_all μ fun z ↦ ?_)
  change ‖‖z.2‖‖ ≤ ‖z.2‖ ^ 2 + 1
  rw [Real.norm_of_nonneg (norm_nonneg z.2)]
  nlinarith [sq_nonneg (‖z.2‖ - 1)]

/-- Bochner integrability of `(ω, y) ↦ R ω y` under boundedness and finite second moment. -/
theorem integrable_feature_pair {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) :
    Integrable (fun z : Ω × Y ↦ R z.1 z.2) μ := by
  refine Integrable.mono' ((integrable_norm_snd_of_integrable_sq hy2).const_mul (√Λ))
    ((stronglyMeasurable_feature_uncurry hmeas).aestronglyMeasurable) (ae_of_all μ fun z ↦ ?_)
  exact ((R z.1).le_opNorm z.2).trans
    (mul_le_mul_of_nonneg_right (norm_feature_le hbdd z.1) (norm_nonneg z.2))

/-- Integrability of `‖R ω y‖ ^ 2` under boundedness and finite second moment. -/
theorem integrable_feature_pair_sq {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)}
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) :
    Integrable (fun z : Ω × Y ↦ ‖R z.1 z.2‖ ^ 2) μ := by
  refine Integrable.mono' (hy2.const_mul (max Λ 0))
    (((stronglyMeasurable_feature_uncurry hmeas).norm.pow 2).aestronglyMeasurable)
    (ae_of_all μ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖R z.1 z.2‖ ^ 2 ≤ (‖R z.1‖ * ‖z.2‖) ^ 2 := by
        gcongr; exact (R z.1).le_opNorm z.2
    _ = ‖R z.1‖ ^ 2 * ‖z.2‖ ^ 2 := mul_pow _ _ _
    _ ≤ max Λ 0 * ‖z.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((norm_feature_sq_le hbdd z.1).trans (le_max_left Λ 0))
          (sq_nonneg _)

omit [SeparableSpace V] in
/-- Integrability of `‖regResidual R u z‖ ^ 2` under boundedness and finite second moment. -/
theorem integrable_regResidual_sq {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) (u : V) :
    Integrable (fun z : Ω × Y ↦ ‖regResidual R u z‖ ^ 2) μ := by
  have hsm : StronglyMeasurable (fun z : Ω × Y ↦ regResidual R u z) := by
    have heq : (fun z : Ω × Y ↦ regResidual R u z) =
        fun z : Ω × Y ↦ z.2 - (R z.1).adjoint u := by
      funext z; exact regResidual_apply R u z
    rw [heq]
    exact (continuous_id.stronglyMeasurable.comp_measurable measurable_snd).sub
      ((stronglyMeasurable_evalFeature hmeas u).comp_measurable measurable_fst)
  refine Integrable.mono' ((hy2.const_mul 2).add (integrable_const (2 * max Λ 0 * ‖u‖ ^ 2)))
    ((hsm.norm.pow 2).aestronglyMeasurable) (ae_of_all μ fun z ↦ ?_)
  change ‖‖regResidual R u z‖ ^ 2‖ ≤ 2 * ‖z.2‖ ^ 2 + 2 * max Λ 0 * ‖u‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _), regResidual_apply]
  have htri : ‖z.2 - (R z.1).adjoint u‖ ≤ ‖z.2‖ + ‖(R z.1).adjoint u‖ := norm_sub_le _ _
  have hu : ‖(R z.1).adjoint u‖ ^ 2 ≤ max Λ 0 * ‖u‖ ^ 2 := by
    calc ‖(R z.1).adjoint u‖ ^ 2 ≤ (‖(R z.1).adjoint‖ * ‖u‖) ^ 2 := by
          gcongr; exact (R z.1).adjoint.le_opNorm u
      _ = ‖R z.1‖ ^ 2 * ‖u‖ ^ 2 := by rw [mul_pow, ContinuousLinearMap.adjoint.norm_map]
      _ ≤ max Λ 0 * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ((norm_feature_sq_le hbdd z.1).trans (le_max_left Λ 0))
            (sq_nonneg _)
  nlinarith [norm_nonneg (z.2 - (R z.1).adjoint u), norm_nonneg z.2,
    norm_nonneg ((R z.1).adjoint u), sq_nonneg (‖z.2‖ - ‖(R z.1).adjoint u‖)]

/-- Integrability of `‖R ω (regResidual R u z)‖ ^ 2`. -/
theorem integrable_feature_regResidual_sq {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) (u : V) :
    Integrable (fun z : Ω × Y ↦ ‖R z.1 (regResidual R u z)‖ ^ 2) μ := by
  have hsm : StronglyMeasurable (fun z : Ω × Y ↦ R z.1 (regResidual R u z)) := by
    have hmap : Measurable (fun z : Ω × Y ↦ (z.1, regResidual R u z)) := by
      have heq : (fun z : Ω × Y ↦ (z.1, regResidual R u z)) =
          fun z : Ω × Y ↦ (z.1, z.2 - (R z.1).adjoint u) := by
        funext z; rw [regResidual_apply]
      rw [heq]
      exact measurable_fst.prodMk
        (measurable_snd.sub ((measurable_evalFeature hmeas u).comp measurable_fst))
    exact (stronglyMeasurable_feature_uncurry hmeas).comp_measurable hmap
  refine Integrable.mono' ((integrable_regResidual_sq hmeas hbdd hy2 u).const_mul (max Λ 0))
    ((hsm.norm.pow 2).aestronglyMeasurable) (ae_of_all μ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖R z.1 (regResidual R u z)‖ ^ 2 ≤ (‖R z.1‖ * ‖regResidual R u z‖) ^ 2 := by
        gcongr; exact (R z.1).le_opNorm _
    _ = ‖R z.1‖ ^ 2 * ‖regResidual R u z‖ ^ 2 := mul_pow _ _ _
    _ ≤ max Λ 0 * ‖regResidual R u z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((norm_feature_sq_le hbdd z.1).trans (le_max_left Λ 0))
          (sq_nonneg _)

/-- Upper bound `E(‖R_ω (regResidual R u z)‖^2) ≤ Λ * noiseVar R μ u`. -/
theorem integral_norm_feature_regResidual_sq_le {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) (u : V) :
    ∫ z : Ω × Y, ‖R z.1 (regResidual R u z)‖ ^ 2 ∂μ ≤ Λ * noiseVar R μ u := by
  calc ∫ z : Ω × Y, ‖R z.1 (regResidual R u z)‖ ^ 2 ∂μ
      ≤ ∫ z : Ω × Y, Λ * ‖regResidual R u z‖ ^ 2 ∂μ := by
        refine integral_mono (integrable_feature_regResidual_sq hmeas hbdd hy2 u)
          ((integrable_regResidual_sq hmeas hbdd hy2 u).const_mul Λ) fun z ↦ ?_
        calc ‖R z.1 (regResidual R u z)‖ ^ 2 ≤ (‖R z.1‖ * ‖regResidual R u z‖) ^ 2 := by
              gcongr; exact (R z.1).le_opNorm _
          _ = ‖R z.1‖ ^ 2 * ‖regResidual R u z‖ ^ 2 := mul_pow _ _ _
          _ ≤ Λ * ‖regResidual R u z‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (norm_feature_sq_le hbdd z.1) (sq_nonneg _)
    _ = Λ * noiseVar R μ u := by
        rw [integral_const_mul, noiseVar_def]

omit [SeparableSpace V] in
/-- Integrability of `⟪regResidual R u z, (R z.1).adjoint w⟫`. -/
theorem integrable_inner_regResidual {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) (u w : V) :
    Integrable (fun z : Ω × Y ↦ ⟪regResidual R u z, (R z.1).adjoint w⟫) μ := by
  have hsm1 : StronglyMeasurable (fun z : Ω × Y ↦ regResidual R u z) := by
    have heq : (fun z : Ω × Y ↦ regResidual R u z) =
        fun z : Ω × Y ↦ z.2 - (R z.1).adjoint u := by
      funext z; exact regResidual_apply R u z
    rw [heq]
    exact (continuous_id.stronglyMeasurable.comp_measurable measurable_snd).sub
      ((stronglyMeasurable_evalFeature hmeas u).comp_measurable measurable_fst)
  have hsm2 : StronglyMeasurable (fun z : Ω × Y ↦ (R z.1).adjoint w) :=
    (stronglyMeasurable_evalFeature hmeas w).comp_measurable measurable_fst
  have hbound :
      Integrable (fun z : Ω × Y ↦ ‖regResidual R u z‖ ^ 2 + ‖(R z.1).adjoint w‖ ^ 2) μ :=
    (integrable_regResidual_sq hmeas hbdd hy2 u).add
      ((integrable_evalFeature_norm_sq hmeas hbdd μ.fst w).comp_measurable measurable_fst)
  refine Integrable.mono' hbound ((hsm1.inner hsm2).aestronglyMeasurable) (ae_of_all μ fun z ↦ ?_)
  change ‖⟪regResidual R u z, (R z.1).adjoint w⟫‖ ≤
    ‖regResidual R u z‖ ^ 2 + ‖(R z.1).adjoint w‖ ^ 2
  have h1 : ‖⟪regResidual R u z, (R z.1).adjoint w⟫‖ ≤
      ‖regResidual R u z‖ * ‖(R z.1).adjoint w‖ := norm_inner_le_norm _ _
  nlinarith [sq_nonneg (‖regResidual R u z‖ - ‖(R z.1).adjoint w‖)]

/-- Quadratic expansion of the least-squares risk around a normal-equation solution `u`. -/
theorem lsqRisk_eq_add_covOp_sub {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) {u : V}
    (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ) (v : V) :
    lsqRisk R μ v = lsqRisk R μ u + ⟪covOp R μ.fst hmeas hbdd (v - u), v - u⟫ := by
  have hdiff : ∀ z : Ω × Y,
      ‖(R z.1).adjoint v - z.2‖ ^ 2 =
        ‖(R z.1).adjoint u - z.2‖ ^ 2 -
          2 * ⟪regResidual R u z, (R z.1).adjoint (v - u)⟫ +
          ‖(R z.1).adjoint (v - u)‖ ^ 2 := fun z ↦ by
    have hsplit : (R z.1).adjoint v - z.2 =
        (R z.1).adjoint (v - u) - regResidual R u z := by
      rw [regResidual_apply, map_sub]; abel
    rw [hsplit, norm_sub_sq_real, real_inner_comm ((R z.1).adjoint (v - u)) (regResidual R u z),
      regResidual_apply, norm_sub_rev ((R z.1).adjoint u) z.2]
    ring
  have h1 : Integrable (fun z : Ω × Y ↦ ‖(R z.1).adjoint u - z.2‖ ^ 2) μ := by
    simpa only [← regResidual_apply, norm_sub_rev] using integrable_regResidual_sq hmeas hbdd hy2 u
  have h2 : Integrable (fun z : Ω × Y ↦ 2 * ⟪regResidual R u z, (R z.1).adjoint (v - u)⟫) μ :=
    (integrable_inner_regResidual hmeas hbdd hy2 u (v - u)).const_mul 2
  have h3 : Integrable (fun z : Ω × Y ↦ ‖(R z.1).adjoint (v - u)‖ ^ 2) μ :=
    (integrable_evalFeature_norm_sq hmeas hbdd μ.fst (v - u)).comp_measurable measurable_fst
  have hcross : ∫ z : Ω × Y, ⟪regResidual R u z, (R z.1).adjoint (v - u)⟫ ∂μ = 0 := by
    have hintR : Integrable (fun z : Ω × Y ↦ ⟪z.2, (R z.1).adjoint (v - u)⟫) μ := by
      have hy : Integrable
          (fun z : Ω × Y ↦ ⟪z.2 - (R z.1).adjoint 0, (R z.1).adjoint (v - u)⟫) μ :=
        integrable_inner_regResidual hmeas hbdd hy2 0 (v - u)
      simpa using hy
    have hintU : Integrable (fun z : Ω × Y ↦
        ⟪(R z.1).adjoint u, (R z.1).adjoint (v - u)⟫) μ :=
      (integrable_evalFeature_inner hmeas hbdd μ.fst u (v - u)).comp_measurable measurable_fst
    have hsub : (fun z : Ω × Y ↦ ⟪regResidual R u z, (R z.1).adjoint (v - u)⟫) =
        fun z : Ω × Y ↦
          ⟪z.2, (R z.1).adjoint (v - u)⟫ -
            ⟪(R z.1).adjoint u, (R z.1).adjoint (v - u)⟫ := by
      funext z; simp [regResidual_apply, inner_sub_left]
    rw [hsub, integral_sub hintR hintU]
    have hL : ∫ z : Ω × Y, ⟪z.2, (R z.1).adjoint (v - u)⟫ ∂μ =
        ⟪meanFeatureOutput R μ, v - u⟫ := by
      rw [meanFeatureOutput_def]
      conv_rhs => rw [real_inner_comm]
      rw [← integral_inner (integrable_feature_pair hmeas hbdd hy2) (v - u)]
      refine integral_congr_ae (ae_of_all μ fun z ↦ ?_)
      dsimp only
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have hR : ∫ z : Ω × Y, ⟪(R z.1).adjoint u, (R z.1).adjoint (v - u)⟫ ∂μ =
        ⟪covOp R μ.fst hmeas hbdd u, v - u⟫ := by
      rw [inner_covOp, ← integral_comp_fst_eq
        ((integrable_evalFeature_inner hmeas hbdd μ.fst u (v - u)).aestronglyMeasurable)]
    rw [hL, hR, hu, sub_self]
  have hcov : ∫ z : Ω × Y, ‖(R z.1).adjoint (v - u)‖ ^ 2 ∂μ =
      ⟪covOp R μ.fst hmeas hbdd (v - u), v - u⟫ := by
    rw [inner_covOp_self, ← integral_comp_fst_eq
      ((integrable_evalFeature_norm_sq hmeas hbdd μ.fst (v - u)).aestronglyMeasurable)]
  have hint_sub : ∫ z : Ω × Y,
      (‖(R z.1).adjoint u - z.2‖ ^ 2 -
        2 * ⟪regResidual R u z, (R z.1).adjoint (v - u)⟫) ∂μ =
      ∫ z : Ω × Y, ‖(R z.1).adjoint u - z.2‖ ^ 2 ∂μ -
        ∫ z : Ω × Y, 2 * ⟪regResidual R u z, (R z.1).adjoint (v - u)⟫ ∂μ :=
    integral_sub h1 h2
  have hint_all : ∫ z : Ω × Y,
      (‖(R z.1).adjoint u - z.2‖ ^ 2 -
        2 * ⟪regResidual R u z, (R z.1).adjoint (v - u)⟫ +
        ‖(R z.1).adjoint (v - u)‖ ^ 2) ∂μ =
      (∫ z : Ω × Y,
        (‖(R z.1).adjoint u - z.2‖ ^ 2 -
          2 * ⟪regResidual R u z, (R z.1).adjoint (v - u)⟫) ∂μ) +
        ∫ z : Ω × Y, ‖(R z.1).adjoint (v - u)‖ ^ 2 ∂μ :=
    integral_add (h1.sub h2) h3
  rw [lsqRisk_def, integral_congr_ae (ae_of_all μ hdiff), hint_all, hint_sub, integral_const_mul,
    hcross, mul_zero, sub_zero, hcov, lsqRisk_def]

/-- Characterization of minimizers of `lsqRisk` by the normal equation
`covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ`. -/
theorem covOp_eq_meanFeatureOutput_iff_isMin {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) (u : V) :
    covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ ↔
      ∀ v : V, lsqRisk R μ u ≤ lsqRisk R μ v := by
  constructor
  · intro hu v
    rw [lsqRisk_eq_add_covOp_sub hmeas hbdd hy2 hu v, inner_covOp_self]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  · intro hmin
    refine eq_of_sub_eq_zero (inner_self_eq_zero (𝕜 := ℝ).mp ?_)
    have hfirst : ∀ w : V,
        ∫ z : Ω × Y, ⟪regResidual R u z, (R z.1).adjoint w⟫ ∂μ = 0 := by
      intro w
      have hquad : ∀ t : ℝ, 0 ≤ -2 * t *
          (∫ z : Ω × Y, ⟪regResidual R u z, (R z.1).adjoint w⟫ ∂μ) +
          t ^ 2 * ⟪covOp R μ.fst hmeas hbdd w, w⟫ := by
        intro t
        have hstep := hmin (u + t • w)
        have hexp : lsqRisk R μ (u + t • w) =
            lsqRisk R μ u - 2 * t *
              (∫ z : Ω × Y, ⟪regResidual R u z, (R z.1).adjoint w⟫ ∂μ) +
              t ^ 2 * ⟪covOp R μ.fst hmeas hbdd w, w⟫ := by
          have hpt : ∀ z : Ω × Y,
              ‖(R z.1).adjoint (u + t • w) - z.2‖ ^ 2 =
                ‖(R z.1).adjoint u - z.2‖ ^ 2 -
                  2 * t * ⟪regResidual R u z, (R z.1).adjoint w⟫ +
                  t ^ 2 * ‖(R z.1).adjoint w‖ ^ 2 := fun z ↦ by
            have hs : (R z.1).adjoint (u + t • w) - z.2 =
                t • (R z.1).adjoint w - regResidual R u z := by
              rw [regResidual_apply, map_add, map_smul]; abel
            rw [hs, norm_sub_sq_real, inner_smul_left, RCLike.conj_to_real, norm_smul,
              Real.norm_eq_abs, mul_pow, sq_abs, regResidual_apply,
              norm_sub_rev ((R z.1).adjoint u) z.2,
              real_inner_comm ((R z.1).adjoint w) (z.2 - (R z.1).adjoint u)]
            ring
          have h1 : Integrable (fun z : Ω × Y ↦ ‖(R z.1).adjoint u - z.2‖ ^ 2) μ := by
            simpa only [← regResidual_apply, norm_sub_rev] using
              integrable_regResidual_sq hmeas hbdd hy2 u
          have h2 : Integrable (fun z : Ω × Y ↦
              2 * t * ⟪regResidual R u z, (R z.1).adjoint w⟫) μ :=
            (integrable_inner_regResidual hmeas hbdd hy2 u w).const_mul (2 * t)
          have h3 : Integrable (fun z : Ω × Y ↦ t ^ 2 * ‖(R z.1).adjoint w‖ ^ 2) μ :=
            ((integrable_evalFeature_norm_sq hmeas hbdd μ.fst w).comp_measurable
              measurable_fst).const_mul (t ^ 2)
          have hcov : ∫ z : Ω × Y, t ^ 2 * ‖(R z.1).adjoint w‖ ^ 2 ∂μ =
              t ^ 2 * ⟪covOp R μ.fst hmeas hbdd w, w⟫ := by
            rw [integral_const_mul, inner_covOp_self, ← integral_comp_fst_eq
              ((integrable_evalFeature_norm_sq hmeas hbdd μ.fst w).aestronglyMeasurable)]
          have hint_sub : ∫ z : Ω × Y,
              (‖(R z.1).adjoint u - z.2‖ ^ 2 -
                2 * t * ⟪regResidual R u z, (R z.1).adjoint w⟫) ∂μ =
              ∫ z : Ω × Y, ‖(R z.1).adjoint u - z.2‖ ^ 2 ∂μ -
                ∫ z : Ω × Y, 2 * t * ⟪regResidual R u z, (R z.1).adjoint w⟫ ∂μ :=
            integral_sub h1 h2
          have hint_all : ∫ z : Ω × Y,
              (‖(R z.1).adjoint u - z.2‖ ^ 2 -
                2 * t * ⟪regResidual R u z, (R z.1).adjoint w⟫ +
                t ^ 2 * ‖(R z.1).adjoint w‖ ^ 2) ∂μ =
              (∫ z : Ω × Y,
                (‖(R z.1).adjoint u - z.2‖ ^ 2 -
                  2 * t * ⟪regResidual R u z, (R z.1).adjoint w⟫) ∂μ) +
                ∫ z : Ω × Y, t ^ 2 * ‖(R z.1).adjoint w‖ ^ 2 ∂μ :=
            integral_add (h1.sub h2) h3
          rw [lsqRisk_def, integral_congr_ae (ae_of_all μ hpt), hint_all, hint_sub,
            integral_const_mul, hcov, lsqRisk_def]
        linarith
      set A := ⟪covOp R μ.fst hmeas hbdd w, w⟫
      set B := ∫ z : Ω × Y, ⟪regResidual R u z, (R z.1).adjoint w⟫ ∂μ
      by_cases hB : B = 0
      · exact hB
      · have hA : 0 ≤ A := by
          dsimp only [A]
          rw [inner_covOp_self]
          exact integral_nonneg fun _ ↦ sq_nonneg _
        exfalso
        have hpos_sq : 0 < B ^ 2 := sq_pos_of_ne_zero hB
        rcases eq_or_lt_of_le hA with hA0 | hApos
        · have h1 := hquad (1 / B)
          have h2 := hquad (-1 / B)
          rw [← hA0, mul_zero, add_zero] at h1 h2
          have hm1 : -2 * (1 / B) * B = -2 := by field_simp
          have hm2 : -2 * (-1 / B) * B = 2 := by field_simp
          linarith
        · have hmin_t := hquad (B / A)
          have hsimp : -2 * (B / A) * B + (B / A) ^ 2 * A = -(B ^ 2 / A) := by
            field_simp; ring
          rw [hsimp] at hmin_t
          have hpos_div : 0 < B ^ 2 / A := div_pos hpos_sq hApos
          linarith
    have hint_diff : Integrable (fun z : Ω × Y ↦ R z.1 (regResidual R u z)) μ := by
      have hsub : (fun z : Ω × Y ↦ R z.1 (regResidual R u z)) =
          fun z : Ω × Y ↦ R z.1 z.2 - pointCovOp R z.1 u := by
        funext z; simp [regResidual_apply, map_sub, pointCovOp_apply]
      rw [hsub]
      exact (integrable_feature_pair hmeas hbdd hy2).sub
        ((integrable_pointCovOp_apply hmeas hbdd μ.fst u).comp_measurable measurable_fst)
    have hmean0 : ∫ z : Ω × Y, R z.1 (regResidual R u z) ∂μ = 0 := by
      refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ
        (fun z : Ω × Y ↦ R z.1 (regResidual R u z)) hint_diff fun w ↦ ?_
      have heq : (fun z : Ω × Y ↦ ⟪w, R z.1 (regResidual R u z)⟫) =
          fun z : Ω × Y ↦ ⟪regResidual R u z, (R z.1).adjoint w⟫ := by
        funext z
        rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
      rw [heq]
      exact hfirst w
    have hsub : (fun z : Ω × Y ↦ R z.1 (regResidual R u z)) =
        fun z : Ω × Y ↦ R z.1 z.2 - pointCovOp R z.1 u := by
      funext z; simp [regResidual_apply, map_sub, pointCovOp_apply]
    have hint_sub : ∫ z : Ω × Y, (R z.1 z.2 - pointCovOp R z.1 u) ∂μ =
        ∫ z : Ω × Y, R z.1 z.2 ∂μ - ∫ z : Ω × Y, pointCovOp R z.1 u ∂μ :=
      integral_sub (integrable_feature_pair hmeas hbdd hy2)
        ((integrable_pointCovOp_apply hmeas hbdd μ.fst u).comp_measurable measurable_fst)
    rw [hsub, hint_sub] at hmean0
    have hcov_u : ∫ z : Ω × Y, pointCovOp R z.1 u ∂μ = covOp R μ.fst hmeas hbdd u := by
      rw [covOp_apply, ← integral_comp_fst_eq
        ((integrable_pointCovOp_apply hmeas hbdd μ.fst u).aestronglyMeasurable)]
    rw [hcov_u, ← meanFeatureOutput_def] at hmean0
    have heq : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ :=
      (sub_eq_zero.mp hmean0).symm
    rw [heq, sub_self, inner_zero_left]

/-- Orthogonality of `R_ω (y - R_ω^* u)` to all `w : V` when `P_ρ u = E(R_ω y)`. -/
theorem integral_feature_regResidual_eq_zero {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) {u : V}
    (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ) (w : V) :
    ∫ z : Ω × Y, ⟪R z.1 (regResidual R u z), w⟫ ∂μ = 0 := by
  have heq : (fun z : Ω × Y ↦ ⟪R z.1 (regResidual R u z), w⟫) =
      fun z : Ω × Y ↦
        ⟪z.2, (R z.1).adjoint w⟫ - ⟪(R z.1).adjoint u, (R z.1).adjoint w⟫ := by
    funext z
    rw [← ContinuousLinearMap.adjoint_inner_right, regResidual_apply, inner_sub_left]
  have hint1 : Integrable (fun z : Ω × Y ↦ ⟪z.2, (R z.1).adjoint w⟫) μ := by
    simpa using integrable_inner_regResidual hmeas hbdd hy2 0 w
  have hint2 : Integrable (fun z : Ω × Y ↦ ⟪(R z.1).adjoint u, (R z.1).adjoint w⟫) μ :=
    (integrable_evalFeature_inner hmeas hbdd μ.fst u w).comp_measurable measurable_fst
  rw [heq, integral_sub hint1 hint2]
  have hL : ∫ z : Ω × Y, ⟪z.2, (R z.1).adjoint w⟫ ∂μ = ⟪meanFeatureOutput R μ, w⟫ := by
    rw [meanFeatureOutput_def]
    conv_rhs => rw [real_inner_comm]
    rw [← integral_inner (integrable_feature_pair hmeas hbdd hy2) w]
    refine integral_congr_ae (ae_of_all μ fun z ↦ ?_)
    dsimp only
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hR : ∫ z : Ω × Y, ⟪(R z.1).adjoint u, (R z.1).adjoint w⟫ ∂μ =
      ⟪covOp R μ.fst hmeas hbdd u, w⟫ := by
    rw [inner_covOp, ← integral_comp_fst_eq
      ((integrable_evalFeature_inner hmeas hbdd μ.fst u w).aestronglyMeasurable)]
  rw [hL, hR, hu, sub_self]

/-- Uniqueness of the risk minimizer `u : V` when `covOp` is injective. -/
theorem unique_isMin_lsqRisk {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd)) {u u' : V}
    (hu : ∀ v, lsqRisk R μ u ≤ lsqRisk R μ v)
    (hu' : ∀ v, lsqRisk R μ u' ≤ lsqRisk R μ v) :
    u = u' :=
  hinj (((covOp_eq_meanFeatureOutput_iff_isMin hmeas hbdd hy2 u).mpr hu).trans
    ((covOp_eq_meanFeatureOutput_iff_isMin hmeas hbdd hy2 u').mpr hu').symm)

omit [InnerProductSpace ℝ Y] in
private lemma integrable_snd_of_integrable_sq {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) :
    Integrable (fun z : Ω × Y ↦ z.2) μ :=
  Integrable.mono' (integrable_norm_snd_of_integrable_sq hy2)
    (continuous_id.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable
    (ae_of_all μ fun _ ↦ le_rfl)

private lemma aestronglyMeasurable_regFn {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) :
    AEStronglyMeasurable (regFn μ) μ.fst := by
  have heq : regFn μ = fun ω ↦ ∫ y : Y, y ∂(μ.condKernel ω) := by
    funext ω; exact regFn_def μ ω
  rw [heq]
  exact (integrable_snd_of_integrable_sq hy2).aestronglyMeasurable.integral_condKernel

private lemma integrable_regFn_norm_sq {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) :
    Integrable (fun ω : Ω ↦ ‖regFn μ ω‖ ^ 2) μ.fst := by
  have hcond_int_y : ∀ᵐ ω ∂μ.fst, Integrable (fun y : Y ↦ y) (μ.condKernel ω) :=
    (integrable_snd_of_integrable_sq hy2).condKernel_ae
  have hnorm_le : ∀ᵐ ω ∂μ.fst, ‖regFn μ ω‖ ^ 2 ≤ ∫ y : Y, ‖y‖ ^ 2 ∂(μ.condKernel ω) := by
    filter_upwards [hcond_int_y, hy2.condKernel_ae] with ω hω1 hω2
    rw [regFn_def]
    have h1 : ‖∫ y : Y, y ∂(μ.condKernel ω)‖ ≤ ∫ y : Y, ‖y‖ ∂(μ.condKernel ω) :=
      norm_integral_le_integral_norm _
    set c := ∫ y : Y, ‖y‖ ∂(μ.condKernel ω)
    have hsq_nn : 0 ≤ ∫ y : Y, (‖y‖ - c) ^ 2 ∂(μ.condKernel ω) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ y : Y, (‖y‖ - c) ^ 2 = ‖y‖ ^ 2 - 2 * c * ‖y‖ + c ^ 2 := fun _ ↦ by ring
    have hint1 : Integrable (fun y : Y ↦ ‖y‖ ^ 2 - 2 * c * ‖y‖) (μ.condKernel ω) :=
      hω2.sub (hω1.norm.const_mul (2 * c))
    have hint2 : Integrable (fun _ : Y ↦ c ^ 2) (μ.condKernel ω) := integrable_const _
    have hsub_int : ∫ y : Y, (‖y‖ ^ 2 - 2 * c * ‖y‖) ∂(μ.condKernel ω) =
        ∫ y : Y, ‖y‖ ^ 2 ∂(μ.condKernel ω) - ∫ y : Y, 2 * c * ‖y‖ ∂(μ.condKernel ω) :=
      integral_sub hω2 (hω1.norm.const_mul (2 * c))
    have hadd_int : ∫ y : Y, (‖y‖ ^ 2 - 2 * c * ‖y‖ + c ^ 2) ∂(μ.condKernel ω) =
        (∫ y : Y, (‖y‖ ^ 2 - 2 * c * ‖y‖) ∂(μ.condKernel ω)) +
          ∫ _ : Y, c ^ 2 ∂(μ.condKernel ω) :=
      integral_add hint1 hint2
    simp_rw [hexp] at hsq_nn
    rw [hadd_int, hsub_int, integral_const_mul, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul] at hsq_nn
    have h2 : c ^ 2 ≤ ∫ y : Y, ‖y‖ ^ 2 ∂(μ.condKernel ω) := by linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  refine Integrable.mono' hy2.integral_condKernel ((aestronglyMeasurable_regFn hy2).norm.pow 2) ?_
  filter_upwards [hnorm_le] with ω hω
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- The conditional regression function `f_μ(ω) = E(y | ω)` belongs to `L^2_ρ(Ω, Y)` whenever
`E(‖y‖^2) < ∞`. -/
theorem memLp_regFn {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) :
    MemLp (regFn μ) 2 μ.fst :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_regFn hy2)).mpr
    (integrable_regFn_norm_sq hy2)

omit [InnerProductSpace ℝ Y] in
/-- Second-moment disintegration `E(‖y‖^2) = ∫_Ω E(‖y‖^2 | ω) dρ(ω)`. -/
theorem integral_norm_sq_eq_integral_condKernel {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) :
    ∫ z : Ω × Y, ‖z.2‖ ^ 2 ∂μ = ∫ ω : Ω, ∫ y : Y, ‖y‖ ^ 2 ∂(μ.condKernel ω) ∂μ.fst :=
  (Measure.integral_condKernel hy2).symm

/-- Orthogonal decomposition of the `L^2(μ)` prediction error around the conditional regression
function `f_μ(ω) = E(y | ω)`:
`E(‖f(ω) - y‖^2) = E(‖f_μ(ω) - y‖^2) + ‖f - f_μ‖_{L^2_ρ}^2`. -/
theorem integral_sub_sq_eq_add_cond {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) {f : Ω → Y}
    (hf_meas : AEStronglyMeasurable f μ.fst)
    (hf2 : Integrable (fun ω : Ω ↦ ‖f ω‖ ^ 2) μ.fst) :
    ∫ z : Ω × Y, ‖f z.1 - z.2‖ ^ 2 ∂μ =
      ∫ z : Ω × Y, ‖regFn μ z.1 - z.2‖ ^ 2 ∂μ +
        ∫ ω : Ω, ‖f ω - regFn μ ω‖ ^ 2 ∂μ.fst := by
  have hy1 : Integrable (fun z : Ω × Y ↦ z.2) μ := integrable_snd_of_integrable_sq hy2
  have hcond_int_y : ∀ᵐ ω ∂μ.fst, Integrable (fun y : Y ↦ y) (μ.condKernel ω) :=
    hy1.condKernel_ae
  have hreg_sm : AEStronglyMeasurable (regFn μ) μ.fst := aestronglyMeasurable_regFn hy2
  have hreg_norm2 : Integrable (fun ω : Ω ↦ ‖regFn μ ω‖ ^ 2) μ.fst :=
    integrable_regFn_norm_sq hy2
  have hqmp_fst : QuasiMeasurePreserving Prod.fst μ μ.fst :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.fst]⟩
  have hdiff1 : Integrable (fun z : Ω × Y ↦ ‖regFn μ z.1 - z.2‖ ^ 2) μ := by
    have hsm : AEStronglyMeasurable (fun z : Ω × Y ↦ regFn μ z.1 - z.2) μ :=
      (hreg_sm.comp_quasiMeasurePreserving hqmp_fst).sub
        (continuous_id.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable
    refine Integrable.mono'
      (((hreg_norm2.comp_measurable measurable_fst).const_mul 2).add (hy2.const_mul 2))
      (hsm.norm.pow 2) (ae_of_all μ fun z ↦ ?_)
    change ‖‖regFn μ z.1 - z.2‖ ^ 2‖ ≤ 2 * ‖regFn μ z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖regFn μ z.1 - z.2‖ ≤ ‖regFn μ z.1‖ + ‖z.2‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (regFn μ z.1 - z.2), norm_nonneg (regFn μ z.1), norm_nonneg z.2,
      sq_nonneg (‖regFn μ z.1‖ - ‖z.2‖)]
  have hdiff_f : Integrable (fun ω : Ω ↦ ‖f ω - regFn μ ω‖ ^ 2) μ.fst := by
    have hsm : AEStronglyMeasurable (fun ω : Ω ↦ f ω - regFn μ ω) μ.fst :=
      hf_meas.sub hreg_sm
    refine Integrable.mono' ((hf2.const_mul 2).add (hreg_norm2.const_mul 2))
      (hsm.norm.pow 2) (ae_of_all μ.fst fun ω ↦ ?_)
    change ‖‖f ω - regFn μ ω‖ ^ 2‖ ≤ 2 * ‖f ω‖ ^ 2 + 2 * ‖regFn μ ω‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖f ω - regFn μ ω‖ ≤ ‖f ω‖ + ‖regFn μ ω‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (f ω - regFn μ ω), norm_nonneg (f ω), norm_nonneg (regFn μ ω),
      sq_nonneg (‖f ω‖ - ‖regFn μ ω‖)]
  have hcross_int : Integrable (fun z : Ω × Y ↦
      ⟪regFn μ z.1 - z.2, f z.1 - regFn μ z.1⟫) μ := by
    have hsm1 : AEStronglyMeasurable (fun z : Ω × Y ↦ regFn μ z.1 - z.2) μ :=
      (hreg_sm.comp_quasiMeasurePreserving hqmp_fst).sub
        (continuous_id.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable
    have hsm2 : AEStronglyMeasurable (fun z : Ω × Y ↦ f z.1 - regFn μ z.1) μ :=
      (hf_meas.sub hreg_sm).comp_quasiMeasurePreserving hqmp_fst
    refine Integrable.mono' (hdiff1.add (hdiff_f.comp_measurable measurable_fst))
      (hsm1.inner hsm2) (ae_of_all μ fun z ↦ ?_)
    change ‖⟪regFn μ z.1 - z.2, f z.1 - regFn μ z.1⟫‖ ≤
      ‖regFn μ z.1 - z.2‖ ^ 2 + ‖f z.1 - regFn μ z.1‖ ^ 2
    have h1 : ‖⟪regFn μ z.1 - z.2, f z.1 - regFn μ z.1⟫‖ ≤
        ‖regFn μ z.1 - z.2‖ * ‖f z.1 - regFn μ z.1‖ := norm_inner_le_norm _ _
    nlinarith [sq_nonneg (‖regFn μ z.1 - z.2‖ - ‖f z.1 - regFn μ z.1‖)]
  have hcross0 : ∫ z : Ω × Y, ⟪regFn μ z.1 - z.2, f z.1 - regFn μ z.1⟫ ∂μ = 0 := by
    rw [← Measure.integral_condKernel hcross_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hcond_int_y] with ω hω
    have heq : (fun y : Y ↦ ⟪regFn μ ω - y, f ω - regFn μ ω⟫) =
        fun y : Y ↦
          ⟪regFn μ ω, f ω - regFn μ ω⟫ - ⟪y, f ω - regFn μ ω⟫ := by
      funext y; simp [inner_sub_left]
    rw [heq, integral_sub (integrable_const _) (hω.inner_const _)]
    have h1 : ∫ y : Y, ⟪y, f ω - regFn μ ω⟫ ∂(μ.condKernel ω) =
        ⟪regFn μ ω, f ω - regFn μ ω⟫ := by
      conv_lhs => arg 2; ext y; rw [real_inner_comm]
      rw [integral_inner hω, ← regFn_def, real_inner_comm]
    rw [h1, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
    rfl
  have hpt : ∀ z : Ω × Y,
      ‖f z.1 - z.2‖ ^ 2 =
        ‖regFn μ z.1 - z.2‖ ^ 2 +
          2 * ⟪regFn μ z.1 - z.2, f z.1 - regFn μ z.1⟫ +
          ‖f z.1 - regFn μ z.1‖ ^ 2 := fun z ↦ by
    have hs : f z.1 - z.2 = (regFn μ z.1 - z.2) + (f z.1 - regFn μ z.1) := by abel
    rw [hs, norm_add_sq_real]
  have hint_add1 : ∫ z : Ω × Y,
      (‖regFn μ z.1 - z.2‖ ^ 2 + 2 * ⟪regFn μ z.1 - z.2, f z.1 - regFn μ z.1⟫) ∂μ =
      ∫ z : Ω × Y, ‖regFn μ z.1 - z.2‖ ^ 2 ∂μ +
        ∫ z : Ω × Y, 2 * ⟪regFn μ z.1 - z.2, f z.1 - regFn μ z.1⟫ ∂μ :=
    integral_add hdiff1 (hcross_int.const_mul 2)
  have hint_add2 : ∫ z : Ω × Y,
      (‖regFn μ z.1 - z.2‖ ^ 2 + 2 * ⟪regFn μ z.1 - z.2, f z.1 - regFn μ z.1⟫ +
        ‖f z.1 - regFn μ z.1‖ ^ 2) ∂μ =
      (∫ z : Ω × Y,
        (‖regFn μ z.1 - z.2‖ ^ 2 + 2 * ⟪regFn μ z.1 - z.2, f z.1 - regFn μ z.1⟫) ∂μ) +
        ∫ z : Ω × Y, ‖f z.1 - regFn μ z.1‖ ^ 2 ∂μ :=
    integral_add (hdiff1.add (hcross_int.const_mul 2)) (hdiff_f.comp_measurable measurable_fst)
  rw [integral_congr_ae (ae_of_all μ hpt), hint_add2, hint_add1,
    integral_const_mul, hcross0, mul_zero, add_zero,
    integral_comp_fst_eq hdiff_f.aestronglyMeasurable]

/-- Exact `L^2_ρ(Ω, Y)` optimality of the conditional regression function `f_μ(ω) = E(y | ω)` for
the least-squares risk `E(‖f(ω) - y‖^2)`. -/
theorem regFn_isMin_L2 {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) {f : Ω → Y}
    (hf_meas : AEStronglyMeasurable f μ.fst)
    (hf2 : Integrable (fun ω : Ω ↦ ‖f ω‖ ^ 2) μ.fst) :
    ∫ z : Ω × Y, ‖regFn μ z.1 - z.2‖ ^ 2 ∂μ ≤ ∫ z : Ω × Y, ‖f z.1 - z.2‖ ^ 2 ∂μ := by
  rw [integral_sub_sq_eq_add_cond hy2 hf_meas hf2]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Range condition `E(R_ω y) ∈ ran(P_ρ)` is equivalent to the existence of a
global minimizer `u ∈ V` of the least-squares risk `J(v) = E(‖R_ω^* v - y‖^2)`. -/
theorem mem_range_covOp_iff_exists_isMin {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) :
    meanFeatureOutput R μ ∈ Set.range (covOp R μ.fst hmeas hbdd) ↔
      ∃ u : V, ∀ v : V, lsqRisk R μ u ≤ lsqRisk R μ v :=
  exists_congr fun u ↦ covOp_eq_meanFeatureOutput_iff_isMin hmeas hbdd hy2 u

private lemma abs_inner_meanFeatureOutput_le_mul_norm_posSqrt {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) (v : V) :
    |⟪meanFeatureOutput R μ, v⟫| ≤
      √(∫ z : Ω × Y, ‖z.2‖ ^ 2 ∂μ) * ‖(covOp R μ.fst hmeas hbdd).posSqrt v‖ := by
  set Pρ := covOp R μ.fst hmeas hbdd
  set T := Pρ.posSqrt
  set A := ∫ z : Ω × Y, ‖z.2‖ ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hPρ_nonneg : 0 ≤ Pρ := isPositive_covOp R μ.fst hmeas hbdd
  have hinner_eq :
      ⟪meanFeatureOutput R μ, v⟫ = ∫ z : Ω × Y, ⟪z.2, (R z.1).adjoint v⟫ ∂μ := by
    rw [meanFeatureOutput_def, real_inner_comm,
      ← integral_inner (integrable_feature_pair hmeas hbdd hy2) v]
    refine integral_congr_ae (ae_of_all μ fun z ↦ ?_)
    dsimp only
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hnorm_T : ∫ z : Ω × Y, ‖(R z.1).adjoint v‖ ^ 2 ∂μ = ‖T v‖ ^ 2 := by
    have h1 := ContinuousLinearMap.norm_posSqrt_apply_sq hPρ_nonneg v
    rw [RCLike.re_to_real] at h1
    rw [h1, inner_covOp_self, ← integral_comp_fst_eq
      ((integrable_evalFeature_norm_sq hmeas hbdd μ.fst v).aestronglyMeasurable)]
  have hint_cross : Integrable (fun z : Ω × Y ↦ ⟪z.2, (R z.1).adjoint v⟫) μ := by
    simpa using integrable_inner_regResidual hmeas hbdd hy2 0 v
  have hint_Rv : Integrable (fun z : Ω × Y ↦ ‖(R z.1).adjoint v‖ ^ 2) μ :=
    (integrable_evalFeature_norm_sq hmeas hbdd μ.fst v).comp_measurable measurable_fst
  have hquad : ∀ t : ℝ,
      0 ≤ A * (t * t) + (-2 * ⟪meanFeatureOutput R μ, v⟫) * t + ‖T v‖ ^ 2 := by
    intro t
    have hnn : 0 ≤ ∫ z : Ω × Y, ‖t • z.2 - (R z.1).adjoint v‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hpt : ∀ z : Ω × Y,
        ‖t • z.2 - (R z.1).adjoint v‖ ^ 2 =
          (t ^ 2 * ‖z.2‖ ^ 2 - 2 * t * ⟪z.2, (R z.1).adjoint v⟫) +
            ‖(R z.1).adjoint v‖ ^ 2 := fun z ↦ by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left,
        RCLike.conj_to_real]
      ring
    have h1 : Integrable (fun z : Ω × Y ↦ t ^ 2 * ‖z.2‖ ^ 2) μ := hy2.const_mul (t ^ 2)
    have h2 : Integrable (fun z : Ω × Y ↦ 2 * t * ⟪z.2, (R z.1).adjoint v⟫) μ :=
      hint_cross.const_mul (2 * t)
    have hint_sub : ∫ z : Ω × Y,
        (t ^ 2 * ‖z.2‖ ^ 2 - 2 * t * ⟪z.2, (R z.1).adjoint v⟫) ∂μ =
        ∫ z : Ω × Y, t ^ 2 * ‖z.2‖ ^ 2 ∂μ -
          ∫ z : Ω × Y, 2 * t * ⟪z.2, (R z.1).adjoint v⟫ ∂μ :=
      integral_sub h1 h2
    have hint_add : ∫ z : Ω × Y,
        (t ^ 2 * ‖z.2‖ ^ 2 - 2 * t * ⟪z.2, (R z.1).adjoint v⟫ +
          ‖(R z.1).adjoint v‖ ^ 2) ∂μ =
        (∫ z : Ω × Y, (t ^ 2 * ‖z.2‖ ^ 2 - 2 * t * ⟪z.2, (R z.1).adjoint v⟫) ∂μ) +
          ∫ z : Ω × Y, ‖(R z.1).adjoint v‖ ^ 2 ∂μ :=
      integral_add (h1.sub h2) hint_Rv
    rw [integral_congr_ae (ae_of_all μ hpt), hint_add, hint_sub, integral_const_mul,
      integral_const_mul, ← hinner_eq, hnorm_T] at hnn
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  have hsq : ⟪meanFeatureOutput R μ, v⟫ ^ 2 ≤ (√A * ‖T v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA0]
    nlinarith
  have h_rhs_nn : 0 ≤ √A * ‖T v‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have habs_sq : |⟪meanFeatureOutput R μ, v⟫| ^ 2 ≤ (√A * ‖T v‖) ^ 2 := by
    rwa [sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) h_rhs_nn).mp habs_sq

/-- For any square-integrable output `y` (`E(‖y‖^2) < ∞`), the mean feature output `E(R_ω y)`
always belongs to the range of the positive square root `P_ρ^{1/2}` of the covariance operator. -/
theorem meanFeatureOutput_mem_range_posSqrt {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) :
    meanFeatureOutput R μ ∈ Set.range (covOp R μ.fst hmeas hbdd).posSqrt := by
  set Pρ := covOp R μ.fst hmeas hbdd
  set T := Pρ.posSqrt
  set g := meanFeatureOutput R μ
  set C := √(∫ z : Ω × Y, ‖z.2‖ ^ 2 ∂μ)
  have hbound : ∀ v : V, |⟪g, v⟫| ≤ C * ‖T v‖ :=
    abs_inner_meanFeatureOutput_le_mul_norm_posSqrt hmeas hbdd hy2
  have hwd : ∀ v₁ v₂ : V, T v₁ = T v₂ → ⟪g, v₁⟫ = ⟪g, v₂⟫ := by
    intro v₁ v₂ hTv
    have hsub : |⟪g, v₁ - v₂⟫| ≤ 0 := by
      have h1 := hbound (v₁ - v₂)
      rw [map_sub, hTv, sub_self, norm_zero, mul_zero] at h1
      exact h1
    have h0 : ⟪g, v₁ - v₂⟫ = 0 := abs_nonpos_iff.mp hsub
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0
  let R₀ : Submodule ℝ V := LinearMap.range (T : V →ₗ[ℝ] V)
  let choosePre : R₀ → V := fun x ↦ x.2.choose
  have hchoose : ∀ x : R₀, T (choosePre x) = x.1 := fun x ↦ x.2.choose_spec
  let φ₀ : R₀ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟪g, choosePre x⟫
        map_add' := fun x y ↦ by
          have hT : T (choosePre (x + y)) = T (choosePre x + choosePre y) := by
            rw [map_add, hchoose, hchoose, hchoose]; rfl
          rw [hwd _ _ hT, inner_add_right]
        map_smul' := fun c x ↦ by
          have hT : T (choosePre (c • x)) = T (c • choosePre x) := by
            rw [map_smul, hchoose, hchoose]; rfl
          rw [hwd _ _ hT, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      C
      fun x ↦ by
        change ‖⟪g, choosePre x⟫‖ ≤ C * ‖x‖
        rw [Real.norm_eq_abs]
        have h1 := hbound (choosePre x)
        rwa [hchoose] at h1
  have hφ₀_apply : ∀ v : V, φ₀ ⟨T v, ⟨v, rfl⟩⟩ = ⟪g, v⟫ := fun v ↦
    hwd (choosePre ⟨T v, ⟨v, rfl⟩⟩) v (hchoose ⟨T v, ⟨v, rfl⟩⟩)
  let S : Submodule ℝ V := R₀.topologicalClosure
  have : CompleteSpace S := R₀.isClosed_topologicalClosure.completeSpace_coe
  let ι : R₀ →L[ℝ] S :=
    { toFun := fun x ↦ ⟨x.1, R₀.le_topologicalClosure x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_subtype_val.subtype_mk _ }
  have hι_iso : Isometry ι := fun x y ↦ rfl
  have hι_unif : IsUniformInducing ι := hι_iso.isUniformInducing
  have hι_dense : DenseRange ι := by
    rw [Metric.denseRange_iff]
    intro s r hr
    have hs : s.1 ∈ closure (R₀ : Set V) := s.2
    obtain ⟨y, hyR, hdist⟩ := Metric.mem_closure_iff.mp hs r hr
    exact ⟨⟨y, hyR⟩, hdist⟩
  let φ : S →L[ℝ] ℝ := φ₀.extend ι
  let u₀ : S := (InnerProductSpace.toDual ℝ S).symm φ
  refine ⟨(u₀ : V), ?_⟩
  refine ext_inner_right ℝ fun v ↦ ?_
  have hmemS : T v ∈ S := R₀.le_topologicalClosure ⟨v, rfl⟩
  calc ⟪T (u₀ : V), v⟫ = ⟪(u₀ : V), T v⟫ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_posSqrt]
    _ = ⟪u₀, (⟨T v, hmemS⟩ : S)⟫ := rfl
    _ = φ ⟨T v, hmemS⟩ := InnerProductSpace.toDual_symm_apply
    _ = φ (ι ⟨T v, ⟨v, rfl⟩⟩) := rfl
    _ = φ₀ ⟨T v, ⟨v, rfl⟩⟩ := ContinuousLinearMap.extend_eq φ₀ hι_dense hι_unif _
    _ = ⟪g, v⟫ := hφ₀_apply v

/-- Identity `g := E(R_ω y) = E(R_ω f_μ(ω))` relating the mean feature output to the conditional
regression function `f_μ(ω) = E(y | ω)` (line 990). -/
theorem meanFeatureOutput_eq_integral_regFn {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) :
    meanFeatureOutput R μ = ∫ ω : Ω, R ω (regFn μ ω) ∂μ.fst := by
  have hint : Integrable (fun z : Ω × Y ↦ R z.1 z.2) μ :=
    integrable_feature_pair hmeas hbdd hy2
  have hcond_int_y : ∀ᵐ ω ∂μ.fst, Integrable (fun y : Y ↦ y) (μ.condKernel ω) :=
    (integrable_snd_of_integrable_sq hy2).condKernel_ae
  rw [meanFeatureOutput_def, ← Measure.integral_condKernel hint]
  refine integral_congr_ae ?_
  filter_upwards [hcond_int_y] with ω hω
  rw [(R ω).integral_comp_comm hω, ← regFn_def]

omit [SeparableSpace V] in
/-- Orthogonal conditional decomposition of `noiseVar`:
`σ_H^2(u) = E(‖y - f_μ(ω)‖^2) + E(‖f_μ(ω) - R_ω^* u‖^2)`. -/
theorem noiseVar_eq_add_cond {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsFiniteMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ) (u : V) :
    noiseVar R μ u =
      ∫ z : Ω × Y, ‖z.2 - regFn μ z.1‖ ^ 2 ∂μ +
        ∫ ω : Ω, ‖regFn μ ω - (R ω).adjoint u‖ ^ 2 ∂μ.fst := by
  have h1 : noiseVar R μ u = ∫ z : Ω × Y, ‖(R z.1).adjoint u - z.2‖ ^ 2 ∂μ := by
    rw [noiseVar_def]
    refine integral_congr_ae (ae_of_all μ fun z ↦ ?_)
    dsimp only
    rw [regResidual_apply, norm_sub_rev]
  rw [h1, integral_sub_sq_eq_add_cond hy2
    (stronglyMeasurable_evalFeature hmeas u).aestronglyMeasurable
    (integrable_evalFeature_norm_sq hmeas hbdd μ.fst u)]
  congr 1
  · refine integral_congr_ae (ae_of_all μ fun z ↦ ?_)
    dsimp only
    rw [norm_sub_rev]
  · refine integral_congr_ae (ae_of_all μ.fst fun ω ↦ ?_)
    dsimp only
    rw [norm_sub_rev]

end RegressionRiskAndNoise

end Papers.arxiv_2309_07779
