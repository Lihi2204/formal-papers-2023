module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congwen Liu, Heng Xu, "Lipschitz continuity
   of the solutions to the Dirichlet problems for the invariant Laplacians", arXiv:2304.07760 (v1),
   https://arxiv.org/abs/2304.07760v1, DOI: https://doi.org/10.1016/j.jmaa.2024.128447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2304_07760.Basic
public import Papers.arxiv_2304_07760.PoissonKernel
public import Papers.arxiv_2304_07760.DirichletExistence
public import Papers.arxiv_2304_07760.Counterexamples

import PaperLib.Analysis.HarmonicAnalysis.SphereRieszPotential
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Global Lipschitz Regularity for Invariant Laplacians (`ϑ > 0`) and Main Dichotomy

This module formalizes Section 4, Theorem 1.1(ii), the combined Theorem 1.1, Remark 1, and
intended-domain non-vacuity witnesses of Liu and Xu (`arXiv:2304.07760v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2304_07760.norm_fderiv_invPoissonIntegral_comp_linearIsometryEquiv`,
  `Papers.arxiv_2304_07760.lipschitzWith_comp_sphere_linearIsometryEquiv`,
  `Papers.arxiv_2304_07760.exists_linearIsometryEquiv_symm_apply_eq_smul_single`:
  orthogonal invariance of the gradient norm and reduction to the positive `e₁`-axis `r • e₁`.
* `Papers.arxiv_2304_07760.exists_norm_partial_invPoissonIntegral_single_le`:
  uniform bound on all coordinate partial derivatives `∂_{x_k} 𝒫_ϑ[φ](r • e₁)` for `r ∈ [0, 1)`
  when `ϑ > 0` and `φ` is Lipschitz.
* `Papers.arxiv_2304_07760.printed_section4_I2_I3_I4_unbounded`:
  disproof at `n = 2`, `ϑ = 1` of the printed Section 4 Case 2 integrals `I₂, I₃, I₄` (whose
  literal source display omits the Lipschitz factor `‖ζ - e₁‖`).
* `Papers.arxiv_2304_07760.exists_norm_fderiv_invPoissonIntegral_le`:
  uniform gradient bound `sup_{x ∈ 𝔹ⁿ} ‖∇(𝒫_ϑ[φ])(x)‖ < ∞` for `ϑ > 0`.
* `Papers.arxiv_2304_07760.lipschitzOn_of_isInvHarmonicDirichletSol_of_pos`,
  `Papers.arxiv_2304_07760.lipschitzOn_ball_of_isInvHarmonicDirichletSol_of_pos`:
  Theorem 1.1(ii) on `Metric.closedBall 0 1` and `Metric.ball 0 1`.
* `Papers.arxiv_2304_07760.lipschitz_dirichlet_iff_pos`:
  combined Theorem 1.1 characterizing Lipschitz preservation by `0 < ϑ`.
* `Papers.arxiv_2304_07760.hyperbolic_lipschitz_dirichlet_iff`:
  Remark 1 specializing Theorem 1.1 to the hyperbolic Laplacian (`3 ≤ n`).
* `Papers.arxiv_2304_07760.nonvacuity_witness_fin_three_one`,
  `Papers.arxiv_2304_07760.nonvacuity_witness_fin_two_zero`:
  intended-domain non-vacuity witnesses on `𝔹³` (`ϑ = 1`) and `𝔹²` (`ϑ = 0`).

## Source correspondence

`main.tex` (Sections 1 & 4, lines 221–243, 470–583):
* `\eqref{eqn:compobyorth}` (lines 482–500):
  `norm_fderiv_invPoissonIntegral_comp_linearIsometryEquiv`,
  `lipschitzWith_comp_sphere_linearIsometryEquiv`,
  `exists_linearIsometryEquiv_symm_apply_eq_smul_single`.
* `Claim` (Section 4, lines 507–583): `exists_norm_partial_invPoissonIntegral_single_le`.
* Section 4 Case 2 printed `I₂, I₃, I₄` (lines 574–579): `printed_section4_I2_I3_I4_unbounded`.
* `\eqref{eqn:gradient}` (lines 476–480): `exists_norm_fderiv_invPoissonIntegral_le`.
* , Part (ii) and combined dichotomy (lines 221–237):
  `lipschitzOn_of_isInvHarmonicDirichletSol_of_pos`,
  `lipschitzOn_ball_of_isInvHarmonicDirichletSol_of_pos`, `lipschitz_dirichlet_iff_pos`.
* `Remark 1` (lines 239–243): `hyperbolic_lipschitz_dirichlet_iff`.

## Formalization Notes

* Section 4, Case 2, `I₂`, `I₃`, `I₄` (`main.tex`, lines 574–579
  of `arXiv:2304.07760v1`): the displayed integrals omit `|ζ - e₁|` from `|φ(ζ) - φ(e₁)| ≤
  L |ζ - e₁|` (and `I₄` writes `(1 - r ^ 2) ^ (2 + 2 * ϑ)` instead of `(1 - r ^ 2) ^ (1 + 2 * ϑ)
  * (1 - r)`), so each printed integral diverges at rate `(1 - r)⁻¹` as `r → 1⁻` (disproved at
  `n = 2`, `ϑ = 1` in `printed_section4_I2_I3_I4_unbounded`). Retaining `|ζ - e₁|` repairs Case 2
  and leaves the Claim and all downstream theorems valid as stated; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_07760

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. Orthogonal Invariance and Reduction to the Axis `r • e₁` -/

/-- Orthogonal covariance of the gradient norm: for any boundary function `φ : 𝕊ⁿ⁻¹ → ℝ`,
orthogonal transformation `T : E ≃ₗᵢ[ℝ] E`, and `x : E`,
`‖fderiv ℝ (invPoissonIntegral ϑ φ) x‖ = ‖fderiv ℝ (invPoissonIntegral ϑ (φ ∘ T)) (T.symm x)‖`. -/
theorem norm_fderiv_invPoissonIntegral_comp_linearIsometryEquiv {n : ℕ} (ϑ : ℝ)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (invPoissonIntegral ϑ φ) x‖ =
      ‖fderiv ℝ
        (invPoissonIntegral ϑ (φ ∘ Subtype.map T (fun y hy ↦ by simpa using hy)))
        (T.symm x)‖ := by
  have hfun :
      invPoissonIntegral ϑ (φ ∘ Subtype.map T (fun y hy ↦ by simpa using hy)) =
        (invPoissonIntegral ϑ φ) ∘ T.toContinuousLinearEquiv := by
    ext y
    exact (invPoissonIntegral_comp_linearIsometryEquiv ϑ T φ y).symm
  have hfderiv :
      fderiv ℝ (invPoissonIntegral ϑ (φ ∘ Subtype.map T (fun y hy ↦ by simpa using hy)))
          (T.symm x) =
        (fderiv ℝ (invPoissonIntegral ϑ φ) x).comp
          T.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [hfun, T.toContinuousLinearEquiv.comp_right_fderiv]
    simp
  rw [hfderiv]
  symm
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    calc ‖fderiv ℝ (invPoissonIntegral ϑ φ) x (T v)‖
        ≤ ‖fderiv ℝ (invPoissonIntegral ϑ φ) x‖ * ‖T v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (invPoissonIntegral ϑ φ) x‖ * ‖v‖ := by rw [T.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hv : T (T.symm v) = v := T.apply_symm_apply v
    calc ‖fderiv ℝ (invPoissonIntegral ϑ φ) x v‖
        = ‖((fderiv ℝ (invPoissonIntegral ϑ φ) x).comp
            T.toContinuousLinearEquiv.toContinuousLinearMap) (T.symm v)‖ := by
          simp [hv]
      _ ≤ ‖(fderiv ℝ (invPoissonIntegral ϑ φ) x).comp
            T.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖T.symm v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(fderiv ℝ (invPoissonIntegral ϑ φ) x).comp
            T.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖v‖ := by
          rw [T.symm.norm_map]

/-- Composing a Lipschitz boundary function on `𝕊ⁿ⁻¹` with an orthogonal transformation preserves
the Lipschitz constant. -/
theorem lipschitzWith_comp_sphere_linearIsometryEquiv {n : ℕ} {L : ℝ≥0}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : LipschitzWith L φ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    LipschitzWith L (φ ∘ Subtype.map T (fun y hy ↦ by simpa using hy)) := by
  refine LipschitzWith.of_dist_le_mul fun ζ η ↦ ?_
  calc dist (φ (Subtype.map T (fun y hy ↦ by simpa using hy) ζ))
        (φ (Subtype.map T (fun y hy ↦ by simpa using hy) η))
      ≤ (L : ℝ) * dist (Subtype.map T (fun y hy ↦ by simpa using hy) ζ)
          (Subtype.map T (fun y hy ↦ by simpa using hy) η) := hφ.dist_le_mul _ _
    _ = (L : ℝ) * dist ζ η := by simp [Subtype.dist_eq, T.dist_map]

/-- For every `x : EuclideanSpace ℝ (Fin n)` (`n ≥ 2`), there exists an orthogonal transformation
`T` mapping `T.symm x = ‖x‖ • e₁`. -/
theorem exists_linearIsometryEquiv_symm_apply_eq_smul_single {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      T.symm x = ‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1 := by
  let w : EuclideanSpace ℝ (Fin n) := ‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1
  have hnorm : ‖x‖ = ‖w‖ := by
    simp [w, norm_smul]
  let f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (x - w))ᗮ
  refine ⟨f.symm, ?_⟩
  simpa using Submodule.reflection_sub hnorm

/-! ### 2. Uniform Axis Partial Derivative Bound and Gradient Bound for `ϑ > 0` -/

private lemma one_sub_sq_le_two_mul_one_sub {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    1 - r ^ 2 ≤ 2 * (1 - r) := by
  nlinarith [hr.1, hr.2]

private lemma norm_sub_smul_single_pos {n : ℕ} (hn : 2 ≤ n)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    0 < ‖(ζ : EuclideanSpace ℝ (Fin n)) -
      r • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hζ : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hre₀ : ‖r • e₀‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    simp [e₀]
  have htri : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ - ‖r • e₀‖ ≤
      ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ := norm_sub_norm_le _ _
  linarith [hr.2]

private lemma continuous_fderiv_invPoissonKernel_single_smul {n : ℕ} (hn : 2 ≤ n) (ϑ : ℝ)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hr_ball : r • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (k : Fin n) :
    Continuous (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ)
        (r • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))
        (EuclideanSpace.single k 1)) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  simp_rw [fun ζ ↦ fderiv_invPoissonKernel_single ϑ hr_ball ζ k]
  have hden_pos : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ := fun ζ ↦ by
    rw [norm_sub_rev]
    exact norm_sub_smul_single_pos hn ζ hr
  have hden_cont : Continuous (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + 2 * ϑ + 2)) :=
    (continuous_const.sub continuous_subtype_val).norm.rpow continuous_const fun ζ ↦
      Or.inl (hden_pos ζ).ne'
  refine Continuous.sub ?_ ?_
  · refine continuous_const.mul (Continuous.div ?_ hden_cont fun ζ ↦
      (Real.rpow_pos_of_pos (hden_pos ζ) _).ne')
    exact continuous_const.mul ((continuous_const.sub continuous_subtype_val).norm.pow 2)
  · refine continuous_const.mul (Continuous.div ?_ hden_cont fun ζ ↦
      (Real.rpow_pos_of_pos (hden_pos ζ) _).ne')
    have hcoord : Continuous (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (ζ : EuclideanSpace ℝ (Fin n)) k) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).comp continuous_subtype_val
    exact continuous_const.mul (continuous_const.sub hcoord)

private lemma integrable_sphere_rpow_div_smul {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (a b : ℝ) (ha : 0 < a) :
    Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖(ζ : EuclideanSpace ℝ (Fin n)) -
            EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ ^ a /
          ‖(ζ : EuclideanSpace ℝ (Fin n)) -
            r • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ ^ b)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  refine Continuous.integrable_of_hasCompactSupport (Continuous.div ?_ ?_ fun ζ ↦
      (Real.rpow_pos_of_pos (norm_sub_smul_single_pos hn ζ hr) _).ne')
    (HasCompactSupport.of_compactSpace _)
  · exact (continuous_subtype_val.sub continuous_const).norm.rpow continuous_const fun _ ↦
      Or.inr ha
  · exact (continuous_subtype_val.sub continuous_const).norm.rpow continuous_const fun ζ ↦
      Or.inl (norm_sub_smul_single_pos hn ζ hr).ne'

private lemma exists_norm_partial_invPoissonIntegral_single_le_uniform {n : ℕ} (hn : 2 ≤ n)
    {ϑ : ℝ} (hϑ : 0 < ϑ) (L : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ),
        LipschitzWith L φ → (∀ ζ, |φ ζ| ≤ M) →
        ∀ (k : Fin n) (r : ℝ), r ∈ Set.Ico (0 : ℝ) 1 →
          |fderiv ℝ (invPoissonIntegral ϑ φ)
            (r • EuclideanSpace.single ⟨0, by omega⟩ 1) (EuclideanSpace.single k 1)| ≤ C := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_sph : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [e₀]
  let ζ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨e₀, he₀_sph⟩
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hpc_pos : 0 < poissonConst n ϑ := poissonConst_pos hn (by linarith)
  have h12ϑ_pos : 0 < 1 + 2 * ϑ := by linarith
  have hn2ϑ_pos : 0 < (n : ℝ) + 2 * ϑ := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := exists_norm_integral_fderiv_invPoissonKernel_single_le hn hϑ
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    MeasureTheory.exists_integral_uniformSphereMeasure_rpow_div_single_le hn
      (p := 2 * ϑ + 3) (q := 2) (by norm_num) (by linarith)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    MeasureTheory.exists_integral_uniformSphereMeasure_rpow_div_single_le hn
      (p := 2 * ϑ + 1) (q := 1) (by norm_num) (by linarith)
  obtain ⟨C₃, hC₃_pos, hC₃⟩ :=
    MeasureTheory.exists_integral_uniformSphereMeasure_rpow_div_single_le hn
      (p := 2 * ϑ + 3) (q := 1) (by norm_num) (by linarith)
  let K₁ : ℝ := ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (2 : ℝ) ^ (1 + 2 * ϑ) * C₁
  let K₂ : ℝ := M * B₁ +
    2 * (1 + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (2 : ℝ) ^ (2 * ϑ) * C₂ +
    ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (2 : ℝ) ^ (1 + 2 * ϑ) * C₁ +
    ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (2 : ℝ) ^ (1 + 2 * ϑ) * C₃
  refine ⟨K₁ + K₂ + 1, by dsimp only [K₁, K₂]; positivity,
    fun φ hφ hφ_bdd k r hr ↦ ?_⟩
  have hr_norm : ‖r • e₀‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1, he₀_norm, mul_one]
  have hr_ball : r • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hr_norm]
    exact hr.2
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1mr2_le : 1 - r ^ 2 ≤ 2 * (1 - r) := one_sub_sq_le_two_mul_one_sub hr
  have hlip_ζ₀ : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |φ ζ - φ ζ₀| ≤ (L : ℝ) * ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ := by
    intro ζ
    have h := hφ.dist_le_mul ζ ζ₀
    rwa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at h
  by_cases hk : k = i₀
  · -- Case 2: `k = ⟨0, _⟩`
    subst hk
    have hsplit : fderiv ℝ (invPoissonIntegral ϑ φ) (r • e₀) (EuclideanSpace.single i₀ 1) =
        φ ζ₀ *
          (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀) (EuclideanSpace.single i₀ 1) ∂μ) +
        ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀) (EuclideanSpace.single i₀ 1) *
            (φ ζ - φ ζ₀) ∂μ := by
      have hcont_k := continuous_fderiv_invPoissonKernel_single_smul hn ϑ hr hr_ball i₀
      rw [fderiv_invPoissonIntegral_apply ϑ hφ.continuous hr_ball (EuclideanSpace.single i₀ 1),
        ← integral_const_mul, ← integral_add]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
        ring
      · exact (continuous_const.mul hcont_k).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (hcont_k.mul (hφ.continuous.sub continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hI1 : |φ ζ₀ *
        (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀) (EuclideanSpace.single i₀ 1) ∂μ)| ≤
        M * B₁ := by
      rw [abs_mul]
      exact mul_le_mul (hφ_bdd ζ₀) (hB₁ i₀ hr_ball) (abs_nonneg _) hM
    let G : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun ζ ↦
      2 * (1 + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (1 - r ^ 2) ^ (2 * ϑ) *
          (‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
            ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 1))) +
        ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (1 - r ^ 2) ^ (1 + 2 * ϑ) *
          (‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (2 : ℝ) /
            ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3))) +
        ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (1 - r ^ 2) ^ (1 + 2 * ϑ) * (1 - r) *
          (‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
            ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)))
    have hi_a : Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
          ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 1))) μ :=
      integrable_sphere_rpow_div_smul hn hr 1 ((n : ℝ) - 1 + (2 * ϑ + 1)) one_pos
    have hi_b : Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (2 : ℝ) /
          ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3))) μ :=
      integrable_sphere_rpow_div_smul hn hr 2 ((n : ℝ) - 1 + (2 * ϑ + 3)) two_pos
    have hi_c : Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
          ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3))) μ :=
      integrable_sphere_rpow_div_smul hn hr 1 ((n : ℝ) - 1 + (2 * ϑ + 3)) one_pos
    have hG_int : Integrable G μ := ((hi_a.const_mul _).add (hi_b.const_mul _)).add
      (hi_c.const_mul _)
    have hpt : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀) (EuclideanSpace.single i₀ 1) *
          (φ ζ - φ ζ₀)‖ ≤ G ζ := by
      intro ζ
      rw [Real.norm_eq_abs, abs_mul, fderiv_invPoissonKernel_single ϑ hr_ball ζ i₀, hr_norm]
      have hcoord0 : (r • e₀) i₀ = r := by simp [e₀, i₀]
      have hd_pos : 0 < ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ :=
        norm_sub_smul_single_pos hn ζ hr
      have hd_rev : ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ =
          ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ := norm_sub_rev _ _
      have hd_sq : ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ 2 /
          ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) + 2 * ϑ + 2) =
          1 / ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 1)) := by
        rw [← Real.rpow_natCast ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ 2,
          div_eq_div_iff (Real.rpow_pos_of_pos hd_pos _).ne'
            (Real.rpow_pos_of_pos hd_pos _).ne', one_mul, ← Real.rpow_add hd_pos]
        congr 1; push_cast; ring
      have hdiff_coord : |r - (ζ : EuclideanSpace ℝ (Fin n)) i₀| ≤
          ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ + (1 - r) := by
        have h1 : r - (ζ : EuclideanSpace ℝ (Fin n)) i₀ =
            (e₀ i₀ - (ζ : EuclideanSpace ℝ (Fin n)) i₀) - (1 - r) := by
          simp [e₀, i₀]
        have h2 : |e₀ i₀ - (ζ : EuclideanSpace ℝ (Fin n)) i₀| ≤
            ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ := by
          rw [abs_sub_comm]
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le ((ζ : EuclideanSpace ℝ (Fin n)) - e₀) i₀
        rw [h1]
        exact (abs_sub _ _).trans (by rw [abs_of_pos h1mr_pos]; linarith)
      rw [hcoord0, hd_rev, ← mul_div_assoc, ← mul_div_assoc]
      have htri1 :
          |-2 * (1 + 2 * ϑ) * poissonConst n ϑ *
              ((1 - r ^ 2) ^ (2 * ϑ) * r * ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ 2) /
              ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) + 2 * ϑ + 2) -
            ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ *
              ((1 - r ^ 2) ^ (1 + 2 * ϑ) * (r - (ζ : EuclideanSpace ℝ (Fin n)) i₀)) /
              ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) + 2 * ϑ + 2)| ≤
          2 * (1 + 2 * ϑ) * poissonConst n ϑ * (1 - r ^ 2) ^ (2 * ϑ) *
              (1 / ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 1))) +
            ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (1 - r ^ 2) ^ (1 + 2 * ϑ) *
              (‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ + (1 - r)) /
              ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) := by
        refine (abs_sub _ _).trans ?_
        have ha1 :
            |-2 * (1 + 2 * ϑ) * poissonConst n ϑ *
                ((1 - r ^ 2) ^ (2 * ϑ) * r * ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ 2) /
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) + 2 * ϑ + 2)| ≤
              2 * (1 + 2 * ϑ) * poissonConst n ϑ * (1 - r ^ 2) ^ (2 * ϑ) *
                (1 / ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 1))) := by
          rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hd_pos _)]
          simp only [abs_mul, abs_pow, abs_norm]
          rw [show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos h12ϑ_pos, abs_of_pos hpc_pos,
            abs_of_pos (by positivity : 0 < (1 - r ^ 2) ^ (2 * ϑ)), abs_of_nonneg hr.1]
          calc 2 * (1 + 2 * ϑ) * poissonConst n ϑ *
                ((1 - r ^ 2) ^ (2 * ϑ) * r * ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ 2) /
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) + 2 * ϑ + 2)
              ≤ 2 * (1 + 2 * ϑ) * poissonConst n ϑ *
                  ((1 - r ^ 2) ^ (2 * ϑ) * 1 * ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ 2) /
                  ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) + 2 * ϑ + 2) := by
                gcongr
                exact hr.2.le
            _ = 2 * (1 + 2 * ϑ) * poissonConst n ϑ * (1 - r ^ 2) ^ (2 * ϑ) *
                  (‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ 2 /
                    ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) + 2 * ϑ + 2)) := by
                ring
            _ = _ := by rw [hd_sq]
        have ha2 :
            |((n : ℝ) + 2 * ϑ) * poissonConst n ϑ *
                ((1 - r ^ 2) ^ (1 + 2 * ϑ) * (r - (ζ : EuclideanSpace ℝ (Fin n)) i₀)) /
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) + 2 * ϑ + 2)| ≤
              ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (1 - r ^ 2) ^ (1 + 2 * ϑ) *
                (‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ + (1 - r)) /
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) := by
          rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hd_pos _)]
          simp only [abs_mul]
          rw [abs_of_pos hn2ϑ_pos, abs_of_pos hpc_pos,
            abs_of_pos (by positivity : 0 < (1 - r ^ 2) ^ (1 + 2 * ϑ)),
            show (n : ℝ) + 2 * ϑ + 2 = (n : ℝ) - 1 + (2 * ϑ + 3) by ring,
            ← mul_assoc (((n : ℝ) + 2 * ϑ) * poissonConst n ϑ)]
          gcongr
        exact add_le_add ha1 ha2
      exact (mul_le_mul htri1 (hlip_ζ₀ ζ) (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp only [G]; rw [Real.rpow_one, Real.rpow_two]; ring)
    have hint_le :
        |∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀) (EuclideanSpace.single i₀ 1) *
              (φ ζ - φ ζ₀) ∂μ| ≤
          ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G ζ ∂μ :=
      (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hG_int
        (Filter.Eventually.of_forall hpt))
    have hG_eval : ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G ζ ∂μ ≤
        2 * (1 + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (2 : ℝ) ^ (2 * ϑ) * C₂ +
        ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (2 : ℝ) ^ (1 + 2 * ϑ) * C₁ +
        ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (2 : ℝ) ^ (1 + 2 * ϑ) * C₃ := by
      have hG_split : ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G ζ ∂μ =
          2 * (1 + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (1 - r ^ 2) ^ (2 * ϑ) *
            (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 1)) ∂μ) +
          ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (1 - r ^ 2) ^ (1 + 2 * ϑ) *
            (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (2 : ℝ) /
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) ∂μ) +
          ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (1 - r ^ 2) ^ (1 + 2 * ϑ) * (1 - r) *
            (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) ∂μ) := by
        dsimp only [G]
        rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
        · exact hi_a.const_mul _
        · exact hi_b.const_mul _
        · exact (hi_a.const_mul _).add (hi_b.const_mul _)
        · exact hi_c.const_mul _
      rw [hG_split]
      have hb_a : (1 - r ^ 2) ^ (2 * ϑ) *
          (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
              ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 1)) ∂μ) ≤
          (2 : ℝ) ^ (2 * ϑ) * C₂ := by
        have h1 : (1 - r ^ 2) ^ (2 * ϑ) ≤ (2 : ℝ) ^ (2 * ϑ) * (1 - r) ^ (2 * ϑ) := by
          rw [← Real.mul_rpow zero_le_two h1mr_pos.le]
          exact Real.rpow_le_rpow h1mr2_pos.le h1mr2_le (by linarith)
        have h2 := hC₂ r hr
        rw [show (2 * ϑ + 1 : ℝ) - 1 = 2 * ϑ by ring] at h2
        calc (1 - r ^ 2) ^ (2 * ϑ) *
              (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
                  ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 1)) ∂μ)
            ≤ ((2 : ℝ) ^ (2 * ϑ) * (1 - r) ^ (2 * ϑ)) * (C₂ / (1 - r) ^ (2 * ϑ)) := by
              gcongr
          _ = (2 : ℝ) ^ (2 * ϑ) * C₂ := by
              field_simp [(Real.rpow_pos_of_pos h1mr_pos _).ne']
      have hb_b : (1 - r ^ 2) ^ (1 + 2 * ϑ) *
          (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (2 : ℝ) /
              ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) ∂μ) ≤
          (2 : ℝ) ^ (1 + 2 * ϑ) * C₁ := by
        have h1 : (1 - r ^ 2) ^ (1 + 2 * ϑ) ≤ (2 : ℝ) ^ (1 + 2 * ϑ) * (1 - r) ^ (1 + 2 * ϑ) := by
          rw [← Real.mul_rpow zero_le_two h1mr_pos.le]
          exact Real.rpow_le_rpow h1mr2_pos.le h1mr2_le (by linarith)
        have h2 := hC₁ r hr
        rw [show (2 * ϑ + 3 : ℝ) - 2 = 1 + 2 * ϑ by ring] at h2
        calc (1 - r ^ 2) ^ (1 + 2 * ϑ) *
              (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (2 : ℝ) /
                  ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) ∂μ)
            ≤ ((2 : ℝ) ^ (1 + 2 * ϑ) * (1 - r) ^ (1 + 2 * ϑ)) * (C₁ / (1 - r) ^ (1 + 2 * ϑ)) := by
              gcongr
          _ = (2 : ℝ) ^ (1 + 2 * ϑ) * C₁ := by
              field_simp [(Real.rpow_pos_of_pos h1mr_pos _).ne']
      have hb_c : (1 - r ^ 2) ^ (1 + 2 * ϑ) * (1 - r) *
          (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
              ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) ∂μ) ≤
          (2 : ℝ) ^ (1 + 2 * ϑ) * C₃ := by
        have h1 : (1 - r ^ 2) ^ (1 + 2 * ϑ) ≤ (2 : ℝ) ^ (1 + 2 * ϑ) * (1 - r) ^ (1 + 2 * ϑ) := by
          rw [← Real.mul_rpow zero_le_two h1mr_pos.le]
          exact Real.rpow_le_rpow h1mr2_pos.le h1mr2_le (by linarith)
        have h2 := hC₃ r hr
        rw [show (2 * ϑ + 3 : ℝ) - 1 = (1 + 2 * ϑ) + 1 by ring,
          Real.rpow_add h1mr_pos, Real.rpow_one] at h2
        calc (1 - r ^ 2) ^ (1 + 2 * ϑ) * (1 - r) *
              (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
                  ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) ∂μ)
            ≤ ((2 : ℝ) ^ (1 + 2 * ϑ) * (1 - r) ^ (1 + 2 * ϑ)) * (1 - r) *
                (C₃ / ((1 - r) ^ (1 + 2 * ϑ) * (1 - r))) := by
              gcongr
          _ = (2 : ℝ) ^ (1 + 2 * ϑ) * C₃ := by
              field_simp [(Real.rpow_pos_of_pos h1mr_pos _).ne', h1mr_pos.ne']
      calc 2 * (1 + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (1 - r ^ 2) ^ (2 * ϑ) *
              (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
                  ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 1)) ∂μ) +
            ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (1 - r ^ 2) ^ (1 + 2 * ϑ) *
              (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (2 : ℝ) /
                  ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) ∂μ) +
            ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (1 - r ^ 2) ^ (1 + 2 * ϑ) * (1 - r) *
              (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
                  ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) ∂μ)
          = (2 * (1 + 2 * ϑ) * poissonConst n ϑ * (L : ℝ)) *
              ((1 - r ^ 2) ^ (2 * ϑ) *
                (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                  ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
                    ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 1)) ∂μ)) +
            (((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ)) *
              ((1 - r ^ 2) ^ (1 + 2 * ϑ) *
                (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                  ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (2 : ℝ) /
                    ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) ∂μ)) +
            (((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ)) *
              ((1 - r ^ 2) ^ (1 + 2 * ϑ) * (1 - r) *
                (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                  ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (1 : ℝ) /
                    ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3))
                      ∂μ)) := by
              ring
        _ ≤ (2 * (1 + 2 * ϑ) * poissonConst n ϑ * (L : ℝ)) * ((2 : ℝ) ^ (2 * ϑ) * C₂) +
              (((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ)) * ((2 : ℝ) ^ (1 + 2 * ϑ) * C₁) +
              (((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ)) *
                ((2 : ℝ) ^ (1 + 2 * ϑ) * C₃) := by
              gcongr
        _ = _ := by ring
    calc |fderiv ℝ (invPoissonIntegral ϑ φ) (r • e₀) (EuclideanSpace.single i₀ 1)|
        ≤ |φ ζ₀ *
            (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀) (EuclideanSpace.single i₀ 1) ∂μ)| +
          |∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀) (EuclideanSpace.single i₀ 1) *
              (φ ζ - φ ζ₀) ∂μ| := by
          rw [hsplit]
          exact abs_add_le _ _
      _ ≤ M * B₁ +
          (2 * (1 + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (2 : ℝ) ^ (2 * ϑ) * C₂ +
            ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (2 : ℝ) ^ (1 + 2 * ϑ) * C₁ +
            ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (2 : ℝ) ^ (1 + 2 * ϑ) * C₃) :=
          add_le_add hI1 (hint_le.trans hG_eval)
      _ = K₂ := by dsimp only [K₂]; ring
      _ ≤ K₁ + K₂ + 1 := by
          dsimp only [K₁]
          linarith [show 0 ≤ K₁ by dsimp only [K₁]; positivity]
  · -- Case 1: `k ≠ ⟨0, _⟩`
    have hcoord_k : (r • e₀) k = 0 := by
      simp [e₀, EuclideanSpace.single, Ne.symm hk]
    have hzero_int :
        ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀)
            (EuclideanSpace.single k 1) ∂μ = 0 := by
      rw [integral_fderiv_invPoissonKernel_single hn ϑ hr_ball k, hcoord_k, mul_zero]
    have hrewrite :
        fderiv ℝ (invPoissonIntegral ϑ φ) (r • e₀) (EuclideanSpace.single k 1) =
        ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀) (EuclideanSpace.single k 1) *
            (φ ζ - φ ζ₀) ∂μ := by
      rw [fderiv_invPoissonIntegral_apply ϑ hφ.continuous hr_ball (EuclideanSpace.single k 1)]
      have hsub_zero :
          (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀) (EuclideanSpace.single k 1) *
              φ ζ ∂μ) -
          φ ζ₀ *
            (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀)
                (EuclideanSpace.single k 1) ∂μ) =
          ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀) (EuclideanSpace.single k 1) *
              (φ ζ - φ ζ₀) ∂μ := by
        have hcont_k := continuous_fderiv_invPoissonKernel_single_smul hn ϑ hr hr_ball k
        rw [← integral_const_mul, ← integral_sub]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
          ring
        · exact (hcont_k.mul hφ.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact (continuous_const.mul hcont_k).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [hzero_int, mul_zero, sub_zero] at hsub_zero
      exact hsub_zero
    let G₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun ζ ↦
      ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ) * (1 - r ^ 2) ^ (1 + 2 * ϑ) *
        (‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (2 : ℝ) /
          ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)))
    have hG₁_int : Integrable G₁ μ :=
      (integrable_sphere_rpow_div_smul hn hr 2 ((n : ℝ) - 1 + (2 * ϑ + 3)) two_pos).const_mul _
    have hpt₁ : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) (r • e₀) (EuclideanSpace.single k 1) *
          (φ ζ - φ ζ₀)‖ ≤ G₁ ζ := by
      intro ζ
      rw [Real.norm_eq_abs, abs_mul, fderiv_invPoissonKernel_single ϑ hr_ball ζ k, hr_norm,
        hcoord_k]
      have hterm_eq :
          -2 * (1 + 2 * ϑ) * poissonConst n ϑ *
              ((1 - r ^ 2) ^ (2 * ϑ) * 0 * ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2 /
                ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + 2 * ϑ + 2)) -
            ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ *
              ((1 - r ^ 2) ^ (1 + 2 * ϑ) * (0 - (ζ : EuclideanSpace ℝ (Fin n)) k) /
                ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + 2 * ϑ + 2)) =
            ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ *
              ((1 - r ^ 2) ^ (1 + 2 * ϑ) * (ζ : EuclideanSpace ℝ (Fin n)) k) /
              ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + 2 * ϑ + 2) := by ring
      rw [hterm_eq, norm_sub_rev, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (norm_sub_smul_single_pos hn ζ hr) _)]
      simp only [abs_mul]
      rw [abs_of_pos hn2ϑ_pos, abs_of_pos hpc_pos,
        abs_of_pos (by positivity : 0 < (1 - r ^ 2) ^ (1 + 2 * ϑ))]
      have hcoord_le : |(ζ : EuclideanSpace ℝ (Fin n)) k| ≤
          ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ := by
        have he₀_k : e₀ k = 0 := by simp [e₀, EuclideanSpace.single, Ne.symm hk]
        have h1 : (ζ : EuclideanSpace ℝ (Fin n)) k = ((ζ : EuclideanSpace ℝ (Fin n)) - e₀) k := by
          simp [he₀_k]
        rw [h1]
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le ((ζ : EuclideanSpace ℝ (Fin n)) - e₀) k
      have hexp : (n : ℝ) + 2 * ϑ + 2 = (n : ℝ) - 1 + (2 * ϑ + 3) := by ring
      rw [hexp]
      calc ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ *
            ((1 - r ^ 2) ^ (1 + 2 * ϑ) * |(ζ : EuclideanSpace ℝ (Fin n)) k|) /
            ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) *
            |φ ζ - φ ζ₀|
          ≤ ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ *
              ((1 - r ^ 2) ^ (1 + 2 * ϑ) * ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖) /
              ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) *
              ((L : ℝ) * ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖) := by
            gcongr
            exact hlip_ζ₀ ζ
        _ = G₁ ζ := by
            dsimp only [G₁]
            rw [Real.rpow_two]
            ring
    have h1 : (1 - r ^ 2) ^ (1 + 2 * ϑ) ≤ (2 : ℝ) ^ (1 + 2 * ϑ) * (1 - r) ^ (1 + 2 * ϑ) := by
      rw [← Real.mul_rpow zero_le_two h1mr_pos.le]
      exact Real.rpow_le_rpow h1mr2_pos.le h1mr2_le (by linarith)
    have h2 := hC₁ r hr
    rw [show (2 * ϑ + 3 : ℝ) - 2 = 1 + 2 * ϑ by ring] at h2
    calc |fderiv ℝ (invPoissonIntegral ϑ φ) (r • e₀) (EuclideanSpace.single k 1)|
        ≤ ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G₁ ζ ∂μ := by
          rw [hrewrite]
          exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hG₁_int
            (Filter.Eventually.of_forall hpt₁))
      _ = (((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ)) *
            ((1 - r ^ 2) ^ (1 + 2 * ϑ) *
              (∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                ‖(ζ : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ (2 : ℝ) /
                  ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • e₀‖ ^ ((n : ℝ) - 1 + (2 * ϑ + 3)) ∂μ)) := by
          dsimp only [G₁]
          rw [integral_const_mul]
          ring
      _ ≤ (((n : ℝ) + 2 * ϑ) * poissonConst n ϑ * (L : ℝ)) *
            (((2 : ℝ) ^ (1 + 2 * ϑ) * (1 - r) ^ (1 + 2 * ϑ)) * (C₁ / (1 - r) ^ (1 + 2 * ϑ))) := by
          gcongr
      _ = K₁ := by
          dsimp only [K₁]
          field_simp [(Real.rpow_pos_of_pos h1mr_pos _).ne']
      _ ≤ K₁ + K₂ + 1 := by dsimp only [K₂]; linarith [show 0 ≤ K₂ by dsimp only [K₂]; positivity]

/-- **Section 4 Claim**: for `n ≥ 2`, `ϑ > 0`, and any `L`-Lipschitz boundary function
`φ : 𝕊ⁿ⁻¹ → ℝ`, all coordinate partial derivatives `∂_{x_k} 𝒫_ϑ[φ](r • e₁)` are uniformly
bounded across `k : Fin n` and `r ∈ [0, 1)`. -/
theorem exists_norm_partial_invPoissonIntegral_single_le {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ}
    (hϑ : 0 < ϑ) {L : ℝ≥0} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : LipschitzWith L φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin n) (r : ℝ), r ∈ Set.Ico (0 : ℝ) 1 →
      |fderiv ℝ (invPoissonIntegral ϑ φ)
        (r • EuclideanSpace.single ⟨0, by omega⟩ 1) (EuclideanSpace.single k 1)| ≤ C := by
  have hK_univ : IsCompact (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isCompact_univ
  obtain ⟨M₀, hM₀⟩ := hK_univ.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hφ_bdd : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |φ ζ| ≤ M := by
    intro ζ
    have h1 : |φ ζ| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ ζ (Set.mem_univ ζ)
    exact h1.trans (le_max_left _ _)
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_partial_invPoissonIntegral_single_le_uniform hn hϑ L hM
  exact ⟨C, hC_pos, fun k r hr ↦ hC φ hφ hφ_bdd k r hr⟩

/-- **Counterexample / disproof of printed Section 4 Case 2 `I₂, I₃, I₄` bounds**
(`main.tex`, lines 574–579 of `arXiv:2304.07760v1`): at `n = 2`
and `ϑ = 1`, the literally printed integrals `I₂`, `I₃`, and `I₄` (which omit the Lipschitz
factor `‖ζ - e₁‖`, and replace `(1 - r)` by `(1 - r ^ 2)` in `I₄`) diverge at rate `(1 - r)⁻¹`
as `r → 1⁻`, and none of them admits a uniform upper bound on `r ∈ [0, 1)`. -/
theorem printed_section4_I2_I3_I4_unbounded :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single ⟨0, by decide⟩ 1
    let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
    let I₂ : ℝ → ℝ := fun r ↦ (1 - r ^ 2) ^ (2 * (1 : ℝ)) *
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        1 / ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ ((2 : ℝ) + 2 * 1) ∂μ
    let I₃ : ℝ → ℝ := fun r ↦ (1 - r ^ 2) ^ (1 + 2 * (1 : ℝ)) *
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖(ζ : EuclideanSpace ℝ (Fin 2)) - e₀‖ /
          ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ ((2 : ℝ) + 2 * 1 + 2) ∂μ
    let I₄ : ℝ → ℝ := fun r ↦ (1 - r ^ 2) ^ (2 + 2 * (1 : ℝ)) *
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        1 / ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ ((2 : ℝ) + 2 * 1 + 2) ∂μ
    (∀ r ∈ Set.Ico (0 : ℝ) 1, I₂ r = (1 + r ^ 2) / (1 - r ^ 2)) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1, I₄ r = (1 + 4 * r ^ 2 + r ^ 4) / (1 - r ^ 2)) ∧
      (¬ ∃ C : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, I₂ r ≤ C) ∧
      (¬ ∃ C : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, I₃ r ≤ C) ∧
      (¬ ∃ C : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, I₄ r ≤ C) := by
  intro e₀ μ I₂ I₃ I₄
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have h2F1_neg1 : ∀ z : ℝ, ordinaryHypergeometric (-1 : ℝ) (-1) 1 z = 1 + z := by
    intro z
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := Finset.range 2)]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.cast_one, inv_one, ascPochhammer_zero, Polynomial.eval_one,
        mul_one, smul_eq_mul, pow_zero, Nat.factorial_one, ascPochhammer_one, Polynomial.eval_X,
        pow_one]
      ring
    · intro m hm
      rw [Finset.mem_range, not_lt] at hm
      have h0 : (ascPochhammer ℝ m).eval (-((1 : ℕ) : ℝ)) = 0 :=
        ascPochhammer_eval_neg_natCast_of_lt (by omega)
      norm_num at h0
      simp [h0]
  have h2F1_neg2 : ∀ z : ℝ,
      ordinaryHypergeometric (-2 : ℝ) (-2) 1 z = 1 + 4 * z + z ^ 2 := by
    intro z
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := Finset.range 3)]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        ascPochhammer_zero, ascPochhammer_succ_eval, Polynomial.eval_one, smul_eq_mul]
      norm_num
    · intro m hm
      rw [Finset.mem_range, not_lt] at hm
      have h0 : (ascPochhammer ℝ m).eval (-((2 : ℕ) : ℝ)) = 0 :=
        ascPochhammer_eval_neg_natCast_of_lt (by omega)
      norm_num at h0
      simp [h0]
  have hI₂_eq : ∀ r ∈ Set.Ico (0 : ℝ) 1, I₂ r = (1 + r ^ 2) / (1 - r ^ 2) := by
    intro r hr
    have hr_norm : ‖r • e₀‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1, he₀_norm, mul_one]
    have hr_ball : r • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hr_norm]
      exact hr.2
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hr2_abs : |r ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg r)]
      nlinarith [hr.1, hr.2]
    have hcongr :
        (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          1 / ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ ((2 : ℝ) + 2 * 1)) =
        fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ (-2 * (2 : ℝ)) := by
      ext ζ
      rw [one_div, ← Real.rpow_neg (norm_nonneg _)]
      congr 1
      ring
    dsimp only [I₂]
    rw [hcongr, MeasureTheory.integral_uniformSphereMeasure_rpow_norm_sub (by decide : 2 ≤ 2)
        (2 : ℝ) hr_ball,
      hr_norm, show (2 : ℝ) - ((2 : ℕ) : ℝ) / 2 + 1 = 2 by norm_num,
      show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
      Real.ordinaryHypergeometric_euler_transform 2 2 (fun m ↦ by positivity) hr2_abs,
      show (1 : ℝ) - 2 = -1 by norm_num, h2F1_neg1,
      ← mul_assoc, ← Real.rpow_add h1mr2,
      show 2 * (1 : ℝ) + (-1 - 2) = -1 by norm_num, Real.rpow_neg_one, inv_mul_eq_div]
  have hI₄_eq : ∀ r ∈ Set.Ico (0 : ℝ) 1, I₄ r = (1 + 4 * r ^ 2 + r ^ 4) / (1 - r ^ 2) := by
    intro r hr
    have hr_norm : ‖r • e₀‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1, he₀_norm, mul_one]
    have hr_ball : r • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hr_norm]
      exact hr.2
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hr2_abs : |r ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg r)]
      nlinarith [hr.1, hr.2]
    have hcongr :
        (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          1 / ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ ((2 : ℝ) + 2 * 1 + 2)) =
        fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ (-2 * (3 : ℝ)) := by
      ext ζ
      rw [one_div, ← Real.rpow_neg (norm_nonneg _)]
      congr 1
      ring
    dsimp only [I₄]
    rw [hcongr, MeasureTheory.integral_uniformSphereMeasure_rpow_norm_sub (by decide : 2 ≤ 2)
        (3 : ℝ) hr_ball,
      hr_norm, show (3 : ℝ) - ((2 : ℕ) : ℝ) / 2 + 1 = 3 by norm_num,
      show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
      Real.ordinaryHypergeometric_euler_transform 3 3 (fun m ↦ by positivity) hr2_abs,
      show (1 : ℝ) - 3 = -2 by norm_num, h2F1_neg2,
      ← mul_assoc, ← Real.rpow_add h1mr2,
      show 2 + 2 * (1 : ℝ) + (-2 - 3) = -1 by norm_num, Real.rpow_neg_one, inv_mul_eq_div]
    ring
  have hI₂_unbdd : ¬ ∃ C : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, I₂ r ≤ C := by
    rintro ⟨C, hC⟩
    let δ : ℝ := min (1 / 2 : ℝ) (1 / (2 * (max C 0 + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_C : δ ≤ 1 / (2 * (max C 0 + 1)) := min_le_right _ _
    let r : ℝ := 1 - δ
    have hr : r ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
    have h1mr : 1 - r = δ := by dsimp only [r]; ring
    have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1mr2_le : 1 - r ^ 2 ≤ 2 * δ := by
      rw [← h1mr]
      exact one_sub_sq_le_two_mul_one_sub hr
    have hC_ge := (hI₂_eq r hr) ▸ (hC r hr)
    have hlow : (max C 0 + 1) ≤ (1 + r ^ 2) / (1 - r ^ 2) := by
      rw [le_div_iff₀ h1mr2_pos]
      have h1 : (max C 0 + 1) * (1 - r ^ 2) ≤ (max C 0 + 1) * (2 * δ) := by gcongr
      have h2 : (max C 0 + 1) * (2 * δ) ≤ 1 := by
        have h3 := mul_le_mul_of_nonneg_left hδ_le_C (by positivity : 0 ≤ 2 * (max C 0 + 1))
        have h4 : 2 * (max C 0 + 1) * (1 / (2 * (max C 0 + 1))) = 1 := by
          field_simp [show (max C 0 + 1 : ℝ) ≠ 0 by positivity]
        linarith
      nlinarith [sq_nonneg r]
    linarith [le_max_left C 0]
  have hI₄_unbdd : ¬ ∃ C : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, I₄ r ≤ C := by
    rintro ⟨C, hC⟩
    let δ : ℝ := min (1 / 2 : ℝ) (1 / (2 * (max C 0 + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_C : δ ≤ 1 / (2 * (max C 0 + 1)) := min_le_right _ _
    let r : ℝ := 1 - δ
    have hr : r ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
    have h1mr : 1 - r = δ := by dsimp only [r]; ring
    have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1mr2_le : 1 - r ^ 2 ≤ 2 * δ := by
      rw [← h1mr]
      exact one_sub_sq_le_two_mul_one_sub hr
    have hC_ge := (hI₄_eq r hr) ▸ (hC r hr)
    have hlow : (max C 0 + 1) ≤ (1 + 4 * r ^ 2 + r ^ 4) / (1 - r ^ 2) := by
      rw [le_div_iff₀ h1mr2_pos]
      have h1 : (max C 0 + 1) * (1 - r ^ 2) ≤ (max C 0 + 1) * (2 * δ) := by gcongr
      have h2 : (max C 0 + 1) * (2 * δ) ≤ 1 := by
        have h3 := mul_le_mul_of_nonneg_left hδ_le_C (by positivity : 0 ≤ 2 * (max C 0 + 1))
        have h4 : 2 * (max C 0 + 1) * (1 / (2 * (max C 0 + 1))) = 1 := by
          field_simp [show (max C 0 + 1 : ℝ) ≠ 0 by positivity]
        linarith
      nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    linarith [le_max_left C 0]
  have hI₃_unbdd : ¬ ∃ C : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, I₃ r ≤ C := by
    let b : ℝ := 1 / 2
    have hb : 0 < b := by norm_num
    have hbb_pos : 0 < ProbabilityTheory.beta b b := ProbabilityTheory.beta_pos hb hb
    let c₃ : ℝ := 2 / (125 * ProbabilityTheory.beta b b)
    have hc₃_pos : 0 < c₃ := by dsimp only [c₃]; positivity
    have hI₃_low : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, c₃ / (1 - r) ≤ I₃ r := by
      intro r hr
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have hr1 : r < 1 := hr.2
      let δ : ℝ := 1 - r
      have hδ_pos : 0 < δ := sub_pos.mpr hr1
      have hδ_lt : δ < 1 / 2 := by dsimp only [δ]; linarith [hr.1]
      have hδ_sq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      have hδ_sq_lt : δ ^ 2 < 1 := by nlinarith
      have hrewrite :
          (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            ‖(ζ : EuclideanSpace ℝ (Fin 2)) - e₀‖ /
              ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ ((2 : ℝ) + 2 * 1 + 2)) =
          fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            Real.sqrt (2 * (1 - ⟪e₀, (ζ : EuclideanSpace ℝ (Fin 2))⟫)) /
              (1 + r ^ 2 - 2 * r * ⟪e₀, (ζ : EuclideanSpace ℝ (Fin 2))⟫) ^ (3 : ℕ) := by
        ext ζ
        have hζ : ‖(ζ : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
        have hnorm_diff :
            ‖(ζ : EuclideanSpace ℝ (Fin 2)) - e₀‖ =
              Real.sqrt (2 * (1 - ⟪e₀, (ζ : EuclideanSpace ℝ (Fin 2))⟫)) := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hζ, he₀_norm,
            real_inner_comm (ζ : EuclideanSpace ℝ (Fin 2)) e₀]
          congr 1
          ring
        have hsq : ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
            1 + r ^ 2 - 2 * r * ⟪e₀, (ζ : EuclideanSpace ℝ (Fin 2))⟫ := by
          rw [norm_sub_sq_real, norm_smul, he₀_norm, hζ, Real.norm_eq_abs, abs_of_nonneg hr0,
            inner_smul_left]
          simp only [conj_trivial]
          ring
        have hpow : ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ ((2 : ℝ) + 2 * 1 + 2) =
            (1 + r ^ 2 - 2 * r * ⟪e₀, (ζ : EuclideanSpace ℝ (Fin 2))⟫) ^ (3 : ℕ) := by
          rw [show (2 : ℝ) + 2 * 1 + 2 = ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_mul (norm_nonneg _), Real.rpow_natCast, Real.rpow_natCast, hsq]
        rw [hnorm_diff, hpow]
      let g : ℝ → ℝ := fun s ↦ Real.sqrt (2 * (1 - s)) / (1 + r ^ 2 - 2 * r * s) ^ (3 : ℕ)
      have hmeas_g : Measurable g := by dsimp only [g]; fun_prop
      have hmap1 : ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            g ⟪e₀, (ζ : EuclideanSpace ℝ (Fin 2))⟫ ∂μ =
          ∫ s : ℝ, g s ∂(μ.map (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            ⟪e₀, (ζ : EuclideanSpace ℝ (Fin 2))⟫)) :=
        (integral_map (by fun_prop) hmeas_g.aestronglyMeasurable).symm
      let F : ℝ → ℝ := fun u ↦
        2 * (1 - u) ^ (b - 1) / (δ ^ 2 + 4 * r * u) ^ (3 : ℕ)
      have hcongr : ∫ u in Ioo (0 : ℝ) 1,
          (u ^ (b - 1) * (1 - u) ^ (b - 1)) • g (-1 + 2 * (1 - u)) =
          ∫ u in Ioo (0 : ℝ) 1, F u := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        dsimp only [g, F, δ]
        have h1 : 2 * (1 - (-1 + 2 * (1 - u))) = 4 * u := by ring
        have h2 : 1 + r ^ 2 - 2 * r * (-1 + 2 * (1 - u)) = (1 - r) ^ 2 + 4 * r * u := by ring
        have hsqrt : Real.sqrt (4 * u) = 2 * u ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two, Real.sqrt_eq_rpow]
        have hup : u ^ (b - 1) * u ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hu.1]
          have hexp : b - 1 + (1 / 2 : ℝ) = 0 := by dsimp only [b]; norm_num
          rw [hexp, Real.rpow_zero]
        rw [h1, h2, hsqrt, smul_eq_mul]
        calc (u ^ (b - 1) * (1 - u) ^ (b - 1)) *
              (2 * u ^ (1 / 2 : ℝ) / ((1 - r) ^ 2 + 4 * r * u) ^ 3)
            = 2 * (u ^ (b - 1) * u ^ (1 / 2 : ℝ)) * (1 - u) ^ (b - 1) /
                ((1 - r) ^ 2 + 4 * r * u) ^ 3 := by ring
          _ = 2 * (1 - u) ^ (b - 1) / ((1 - r) ^ 2 + 4 * r * u) ^ 3 := by rw [hup, mul_one]
      have hF_int : IntegrableOn F (Ioo (0 : ℝ) 1) := by
        have hbase := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
          ⟨one_pos, hb⟩).const_mul (2 / δ ^ 6)
        refine hbase.mono' (Measurable.aestronglyMeasurable (by dsimp only [F]; fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hu0 : 0 ≤ u := hu.1.le
        have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
        have hden_ge : δ ^ 2 ≤ δ ^ 2 + 4 * r * u := by
          have : 0 ≤ 4 * r * u := by positivity
          linarith
        have hden_pos : 0 < δ ^ 2 + 4 * r * u := lt_of_lt_of_le hδ_sq_pos hden_ge
        have hden_pow : δ ^ 6 ≤ (δ ^ 2 + 4 * r * u) ^ 3 := by
          calc δ ^ 6 = (δ ^ 2) ^ 3 := by ring
            _ ≤ (δ ^ 2 + 4 * r * u) ^ 3 := by gcongr
        have hF_nn : 0 ≤ F u := by dsimp only [F]; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
        dsimp only [F]
        calc 2 * (1 - u) ^ (b - 1) / (δ ^ 2 + 4 * r * u) ^ 3
            ≤ 2 * (1 - u) ^ (b - 1) / δ ^ 6 := by gcongr
          _ = 2 / δ ^ 6 * (u ^ ((1 : ℝ) - 1) * (1 - u) ^ (b - 1)) := by
              rw [sub_self, Real.rpow_zero, one_mul]; ring
      have hsub : Ioo (0 : ℝ) (δ ^ 2) ⊆ Ioo (0 : ℝ) 1 := fun u hu ↦
        ⟨hu.1, hu.2.trans hδ_sq_lt⟩
      have hmono_set : ∫ u in Ioo (0 : ℝ) (δ ^ 2), F u ≤ ∫ u in Ioo (0 : ℝ) 1, F u :=
        setIntegral_mono_set hF_int
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            have hu0 : 0 ≤ u := hu.1.le
            have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
            have hden_pos : 0 < δ ^ 2 + 4 * r * u := by positivity
            dsimp only [F]
            positivity)
          (Eventually.of_forall hsub)
      have hlower_int : 2 / (125 * δ ^ 4) ≤ ∫ u in Ioo (0 : ℝ) (δ ^ 2), F u := by
        have hc_eq : 2 / (125 * δ ^ 4) =
            ∫ _ in Ioo (0 : ℝ) (δ ^ 2), (2 / (125 * δ ^ 6)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hδ_sq_pos.le]
          field_simp [hδ_pos.ne']
        rw [hc_eq]
        refine setIntegral_mono_on (integrableOn_const (hs := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_lt_top.ne)) (hF_int.mono_set hsub) measurableSet_Ioo fun u hu ↦ ?_
        have hu0 : 0 ≤ u := hu.1.le
        have hu1 : u < 1 := hu.2.trans hδ_sq_lt
        have h1mu_pos : 0 < 1 - u := sub_pos.mpr hu1
        have h1mu_ge : 1 ≤ (1 - u) ^ (b - 1) := by
          have hsqrt_le : (1 - u) ^ (1 / 2 : ℝ) ≤ 1 :=
            Real.rpow_le_one h1mu_pos.le (by linarith [hu.1]) (by norm_num)
          rw [show b - 1 = -(1 / 2 : ℝ) by dsimp only [b]; norm_num, Real.rpow_neg h1mu_pos.le]
          simpa only [inv_one] using inv_anti₀ (Real.rpow_pos_of_pos h1mu_pos _) hsqrt_le
        have hden_pos : 0 < δ ^ 2 + 4 * r * u := by positivity
        have hden_le : δ ^ 2 + 4 * r * u ≤ 5 * δ ^ 2 := by nlinarith [hr0, hr1, hu.1, hu.2]
        have hden_pow_le : (δ ^ 2 + 4 * r * u) ^ 3 ≤ 125 * δ ^ 6 := by
          calc (δ ^ 2 + 4 * r * u) ^ 3 ≤ (5 * δ ^ 2) ^ 3 := by gcongr
            _ = 125 * δ ^ 6 := by ring
        dsimp only [F]
        calc 2 / (125 * δ ^ 6) = 2 * 1 / (125 * δ ^ 6) := by ring
          _ ≤ 2 * (1 - u) ^ (b - 1) / (δ ^ 2 + 4 * r * u) ^ 3 := by gcongr
      have hint_ge : 2 / (125 * ProbabilityTheory.beta b b * δ ^ 4) ≤
          ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖(ζ : EuclideanSpace ℝ (Fin 2)) - e₀‖ /
              ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ ((2 : ℝ) + 2 * 1 + 2) ∂μ := by
        rw [hrewrite]
        change 2 / (125 * ProbabilityTheory.beta b b * δ ^ 4) ≤
          ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            g ⟪e₀, (ζ : EuclideanSpace ℝ (Fin 2))⟫ ∂μ
        have hb2 : (((2 : ℕ) : ℝ) - 1) / 2 = b := by dsimp only [b]; norm_num
        rw [hmap1, TauCeti.Probability.map_inner_uniformSphereMeasure (by simp) e₀, he₀_norm]
        simp only [finrank_euclideanSpace_fin, one_mul]
        rw [hb2, integral_map (by fun_prop) hmeas_g.aestronglyMeasurable,
          ← TauCeti.Probability.betaMeasure_map_one_sub b b,
          integral_map (by fun_prop)
            (Measurable.aestronglyMeasurable (by dsimp only [g]; fun_prop)),
          TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hb hb, smul_eq_mul,
          hcongr]
        calc 2 / (125 * ProbabilityTheory.beta b b * δ ^ 4)
            = (1 / ProbabilityTheory.beta b b) * (2 / (125 * δ ^ 4)) := by ring
          _ ≤ (1 / ProbabilityTheory.beta b b) * ∫ u in Ioo (0 : ℝ) 1, F u := by
              gcongr
              exact hlower_int.trans hmono_set
      have h1mr2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith [hr0, hr1]
      have hpref_nn : 0 ≤ (1 - r ^ 2) ^ (1 + 2 * (1 : ℝ)) := Real.rpow_nonneg h1mr2_nn _
      have hpref_ge : δ ^ 3 ≤ (1 - r ^ 2) ^ (1 + 2 * (1 : ℝ)) := by
        rw [show (1 + 2 * (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h1mr2_ge : δ ≤ 1 - r ^ 2 := by dsimp only [δ]; nlinarith [hr0, hr1]
        gcongr
      dsimp only [I₃]
      calc c₃ / (1 - r)
          = δ ^ 3 * (2 / (125 * ProbabilityTheory.beta b b * δ ^ 4)) := by
              dsimp only [c₃, δ]; field_simp [hδ_pos.ne']
        _ ≤ (1 - r ^ 2) ^ (1 + 2 * (1 : ℝ)) *
              ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
                ‖(ζ : EuclideanSpace ℝ (Fin 2)) - e₀‖ /
                  ‖r • e₀ - (ζ : EuclideanSpace ℝ (Fin 2))‖ ^ ((2 : ℝ) + 2 * 1 + 2) ∂μ := by
              gcongr
    rintro ⟨C, hC⟩
    let δ : ℝ := min (1 / 4 : ℝ) (c₃ / (2 * (max C 0 + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le_C : δ ≤ c₃ / (2 * (max C 0 + 1)) := min_le_right _ _
    let r : ℝ := 1 - δ
    have hr_ioo : r ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
      ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
    have hr_ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hr_ioo.1], hr_ioo.2⟩
    have hlow := hI₃_low r hr_ioo
    have h1mr : 1 - r = δ := by dsimp only [r]; ring
    rw [h1mr] at hlow
    have hbig : 2 * (max C 0 + 1) ≤ c₃ / δ := by
      rw [le_div_iff₀ hδ_pos]
      have h1 := mul_le_mul_of_nonneg_left hδ_le_C (by positivity : 0 ≤ 2 * (max C 0 + 1))
      have h2 : 2 * (max C 0 + 1) * (c₃ / (2 * (max C 0 + 1))) = c₃ := by
        field_simp [show (max C 0 + 1 : ℝ) ≠ 0 by positivity]
      linarith
    linarith [hC r hr_ico, le_max_left C 0, le_max_right C 0]
  exact ⟨hI₂_eq, hI₄_eq, hI₂_unbdd, hI₃_unbdd, hI₄_unbdd⟩

/-- Uniform interior gradient bound: for `n ≥ 2`, `ϑ > 0`, and any `L`-Lipschitz boundary
function `φ : 𝕊ⁿ⁻¹ → ℝ`, the operator norm `‖fderiv ℝ (invPoissonIntegral ϑ φ) x‖` is uniformly
bounded across `x ∈ Metric.ball 0 1`. -/
theorem exists_norm_fderiv_invPoissonIntegral_le {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ} (hϑ : 0 < ϑ)
    {L : ℝ≥0} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : LipschitzWith L φ) :
    ∃ K : ℝ≥0, ∀ x ∈ Metric.ball 0 1, ‖fderiv ℝ (invPoissonIntegral ϑ φ) x‖ ≤ K := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have hK_univ : IsCompact (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isCompact_univ
  obtain ⟨M₀, hM₀⟩ := hK_univ.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hφ_bdd : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |φ ζ| ≤ M := by
    intro ζ
    have h1 : |φ ζ| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ ζ (Set.mem_univ ζ)
    exact h1.trans (le_max_left _ _)
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_partial_invPoissonIntegral_single_le_uniform hn hϑ L hM
  refine ⟨⟨(n : ℝ) * C, by positivity⟩, fun x hx ↦ ?_⟩
  obtain ⟨T, hTx⟩ := exists_linearIsometryEquiv_symm_apply_eq_smul_single hn x
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    φ ∘ Subtype.map T (fun y hy ↦ by simpa using hy)
  have hψ_lip : LipschitzWith L ψ := by
    refine LipschitzWith.of_dist_le_mul fun ζ η ↦ ?_
    calc dist (ψ ζ) (ψ η)
        ≤ (L : ℝ) * dist (Subtype.map T (fun y hy ↦ by simpa using hy) ζ)
            (Subtype.map T (fun y hy ↦ by simpa using hy) η) := hφ.dist_le_mul _ _
      _ = (L : ℝ) * dist ζ η := by simp [Subtype.dist_eq, T.dist_map]
  have hψ_bdd : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |ψ ζ| ≤ M :=
    fun ζ ↦ hφ_bdd _
  have hx_norm_mem : ‖x‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg x, by simpa using hx⟩
  rw [norm_fderiv_invPoissonIntegral_comp_linearIsometryEquiv ϑ φ T x, hTx]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg n) hC_pos.le)
    fun v ↦ ?_
  rw [fderiv_apply_eq_sum]
  calc |∑ k : Fin n, v k *
        fderiv ℝ (invPoissonIntegral ϑ ψ) (‖x‖ • e₀) (EuclideanSpace.single k 1)|
      ≤ ∑ k : Fin n,
          |v k * fderiv ℝ (invPoissonIntegral ϑ ψ) (‖x‖ • e₀) (EuclideanSpace.single k 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, ‖v‖ * C := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul]
        have hvk : |v k| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k
        exact mul_le_mul hvk (hC ψ hψ_lip hψ_bdd k ‖x‖ hx_norm_mem) (abs_nonneg _)
          (norm_nonneg v)
    _ = ((n : ℝ) * C) * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### 3. Main Dichotomy, Hyperbolic Specialization, and Non-Vacuity Witnesses -/

/-- **Positive regime on the closed unit ball**: for `n ≥ 2` and `ϑ > 0`, every classical
`Δ_ϑ`-Dirichlet solution `u` with Lipschitz boundary data `φ` is Lipschitz on
`Metric.closedBall 0 1`. -/
theorem lipschitzOn_of_isInvHarmonicDirichletSol_of_pos {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ}
    (hϑ : 0 < ϑ) {L : ℝ≥0} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : LipschitzWith L φ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsInvHarmonicDirichletSol ϑ φ u) :
    ∃ K : ℝ≥0, LipschitzOnWith K u (Metric.closedBall 0 1) := by
  have hϑ_gt : -(1 / 2 : ℝ) < ϑ := by linarith
  obtain ⟨K, hK⟩ := exists_norm_fderiv_invPoissonIntegral_le hn hϑ hφ
  have hdiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      DifferentiableAt ℝ (invPoissonIntegral ϑ φ) x := by
    intro x hx
    exact ((contDiffOn_invPoissonIntegral ϑ hφ.continuous).differentiableOn two_ne_zero
      x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have hlip_ball : LipschitzOnWith K (invPoissonIntegral ϑ φ) (Metric.ball 0 1) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).lipschitzOnWith_of_nnNorm_fderiv_le hdiff
      fun x hx ↦ by exact_mod_cast hK x hx
  have hlip_ext_ball : LipschitzOnWith K (invPoissonExtension ϑ φ) (Metric.ball 0 1) := by
    intro x hx y hy
    rw [invPoissonExtension_eq_of_mem_ball ϑ φ hx, invPoissonExtension_eq_of_mem_ball ϑ φ hy]
    exact hlip_ball hx hy
  have hext_sol := isInvHarmonicDirichletSol_invPoissonExtension hn hϑ_gt hφ.continuous
  have hcont_cb :
      ContinuousOn (invPoissonExtension ϑ φ)
        (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    simpa [closure_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero] using hext_sol.continuousOn
  have hlip_ext_cb : LipschitzOnWith K (invPoissonExtension ϑ φ) (Metric.closedBall 0 1) := by
    simpa [closure_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero] using
      hlip_ext_ball.closure hcont_cb
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  rw [eq_invPoissonExtension_of_isInvHarmonicDirichletSol hn hϑ_gt hφ.continuous hu hx,
    eq_invPoissonExtension_of_isInvHarmonicDirichletSol hn hϑ_gt hφ.continuous hu hy]
  exact hlip_ext_cb hx hy

/-- Positive-regime Lipschitz regularity restricted to the open unit ball `Metric.ball 0 1`. -/
theorem lipschitzOn_ball_of_isInvHarmonicDirichletSol_of_pos {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ}
    (hϑ : 0 < ϑ) {L : ℝ≥0} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : LipschitzWith L φ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsInvHarmonicDirichletSol ϑ φ u) :
    ∃ K : ℝ≥0, LipschitzOnWith K u (Metric.ball 0 1) := by
  obtain ⟨K, hK⟩ := lipschitzOn_of_isInvHarmonicDirichletSol_of_pos hn hϑ hφ hu
  exact ⟨K, hK.mono Metric.ball_subset_closedBall⟩

/-- **Sharp Lipschitz dichotomy for `Δ_ϑ`**: for `n ≥ 2` and `ϑ > -1 / 2`, Lipschitz continuity of
boundary data on `𝕊ⁿ⁻¹` always implies Lipschitz continuity of the classical `Δ_ϑ`-Dirichlet
solution on `𝔹̄ⁿ` if and only if `ϑ > 0`. -/
theorem lipschitz_dirichlet_iff_pos {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ} (hϑ : -(1 / 2 : ℝ) < ϑ) :
    (∀ (L : ℝ≥0) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
      (u : EuclideanSpace ℝ (Fin n) → ℝ),
      LipschitzWith L φ → IsInvHarmonicDirichletSol ϑ φ u →
      ∃ K : ℝ≥0, LipschitzOnWith K u (Metric.closedBall 0 1)) ↔ 0 < ϑ := by
  constructor
  · intro hall
    by_contra! hle
    obtain ⟨L, φ, u, hφ, hu, hnot⟩ :=
      exists_lipschitz_not_lipschitz_closedBall_sol_of_le_zero hn hϑ hle
    obtain ⟨K, hK⟩ := hall L φ u hφ hu
    exact hnot ⟨K, hK⟩
  · intro hpos L φ u hφ hu
    exact lipschitzOn_of_isInvHarmonicDirichletSol_of_pos hn hpos hφ hu

/-- **Hyperbolic specialization (`ϑ = n / 2 - 1`)**: since `Δ_{n/2 - 1} = (1 / 4) Δ_h`, the
hyperbolic Dirichlet problem preserves Lipschitz continuity for all Lipschitz boundary data on
`𝕊ⁿ⁻¹` if and only if `n ≥ 3`. -/
theorem hyperbolic_lipschitz_dirichlet_iff {n : ℕ} (hn : 2 ≤ n) :
    (∀ (L : ℝ≥0) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
      (u : EuclideanSpace ℝ (Fin n) → ℝ),
      LipschitzWith L φ →
      (ContinuousOn u (Metric.closedBall 0 1) ∧ ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
        (∀ x ∈ Metric.ball 0 1, hypLaplacian u x = 0) ∧
        (∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = φ ζ)) →
      ∃ K : ℝ≥0, LipschitzOnWith K u (Metric.closedBall 0 1)) ↔ 3 ≤ n := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hϑ_gt : -(1 / 2 : ℝ) < (n : ℝ) / 2 - 1 := by linarith
  have hiff_dim : 0 < (n : ℝ) / 2 - 1 ↔ 3 ≤ n := by
    constructor
    · intro hpos
      have hn_gt : (2 : ℝ) < (n : ℝ) := by linarith
      have hn_nat : 2 < n := by exact_mod_cast hn_gt
      omega
    · intro hn3
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
  rw [← hiff_dim, ← lipschitz_dirichlet_iff_pos hn hϑ_gt]
  refine forall₃_congr fun L φ u ↦ imp_congr_right fun _ ↦ imp_congr_left ?_
  simp only [isInvHarmonicDirichletSol_iff, invLaplacian_half_sub_one_eq_zero_iff]

/-- Intended-domain non-vacuity witness at `n = 3`, `ϑ = 1`, and `φ(ζ) = ζ 0`: `φ` is
`1`-Lipschitz on `𝕊²`, `invPoissonExtension 1 φ` solves the `Δ₁`-Dirichlet problem on `𝔹³`, and
`invPoissonExtension 1 φ` is Lipschitz on `Metric.closedBall 0 1`. -/
theorem nonvacuity_witness_fin_three_one :
    let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun ζ ↦ (ζ : EuclideanSpace ℝ (Fin 3)) 0
    LipschitzWith 1 φ ∧
      IsInvHarmonicDirichletSol 1 φ (invPoissonExtension 1 φ) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (invPoissonExtension 1 φ) (Metric.closedBall 0 1) := by
  intro φ
  have hφ : LipschitzWith 1 φ := by
    refine LipschitzWith.of_dist_le_mul fun ζ η ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    simpa [φ, Real.norm_eq_abs] using
      PiLp.norm_apply_le ((ζ : EuclideanSpace ℝ (Fin 3)) - (η : EuclideanSpace ℝ (Fin 3))) 0
  have hsol : IsInvHarmonicDirichletSol 1 φ (invPoissonExtension 1 φ) :=
    isInvHarmonicDirichletSol_invPoissonExtension (by decide : 2 ≤ 3)
      (by norm_num : -(1 / 2 : ℝ) < 1) hφ.continuous
  exact ⟨hφ, hsol,
    lipschitzOn_of_isInvHarmonicDirichletSol_of_pos (by decide : 2 ≤ 3)
      (by norm_num : (0 : ℝ) < 1) hφ hsol⟩

/-- Intended-domain non-vacuity witness for the counterexample regime at `n = 2`, `ϑ = 0`:
`counterexampleBoundaryZero` is `1`-Lipschitz on `𝕊¹` and its Euclidean Poisson extension solves
the `Δ₀`-Dirichlet problem on `𝔹²` while failing to be Lipschitz on `Metric.ball 0 1`. -/
theorem nonvacuity_witness_fin_two_zero :
    let hn : 2 ≤ 2 := le_rfl
    LipschitzWith 1 (counterexampleBoundaryZero hn) ∧
      IsInvHarmonicDirichletSol 0 (counterexampleBoundaryZero hn)
        (invPoissonExtension 0 (counterexampleBoundaryZero hn)) ∧
      ¬ ∃ K : ℝ≥0,
        LipschitzOnWith K (invPoissonExtension 0 (counterexampleBoundaryZero hn))
          (Metric.ball 0 1) := by
  intro hn
  have hφ := lipschitzWith_counterexampleBoundaryZero hn
  exact ⟨hφ,
    isInvHarmonicDirichletSol_invPoissonExtension hn (by norm_num : -(1 / 2 : ℝ) < 0)
      hφ.continuous,
    not_lipschitzOn_invPoissonExtension_zero hn⟩

end Papers.arxiv_2304_07760
