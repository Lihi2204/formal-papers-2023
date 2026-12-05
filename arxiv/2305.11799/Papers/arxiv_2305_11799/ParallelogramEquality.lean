module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v1), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11799.ParallelogramTrial

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Eigenfunction Characterization Helpers for Theorem 3.1 Equality Cases

Formalizes the variational and integration-by-parts elimination steps used in the equality
analysis of Theorem 3.1 of Corentin Léna and Jonathan Rohleder,
*"Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant width"*
(`arXiv:2305.11799v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.isRectangle_of_cosTrial_mem_weightedGenEigenspace`: equality
  of cosinoidal trial Rayleigh quotient with `μ₂` or `μ₃` forces `P.IsRectangle`.
* `Papers.arxiv_2305_11799.not_mem_weightedGenEigenspace_affineTrial`: non-vanishing boundary
  pairing excludes affine minimizers from `weightedGenEigenspace`.
* `Papers.arxiv_2305_11799.exists_unit_ortho_cosTrial_pair`,
  `Papers.arxiv_2305_11799.uPlus_mem_weightedGenEigenspace_of_mu3_eq`: orthogonal cosinoidal
  eigenvector pair construction and eigenfunction extraction in the `μ₃ = λ₊` equality case.

## Source correspondence

Corresponds to the equality proof of Theorem 3.1 (`main.tex:556-594`) in
`main.tex` (`arXiv:2305.11799v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE NeumannSpectrum
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

/-! ### Eigenfunction Characterization Helpers for Theorem 3.1 Equality Cases -/

section EqualityHelpers

private instance instIsFiniteMeasureUnitSquare :
    IsFiniteMeasure (volume.restrict (unitSquareOpen : Set E2)) := by
  rw [isFiniteMeasure_restrict, volume_unitSquareOpen_eq_one]; exact ENNReal.one_ne_top

private theorem intervalIntegral_add_of_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in (0 : ℝ)..1, (f x + g x) = (∫ x in (0 : ℝ)..1, f x) + ∫ x in (0 : ℝ)..1, g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

private theorem intervalIntegral_sub_of_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in (0 : ℝ)..1, (f x - g x) = (∫ x in (0 : ℝ)..1, f x) - ∫ x in (0 : ℝ)..1, g x :=
  intervalIntegral.integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

private def sinProdTrial (a b : ℝ) : W1p volume unitSquareOpen 2 :=
  mkUnitSquareW1p (fun y ↦ Real.sin (a * y 0) * Real.sin (b * y 1))
    (fun y ↦ !₂[a * Real.cos (a * y 0) * Real.sin (b * y 1),
      b * Real.sin (a * y 0) * Real.cos (b * y 1)])
    (by fun_prop) (by fun_prop)
    (fun y _ ↦ hasFDerivAt_unitSquare_of_partials (fun z ↦ by
      have hd : HasFDerivAt (fun w : E2 ↦ Real.sin (a * w 0) * Real.sin (b * w 1))
          ((a * Real.cos (a * z 0) * Real.sin (b * z 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (b * Real.sin (a * z 0) * Real.cos (b * z 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
        ((hasFDerivAt_sin_coord0 a z).mul (hasFDerivAt_sin_coord1 b z)).congr_fderiv
          (by ext v; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]; ring)
      exact hd) y)

private theorem value_sinProdTrial_ae (a b : ℝ) :
    W1p.value (sinProdTrial a b) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ Real.sin (a * y 0) * Real.sin (b * y 1) :=
  value_mkUnitSquareW1p_ae

private theorem gradient_sinProdTrial_ae (a b : ℝ) :
    W1p.gradient (sinProdTrial a b) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ !₂[a * Real.cos (a * y 0) * Real.sin (b * y 1),
        b * Real.sin (a * y 0) * Real.cos (b * y 1)] :=
  gradient_mkUnitSquareW1p_ae

private def affineBumpTest (α β : ℝ) : W1p volume unitSquareOpen 2 :=
  mkUnitSquareW1p
    (fun y ↦ (α * (y 0 - 1 / 2) + β * (y 1 - 1 / 2)) *
      Real.sin (Real.pi * y 0) * Real.sin (Real.pi * y 1))
    (fun y ↦ !₂[(α * Real.sin (Real.pi * y 0) +
        (α * (y 0 - 1 / 2) + β * (y 1 - 1 / 2)) * Real.pi * Real.cos (Real.pi * y 0)) *
        Real.sin (Real.pi * y 1),
      Real.sin (Real.pi * y 0) * (β * Real.sin (Real.pi * y 1) +
        (α * (y 0 - 1 / 2) + β * (y 1 - 1 / 2)) * Real.pi * Real.cos (Real.pi * y 1))])
    (by fun_prop) (by fun_prop)
    (fun y _ ↦ hasFDerivAt_unitSquare_of_partials (fun z ↦ by
      have hlin := ((hasFDerivAt_coord0 z).sub_const (1 / 2 : ℝ)).const_mul α |>.add
        (((hasFDerivAt_coord1 z).sub_const (1 / 2 : ℝ)).const_mul β)
      have hd : HasFDerivAt (fun w : E2 ↦ (α * (w 0 - 1 / 2) + β * (w 1 - 1 / 2)) *
          Real.sin (Real.pi * w 0) * Real.sin (Real.pi * w 1))
          (((α * Real.sin (Real.pi * z 0) +
              (α * (z 0 - 1 / 2) + β * (z 1 - 1 / 2)) * Real.pi * Real.cos (Real.pi * z 0)) *
              Real.sin (Real.pi * z 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (Real.sin (Real.pi * z 0) * (β * Real.sin (Real.pi * z 1) +
              (α * (z 0 - 1 / 2) + β * (z 1 - 1 / 2)) * Real.pi * Real.cos (Real.pi * z 1))) •
              EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
        ((hlin.mul (hasFDerivAt_sin_coord0 Real.pi z)).mul
          (hasFDerivAt_sin_coord1 Real.pi z)).congr_fderiv
          (by ext v; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
            Pi.add_apply, Pi.mul_apply]; ring)
      exact hd) y)

private theorem value_affineBumpTest_ae (α β : ℝ) :
    W1p.value (affineBumpTest α β) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ (α * (y 0 - 1 / 2) + β * (y 1 - 1 / 2)) *
        Real.sin (Real.pi * y 0) * Real.sin (Real.pi * y 1) :=
  value_mkUnitSquareW1p_ae

private theorem gradient_affineBumpTest_ae (α β : ℝ) :
    W1p.gradient (affineBumpTest α β) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ !₂[(α * Real.sin (Real.pi * y 0) +
          (α * (y 0 - 1 / 2) + β * (y 1 - 1 / 2)) * Real.pi * Real.cos (Real.pi * y 0)) *
          Real.sin (Real.pi * y 1),
        Real.sin (Real.pi * y 0) * (β * Real.sin (Real.pi * y 1) +
          (α * (y 0 - 1 / 2) + β * (y 1 - 1 / 2)) * Real.pi * Real.cos (Real.pi * y 1))] :=
  gradient_mkUnitSquareW1p_ae

/-- Nonzero affine linear functions `α (s - 1/2) + β (t - 1/2)` cannot belong to the weighted
generalized eigenspace on `Q = (0, 1)²` for any eigenvalue `μ > 0`. -/
theorem not_mem_weightedGenEigenspace_affineTrial (P : Parallelogram)
    {α β μ : ℝ} (hμ : 0 < μ) (hne : α ≠ 0 ∨ β ≠ 0) :
    affineTrial α β ∉ weightedGenEigenspace unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (paraPullbackPosWeight P) μ := by
  intro hmem
  rw [mem_weightedGenEigenspace_iff] at hmem
  have heq := hmem (affineBumpTest α β)
  let c₀ : ℝ := paraPullbackMat P 0 0 * α + paraPullbackMat P 0 1 * β
  let c₁ : ℝ := paraPullbackMat P 1 0 * α + paraPullbackMat P 1 1 * β
  let g₀ : ℝ → ℝ → ℝ := fun s t ↦ (α * Real.sin (Real.pi * s) +
    (α * (s - 1 / 2) + β * (t - 1 / 2)) * Real.pi * Real.cos (Real.pi * s)) * Real.sin (Real.pi * t)
  let g₁ : ℝ → ℝ → ℝ := fun s t ↦ Real.sin (Real.pi * s) * (β * Real.sin (Real.pi * t) +
    (α * (s - 1 / 2) + β * (t - 1 / 2)) * Real.pi * Real.cos (Real.pi * t))
  have hlhs : weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (affineTrial α β)
      (affineBumpTest α β) = 0 := by
    rw [weightedDirichletBilin_apply]
    have hae : (fun y : E2 ↦ ⟪WithLp.toLp 2 (pullbackMatrix (paraToSquare P) (squareToPara P) y *ᵥ
        (W1p.gradient (affineTrial α β) y).ofLp), W1p.gradient (affineBumpTest α β) y⟫_ℝ) =ᵐ[
          volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ c₀ * g₀ (y 0) (y 1) + c₁ * g₁ (y 0) (y 1) := by
      filter_upwards [gradient_affineTrial_ae α β, gradient_affineBumpTest_ae α β] with y hg₁ hg₂
      rw [pullbackMatrix_paraToSquare, hg₁, hg₂]
      simp only [c₀, c₁, g₀, g₁, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial, Matrix.mulVec, dotProduct,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [integral_congr_ae hae, integral_unitSquareOpen
      (g := fun s t ↦ c₀ * g₀ s t + c₁ * g₁ s t) (by fun_prop)]
    have hs_zero (t : ℝ) : ∫ s in (0 : ℝ)..1, g₀ s t = 0 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ (α * (x - 1 / 2) + β * (t - 1 / 2)) *
            Real.sin (Real.pi * x) * Real.sin (Real.pi * t)) (g₀ s t) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ α * (x - 1 / 2) + β * (t - 1 / 2)) α s :=
          ((((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).const_mul α).add_const
            (β * (t - 1 / 2))).congr_deriv (by ring)
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x))
            (Real.pi * Real.cos (Real.pi * s)) s :=
          ((Real.hasDerivAt_sin (Real.pi * s)).comp s
            ((hasDerivAt_id s).const_mul Real.pi)).congr_deriv (by ring)
        exact ((h1.mul h2).mul_const (Real.sin (Real.pi * t))).congr_deriv
          (by dsimp only [g₀]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ ↦ g₀ s t).intervalIntegrable 0 1)]
      simp [Real.sin_pi]
    have ht_zero (s : ℝ) : ∫ t in (0 : ℝ)..1, g₁ s t = 0 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ (α * (s - 1 / 2) + β * (x - 1 / 2)) *
            Real.sin (Real.pi * s) * Real.sin (Real.pi * x)) (g₁ s t) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ α * (s - 1 / 2) + β * (x - 1 / 2)) β t :=
          ((((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul β).const_add
            (α * (s - 1 / 2))).congr_deriv (by ring)
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x))
            (Real.pi * Real.cos (Real.pi * t)) t :=
          ((Real.hasDerivAt_sin (Real.pi * t)).comp t
            ((hasDerivAt_id t).const_mul Real.pi)).congr_deriv (by ring)
        exact ((h1.mul_const (Real.sin (Real.pi * s))).mul h2).congr_deriv
          (by dsimp only [g₁]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ g₁ s t).intervalIntegrable 0 1)]
      simp [Real.sin_pi]
    have hg₀_t (s : ℝ) : ∫ t in (0 : ℝ)..1, g₀ s t = g₀ s (1 / 2) * (2 / Real.pi) := by
      have hrew : (fun t : ℝ ↦ g₀ s t) = fun t ↦
          (α * Real.sin (Real.pi * s) + α * (s - 1 / 2) * Real.pi * Real.cos (Real.pi * s)) *
            Real.sin (Real.pi * t) +
          (β * Real.pi * Real.cos (Real.pi * s)) * ((t - 1 / 2) * Real.sin (Real.pi * t)) := by
        ext t; dsimp only [g₀]; ring
      rw [hrew, intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_sin_pi, integral_sub_half_mul_sin_pi]
      dsimp only [g₀]
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
    have h_in (s : ℝ) :
        ∫ t in (0 : ℝ)..1, (c₀ * g₀ s t + c₁ * g₁ s t) =
          c₀ * (g₀ s (1 / 2) * (2 / Real.pi)) := by
      rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ht_zero, hg₀_t]
      ring
    simp_rw [h_in]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hs_zero (1 / 2)]
    ring
  have hrhs : 0 < μ * weightedL2Bilin unitSquareOpen
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackPosWeight P) (affineTrial α β)
      (affineBumpTest α β) := by
    rw [weightedL2Bilin_apply]
    have hae : (fun y : E2 ↦ (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ *
        (W1p.value (affineTrial α β) y * W1p.value (affineBumpTest α β) y)) =ᵐ[
          volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ P.area * (α ^ 2 * ((y 0 - 1 / 2) ^ 2 * Real.sin (Real.pi * y 0)) *
          Real.sin (Real.pi * y 1) +
          2 * α * β * ((y 0 - 1 / 2) * Real.sin (Real.pi * y 0)) *
            ((y 1 - 1 / 2) * Real.sin (Real.pi * y 1)) +
          β ^ 2 * Real.sin (Real.pi * y 0) *
            ((y 1 - 1 / 2) ^ 2 * Real.sin (Real.pi * y 1))) := by
      filter_upwards [value_affineTrial_ae α β, value_affineBumpTest_ae α β] with y hy₁ hy₂
      rw [pullbackWeight_paraToSquare, inv_inv, hy₁, hy₂]; ring
    have h_in (s : ℝ) :
        ∫ t in (0 : ℝ)..1, (α ^ 2 * ((s - 1 / 2) ^ 2 * Real.sin (Real.pi * s)) *
          Real.sin (Real.pi * t) +
          2 * α * β * ((s - 1 / 2) * Real.sin (Real.pi * s)) *
            ((t - 1 / 2) * Real.sin (Real.pi * t)) +
          β ^ 2 * Real.sin (Real.pi * s) * ((t - 1 / 2) ^ 2 * Real.sin (Real.pi * t))) =
          α ^ 2 * ((s - 1 / 2) ^ 2 * Real.sin (Real.pi * s)) * (2 / Real.pi) +
          β ^ 2 * Real.sin (Real.pi * s) *
            (∫ t in (0 : ℝ)..1, (t - 1 / 2) ^ 2 * Real.sin (Real.pi * t)) := by
      rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_sub_half_mul_sin_pi, integral_sin_pi]
      ring
    rw [integral_congr_ae hae, integral_unitSquareOpen
      (g := fun s t ↦ P.area * (α ^ 2 * ((s - 1 / 2) ^ 2 * Real.sin (Real.pi * s)) *
        Real.sin (Real.pi * t) +
        2 * α * β * ((s - 1 / 2) * Real.sin (Real.pi * s)) *
          ((t - 1 / 2) * Real.sin (Real.pi * t)) +
        β ^ 2 * Real.sin (Real.pi * s) * ((t - 1 / 2) ^ 2 * Real.sin (Real.pi * t))))
      (by fun_prop)]
    simp_rw [intervalIntegral.integral_const_mul, h_in]
    rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_pi]
    have hsq : 0 < α ^ 2 + β ^ 2 := by
      rcases hne with ha | hb'
      · linarith [sq_pos_of_ne_zero ha, sq_nonneg β]
      · linarith [sq_nonneg α, sq_pos_of_ne_zero hb']
    have hI2 := integral_sub_half_sq_mul_sin_pi_pos
    have hpi : 0 < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
    have harea := P.area_pos
    have hval : P.area * (α ^ 2 * (∫ s in (0 : ℝ)..1, (s - 1 / 2) ^ 2 * Real.sin (Real.pi * s)) *
        (2 / Real.pi) +
        β ^ 2 * (2 / Real.pi) * (∫ t in (0 : ℝ)..1, (t - 1 / 2) ^ 2 * Real.sin (Real.pi * t))) =
        P.area * (α ^ 2 + β ^ 2) *
          (∫ s in (0 : ℝ)..1, (s - 1 / 2) ^ 2 * Real.sin (Real.pi * s)) * (2 / Real.pi) := by ring
    rw [hval]; positivity
  linarith

private theorem cosTrial_eqs_of_mem_weightedGenEigenspace (P : Parallelogram)
    {α β μ : ℝ}
    (hmem : cosTrial α β ∈ weightedGenEigenspace unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (paraPullbackPosWeight P) μ) :
    α * (Real.pi ^ 2 * P.side2 ^ 2 / P.area ^ 2 - μ) = 0 ∧
      β * (Real.pi ^ 2 * P.side1 ^ 2 / P.area ^ 2 - μ) = 0 := by
  rw [mem_weightedGenEigenspace_iff] at hmem
  have heq1 := hmem (sinProdTrial (2 * Real.pi) Real.pi)
  have heq2 := hmem (sinProdTrial Real.pi (2 * Real.pi))
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hA : P.area ≠ 0 := P.area_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [weightedDirichletBilin_apply, weightedL2Bilin_apply] at heq1
    have haeL : (fun y : E2 ↦ ⟪WithLp.toLp 2 (pullbackMatrix (paraToSquare P) (squareToPara P) y *ᵥ
        (W1p.gradient (cosTrial α β) y).ofLp),
        W1p.gradient (sinProdTrial (2 * Real.pi) Real.pi) y⟫_ℝ) =ᵐ[
          volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ P.area⁻¹ * Real.pi ^ 2 *
          (-2 * P.side2 ^ 2 * α * (Real.sin (Real.pi * y 0) * Real.cos (2 * Real.pi * y 0)) *
            Real.sin (Real.pi * y 1) +
          P.side1 * P.side2 * Real.cos P.angle * α *
            (Real.sin (Real.pi * y 0) * Real.sin (2 * Real.pi * y 0)) * Real.cos (Real.pi * y 1) +
          2 * P.side1 * P.side2 * Real.cos P.angle * β *
            Real.cos (2 * Real.pi * y 0) * (Real.sin (Real.pi * y 1) ^ 2) -
          P.side1 ^ 2 * β * Real.sin (2 * Real.pi * y 0) *
            (Real.sin (Real.pi * y 1) * Real.cos (Real.pi * y 1))) := by
      filter_upwards [gradient_cosTrial_ae α β,
        gradient_sinProdTrial_ae (2 * Real.pi) Real.pi] with y hg₁ hg₂
      rw [pullbackMatrix_paraToSquare, hg₁, hg₂, inner_paraPullbackMat]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have haeR : (fun y : E2 ↦ (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ *
        (W1p.value (cosTrial α β) y * W1p.value (sinProdTrial (2 * Real.pi) Real.pi) y)) =ᵐ[
          volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ P.area * (α * (Real.cos (Real.pi * y 0) * Real.sin (2 * Real.pi * y 0)) *
          Real.sin (Real.pi * y 1) +
          β * Real.sin (2 * Real.pi * y 0) *
            (Real.cos (Real.pi * y 1) * Real.sin (Real.pi * y 1))) := by
      filter_upwards [value_cosTrial_ae α β,
        value_sinProdTrial_ae (2 * Real.pi) Real.pi] with y hy₁ hy₂
      rw [pullbackWeight_paraToSquare, inv_inv, hy₁, hy₂]; ring
    have hsc1 : ∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s) =
        -2 / (3 * Real.pi) := by
      simpa using integral_sin_cos_two_pi 0
    have hcs1 : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * s) * Real.sin (2 * Real.pi * s) =
        4 / (3 * Real.pi) := by
      have h := integral_sin_cos_two_pi 1
      simp only [one_mul] at h
      rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop), hsc1] at h
      calc ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * s) * Real.sin (2 * Real.pi * s)
          = (-2 + 4 * 1) / (3 * Real.pi) - (-2 / (3 * Real.pi)) := by linarith
        _ = 4 / (3 * Real.pi) := by field_simp [hpi]; ring
    have h_inL (s : ℝ) :
        ∫ t in (0 : ℝ)..1,
          (-2 * P.side2 ^ 2 * α * (Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s)) *
            Real.sin (Real.pi * t) +
          P.side1 * P.side2 * Real.cos P.angle * α *
            (Real.sin (Real.pi * s) * Real.sin (2 * Real.pi * s)) * Real.cos (Real.pi * t) +
          2 * P.side1 * P.side2 * Real.cos P.angle * β *
            Real.cos (2 * Real.pi * s) * (Real.sin (Real.pi * t) ^ 2) -
          P.side1 ^ 2 * β * Real.sin (2 * Real.pi * s) *
            (Real.sin (Real.pi * t) * Real.cos (Real.pi * t))) =
          -2 * P.side2 ^ 2 * α * (Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s)) *
            (2 / Real.pi) +
          2 * P.side1 * P.side2 * Real.cos P.angle * β *
            Real.cos (2 * Real.pi * s) * (1 / 2 : ℝ) := by
      rw [intervalIntegral_sub_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_sin_pi, integral_cos_pi, integral_sin_pi_sq, integral_sin_pi_mul_cos_pi]
      ring
    have h_inR (s : ℝ) :
        ∫ t in (0 : ℝ)..1,
          (α * (Real.cos (Real.pi * s) * Real.sin (2 * Real.pi * s)) * Real.sin (Real.pi * t) +
          β * Real.sin (2 * Real.pi * s) * (Real.cos (Real.pi * t) * Real.sin (Real.pi * t))) =
          α * (Real.cos (Real.pi * s) * Real.sin (2 * Real.pi * s)) * (2 / Real.pi) := by
      rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_sin_pi,
        show ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) * Real.sin (Real.pi * t) = 0 by
          simpa only [mul_comm] using integral_sin_pi_mul_cos_pi]
      ring
    rw [integral_congr_ae haeL, integral_congr_ae haeR,
      integral_unitSquareOpen (g := fun s t ↦ P.area⁻¹ * Real.pi ^ 2 *
        (-2 * P.side2 ^ 2 * α * (Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s)) *
          Real.sin (Real.pi * t) +
        P.side1 * P.side2 * Real.cos P.angle * α *
          (Real.sin (Real.pi * s) * Real.sin (2 * Real.pi * s)) * Real.cos (Real.pi * t) +
        2 * P.side1 * P.side2 * Real.cos P.angle * β *
          Real.cos (2 * Real.pi * s) * (Real.sin (Real.pi * t) ^ 2) -
        P.side1 ^ 2 * β * Real.sin (2 * Real.pi * s) *
          (Real.sin (Real.pi * t) * Real.cos (Real.pi * t)))) (by fun_prop),
      integral_unitSquareOpen (g := fun s t ↦ P.area *
        (α * (Real.cos (Real.pi * s) * Real.sin (2 * Real.pi * s)) * Real.sin (Real.pi * t) +
        β * Real.sin (2 * Real.pi * s) * (Real.cos (Real.pi * t) * Real.sin (Real.pi * t))))
        (by fun_prop)] at heq1
    simp_rw [intervalIntegral.integral_const_mul, h_inL, h_inR] at heq1
    rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      hsc1, integral_cos_two_pi, hcs1] at heq1
    have hclean : (8 * P.side2 ^ 2 / (3 * P.area)) * α =
        μ * ((8 * P.area / (3 * Real.pi ^ 2)) * α) := by
      convert heq1 using 1 <;> (field_simp [hA, hpi]; ring)
    have hfac : (8 * P.area / (3 * Real.pi ^ 2)) *
        (α * (Real.pi ^ 2 * P.side2 ^ 2 / P.area ^ 2 - μ)) = 0 := by
      calc (8 * P.area / (3 * Real.pi ^ 2)) * (α * (Real.pi ^ 2 * P.side2 ^ 2 / P.area ^ 2 - μ))
          = (8 * P.side2 ^ 2 / (3 * P.area)) * α - μ * ((8 * P.area / (3 * Real.pi ^ 2)) * α) := by
              field_simp [hA, hpi]
        _ = 0 := sub_eq_zero.mpr hclean
    exact (mul_eq_zero.mp hfac).resolve_left (by positivity)
  · rw [weightedDirichletBilin_apply, weightedL2Bilin_apply] at heq2
    have haeL : (fun y : E2 ↦ ⟪WithLp.toLp 2 (pullbackMatrix (paraToSquare P) (squareToPara P) y *ᵥ
        (W1p.gradient (cosTrial α β) y).ofLp),
        W1p.gradient (sinProdTrial Real.pi (2 * Real.pi)) y⟫_ℝ) =ᵐ[
          volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ P.area⁻¹ * Real.pi ^ 2 *
          (-P.side2 ^ 2 * α * (Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 0)) *
            Real.sin (2 * Real.pi * y 1) +
          2 * P.side1 * P.side2 * Real.cos P.angle * α *
            (Real.sin (Real.pi * y 0) ^ 2) * Real.cos (2 * Real.pi * y 1) +
          P.side1 * P.side2 * Real.cos P.angle * β *
            Real.cos (Real.pi * y 0) * (Real.sin (Real.pi * y 1) * Real.sin (2 * Real.pi * y 1)) -
          2 * P.side1 ^ 2 * β * Real.sin (Real.pi * y 0) *
            (Real.sin (Real.pi * y 1) * Real.cos (2 * Real.pi * y 1))) := by
      filter_upwards [gradient_cosTrial_ae α β,
        gradient_sinProdTrial_ae Real.pi (2 * Real.pi)] with y hg₁ hg₂
      rw [pullbackMatrix_paraToSquare, hg₁, hg₂, inner_paraPullbackMat]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have haeR : (fun y : E2 ↦ (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ *
        (W1p.value (cosTrial α β) y * W1p.value (sinProdTrial Real.pi (2 * Real.pi)) y)) =ᵐ[
          volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ P.area * (α * (Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 0)) *
          Real.sin (2 * Real.pi * y 1) +
          β * Real.sin (Real.pi * y 0) *
            (Real.cos (Real.pi * y 1) * Real.sin (2 * Real.pi * y 1))) := by
      filter_upwards [value_cosTrial_ae α β,
        value_sinProdTrial_ae Real.pi (2 * Real.pi)] with y hy₁ hy₂
      rw [pullbackWeight_paraToSquare, inv_inv, hy₁, hy₂]; ring
    have hsc2 : ∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s) =
        -2 / (3 * Real.pi) := by
      simpa using integral_sin_cos_two_pi 0
    have hcs2 : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * s) * Real.sin (2 * Real.pi * s) =
        4 / (3 * Real.pi) := by
      have h := integral_sin_cos_two_pi 1
      simp only [one_mul] at h
      rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop), hsc2] at h
      calc ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * s) * Real.sin (2 * Real.pi * s)
          = (-2 + 4 * 1) / (3 * Real.pi) - (-2 / (3 * Real.pi)) := by linarith
        _ = 4 / (3 * Real.pi) := by field_simp [hpi]; ring
    have h_inL (s : ℝ) :
        ∫ t in (0 : ℝ)..1,
          (-P.side2 ^ 2 * α * (Real.sin (Real.pi * s) * Real.cos (Real.pi * s)) *
            Real.sin (2 * Real.pi * t) +
          2 * P.side1 * P.side2 * Real.cos P.angle * α *
            (Real.sin (Real.pi * s) ^ 2) * Real.cos (2 * Real.pi * t) +
          P.side1 * P.side2 * Real.cos P.angle * β *
            Real.cos (Real.pi * s) * (Real.sin (Real.pi * t) * Real.sin (2 * Real.pi * t)) -
          2 * P.side1 ^ 2 * β * Real.sin (Real.pi * s) *
            (Real.sin (Real.pi * t) * Real.cos (2 * Real.pi * t))) =
          -2 * P.side1 ^ 2 * β * Real.sin (Real.pi * s) * (-2 / (3 * Real.pi)) := by
      rw [intervalIntegral_sub_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_two_pi, integral_sin_pi_mul_sin_two_pi, hsc2,
        show ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t) = 0 by
          have hne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
          rw [intervalIntegral.integral_comp_mul_left Real.sin hne, integral_sin, mul_zero,
            mul_one, Real.cos_zero, Real.cos_two_pi, sub_self, smul_zero]]
      ring
    have h_inR (s : ℝ) :
        ∫ t in (0 : ℝ)..1,
          (α * (Real.cos (Real.pi * s) * Real.sin (Real.pi * s)) * Real.sin (2 * Real.pi * t) +
          β * Real.sin (Real.pi * s) * (Real.cos (Real.pi * t) * Real.sin (2 * Real.pi * t))) =
          β * Real.sin (Real.pi * s) * (4 / (3 * Real.pi)) := by
      rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcs2,
        show ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t) = 0 by
          have hne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
          rw [intervalIntegral.integral_comp_mul_left Real.sin hne, integral_sin, mul_zero,
            mul_one, Real.cos_zero, Real.cos_two_pi, sub_self, smul_zero]]
      ring
    rw [integral_congr_ae haeL, integral_congr_ae haeR,
      integral_unitSquareOpen (g := fun s t ↦ P.area⁻¹ * Real.pi ^ 2 *
        (-P.side2 ^ 2 * α * (Real.sin (Real.pi * s) * Real.cos (Real.pi * s)) *
          Real.sin (2 * Real.pi * t) +
        2 * P.side1 * P.side2 * Real.cos P.angle * α *
          (Real.sin (Real.pi * s) ^ 2) * Real.cos (2 * Real.pi * t) +
        P.side1 * P.side2 * Real.cos P.angle * β *
          Real.cos (Real.pi * s) * (Real.sin (Real.pi * t) * Real.sin (2 * Real.pi * t)) -
        2 * P.side1 ^ 2 * β * Real.sin (Real.pi * s) *
          (Real.sin (Real.pi * t) * Real.cos (2 * Real.pi * t)))) (by fun_prop),
      integral_unitSquareOpen (g := fun s t ↦ P.area *
        (α * (Real.cos (Real.pi * s) * Real.sin (Real.pi * s)) * Real.sin (2 * Real.pi * t) +
        β * Real.sin (Real.pi * s) * (Real.cos (Real.pi * t) * Real.sin (2 * Real.pi * t))))
        (by fun_prop)] at heq2
    simp_rw [intervalIntegral.integral_const_mul, h_inL, h_inR] at heq2
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_sin_pi] at heq2
    have hclean : (8 * P.side1 ^ 2 / (3 * P.area)) * β =
        μ * ((8 * P.area / (3 * Real.pi ^ 2)) * β) := by
      convert heq2 using 1 <;> (field_simp [hA, hpi]; ring)
    have hfac : (8 * P.area / (3 * Real.pi ^ 2)) *
        (β * (Real.pi ^ 2 * P.side1 ^ 2 / P.area ^ 2 - μ)) = 0 := by
      calc (8 * P.area / (3 * Real.pi ^ 2)) * (β * (Real.pi ^ 2 * P.side1 ^ 2 / P.area ^ 2 - μ))
          = (8 * P.side1 ^ 2 / (3 * P.area)) * β - μ * ((8 * P.area / (3 * Real.pi ^ 2)) * β) := by
              field_simp [hA, hpi]
        _ = 0 := sub_eq_zero.mpr hclean
    exact (mul_eq_zero.mp hfac).resolve_left (by positivity)

/-- If a nonzero cosinoidal trial function `cosTrial α β` lies in the weighted generalized
eigenspace on `Q` for `μ ∈ {λ₋(P), λ₊(P)}`, then `P` is a rectangle. -/
theorem isRectangle_of_cosTrial_mem_weightedGenEigenspace (P : Parallelogram)
    {α β μ : ℝ} (hne : α ≠ 0 ∨ β ≠ 0)
    (hμ : μ = lambdaMinus P ∨ μ = lambdaPlus P)
    (hmem : cosTrial α β ∈ weightedGenEigenspace unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (paraPullbackPosWeight P) μ) :
    P.IsRectangle := by
  obtain ⟨heqα, heqβ⟩ := cosTrial_eqs_of_mem_weightedGenEigenspace P hmem
  have hcos_of_side (L : ℝ) (hL : Real.pi ^ 2 * L ^ 2 / P.area ^ 2 - μ = 0)
      (hL_cases : L = P.side1 ∨ L = P.side2) : P.IsRectangle := by
    let D := (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2
    have hμ_eq : μ = Real.pi ^ 2 * L ^ 2 / P.area ^ 2 := by linarith
    have hdisc : Real.sqrt D ^ 2 = (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 := by
      have hpos_coeff : (Real.pi ^ 2 / (2 * P.area ^ 2)) ≠ 0 := by
        have := Real.pi_pos; have := P.area_pos; positivity
      rcases hμ with rfl | rfl
      · rw [lambdaMinus_apply] at hμ_eq
        have h1 : P.side1 ^ 2 + P.side2 ^ 2 - Real.sqrt D = 2 * L ^ 2 :=
          mul_left_cancel₀ hpos_coeff (by
            calc (Real.pi ^ 2 / (2 * P.area ^ 2)) * (P.side1 ^ 2 + P.side2 ^ 2 - Real.sqrt D)
                = Real.pi ^ 2 * L ^ 2 / P.area ^ 2 := hμ_eq
              _ = (Real.pi ^ 2 / (2 * P.area ^ 2)) * (2 * L ^ 2) := by ring)
        rcases hL_cases with rfl | rfl
        · have hs : Real.sqrt D = P.side2 ^ 2 - P.side1 ^ 2 := by linarith
          rw [hs]; ring
        · have hs : Real.sqrt D = P.side1 ^ 2 - P.side2 ^ 2 := by linarith
          rw [hs]
      · rw [lambdaPlus_apply] at hμ_eq
        have h1 : P.side1 ^ 2 + P.side2 ^ 2 + Real.sqrt D = 2 * L ^ 2 :=
          mul_left_cancel₀ hpos_coeff (by
            calc (Real.pi ^ 2 / (2 * P.area ^ 2)) * (P.side1 ^ 2 + P.side2 ^ 2 + Real.sqrt D)
                = Real.pi ^ 2 * L ^ 2 / P.area ^ 2 := hμ_eq
              _ = (Real.pi ^ 2 / (2 * P.area ^ 2)) * (2 * L ^ 2) := by ring)
        rcases hL_cases with rfl | rfl
        · have hs : Real.sqrt D = P.side1 ^ 2 - P.side2 ^ 2 := by linarith
          rw [hs]
        · have hs : Real.sqrt D = P.side2 ^ 2 - P.side1 ^ 2 := by linarith
          rw [hs]; ring
    rw [Real.sq_sqrt (by dsimp only [D]; positivity)] at hdisc
    have hzero : (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 = 0 := by
      dsimp only [D] at hdisc; linarith
    rw [P.isRectangle_iff_cos_angle_eq_zero]
    have hpos : 0 < (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 := by
      have := P.side1_pos; have := P.side2_pos; have := Real.pi_pos; positivity
    rcases mul_eq_zero.mp hzero with h0 | h0
    · linarith
    · exact sq_eq_zero_iff.mp h0
  rcases mul_eq_zero.mp heqα with hα0 | hαL
  · have hβ : β ≠ 0 := hne.resolve_left (not_not.mpr hα0)
    rcases mul_eq_zero.mp heqβ with hβ0 | hβL
    · exact absurd hβ0 hβ
    · exact hcos_of_side P.side1 hβL (Or.inl rfl)
  · exact hcos_of_side P.side2 hαL (Or.inr rfl)

/-- Existence of a nonzero constant function `c₁ ∈ W^{1,2}(Q)` with vanishing Dirichlet form
and `weightedL2Bilin`-orthogonal to `cosTrial α₁ β₁` and `cosTrial α₂ β₂`. -/
theorem exists_unit_ortho_cosTrial_pair (P : Parallelogram) (α₁ β₁ α₂ β₂ : ℝ) :
    ∃ c₁ : W1p volume unitSquareOpen 2,
      c₁ ≠ 0 ∧
      (∀ z, weightedDirichletBilin unitSquareOpen
        (pullbackMatrix (paraToSquare P) (squareToPara P))
        (paraPullbackElliptic P) c₁ z = 0) ∧
      weightedL2Bilin unitSquareOpen
        (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackPosWeight P) c₁ (cosTrial α₁ β₁) = 0 ∧
      weightedL2Bilin unitSquareOpen
        (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackPosWeight P) c₁ (cosTrial α₂ β₂) = 0 := by
  refine ⟨W1p.const 1, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 : weightedL2Bilin unitSquareOpen
        (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackPosWeight P) (W1p.const 1) (W1p.const 1) = 0 := by simp [h0]
    have hval : weightedL2Bilin unitSquareOpen
        (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackPosWeight P) (W1p.const 1) (W1p.const 1) = P.area := by
      rw [weightedL2Bilin_apply]
      have hae : (fun y : E2 ↦ (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ *
          (W1p.value (W1p.const 1 : W1p volume unitSquareOpen 2) y *
            W1p.value (W1p.const 1 : W1p volume unitSquareOpen 2) y)) =ᵐ[
              volume.restrict (unitSquareOpen : Set E2)] fun _ ↦ P.area := by
        filter_upwards
          [Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (unitSquareOpen : Set E2)) (1 : ℝ)]
          with y hy
        rw [pullbackWeight_paraToSquare, inv_inv, W1p.value_const, hy, Function.const_apply,
          mul_one, mul_one]
      rw [integral_congr_ae hae, setIntegral_const, Measure.real, volume_unitSquareOpen_eq_one]
      simp
    linarith [P.area_pos]
  · intro z
    rw [weightedDirichletBilin_apply]; refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero E2 2 (volume.restrict (unitSquareOpen : Set E2))] with y hy
    rw [W1p.gradient_const, hy, Pi.zero_apply, Pi.zero_apply]; simp
  · rw [weightedL2Bilin_apply]
    refine (integral_congr_ae ?_).trans (cosTrial_ortho_const P α₁ β₁)
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (unitSquareOpen : Set E2)) (1 : ℝ)]
      with y hy
    rw [W1p.value_const, hy, Function.const_apply, one_mul]
  · rw [weightedL2Bilin_apply]
    refine (integral_congr_ae ?_).trans (cosTrial_ortho_const P α₂ β₂)
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (unitSquareOpen : Set E2)) (1 : ℝ)]
      with y hy
    rw [W1p.value_const, hy, Function.const_apply, one_mul]

private theorem uPlus_perturbation_quad_bound {lamM lamP b₀ b₁ b₂ b₂w bww B C D : ℝ}
    (hlamM : 0 < lamM) (hlt : lamM < lamP)
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hC : C ≠ 0) :
    let A₁ : ℝ := (lamP - lamM) * b₁
    let t : ℝ := -C / (|D + B ^ 2 / A₁| + 1)
    0 ≤ b₂ + 2 * t * b₂w + t ^ 2 * bww →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x₀ x₁ x₂ : ℝ, 0 < x₀ ^ 2 * b₀ + x₁ ^ 2 * b₁ + x₂ ^ 2 * (b₂ + 2 * t * b₂w + t ^ 2 * bww) →
        (x₁ ^ 2 * (lamM * b₁) + 2 * x₁ * x₂ * (t * B) +
          x₂ ^ 2 * (lamP * (b₂ + 2 * t * b₂w + t ^ 2 * bww) + 2 * t * C + t ^ 2 * D)) /
          (x₀ ^ 2 * b₀ + x₁ ^ 2 * b₁ + x₂ ^ 2 * (b₂ + 2 * t * b₂w + t ^ 2 * bww)) ≤ lamP - ε := by
  intro A₁ t hbu2'
  let A₀ : ℝ := lamP * b₀
  have hA₀ : 0 < A₀ := mul_pos (lt_trans hlamM hlt) hb₀
  have hA₁ : 0 < A₁ := mul_pos (sub_pos.mpr hlt) hb₁
  have hden_pos : 0 < |D + B ^ 2 / A₁| + 1 := by positivity
  have ht_quad : t * (2 * C + t * (D + B ^ 2 / A₁)) < 0 := by
    have htC : t * C = -(C ^ 2) / (|D + B ^ 2 / A₁| + 1) := by dsimp only [t]; ring
    have hsqC : 0 < C ^ 2 := sq_pos_of_ne_zero hC
    have h1 : t * C < 0 := by rw [htC]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hsqC) hden_pos
    have h2 : t * (C + t * (D + B ^ 2 / A₁)) ≤ 0 := by
      have : t * C + t * (t * (D + B ^ 2 / A₁)) =
          -(C ^ 2 * (|D + B ^ 2 / A₁| + 1) - C ^ 2 * (D + B ^ 2 / A₁)) /
            (|D + B ^ 2 / A₁| + 1) ^ 2 := by
        dsimp only [t]; field_simp [hden_pos.ne']; ring
      rw [show t * (C + t * (D + B ^ 2 / A₁)) = t * C + t * (t * (D + B ^ 2 / A₁)) by ring, this]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have := le_abs_self (D + B ^ 2 / A₁)
      nlinarith
    linarith
  let δ : ℝ := -(t * (2 * C + t * (D + B ^ 2 / A₁)))
  have hδ : 0 < δ := neg_pos.mpr ht_quad
  let b₂' := b₂ + 2 * t * b₂w + t ^ 2 * bww
  let M : ℝ := max b₀ (max (2 * b₁) (2 * b₁ * (t * B / A₁) ^ 2 + b₂'))
  have hM : 0 < M := lt_of_lt_of_le hb₀ (le_max_left _ _)
  let ε : ℝ := min A₀ (min A₁ δ) / (2 * M)
  have hε : 0 < ε := div_pos (lt_min hA₀ (lt_min hA₁ hδ)) (by positivity)
  refine ⟨ε, hε, fun x₀ x₁ x₂ hden ↦ ?_⟩
  rw [div_le_iff₀ hden]
  let y₁ := x₁ - (t * B / A₁) * x₂
  have hdiff : (x₁ ^ 2 * (lamM * b₁) + 2 * x₁ * x₂ * (t * B) +
      x₂ ^ 2 * (lamP * b₂' + 2 * t * C + t ^ 2 * D)) -
      lamP * (x₀ ^ 2 * b₀ + x₁ ^ 2 * b₁ + x₂ ^ 2 * b₂') =
      -(A₀ * x₀ ^ 2 + A₁ * y₁ ^ 2 + δ * x₂ ^ 2) := by
    dsimp only [A₀, A₁, δ, y₁]; field_simp [hA₁.ne']; ring
  have hb_le : x₀ ^ 2 * b₀ + x₁ ^ 2 * b₁ + x₂ ^ 2 * b₂' ≤ M * (x₀ ^ 2 + y₁ ^ 2 + x₂ ^ 2) := by
    have hx1_sq : x₁ ^ 2 ≤ 2 * y₁ ^ 2 + 2 * ((t * B / A₁) * x₂) ^ 2 := by
      dsimp only [y₁]; nlinarith [sq_nonneg (x₁ - 2 * (t * B / A₁) * x₂)]
    have hM1 : b₀ ≤ M := le_max_left _ _
    have hM2 : 2 * b₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM3 : 2 * b₁ * (t * B / A₁) ^ 2 + b₂' ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith [sq_nonneg x₀, sq_nonneg y₁, sq_nonneg x₂]
  have hlow : min A₀ (min A₁ δ) * (x₀ ^ 2 + y₁ ^ 2 + x₂ ^ 2) ≤
      A₀ * x₀ ^ 2 + A₁ * y₁ ^ 2 + δ * x₂ ^ 2 := by
    have hm0 : min A₀ (min A₁ δ) ≤ A₀ := min_le_left A₀ (min A₁ δ)
    have hm1 : min A₀ (min A₁ δ) ≤ A₁ :=
      (min_le_right A₀ (min A₁ δ)).trans (min_le_left A₁ δ)
    have hm2 : min A₀ (min A₁ δ) ≤ δ :=
      (min_le_right A₀ (min A₁ δ)).trans (min_le_right A₁ δ)
    nlinarith [sq_nonneg x₀, sq_nonneg y₁, sq_nonneg x₂]
  have hεM : ε * (M * (x₀ ^ 2 + y₁ ^ 2 + x₂ ^ 2)) ≤
      min A₀ (min A₁ δ) * (x₀ ^ 2 + y₁ ^ 2 + x₂ ^ 2) := by
    have h1 : ε * M = min A₀ (min A₁ δ) / 2 := by dsimp only [ε]; field_simp [hM.ne']
    have h2 : 0 ≤ min A₀ (min A₁ δ) := le_min hA₀.le (le_min hA₁.le hδ.le)
    nlinarith [sq_nonneg x₀, sq_nonneg y₁, sq_nonneg x₂]
  dsimp only [b₂'] at hdiff hb_le
  have hεD : ε * (x₀ ^ 2 * b₀ + x₁ ^ 2 * b₁ + x₂ ^ 2 * (b₂ + 2 * t * b₂w + t ^ 2 * bww)) ≤
      min A₀ (min A₁ δ) * (x₀ ^ 2 + y₁ ^ 2 + x₂ ^ 2) :=
    (mul_le_mul_of_nonneg_left hb_le hε.le).trans hεM
  rw [sub_mul]
  linarith

private theorem uPlus_three_dim_subspace_exists {E : Type*} [AddCommGroup E] [Module ℝ E]
    {lamM lamP : ℝ}
    (hlamM : 0 < lamM) (hlt : lamM < lamP)
    {a b : LinearMap.BilinForm ℝ E}
    (ha_symm : ∀ x y, a x y = a y x) (hb_symm : ∀ x y, b x y = b y x)
    (hb_pos : b.IsPosDefOn ⊤)
    {c₁ u₁ u₂ v : E}
    (hc₁_ne0 : c₁ ≠ 0) (hu₁_ne : u₁ ≠ 0)
    (ha_c₁0 : ∀ z, a c₁ z = 0) (hb_c₁u₁0 : b c₁ u₁ = 0) (hb_c₁u₂0 : b c₁ u₂ = 0)
    (hr₁ : a u₁ u₁ = lamM * b u₁ u₁) (hr₂ : a u₂ u₂ = lamP * b u₂ u₂)
    (ha12 : a u₁ u₂ = 0) (hb12 : b u₁ u₂ = 0) (hv : a u₂ v ≠ lamP * b u₂ v) :
    ∃ (W : Submodule ℝ E) (_ : Module.Finite ℝ W),
      Module.finrank ℝ W = 2 + 1 ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ W, z ≠ 0 → a z z / b z z ≤ lamP - ε := by
  have hbc₁ : 0 < b c₁ c₁ := hb_pos c₁ trivial hc₁_ne0
  have hbu₁ : 0 < b u₁ u₁ := hb_pos u₁ trivial hu₁_ne
  have ha_c₁r : ∀ z, a z c₁ = 0 := fun z ↦ (ha_symm z c₁).trans (ha_c₁0 z)
  have hb_u₁c₁ : b u₁ c₁ = 0 := (hb_symm u₁ c₁).trans hb_c₁u₁0
  have hb_u₂c₁ : b u₂ c₁ = 0 := (hb_symm u₂ c₁).trans hb_c₁u₂0
  let w := v - (b c₁ v / b c₁ c₁) • c₁ - (b u₁ v / b u₁ u₁) • u₁
  have hb_c₁w : b c₁ w = 0 := by
    dsimp only [w]
    rw [(b c₁).map_sub, (b c₁).map_sub, (b c₁).map_smul, (b c₁).map_smul,
      smul_eq_mul, smul_eq_mul, hb_c₁u₁0, mul_zero, sub_zero, div_mul_cancel₀ _ hbc₁.ne', sub_self]
  have hb_u₁w : b u₁ w = 0 := by
    dsimp only [w]
    rw [(b u₁).map_sub, (b u₁).map_sub, (b u₁).map_smul, (b u₁).map_smul,
      smul_eq_mul, smul_eq_mul, hb_u₁c₁, mul_zero, sub_zero, div_mul_cancel₀ _ hbu₁.ne', sub_self]
  have hC_ne : a u₂ w - lamP * b u₂ w ≠ 0 := by
    have ha_u₂w : a u₂ w = a u₂ v - (b u₁ v / b u₁ u₁) * a u₂ u₁ := by
      dsimp only [w]
      rw [(a u₂).map_sub, (a u₂).map_sub, (a u₂).map_smul, (a u₂).map_smul,
        smul_eq_mul, smul_eq_mul, ha_c₁r u₂, mul_zero, sub_zero]
    have hb_u₂w : b u₂ w = b u₂ v - (b u₁ v / b u₁ u₁) * b u₂ u₁ := by
      dsimp only [w]
      rw [(b u₂).map_sub, (b u₂).map_sub, (b u₂).map_smul, (b u₂).map_smul,
        smul_eq_mul, smul_eq_mul, hb_u₂c₁, mul_zero, sub_zero]
    rw [ha_u₂w, hb_u₂w, (ha_symm u₂ u₁).trans ha12, (hb_symm u₂ u₁).trans hb12,
      mul_zero, sub_zero, sub_zero]
    exact sub_ne_zero.mpr hv
  let A₁ : ℝ := (lamP - lamM) * b u₁ u₁
  let B : ℝ := a u₁ w
  let C : ℝ := a u₂ w - lamP * b u₂ w
  let D : ℝ := a w w - lamP * b w w
  let t : ℝ := -C / (|D + B ^ 2 / A₁| + 1)
  let u₂' := u₂ + t • w
  have hb_c₁u₂' : b c₁ u₂' = 0 := by
    dsimp only [u₂']
    rw [(b c₁).map_add, (b c₁).map_smul, smul_eq_mul, hb_c₁u₂0, hb_c₁w, mul_zero, add_zero]
  have hb_u₁u₂' : b u₁ u₂' = 0 := by
    dsimp only [u₂']
    rw [(b u₁).map_add, (b u₁).map_smul, smul_eq_mul, hb12, hb_u₁w, mul_zero, add_zero]
  have ht_ne : t ≠ 0 := by
    dsimp only [t]
    exact div_ne_zero (neg_ne_zero.mpr hC_ne) (by positivity)
  have hu₂'_ne : u₂' ≠ 0 := by
    intro h0
    have h1 : a u₂ u₂' - lamP * b u₂ u₂' = 0 := by
      rw [h0, (a u₂).map_zero, (b u₂).map_zero, mul_zero, sub_zero]
    dsimp only [u₂'] at h1
    rw [(a u₂).map_add, (a u₂).map_smul, (b u₂).map_add, (b u₂).map_smul,
      smul_eq_mul, smul_eq_mul, hr₂] at h1
    have h2 : t * C = 0 := by dsimp only [C]; linear_combination h1
    exact mul_ne_zero ht_ne hC_ne h2
  have hli : LinearIndependent ℝ ![c₁, u₁, u₂'] := by
    classical
    rw [Fintype.linearIndependent_iff]; intro coeff hc i
    have hsum : ∑ j : Fin 3, coeff j • ![c₁, u₁, u₂'] j =
        coeff 0 • c₁ + coeff 1 • u₁ + coeff 2 • u₂' := by
      rw [Fin.sum_univ_three]; rfl
    have h : b (coeff 0 • c₁ + coeff 1 • u₁ + coeff 2 • u₂') (![c₁, u₁, u₂'] i) = 0 := by
      rw [← hsum, hc, b.map_zero, LinearMap.zero_apply]
    rw [b.map_add, b.map_add, LinearMap.add_apply, LinearMap.add_apply,
      b.map_smul, b.map_smul, b.map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
    fin_cases i
    · change coeff 0 = 0
      change coeff 0 * b c₁ c₁ + coeff 1 * b u₁ c₁ + coeff 2 * b u₂' c₁ = 0 at h
      rw [hb_u₁c₁, (hb_symm u₂' c₁).trans hb_c₁u₂'] at h
      exact (mul_eq_zero.mp (by linarith)).resolve_right hbc₁.ne'
    · change coeff 1 = 0
      change coeff 0 * b c₁ u₁ + coeff 1 * b u₁ u₁ + coeff 2 * b u₂' u₁ = 0 at h
      rw [hb_c₁u₁0, (hb_symm u₂' u₁).trans hb_u₁u₂'] at h
      exact (mul_eq_zero.mp (by linarith)).resolve_right hbu₁.ne'
    · change coeff 2 = 0
      change coeff 0 * b c₁ u₂' + coeff 1 * b u₁ u₂' + coeff 2 * b u₂' u₂' = 0 at h
      rw [hb_c₁u₂', hb_u₁u₂'] at h
      exact (mul_eq_zero.mp (by linarith)).resolve_right (hb_pos u₂' trivial hu₂'_ne).ne'
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range ![c₁, u₁, u₂'])
  have hdim : Module.finrank ℝ W = 2 + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfinW : Module.Finite ℝ W :=
    FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  have hb22' : b u₂' u₂' = b u₂ u₂ + 2 * t * b u₂ w + t ^ 2 * b w w := by
    dsimp only [u₂']
    rw [b.map_add, LinearMap.add_apply, (b u₂).map_add, b.map_smul, LinearMap.smul_apply,
      (b w).map_add, (b u₂).map_smul, (b w).map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hb_symm w u₂]
    ring
  obtain ⟨ε, hε, hquad⟩ := uPlus_perturbation_quad_bound hlamM hlt hbc₁ hbu₁ hC_ne
    (by rw [← hb22']; exact hb_pos.isNonnegOn u₂' trivial)
  refine ⟨W, hfinW, hdim, ε, hε, fun z hz hzne ↦ ?_⟩
  obtain ⟨coeff, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hzne ⊢
  let x₀ := coeff 0; let x₁ := coeff 1; let x₂ := coeff 2
  have ha12' : a u₁ u₂' = t * B := by
    dsimp only [u₂']
    rw [(a u₁).map_add, (a u₁).map_smul, smul_eq_mul, ha12, zero_add]
  have ha21' : a u₂' u₁ = t * B := (ha_symm u₂' u₁).trans ha12'
  have ha22' : a u₂' u₂' = a u₂ u₂ + 2 * t * a u₂ w + t ^ 2 * a w w := by
    dsimp only [u₂']
    rw [a.map_add, LinearMap.add_apply, (a u₂).map_add, a.map_smul, LinearMap.smul_apply,
      (a w).map_add, (a u₂).map_smul, (a w).map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ha_symm w u₂]
    ring
  have ha_z : a (x₀ • c₁ + x₁ • u₁ + x₂ • u₂') (x₀ • c₁ + x₁ • u₁ + x₂ • u₂') =
      x₁ ^ 2 * (lamM * b u₁ u₁) + 2 * x₁ * x₂ * (t * B) +
        x₂ ^ 2 * (lamP * (b u₂ u₂ + 2 * t * b u₂ w + t ^ 2 * b w w) + 2 * t * C + t ^ 2 * D) := by
    rw [a.map_add, a.map_add, LinearMap.add_apply, LinearMap.add_apply,
      a.map_smul, a.map_smul, a.map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      (a c₁).map_add, (a c₁).map_add, (a u₁).map_add, (a u₁).map_add,
      (a u₂').map_add, (a u₂').map_add,
      (a c₁).map_smul, (a c₁).map_smul, (a c₁).map_smul,
      (a u₁).map_smul, (a u₁).map_smul, (a u₁).map_smul,
      (a u₂').map_smul, (a u₂').map_smul, (a u₂').map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [ha_c₁0, ha_c₁r, ha12', ha21', ha22', hr₁, hr₂]
    dsimp only [C, D]; ring
  have hb_z : b (x₀ • c₁ + x₁ • u₁ + x₂ • u₂') (x₀ • c₁ + x₁ • u₁ + x₂ • u₂') =
      x₀ ^ 2 * b c₁ c₁ + x₁ ^ 2 * b u₁ u₁ +
        x₂ ^ 2 * (b u₂ u₂ + 2 * t * b u₂ w + t ^ 2 * b w w) := by
    rw [b.map_add, b.map_add, LinearMap.add_apply, LinearMap.add_apply,
      b.map_smul, b.map_smul, b.map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      (b c₁).map_add, (b c₁).map_add, (b u₁).map_add, (b u₁).map_add,
      (b u₂').map_add, (b u₂').map_add,
      (b c₁).map_smul, (b c₁).map_smul, (b c₁).map_smul,
      (b u₁).map_smul, (b u₁).map_smul, (b u₁).map_smul,
      (b u₂').map_smul, (b u₂').map_smul, (b u₂').map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hb_c₁u₁0, hb_u₁c₁, hb_c₁u₂', (hb_symm u₂' c₁).trans hb_c₁u₂', hb_u₁u₂',
      (hb_symm u₂' u₁).trans hb_u₁u₂', hb22']
    ring
  have hbz_pos : 0 < b (x₀ • c₁ + x₁ • u₁ + x₂ • u₂') (x₀ • c₁ + x₁ • u₁ + x₂ • u₂') :=
    hb_pos _ trivial hzne
  rw [hb_z] at hbz_pos
  rw [ha_z, hb_z]
  exact hquad x₀ x₁ x₂ hbz_pos

/-- When `λ₋(P) < λ₊(P)` and the third weighted eigenvalue equals `λ₊(P)`, any pair `u₁, u₂`
orthogonal to a Dirichlet-null element `c₁ ≠ 0` with Rayleigh quotients `λ₋(P), λ₊(P)` and
mutually orthogonal has `u₂` in the `λ₊(P)`-eigenspace on `Q`. -/
theorem uPlus_mem_weightedGenEigenspace_of_mu3_eq (P : Parallelogram)
    (hlt : lambdaMinus P < lambdaPlus P)
    {c₁ u₁ u₂ : W1p volume unitSquareOpen 2}
    (hc₁_ne0 : c₁ ≠ 0) (hu₁_ne : u₁ ≠ 0)
    (ha_c₁0 : ∀ z, weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) c₁ z = 0)
    (hb_c₁u₁0 : weightedL2Bilin unitSquareOpen
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackPosWeight P) c₁ u₁ = 0)
    (hb_c₁u₂0 : weightedL2Bilin unitSquareOpen
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackPosWeight P) c₁ u₂ = 0)
    (hr₁ : weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) u₁ u₁ =
      lambdaMinus P * weightedL2Bilin unitSquareOpen
        (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackPosWeight P) u₁ u₁)
    (hr₂ : weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) u₂ u₂ =
      lambdaPlus P * weightedL2Bilin unitSquareOpen
        (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackPosWeight P) u₂ u₂)
    (ha12 : weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) u₁ u₂ = 0)
    (hb12 : weightedL2Bilin unitSquareOpen
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackPosWeight P) u₁ u₂ = 0)
    (hmu3 : weightedEigenvalue unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (paraPullbackPosWeight P) 2 = lambdaPlus P) :
    u₂ ∈ weightedGenEigenspace unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (paraPullbackPosWeight P) (lambdaPlus P) := by
  by_contra hnot
  rw [mem_weightedGenEigenspace_iff] at hnot
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot
  obtain ⟨W, hfinW, hdim, ε, hε, hW_bound⟩ := uPlus_three_dim_subspace_exists
    (lambdaMinus_pos P) hlt
    (fun x y ↦ (weightedDirichletBilin_symm (paraPullbackElliptic P)).eq x y)
    (fun x y ↦ (weightedL2Bilin_symm (paraPullbackPosWeight P)).eq x y)
    (weightedL2Bilin_isPosDefOn_top (paraPullbackPosWeight P))
    hc₁_ne0 hu₁_ne ha_c₁0 hb_c₁u₁0 hb_c₁u₂0 hr₁ hr₂ ha12 hb12 hv
  have hcf_le : weightedEigenvalue unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (paraPullbackPosWeight P) 2 ≤ lambdaPlus P - ε := by
    rw [weightedEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
    have hbdd : BddBelow ((weightedDirichletBilin unitSquareOpen
        (pullbackMatrix (paraToSquare P) (squareToPara P))
        (paraPullbackElliptic P)).courantFischerSet
        (weightedL2Bilin unitSquareOpen
          (pullbackWeight (paraToSquare P) (squareToPara P))
          (paraPullbackPosWeight P)) ⊤ 2) := by
      refine ⟨0, fun r hr ↦ ?_⟩
      obtain ⟨W', _, _, _, rfl⟩ :=
        (LinearMap.BilinForm.mem_courantFischerSet_iff _ _ _ _ _).mp hr
      rw [LinearMap.BilinForm.subspaceRayleighSup_def]; refine Real.sSup_nonneg ?_
      rintro q ⟨z, _, rfl⟩; rw [LinearMap.BilinForm.rayleighQuotient_def]
      exact div_nonneg (weightedDirichletBilin_nonneg (paraPullbackElliptic P) z)
        ((weightedL2Bilin_isPosDefOn_top (paraPullbackPosWeight P)).isNonnegOn z trivial)
    have hmem : (weightedDirichletBilin unitSquareOpen
        (pullbackMatrix (paraToSquare P) (squareToPara P))
        (paraPullbackElliptic P)).subspaceRayleighSup
        (weightedL2Bilin unitSquareOpen
          (pullbackWeight (paraToSquare P) (squareToPara P))
          (paraPullbackPosWeight P)) W ∈
        (weightedDirichletBilin unitSquareOpen
          (pullbackMatrix (paraToSquare P) (squareToPara P))
          (paraPullbackElliptic P)).courantFischerSet
          (weightedL2Bilin unitSquareOpen
            (pullbackWeight (paraToSquare P) (squareToPara P))
            (paraPullbackPosWeight P)) ⊤ 2 := by
      rw [LinearMap.BilinForm.mem_courantFischerSet_iff]
      exact ⟨W, le_top, hfinW, hdim, rfl⟩
    refine (csInf_le hbdd hmem).trans ?_
    rw [LinearMap.BilinForm.subspaceRayleighSup_def]
    have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
    obtain ⟨⟨z₀, hz₀W⟩, hz₀ne⟩ := @exists_ne W hnt 0
    have hne_s : ((weightedDirichletBilin unitSquareOpen
        (pullbackMatrix (paraToSquare P) (squareToPara P))
        (paraPullbackElliptic P)).subspaceRayleighSet
        (weightedL2Bilin unitSquareOpen
          (pullbackWeight (paraToSquare P) (squareToPara P))
          (paraPullbackPosWeight P)) W).Nonempty := by
      refine ⟨(weightedDirichletBilin unitSquareOpen
          (pullbackMatrix (paraToSquare P) (squareToPara P))
          (paraPullbackElliptic P)).rayleighQuotient
          (weightedL2Bilin unitSquareOpen
            (pullbackWeight (paraToSquare P) (squareToPara P))
            (paraPullbackPosWeight P)) z₀, ?_⟩
      rw [LinearMap.BilinForm.mem_subspaceRayleighSet_iff]
      exact ⟨z₀, hz₀W, fun h ↦ hz₀ne (Subtype.ext h), rfl⟩
    refine csSup_le hne_s ?_
    rintro r hr
    obtain ⟨z, hzW, hzne, rfl⟩ :=
      (LinearMap.BilinForm.mem_subspaceRayleighSet_iff _ _ _ _).mp hr
    rw [LinearMap.BilinForm.rayleighQuotient_def]; exact hW_bound z hzW hzne
  linarith

end EqualityHelpers

end Papers.arxiv_2305_11799
