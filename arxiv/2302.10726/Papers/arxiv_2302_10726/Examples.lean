module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v1),
   https://arxiv.org/abs/2302.10726v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10726.Defs
public import Papers.arxiv_2302_10726.ExcessRisk

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.MetricSpace.Basic

/-!
# Generalized Linear Models, Linear Regression, and Logistic Regression Examples

This module formalizes the generalized linear model (GLM) framework and the two concrete
examples from Section `sec:learning` of Puchkin and Zhivotovskiy (2023), *Exploring Local Norms
in Exp-concave Statistical Learning* (`arXiv:2302.10726v1`, COLT 2023), completely under
standard Lean axioms:

* Generalized linear model loss `glmLoss` and empirical covariance matrix `sampleCovMatrix`:
  positive semidefiniteness (`posSemidef_sampleCovMatrix`), exact quadratic-form identity
  (`psdSeminormSq_sampleCovMatrix`), measurability (`measurable_sampleCovMatrix`), entrywise
  integrability (`integrable_sampleCovMatrix_entry`), and Assumption `as:sc` verification
  (`glmLoss_hasLocalNormCondition`).
* Example 1 (Linear regression with squared loss): `linRegLoss`, `linReg_hasLocalNormCondition`
  with $\sigma = 2$, $L = 4R$, and `linReg_excessRisk_high_prob_bound` yielding
  $8 C_{\mathrm{risk}} R^2 (d + \log(1 / \delta)) / n$.
* Example 2 (Logistic regression, `ex:logreg` and `eq:logisticregression`): `log1pExp`,
  `log1pExp_lipschitz` ($1$-Lipschitz), `log1pExp_strongConvexOn` (sharp strong convexity
  modulus $e^{-M} / (1 + e^{-M})^2$ on $[-M, M]$), `log1pExp_strongConvexOn_quarter` (modulus
  $e^{-M} / 4$), `logregLoss`, `logreg_hasLocalNormCondition_sharp`,
  `logreg_hasLocalNormCondition`, and `logreg_excessRisk_high_prob_bound` yielding
  $4 C_{\mathrm{risk}} e^{BR} (d + \log(1 / \delta)) / n$.

## Main declarations

* `Papers.arxiv_2302_10726.glmLoss`, `Papers.arxiv_2302_10726.sampleCovMatrix`,
  `Papers.arxiv_2302_10726.glmLoss_hasLocalNormCondition`: generalized linear model loss,
  empirical feature covariance matrix, and local-norm condition.
* `Papers.arxiv_2302_10726.linRegLoss`,
  `Papers.arxiv_2302_10726.linReg_hasLocalNormCondition`,
  `Papers.arxiv_2302_10726.linReg_excessRisk_high_prob_bound`: linear regression with squared
  loss and high-probability excess risk bound.
* `Papers.arxiv_2302_10726.log1pExp`, `Papers.arxiv_2302_10726.log1pExp_lipschitz`,
  `Papers.arxiv_2302_10726.log1pExp_strongConvexOn`,
  `Papers.arxiv_2302_10726.log1pExp_strongConvexOn_quarter`,
  `Papers.arxiv_2302_10726.logregLoss`,
  `Papers.arxiv_2302_10726.logreg_hasLocalNormCondition_sharp`,
  `Papers.arxiv_2302_10726.logreg_hasLocalNormCondition`,
  `Papers.arxiv_2302_10726.logreg_excessRisk_high_prob_bound`: logistic regression strong
  convexity, local-norm verification, and high-probability excess risk bound.

## Source correspondence

* `main.tex`:
  -  (lines 160–167): `glmLoss`, `sampleCovMatrix`,
    `glmLoss_hasLocalNormCondition`.
  - Linear regression example (lines 202–212): `linRegLoss`, `linReg_hasLocalNormCondition`,
    `linReg_excessRisk_high_prob_bound`.
  -  and  (lines 215–231): `log1pExp`,
    `log1pExp_lipschitz`, `log1pExp_strongConvexOn`, `log1pExp_strongConvexOn_quarter`,
    `logregLoss`, `logreg_hasLocalNormCondition_sharp`, `logreg_hasLocalNormCondition`,
    `logreg_excessRisk_high_prob_bound`.

## Formalization Notes

* Example `ex:logreg` (`main.tex`, lines 221–225) asserts that
  $u \mapsto \log(1 + e^u)$ is $e^{-BR}$-strongly convex on $[-BR, BR]$ and uses $\sigma =
  e^{-BR}$ in Assumption `as:sc`. Since its second derivative is $e^u / (1 + e^u)^2$, the sharp
  strong convexity modulus on $[-BR, BR]$ is $e^{-BR} / (1 + e^{-BR})^2 \ge \frac{1}{4} e^{-BR}$,
  which strictly differs by $(1 + e^{-BR})^2 \in (1, 4]$. Both the sharp modulus
  (`logreg_hasLocalNormCondition_sharp`) and the global lower bound $\frac{1}{4} e^{-BR}$
  (`logreg_hasLocalNormCondition`, `logreg_excessRisk_high_prob_bound`) are formalized here.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal Topology

namespace Papers.arxiv_2302_10726

/-! ### 1. Generalized Linear Model (GLM) Carriers and Local-Norm API -/

section GLM

variable {d n : ℕ} {𝓨 : Type*}

/-- Generalized linear model loss $f(w, (x, y)) = \ell(\langle w, x \rangle, y)$ for a scalar
link loss $\ell : \mathbb{R} \to \mathcal{Y} \to \mathbb{R}$. -/
noncomputable def glmLoss (ℓ : ℝ → 𝓨 → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × 𝓨) : ℝ :=
  ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) z.2

/-- Definitional expansion of `glmLoss`. -/
theorem glmLoss_def (ℓ : ℝ → 𝓨 → ℝ) :
    glmLoss (d := d) ℓ =
      fun w z ↦ ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) z.2 := by rfl

/-- Evaluation of `glmLoss`. -/
@[simp]
theorem glmLoss_apply (ℓ : ℝ → 𝓨 → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × 𝓨) :
    glmLoss ℓ w z = ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) z.2 := by rfl

/-- Sample covariance matrix $\mathsf{H} = \frac{1}{n} \sum_{i=1}^n X_i X_i^\top$ induced by a
sequence of feature vectors $X : \mathrm{Fin}\,n \to \mathbb{R}^d$. -/
noncomputable def sampleCovMatrix (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun j k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * X i k

/-- Definitional expansion of `sampleCovMatrix`. -/
theorem sampleCovMatrix_def (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleCovMatrix X = fun j k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * X i k := by rfl

/-- Entrywise evaluation of `sampleCovMatrix`. -/
@[simp]
theorem sampleCovMatrix_apply (X : Fin n → EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    sampleCovMatrix X j k = (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * X i k := by rfl

/-- Exact quadratic-form identity for the empirical covariance matrix:
`psdSeminormSq (sampleCovMatrix X) w = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪w, X i⟫ ^ 2`. -/
theorem psdSeminormSq_sampleCovMatrix (X : Fin n → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminormSq (sampleCovMatrix X) w =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w (X i)) ^ 2 := by
  rw [psdSeminormSq_apply]
  have hinner : ∀ i : Fin n,
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w (X i) = ∑ j : Fin d, w j * X i j := fun i ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, star_trivial, mul_comm]
  simp_rw [hinner, sampleCovMatrix_apply, sq]
  calc
    ∑ j : Fin d, ∑ k : Fin d, w j * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * X i k) * w k
        = ∑ j : Fin d, ∑ k : Fin d,
            ∑ i : Fin n, (n : ℝ)⁻¹ * ((w j * X i j) * (w k * X i k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ j : Fin d, ∑ i : Fin n,
            ∑ k : Fin d, (n : ℝ)⁻¹ * ((w j * X i j) * (w k * X i k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin d,
            ∑ k : Fin d, (n : ℝ)⁻¹ * ((w j * X i j) * (w k * X i k)) := Finset.sum_comm
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ j : Fin d, w j * X i j) * (∑ j : Fin d, w j * X i j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]

/-- The empirical covariance matrix `sampleCovMatrix X` is always positive semidefinite. -/
theorem posSemidef_sampleCovMatrix (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sampleCovMatrix X).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, sampleCovMatrix_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hw : star x ⬝ᵥ (sampleCovMatrix X).mulVec x = psdSeminormSq (sampleCovMatrix X) w := by
      simpa [w] using (psdSeminormSq_eq_dotProduct_mulVec (sampleCovMatrix X) w).symm
    rw [hw, psdSeminormSq_sampleCovMatrix]
    positivity

/-- Measurability of the empirical covariance map
`S ↦ sampleCovMatrix (fun i ↦ (S i).1)`. -/
theorem measurable_sampleCovMatrix [MeasurableSpace 𝓨] :
    Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × 𝓨 ↦
      sampleCovMatrix (fun i ↦ (S i).1)) := by
  rw [Matrix.measurable_iff]
  intro j k
  simp_rw [sampleCovMatrix_apply]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hcoord : ∀ m : Fin d,
      Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × 𝓨 ↦ (S i).1 m) := fun m ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m).measurable.comp
      (measurable_fst.comp (measurable_pi_apply i))
  exact (hcoord j).mul (hcoord k)

/-- Entrywise integrability of the empirical covariance matrix under finite second moment of the
feature norm `∫ ‖z.1‖ ^ 2 ∂P < ∞`. -/
theorem integrable_sampleCovMatrix_entry [MeasurableSpace 𝓨]
    {P : Measure (EuclideanSpace ℝ (Fin d) × 𝓨)} [IsProbabilityMeasure P]
    (h_sq_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × 𝓨 ↦ ‖z.1‖ ^ 2) P)
    (j k : Fin d) :
    Integrable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × 𝓨 ↦
      sampleCovMatrix (fun i ↦ (S i).1) j k) (Measure.pi fun _ : Fin n ↦ P) := by
  have hz_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × 𝓨 ↦ z.1 j * z.1 k) P := by
    have hz_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) × 𝓨 ↦ z.1 j * z.1 k) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp measurable_fst).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp measurable_fst)
    refine h_sq_int.mono' hz_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hj : |z.1 j| ≤ ‖z.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 j
    have hk : |z.1 k| ≤ ‖z.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 k
    calc
      ‖z.1 j * z.1 k‖ = |z.1 j| * |z.1 k| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ‖z.1‖ * ‖z.1‖ := mul_le_mul hj hk (abs_nonneg _) (norm_nonneg _)
      _ = ‖z.1‖ ^ 2 := (sq ‖z.1‖).symm
  have heq : (fun S : Fin n → EuclideanSpace ℝ (Fin d) × 𝓨 ↦
        sampleCovMatrix (fun i ↦ (S i).1) j k) =
      fun S ↦ ProbabilityTheory.empiricalExpectation S (fun z ↦ z.1 j * z.1 k) := by
    ext S
    rw [sampleCovMatrix_apply, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
  rw [heq]
  exact ProbabilityTheory.integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq) hz_int

private theorem glmLoss_hasLocalNormCondition_ae [MeasurableSpace 𝓨]
    {P : Measure (EuclideanSpace ℝ (Fin d) × 𝓨)} [IsProbabilityMeasure P]
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W)
    {ℓ : ℝ → 𝓨 → ℝ} {σ L M : ℝ} (hn : 1 ≤ n) (hσ : 0 < σ) (hL : 0 < L)
    (h_meas : ∀ w ∈ W, Measurable (fun z : EuclideanSpace ℝ (Fin d) × 𝓨 ↦
      ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) z.2))
    (h_int : ∀ w ∈ W, Integrable (fun z : EuclideanSpace ℝ (Fin d) × 𝓨 ↦
      ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) z.2) P)
    (h_sq_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × 𝓨 ↦ ‖z.1‖ ^ 2) P)
    (h_ae : ∀ᵐ z ∂P,
      (∀ w ∈ W, |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1| ≤ M) ∧
      StrongConvexOn (Icc (-M) M) σ (fun t ↦ ℓ t z.2) ∧
      ∀ s ∈ Icc (-M) M, ∀ t ∈ Icc (-M) M, |ℓ s z.2 - ℓ t z.2| ≤ L * |s - t|) :
    HasLocalNormCondition P W (glmLoss ℓ)
      (fun S : Fin n → EuclideanSpace ℝ (Fin d) × 𝓨 ↦ sampleCovMatrix (fun i ↦ (S i).1))
      σ L := by
  refine hasLocalNormCondition_iff.mpr
    ⟨inferInstance, hn, hW_ne, hW_conv, hσ, hL, ?_, ?_, measurable_sampleCovMatrix,
      integrable_sampleCovMatrix_entry h_sq_int, fun S ↦ posSemidef_sampleCovMatrix _, ?_⟩
  · intro w hw
    simpa only [glmLoss_def] using h_meas w hw
  · intro w hw
    simpa only [glmLoss_def] using h_int w hw
  · have hae_S : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), ∀ i : Fin n,
        (∀ w ∈ W, |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w (S i).1| ≤ M) ∧
        StrongConvexOn (Icc (-M) M) σ (fun t ↦ ℓ t (S i).2) ∧
        ∀ s ∈ Icc (-M) M, ∀ t ∈ Icc (-M) M,
          |ℓ s (S i).2 - ℓ t (S i).2| ≤ L * |s - t| := by
      rw [eventually_all]
      intro i
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving
        |>.tendsto_ae h_ae
    filter_upwards [hae_S] with S hS
    let X : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (S i).1
    have hmem : ∀ (i : Fin n) {w : EuclideanSpace ℝ (Fin d)}, w ∈ W →
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w (X i) ∈ Icc (-M) M := fun i w hw ↦
      abs_le.mp ((hS i).1 w hw)
    refine ⟨?_, ?_⟩
    · rw [strongConvexWithSeminorm_iff]
      intro u hu v hv α hα0 hα1
      have hsc_i : ∀ i : Fin n,
          ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (α • u + (1 - α) • v) (X i)) (S i).2 ≤
            α * ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ u (X i)) (S i).2 +
            (1 - α) * ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ v (X i)) (S i).2 -
            σ * α * (1 - α) / 2 *
              (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (u - v) (X i)) ^ 2 := by
        intro i
        have hlin : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (α • u + (1 - α) • v) (X i) =
            α • @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u (X i) +
              (1 - α) • @inner ℝ (EuclideanSpace ℝ (Fin d)) _ v (X i) := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul,
            smul_eq_mul]
        have hsub : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u (X i) -
              @inner ℝ (EuclideanSpace ℝ (Fin d)) _ v (X i) =
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (u - v) (X i) :=
          (inner_sub_left _ _ _).symm
        have hpt := (hS i).2.1.2 (hmem i hu) (hmem i hv) hα0 (sub_nonneg.mpr hα1) (by ring)
        dsimp only at hpt
        rw [← hlin] at hpt
        rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, sq_abs, hsub] at hpt
        linarith
      simp only [empiricalRisk_apply, glmLoss_apply, psdSeminormSq_sampleCovMatrix]
      calc
        (n : ℝ)⁻¹ * ∑ i : Fin n,
              ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (α • u + (1 - α) • v) (X i)) (S i).2
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
                (α * ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ u (X i)) (S i).2 +
                (1 - α) * ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ v (X i)) (S i).2 -
                σ * α * (1 - α) / 2 *
                  (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (u - v) (X i)) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsc_i i) ?_
              positivity
        _ = α * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ u (X i)) (S i).2) +
              (1 - α) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ v (X i)) (S i).2) -
              σ * α * (1 - α) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (u - v) (X i)) ^ 2) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
    · intro u hu v hv
      have hsq_i : ∀ i : Fin n,
          (glmLoss ℓ u (S i) - glmLoss ℓ v (S i)) ^ 2 ≤
            L ^ 2 * (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (u - v) (X i)) ^ 2 := fun i ↦ by
        have habs := (hS i).2.2 _ (hmem i hu) _ (hmem i hv)
        have hsub : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u (X i) -
              @inner ℝ (EuclideanSpace ℝ (Fin d)) _ v (X i) =
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (u - v) (X i) :=
          (inner_sub_left _ _ _).symm
        rw [hsub] at habs
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa only [glmLoss_apply, sq_abs, mul_pow] using hsq
      rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin,
        psdSeminormSq_sampleCovMatrix]
      calc
        (n : ℝ)⁻¹ * ∑ i : Fin n, (glmLoss ℓ u (S i) - glmLoss ℓ v (S i)) ^ 2
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
                L ^ 2 * (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (u - v) (X i)) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsq_i i) ?_
              positivity
        _ = L ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (u - v) (X i)) ^ 2) := by
              rw [← Finset.mul_sum]; ring

/-- **Generalized Linear Model local-norm verification (`eq:glm_loss`)**: if `t ↦ ℓ t y` is
`σ`-strongly convex and `L`-Lipschitz on `[-M, M]` for every `y`, and `|⟪w, z.1⟫| ≤ M` holds
`P`-almost surely uniformly over `w ∈ W`, then `glmLoss ℓ` satisfies `HasLocalNormCondition`
with the empirical feature covariance matrix `sampleCovMatrix`. -/
theorem glmLoss_hasLocalNormCondition [MeasurableSpace 𝓨]
    {P : Measure (EuclideanSpace ℝ (Fin d) × 𝓨)} [IsProbabilityMeasure P]
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W)
    {ℓ : ℝ → 𝓨 → ℝ} {σ L M : ℝ} (hn : 1 ≤ n) (hσ : 0 < σ) (hL : 0 < L)
    (h_meas : ∀ w ∈ W, Measurable (fun z : EuclideanSpace ℝ (Fin d) × 𝓨 ↦
      ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) z.2))
    (h_int : ∀ w ∈ W, Integrable (fun z : EuclideanSpace ℝ (Fin d) × 𝓨 ↦
      ℓ (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) z.2) P)
    (h_sq_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × 𝓨 ↦ ‖z.1‖ ^ 2) P)
    (h_inner_bdd : ∀ᵐ z ∂P, ∀ w ∈ W, |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1| ≤ M)
    (h_sc : ∀ y : 𝓨, StrongConvexOn (Icc (-M) M) σ (fun t ↦ ℓ t y))
    (h_lip : ∀ y : 𝓨, ∀ s ∈ Icc (-M) M, ∀ t ∈ Icc (-M) M, |ℓ s y - ℓ t y| ≤ L * |s - t|) :
    HasLocalNormCondition P W (glmLoss ℓ)
      (fun S : Fin n → EuclideanSpace ℝ (Fin d) × 𝓨 ↦ sampleCovMatrix (fun i ↦ (S i).1))
      σ L := by
  refine glmLoss_hasLocalNormCondition_ae (M := M) hW_ne hW_conv hn hσ hL h_meas h_int h_sq_int ?_
  filter_upwards [h_inner_bdd] with z hz
  exact ⟨hz, h_sc z.2, h_lip z.2⟩

end GLM

/-! ### 2. Example 1: Linear Regression with Squared Loss -/

section LinearRegression

variable {d n : ℕ}

/-- Squared loss $f(w, (x, y)) = (y - \langle w, x \rangle)^2$ for linear regression. -/
noncomputable def linRegLoss (w : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (z.2 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) ^ 2

/-- Definitional expansion of `linRegLoss`. -/
theorem linRegLoss_def :
    linRegLoss (d := d) =
      fun w z ↦ (z.2 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) ^ 2 := by rfl

/-- Evaluation of `linRegLoss`. -/
@[simp]
theorem linRegLoss_apply (w : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    linRegLoss w z = (z.2 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) ^ 2 := by rfl

/-- Linear regression with squared loss over the Euclidean ball `Metric.closedBall 0 R`
satisfies `HasLocalNormCondition` with empirical covariance matrix `sampleCovMatrix` and
constants `σ = 2`, `L = 4 * R`, whenever `‖z.1‖ ≤ 1` and `|z.2| ≤ R` hold `P`-almost surely. -/
theorem linReg_hasLocalNormCondition {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsProbabilityMeasure P] {R : ℝ} (hR : 0 < R) (hn : 1 ≤ n)
    (hP_supp : ∀ᵐ z ∂P, ‖z.1‖ ≤ 1 ∧ |z.2| ≤ R) :
    HasLocalNormCondition P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      linRegLoss
      (fun S : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ sampleCovMatrix (fun i ↦ (S i).1))
      2 (4 * R) := by
  let W : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  have hW_ne : W.Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have hW_conv : Convex ℝ W := convex_closedBall 0 R
  have h_cont : ∀ w : EuclideanSpace ℝ (Fin d), Continuous (fun z ↦ linRegLoss w z) :=
    fun w ↦ (continuous_snd.sub (continuous_const.inner continuous_fst)).pow 2
  have h_meas : ∀ w ∈ W, Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (z.2 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) ^ 2) := fun w _ ↦
    (h_cont w).measurable
  have h_sq_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖z.1‖ ^ 2) P := by
    refine Integrable.of_bound
      ((continuous_norm.comp continuous_fst).pow 2).aestronglyMeasurable 1 ?_
    filter_upwards [hP_supp] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hz1 : ‖z.1‖ ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz.1 2
    linarith
  have h_int : ∀ w ∈ W, Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (z.2 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) ^ 2) P := fun w hw ↦ by
    have hw_norm : ‖w‖ ≤ R := by simpa [W, Metric.mem_closedBall, dist_zero_right] using hw
    refine Integrable.of_bound (h_cont w).aestronglyMeasurable (4 * R ^ 2) ?_
    filter_upwards [hP_supp] with z hz
    have hcs : |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1| ≤ R := by
      refine (abs_real_inner_le_norm w z.1).trans ?_
      calc
        ‖w‖ * ‖z.1‖ ≤ R * 1 := mul_le_mul hw_norm hz.1 (norm_nonneg _) hR.le
        _ = R := mul_one R
    have hdiff : |z.2 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1| ≤ 2 * R := by
      calc
        |z.2 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1|
            ≤ |z.2| + |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1| := abs_sub _ _
        _ ≤ R + R := add_le_add hz.2 hcs
        _ = 2 * R := by ring
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      (z.2 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1) ^ 2
          = |z.2 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      _ = 4 * R ^ 2 := by ring
  have h_ae : ∀ᵐ z ∂P,
      (∀ w ∈ W, |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1| ≤ R) ∧
      StrongConvexOn (Icc (-R) R) 2 (fun t ↦ (z.2 - t) ^ 2) ∧
      ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
        |(z.2 - s) ^ 2 - (z.2 - t) ^ 2| ≤ (4 * R) * |s - t| := by
    filter_upwards [hP_supp] with z hz
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have hw_norm : ‖w‖ ≤ R := by simpa [W, Metric.mem_closedBall, dist_zero_right] using hw
      refine (abs_real_inner_le_norm w z.1).trans ?_
      calc
        ‖w‖ * ‖z.1‖ ≤ R * 1 := mul_le_mul hw_norm hz.1 (norm_nonneg _) hR.le
        _ = R := mul_one R
    · refine ⟨convex_Icc (-R) R, fun s _ t _ a b _ _ hab ↦ ?_⟩
      have hb : b = 1 - a := by linarith
      dsimp only
      rw [hb]
      simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
      linarith [show (z.2 - (a * s + (1 - a) * t)) ^ 2 =
        a * (z.2 - s) ^ 2 + (1 - a) * (z.2 - t) ^ 2 - a * (1 - a) * (s - t) ^ 2 by ring]
    · intro s hs t ht
      have hs_abs : |s| ≤ R := abs_le.mpr hs
      have ht_abs : |t| ≤ R := abs_le.mpr ht
      have hfac : (z.2 - s) ^ 2 - (z.2 - t) ^ 2 = (2 * z.2 - s - t) * (t - s) := by ring
      have hcoef : |2 * z.2 - s - t| ≤ 4 * R := by
        calc
          |2 * z.2 - s - t| = |2 * z.2 + (-s - t)| := by ring_nf
          _ ≤ |2 * z.2| + |-s - t| := abs_add_le _ _
          _ ≤ 2 * |z.2| + (|s| + |t|) := by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
            gcongr
            exact (abs_sub (-s) t).trans_eq (by rw [abs_neg])
          _ ≤ 2 * R + (R + R) := by linarith [hz.2, hs_abs, ht_abs]
          _ = 4 * R := by ring
      rw [hfac, abs_mul, abs_sub_comm t s]
      exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  change HasLocalNormCondition P W (glmLoss (fun t y ↦ (y - t) ^ 2))
    (fun S ↦ sampleCovMatrix (fun i ↦ (S i).1)) 2 (4 * R)
  exact glmLoss_hasLocalNormCondition_ae hW_ne hW_conv hn (by norm_num) (by positivity)
    h_meas h_int h_sq_int h_ae

/-- **Example 1 (Linear regression with squared loss)**: for any compact ball
`Metric.closedBall 0 R` with `R > 0`, `1 ≤ n`, and `δ ∈ (0, 1)`, with probability at least
`1 - δ` over `S ~ P^⊗n`, every ERM `wHat` satisfies
`F(wHat) - F(w) ≤ 8 * excessRiskCoeff * R ^ 2 * (d + log(1 / δ)) / n` for all
`w ∈ Metric.closedBall 0 R` (and in particular against any population risk minimizer `wStar`). -/
theorem linReg_excessRisk_high_prob_bound {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsProbabilityMeasure P] {R : ℝ} (hR : 0 < R) (hn : 1 ≤ n)
    (hP_supp : ∀ᵐ z ∂P, ‖z.1‖ ≤ 1 ∧ |z.2| ≤ R) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ E : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ), MeasurableSet E ∧
      1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) E ∧
      ∀ S ∈ E, ∀ wHat : EuclideanSpace ℝ (Fin d),
        IsERM linRegLoss (Metric.closedBall 0 R) S wHat →
        ∀ w ∈ Metric.closedBall 0 R,
          ProbabilityTheory.populationRisk P linRegLoss wHat -
            ProbabilityTheory.populationRisk P linRegLoss w ≤
              8 * excessRiskCoeff * R ^ 2 * ((d : ℝ) + Real.log (1 / δ)) / n := by
  have hcond := linReg_hasLocalNormCondition hR hn hP_supp
  obtain ⟨wStar, hmin⟩ :=
    exists_isPopMinimizer_of_isCompact (isCompact_closedBall 0 R) hcond
  obtain ⟨E, hE_meas, hE_ge, hE_bound⟩ :=
    excessRisk_high_prob_bound (isCompact_closedBall 0 R) hcond hmin hδ0 hδ1
  refine ⟨E, hE_meas, hE_ge, fun S hSE wHat herm w hw ↦ ?_⟩
  have hstep := (sub_le_sub_left ((isPopMinimizer_iff.mp hmin).2 w hw) _).trans
    (hE_bound S hSE wHat herm)
  refine hstep.trans_eq ?_
  ring

end LinearRegression

/-! ### 3. Example 2: Logistic Regression (`ex:logreg`, `eq:logisticregression`) -/

section LogisticRegression

/-- Scalar logistic link loss `log1pExp t = log (1 + exp t)`. -/
noncomputable def log1pExp (t : ℝ) : ℝ := Real.log (1 + Real.exp t)

/-- Definitional expansion of `log1pExp`. -/
theorem log1pExp_def : log1pExp = fun t ↦ Real.log (1 + Real.exp t) := by rfl

/-- Evaluation of `log1pExp`. -/
@[simp]
theorem log1pExp_apply (t : ℝ) : log1pExp t = Real.log (1 + Real.exp t) := by rfl

private lemma hasDerivAt_log1pExp (t : ℝ) :
    HasDerivAt log1pExp (Real.exp t / (1 + Real.exp t)) t := by
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  simpa [log1pExp_def] using ((Real.hasDerivAt_exp t).const_add 1).log hpos

private lemma hasDerivAt_sigmoid (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp u / (1 + Real.exp u))
      (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  convert (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1) hpos using 1
  ring

/-- `log1pExp` is globally `1`-Lipschitz on `ℝ`. -/
theorem log1pExp_lipschitz (s t : ℝ) : |log1pExp s - log1pExp t| ≤ 1 * |s - t| := by
  have hdiff : Differentiable ℝ log1pExp := fun u ↦ (hasDerivAt_log1pExp u).differentiableAt
  have hbound : ∀ u ∈ (Set.univ : Set ℝ), ‖deriv log1pExp u‖ ≤ 1 := fun u _ ↦ by
    rw [(hasDerivAt_log1pExp u).deriv, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.exp_pos u).le (by positivity))]
    exact div_le_one_of_le₀ (by linarith [Real.exp_pos u]) (by positivity)
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hdiff u) hbound
      (Set.mem_univ t) (Set.mem_univ s)

/-- Sharp strong convexity of `log1pExp` on `[-M, M]` for `0 ≤ M`: the second derivative
`u ↦ exp u / (1 + exp u) ^ 2` attains its minimum on `[-M, M]` at the endpoints `±M`, giving
sharp modulus `exp (-M) / (1 + exp (-M)) ^ 2`. -/
theorem log1pExp_strongConvexOn {M : ℝ} (hM : 0 ≤ M) :
    StrongConvexOn (Icc (-M) M) (Real.exp (-M) / (1 + Real.exp (-M)) ^ 2) log1pExp := by
  rcases hM.eq_or_lt with rfl | _
  · refine ⟨convex_Icc (-0) 0, fun u hu v hv a b _ _ hab ↦ ?_⟩
    have hu0 : u = 0 := by linarith [hu.1, hu.2]
    have hv0 : v = 0 := by linarith [hv.1, hv.2]
    subst hu0 hv0
    simp only [smul_eq_mul, mul_zero, add_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero]
    rw [← add_mul, hab, one_mul]
  let m : ℝ := Real.exp (-M) / (1 + Real.exp (-M)) ^ 2
  let g : ℝ → ℝ := fun t ↦ log1pExp t - m / 2 * t ^ 2
  have hg_hasDeriv : ∀ t : ℝ, HasDerivAt g (Real.exp t / (1 + Real.exp t) - m * t) t :=
    fun t ↦ by
      refine (hasDerivAt_log1pExp t).sub ?_
      convert ((hasDerivAt_pow 2 t).const_mul (m / 2)) using 1
      ring
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg_hasDeriv t).differentiableAt
  have hg'_eq : deriv g = fun t ↦ Real.exp t / (1 + Real.exp t) - m * t :=
    funext fun t ↦ (hg_hasDeriv t).deriv
  have hg'_hasDeriv : ∀ t : ℝ,
      HasDerivAt (deriv g) (Real.exp t / (1 + Real.exp t) ^ 2 - m) t := fun t ↦ by
    rw [hg'_eq]
    convert (hasDerivAt_sigmoid t).fun_sub ((hasDerivAt_id' t).const_mul m) using 1
    ring
  have hg'_diff : Differentiable ℝ (deriv g) := fun t ↦ (hg'_hasDeriv t).differentiableAt
  have hg_conv : ConvexOn ℝ (Icc (-M) M) g := by
    refine convexOn_of_deriv2_nonneg' (convex_Icc (-M) M) hg_diff.differentiableOn
      hg'_diff.differentiableOn fun t ht ↦ ?_
    rw [Function.iterate_succ_apply', Function.iterate_one, (hg'_hasDeriv t).deriv]
    have hm_le : m ≤ Real.exp t / (1 + Real.exp t) ^ 2 := by
      dsimp only [m]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hexpM : Real.exp M ≠ 0 := Real.exp_ne_zero M
      have h1 : 0 ≤ Real.exp M - Real.exp t := sub_nonneg.mpr (Real.exp_le_exp.mpr ht.2)
      have h2 : 0 ≤ Real.exp (M + t) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith [ht.1]))
      have hprod : 0 ≤ (Real.exp M - Real.exp t) * (Real.exp (M + t) - 1) / Real.exp M ^ 2 :=
        div_nonneg (mul_nonneg h1 h2) (sq_nonneg _)
      have hid : Real.exp t * (1 + Real.exp (-M)) ^ 2 - Real.exp (-M) * (1 + Real.exp t) ^ 2 =
          (Real.exp M - Real.exp t) * (Real.exp (M + t) - 1) / Real.exp M ^ 2 := by
        rw [Real.exp_neg, Real.exp_add]
        field_simp [hexpM]
        ring
      linarith [hprod, hid]
    linarith
  rw [strongConvexOn_iff_convex]
  simpa only [g, Real.norm_eq_abs, sq_abs] using hg_conv

/-- Global lower-bound modulus for `log1pExp` on `[-M, M]` (`0 ≤ M`): since
`exp (-M) / (1 + exp (-M)) ^ 2 ≥ exp (-M) / 4`, `log1pExp` is `(exp (-M) / 4)`-strongly convex
on `[-M, M]`. Note that Example `ex:logreg` states `σ = exp (-B * R)`, whereas the sharp strong
convexity modulus on `[-B * R, B * R]` is `exp (-B * R) / (1 + exp (-B * R)) ^ 2` (at most a
factor of `4` smaller). -/
theorem log1pExp_strongConvexOn_quarter {M : ℝ} (hM : 0 ≤ M) :
    StrongConvexOn (Icc (-M) M) (Real.exp (-M) / 4) log1pExp := by
  have hexp_le : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM)
  have hden_le : (1 + Real.exp (-M)) ^ 2 ≤ 4 := by
    have hnn : 0 ≤ 1 + Real.exp (-M) := by positivity
    nlinarith
  have hmod : Real.exp (-M) / 4 ≤ Real.exp (-M) / (1 + Real.exp (-M)) ^ 2 :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_le
  exact (log1pExp_strongConvexOn hM).mono hmod

/-- Logistic regression loss $f(w, (x, y)) = \log(1 + e^{-y \langle w, x \rangle})$. -/
noncomputable def logregLoss {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  Real.log (1 + Real.exp (-z.2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1))

/-- Definitional expansion of `logregLoss`. -/
theorem logregLoss_def {d : ℕ} :
    logregLoss (d := d) =
      fun w z ↦ Real.log (1 + Real.exp (-z.2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1)) := by
  rfl

/-- Evaluation of `logregLoss`. -/
@[simp]
theorem logregLoss_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    logregLoss w z =
      Real.log (1 + Real.exp (-z.2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1)) := by rfl

/-- Pointwise bound on `logregLoss` when `z.2 ∈ {-1, 1}`:
`|logregLoss w z| ≤ log (1 + exp (‖w‖ * ‖z.1‖))`. -/
theorem abs_logregLoss_le {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    {z : EuclideanSpace ℝ (Fin d) × ℝ} (hz2 : z.2 = -1 ∨ z.2 = 1) :
    |logregLoss w z| ≤ Real.log (1 + Real.exp (‖w‖ * ‖z.1‖)) := by
  have hinner : |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1| ≤ ‖w‖ * ‖z.1‖ :=
    abs_real_inner_le_norm w z.1
  have hy_abs : |-z.2| = 1 := by
    rcases hz2 with hy | hy <;> simp [hy]
  have harg : -z.2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1 ≤ ‖w‖ * ‖z.1‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hy_abs, one_mul]
    exact hinner
  have hpos : 0 < logregLoss w z := by
    rw [logregLoss_apply]
    exact Real.log_pos (by linarith [Real.exp_pos (-z.2 * @inner ℝ _ _ w z.1)])
  rw [abs_of_pos hpos, logregLoss_apply]
  exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr harg])

private lemma continuous_logregLoss {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ logregLoss w z) := by
  have hinner : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      1 + Real.exp (-z.2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1)) :=
    continuous_const.add
      (Real.continuous_exp.comp (continuous_snd.neg.mul (continuous_const.inner continuous_fst)))
  simpa only [logregLoss_def] using
    hinner.log (fun z ↦ ne_of_gt (by positivity :
      0 < 1 + Real.exp (-z.2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1)))

/-- Integrability of `z ↦ logregLoss w z` under `P` for `w ∈ Metric.closedBall 0 B` whenever
`‖z.1‖ ≤ R` and `z.2 ∈ {-1, 1}` hold `P`-almost surely. -/
theorem integrable_logregLoss {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsProbabilityMeasure P] {B R : ℝ} (hP_supp : ∀ᵐ z ∂P, ‖z.1‖ ≤ R ∧ (z.2 = -1 ∨ z.2 = 1))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.closedBall 0 B) :
    Integrable (fun z ↦ logregLoss w z) P := by
  refine Integrable.of_bound (continuous_logregLoss w).aestronglyMeasurable
    (Real.log (1 + Real.exp (B * R))) ?_
  have hw_norm : ‖w‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hB : 0 ≤ B := (norm_nonneg w).trans hw_norm
  filter_upwards [hP_supp] with z hz
  rw [Real.norm_eq_abs]
  refine (abs_logregLoss_le w hz.2).trans (Real.log_le_log (by positivity) ?_)
  linarith [Real.exp_le_exp.mpr (mul_le_mul hw_norm hz.1 (norm_nonneg _) hB)]

private theorem logreg_hasLocalNormCondition_of_strongConvex {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {B R σ : ℝ} (hB : 0 < B) (hn : 1 ≤ n) (hσ : 0 < σ)
    (hsc : StrongConvexOn (Icc (-(B * R)) (B * R)) σ log1pExp)
    (hP_supp : ∀ᵐ z ∂P, ‖z.1‖ ≤ R ∧ (z.2 = -1 ∨ z.2 = 1)) :
    HasLocalNormCondition P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B)
      logregLoss
      (fun S : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ sampleCovMatrix (fun i ↦ (S i).1))
      σ 1 := by
  let W : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 B
  let M : ℝ := B * R
  have hW_ne : W.Nonempty := ⟨0, Metric.mem_closedBall_self hB.le⟩
  have hW_conv : Convex ℝ W := convex_closedBall 0 B
  have h_meas : ∀ w ∈ W, Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      log1pExp (-z.2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1)) := fun w _ ↦
    (continuous_logregLoss w).measurable
  have h_int : ∀ w ∈ W, Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      log1pExp (-z.2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1)) P := fun w hw ↦
    integrable_logregLoss hP_supp hw
  have h_sq_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖z.1‖ ^ 2) P := by
    refine Integrable.of_bound
      ((continuous_norm.comp continuous_fst).pow 2).aestronglyMeasurable (R ^ 2) ?_
    filter_upwards [hP_supp] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz.1 2
  have h_ae : ∀ᵐ z ∂P,
      (∀ w ∈ W, |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ w z.1| ≤ M) ∧
      StrongConvexOn (Icc (-M) M) σ (fun t ↦ log1pExp (-z.2 * t)) ∧
      ∀ s ∈ Icc (-M) M, ∀ t ∈ Icc (-M) M,
        |log1pExp (-z.2 * s) - log1pExp (-z.2 * t)| ≤ 1 * |s - t| := by
    filter_upwards [hP_supp] with z hz
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have hw_norm : ‖w‖ ≤ B := by simpa [W, Metric.mem_closedBall, dist_zero_right] using hw
      exact (abs_real_inner_le_norm w z.1).trans (mul_le_mul hw_norm hz.1 (norm_nonneg _) hB.le)
    · refine ⟨convex_Icc (-M) M, fun u hu v hv a b ha hb hab ↦ ?_⟩
      have hsign : -z.2 = 1 ∨ -z.2 = -1 := by
        rcases hz.2 with hy | hy
        · left; linarith
        · right; linarith
      have hmem_sign : ∀ {x : ℝ}, x ∈ Icc (-M) M → -z.2 * x ∈ Icc (-M) M := fun {x} hx ↦ by
        rcases hsign with hs | hs <;> rw [hs]
        · simpa using hx
        · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hsc_uv := hsc.2 (hmem_sign hu) (hmem_sign hv) ha hb hab
      dsimp only at hsc_uv ⊢
      have harg : -z.2 * (a • u + b • v) = a • (-z.2 * u) + b • (-z.2 * v) := by
        simp only [smul_eq_mul]; ring
      have hnorm_sq : ‖-z.2 * u - -z.2 * v‖ ^ 2 = ‖u - v‖ ^ 2 := by
        have hsq : (-z.2) ^ 2 = 1 := by
          rcases hsign with hs | hs <;> simp [hs]
        simp only [Real.norm_eq_abs, sq_abs]
        calc
          (-z.2 * u - -z.2 * v) ^ 2 = (-z.2) ^ 2 * (u - v) ^ 2 := by ring
          _ = (u - v) ^ 2 := by rw [hsq, one_mul]
      rw [harg, ← hnorm_sq]
      exact hsc_uv
    · intro s _ t _
      have hy_abs : |-z.2| = 1 := by
        rcases hz.2 with hy | hy <;> simp [hy]
      calc
        |log1pExp (-z.2 * s) - log1pExp (-z.2 * t)|
            ≤ 1 * |(-z.2 * s) - (-z.2 * t)| := log1pExp_lipschitz _ _
        _ = |-z.2| * |s - t| := by rw [← mul_sub, abs_mul, one_mul]
        _ = 1 * |s - t| := by rw [hy_abs]
  change HasLocalNormCondition P W (glmLoss (fun t y ↦ log1pExp (-y * t)))
    (fun S ↦ sampleCovMatrix (fun i ↦ (S i).1)) σ 1
  exact glmLoss_hasLocalNormCondition_ae hW_ne hW_conv hn hσ one_pos h_meas h_int h_sq_int h_ae

/-- **Example `ex:logreg` (sharp modulus)**: logistic regression over `Metric.closedBall 0 B`
satisfies `HasLocalNormCondition` with empirical covariance matrix `sampleCovMatrix`,
sharp strong convexity modulus `exp (-B * R) / (1 + exp (-B * R)) ^ 2`, and `L = 1`. -/
theorem logreg_hasLocalNormCondition_sharp {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {B R : ℝ} (hB : 0 < B) (hR : 0 < R) (hn : 1 ≤ n)
    (hP_supp : ∀ᵐ z ∂P, ‖z.1‖ ≤ R ∧ (z.2 = -1 ∨ z.2 = 1)) :
    HasLocalNormCondition P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B)
      logregLoss
      (fun S : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ sampleCovMatrix (fun i ↦ (S i).1))
      (Real.exp (-B * R) / (1 + Real.exp (-B * R)) ^ 2) 1 := by
  have hBR : 0 ≤ B * R := mul_nonneg hB.le hR.le
  have hσ : 0 < Real.exp (-B * R) / (1 + Real.exp (-B * R)) ^ 2 := by positivity
  have hsc : StrongConvexOn (Icc (-(B * R)) (B * R))
      (Real.exp (-B * R) / (1 + Real.exp (-B * R)) ^ 2) log1pExp := by
    simpa only [neg_mul] using log1pExp_strongConvexOn hBR
  exact logreg_hasLocalNormCondition_of_strongConvex hB hn hσ hsc hP_supp

/-- **Example `ex:logreg` (global `1/4` lower-bound modulus)**: logistic regression over
`Metric.closedBall 0 B` satisfies `HasLocalNormCondition` with empirical covariance matrix
`sampleCovMatrix`, strong convexity modulus `exp (-B * R) / 4`, and `L = 1`.
(Note: `ex:logreg` states `σ = exp (-B * R)`, whereas the sharp strong convexity modulus of
`u ↦ log (1 + exp u)` on `[-B * R, B * R]` is `exp (-B * R) / (1 + exp (-B * R)) ^ 2 ≥
exp (-B * R) / 4`.) -/
theorem logreg_hasLocalNormCondition {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {B R : ℝ} (hB : 0 < B) (hR : 0 < R) (hn : 1 ≤ n)
    (hP_supp : ∀ᵐ z ∂P, ‖z.1‖ ≤ R ∧ (z.2 = -1 ∨ z.2 = 1)) :
    HasLocalNormCondition P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B)
      logregLoss
      (fun S : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ sampleCovMatrix (fun i ↦ (S i).1))
      (Real.exp (-B * R) / 4) 1 := by
  have hBR : 0 ≤ B * R := mul_nonneg hB.le hR.le
  have hσ : 0 < Real.exp (-B * R) / 4 := by positivity
  have hsc : StrongConvexOn (Icc (-(B * R)) (B * R)) (Real.exp (-B * R) / 4) log1pExp := by
    simpa only [neg_mul] using log1pExp_strongConvexOn_quarter hBR
  exact logreg_hasLocalNormCondition_of_strongConvex hB hn hσ hsc hP_supp

/-- **Example `ex:logreg`, equation `eq:logisticregression` (sharp modulus)**: high-probability
excess risk bound for logistic regression using the sharp strong convexity modulus
`exp (-B * R) / (1 + exp (-B * R)) ^ 2`. -/
theorem logreg_excessRisk_high_prob_bound_sharp {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {B R : ℝ} (hB : 0 < B) (hR : 0 < R) (hn : 1 ≤ n)
    (hP_supp : ∀ᵐ z ∂P, ‖z.1‖ ≤ R ∧ (z.2 = -1 ∨ z.2 = 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ E : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ), MeasurableSet E ∧
      1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) E ∧
      ∀ S ∈ E, ∀ wHat : EuclideanSpace ℝ (Fin d),
        IsERM logregLoss (Metric.closedBall 0 B) S wHat →
        ∀ w ∈ Metric.closedBall 0 B,
          ProbabilityTheory.populationRisk P logregLoss wHat -
            ProbabilityTheory.populationRisk P logregLoss w ≤
              (1 + Real.exp (-B * R)) ^ 2 * excessRiskCoeff * Real.exp (B * R) *
                ((d : ℝ) + Real.log (1 / δ)) / n := by
  have hcond := logreg_hasLocalNormCondition_sharp hB hR hn hP_supp
  obtain ⟨wStar, hmin⟩ :=
    exists_isPopMinimizer_of_isCompact (isCompact_closedBall 0 B) hcond
  obtain ⟨E, hE_meas, hE_ge, hE_bound⟩ :=
    excessRisk_high_prob_bound (isCompact_closedBall 0 B) hcond hmin hδ0 hδ1
  refine ⟨E, hE_meas, hE_ge, fun S hSE wHat herm w hw ↦ ?_⟩
  have hstep := (sub_le_sub_left ((isPopMinimizer_iff.mp hmin).2 w hw) _).trans
    (hE_bound S hSE wHat herm)
  refine hstep.trans_eq ?_
  have hexp : Real.exp (-B * R) ≠ 0 := Real.exp_ne_zero _
  have hinv : (Real.exp (-B * R))⁻¹ = Real.exp (B * R) := by
    rw [← Real.exp_neg]; congr 1; ring
  calc
    excessRiskCoeff * 1 ^ 2 * ((d : ℝ) + Real.log (1 / δ)) /
          (Real.exp (-B * R) / (1 + Real.exp (-B * R)) ^ 2 * n)
        = (1 + Real.exp (-B * R)) ^ 2 * excessRiskCoeff * (Real.exp (-B * R))⁻¹ *
            ((d : ℝ) + Real.log (1 / δ)) / n := by
          field_simp [hexp]
    _ = (1 + Real.exp (-B * R)) ^ 2 * excessRiskCoeff * Real.exp (B * R) *
          ((d : ℝ) + Real.log (1 / δ)) / n := by rw [hinv]

/-- **Example `ex:logreg`, equation `eq:logisticregression`**: for `0 < B`, `0 < R`, `1 ≤ n`, and
`δ ∈ (0, 1)`, with probability at least `1 - δ` over `S ~ P^⊗n`, every logistic regression ERM
`wHat` over `Metric.closedBall 0 B` satisfies
`F(wHat) - F(w) ≤ (4 * excessRiskCoeff) * exp (B * R) * (d + log (1 / δ)) / n` for all
`w ∈ Metric.closedBall 0 B`. (Using `σ = exp (-B * R) / 4`, which corrects the missing
`(1 + exp (-B * R)) ^ 2 ≤ 4` denominator in `ex:logreg`.) -/
theorem logreg_excessRisk_high_prob_bound {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {B R : ℝ} (hB : 0 < B) (hR : 0 < R) (hn : 1 ≤ n)
    (hP_supp : ∀ᵐ z ∂P, ‖z.1‖ ≤ R ∧ (z.2 = -1 ∨ z.2 = 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ E : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ), MeasurableSet E ∧
      1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) E ∧
      ∀ S ∈ E, ∀ wHat : EuclideanSpace ℝ (Fin d),
        IsERM logregLoss (Metric.closedBall 0 B) S wHat →
        ∀ w ∈ Metric.closedBall 0 B,
          ProbabilityTheory.populationRisk P logregLoss wHat -
            ProbabilityTheory.populationRisk P logregLoss w ≤
              (4 * excessRiskCoeff) * Real.exp (B * R) *
                ((d : ℝ) + Real.log (1 / δ)) / n := by
  have hcond := logreg_hasLocalNormCondition hB hR hn hP_supp
  obtain ⟨wStar, hmin⟩ :=
    exists_isPopMinimizer_of_isCompact (isCompact_closedBall 0 B) hcond
  obtain ⟨E, hE_meas, hE_ge, hE_bound⟩ :=
    excessRisk_high_prob_bound (isCompact_closedBall 0 B) hcond hmin hδ0 hδ1
  refine ⟨E, hE_meas, hE_ge, fun S hSE wHat herm w hw ↦ ?_⟩
  have hstep := (sub_le_sub_left ((isPopMinimizer_iff.mp hmin).2 w hw) _).trans
    (hE_bound S hSE wHat herm)
  refine hstep.trans_eq ?_
  have hexp : Real.exp (-B * R) ≠ 0 := Real.exp_ne_zero _
  have hinv : (Real.exp (-B * R))⁻¹ = Real.exp (B * R) := by
    rw [← Real.exp_neg]; congr 1; ring
  calc
    excessRiskCoeff * 1 ^ 2 * ((d : ℝ) + Real.log (1 / δ)) /
          (Real.exp (-B * R) / 4 * n)
        = (4 * excessRiskCoeff) * (Real.exp (-B * R))⁻¹ *
            ((d : ℝ) + Real.log (1 / δ)) / n := by
          field_simp [hexp]
    _ = (4 * excessRiskCoeff) * Real.exp (B * R) *
          ((d : ℝ) + Real.log (1 / δ)) / n := by rw [hinv]

end LogisticRegression

end Papers.arxiv_2302_10726

end
