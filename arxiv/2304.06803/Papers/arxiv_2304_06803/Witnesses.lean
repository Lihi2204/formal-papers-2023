module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Burroni, Justin Domke, Daniel
   Sheldon, "Sample Average Approximation for Black-Box VI", arXiv:2304.06803 (v2),
   https://arxiv.org/abs/2304.06803v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2304_06803.Defs
public import Papers.arxiv_2304_06803.ELBOAndSAA
public import Papers.arxiv_2304_06803.GaussianFamilies
public import Papers.arxiv_2304_06803.GaussianUnboundedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2304_06803.GradientEstimators
import TauCeti.Probability.Moments.Variance

/-!
# Unconditional Non-Vacuity Witnesses for Black-Box VI

Unconditional intended-domain joint-hypothesis witnesses across `ELBOAndSAA.lean`,
`GaussianFamilies.lean`, and `GaussianUnboundedness.lean` (together with strong Wolfe secant
curvature positivity from `GradientEstimators.lean`).

## Main declarations

* `Papers.arxiv_2304_06803.elbo_kl_gaussianLocation_witness`: 1D Gaussian location VI witness
  for the ELBO–KL identity, Gibbs upper bound, exact-posterior attainment, KL-minimization
  equivalence, `variationalELBO` bridge, entropy decomposition, and reparameterization identities.
* `Papers.arxiv_2304_06803.strongWolfeAscent_gaussianLocation_witness`: 1D Gaussian location VI
  witness for strong Wolfe ascent existence, concrete step verification, and L-BFGS secant
  curvature positivity.
* `Papers.arxiv_2304_06803.makMortonWood_gaussianLocation_joint_witness`: joint $n$-sample
  1D Gaussian location VI witness for SAA unbiasedness, exact $O(1/n)$ variance, variance upper
  bound, and the Mak–Morton–Wood (1999) sandwich and sample-size monotonicity inequalities.
* `Papers.arxiv_2304_06803.gaussianFamilies_gradientEquivalence_witness`: 2D diagonal and
  `softplus`-Cholesky dense Gaussian witness for closed-form entropy, smoothness of
  `softplusCholesky`, non-vacuous Fréchet derivative equivalence between naïve and
  closed-form-entropy SAA estimators, surjectivity onto $\mathcal{L}_+^2$, and unboundedness above
  with extended-real supremum $\top$ when $1 = n < d = 2$.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2304_06803

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix.Norms.Elementwise NNReal
  RealInnerProductSpace

section GaussianLocationHelpers

private lemma gaussianReal_one_map (μ : ℝ) : gaussianReal μ 1 =
    (gaussianReal 0 1).map (fun ε ↦ μ + ε) := by rw [gaussianReal_map_const_add, zero_add]

private lemma log_gaussianPDFReal_one (m z : ℝ) :
    Real.log (gaussianPDFReal m 1 z) = -Real.log √(2 * π) - (z - m) ^ 2 / 2 := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring

private lemma gaussianLocation_logDiff_eq (μ z : ℝ) : Real.log (gaussianPDFReal 0 1 z) -
    Real.log (gaussianPDFReal μ 1 z) = -z ^ 2 / 2 + (z - μ) ^ 2 / 2 := by
  rw [log_gaussianPDFReal_one 0 z, log_gaussianPDFReal_one μ z, sub_zero]; ring

private lemma gaussianLocation_logWeight_eq (μ ε : ℝ) :
    logWeight (gaussianPDFReal 0 1) (fun m z ↦ gaussianPDFReal m 1 z) (fun m x ↦ m + x) μ ε =
      -(μ + ε) ^ 2 / 2 + ε ^ 2 / 2 := by
  simp only [logWeight_apply]; rw [gaussianLocation_logDiff_eq μ (μ + ε), add_sub_cancel_left]

private lemma gaussianLocation_logWeight_lin (μ ε : ℝ) :
    logWeight (gaussianPDFReal 0 1) (fun m z ↦ gaussianPDFReal m 1 z) (fun m x ↦ m + x) μ ε =
      -μ ^ 2 / 2 + -μ * ε := by rw [gaussianLocation_logWeight_eq]; ring

private lemma gaussianLocation_memLp_id (μ : ℝ) : MemLp (fun z : ℝ ↦ z) 2 (gaussianReal μ 1) := by
  rw [gaussianReal_one_map μ]; exact (memLp_map_measure_iff
    (measurable_id (α := ℝ)).aestronglyMeasurable (measurable_const_add μ).aemeasurable).mpr
    ((memLp_const μ).add (memLp_id_gaussianReal 2))

private lemma gaussianLocation_memLp_sq (μ : ℝ) : MemLp (fun z : ℝ ↦ z ^ 2) 1 (gaussianReal μ 1) :=
  by simpa [sq] using (gaussianLocation_memLp_id μ).fun_mul (gaussianLocation_memLp_id μ)

private lemma gaussianLocation_integrable_log_joint (μ : ℝ) :
    Integrable (fun z : ℝ ↦ Real.log (gaussianPDFReal 0 1 z)) (gaussianReal μ 1) := by
  rw [show (fun z : ℝ ↦ Real.log (gaussianPDFReal 0 1 z)) = fun z ↦ -Real.log √(2 * π) -
    z ^ 2 / 2 from funext fun z ↦ by rw [log_gaussianPDFReal_one, sub_zero]]
  exact (integrable_const _).sub
    ((memLp_one_iff_integrable.mp (gaussianLocation_memLp_sq μ)).div_const 2)

private lemma gaussianLocation_integrable_log_approx (μ : ℝ) :
    Integrable (fun z : ℝ ↦ Real.log (gaussianPDFReal μ 1 z)) (gaussianReal μ 1) := by
  rw [show (fun z : ℝ ↦ Real.log (gaussianPDFReal μ 1 z)) = fun z ↦
    (-Real.log √(2 * π) - μ ^ 2 / 2) + μ * z - z ^ 2 / 2 from
      funext fun z ↦ by rw [log_gaussianPDFReal_one]; ring]
  exact ((integrable_const _).add (((gaussianLocation_memLp_id μ).integrable one_le_two).const_mul
    μ)).sub ((memLp_one_iff_integrable.mp (gaussianLocation_memLp_sq μ)).div_const 2)

private lemma gaussianLocation_integrable_logDiff (μ : ℝ) : Integrable (fun z : ℝ ↦
    Real.log (gaussianPDFReal 0 1 z) - Real.log (gaussianPDFReal μ 1 z)) (gaussianReal μ 1) :=
  (gaussianLocation_integrable_log_joint μ).sub (gaussianLocation_integrable_log_approx μ)

private lemma gaussianLocation_integrable_reparam {f : ℝ → ℝ} (μ : ℝ)
    (hf : Integrable f (gaussianReal μ 1)) : Integrable (fun ε ↦ f (μ + ε)) (gaussianReal 0 1) := by
  rw [gaussianReal_one_map μ] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_const_add μ).aemeasurable).mp hf

private lemma gaussianLocation_elbo_eq (μ : ℝ) : elbo (fun m ↦ gaussianReal m 1)
    (gaussianPDFReal 0 1) (fun m z ↦ gaussianPDFReal m 1 z) μ = -μ ^ 2 / 2 := by
  have hint_ε : Integrable (fun ε : ℝ ↦ ε) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  rw [elbo_eq_integral_logWeight_reparam (q := fun m ↦ gaussianReal m 1) (qBase := gaussianReal 0 1)
    (p := gaussianPDFReal 0 1) (qDens := fun m z ↦ gaussianPDFReal m 1 z)
    (reparam := fun m x ↦ m + x) (θ := μ) (gaussianReal_one_map μ)
    (measurable_const_add μ).aemeasurable
    (gaussianLocation_integrable_logDiff μ).aestronglyMeasurable,
    show logWeight (gaussianPDFReal 0 1) (fun m z ↦ gaussianPDFReal m 1 z) (fun m x ↦ m + x) μ =
      fun ε ↦ -μ ^ 2 / 2 + -μ * ε from funext (gaussianLocation_logWeight_lin μ),
    integral_add (integrable_const _) (hint_ε.const_mul (-μ)), integral_const, integral_const_mul,
    integral_id_gaussianReal, mul_zero, add_zero, probReal_univ, smul_eq_mul, one_mul]

private lemma integrable_avg_sq_pi (m : ℕ) : Integrable (fun η : Fin m → ℝ ↦
    (-((m : ℝ)⁻¹ * ∑ i : Fin m, η i)) ^ 2 / 2) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hs : MemLp (fun η : Fin m → ℝ ↦ ∑ i : Fin m, η i) 2
      (Measure.pi fun _ ↦ gaussianReal 0 1) := (memLp_finsetSum' Finset.univ fun i _ ↦
    (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i)).ae_eq
    (ae_of_all _ fun η ↦ Finset.sum_apply η Finset.univ fun i (x : Fin m → ℝ) ↦ x i)
  simpa only [sq, Pi.neg_apply] using (memLp_one_iff_integrable.mp
    ((hs.const_mul (m : ℝ)⁻¹).neg.fun_mul (hs.const_mul (m : ℝ)⁻¹).neg)).div_const 2

private lemma softplus_log_exp_one_sub_one : Real.softplus (Real.log (Real.exp 1 - 1)) = 1 := by
  rw [Real.softplus_def, Real.exp_log (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)),
    add_sub_cancel, Real.log_exp]

end GaussianLocationHelpers

section DenseGaussianHelpers

private lemma log_stdMultivariateGaussianPDFReal_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
      (1 : Matrix (Fin 2) (Fin 2) ℝ) x) =
      -Real.log (2 * π) - ((x 0) ^ 2 + (x 1) ^ 2) / 2 := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [sub_zero, Fintype.card_fin, Matrix.det_one, inv_one, Real.one_rpow, mul_one]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = x := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp]
  rw [h1, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, ← sq]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow (by positivity), Real.log_exp]
  ring

private lemma toEuclideanLin_single_one_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) (i k : Fin 2) :
    A.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) k = A k i := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp

private lemma norm_single_one_fin2 (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [PiLp.norm_single, norm_one]

private lemma denseGaussianSaaElbo_softplus_eq :
    (fun φ : EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ ↦
      gaussianSaaElbo 2
        (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun i ↦ EuclideanSpace.single i 1)
        (φ.1, softplusCholesky 2 φ.2.1 φ.2.2)) =
    fun φ ↦
      (-4⁻¹ : ℝ) * ((φ.1 0 + Real.softplus (φ.2.1 0)) ^ 2 + (φ.1 1 + φ.2.2 1 0) ^ 2) -
        (4⁻¹ : ℝ) * ((φ.1 0) ^ 2 + (φ.1 1 + Real.softplus (φ.2.1 1)) ^ 2) +
        Real.log (Real.softplus (φ.2.1 0)) + Real.log (Real.softplus (φ.2.1 1)) + 1 / 2 := by
  ext φ
  let pDense : EuclideanSpace ℝ (Fin 2) → ℝ :=
    TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let εDense2 : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  let θ : EuclideanSpace ℝ (Fin 2) × TauCeti.PosDiagLowerTriangular 2 :=
    (φ.1, softplusCholesky 2 φ.2.1 φ.2.2)
  have hsub := gaussianSaaElbo_sub_closedFormEntropy 2 (by decide : 0 < 2) pDense εDense2 θ
  have hent := gaussianApprox_entropy 2 θ
  have hrep (i k : Fin 2) : gaussianReparam 2 θ (εDense2 i) k =
      φ.1 k + (softplusCholesky 2 φ.2.1 φ.2.2).1 k i := by
    rw [gaussianReparam_apply, PiLp.add_apply]
    exact congrArg (φ.1 k + ·) (toEuclideanLin_single_one_fin2 _ i k)
  have hrep00 : gaussianReparam 2 θ (εDense2 0) 0 = φ.1 0 + Real.softplus (φ.2.1 0) := by
    rw [hrep 0 0, softplusCholesky_diag]
  have hrep01 : gaussianReparam 2 θ (εDense2 0) 1 = φ.1 1 + φ.2.2 1 0 := by
    rw [hrep 0 1, softplusCholesky_below 2 φ.2.1 φ.2.2 (by decide : (0 : Fin 2) < 1)]
  have hrep10 : gaussianReparam 2 θ (εDense2 1) 0 = φ.1 0 := by
    rw [hrep 1 0, softplusCholesky_above 2 φ.2.1 φ.2.2 (by decide : (0 : Fin 2) < 1), add_zero]
  have hrep11 : gaussianReparam 2 θ (εDense2 1) 1 = φ.1 1 + Real.softplus (φ.2.1 1) := by
    rw [hrep 1 1, softplusCholesky_diag]
  rw [Fin.sum_univ_two, Fin.sum_univ_two,
    log_stdMultivariateGaussianPDFReal_fin2, log_stdMultivariateGaussianPDFReal_fin2,
    hrep00, hrep01, hrep10, hrep11,
    norm_single_one_fin2 0, norm_single_one_fin2 1, hent] at hsub
  simp only [θ, Fin.sum_univ_two, softplusCholesky_diag, Nat.cast_ofNat] at hsub
  linarith

private lemma differentiable_denseGaussianSaaElbo_softplus :
    Differentiable ℝ (fun φ : EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) ×
      Matrix (Fin 2) (Fin 2) ℝ ↦
      gaussianSaaElbo 2
        (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun i ↦ EuclideanSpace.single i 1)
        (φ.1, softplusCholesky 2 φ.2.1 φ.2.2)) := by
  rw [denseGaussianSaaElbo_softplus_eq]
  let Φ := EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ
  let q1 : Fin 2 → Φ →L[ℝ] ℝ := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
        ((Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ))
  let q2 : Fin 2 → Φ →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) j).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Matrix (Fin 2) (Fin 2) ℝ)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
          ((Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ)))
  let q3 : Φ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).comp
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ Fin 2 → ℝ) 1).comp
        ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Matrix (Fin 2) (Fin 2) ℝ)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
            ((Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ))))
  have hsp : ∀ j : Fin 2, Differentiable ℝ (fun φ : Φ ↦ Real.softplus (φ.2.1 j)) :=
    fun j ↦ Real.differentiable_softplus.comp (q2 j).differentiable
  have hlogsp : ∀ j : Fin 2,
      Differentiable ℝ (fun φ : Φ ↦ Real.log (Real.softplus (φ.2.1 j))) :=
    fun j ↦ (hsp j).log fun φ ↦ (Real.softplus_pos (φ.2.1 j)).ne'
  have ht1 : Differentiable ℝ (fun φ : Φ ↦
      (-4⁻¹ : ℝ) * ((φ.1 0 + Real.softplus (φ.2.1 0)) ^ 2 + (φ.1 1 + φ.2.2 1 0) ^ 2)) :=
    (((q1 0).differentiable.add (hsp 0)).fun_pow 2 |>.add
      (((q1 1).differentiable.add q3.differentiable).fun_pow 2)).const_mul (-4⁻¹ : ℝ)
  have ht2 : Differentiable ℝ (fun φ : Φ ↦
      (4⁻¹ : ℝ) * ((φ.1 0) ^ 2 + (φ.1 1 + Real.softplus (φ.2.1 1)) ^ 2)) :=
    (((q1 0).differentiable.fun_pow 2).add
      (((q1 1).differentiable.add (hsp 1)).fun_pow 2)).const_mul (4⁻¹ : ℝ)
  exact (((ht1.sub ht2).add (hlogsp 0)).add (hlogsp 1)).add (differentiable_const _)

private lemma fderiv_denseGaussianSaaElbo_softplus_ne_zero :
    fderiv ℝ (fun φ : EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) ×
      Matrix (Fin 2) (Fin 2) ℝ ↦
      gaussianSaaElbo 2
        (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun i ↦ EuclideanSpace.single i 1)
        (φ.1, softplusCholesky 2 φ.2.1 φ.2.2)) (0, 0, 0) ≠ 0 := by
  let Φ := EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let vD : Φ := (e0, 0, 0)
  let Lγ : ℝ →L[ℝ] Φ := (ContinuousLinearMap.id ℝ ℝ).smulRight vD
  have hLγ : ∀ t : ℝ, Lγ t = (t • e0, 0, 0) := fun t ↦
    Prod.ext rfl (Prod.ext (smul_zero t) (smul_zero t))
  have hcoord : ∀ t : ℝ, (t • e0) 0 = t ∧ (t • e0) 1 = 0 := fun t ↦ by
    simp only [e0, PiLp.smul_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, smul_eq_mul, mul_one, mul_zero, and_self]
  have hsliceD : (fun t : ℝ ↦ gaussianSaaElbo 2
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun i ↦ EuclideanSpace.single i 1)
      ((Lγ t).1, softplusCholesky 2 (Lγ t).2.1 (Lγ t).2.2)) = fun t : ℝ ↦
        -(t + Real.softplus 0) ^ 2 / 4 - t ^ 2 / 4 +
          (-(Real.softplus 0) ^ 2 / 4 + 2 * Real.log (Real.softplus 0) + 1 / 2) := by
    ext t
    change (fun φ : Φ ↦ gaussianSaaElbo 2
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun i ↦ EuclideanSpace.single i 1)
      (φ.1, softplusCholesky 2 φ.2.1 φ.2.2)) (Lγ t) = _
    rw [hLγ t, denseGaussianSaaElbo_softplus_eq]
    dsimp only
    rw [(hcoord t).1, (hcoord t).2]
    simp only [Pi.zero_apply, Matrix.zero_apply, add_zero]
    ring
  have hderivD : HasDerivAt (fun t : ℝ ↦ gaussianSaaElbo 2
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun i ↦ EuclideanSpace.single i 1)
      ((Lγ t).1, softplusCholesky 2 (Lγ t).2.1 (Lγ t).2.2))
      (-(Real.softplus 0) / 2) 0 := by
    rw [hsliceD]
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(t + Real.softplus 0) ^ 2 / 4)
        (-(Real.softplus 0) / 2) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).add_const (Real.softplus 0)).pow 2).neg.div_const 4
      refine h.congr_deriv ?_
      simp only [id_eq, zero_add]
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) 0 0 := by
      refine ((hasDerivAt_pow 2 (0 : ℝ)).div_const 4).congr_deriv ?_
      ring
    simpa only [sub_zero] using (hd1.fun_sub hd2).add_const _
  have hcomp :=
    (differentiable_denseGaussianSaaElbo_softplus (0, 0, 0)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (Lγ.hasDerivAt (x := (0 : ℝ))) (map_zero Lγ).symm
  have hval := hcomp.unique hderivD
  intro hzero
  have h0 : (fderiv ℝ (fun φ : Φ ↦ gaussianSaaElbo 2
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun i ↦ EuclideanSpace.single i 1)
      (φ.1, softplusCholesky 2 φ.2.1 φ.2.2)) (0, 0, 0)) (Lγ 1) = 0 := by
    rw [hzero]
    rfl
  have hneg : (0 : ℝ) = -Real.softplus 0 / 2 := h0.symm.trans hval
  linarith [Real.softplus_pos 0]

end DenseGaussianHelpers

/-- **KL, Gibbs, entropy, and reparameterization witness on 1D Gaussian location VI**. -/
theorem elbo_kl_gaussianLocation_witness :
    let q : ℝ → Measure ℝ := fun μ ↦ gaussianReal μ 1
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let qDens : ℝ → ℝ → ℝ := fun μ z ↦ gaussianPDFReal μ 1 z
    let reparam : ℝ → ℝ → ℝ := fun μ ε ↦ μ + ε
    let qBase : Measure ℝ := gaussianReal 0 1
    let post : Measure ℝ :=
      volume.withDensity fun z ↦ ENNReal.ofReal (p z / ∫ w, p w ∂volume)
    (∀ μ : ℝ,
      elbo q p qDens μ =
        Real.log (∫ z, p z ∂volume) -
          (klDiv (q μ) (volume.withDensity fun z ↦
            ENNReal.ofReal (p z / ∫ w, p w ∂volume))).toReal ∧
      elbo q p qDens μ ≤ Real.log (∫ z, p z ∂volume) ∧
      (elbo q p qDens μ = Real.log (∫ z, p z ∂volume) ↔
        q μ = volume.withDensity fun z ↦ ENNReal.ofReal (p z / ∫ w, p w ∂volume)) ∧
      elbo q p qDens μ =
        (∫ z, Real.log (p z) ∂(q μ)) + (-∫ z, Real.log (qDens μ z) ∂(q μ)) ∧
      elbo q p qDens μ = ∫ ε, logWeight p qDens reparam μ ε ∂qBase ∧
      elbo q p qDens μ =
        (∫ ε, Real.log (p (reparam μ ε)) ∂qBase) +
          (-∫ ε, Real.log (qDens μ (reparam μ ε)) ∂qBase)) ∧
    (∫ z, p z ∂volume = 1) ∧
    (elbo q p qDens 1 =
      Real.log (∫ z, p z ∂volume) -
        (klDiv (q 1) (volume.withDensity fun z ↦
          ENNReal.ofReal (p z / ∫ w, p w ∂volume))).toReal) ∧
    (elbo q p qDens 1 < Real.log (∫ z, p z ∂volume) ∧
      q 1 ≠ volume.withDensity fun z ↦ ENNReal.ofReal (p z / ∫ w, p w ∂volume)) ∧
    (elbo q p qDens 0 = Real.log (∫ z, p z ∂volume) ∧
      q 0 = volume.withDensity fun z ↦ ENNReal.ofReal (p z / ∫ w, p w ∂volume)) ∧
    (∀ μ : ℝ, elbo q p qDens μ = variationalELBO volume p (qDens μ)) ∧
    ((elbo q p qDens 1 ≤ elbo q p qDens 0 ↔
      (klDiv (q 0) post).toReal ≤ (klDiv (q 1) post).toReal) ∧
      elbo q p qDens 1 < elbo q p qDens 0) := by
  intro q p qDens reparam qBase post
  have hint_one : ∫ z, p z ∂volume = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  let hp_m := measurable_gaussianPDFReal 0 1; let hp_i := integrable_gaussianPDFReal 0 1
  let hp_p := fun z ↦ gaussianPDFReal_pos 0 1 z one_ne_zero
  have hq_eq (μ : ℝ) : q μ = volume.withDensity fun z ↦ ENNReal.ofReal (qDens μ z) := by
    dsimp [q, qDens]; rw [gaussianReal_of_var_ne_zero μ one_ne_zero]; simp only [gaussianPDF_def]
  have h_all (μ : ℝ) :=
    let h_int := gaussianLocation_integrable_logDiff μ
    let hmap := gaussianReal_one_map μ; let hrep := (measurable_const_add μ).aemeasurable
    let hqm := measurable_gaussianPDFReal μ 1
    let hqp := fun z ↦ gaussianPDFReal_pos μ 1 z one_ne_zero
    And.intro (elbo_eq_log_marginal_sub_klDiv (q := q) (p := p) (qDens := qDens) (θ := μ)
      hp_m hp_p hp_i hqm hqp (hq_eq μ) h_int) <| And.intro (elbo_le_log_marginal (q := q) (p := p)
      (qDens := qDens) (θ := μ) hp_m hp_p hp_i hqm hqp (hq_eq μ) h_int) <| And.intro
      (elbo_eq_log_marginal_iff (q := q) (p := p) (qDens := qDens) (θ := μ) hp_m hp_p hp_i hqm hqp
      (hq_eq μ) h_int) <| And.intro (elbo_eq_integral_log_joint_add_entropy (q := q) (p := p)
      (qDens := qDens) (θ := μ) (gaussianLocation_integrable_log_joint μ)
      (gaussianLocation_integrable_log_approx μ)) <| And.intro (elbo_eq_integral_logWeight_reparam
      (q := q) (p := p) (qDens := qDens) (θ := μ) hmap hrep h_int.aestronglyMeasurable)
      (elbo_eq_integral_log_joint_add_entropy_reparam (q := q) (p := p) (qDens := qDens) (θ := μ)
      hmap hrep (gaussianLocation_integrable_reparam μ (gaussianLocation_integrable_log_joint μ))
      (gaussianLocation_integrable_reparam μ (gaussianLocation_integrable_log_approx μ))
      h_int.aestronglyMeasurable)
  have helbo_1 : elbo q p qDens 1 = -(1 : ℝ) / 2 := by
    dsimp [q, p, qDens]; rw [gaussianLocation_elbo_eq]; norm_num
  have heq0 : elbo q p qDens 0 = Real.log (∫ z, p z ∂volume) := by
    dsimp [q, p, qDens]; rw [gaussianLocation_elbo_eq, hint_one, Real.log_one]; norm_num
  refine ⟨h_all, hint_one, (h_all 1).1, ⟨by rw [helbo_1, hint_one, Real.log_one]; norm_num,
    fun hpost ↦ by have heq := (h_all 1).2.2.1.mpr hpost; rw [helbo_1, hint_one,
      Real.log_one] at heq; norm_num at heq⟩, ⟨heq0, (h_all 0).2.2.1.mp heq0⟩,
    fun μ ↦ elbo_eq_variationalELBO hp_p (fun z ↦ gaussianPDFReal_pos μ 1 z one_ne_zero)
      (measurable_gaussianPDFReal μ 1) (hq_eq μ),
    ⟨elbo_le_elbo_iff_klDiv_le hp_m hp_p hp_i (measurable_gaussianPDFReal 1 1)
        (fun z ↦ gaussianPDFReal_pos 1 1 z one_ne_zero) (hq_eq 1)
        (gaussianLocation_integrable_logDiff 1) (measurable_gaussianPDFReal 0 1)
        (fun z ↦ gaussianPDFReal_pos 0 1 z one_ne_zero) (hq_eq 0)
        (gaussianLocation_integrable_logDiff 0),
      by rw [helbo_1]; dsimp [q, p, qDens]; rw [gaussianLocation_elbo_eq]; norm_num⟩⟩

/-- **Strong Wolfe ascent witness on 1D Gaussian location VI**. -/
theorem strongWolfeAscent_gaussianLocation_witness :
    let f : ℝ → ℝ :=
      fun μ ↦ elbo (fun m ↦ gaussianReal m 1) (gaussianPDFReal 0 1)
        (fun m z ↦ gaussianPDFReal m 1 z) μ
    Differentiable ℝ f ∧
    BddAbove ((fun t : ℝ ↦ f (-1 + t • 1)) '' Set.Ici 0) ∧
    0 < ⟪∇ f (-1), (1 : ℝ)⟫_ℝ ∧
    (∃ γ > 0, SatisfiesStrongWolfeAscent f (-1) 1 (1 / 4) (1 / 2) γ) ∧
    SatisfiesStrongWolfeAscent f (-1) 1 (1 / 4) (1 / 2) 1 ∧
    0 < ⟪(-∇ f (-1 + (1 : ℝ) • 1)) - (-∇ f (-1)), (1 : ℝ) • 1⟫_ℝ := by
  intro f
  have hf_eq : f = fun μ : ℝ ↦ -μ ^ 2 / 2 := funext gaussianLocation_elbo_eq
  have hf_diff : Differentiable ℝ f := by rw [hf_eq]; fun_prop
  have hbdd : BddAbove ((fun t : ℝ ↦ f (-1 + t • 1)) '' Set.Ici 0) :=
    ⟨0, by rintro y ⟨t, _, rfl⟩; rw [hf_eq]; nlinarith [sq_nonneg (-1 + t • (1 : ℝ))]⟩
  have hgrad : ∀ x : ℝ, ∇ f x = -x := fun x ↦ by
    have hd : HasDerivAt f (-x) x := by
      rw [hf_eq]; simpa using ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by ring)
    apply (InnerProductSpace.toDual ℝ ℝ).injective; ext
    simp [hd.hasFDerivAt.hasGradientAt.gradient]
  have hasc : 0 < ⟪∇ f (-1), (1 : ℝ)⟫_ℝ := by rw [hgrad (-1)]; simp
  have hsw1 : SatisfiesStrongWolfeAscent f (-1) 1 (1 / 4) (1 / 2) 1 := by
    rw [satisfiesStrongWolfeAscent_iff, hgrad (-1), hgrad (-1 + (1 : ℝ) • 1), hf_eq]
    simp only [smul_eq_mul, one_mul, neg_neg]; norm_num
  exact ⟨hf_diff, hbdd, hasc, exists_satisfiesStrongWolfeAscent_of_bddAbove hf_diff hbdd hasc
    (by norm_num) (by norm_num) (by norm_num), hsw1,
    (secant_curvature_pos_of_satisfiesStrongWolfeAscent hsw1 (by norm_num) hasc).2⟩

/-- **Joint Mak–Morton–Wood witness on 1D Gaussian location VI**. -/
theorem makMortonWood_gaussianLocation_joint_witness {n : ℕ} (hn : 0 < n) :
    let qBase : Measure ℝ := gaussianReal 0 1
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ qBase
    let P_succ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ ↦ qBase
    let q : ℝ → Measure ℝ := fun μ ↦ gaussianReal μ 1
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let qDens : ℝ → ℝ → ℝ := fun μ z ↦ gaussianPDFReal μ 1 z
    let reparam : ℝ → ℝ → ℝ := fun μ ε ↦ μ + ε
    let ε : Fin n → (Fin n → ℝ) → ℝ := fun i η ↦ η i
    let εHat : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j η ↦ η j
    let μHat : (Fin n → ℝ) → ℝ := fun η ↦ -((n : ℝ)⁻¹ * ∑ i : Fin n, η i)
    let μHatSucc : (Fin (n + 1) → ℝ) → ℝ :=
      fun η ↦ -(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), η j)
    (∀ μ : ℝ, ∫ η, saaElbo p qDens reparam (fun i ↦ ε i η) μ ∂P = elbo q p qDens μ) ∧
    (∀ μ : ℝ, variance (fun η ↦ saaElbo p qDens reparam (fun i ↦ ε i η) μ) P =
      μ ^ 2 / (n : ℝ)) ∧
    (variance (fun η ↦ saaElbo p qDens reparam (fun i ↦ ε i η) 1) P = (n : ℝ)⁻¹) ∧
    ((∫ η, elbo q p qDens (μHat η) ∂P) ≤ elbo q p qDens 0 ∧
      elbo q p qDens 0 ≤ ∫ η, saaElbo p qDens reparam (fun i ↦ ε i η) (μHat η) ∂P) ∧
    ((∫ η, saaElbo p qDens reparam (fun j ↦ εHat j η) (μHatSucc η) ∂P_succ) ≤
      ∫ η, saaElbo p qDens reparam (fun i ↦ ε i η) (μHat η) ∂P) ∧
    (variance (fun η ↦ saaElbo p qDens reparam (fun i ↦ ε i η) 1) P ≤ (n : ℝ)⁻¹) ∧
    ((∫ η : Fin (n + 1) → ℝ, saaElbo p qDens reparam η (μHatSucc η) ∂P_succ) ≤
      ∫ η : Fin n → ℝ, saaElbo p qDens reparam η (μHat η) ∂P) := by
  intro qBase P P_succ q p qDens reparam ε εHat μHat μHatSucc
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hε_law (i : Fin n) : P.map (ε i) = qBase :=
    (measurePreserving_eval (fun _ : Fin n ↦ qBase) i).map_eq
  have hint_base (μ : ℝ) : Integrable (logWeight p qDens reparam μ) qBase := by
    rw [show logWeight p qDens reparam μ = fun x : ℝ ↦ -μ ^ 2 / 2 + -μ * x from
      funext (gaussianLocation_logWeight_lin μ)]
    exact (integrable_const _).add (((memLp_id_gaussianReal 2).integrable one_le_two).const_mul _)
  have h_coord_L2 (i : Fin n) : MemLp (ε i) 2 P := (memLp_id_gaussianReal (μ := (0 : ℝ))
    (v := 1) 2).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ qBase) i)
  have h_indep : iIndepFun ε P := iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hlog (μ : ℝ) (i : Fin n) : (fun η ↦ logWeight p qDens reparam μ (ε i η)) =
      fun η ↦ -μ ^ 2 / 2 + -μ * ε i η := funext fun η ↦ gaussianLocation_logWeight_lin μ (ε i η)
  have hL2 (μ : ℝ) (i : Fin n) : MemLp (fun η ↦ logWeight p qDens reparam μ (ε i η)) 2 P := by
    rw [hlog μ i]; exact (memLp_const _).add ((h_coord_L2 i).const_mul (-μ))
  have hm (μ : ℝ) : Measurable (logWeight p qDens reparam μ) := by
    rw [show logWeight p qDens reparam μ = fun x ↦ -μ ^ 2 / 2 + -μ * x from
      funext (gaussianLocation_logWeight_lin μ)]
    fun_prop
  have hvar_i (μ : ℝ) (i : Fin n) :
      variance (fun η ↦ logWeight p qDens reparam μ (ε i η)) P = μ ^ 2 := by
    rw [hlog μ i, variance_const_add (((h_coord_L2 i).const_mul (-μ)).aestronglyMeasurable),
      variance_const_mul, ← variance_id_map (measurable_pi_apply i).aemeasurable, hε_law i,
      show variance (id : ℝ → ℝ) qBase = 1 by rw [show (id : ℝ → ℝ) = fun x ↦ x from rfl,
        variance_fun_id_gaussianReal, NNReal.coe_one]]; norm_num
  have hvar_eq (μ : ℝ) :
      variance (fun η ↦ saaElbo p qDens reparam (fun i ↦ ε i η) μ) P = μ ^ 2 / (n : ℝ) := by
    have h := variance_saaElbo_eq (hL2 μ)
      (fun i j hij ↦ (h_indep.indepFun hij).comp (hm μ) (hm μ)) (hvar_i μ)
    rwa [Fintype.card_fin] at h
  have h_saa_id {m : ℕ} (hm : 0 < m) (η : Fin m → ℝ) (μ : ℝ) :
      saaElbo p qDens reparam η μ = (-((m : ℝ)⁻¹ * ∑ i : Fin m, η i)) ^ 2 / 2 -
        (μ - (-((m : ℝ)⁻¹ * ∑ i : Fin m, η i))) ^ 2 / 2 := by
    have hterm (i : Fin m) : Real.log (p (reparam μ (η i))) -
        Real.log (qDens μ (reparam μ (η i))) = -μ ^ 2 / 2 - μ * η i := by
      have hw := gaussianLocation_logWeight_eq μ (η i)
      simp only [logWeight_apply] at hw; dsimp [p, qDens, reparam] at hw ⊢; linarith
    simp only [saaElbo_apply, Fintype.card_fin]; simp_rw [hterm, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [(Nat.cast_pos.mpr hm).ne']; ring
  have hθHat (η : Fin n → ℝ) (μ : ℝ) :
      saaElbo p qDens reparam η μ ≤ saaElbo p qDens reparam η (μHat η) := by
    rw [h_saa_id hn η μ, h_saa_id hn η (μHat η)]; dsimp [μHat]
    rw [sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
    linarith [sq_nonneg (μ - -((n : ℝ)⁻¹ * ∑ i : Fin n, η i))]
  have hint_opt {m : ℕ} (hm : 0 < m) : Integrable (fun η : Fin m → ℝ ↦
      saaElbo p qDens reparam η (-((m : ℝ)⁻¹ * ∑ i : Fin m, η i)))
      (Measure.pi fun _ ↦ qBase) := (integrable_avg_sq_pi m).congr (ae_of_all _ fun η ↦ by
    dsimp only; rw [h_saa_id hm η, sub_self, zero_pow two_ne_zero, zero_div, sub_zero])
  have hint_elbo : Integrable (fun η ↦ elbo q p qDens (μHat η)) P := by
    rw [show (fun η ↦ elbo q p qDens (μHat η)) = fun η ↦
      -((-((n : ℝ)⁻¹ * ∑ i : Fin n, η i)) ^ 2 / 2) from funext fun η ↦ by
        rw [gaussianLocation_elbo_eq]; dsimp [μHat]; ring]
    exact (integrable_avg_sq_pi n).neg
  have hlog0 (i : Fin n) : (fun η : Fin n → ℝ ↦ logWeight p qDens reparam 0 (ε i η)) =
      fun _ ↦ 0 := funext fun η ↦ by
    dsimp [p, qDens, reparam]; rw [gaussianLocation_logWeight_lin]; ring
  have hvar_le : variance (fun η ↦ saaElbo p qDens reparam (fun i ↦ ε i η) 1) P ≤ (n : ℝ)⁻¹ := by
    have h := variance_saaElbo_le (σSq := (1 : ℝ)) (hL2 1)
      (fun i j hij ↦ (h_indep.indepFun hij).comp (hm 1) (hm 1))
      (fun i ↦ by rw [hvar_i 1 i, one_pow])
    rwa [Fintype.card_fin, one_div] at h
  exact ⟨fun μ ↦ integral_saaElbo_eq_elbo (measurable_const_add μ).aemeasurable
      (gaussianReal_one_map μ) (gaussianLocation_integrable_logDiff μ).aestronglyMeasurable
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hε_law (hint_base μ),
    hvar_eq, by rw [hvar_eq 1, one_pow, one_div],
    mak_morton_wood_sandwich (fun μ ↦ by
        rw [gaussianLocation_elbo_eq μ, gaussianLocation_elbo_eq 0]; nlinarith [sq_nonneg μ])
      hθHat (fun i ↦ by rw [hlog0 i]; exact integrable_zero _ _ _)
      (fun i ↦ by rw [hlog0 i, integral_zero, gaussianLocation_elbo_eq 0]; norm_num)
      hint_elbo (hint_opt hn),
    mak_morton_wood_mono hn hθHat (iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id)
      (fun j ↦ (measurable_pi_apply j).aemeasurable)
      (fun j ↦ (measurePreserving_eval (fun _ : Fin (n + 1) ↦ qBase) j).map_eq)
      h_indep (fun i ↦ (measurable_pi_apply i).aemeasurable) hε_law
      (hint_opt hn).aestronglyMeasurable (hint_opt (Nat.succ_pos n)) (hint_opt hn),
    hvar_le,
    mak_morton_wood_mono_pi hn qBase p qDens reparam μHat μHatSucc hθHat
      (hint_opt (Nat.succ_pos n)) (hint_opt hn)⟩

/-- **Diagonal and `softplus`-Cholesky Gaussian witness**. -/
theorem gaussianFamilies_gradientEquivalence_witness :
    let pDiag : (Fin 2 → ℝ) → ℝ := diagonalGaussianPDFReal 0 (fun _ ↦ 1)
    let εDiag : Fin 2 → (Fin 2 → ℝ) := fun i j ↦ if i = j then 1 else 0
    let θDiag : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
      fun φ ↦ (φ.1, fun i ↦ Real.softplus (φ.2 i))
    let pDense : EuclideanSpace ℝ (Fin 2) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let εDense2 : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
    let θDense : EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ →
        EuclideanSpace ℝ (Fin 2) × TauCeti.PosDiagLowerTriangular 2 :=
      fun φ ↦ (φ.1, softplusCholesky 2 φ.2.1 φ.2.2)
    let εDense1 : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    (-∫ z, Real.log (diagGaussianApproxDensity 2 0 (fun _ ↦ 1) z)
        ∂(diagGaussianApprox 2 0 (fun _ ↦ 1)) = Real.log (2 * π) + 1) ∧
    DifferentiableAt ℝ (fun φ ↦ diagGaussianSaaElbo 2 pDiag εDiag (θDiag φ)) (0, 0) ∧
    fderiv ℝ (fun φ ↦ diagGaussianSaaElbo 2 pDiag εDiag (θDiag φ)) (0, 0) ≠ 0 ∧
    fderiv ℝ (fun φ ↦ diagGaussianSaaElbo 2 pDiag εDiag (θDiag φ)) (0, 0) =
      fderiv ℝ (fun φ ↦ (2 : ℝ)⁻¹ *
          (∑ i : Fin 2, Real.log (pDiag (diagGaussianReparam 2 (θDiag φ).1 (θDiag φ).2
            (εDiag i)))) +
        (-∫ z, Real.log (diagGaussianApproxDensity 2 (θDiag φ).1 (θDiag φ).2 z)
          ∂(diagGaussianApprox 2 (θDiag φ).1 (θDiag φ).2))) (0, 0) ∧
    (softplusCholesky 2 (fun _ ↦ Real.log (Real.exp 1 - 1)) 0 =
      ⟨1, Matrix.isPosDiagLowerTriangular_one⟩) ∧
    (∀ L : TauCeti.PosDiagLowerTriangular 2,
      ∃ diagRaw strictLower, softplusCholesky 2 diagRaw strictLower = L) ∧
    fderiv ℝ (fun φ ↦ gaussianSaaElbo 2 pDense εDense2 (θDense φ)) (0, 0, 0) =
      fderiv ℝ (fun φ ↦ (2 : ℝ)⁻¹ *
          (∑ i : Fin 2, Real.log (pDense (gaussianReparam 2 (θDense φ) (εDense2 i)))) +
        (-∫ z, Real.log (gaussianApproxDensity 2 (θDense φ) z)
          ∂(gaussianApprox 2 (θDense φ)))) (0, 0, 0) ∧
    (∀ M : ℝ, ∃ φ : EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ,
      M < gaussianSaaElbo 2 pDense εDense1 (θDense φ)) ∧
    DifferentiableAt ℝ (fun φ ↦ gaussianSaaElbo 2 pDense εDense2 (θDense φ)) (0, 0, 0) ∧
    fderiv ℝ (fun φ ↦ gaussianSaaElbo 2 pDense εDense2 (θDense φ)) (0, 0, 0) ≠ 0 ∧
    (⨆ φ, (gaussianSaaElbo 2 pDense εDense1 (θDense φ) : EReal)) = ⊤ ∧
    ContDiff ℝ ∞
      (fun q : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ ↦ (softplusCholesky 2 q.1 q.2).1) := by
  intro pDiag εDiag θDiag pDense εDense2 θDense εDense1
  have hF_eq : (fun φ ↦ diagGaussianSaaElbo 2 pDiag εDiag (θDiag φ)) = fun φ ↦
      ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2, (-(1 / 2 : ℝ) * Real.log (2 * π * 1) -
        (φ.1 j + Real.softplus (φ.2 j) * εDiag i j) ^ 2 / 2)) + (((2 : ℝ) / 2) * Real.log (2 * π)
      + (∑ j : Fin 2, Real.log (Real.softplus (φ.2 j))) + (2 : ℝ) / 2) +
      ((2 : ℝ)⁻¹ * (∑ i : Fin 2, (∑ j : Fin 2, (εDiag i j) ^ 2) / 2) - (2 : ℝ) / 2) := by
    ext φ
    have hsub := diagGaussianSaaElbo_sub_closedFormEntropy (d := 2) (by decide : 0 < 2) pDiag
      εDiag φ.1 (fun j ↦ Real.softplus_pos (φ.2 j))
    have hlog (i : Fin 2) : Real.log (pDiag (diagGaussianReparam 2 φ.1
        (fun j ↦ Real.softplus (φ.2 j)) (εDiag i))) = ∑ j : Fin 2, (-(1 / 2 : ℝ) *
          Real.log (2 * π * 1) - (φ.1 j + Real.softplus (φ.2 j) * εDiag i j) ^ 2 / 2) := by
      simpa [pDiag] using log_diagonalGaussianPDFReal (0 : Fin 2 → ℝ) (fun _ ↦ one_ne_zero)
        (diagGaussianReparam 2 φ.1 (fun j ↦ Real.softplus (φ.2 j)) (εDiag i))
    dsimp only [θDiag]; simp_rw [hlog] at hsub
    rw [diagGaussianApprox_entropy φ.1 (fun j ↦ Real.softplus_pos (φ.2 j))] at hsub; linarith
  have hF_diff :
      DifferentiableAt ℝ (fun φ ↦ diagGaussianSaaElbo 2 pDiag εDiag (θDiag φ)) (0, 0) := by
    rw [hF_eq]
    have h1 : Differentiable ℝ (fun φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ φ.1) := differentiable_fst
    have h2 : Differentiable ℝ (fun φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ φ.2) := differentiable_snd
    refine (((Differentiable.const_mul ?_ _).add ?_).add (differentiable_const _)) (0, 0)
    · refine Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦ ?_
      have harg : Differentiable ℝ (fun φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ φ.1 j +
          Real.softplus (φ.2 j) * εDiag i j) := (differentiable_pi.mp h1 j).add
        ((Real.differentiable_softplus.comp (differentiable_pi.mp h2 j)).mul_const (εDiag i j))
      have hsq : Differentiable ℝ (fun φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          (φ.1 j + Real.softplus (φ.2 j) * εDiag i j) ^ 2 / 2) := by
        simpa only [div_eq_mul_inv] using (harg.fun_pow 2).mul_const (2⁻¹ : ℝ)
      exact (differentiable_const _).fun_sub hsq
    · exact ((differentiable_const _).add (Differentiable.fun_sum fun j _ ↦
        (Real.differentiable_softplus.comp (differentiable_pi.mp h2 j)).log
          fun φ ↦ (Real.softplus_pos (φ.2 j)).ne')).add (differentiable_const _)
  have hF_ne : fderiv ℝ (fun φ ↦ diagGaussianSaaElbo 2 pDiag εDiag (θDiag φ)) (0, 0) ≠ 0 := by
    let v : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun j ↦ if j = 0 then 1 else 0, 0)
    let γ : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun t ↦ (t • v.1, 0)
    have hγ : HasDerivAt γ v (0 : ℝ) := by simpa [γ, v] using (((hasDerivAt_id (0 : ℝ)).smul_const
      v.1).hasFDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)).hasFDerivAt).hasDerivAt
    have hslice : (fun t : ℝ ↦ diagGaussianSaaElbo 2 pDiag εDiag (θDiag (γ t))) = fun t : ℝ ↦
        -(t + Real.softplus 0) ^ 2 / 4 - t ^ 2 / 4 +
          (-(Real.softplus 0) ^ 2 / 4 + 2 * Real.log (Real.softplus 0) + 1 / 2) := by
      ext t; change (fun φ ↦ diagGaussianSaaElbo 2 pDiag εDiag (θDiag φ)) (γ t) = _; rw [hF_eq]
      simp only [γ, v, Fin.sum_univ_two, Fin.isValue, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
        mul_one, mul_zero, ↓reduceIte, zero_ne_one, add_zero, εDiag]; norm_num; ring
    have hderiv_slice : HasDerivAt (fun t : ℝ ↦ diagGaussianSaaElbo 2 pDiag εDiag (θDiag (γ t)))
        (-(Real.softplus 0) / 2) 0 := by
      rw [hslice]; exact (((((hasDerivAt_id (0 : ℝ)).add_const (Real.softplus 0)).pow
        2).neg.div_const 4).fun_sub ((hasDerivAt_pow 2 (0 : ℝ)).div_const 4)).add_const _
          |>.congr_deriv (by simp [id_eq]; ring)
    have hval :=
      (hF_diff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp [γ])).unique hderiv_slice
    intro hzero; rw [hzero, zero_apply] at hval; linarith [Real.softplus_pos 0]
  have hchol : softplusCholesky 2 (fun _ ↦ Real.log (Real.exp 1 - 1)) 0 =
      ⟨1, Matrix.isPosDiagLowerTriangular_one⟩ := by
    apply Subtype.ext; ext i j; rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.ne]
    · simp [softplus_log_exp_one_sub_one]
    · simp [hij.ne']
  have hpDense_pos : ∀ z : EuclideanSpace ℝ (Fin 2), 0 < pDense z := fun z ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos (by norm_num) 0 z
  exact ⟨by rw [diagGaussianApprox_entropy 0 (fun _ ↦ zero_lt_one)]; simp, hF_diff, hF_ne,
    fderiv_diagGaussianSaaElbo_softplus_eq_fderiv_closedFormEntropy 2 (by decide : 0 < 2) pDiag
      εDiag (0, 0),
    hchol, softplusCholesky_surjective 2,
    fderiv_gaussianSaaElbo_softplus_eq_fderiv_closedFormEntropy 2 (by decide : 0 < 2) pDense
      εDense2 (0, 0, 0),
    gaussianSaaElbo_softplus_unboundedAbove (by decide : 0 < 1) (by decide : 1 < 2) hpDense_pos
      εDense1,
    differentiable_denseGaussianSaaElbo_softplus (0, 0, 0),
    fderiv_denseGaussianSaaElbo_softplus_ne_zero,
    iSup_ereal_gaussianSaaElbo_softplus_eq_top (by decide : 0 < 1) (by decide : 1 < 2) hpDense_pos
      εDense1,
    contDiff_softplusCholesky_coe 2⟩

end Papers.arxiv_2304_06803
