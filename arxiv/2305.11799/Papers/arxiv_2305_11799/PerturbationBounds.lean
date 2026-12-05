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

public import PaperLib.Analysis.Spectral.FormPerturbation
public import PaperLib.Analysis.Spectral.NeumannSpectrum.DiffeomorphismPullback
public import Papers.arxiv_2305_11799.PerturbationHadamard

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Quadratic Expansion, Variational Bounds, and Left Shape Derivative (`arXiv:2305.11799`)

Formalizes the quadratic Dirichlet form expansion `a_t = ‖∇·‖² + t B + t² R_t`, matching
`O(t²)` upper and lower variational bounds for `μ₂(Ω_t)` (`t < 0`), the left derivative
`(μ₂(Ω_t))'_-(0) = -α₁`, and the shape-functional left derivative `F'_-(0) = -16 α₁ < 0`, for
Section 5 of `arXiv:2305.11799v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.mu2_perturbed_upper_bound`, `mu2_perturbed_lower_bound`: rigorous
  `O(t²)` variational bounds on `μ₂(Ω_t)` for small `t < 0`.
* `Papers.arxiv_2305_11799.hasDerivWithinAt_mu2_perturbedSquareOpen`: exact left shape
  derivative `(μ₂(Ω_t))'_-(0) = -α₁`.
* `Papers.arxiv_2305_11799.left_deriv_F_at_zero`: left derivative `F'_-(0) = -16 α₁ < 0` for
  `F(t) = L(Ω_t)² μ₂(Ω_t)`.

## Source correspondence

Rigorizes Section 5 (`main.tex:966-1003`) of `main.tex`
(`arXiv:2305.11799v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE
  NeumannSpectrum
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Real Topology

section QuadraticFormExpansion

private def perturbRemIntegrand (f η : ℝ → ℝ) (t : ℝ)
    (u v : W1p volume unitSquareOpen 2) (y : E2) : ℝ :=
  ((deriv f (y 0) * η (y 1)) ^ 2 + (f (y 0) * deriv η (y 1)) ^ 2) /
    (1 - t * f (y 0) * deriv η (y 1)) * ((W1p.gradient u y) 1 * (W1p.gradient v y) 1)

private def perturbRem (f η : ℝ → ℝ) (t : ℝ) (u v : W1p volume unitSquareOpen 2) : ℝ :=
  ∫ y in (unitSquareOpen : Set E2), perturbRemIntegrand f η t u v y

private theorem abs_perturbRemIntegrand_le {f η : ℝ → ℝ}
    {Mf Mf' Mη Mη' t : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (hd_bd : ∀ y : E2, (1 / 2 : ℝ) ≤ 1 - t * f (y 0) * deriv η (y 1))
    (u v : W1p volume unitSquareOpen 2) (y : E2) :
    |perturbRemIntegrand f η t u v y| ≤
      2 * ((Mf' * Mη) ^ 2 + (Mf * Mη') ^ 2) * (‖W1p.gradient u y‖ * ‖W1p.gradient v y‖) := by
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hMf'_nn : 0 ≤ Mf' := (abs_nonneg _).trans (hMf' 0)
  have hp : |f (y 0) * deriv η (y 1)| ≤ Mf * Mη' := by
    rw [abs_mul]; exact mul_le_mul (hMf _) (hMη' _) (abs_nonneg _) hMf_nn
  have hq : |deriv f (y 0) * η (y 1)| ≤ Mf' * Mη := by
    rw [abs_mul]; exact mul_le_mul (hMf' _) (hMη _) (abs_nonneg _) hMf'_nn
  have hd_pos : 0 < 1 - t * f (y 0) * deriv η (y 1) := by linarith [hd_bd y]
  have hfrac : |((deriv f (y 0) * η (y 1)) ^ 2 + (f (y 0) * deriv η (y 1)) ^ 2) /
      (1 - t * f (y 0) * deriv η (y 1))| ≤ 2 * ((Mf' * Mη) ^ 2 + (Mf * Mη') ^ 2) := by
    rw [abs_div, abs_of_nonneg (by positivity), abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have hnum : (deriv f (y 0) * η (y 1)) ^ 2 + (f (y 0) * deriv η (y 1)) ^ 2 ≤
        (Mf' * Mη) ^ 2 + (Mf * Mη') ^ 2 := by
      rw [← sq_abs (deriv f (y 0) * η (y 1)), ← sq_abs (f (y 0) * deriv η (y 1))]
      gcongr
    calc (deriv f (y 0) * η (y 1)) ^ 2 + (f (y 0) * deriv η (y 1)) ^ 2
        ≤ (Mf' * Mη) ^ 2 + (Mf * Mη') ^ 2 := hnum
      _ = (2 * ((Mf' * Mη) ^ 2 + (Mf * Mη') ^ 2)) * (1 / 2) := by ring
      _ ≤ (2 * ((Mf' * Mη) ^ 2 + (Mf * Mη') ^ 2)) * (1 - t * f (y 0) * deriv η (y 1)) :=
          mul_le_mul_of_nonneg_left (hd_bd y) (by positivity)
  have ha1 : |(W1p.gradient u y) 1| ≤ ‖W1p.gradient u y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W1p.gradient u y) (1 : Fin 2)
  have hb1 : |(W1p.gradient v y) 1| ≤ ‖W1p.gradient v y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W1p.gradient v y) (1 : Fin 2)
  have hg1 : |(W1p.gradient u y) 1 * (W1p.gradient v y) 1| ≤
      ‖W1p.gradient u y‖ * ‖W1p.gradient v y‖ := by
    rw [abs_mul]; exact mul_le_mul ha1 hb1 (abs_nonneg _) (norm_nonneg _)
  dsimp only [perturbRemIntegrand]
  rw [abs_mul]
  exact mul_le_mul hfrac hg1 (abs_nonneg _) (by positivity)

private theorem integrable_perturbRemIntegrand {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mf' Mη Mη' t : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (hd_bd : ∀ y : E2, (1 / 2 : ℝ) ≤ 1 - t * f (y 0) * deriv η (y 1))
    (u v : W1p volume unitSquareOpen 2) :
    Integrable (perturbRemIntegrand f η t u v) (volume.restrict (unitSquareOpen : Set E2)) := by
  have hp_cont : Continuous (fun y : E2 ↦ f (y 0) * deriv η (y 1)) := by
    have := hf.continuous; have := hη.continuous_deriv (by simp); fun_prop
  have hq_cont : Continuous (fun y : E2 ↦ deriv f (y 0) * η (y 1)) := by
    have := hf.continuous_deriv (by simp); have := hη.continuous; fun_prop
  have hr_cont : Continuous (fun y : E2 ↦
      ((deriv f (y 0) * η (y 1)) ^ 2 + (f (y 0) * deriv η (y 1)) ^ 2) /
        (1 - t * f (y 0) * deriv η (y 1))) :=
    ((hq_cont.pow 2).add (hp_cont.pow 2)).div
      (continuous_const.sub ((continuous_const.mul (hf.continuous.comp
        (EuclideanSpace.proj (0 : Fin 2)).continuous)).mul
        ((hη.continuous_deriv (by simp)).comp (EuclideanSpace.proj (1 : Fin 2)).continuous)))
      fun y ↦ ne_of_gt (by linarith [hd_bd y])
  have hgu1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (W1p.gradient u)))
  have hgv1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (W1p.gradient v)))
  refine (((Lp.memLp (W1p.gradient u)).norm.integrable_mul
    (Lp.memLp (W1p.gradient v)).norm).const_mul (2 * ((Mf' * Mη) ^ 2 + (Mf * Mη') ^ 2))).mono'
    (hr_cont.aestronglyMeasurable.mul (hgu1.mul hgv1)) (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_perturbRemIntegrand_le hMf hMf' hMη hMη' hd_bd u v y

private theorem perturbRem_nonneg {f η : ℝ → ℝ} {t : ℝ}
    (hd_bd : ∀ y : E2, (1 / 2 : ℝ) ≤ 1 - t * f (y 0) * deriv η (y 1))
    (u : W1p volume unitSquareOpen 2) : 0 ≤ perturbRem f η t u u := by
  refine integral_nonneg fun y ↦ ?_
  dsimp only [perturbRemIntegrand]
  exact mul_nonneg (div_nonneg (by positivity) (by linarith [hd_bd y])) (mul_self_nonneg _)

private theorem perturbRem_abs_le {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mf' Mη Mη' t : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (hd_bd : ∀ y : E2, (1 / 2 : ℝ) ≤ 1 - t * f (y 0) * deriv η (y 1))
    (u : W1p volume unitSquareOpen 2) :
    |perturbRem f η t u u| ≤ 2 * ((Mf' * Mη) ^ 2 + (Mf * Mη') ^ 2) * ‖W1p.gradient u‖ ^ 2 := by
  let M_R := 2 * ((Mf' * Mη) ^ 2 + (Mf * Mη') ^ 2)
  have hi := integrable_perturbRemIntegrand hf hη hMf hMf' hMη hMη' hd_bd u u
  have hi_bd : Integrable (fun y : E2 ↦ M_R * (‖W1p.gradient u y‖ * ‖W1p.gradient u y‖))
      (volume.restrict (unitSquareOpen : Set E2)) :=
    ((Lp.memLp (W1p.gradient u)).norm.integrable_mul
      (Lp.memLp (W1p.gradient u)).norm).const_mul M_R
  calc |perturbRem f η t u u|
      ≤ ∫ y in (unitSquareOpen : Set E2), |perturbRemIntegrand f η t u u y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y in (unitSquareOpen : Set E2), M_R * (‖W1p.gradient u y‖ * ‖W1p.gradient u y‖) :=
        integral_mono hi.abs hi_bd fun y ↦
          abs_perturbRemIntegrand_le hMf hMf' hMη hMη' hd_bd u u y
    _ = M_R * ∫ y in (unitSquareOpen : Set E2), ‖W1p.gradient u y‖ * ‖W1p.gradient u y‖ :=
        integral_const_mul _ _
    _ ≤ M_R * (‖W1p.gradient u‖ * ‖W1p.gradient u‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_le _ _) (by positivity)
    _ = M_R * ‖W1p.gradient u‖ ^ 2 := by ring

private theorem integrable_perturb_P_term {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mη' : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (u v : W1p volume unitSquareOpen 2) :
    Integrable (fun y : E2 ↦
        Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y)))
      (volume.restrict (unitSquareOpen : Set E2)) := by
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hp_cont : Continuous (fun y : E2 ↦ f (y 0) * deriv η (y 1)) := by
    have := hf.continuous; have := hη.continuous_deriv (by simp); fun_prop
  refine (((Lp.memLp (W1p.value u)).norm.integrable_mul
    (Lp.memLp (W1p.value v)).norm).const_mul (Real.pi ^ 2 * (Mf * Mη'))).mono'
    ((hp_cont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (W1p.value u)).mul
      (Lp.aestronglyMeasurable (W1p.value v)))).const_mul _)
    (.of_forall fun y ↦ ?_)
  have hp : |f (y 0) * deriv η (y 1)| ≤ Mf * Mη' := by
    rw [abs_mul]; exact mul_le_mul (hMf _) (hMη' _) (abs_nonneg _) hMf_nn
  calc ‖Real.pi ^ 2 * (f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y))‖
      = Real.pi ^ 2 *
          (|f (y 0) * deriv η (y 1)| * (‖W1p.value u y‖ * ‖W1p.value v y‖)) := by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
    _ ≤ Real.pi ^ 2 * (Mf * Mη') * (‖W1p.value u y‖ * ‖W1p.value v y‖) := by
        rw [mul_assoc (Real.pi ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hp (by positivity)) (sq_nonneg Real.pi)

private theorem integrable_perturbB_inner {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mf' Mη Mη' : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (u v : W1p volume unitSquareOpen 2) :
    Integrable (fun y : E2 ↦
        ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp), W1p.gradient v y⟫_ℝ)
      (volume.restrict (unitSquareOpen : Set E2)) := by
  have h1 := integrable_hadamard hf hη hMf hMf' hMη hMη' u v
  have hP := integrable_perturb_P_term hf hη hMf hMη' u v
  exact (h1.sub hP).congr (.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)

private theorem weightedDirichletBilin_perturb_eq {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mf' Mη Mη' t : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (hA : IsUniformlyEllipticMatrix unitSquareOpen
      (pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)))
    (hd_bd : ∀ y : E2, (1 / 2 : ℝ) ≤ 1 - t * f (y 0) * deriv η (y 1))
    (hmat : ∀ y : E2,
      pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y =
        1 + t • perturbBMatrix f η y + t ^ 2 • perturbRMatrix f η t y)
    (u v : W1p volume unitSquareOpen 2) :
    weightedDirichletBilin unitSquareOpen
        (pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)) hA u v =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
        t * (∫ y in (unitSquareOpen : Set E2),
          ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp), W1p.gradient v y⟫_ℝ) +
        t ^ 2 * perturbRem f η t u v := by
  let μQ := volume.restrict (unitSquareOpen : Set E2)
  let f0 : E2 → ℝ := fun y ↦ ⟪W1p.gradient u y, W1p.gradient v y⟫_ℝ
  let fB : E2 → ℝ := fun y ↦
    t * ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp), W1p.gradient v y⟫_ℝ
  let fR : E2 → ℝ := fun y ↦ t ^ 2 * perturbRemIntegrand f η t u v y
  have hi0 : Integrable f0 μQ :=
    ((Lp.memLp (W1p.gradient u)).norm.integrable_mul
      (Lp.memLp (W1p.gradient v)).norm).mono'
      (continuous_inner.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (W1p.gradient u)).prodMk
          (Lp.aestronglyMeasurable (W1p.gradient v))))
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hiB : Integrable fB μQ :=
    (integrable_perturbB_inner hf hη hMf hMf' hMη hMη' u v).const_mul t
  have hiR : Integrable fR μQ :=
    (integrable_perturbRemIntegrand hf hη hMf hMf' hMη hMη' hd_bd u v).const_mul (t ^ 2)
  rw [weightedDirichletBilin_apply]
  have hae : (fun y : E2 ↦ ⟪WithLp.toLp 2 (pullbackMatrix (perturbInv f η t)
      (deformMap (boundaryPerturbField f η) t) y *ᵥ (W1p.gradient u y).ofLp),
      W1p.gradient v y⟫_ℝ) =ᵐ[μQ] fun y ↦ (f0 y + fB y) + fR y := by
    refine .of_forall fun y ↦ ?_
    dsimp only [f0, fB, fR]
    rw [hmat y]
    simp only [perturbRemIntegrand, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
      perturbRMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, RCLike.inner_apply, conj_trivial]
    ring
  have hadd1 := integral_add hi0 hiB
  have hadd2 := integral_add (hi0.add hiB) hiR
  have hlin : (∫ y, f0 y ∂μQ) = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
    rw [L2.inner_def]
  rw [integral_congr_ae hae]
  change (∫ y, (f0 + fB) y + fR y ∂μQ) = _
  rw [hadd2]
  change (∫ y, f0 y + fB y ∂μQ) + (∫ y, fR y ∂μQ) = _
  rw [hadd1, hlin]
  dsimp only [fB, fR, μQ, perturbRem]
  rw [integral_const_mul, integral_const_mul]

private theorem weightedDirichletBilin_sub_pi_sq_weightedL2Bilin {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    {Mf Mf' Mη Mη' t : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (hA : IsUniformlyEllipticMatrix unitSquareOpen
      (pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)))
    (hw : IsUniformlyBoundedPosWeight unitSquareOpen
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)))
    (hd_bd : ∀ y : E2, (1 / 2 : ℝ) ≤ 1 - t * f (y 0) * deriv η (y 1))
    (hwt : ∀ y : E2,
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y)⁻¹ =
        1 - t * f (y 0) * deriv η (y 1))
    (hmat : ∀ y : E2,
      pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y =
        1 + t • perturbBMatrix f η y + t ^ 2 • perturbRMatrix f η t y)
    (u v : W1p volume unitSquareOpen 2) :
    weightedDirichletBilin unitSquareOpen
        (pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)) hA u v -
      Real.pi ^ 2 * weightedL2Bilin unitSquareOpen
        (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)) hw u v =
      (⟪W1p.gradient u, W1p.gradient v⟫_ℝ - Real.pi ^ 2 * ⟪W1p.value u, W1p.value v⟫_ℝ) +
        t * hadamardBilin hf hη hMf hMf' hMη hMη' u v +
        t ^ 2 * perturbRem f η t u v := by
  have hP := integrable_perturb_P_term hf hη hMf hMη' u v
  have hB := integrable_perturbB_inner hf hη hMf hMf' hMη hMη' u v
  have hH : hadamardBilin hf hη hMf hMf' hMη hMη' u v =
      (∫ y in (unitSquareOpen : Set E2),
        ⟪WithLp.toLp 2 (perturbBMatrix f η y *ᵥ (W1p.gradient u y).ofLp), W1p.gradient v y⟫_ℝ) +
      Real.pi ^ 2 * ∫ y in (unitSquareOpen : Set E2),
        f (y 0) * deriv η (y 1) * (W1p.value u y * W1p.value v y) := by
    rw [hadamardBilin_apply, integral_add hB hP, integral_const_mul]
  rw [weightedDirichletBilin_perturb_eq hf hη hMf hMf' hMη hMη' hA hd_bd hmat u v,
    weightedL2Bilin_perturb_eq hf hη hMf hMη' hw hwt u v, hH]
  ring

private theorem inner_grad_squareEig1 (v : W1p volume unitSquareOpen 2) :
    ⟪W1p.gradient squareEig1W1p, W1p.gradient v⟫_ℝ =
      Real.pi ^ 2 * ⟪W1p.value squareEig1W1p, W1p.value v⟫_ℝ := by
  have h := neumannDirichletBilin_squareEig1W1p v
  rwa [TauCeti.PDE.neumannDirichletBilin_apply, TauCeti.PDE.neumannL2Bilin_apply] at h

private theorem inner_grad_squareEig2 (v : W1p volume unitSquareOpen 2) :
    ⟪W1p.gradient squareEig2W1p, W1p.gradient v⟫_ℝ =
      Real.pi ^ 2 * ⟪W1p.value squareEig2W1p, W1p.value v⟫_ℝ := by
  have h := neumannDirichletBilin_squareEig2W1p v
  rwa [TauCeti.PDE.neumannDirichletBilin_apply, TauCeti.PDE.neumannL2Bilin_apply] at h

private theorem bilin_sub_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm) (u e : E) (c : ℝ) :
    B (u - c • e) (u - c • e) = B u u - 2 * c * B e u + c ^ 2 * B e e := by
  have hsym : B u e = B e u := hB.eq u e
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hsym]
  ring

private theorem bilin_add_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB : ∀ x y, B x y = B y x) (u z : E) :
    B (u + z) (u + z) = B u u + 2 * B u z + B z z := by
  have hsym : B z u = B u z := hB z u
  simp only [map_add, LinearMap.add_apply, hsym]; ring

private theorem bilin_ortho_shift {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (u e : E) (c : ℝ) (hc : c * B e e = B e u) :
    B e (u - c • e) = 0 := by
  rw [map_sub, map_smul, smul_eq_mul, hc, sub_self]

private theorem bilin_sub_smul_ortho {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm) (u e : E) (c : ℝ) (hc : c * B e e = B e u) :
    B (u - c • e) (u - c • e) = B u u - c ^ 2 * B e e := by
  rw [bilin_sub_smul_eq B hB u e c, ← hc]; ring

private theorem gradient_sub_smul_constOne (u : W1p volume unitSquareOpen 2) (c : ℝ) :
    W1p.gradient (u - c • constOneW1p) = W1p.gradient u := by
  have hL : W1p.gradient (u - c • constOneW1p) =
      W1p.gradient u - c • W1p.gradient constOneW1p := by
    simp only [← W1p.gradientL_apply, map_sub, map_smul]
  rw [hL, gradient_constOneW1p, smul_zero, sub_zero]

private theorem weightedDirichletBilin_eq_of_gradient_eq {Ω : Opens E2}
    {A : E2 → Matrix (Fin 2) (Fin 2) ℝ} (hA : IsUniformlyEllipticMatrix Ω A)
    {u v : W1p volume Ω 2} (huv : W1p.gradient u = W1p.gradient v) :
    weightedDirichletBilin Ω A hA u u = weightedDirichletBilin Ω A hA v v := by
  rw [weightedDirichletBilin_apply, weightedDirichletBilin_apply, huv]

end QuadraticFormExpansion

section AlgebraicBoundHelpers

private theorem upper_bound_quad_alg
    {a_ww b_ww a_u1 b_u1 b_e0 c₁ t α₁ M_R Mp rem : ℝ}
    (hb_ww_ge : (1 / 2 : ℝ) ≤ b_ww) (hb_e0_nn : 0 ≤ b_e0) (hb_e0_le : b_e0 ≤ 3 / 2)
    (ht_le_one : |t| ≤ 1) (hM_R : 0 ≤ M_R) (hMp : 0 ≤ Mp)
    (h_u1_exp : a_u1 - Real.pi ^ 2 * b_u1 = -α₁ * t + t ^ 2 * rem)
    (hrem_bd : rem ≤ M_R * Real.pi ^ 2)
    (hbu1_bd : |b_u1 - 1| ≤ |t| * Mp)
    (hc1_sq : c₁ ^ 2 ≤ 4 * Mp ^ 2 * t ^ 2)
    (ha_eq : a_ww = a_u1)
    (hb_eq : b_ww = b_u1 - c₁ ^ 2 * b_e0) :
    let C₀ : ℝ := M_R * Real.pi ^ 2 + |α₁| * Mp + (Real.pi ^ 2 + |α₁|) * (4 * Mp ^ 2) * (3 / 2)
    a_ww / b_ww ≤ Real.pi ^ 2 - α₁ * t + (2 * C₀) * t ^ 2 := by
  intro C₀
  have hα_bu1 : α₁ * t * b_u1 ≤ α₁ * t + |α₁| * Mp * t ^ 2 := by
    have hdiff : α₁ * t * b_u1 - α₁ * t = (α₁ * t) * (b_u1 - 1) := by ring
    have habs : |(α₁ * t) * (b_u1 - 1)| ≤ |α₁| * Mp * t ^ 2 := by
      rw [abs_mul, abs_mul]
      calc |α₁| * |t| * |b_u1 - 1| ≤ |α₁| * |t| * (|t| * Mp) := by gcongr
        _ = |α₁| * Mp * |t| ^ 2 := by ring
        _ = |α₁| * Mp * t ^ 2 := by rw [sq_abs]
    linarith [(abs_le.mp habs).2]
  have hquad_c1 : (Real.pi ^ 2 - α₁ * t) * c₁ ^ 2 * b_e0 ≤
      (Real.pi ^ 2 + |α₁|) * (4 * Mp ^ 2) * (3 / 2) * t ^ 2 := by
    have hp1 : Real.pi ^ 2 - α₁ * t ≤ Real.pi ^ 2 + |α₁| := by
      have hab : |α₁ * t| ≤ |α₁| := by
        rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left ht_le_one (abs_nonneg α₁)
      linarith [(abs_le.mp hab).1]
    rcases le_or_gt 0 (Real.pi ^ 2 - α₁ * t) with hnn | hneg
    · calc (Real.pi ^ 2 - α₁ * t) * c₁ ^ 2 * b_e0
          ≤ (Real.pi ^ 2 + |α₁|) * (4 * Mp ^ 2 * t ^ 2) * (3 / 2) := by gcongr
        _ = (Real.pi ^ 2 + |α₁|) * (4 * Mp ^ 2) * (3 / 2) * t ^ 2 := by ring
    · have hcb : 0 ≤ c₁ ^ 2 * b_e0 := mul_nonneg (sq_nonneg c₁) hb_e0_nn
      have h0 : (Real.pi ^ 2 - α₁ * t) * c₁ ^ 2 * b_e0 ≤ 0 := by
        rw [mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg hneg.le hcb
      exact h0.trans (by positivity)
  have hdiff_le : a_ww - (Real.pi ^ 2 - α₁ * t) * b_ww ≤ C₀ * t ^ 2 := by
    have heq_main : a_ww - (Real.pi ^ 2 - α₁ * t) * b_ww =
        (a_u1 - Real.pi ^ 2 * b_u1) + α₁ * t * b_u1 + (Real.pi ^ 2 - α₁ * t) * c₁ ^ 2 * b_e0 := by
      rw [ha_eq, hb_eq]; ring
    have ht2 : t ^ 2 * rem ≤ t ^ 2 * (M_R * Real.pi ^ 2) :=
      mul_le_mul_of_nonneg_left hrem_bd (sq_nonneg t)
    dsimp only [C₀]
    linarith [heq_main, h_u1_exp]
  rw [div_le_iff₀ (by linarith : 0 < b_ww)]
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC_step : C₀ * t ^ 2 ≤ (2 * C₀ * t ^ 2) * b_ww := by
    calc C₀ * t ^ 2 = (2 * C₀ * t ^ 2) * (1 / 2) := by ring
      _ ≤ (2 * C₀ * t ^ 2) * b_ww := mul_le_mul_of_nonneg_left hb_ww_ge (by positivity)
  linarith

private theorem lower_bound_quad_alg
    {a_ww b_ww nw_sq nv_sq gv_sq c₀ c₁ c₂ Huu Huz Hzz rem α₁ α₂ t Mp K_g K_v : ℝ}
    (hα₁_pos : 0 < α₁) (hα₁_lt : α₁ < α₂)
    (ht_le0 : t ≤ 0) (ht_le_one : |t| ≤ 1)
    (ht_α : |t| * α₁ ≤ Real.pi ^ 2 / 4)
    (hMp : 0 ≤ Mp) (hKv : 0 ≤ K_v)
    (hnv_nn : 0 ≤ nv_sq) (hbw_ge : (1 / 2 : ℝ) * nw_sq ≤ b_ww)
    (hnw_sq : nw_sq = c₀ ^ 2 + (c₁ ^ 2 + c₂ ^ 2) + nv_sq)
    (hgap : 2 * Real.pi ^ 2 * nv_sq ≤ gv_sq)
    (hc₀_sq : c₀ ^ 2 ≤ Mp ^ 2 * t ^ 2 * nw_sq)
    (hH_uu : Huu = -α₁ * c₁ ^ 2 - α₂ * c₂ ^ 2)
    (h2tHuz : |2 * t * Huz| ≤ (1 / 8) * gv_sq + (Real.pi ^ 2 / 8) * nv_sq +
      (8 * (K_g * Real.pi) ^ 2 + 8 * (K_v / Real.pi) ^ 2 + 2 * K_v * Mp) * t ^ 2 * nw_sq)
    (htHzz : |t * Hzz| ≤ (1 / 8) * gv_sq + (Real.pi ^ 2 / 8) * nv_sq +
      K_v * Mp ^ 2 * t ^ 2 * nw_sq)
    (hb_sub : |b_ww - nw_sq| ≤ |t| * Mp * nw_sq)
    (hrem_nn : 0 ≤ rem)
    (hexp : a_ww - Real.pi ^ 2 * b_ww =
      (gv_sq - Real.pi ^ 2 * nv_sq) - Real.pi ^ 2 * c₀ ^ 2 +
        t * (Huu + 2 * Huz + Hzz) + t ^ 2 * rem) :
    let C₀ : ℝ := Real.pi ^ 2 * Mp ^ 2 + α₁ * Mp ^ 2 + α₁ * Mp +
      8 * (K_g * Real.pi) ^ 2 + 8 * (K_v / Real.pi) ^ 2 + 2 * K_v * Mp + K_v * Mp ^ 2
    (Real.pi ^ 2 - α₁ * t - (2 * C₀) * t ^ 2) * b_ww ≤ a_ww := by
  intro C₀
  have hα_bww : |α₁ * t * b_ww - α₁ * t * nw_sq| ≤ α₁ * Mp * t ^ 2 * nw_sq := by
    have heq : α₁ * t * b_ww - α₁ * t * nw_sq = (α₁ * t) * (b_ww - nw_sq) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_pos hα₁_pos]
    calc α₁ * |t| * |b_ww - nw_sq| ≤ α₁ * |t| * (|t| * Mp * nw_sq) := by gcongr
      _ = α₁ * Mp * |t| ^ 2 * nw_sq := by ring
      _ = α₁ * Mp * t ^ 2 * nw_sq := by rw [sq_abs]
  have hα_c₀ : |α₁ * t * c₀ ^ 2| ≤ α₁ * Mp ^ 2 * t ^ 2 * nw_sq := by
    rw [abs_mul, abs_mul, abs_of_pos hα₁_pos, abs_of_nonneg (sq_nonneg c₀)]
    calc α₁ * |t| * c₀ ^ 2 ≤ α₁ * 1 * (Mp ^ 2 * t ^ 2 * nw_sq) := by gcongr
      _ = α₁ * Mp ^ 2 * t ^ 2 * nw_sq := by ring
  have hα_v : |α₁ * t * nv_sq| ≤ (Real.pi ^ 2 / 4) * nv_sq := by
    rw [abs_mul, abs_mul, abs_of_pos hα₁_pos, abs_of_nonneg hnv_nn]
    calc α₁ * |t| * nv_sq = (|t| * α₁) * nv_sq := by ring
      _ ≤ (Real.pi ^ 2 / 4) * nv_sq := by gcongr
  have hc2_nn : 0 ≤ (-t) * (α₂ - α₁) * c₂ ^ 2 :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr ht_le0) (sub_nonneg.mpr hα₁_lt.le)) (sq_nonneg c₂)
  have ht2_rem : 0 ≤ t ^ 2 * rem := mul_nonneg (sq_nonneg t) hrem_nn
  have hgap_split : (1 / 4 : ℝ) * gv_sq + (Real.pi ^ 2 / 2) * nv_sq ≤
      gv_sq - Real.pi ^ 2 * nv_sq := by linarith
  have hpi_c0 : Real.pi ^ 2 * c₀ ^ 2 ≤ Real.pi ^ 2 * Mp ^ 2 * t ^ 2 * nw_sq := by
    have := mul_le_mul_of_nonneg_left hc₀_sq (sq_nonneg Real.pi)
    linarith
  have hexp2 : a_ww - (Real.pi ^ 2 - α₁ * t) * b_ww =
      (gv_sq - Real.pi ^ 2 * nv_sq) - Real.pi ^ 2 * c₀ ^ 2 +
        (-t) * (α₂ - α₁) * c₂ ^ 2 + 2 * t * Huz + t * Hzz +
        (α₁ * t * b_ww - α₁ * t * nw_sq) +
        α₁ * t * c₀ ^ 2 + α₁ * t * nv_sq + t ^ 2 * rem := by
    calc a_ww - (Real.pi ^ 2 - α₁ * t) * b_ww
        = (a_ww - Real.pi ^ 2 * b_ww) + α₁ * t * b_ww := by ring
      _ = (gv_sq - Real.pi ^ 2 * nv_sq) - Real.pi ^ 2 * c₀ ^ 2 +
            t * ((-α₁ * c₁ ^ 2 - α₂ * c₂ ^ 2) + 2 * Huz + Hzz) + t ^ 2 * rem +
            α₁ * t * (c₀ ^ 2 + (c₁ ^ 2 + c₂ ^ 2) + nv_sq) +
            (α₁ * t * b_ww - α₁ * t * nw_sq) := by
          rw [hexp, hH_uu, ← hnw_sq]; ring
      _ = _ := by ring
  have h_main : -C₀ * t ^ 2 * nw_sq ≤ a_ww - (Real.pi ^ 2 - α₁ * t) * b_ww := by
    have h2t := (abs_le.mp h2tHuz).1
    have htzz := (abs_le.mp htHzz).1
    have hbw := (abs_le.mp hα_bww).1
    have hαc0 := (abs_le.mp hα_c₀).1
    have hαv := (abs_le.mp hα_v).1
    dsimp only [C₀]
    linarith
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hmul : C₀ * t ^ 2 * nw_sq ≤ (2 * C₀) * t ^ 2 * b_ww := by
    calc C₀ * t ^ 2 * nw_sq = (2 * C₀ * t ^ 2) * ((1 / 2) * nw_sq) := by ring
      _ ≤ (2 * C₀ * t ^ 2) * b_ww := mul_le_mul_of_nonneg_left hbw_ge (by positivity)
      _ = (2 * C₀) * t ^ 2 * b_ww := by ring
  linarith

private theorem h2tHuz_alg
    {Huz nu gv nv hz c₀ t Mp K_g K_v nw : ℝ}
    (hKv : 0 ≤ K_v) (hnu_nn : 0 ≤ nu)
    (hnu_le : nu ≤ nw) (hz_le : hz ≤ |c₀| + nv) (hc₀_bd : |c₀| ≤ |t| * Mp * nw)
    (hle : |Huz| ≤ K_g * (Real.pi * nu) * gv + K_v * nu * hz) :
    |2 * t * Huz| ≤ (1 / 8) * gv ^ 2 + (Real.pi ^ 2 / 8) * nv ^ 2 +
      (8 * (K_g * Real.pi) ^ 2 + 8 * (K_v / Real.pi) ^ 2 + 2 * K_v * Mp) *
        t ^ 2 * nw ^ 2 := by
  have hnw_nn : 0 ≤ nw := hnu_nn.trans hnu_le
  have hbd1 : 2 * |t| * (K_g * (Real.pi * nu) * gv) ≤
      (1 / 8) * gv ^ 2 + 8 * (K_g * Real.pi) ^ 2 * t ^ 2 * nu ^ 2 := by
    have hsq : 0 ≤ (gv - 8 * (K_g * Real.pi) * |t| * nu) ^ 2 := sq_nonneg _
    have hid : (1 / 8) * gv ^ 2 + 8 * (K_g * Real.pi) ^ 2 * t ^ 2 * nu ^ 2 -
        2 * |t| * (K_g * (Real.pi * nu) * gv) =
        (1 / 8) * (gv - 8 * (K_g * Real.pi) * |t| * nu) ^ 2 := by
      rw [← sq_abs t]; ring
    linarith
  have hbd2 : 2 * |t| * (K_v * nu * nv) ≤
      (Real.pi ^ 2 / 8) * nv ^ 2 + 8 * (K_v / Real.pi) ^ 2 * t ^ 2 * nu ^ 2 := by
    have hsq : 0 ≤ (Real.pi * nv - 8 * (K_v / Real.pi) * |t| * nu) ^ 2 := sq_nonneg _
    have hpi : (K_v / Real.pi) * Real.pi = K_v := div_mul_cancel₀ _ Real.pi_pos.ne'
    have hid : (Real.pi ^ 2 / 8) * nv ^ 2 + 8 * (K_v / Real.pi) ^ 2 * t ^ 2 * nu ^ 2 -
        2 * |t| * (((K_v / Real.pi) * Real.pi) * nu * nv) =
        (1 / 8) * (Real.pi * nv - 8 * (K_v / Real.pi) * |t| * nu) ^ 2 := by
      rw [← sq_abs t]; ring
    rw [hpi] at hid
    linarith
  have hbd3 : 2 * |t| * (K_v * nu * |c₀|) ≤ 2 * K_v * Mp * t ^ 2 * nw ^ 2 := by
    calc 2 * |t| * (K_v * nu * |c₀|)
        ≤ 2 * |t| * (K_v * nw * (|t| * Mp * nw)) := by gcongr
      _ = 2 * K_v * Mp * |t| ^ 2 * nw ^ 2 := by ring
      _ = 2 * K_v * Mp * t ^ 2 * nw ^ 2 := by rw [sq_abs]
  have hnu_sq : nu ^ 2 ≤ nw ^ 2 := sq_le_sq' (by linarith) hnu_le
  have hbd1' : 8 * (K_g * Real.pi) ^ 2 * t ^ 2 * nu ^ 2 ≤
      8 * (K_g * Real.pi) ^ 2 * t ^ 2 * nw ^ 2 := by gcongr
  have hbd2' : 8 * (K_v / Real.pi) ^ 2 * t ^ 2 * nu ^ 2 ≤
      8 * (K_v / Real.pi) ^ 2 * t ^ 2 * nw ^ 2 := by gcongr
  calc |2 * t * Huz| = 2 * |t| * |Huz| := by rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    _ ≤ 2 * |t| * (K_g * (Real.pi * nu) * gv + K_v * nu * hz) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ 2 * |t| * (K_g * (Real.pi * nu) * gv + K_v * nu * (|c₀| + nv)) := by gcongr
    _ = 2 * |t| * (K_g * (Real.pi * nu) * gv) + 2 * |t| * (K_v * nu * nv) +
          2 * |t| * (K_v * nu * |c₀|) := by ring
    _ ≤ _ := by linarith

private theorem htHzz_alg
    {Hzz gv nv c₀ t Mp K_g K_v nw : ℝ}
    (hKv : 0 ≤ K_v) (ht_Kg : |t| * K_g ≤ 1 / 8) (ht_Kv : |t| * K_v ≤ Real.pi ^ 2 / 8)
    (ht_le_one : |t| ≤ 1) (hc₀_sq : c₀ ^ 2 ≤ Mp ^ 2 * t ^ 2 * nw ^ 2)
    (hle : |Hzz| ≤ K_g * gv ^ 2 + K_v * (c₀ ^ 2 + nv ^ 2)) :
    |t * Hzz| ≤ (1 / 8) * gv ^ 2 + (Real.pi ^ 2 / 8) * nv ^ 2 +
      K_v * Mp ^ 2 * t ^ 2 * nw ^ 2 := by
  have h1 : |t| * (K_g * gv ^ 2) ≤ (1 / 8) * gv ^ 2 := by
    calc |t| * (K_g * gv ^ 2) = (|t| * K_g) * gv ^ 2 := by ring
      _ ≤ (1 / 8) * gv ^ 2 := mul_le_mul_of_nonneg_right ht_Kg (sq_nonneg gv)
  have h2 : |t| * (K_v * nv ^ 2) ≤ (Real.pi ^ 2 / 8) * nv ^ 2 := by
    calc |t| * (K_v * nv ^ 2) = (|t| * K_v) * nv ^ 2 := by ring
      _ ≤ (Real.pi ^ 2 / 8) * nv ^ 2 := mul_le_mul_of_nonneg_right ht_Kv (sq_nonneg nv)
  have h3 : |t| * (K_v * c₀ ^ 2) ≤ K_v * Mp ^ 2 * t ^ 2 * nw ^ 2 := by
    calc |t| * (K_v * c₀ ^ 2) ≤ 1 * (K_v * (Mp ^ 2 * t ^ 2 * nw ^ 2)) := by gcongr
      _ = K_v * Mp ^ 2 * t ^ 2 * nw ^ 2 := by ring
  calc |t * Hzz| = |t| * |Hzz| := abs_mul t Hzz
    _ ≤ |t| * (K_g * gv ^ 2 + K_v * (c₀ ^ 2 + nv ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg t)
    _ = |t| * (K_g * gv ^ 2) + |t| * (K_v * nv ^ 2) + |t| * (K_v * c₀ ^ 2) := by ring
    _ ≤ _ := by linarith

private theorem lower_exp_alg {aw bw pi2 gw nw gv nv c0 c1 c2 t Huu Huz Hzz Hww rem : ℝ}
    (h1 : aw - pi2 * bw = (gw - pi2 * nw) + t * Hww + t ^ 2 * rem)
    (hg : gw = pi2 * (c1 ^ 2 + c2 ^ 2) + gv)
    (hn : nw = c0 ^ 2 + (c1 ^ 2 + c2 ^ 2) + nv)
    (hH : Hww = Huu + 2 * Huz + Hzz) :
    aw - pi2 * bw =
      (gv - pi2 * nv) - pi2 * c0 ^ 2 + t * (Huu + 2 * Huz + Hzz) + t ^ 2 * rem := by
  rw [h1, hg, hn, hH]; ring

end AlgebraicBoundHelpers

section UnitSquareProjectionHelpers

private theorem x0_inner_x0 : ⟪W1p.value constOneW1p, W1p.value constOneW1p⟫_ℝ = 1 :=
  unitSquare_basis_inner.1

private theorem x0_inner_x1 : ⟪W1p.value constOneW1p, W1p.value squareEig1W1p⟫_ℝ = 0 :=
  unitSquare_basis_inner.2.1

private theorem x0_inner_x2 : ⟪W1p.value constOneW1p, W1p.value squareEig2W1p⟫_ℝ = 0 :=
  unitSquare_basis_inner.2.2.1

private theorem x1_inner_x1 : ⟪W1p.value squareEig1W1p, W1p.value squareEig1W1p⟫_ℝ = 1 :=
  unitSquare_basis_inner.2.2.2.1

private theorem x1_inner_x2 : ⟪W1p.value squareEig1W1p, W1p.value squareEig2W1p⟫_ℝ = 0 :=
  unitSquare_basis_inner.2.2.2.2.1

private theorem x2_inner_x2 : ⟪W1p.value squareEig2W1p, W1p.value squareEig2W1p⟫_ℝ = 1 :=
  unitSquare_basis_inner.2.2.2.2.2

private theorem x1_inner_x0 : ⟪W1p.value squareEig1W1p, W1p.value constOneW1p⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact x0_inner_x1

private theorem x2_inner_x0 : ⟪W1p.value squareEig2W1p, W1p.value constOneW1p⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact x0_inner_x2

private theorem x2_inner_x1 : ⟪W1p.value squareEig2W1p, W1p.value squareEig1W1p⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact x1_inner_x2

private theorem norm_val_x0 : ‖W1p.value constOneW1p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, x0_inner_x0, one_pow]

private theorem norm_val_x1 : ‖W1p.value squareEig1W1p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, x1_inner_x1, one_pow]

private theorem norm_val_x2 : ‖W1p.value squareEig2W1p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, x2_inner_x2, one_pow]

private theorem inner_grad_x1_x1 :
    ⟪W1p.gradient squareEig1W1p, W1p.gradient squareEig1W1p⟫_ℝ = Real.pi ^ 2 := by
  rw [inner_grad_squareEig1, x1_inner_x1, mul_one]

private theorem inner_grad_x1_x2 :
    ⟪W1p.gradient squareEig1W1p, W1p.gradient squareEig2W1p⟫_ℝ = 0 := by
  rw [inner_grad_squareEig1, x1_inner_x2, mul_zero]

private theorem inner_grad_x2_x2 :
    ⟪W1p.gradient squareEig2W1p, W1p.gradient squareEig2W1p⟫_ℝ = Real.pi ^ 2 := by
  rw [inner_grad_squareEig2, x2_inner_x2, mul_one]

private theorem norm_grad_x1_sq : ‖W1p.gradient squareEig1W1p‖ ^ 2 = Real.pi ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_grad_x1_x1]

private theorem norm_grad_x2_sq : ‖W1p.gradient squareEig2W1p‖ ^ 2 = Real.pi ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_grad_x2_x2]

private theorem norm_sq_add_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, h, mul_zero, add_zero]

private theorem norm_sq_smul_add_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₁ e₂ : E} (h : ⟪e₁, e₂⟫_ℝ = 0) (a b : ℝ) :
    ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 * ‖e₁‖ ^ 2 + b ^ 2 * ‖e₂‖ ^ 2 := by
  have h1 : ⟪a • e₁, b • e₂⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]
  rw [norm_sq_add_of_inner_eq_zero h1, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]

private def sqProjC0 (w : W1p volume unitSquareOpen 2) : ℝ :=
  ⟪W1p.value constOneW1p, W1p.value w⟫_ℝ

private def sqProjC1 (w : W1p volume unitSquareOpen 2) : ℝ :=
  ⟪W1p.value squareEig1W1p, W1p.value w⟫_ℝ

private def sqProjC2 (w : W1p volume unitSquareOpen 2) : ℝ :=
  ⟪W1p.value squareEig2W1p, W1p.value w⟫_ℝ

private def sqProjU (w : W1p volume unitSquareOpen 2) : W1p volume unitSquareOpen 2 :=
  sqProjC1 w • squareEig1W1p + sqProjC2 w • squareEig2W1p

private def sqProjV (w : W1p volume unitSquareOpen 2) : W1p volume unitSquareOpen 2 :=
  w - (sqProjC0 w • constOneW1p + sqProjU w)

private def sqProjZ (w : W1p volume unitSquareOpen 2) : W1p volume unitSquareOpen 2 :=
  sqProjC0 w • constOneW1p + sqProjV w

private theorem sqProj_eq (w : W1p volume unitSquareOpen 2) :
    w = sqProjU w + sqProjZ w := by
  simp only [sqProjV, sqProjZ]; abel

private theorem sqProjV_val (w : W1p volume unitSquareOpen 2) :
    W1p.value (sqProjV w) = W1p.value w - (sqProjC0 w • W1p.value constOneW1p +
      (sqProjC1 w • W1p.value squareEig1W1p + sqProjC2 w • W1p.value squareEig2W1p)) := by
  simp only [sqProjV, sqProjU, ← W1p.valueL_apply, map_sub, map_add, map_smul]

private theorem sqProjV_inner_x0 (w : W1p volume unitSquareOpen 2) :
    ⟪W1p.value constOneW1p, W1p.value (sqProjV w)⟫_ℝ = 0 := by
  rw [sqProjV_val, inner_sub_right, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, x0_inner_x0, x0_inner_x1, x0_inner_x2]
  simp only [mul_one, mul_zero, add_zero, sub_self, sqProjC0]

private theorem sqProjV_inner_x1 (w : W1p volume unitSquareOpen 2) :
    ⟪W1p.value squareEig1W1p, W1p.value (sqProjV w)⟫_ℝ = 0 := by
  rw [sqProjV_val, inner_sub_right, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, x1_inner_x0, x1_inner_x1, x1_inner_x2]
  simp only [mul_one, mul_zero, zero_add, add_zero, sub_self, sqProjC1]

private theorem sqProjV_inner_x2 (w : W1p volume unitSquareOpen 2) :
    ⟪W1p.value squareEig2W1p, W1p.value (sqProjV w)⟫_ℝ = 0 := by
  rw [sqProjV_val, inner_sub_right, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, x2_inner_x0, x2_inner_x1, x2_inner_x2]
  simp only [mul_one, mul_zero, zero_add, sub_self, sqProjC2]

private theorem sqProjV_gap (w : W1p volume unitSquareOpen 2) :
    2 * Real.pi ^ 2 * ‖W1p.value (sqProjV w)‖ ^ 2 ≤ ‖W1p.gradient (sqProjV w)‖ ^ 2 := by
  have h0 : ∫ y in (unitSquareOpen : Set E2), W1p.value (sqProjV w) y = 0 := by
    have hae : (fun y : E2 ↦ ⟪(W1p.value constOneW1p : E2 → ℝ) y,
        (W1p.value (sqProjV w) : E2 → ℝ) y⟫_ℝ) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ W1p.value (sqProjV w) y :=
      value_constOneW1p_ae.mono fun y hy ↦ by
        dsimp only; rw [hy]; simp only [RCLike.inner_apply, conj_trivial]; ring
    have h := sqProjV_inner_x0 w
    rwa [L2.inner_def, integral_congr_ae hae] at h
  have h1 : ∫ y in (unitSquareOpen : Set E2), squareEig1 y * W1p.value (sqProjV w) y = 0 := by
    have hae : (fun y : E2 ↦ ⟪(W1p.value squareEig1W1p : E2 → ℝ) y,
        (W1p.value (sqProjV w) : E2 → ℝ) y⟫_ℝ) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ squareEig1 y * W1p.value (sqProjV w) y :=
      value_squareEig1W1p_ae.mono fun y hy ↦ by
        dsimp only; rw [hy]; simp only [RCLike.inner_apply, conj_trivial]; ring
    have h := sqProjV_inner_x1 w
    rwa [L2.inner_def, integral_congr_ae hae] at h
  have h2 : ∫ y in (unitSquareOpen : Set E2), squareEig2 y * W1p.value (sqProjV w) y = 0 := by
    have hae : (fun y : E2 ↦ ⟪(W1p.value squareEig2W1p : E2 → ℝ) y,
        (W1p.value (sqProjV w) : E2 → ℝ) y⟫_ℝ) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
        fun y ↦ squareEig2 y * W1p.value (sqProjV w) y :=
      value_squareEig2W1p_ae.mono fun y hy ↦ by
        dsimp only; rw [hy]; simp only [RCLike.inner_apply, conj_trivial]; ring
    have h := sqProjV_inner_x2 w
    rwa [L2.inner_def, integral_congr_ae hae] at h
  exact two_mul_pi_sq_le_grad_sq_of_ortho (sqProjV w) h0 h1 h2

private theorem sqProjU_norm_sq (w : W1p volume unitSquareOpen 2) :
    ‖W1p.value (sqProjU w)‖ ^ 2 = sqProjC1 w ^ 2 + sqProjC2 w ^ 2 := by
  have hu_val : W1p.value (sqProjU w) =
      sqProjC1 w • W1p.value squareEig1W1p + sqProjC2 w • W1p.value squareEig2W1p := by
    simp only [sqProjU, ← W1p.valueL_apply, map_add, map_smul]
  rw [hu_val, norm_sq_smul_add_smul x1_inner_x2, norm_val_x1, norm_val_x2, one_pow, mul_one,
    mul_one]

private theorem sqProjW_norm_sq (w : W1p volume unitSquareOpen 2) :
    ‖W1p.value w‖ ^ 2 =
      sqProjC0 w ^ 2 + (sqProjC1 w ^ 2 + sqProjC2 w ^ 2) + ‖W1p.value (sqProjV w)‖ ^ 2 := by
  let f12 : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set E2)) :=
    sqProjC1 w • W1p.value squareEig1W1p + sqProjC2 w • W1p.value squareEig2W1p
  let f3 : Lp ℝ 2 (volume.restrict (unitSquareOpen : Set E2)) :=
    sqProjC0 w • W1p.value constOneW1p + f12
  have hw_val : W1p.value w = f3 + W1p.value (sqProjV w) := by
    rw [sqProjV_val]; dsimp only [f3, f12]; abel
  have hf0_12 : ⟪sqProjC0 w • W1p.value constOneW1p, f12⟫_ℝ = 0 := by
    dsimp only [f12]
    rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
      x0_inner_x1, x0_inner_x2]
    simp
  have hf3_v : ⟪f3, W1p.value (sqProjV w)⟫_ℝ = 0 := by
    dsimp only [f3, f12]
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      sqProjV_inner_x0, sqProjV_inner_x1, sqProjV_inner_x2]
    simp
  rw [hw_val, norm_sq_add_of_inner_eq_zero hf3_v, norm_sq_add_of_inner_eq_zero hf0_12,
    norm_sq_smul_add_smul x1_inner_x2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_val_x0, norm_val_x1, norm_val_x2, one_pow, mul_one, mul_one, mul_one]

private theorem sqProjU_norm_le (w : W1p volume unitSquareOpen 2) :
    ‖W1p.value (sqProjU w)‖ ≤ ‖W1p.value w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sqProjU_norm_sq, sqProjW_norm_sq]
  linarith [sq_nonneg (sqProjC0 w), sq_nonneg ‖W1p.value (sqProjV w)‖]

private theorem sqProjZ_norm_sq (w : W1p volume unitSquareOpen 2) :
    ‖W1p.value (sqProjZ w)‖ ^ 2 = sqProjC0 w ^ 2 + ‖W1p.value (sqProjV w)‖ ^ 2 := by
  have hz_val : W1p.value (sqProjZ w) =
      sqProjC0 w • W1p.value constOneW1p + W1p.value (sqProjV w) := by
    simp only [sqProjZ, ← W1p.valueL_apply, map_add, map_smul]
  have hz_v : ⟪sqProjC0 w • W1p.value constOneW1p, W1p.value (sqProjV w)⟫_ℝ = 0 := by
    rw [inner_smul_left, sqProjV_inner_x0, mul_zero]
  rw [hz_val, norm_sq_add_of_inner_eq_zero hz_v, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_val_x0, one_pow, mul_one]

private theorem sqProjZ_norm_le (w : W1p volume unitSquareOpen 2) :
    ‖W1p.value (sqProjZ w)‖ ≤ |sqProjC0 w| + ‖W1p.value (sqProjV w)‖ := by
  have hz_val : W1p.value (sqProjZ w) =
      sqProjC0 w • W1p.value constOneW1p + W1p.value (sqProjV w) := by
    simp only [sqProjZ, ← W1p.valueL_apply, map_add, map_smul]
  calc ‖W1p.value (sqProjZ w)‖ ≤ ‖sqProjC0 w • W1p.value constOneW1p‖ + ‖W1p.value (sqProjV w)‖ :=
        hz_val ▸ norm_add_le _ _
    _ = |sqProjC0 w| + ‖W1p.value (sqProjV w)‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_val_x0, mul_one]

private theorem sqProjZ_grad (w : W1p volume unitSquareOpen 2) :
    W1p.gradient (sqProjZ w) = W1p.gradient (sqProjV w) := by
  simp only [sqProjZ, ← W1p.gradientL_apply, map_add, map_smul]
  rw [W1p.gradientL_apply, gradient_constOneW1p, smul_zero, zero_add, W1p.gradientL_apply]

private theorem sqProjU_grad_sq (w : W1p volume unitSquareOpen 2) :
    ‖W1p.gradient (sqProjU w)‖ ^ 2 = Real.pi ^ 2 * (sqProjC1 w ^ 2 + sqProjC2 w ^ 2) := by
  have hu_g : W1p.gradient (sqProjU w) =
      sqProjC1 w • W1p.gradient squareEig1W1p + sqProjC2 w • W1p.gradient squareEig2W1p := by
    simp only [sqProjU, ← W1p.gradientL_apply, map_add, map_smul]
  rw [hu_g, norm_sq_smul_add_smul inner_grad_x1_x2, norm_grad_x1_sq, norm_grad_x2_sq]
  ring

private theorem sqProjU_grad_norm (w : W1p volume unitSquareOpen 2) :
    ‖W1p.gradient (sqProjU w)‖ = Real.pi * ‖W1p.value (sqProjU w)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), sqProjU_grad_sq, mul_pow, sqProjU_norm_sq]

private theorem sqProjW_grad_sq (w : W1p volume unitSquareOpen 2) :
    ‖W1p.gradient w‖ ^ 2 =
      Real.pi ^ 2 * (sqProjC1 w ^ 2 + sqProjC2 w ^ 2) + ‖W1p.gradient (sqProjV w)‖ ^ 2 := by
  have hw_g : W1p.gradient w = W1p.gradient (sqProjU w) + W1p.gradient (sqProjV w) := by
    calc W1p.gradient w = W1p.gradient (sqProjU w + sqProjZ w) := by rw [← sqProj_eq]
      _ = W1p.gradient (sqProjU w) + W1p.gradient (sqProjZ w) := by
          simp only [← W1p.gradientL_apply, map_add]
      _ = W1p.gradient (sqProjU w) + W1p.gradient (sqProjV w) := by rw [sqProjZ_grad]
  have hgu_gv : ⟪W1p.gradient (sqProjU w), W1p.gradient (sqProjV w)⟫_ℝ = 0 := by
    have hu_g : W1p.gradient (sqProjU w) =
        sqProjC1 w • W1p.gradient squareEig1W1p + sqProjC2 w • W1p.gradient squareEig2W1p := by
      simp only [sqProjU, ← W1p.gradientL_apply, map_add, map_smul]
    rw [hu_g, inner_add_left, inner_smul_left, inner_smul_left, inner_grad_squareEig1,
      inner_grad_squareEig2, sqProjV_inner_x1, sqProjV_inner_x2]
    simp
  rw [hw_g, norm_sq_add_of_inner_eq_zero hgu_gv, sqProjU_grad_sq]

end UnitSquareProjectionHelpers

section UpperLowerBoundsAndDerivative

private theorem upper_bound_at_t {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η) (hη0 : η 0 = 1)
    (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2))
    {Mf Mf' Mη Mη' t : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (ht_le_one : |t| ≤ 1) (ht_bd : |t| * Mf * Mη' ≤ 1 / 2)
    (hΦ : ContDiffOn ℝ 1 (perturbInv f η t) (perturbedSquareOpen f η t : Set E2))
    (hΨ : ContDiffOn ℝ 1 (deformMap (boundaryPerturbField f η) t) (unitSquareOpen : Set E2))
    (hmapsΦ : MapsTo (perturbInv f η t) (perturbedSquareOpen f η t : Set E2)
      (unitSquareOpen : Set E2))
    (hmapsΨ : MapsTo (deformMap (boundaryPerturbField f η) t) (unitSquareOpen : Set E2)
      (perturbedSquareOpen f η t : Set E2))
    (hleft : LeftInvOn (deformMap (boundaryPerturbField f η) t) (perturbInv f η t)
      (perturbedSquareOpen f η t : Set E2))
    (hright : RightInvOn (deformMap (boundaryPerturbField f η) t) (perturbInv f η t)
      (unitSquareOpen : Set E2))
    (hL1 : ∀ x ∈ (perturbedSquareOpen f η t : Set E2),
      ‖fderiv ℝ (perturbInv f η t) x‖ ≤ 1 + 2 * (|t| * Mf' * Mη) + 2)
    (hL2 : ∀ y ∈ (unitSquareOpen : Set E2),
      ‖fderiv ℝ (deformMap (boundaryPerturbField f η) t) y‖ ≤ 1 + |t| * Mf' * Mη + (3 / 2 : ℝ))
    (hdet : ∀ x ∈ (perturbedSquareOpen f η t : Set E2),
      (1 / 2 : ℝ) ≤ |(fderiv ℝ (perturbInv f η t) x).det|)
    (hd_bd : ∀ y : E2, (1 / 2 : ℝ) ≤ 1 - t * f (y 0) * deriv η (y 1) ∧
      1 - t * f (y 0) * deriv η (y 1) ≤ 3 / 2)
    (hwt : ∀ y : E2,
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y)⁻¹ =
        1 - t * f (y 0) * deriv η (y 1))
    (hmat : ∀ y : E2,
      pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y =
        1 + t • perturbBMatrix f η y + t ^ 2 • perturbRMatrix f η t y) :
    let α₁ := 2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x
    let Mp := Mf * Mη'
    let M_R := 2 * ((Mf' * Mη) ^ 2 + Mp ^ 2)
    let C₀ := M_R * Real.pi ^ 2 + |α₁| * Mp + (Real.pi ^ 2 + |α₁|) * (4 * Mp ^ 2) * (3 / 2)
    mu2 (perturbedSquareOpen f η t) ≤ Real.pi ^ 2 - α₁ * t + (2 * C₀) * t ^ 2 := by
  intro α₁ Mp M_R C₀
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hMf'_nn : 0 ≤ Mf' := (abs_nonneg _).trans (hMf' 0)
  have hMη_nn : 0 ≤ Mη := (abs_nonneg _).trans (hMη 0)
  have hMη'_nn : 0 ≤ Mη' := (abs_nonneg _).trans (hMη' 0)
  have hA := isUniformlyEllipticMatrix_pullbackMatrix hΦ hΨ hmapsΨ hright hL1 hL2 (by norm_num) hdet
  have hw := isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL1 (by norm_num) hdet
  let a := weightedDirichletBilin unitSquareOpen
    (pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)) hA
  let b := weightedL2Bilin unitSquareOpen
    (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)) hw
  have hb00' := weightedL2Bilin_perturb_bounds hf hη hMf hMη' ht_bd hw hwt constOneW1p
  have hnorm0_sq : ‖W1p.value constOneW1p‖ ^ 2 = 1 := by rw [norm_val_x0, one_pow]
  have hb00 : (1 / 2 : ℝ) ≤ b constOneW1p constOneW1p ∧ b constOneW1p constOneW1p ≤ 3 / 2 := by
    refine ⟨?_, ?_⟩
    · calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * ‖W1p.value constOneW1p‖ ^ 2 := by rw [hnorm0_sq, mul_one]
        _ ≤ b constOneW1p constOneW1p := hb00'.1
    · calc b constOneW1p constOneW1p
          ≤ (3 / 2 : ℝ) * ‖W1p.value constOneW1p‖ ^ 2 := hb00'.2
        _ = 3 / 2 := by rw [hnorm0_sq, mul_one]
  let c₁ : ℝ := b constOneW1p squareEig1W1p / b constOneW1p constOneW1p
  let φ₁ : W1p volume unitSquareOpen 2 := squareEig1W1p - c₁ • constOneW1p
  have hb_e0_u1_bd : |b constOneW1p squareEig1W1p| ≤ |t| * Mp := by
    have hsub := weightedL2Bilin_perturb_sub_le hf hη hMf hMη' hw hwt constOneW1p squareEig1W1p
    have hl : b constOneW1p squareEig1W1p - ⟪W1p.value constOneW1p, W1p.value squareEig1W1p⟫_ℝ =
        b constOneW1p squareEig1W1p := by
      rw [x0_inner_x1, sub_zero]
    have hr : |t| * (Mf * Mη') * ‖W1p.value constOneW1p‖ * ‖W1p.value squareEig1W1p‖ =
        |t| * Mp := by
      rw [norm_val_x0, norm_val_x1, mul_one, mul_one]
    exact (le_of_eq_of_le (congrArg abs hl.symm) hsub).trans_eq hr
  have hc₁_bd : |c₁| ≤ 2 * Mp * |t| := by
    dsimp only [c₁]
    rw [abs_div, abs_of_pos (by linarith [hb00.1] : 0 < b constOneW1p constOneW1p),
      div_le_iff₀ (by linarith [hb00.1] : 0 < b constOneW1p constOneW1p)]
    calc |b constOneW1p squareEig1W1p| ≤ |t| * Mp := hb_e0_u1_bd
      _ = (2 * Mp * |t|) * (1 / 2) := by ring
      _ ≤ (2 * Mp * |t|) * b constOneW1p constOneW1p :=
          mul_le_mul_of_nonneg_left hb00.1 (by positivity)
  have hc₁_sq : c₁ ^ 2 ≤ 4 * Mp ^ 2 * t ^ 2 := by
    rw [← sq_abs c₁]
    calc |c₁| ^ 2 ≤ (2 * Mp * |t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg c₁) hc₁_bd 2
      _ = 4 * Mp ^ 2 * |t| ^ 2 := by ring
      _ = 4 * Mp ^ 2 * t ^ 2 := by rw [sq_abs]
  have hnorm_φ₁ : ‖W1p.value φ₁‖ ^ 2 = 1 + c₁ ^ 2 := by
    have hval : W1p.value φ₁ =
        W1p.value squareEig1W1p - c₁ • W1p.value constOneW1p := by
      simp only [φ₁, ← W1p.valueL_apply, map_sub, map_smul]
    rw [hval, norm_sub_sq_real, inner_smul_right, x1_inner_x0, mul_zero, mul_zero, sub_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_val_x1, norm_val_x0, one_pow, mul_one]
  have hφ₁_ne : φ₁ ≠ 0 := by
    intro h0
    have hval0 : ‖W1p.value φ₁‖ ^ 2 = 0 := by
      rw [h0, ← W1p.valueL_apply, map_zero, norm_zero]; norm_num
    linarith [hnorm_φ₁, sq_nonneg c₁]
  have hb_φ₁_ge : (1 / 2 : ℝ) ≤ b φ₁ φ₁ := by
    have hbd := (weightedL2Bilin_perturb_bounds hf hη hMf hMη' ht_bd hw hwt φ₁).1
    have hle : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ‖W1p.value φ₁‖ ^ 2 := by
      rw [hnorm_φ₁]; linarith [sq_nonneg c₁]
    exact hle.trans hbd
  have hhc : c₁ * b constOneW1p constOneW1p = b constOneW1p squareEig1W1p := by
    dsimp only [c₁]; exact div_mul_cancel₀ _ (by linarith [hb00.1])
  have hortho : ∫ y in (unitSquareOpen : Set E2),
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y)⁻¹ *
        W1p.value φ₁ y = 0 := by
    have heq : (∫ y in (unitSquareOpen : Set E2),
        (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y)⁻¹ *
          W1p.value φ₁ y) = b constOneW1p φ₁ := by
      rw [weightedL2Bilin_apply]
      refine integral_congr_ae (value_constOneW1p_ae.mono fun y hy ↦ by simp [hy])
    rw [heq]
    exact bilin_ortho_shift b squareEig1W1p constOneW1p c₁ hhc
  have hgrad_φ₁ : W1p.gradient φ₁ = W1p.gradient squareEig1W1p :=
    gradient_sub_smul_constOne squareEig1W1p c₁
  have ha_eq : a φ₁ φ₁ = a squareEig1W1p squareEig1W1p :=
    weightedDirichletBilin_eq_of_gradient_eq hA hgrad_φ₁
  have hb_eq : b φ₁ φ₁ = b squareEig1W1p squareEig1W1p - c₁ ^ 2 * b constOneW1p constOneW1p :=
    bilin_sub_smul_ortho b (weightedL2Bilin_symm hw) squareEig1W1p constOneW1p c₁ hhc
  have h_u1_exp : a squareEig1W1p squareEig1W1p - Real.pi ^ 2 * b squareEig1W1p squareEig1W1p =
      -α₁ * t + t ^ 2 * perturbRem f η t squareEig1W1p squareEig1W1p := by
    have h1 := weightedDirichletBilin_sub_pi_sq_weightedL2Bilin hf hη hMf hMf' hMη hMη' hA hw
      (fun y ↦ (hd_bd y).1) hwt hmat squareEig1W1p squareEig1W1p
    have h0 : ⟪W1p.gradient squareEig1W1p, W1p.gradient squareEig1W1p⟫_ℝ -
        Real.pi ^ 2 * ⟪W1p.value squareEig1W1p, W1p.value squareEig1W1p⟫_ℝ = 0 := by
      rw [inner_grad_x1_x1, x1_inner_x1]; ring
    have heig : hadamardBilin hf hη hMf hMf' hMη hMη' squareEig1W1p squareEig1W1p = -α₁ := by
      rw [(hadamardBilin_eigs hf hη hη0 hηsupp hMf hMf' hMη hMη').1, hadamardMatrix_apply]
      change -2 * Real.pi ^ 2 * _ = -α₁; dsimp only [α₁]; ring
    refine h1.trans ?_
    rw [h0, zero_add, heig, mul_neg, mul_comm t α₁, ← neg_mul]
  have hrem_bd : perturbRem f η t squareEig1W1p squareEig1W1p ≤ M_R * Real.pi ^ 2 := by
    have h1 := (abs_le.mp (perturbRem_abs_le hf hη hMf hMf' hMη hMη'
      (fun y ↦ (hd_bd y).1) squareEig1W1p)).2
    rwa [norm_grad_x1_sq] at h1
  have hbu1_bd : |b squareEig1W1p squareEig1W1p - 1| ≤ |t| * Mp := by
    have hsub := weightedL2Bilin_perturb_sub_le hf hη hMf hMη' hw hwt squareEig1W1p squareEig1W1p
    have hl : b squareEig1W1p squareEig1W1p -
        ⟪W1p.value squareEig1W1p, W1p.value squareEig1W1p⟫_ℝ =
        b squareEig1W1p squareEig1W1p - 1 :=
      congrArg (b squareEig1W1p squareEig1W1p - ·) x1_inner_x1
    have hr : |t| * (Mf * Mη') * ‖W1p.value squareEig1W1p‖ * ‖W1p.value squareEig1W1p‖ =
        |t| * Mp := by
      rw [norm_val_x1, mul_one, mul_one]
    exact (le_of_eq_of_le (congrArg abs hl.symm) hsub).trans_eq hr
  have hray := neumannEigenvalue_one_le_pullback_rayleigh hΦ hΨ hmapsΦ hmapsΨ hleft hright hL1 hL2
    (by norm_num : (0 : ℝ) < 1 / 2) hdet
    (by rw [volume_unitSquareOpen_eq_one]; exact zero_lt_one)
    (by rw [volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top)
    hφ₁_ne hortho
  have hdiv_le := upper_bound_quad_alg hb_φ₁_ge (by linarith [hb00.1]) hb00.2 ht_le_one
    (by positivity) (by positivity) h_u1_exp hrem_bd hbu1_bd hc₁_sq ha_eq hb_eq
  rw [mu2_apply]
  exact hray.trans hdiv_le

/-- `O(t²)` upper bound on `μ₂(Ω_t)` for small `|t|` via shifted trial function
`φ₁ = u₁ - c₁ · 1` (`main.tex:960-1000`). -/
theorem mu2_perturbed_upper_bound {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfsupp : tsupport f ⊆ Ioo 0 1)
    (hη : ContDiff ℝ ∞ η) (hη0 : η 0 = 1) (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2)) :
    let α₁ := 2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ t : ℝ, |t| < δ → mu2 (perturbedSquareOpen f η t) ≤ Real.pi ^ 2 - α₁ * t + C * t ^ 2 := by
  intro α₁
  obtain ⟨Mf, Mf', Mη, Mη', hMf_pos, hMf'_pos, hMη_pos, hMη'_pos,
    hMf, hMf', hMη, hMη', hev⟩ :=
    eventually_perturb_pullback_properties hf hfsupp hη hη0 hηsupp
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev
  let δ₀ : ℝ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ_pos zero_lt_one
  let Mp : ℝ := Mf * Mη'
  let M_R : ℝ := 2 * ((Mf' * Mη) ^ 2 + Mp ^ 2)
  let C₀ : ℝ := M_R * Real.pi ^ 2 + |α₁| * Mp + (Real.pi ^ 2 + |α₁|) * (4 * Mp ^ 2) * (3 / 2)
  refine ⟨2 * C₀, δ₀, hδ₀, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨ht_bd, hΦ, hΨ, hmapsΦ, hmapsΨ, hleft, hright, hL1, hL2, hdet, hd_bd, hwt, hmat⟩ :=
    hδ_sub (by simpa [Real.dist_eq] using ht.trans_le (min_le_left _ _))
  exact upper_bound_at_t hf hη hη0 hηsupp hMf hMf' hMη hMη' (ht.trans_le (min_le_right _ _)).le
    ht_bd hΦ hΨ hmapsΦ hmapsΨ hleft hright hL1 hL2 hdet hd_bd hwt hmat

private theorem lower_bound_at_t {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hsym : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x)
    (hη : ContDiff ℝ ∞ η) (hη0 : η 0 = 1) (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2))
    {Mf Mf' Mη Mη' t : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (hα₁_pos : 0 < 2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x)
    (hα₁_lt : 2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x <
      2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, f x)
    (ht_le0 : t ≤ 0) (ht_le_one : |t| ≤ 1)
    (ht_Kg : |t| * (2 * (Mf * Mη' + Mf' * Mη)) ≤ 1 / 8)
    (ht_Kv : |t| * (Real.pi ^ 2 * (Mf * Mη')) ≤ Real.pi ^ 2 / 8)
    (ht_α : |t| * (2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x) ≤
      Real.pi ^ 2 / 4)
    (ht_bd : |t| * Mf * Mη' ≤ 1 / 2)
    (hΦ : ContDiffOn ℝ 1 (perturbInv f η t) (perturbedSquareOpen f η t : Set E2))
    (hΨ : ContDiffOn ℝ 1 (deformMap (boundaryPerturbField f η) t) (unitSquareOpen : Set E2))
    (hmapsΦ : MapsTo (perturbInv f η t) (perturbedSquareOpen f η t : Set E2)
      (unitSquareOpen : Set E2))
    (hmapsΨ : MapsTo (deformMap (boundaryPerturbField f η) t) (unitSquareOpen : Set E2)
      (perturbedSquareOpen f η t : Set E2))
    (hleft : LeftInvOn (deformMap (boundaryPerturbField f η) t) (perturbInv f η t)
      (perturbedSquareOpen f η t : Set E2))
    (hright : RightInvOn (deformMap (boundaryPerturbField f η) t) (perturbInv f η t)
      (unitSquareOpen : Set E2))
    (hL1 : ∀ x ∈ (perturbedSquareOpen f η t : Set E2),
      ‖fderiv ℝ (perturbInv f η t) x‖ ≤ 1 + 2 * (|t| * Mf' * Mη) + 2)
    (hL2 : ∀ y ∈ (unitSquareOpen : Set E2),
      ‖fderiv ℝ (deformMap (boundaryPerturbField f η) t) y‖ ≤ 1 + |t| * Mf' * Mη + (3 / 2 : ℝ))
    (hdet : ∀ x ∈ (perturbedSquareOpen f η t : Set E2),
      (1 / 2 : ℝ) ≤ |(fderiv ℝ (perturbInv f η t) x).det|)
    (hd_bd : ∀ y : E2, (1 / 2 : ℝ) ≤ 1 - t * f (y 0) * deriv η (y 1) ∧
      1 - t * f (y 0) * deriv η (y 1) ≤ 3 / 2)
    (hwt : ∀ y : E2,
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y)⁻¹ =
        1 - t * f (y 0) * deriv η (y 1))
    (hmat : ∀ y : E2,
      pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y =
        1 + t • perturbBMatrix f η y + t ^ 2 • perturbRMatrix f η t y) :
    let α₁ := 2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x
    let Mp := Mf * Mη'
    let K_g := 2 * (Mp + Mf' * Mη)
    let K_v := Real.pi ^ 2 * Mp
    let C₀ := Real.pi ^ 2 * Mp ^ 2 + α₁ * Mp ^ 2 + α₁ * Mp +
      8 * (K_g * Real.pi) ^ 2 + 8 * (K_v / Real.pi) ^ 2 + 2 * K_v * Mp + K_v * Mp ^ 2
    Real.pi ^ 2 - α₁ * t - (2 * C₀) * t ^ 2 ≤ mu2 (perturbedSquareOpen f η t) := by
  intro α₁ Mp K_g K_v C₀
  let α₂ := 2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, f x
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hMf'_nn : 0 ≤ Mf' := (abs_nonneg _).trans (hMf' 0)
  have hMη_nn : 0 ≤ Mη := (abs_nonneg _).trans (hMη 0)
  have hMη'_nn : 0 ≤ Mη' := (abs_nonneg _).trans (hMη' 0)
  have hA := isUniformlyEllipticMatrix_pullbackMatrix hΦ hΨ hmapsΨ hright hL1 hL2 (by norm_num) hdet
  have hw := isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL1 (by norm_num) hdet
  rw [mu2_apply, neumannEigenvalue_eq_weightedEigenvalue hΦ hΨ hmapsΦ hmapsΨ hleft hright hL1 hL2
    (by norm_num) hdet 1, weightedEigenvalue_def]
  set a := weightedDirichletBilin unitSquareOpen
    (pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)) hA
  set b := weightedL2Bilin unitSquareOpen
    (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t)) hw
  have hb_pos : b.IsPosDefOn ⊤ := weightedL2Bilin_isPosDefOn_top hw
  let W : Submodule ℝ (W1p volume unitSquareOpen 2) :=
    Submodule.span ℝ (Set.range ![constOneW1p, squareEig1W1p])
  have hortho_vals : Orthonormal ℝ ![W1p.value constOneW1p, W1p.value squareEig1W1p] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
    · exact x0_inner_x0
    · exact x0_inner_x1
    · rw [real_inner_comm]; exact x0_inner_x1
    · exact x1_inner_x1
  have hli : LinearIndependent ℝ ![constOneW1p, squareEig1W1p] := by
    refine LinearIndependent.of_comp W1p.valueL.toLinearMap ?_
    have heq_fn : (W1p.valueL.toLinearMap ∘ ![constOneW1p, squareEig1W1p]) =
        ![W1p.value constOneW1p, W1p.value squareEig1W1p] := by
      funext i; fin_cases i <;> exact W1p.valueL_apply _
    rw [heq_fn]
    exact hortho_vals.linearIndependent
  have hfin_W : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hdim_W : Module.finrank ℝ W = 1 + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hne_cf : (a.courantFischerSet b ⊤ 1).Nonempty :=
    ⟨a.subspaceRayleighSup b W, W, ⟨le_top, hfin_W, hdim_W⟩, rfl⟩
  refine LinearMap.BilinForm.le_courantFischer_of_forall_ortho_le hb_pos hne_cf ![constOneW1p]
    fun w _ hw_orth ↦ ?_
  have hw0 : b constOneW1p w = 0 := hw_orth 0
  let c₀ := sqProjC0 w
  let c₁ := sqProjC1 w
  let c₂ := sqProjC2 w
  let u := sqProjU w
  let v := sqProjV w
  let z := sqProjZ w
  have hc₀_bd : |c₀| ≤ |t| * Mp * ‖W1p.value w‖ := by
    have hsub := weightedL2Bilin_perturb_sub_le hf hη hMf hMη' hw hwt constOneW1p w
    have hl : b constOneW1p w - ⟪W1p.value constOneW1p, W1p.value w⟫_ℝ = -c₀ := by
      change b constOneW1p w - c₀ = -c₀; rw [hw0, zero_sub]
    have hr : |t| * (Mf * Mη') * ‖W1p.value constOneW1p‖ * ‖W1p.value w‖ =
        |t| * Mp * ‖W1p.value w‖ := by
      rw [norm_val_x0, mul_one]
    calc |c₀| = |-c₀| := (abs_neg c₀).symm
      _ = |b constOneW1p w - ⟪W1p.value constOneW1p, W1p.value w⟫_ℝ| := by rw [hl]
      _ ≤ |t| * (Mf * Mη') * ‖W1p.value constOneW1p‖ * ‖W1p.value w‖ := hsub
      _ = |t| * Mp * ‖W1p.value w‖ := hr
  have hc₀_sq : c₀ ^ 2 ≤ Mp ^ 2 * t ^ 2 * ‖W1p.value w‖ ^ 2 := by
    rw [← sq_abs c₀]
    calc |c₀| ^ 2 ≤ (|t| * Mp * ‖W1p.value w‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg c₀) hc₀_bd 2
      _ = Mp ^ 2 * |t| ^ 2 * ‖W1p.value w‖ ^ 2 := by ring
      _ = Mp ^ 2 * t ^ 2 * ‖W1p.value w‖ ^ 2 := by rw [sq_abs]
  let H := hadamardBilin hf hη hMf hMf' hMη hMη'
  have hH_uu : H u u = -α₁ * c₁ ^ 2 - α₂ * c₂ ^ 2 := by
    obtain ⟨h00, h01, h10, h11⟩ := hadamardBilin_eigs hf hη hη0 hηsupp hMf hMf' hMη hMη'
    have hdiag := hadamardMatrix_eq_diag hsym
    have h00' : H squareEig1W1p squareEig1W1p = -α₁ := by
      rw [h00, hdiag]; change -2 * Real.pi ^ 2 * _ = -α₁; dsimp only [α₁]; ring
    have h11' : H squareEig2W1p squareEig2W1p = -α₂ := by
      rw [h11, hdiag]; change -2 * Real.pi ^ 2 * _ = -α₂; dsimp only [α₂]; ring
    have h01' : H squareEig1W1p squareEig2W1p = 0 := by rw [h01, hdiag]; rfl
    have h10' : H squareEig2W1p squareEig1W1p = 0 := by rw [h10, hdiag]; rfl
    simp only [u, sqProjU, c₁, c₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, h00', h01', h10', h11']
    ring
  have hH_split : H w w = H u u + 2 * H u z + H z z := by
    rw [sqProj_eq w]
    exact bilin_add_self H (hadamardBilin_symm hf hη hMf hMf' hMη hMη') u z
  have h2tHuz : |2 * t * H u z| ≤
      (1 / 8) * ‖W1p.gradient v‖ ^ 2 + (Real.pi ^ 2 / 8) * ‖W1p.value v‖ ^ 2 +
        (8 * (K_g * Real.pi) ^ 2 + 8 * (K_v / Real.pi) ^ 2 + 2 * K_v * Mp) *
          t ^ 2 * ‖W1p.value w‖ ^ 2 := by
    have hle := hadamardBilin_le hf hη hMf hMf' hMη hMη' u z
    rw [sqProjZ_grad, sqProjU_grad_norm] at hle
    exact h2tHuz_alg (by positivity) (norm_nonneg _) (sqProjU_norm_le w) (sqProjZ_norm_le w)
      hc₀_bd hle
  have htHzz : |t * H z z| ≤
      (1 / 8) * ‖W1p.gradient v‖ ^ 2 + (Real.pi ^ 2 / 8) * ‖W1p.value v‖ ^ 2 +
        K_v * Mp ^ 2 * t ^ 2 * ‖W1p.value w‖ ^ 2 := by
    have hle := hadamardBilin_le hf hη hMf hMf' hMη hMη' z z
    rw [sqProjZ_grad] at hle
    have hle' : |H z z| ≤
        K_g * ‖W1p.gradient v‖ ^ 2 + K_v * (c₀ ^ 2 + ‖W1p.value v‖ ^ 2) := by
      refine hle.trans_eq ?_
      dsimp only [K_g, K_v, Mp, v, z, c₀]
      rw [← sqProjZ_norm_sq w]; ring
    exact htHzz_alg (by positivity) ht_Kg ht_Kv ht_le_one hc₀_sq hle'
  have hb_sub : |b w w - ‖W1p.value w‖ ^ 2| ≤ |t| * Mp * ‖W1p.value w‖ ^ 2 := by
    have hsub := weightedL2Bilin_perturb_sub_le hf hη hMf hMη' hw hwt w w
    have hl : b w w - ⟪W1p.value w, W1p.value w⟫_ℝ = b w w - ‖W1p.value w‖ ^ 2 :=
      congrArg (b w w - ·) (real_inner_self_eq_norm_sq (W1p.value w))
    have hr : |t| * (Mf * Mη') * ‖W1p.value w‖ * ‖W1p.value w‖ =
        |t| * Mp * ‖W1p.value w‖ ^ 2 := by
      dsimp only [Mp]; ring
    exact (le_of_eq_of_le (congrArg abs hl.symm) hsub).trans_eq hr
  have hbw_ge := (weightedL2Bilin_perturb_bounds hf hη hMf hMη' ht_bd hw hwt w).1
  have h1 := weightedDirichletBilin_sub_pi_sq_weightedL2Bilin hf hη hMf hMf' hMη hMη' hA hw
    (fun y ↦ (hd_bd y).1) hwt hmat w w
  have hexp : a w w - Real.pi ^ 2 * b w w =
      (‖W1p.gradient v‖ ^ 2 - Real.pi ^ 2 * ‖W1p.value v‖ ^ 2) - Real.pi ^ 2 * c₀ ^ 2 +
        t * (H u u + 2 * H u z + H z z) + t ^ 2 * perturbRem f η t w w := by
    have h1' : a w w - Real.pi ^ 2 * b w w =
        (‖W1p.gradient w‖ ^ 2 - Real.pi ^ 2 * ‖W1p.value w‖ ^ 2) + t * H w w +
          t ^ 2 * perturbRem f η t w w :=
      h1.trans (congrArg (· + t * H w w + t ^ 2 * perturbRem f η t w w)
        (congrArg₂ (· - Real.pi ^ 2 * ·)
          (real_inner_self_eq_norm_sq _) (real_inner_self_eq_norm_sq _)))
    exact lower_exp_alg h1' (sqProjW_grad_sq w) (sqProjW_norm_sq w) hH_split
  exact lower_bound_quad_alg hα₁_pos hα₁_lt ht_le0 ht_le_one ht_α (by positivity)
    (by positivity) (sq_nonneg _) hbw_ge (sqProjW_norm_sq w) (sqProjV_gap w)
    hc₀_sq hH_uu h2tHuz htHzz hb_sub (perturbRem_nonneg (fun y ↦ (hd_bd y).1) w) hexp

/-- `O(t²)` lower bound on `μ₂(Ω_t)` for `t ∈ (-δ, 0]` under symmetry `f(1 - x) = f(x)` and
`0 < α₁ < α₂`, via Courant–Fischer projection onto `{1, u₁, u₂}` and the `2π²` spectral gap
(`main.tex:960-1003`). -/
theorem mu2_perturbed_lower_bound {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfsupp : tsupport f ⊆ Ioo 0 1)
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x)
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hsupp_sub : tsupport f ⊆ Ioo 0 (1 / 4) ∪ Ioo (3 / 4) 1)
    (hne : ∃ x₀ ∈ Ioo (0 : ℝ) 1, f x₀ ≠ 0)
    (hη : ContDiff ℝ ∞ η) (hη0 : η 0 = 1) (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2)) :
    let α₁ := 2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ t ∈ Ioc (-δ) 0, Real.pi ^ 2 - α₁ * t - C * t ^ 2 ≤ mu2 (perturbedSquareOpen f η t) := by
  intro α₁
  obtain ⟨hα₁_pos, hα₁_lt⟩ := hadamardMatrix_alpha_ineq hf.continuous.continuousOn hnn hsupp_sub hne
  obtain ⟨Mf, Mf', Mη, Mη', hMf_pos, hMf'_pos, hMη_pos, hMη'_pos,
    hMf, hMf', hMη, hMη', hev⟩ :=
    eventually_perturb_pullback_properties hf hfsupp hη hη0 hηsupp
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev
  let Mp : ℝ := Mf * Mη'
  let K_g : ℝ := 2 * (Mp + Mf' * Mη)
  let K_v : ℝ := Real.pi ^ 2 * Mp
  let δ₁ : ℝ := min δ (min 1 (min ((8 * (K_g + 1))⁻¹)
    (min (Real.pi ^ 2 / (8 * (K_v + 1))) (Real.pi ^ 2 / (4 * (α₁ + 1))))))
  have hδ₁_pos : 0 < δ₁ := by
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    exact lt_min hδ_pos (lt_min zero_lt_one (lt_min (inv_pos.mpr (by positivity))
      (lt_min (div_pos hpi2 (by positivity)) (div_pos hpi2 (by positivity)))))
  let C₀ : ℝ := Real.pi ^ 2 * Mp ^ 2 + α₁ * Mp ^ 2 + α₁ * Mp +
    8 * (K_g * Real.pi) ^ 2 + 8 * (K_v / Real.pi) ^ 2 + 2 * K_v * Mp + K_v * Mp ^ 2
  refine ⟨2 * C₀, δ₁, hδ₁_pos, by positivity, fun t ht ↦ ?_⟩
  have ht_abs : |t| = -t := abs_of_nonpos ht.2
  have ht_lt_δ : |t| < δ := by
    rw [ht_abs]; exact (neg_lt.mpr ht.1).trans_le (min_le_left _ _)
  have ht_le_one : |t| ≤ 1 := by
    rw [ht_abs]; exact (neg_lt.mpr ht.1).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_Kg : |t| * K_g ≤ 1 / 8 := by
    have hlt : |t| < (8 * (K_g + 1))⁻¹ := by
      rw [ht_abs]; exact (neg_lt.mpr ht.1).trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hmul : |t| * (8 * (K_g + 1)) < 1 :=
      (lt_div_iff₀ (by positivity)).mp (by simpa [one_div] using hlt)
    have hle : |t| * K_g ≤ |t| * (K_g + 1) := by nlinarith [abs_nonneg t]
    linarith
  have ht_Kv : |t| * K_v ≤ Real.pi ^ 2 / 8 := by
    have hlt : |t| < Real.pi ^ 2 / (8 * (K_v + 1)) := by
      rw [ht_abs]; exact (neg_lt.mpr ht.1).trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
    have hmul : |t| * (8 * (K_v + 1)) < Real.pi ^ 2 := (lt_div_iff₀ (by positivity)).mp hlt
    have hle : |t| * K_v ≤ |t| * (K_v + 1) := by nlinarith [abs_nonneg t]
    linarith
  have ht_α : |t| * α₁ ≤ Real.pi ^ 2 / 4 := by
    have hlt : |t| < Real.pi ^ 2 / (4 * (α₁ + 1)) := by
      rw [ht_abs]; exact (neg_lt.mpr ht.1).trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
    have hmul : |t| * (4 * (α₁ + 1)) < Real.pi ^ 2 := (lt_div_iff₀ (by positivity)).mp hlt
    have hle : |t| * α₁ ≤ |t| * (α₁ + 1) := by nlinarith [abs_nonneg t]
    linarith
  obtain ⟨ht_bd, hΦ, hΨ, hmapsΦ, hmapsΨ, hleft, hright, hL1, hL2, hdet, hd_bd, hwt, hmat⟩ :=
    hδ_sub (by simpa [Real.dist_eq] using ht_lt_δ)
  exact lower_bound_at_t hf hsym hη hη0 hηsupp hMf hMf' hMη hMη' hα₁_pos hα₁_lt ht.2 ht_le_one
    ht_Kg ht_Kv ht_α ht_bd hΦ hΨ hmapsΦ hmapsΨ hleft hright hL1 hL2 hdet hd_bd hwt hmat

/-- Left shape derivative `(μ₂(Ω_t))'_-(0) = -α₁` (`main.tex:999-1002`). -/
theorem hasDerivWithinAt_mu2_perturbedSquareOpen {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfsupp : tsupport f ⊆ Ioo 0 1)
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x)
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hsupp_sub : tsupport f ⊆ Ioo 0 (1 / 4) ∪ Ioo (3 / 4) 1)
    (hne : ∃ x₀ ∈ Ioo (0 : ℝ) 1, f x₀ ≠ 0)
    (hη : ContDiff ℝ ∞ η) (hη0 : η 0 = 1) (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2)) :
    let α₁ := 2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x
    HasDerivWithinAt (fun t ↦ mu2 (perturbedSquareOpen f η t)) (-α₁) (Iic 0) 0 := by
  intro α₁
  obtain ⟨C₁, δ₁, hδ₁, hC₁, hub⟩ := mu2_perturbed_upper_bound hf hfsupp hη hη0 hηsupp
  obtain ⟨C₂, δ₂, hδ₂, hC₂, hlb⟩ :=
    mu2_perturbed_lower_bound hf hfsupp hsym hnn hsupp_sub hne hη hη0 hηsupp
  let C : ℝ := max C₁ C₂
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  rw [hasDerivWithinAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  have htend : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝[Iic (0 : ℝ) \ {0}] 0) (𝓝 0) := by
    have habs : Tendsto (fun t : ℝ ↦ |t|) (𝓝[Iic (0 : ℝ) \ {0}] 0) (𝓝 0) := by
      simpa only [abs_zero] using
        (continuous_abs.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
    simpa only [mul_zero] using tendsto_const_nhds.mul habs
  refine squeeze_zero_norm'
    (f := fun t : ℝ ↦ slope (fun s ↦ mu2 (perturbedSquareOpen f η s)) 0 t - (-α₁)) ?_ htend
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ), self_mem_nhdsWithin] with
    t hball hmem
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
  rcases hmem with ⟨hle0, hne0⟩
  have hne0' : t ≠ 0 := hne0
  have ht_neg_delta : -δ < t := (abs_lt.mp hball).1
  have hu := hub t (hball.trans_le (min_le_left _ _))
  have hl := hlb t ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht_neg_delta, hle0⟩
  have hμ0 : mu2 (perturbedSquareOpen f η 0) = Real.pi ^ 2 := by
    rw [perturbedSquareOpen_zero, mu2_unitSquareOpen]
  have hdiff : |mu2 (perturbedSquareOpen f η t) - (Real.pi ^ 2 - α₁ * t)| ≤ C * t ^ 2 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hC2 : C₂ * t ^ 2 ≤ C * t ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t)
      linarith
    · have hC1 : C₁ * t ^ 2 ≤ C * t ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t)
      linarith
  have hsl : slope (fun s ↦ mu2 (perturbedSquareOpen f η s)) 0 t - (-α₁) =
      (mu2 (perturbedSquareOpen f η t) - (Real.pi ^ 2 - α₁ * t)) / t := by
    rw [slope_def_field, sub_zero, hμ0]
    field_simp [hne0']; ring
  rw [Real.norm_eq_abs, hsl, abs_div]
  calc |mu2 (perturbedSquareOpen f η t) - (Real.pi ^ 2 - α₁ * t)| / |t|
      ≤ (C * t ^ 2) / |t| := div_le_div_of_nonneg_right hdiff (abs_nonneg t)
    _ = C * |t| := by rw [← sq_abs t]; field_simp [abs_ne_zero.mpr hne0']

/-- Left derivative `F'_-(0) = -16 α₁ < 0` for `F(t) = μ₂(Ω_t) L(Ω_t)²` (`main.tex:1001-1002`). -/
theorem left_deriv_F_at_zero {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfsupp : tsupport f ⊆ Ioo 0 1)
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x)
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hsupp_sub : tsupport f ⊆ Ioo 0 (1 / 4) ∪ Ioo (3 / 4) 1)
    (hne : ∃ x₀ ∈ Ioo (0 : ℝ) 1, f x₀ ≠ 0)
    (hη : ContDiff ℝ ∞ η) (hη0 : η 0 = 1) (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2)) :
    let α₁ := 2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x
    HasDerivWithinAt
        (fun t ↦ mu2 (perturbedSquareOpen f η t) * planarPerimeter (perturbedSquareOpen f η t) ^ 2)
        (-16 * α₁) (Iic 0) 0 ∧
      -16 * α₁ < 0 := by
  intro α₁
  obtain ⟨hα₁_pos, _⟩ := hadamardMatrix_alpha_ineq hf.continuous.continuousOn hnn hsupp_sub hne
  have hμ := hasDerivWithinAt_mu2_perturbedSquareOpen hf hfsupp hsym hnn hsupp_sub hne hη hη0 hηsupp
  have hL :=
    (hasDerivAt_planarPerimeter_perturbedSquareOpen hf hfsupp hη hη0 hηsupp).hasDerivWithinAt
      (s := Iic (0 : ℝ))
  have hL_sq : HasDerivWithinAt (fun t ↦ planarPerimeter (perturbedSquareOpen f η t) ^ 2) 0
      (Iic 0) 0 := by
    convert hL.pow 2 using 1; ring
  have hF := hμ.mul hL_sq
  rw [planarPerimeter_perturbedSquareOpen_zero] at hF
  have hcoef : (-α₁) * (4 : ℝ) ^ 2 + mu2 (perturbedSquareOpen f η 0) * 0 = -16 * α₁ := by ring
  rw [hcoef] at hF
  exact ⟨hF, by linarith⟩

end UpperLowerBoundsAndDerivative

end Papers.arxiv_2305_11799
