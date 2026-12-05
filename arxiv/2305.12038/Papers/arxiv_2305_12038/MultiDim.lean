/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v1), https://arxiv.org/abs/2305.12038v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Multidimensional Time-Spectral Differential Operators, Strong Splitting, and Galerkin Forms

This module formalizes the differential operators, real-imaginary strong PDE splitting, and
Galerkin weak forms from Section 3 of Esmaily and Jia (`arXiv:2305.12038v1`),
covering:

1. Euclidean Fréchet gradient and divergence (`euclidGrad`, `euclidDiv`) and real $L^2(\Omega)$
   inner products (`l2Inner`, `l2VecInner`) on `EuclideanSpace ℝ (Fin d)` with `volume.restrict Ω`;
2. Real-imaginary splitting of the multidimensional strong PDE (`ad_md`, `chngov`, `qgh_decom`);
3. Multidimensional Galerkin bilinear form and right-hand side (`gal-bg`, `gal`, `gal-RHS`) and
   their complex-to-real splitting equivalences.

Stabilized weak forms (SUPG, VMS/GLS, ASU) and metric-tensor stabilization parameters are
formalized in `Papers.arxiv_2305_12038.MultiDimStabilized`.

## Main declarations

* Differential and $L^2$ operators: `euclidGrad`, `euclidDiv`, `l2Inner`, `l2VecInner`.
* Strong-form and Galerkin weak-form operators: `resRealGen`, `resImagGen`, `resRealLin`,
  `resImagLin`, `resReal`, `resImag`, `complexStrongResidualMD`, `galerkinFormMD`,
  `galerkinComplexIntegrand`, `galerkinRHSMD`, `galerkinComplexRHSIntegrand`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v1`, Section 3):
  * , , : `complexStrongResidualMD`,
    `complexStrongResidualMD_eq_resReal_add_I_mul_resImag`, `complexStrongPDE_iff_real_imag`.
  * , , : `galerkinFormMD`,
    `re_integral_galerkinComplexIntegrand_eq_galerkinFormMD`, `galerkinRHSMD`,
    `re_integral_complexRHSMD_eq_galerkinRHSMD`, `galerkinWeakForm_iff_real_imag`.

## Formalization Notes

* Line 491 writes $q, g, h \in \mathbb{Z}$, a domain-notation typo for $\mathbb{C}$ (`qgh_decom`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_12038

private lemma integrableOn_fun_add {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f g : E → ℝ} (hf : IntegrableOn f Ω μ) (hg : IntegrableOn g Ω μ) :
    IntegrableOn (fun x ↦ f x + g x) Ω μ :=
  hf.add hg

private lemma integrableOn_fun_neg {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f : E → ℝ} (hf : IntegrableOn f Ω μ) :
    IntegrableOn (fun x ↦ -(f x)) Ω μ :=
  hf.neg

private lemma integral_fun_add {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f g : E → ℝ} (hf : IntegrableOn f Ω μ) (hg : IntegrableOn g Ω μ) :
    (∫ x in Ω, (f x + g x) ∂μ) = (∫ x in Ω, f x ∂μ) + (∫ x in Ω, g x ∂μ) :=
  integral_add hf hg

private lemma integral_fun_neg {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f : E → ℝ} : (∫ x in Ω, -(f x) ∂μ) = -(∫ x in Ω, f x ∂μ) :=
  integral_neg f

/-! ### 1. Euclidean Differential Operators and Real $L^2(\Omega)$ Inner Products -/

section DiffAndL2

variable {d : ℕ}

/-- Fréchet gradient of `u : EuclideanSpace ℝ (Fin d) → ℝ` at `x` via Riesz representation. -/
def euclidGrad (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ u x)

/-- Definitional unfolding of `euclidGrad`. -/
theorem euclidGrad_def (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidGrad u x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ u x) := by rfl

/-- Left inner product with `euclidGrad u x` recovers `fderiv ℝ u x v`. -/
@[simp]
theorem inner_euclidGrad_left (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : inner ℝ (euclidGrad u x) v = fderiv ℝ u x v := by
  rw [euclidGrad_def, InnerProductSpace.toDual_symm_apply]

/-- Right inner product with `euclidGrad u x` recovers `fderiv ℝ u x v`. -/
@[simp]
theorem inner_euclidGrad_right (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (v x : EuclideanSpace ℝ (Fin d)) : inner ℝ v (euclidGrad u x) = fderiv ℝ u x v := by
  rw [real_inner_comm, inner_euclidGrad_left]

/-- The Euclidean gradient of the zero function vanishes. -/
@[simp]
theorem euclidGrad_zero (x : EuclideanSpace ℝ (Fin d)) :
    euclidGrad (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  simp [euclidGrad_def]

/-- Additivity of `euclidGrad` for differentiable scalar fields. -/
theorem euclidGrad_add {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    euclidGrad (fun y ↦ u y + v y) x = euclidGrad u x + euclidGrad v x := by
  rw [euclidGrad_def, show (fun y ↦ u y + v y) = u + v from rfl, fderiv_add hu hv, map_add,
    euclidGrad_def, euclidGrad_def]

/-- Subtraction of `euclidGrad` for differentiable scalar fields. -/
theorem euclidGrad_sub {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    euclidGrad (fun y ↦ u y - v y) x = euclidGrad u x - euclidGrad v x := by
  rw [euclidGrad_def, show (fun y ↦ u y - v y) = u - v from rfl, fderiv_sub hu hv, map_sub,
    euclidGrad_def, euclidGrad_def]

/-- Scalar homogeneity of `euclidGrad` for differentiable scalar fields. -/
theorem euclidGrad_smul (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    euclidGrad (fun y ↦ c * u y) x = c • euclidGrad u x := by
  rw [euclidGrad_def, fderiv_const_mul hu c, map_smul, euclidGrad_def]

/-- Linearity of `euclidGrad` over finite sums of differentiable scalar fields. -/
theorem euclidGrad_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (Φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hΦ : ∀ i ∈ s, DifferentiableAt ℝ (Φ i) x) :
    euclidGrad (fun y ↦ ∑ i ∈ s, c i * Φ i y) x = ∑ i ∈ s, c i • euclidGrad (Φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [euclidGrad_def]
  | @insert i s hi ih =>
    have hsi : ∀ j ∈ s, DifferentiableAt ℝ (Φ j) x :=
      fun j hj ↦ hΦ j (Finset.mem_insert_of_mem hj)
    have hsum : DifferentiableAt ℝ (fun y ↦ ∑ j ∈ s, c j * Φ j y) x :=
      DifferentiableAt.fun_sum fun j hj ↦ (hsi j hj).const_mul (c j)
    have hi_diff : DifferentiableAt ℝ (fun y ↦ c i * Φ i y) x :=
      (hΦ i (Finset.mem_insert_self i s)).const_mul (c i)
    simp_rw [Finset.sum_insert hi]
    rw [euclidGrad_add hi_diff hsum, euclidGrad_smul (c i) (hΦ i (Finset.mem_insert_self i s)),
      ih hsi]

/-- Euclidean divergence of a vector field `F` at `x` along standard basis directions. -/
def euclidDiv (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, (fderiv ℝ F x (EuclideanSpace.single j 1)).ofLp j

/-- Definitional unfolding of `euclidDiv`. -/
theorem euclidDiv_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv F x = ∑ j : Fin d, (fderiv ℝ F x (EuclideanSpace.single j 1)).ofLp j := by rfl

/-- The Euclidean divergence of the zero vector field vanishes. -/
@[simp]
theorem euclidDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  simp [euclidDiv_def]

/-- Additivity of `euclidDiv` for differentiable vector fields. -/
theorem euclidDiv_add {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    euclidDiv (fun y ↦ F y + G y) x = euclidDiv F x + euclidDiv G x := by
  simp only [euclidDiv_def]
  rw [show (fun y ↦ F y + G y) = F + G from rfl, fderiv_add hF hG]
  simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib]

/-- Scalar homogeneity of `euclidDiv` for differentiable vector fields. -/
theorem euclidDiv_smul (c : ℝ) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    euclidDiv (fun y ↦ c • F y) x = c * euclidDiv F x := by
  simp only [euclidDiv_def]
  rw [show (fun y ↦ c • F y) = c • F from rfl, fderiv_const_smul hF c]
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Real $L^2(\Omega)$ scalar inner product `(f, g)_Ω = ∫ x in Ω, f x * g x`. -/
def l2Inner (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ x in Ω, f x * g x

/-- Definitional unfolding of `l2Inner`. -/
theorem l2Inner_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : l2Inner Ω f g = ∫ x in Ω, f x * g x := by rfl

/-- Symmetry of `l2Inner`. -/
theorem l2Inner_comm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : l2Inner Ω f g = l2Inner Ω g f := by
  simp only [l2Inner_def, mul_comm]

/-- Left zero property for `l2Inner`. -/
@[simp] theorem l2Inner_zero_left (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : l2Inner Ω 0 g = 0 := by simp [l2Inner_def]

/-- Right zero property for `l2Inner`. -/
@[simp] theorem l2Inner_zero_right (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : l2Inner Ω f 0 = 0 := by simp [l2Inner_def]

/-- Left additivity for `l2Inner` under `IntegrableOn`. -/
theorem l2Inner_add_left (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : IntegrableOn (fun x ↦ f₁ x * g x) Ω)
    (hf₂ : IntegrableOn (fun x ↦ f₂ x * g x) Ω) :
    l2Inner Ω (f₁ + f₂) g = l2Inner Ω f₁ g + l2Inner Ω f₂ g := by
  simp only [l2Inner_def, Pi.add_apply, add_mul]; exact integral_fun_add hf₁ hf₂

/-- Right additivity for `l2Inner` under `IntegrableOn`. -/
theorem l2Inner_add_right (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁ : IntegrableOn (fun x ↦ f x * g₁ x) Ω)
    (hg₂ : IntegrableOn (fun x ↦ f x * g₂ x) Ω) :
    l2Inner Ω f (g₁ + g₂) = l2Inner Ω f g₁ + l2Inner Ω f g₂ := by
  simp only [l2Inner_def, Pi.add_apply, mul_add]; exact integral_fun_add hg₁ hg₂

/-- Left scalar multiplication for `l2Inner`. -/
theorem l2Inner_smul_left (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : l2Inner Ω (c • f) g = c * l2Inner Ω f g := by
  simp only [l2Inner_def, Pi.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul c _

/-- Right scalar multiplication for `l2Inner`. -/
theorem l2Inner_smul_right (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : l2Inner Ω f (c • g) = c * l2Inner Ω f g := by
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

/-- Real $L^2(\Omega)$ vector inner product `(F, G)_Ω = ∫ x in Ω, inner ℝ (F x) (G x)`. -/
def l2VecInner (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in Ω, inner ℝ (F x) (G x)

/-- Definitional unfolding of `l2VecInner`. -/
theorem l2VecInner_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    l2VecInner Ω F G = ∫ x in Ω, inner ℝ (F x) (G x) := by rfl

/-- Symmetry of `l2VecInner`. -/
theorem l2VecInner_comm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    l2VecInner Ω F G = l2VecInner Ω G F := by simp only [l2VecInner_def, real_inner_comm]

/-- Diagonal evaluation of `l2VecInner` in terms of squared norm. -/
theorem l2VecInner_self_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    l2VecInner Ω F F = ∫ x in Ω, ‖F x‖ ^ 2 := by
  simp only [l2VecInner_def, real_inner_self_eq_norm_sq]

/-- Left zero property for `l2VecInner`. -/
@[simp] theorem l2VecInner_zero_left (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    l2VecInner Ω 0 G = 0 := by simp [l2VecInner_def]

/-- Right zero property for `l2VecInner`. -/
@[simp] theorem l2VecInner_zero_right (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    l2VecInner Ω F 0 = 0 := by simp [l2VecInner_def]

/-- Left additivity for `l2VecInner` under `IntegrableOn`. -/
theorem l2VecInner_add_left (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {F₁ F₂ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF₁ : IntegrableOn (fun x ↦ inner ℝ (F₁ x) (G x)) Ω)
    (hF₂ : IntegrableOn (fun x ↦ inner ℝ (F₂ x) (G x)) Ω) :
    l2VecInner Ω (F₁ + F₂) G = l2VecInner Ω F₁ G + l2VecInner Ω F₂ G := by
  simp only [l2VecInner_def, Pi.add_apply, inner_add_left]; exact integral_fun_add hF₁ hF₂

/-- Right additivity for `l2VecInner` under `IntegrableOn`. -/
theorem l2VecInner_add_right (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {F G₁ G₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG₁ : IntegrableOn (fun x ↦ inner ℝ (F x) (G₁ x)) Ω)
    (hG₂ : IntegrableOn (fun x ↦ inner ℝ (F x) (G₂ x)) Ω) :
    l2VecInner Ω F (G₁ + G₂) = l2VecInner Ω F G₁ + l2VecInner Ω F G₂ := by
  simp only [l2VecInner_def, Pi.add_apply, inner_add_right]; exact integral_fun_add hG₁ hG₂

/-- Left scalar multiplication for `l2VecInner`. -/
theorem l2VecInner_smul_left (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    l2VecInner Ω (c • F) G = c * l2VecInner Ω F G := by
  simp only [l2VecInner_def, Pi.smul_apply, real_inner_smul_left]; exact integral_const_mul c _

/-- Right scalar multiplication for `l2VecInner`. -/
theorem l2VecInner_smul_right (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    l2VecInner Ω F (c • G) = c * l2VecInner Ω F G := by
  rw [l2VecInner_comm, l2VecInner_smul_left, l2VecInner_comm]

end DiffAndL2

/-! ### 2. Strong-Form Splitting and Galerkin Weak Form -/

section WeakForms

variable {d : ℕ}

/-- General real residual `r_r(φ) = -ω φ_i + a · ∇φ_r - diff_r - q_r` (`r_ri`). -/
def resRealGen (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (diff_r q_r φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -ω * φ_i x + inner ℝ (a x) (euclidGrad φ_r x) - diff_r x - q_r x

/-- Definitional unfolding of `resRealGen`. -/
theorem resRealGen_def (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (diff_r q_r φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    resRealGen a ω diff_r q_r φ_r φ_i x =
      -ω * φ_i x + inner ℝ (a x) (euclidGrad φ_r x) - diff_r x - q_r x := by rfl

/-- General imaginary residual `r_i(φ) = ω φ_r + a · ∇φ_i - diff_i - q_i` (`r_ri`). -/
def resImagGen (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (diff_i q_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ω * φ_r x + inner ℝ (a x) (euclidGrad φ_i x) - diff_i x - q_i x

/-- Definitional unfolding of `resImagGen`. -/
theorem resImagGen_def (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (diff_i q_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    resImagGen a ω diff_i q_i φ_r φ_i x =
      ω * φ_r x + inner ℝ (a x) (euclidGrad φ_i x) - diff_i x - q_i x := by rfl

/-- Homogeneous linear-element real residual `r_r(φ) = -ω φ_i + a · ∇φ_r`. -/
def resRealLin (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -ω * φ_i x + inner ℝ (a x) (euclidGrad φ_r x)

/-- Definitional unfolding of `resRealLin`. -/
theorem resRealLin_def (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    resRealLin a ω φ_r φ_i x = -ω * φ_i x + inner ℝ (a x) (euclidGrad φ_r x) := by rfl

/-- Homogeneous linear-element imaginary residual `r_i(φ) = ω φ_r + a · ∇φ_i`. -/
def resImagLin (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ω * φ_r x + inner ℝ (a x) (euclidGrad φ_i x)

/-- Definitional unfolding of `resImagLin`. -/
theorem resImagLin_def (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    resImagLin a ω φ_r φ_i x = ω * φ_r x + inner ℝ (a x) (euclidGrad φ_i x) := by rfl

/-- `resRealGen` with zero diffusive flux divergence and zero source equals `resRealLin`. -/
@[simp] theorem resRealGen_zero_diff_zero_q
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    resRealGen a ω 0 0 φ_r φ_i x = resRealLin a ω φ_r φ_i x := by
  simp [resRealGen_def, resRealLin_def]

/-- `resImagGen` with zero diffusive flux divergence and zero source equals `resImagLin`. -/
@[simp] theorem resImagGen_zero_diff_zero_q
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    resImagGen a ω 0 0 φ_r φ_i x = resImagLin a ω φ_r φ_i x := by
  simp [resImagGen_def, resImagLin_def]

/-- Full strong-form real residual with `euclidDiv (fun y ↦ κ y • euclidGrad φ_r y)` (`r_ri`). -/
def resReal (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ q_r φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  resRealGen a ω (fun y ↦ euclidDiv (fun z ↦ κ z • euclidGrad φ_r z) y) q_r φ_r φ_i x

/-- Definitional unfolding of `resReal`. -/
theorem resReal_def (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ q_r φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    resReal a ω κ q_r φ_r φ_i x = -ω * φ_i x + inner ℝ (a x) (euclidGrad φ_r x) -
      euclidDiv (fun z ↦ κ z • euclidGrad φ_r z) x - q_r x := by rfl

/-- Full strong-form imaginary residual with `euclidDiv (fun y ↦ κ y • euclidGrad φ_i y)`
(`r_ri`). -/
def resImag (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ q_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  resImagGen a ω (fun y ↦ euclidDiv (fun z ↦ κ z • euclidGrad φ_i z) y) q_i φ_r φ_i x

/-- Definitional unfolding of `resImag`. -/
theorem resImag_def (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ q_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    resImag a ω κ q_i φ_r φ_i x = ω * φ_r x + inner ℝ (a x) (euclidGrad φ_i x) -
      euclidDiv (fun z ↦ κ z • euclidGrad φ_i z) x - q_i x := by rfl

/-- Complex strong-form residual `i ω φ + a · ∇φ - ∇ · (κ ∇φ) - q` (`ad_md`). -/
def complexStrongResidualMD (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : ℝ) (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.I * (ω : ℂ) * φ x +
    ((inner ℝ (a x) (euclidGrad (fun y ↦ (φ y).re) x) : ℂ) +
      Complex.I * (inner ℝ (a x) (euclidGrad (fun y ↦ (φ y).im) x) : ℂ)) -
    ((euclidDiv (fun z ↦ κ z • euclidGrad (fun y ↦ (φ y).re) z) x : ℂ) +
      Complex.I * (euclidDiv (fun z ↦ κ z • euclidGrad (fun y ↦ (φ y).im) z) x : ℂ)) - q x

/-- Definitional unfolding of `complexStrongResidualMD`. -/
theorem complexStrongResidualMD_def
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → ℝ) (q φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexStrongResidualMD a ω κ q φ x = Complex.I * (ω : ℂ) * φ x +
      ((inner ℝ (a x) (euclidGrad (fun y ↦ (φ y).re) x) : ℂ) +
        Complex.I * (inner ℝ (a x) (euclidGrad (fun y ↦ (φ y).im) x) : ℂ)) -
      ((euclidDiv (fun z ↦ κ z • euclidGrad (fun y ↦ (φ y).re) z) x : ℂ) +
        Complex.I * (euclidDiv (fun z ↦ κ z • euclidGrad (fun y ↦ (φ y).im) z) x : ℂ)) -
      q x := by rfl

/-- Real-imaginary splitting of `complexStrongResidualMD` (`ad_md`, `chngov`, `qgh_decom`). -/
theorem complexStrongResidualMD_eq_resReal_add_I_mul_resImag
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → ℝ) (q φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexStrongResidualMD a ω κ q φ x =
      (resReal a ω κ (fun y ↦ (q y).re) (fun y ↦ (φ y).re) (fun y ↦ (φ y).im) x : ℂ) +
        Complex.I *
          (resImag a ω κ (fun y ↦ (q y).im) (fun y ↦ (φ y).re) (fun y ↦ (φ y).im) x : ℂ) := by
  rw [complexStrongResidualMD_def, resReal_def, resImag_def]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.add_re, Complex.sub_re]
  · simp [Complex.mul_im, Complex.add_im, Complex.sub_im]

/-- Equivalence of the complex boundary value problem (`ad_md`) with its real-imaginary system
(`chngov`, `qgh_decom`). -/
theorem complexStrongPDE_iff_real_imag
    (Ω Γ_g Γ_h : Set (EuclideanSpace ℝ (Fin d)))
    (a n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → ℝ) (q g h φ : EuclideanSpace ℝ (Fin d) → ℂ) :
    ((∀ x ∈ Ω, complexStrongResidualMD a ω κ q φ x = 0) ∧
      (∀ x ∈ Γ_g, φ x = g x) ∧
      (∀ x ∈ Γ_h, (κ x : ℂ) * ((inner ℝ (n x) (euclidGrad (fun y ↦ (φ y).re) x) : ℂ) +
        Complex.I * (inner ℝ (n x) (euclidGrad (fun y ↦ (φ y).im) x) : ℂ)) = h x)) ↔
    ((∀ x ∈ Ω,
        resReal a ω κ (fun y ↦ (q y).re) (fun y ↦ (φ y).re) (fun y ↦ (φ y).im) x = 0 ∧
        resImag a ω κ (fun y ↦ (q y).im) (fun y ↦ (φ y).re) (fun y ↦ (φ y).im) x = 0) ∧
      (∀ x ∈ Γ_g, (φ x).re = (g x).re ∧ (φ x).im = (g x).im) ∧
      (∀ x ∈ Γ_h,
        κ x * inner ℝ (n x) (euclidGrad (fun y ↦ (φ y).re) x) = (h x).re ∧
        κ x * inner ℝ (n x) (euclidGrad (fun y ↦ (φ y).im) x) = (h x).im)) := by
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall₂_congr fun x _ ↦ ?_
    rw [complexStrongResidualMD_eq_resReal_add_I_mul_resImag, Complex.ext_iff]; simp
  · exact forall₂_congr fun x _ ↦ Complex.ext_iff
  · refine forall₂_congr fun x _ ↦ ?_
    rw [Complex.ext_iff]; simp

/-- Multidimensional real-imaginary Galerkin bilinear form `B_G(w_r, w_i; φ_r, φ_i)` (`gal`). -/
def galerkinFormMD (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → ℝ) (w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  -l2Inner Ω w_r (fun x ↦ ω * φ_i x) +
    l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad φ_r x)) +
    l2VecInner Ω (euclidGrad w_r) (fun x ↦ κ x • euclidGrad φ_r x) +
    l2Inner Ω w_i (fun x ↦ ω * φ_r x) +
    l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad φ_i x)) +
    l2VecInner Ω (euclidGrad w_i) (fun x ↦ κ x • euclidGrad φ_i x)

/-- Definitional unfolding of `galerkinFormMD`. -/
theorem galerkinFormMD_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → ℝ) (w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) :
    galerkinFormMD Ω a ω κ w_r w_i φ_r φ_i =
      -l2Inner Ω w_r (fun x ↦ ω * φ_i x) +
        l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad φ_r x)) +
        l2VecInner Ω (euclidGrad w_r) (fun x ↦ κ x • euclidGrad φ_r x) +
        l2Inner Ω w_i (fun x ↦ ω * φ_r x) +
        l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad φ_i x)) +
        l2VecInner Ω (euclidGrad w_i) (fun x ↦ κ x • euclidGrad φ_i x) := by rfl

/-- Complex Galerkin integrand `(w_r - i w_i)(i ω φ + a · ∇φ) + κ ⟨∇w_r - i ∇w_i, ∇φ⟩`. -/
def galerkinComplexIntegrand (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : ℝ) (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((w_r x : ℂ) - Complex.I * (w_i x : ℂ)) *
    (Complex.I * (ω : ℂ) * ((φ_r x : ℂ) + Complex.I * (φ_i x : ℂ)) +
      ((inner ℝ (a x) (euclidGrad φ_r x) : ℂ) +
        Complex.I * (inner ℝ (a x) (euclidGrad φ_i x) : ℂ))) +
  (κ x : ℂ) * ∑ j : Fin d,
    (((euclidGrad w_r x).ofLp j : ℂ) - Complex.I * ((euclidGrad w_i x).ofLp j : ℂ)) *
      (((euclidGrad φ_r x).ofLp j : ℂ) + Complex.I * ((euclidGrad φ_i x).ofLp j : ℂ))

/-- Definitional unfolding of `galerkinComplexIntegrand`. -/
theorem galerkinComplexIntegrand_def (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : ℝ) (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    galerkinComplexIntegrand a ω κ w_r w_i φ_r φ_i x =
      ((w_r x : ℂ) - Complex.I * (w_i x : ℂ)) *
        (Complex.I * (ω : ℂ) * ((φ_r x : ℂ) + Complex.I * (φ_i x : ℂ)) +
          ((inner ℝ (a x) (euclidGrad φ_r x) : ℂ) +
             Complex.I * (inner ℝ (a x) (euclidGrad φ_i x) : ℂ))) +
      (κ x : ℂ) * ∑ j : Fin d,
        (((euclidGrad w_r x).ofLp j : ℂ) - Complex.I * ((euclidGrad w_i x).ofLp j : ℂ)) *
          (((euclidGrad φ_r x).ofLp j : ℂ) + Complex.I * ((euclidGrad φ_i x).ofLp j : ℂ)) := by
  rfl

/-- Pointwise real part of `galerkinComplexIntegrand` matches the integrand of `galerkinFormMD`. -/
theorem re_galerkinComplexIntegrand_eq
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (galerkinComplexIntegrand a ω κ w_r w_i φ_r φ_i x).re =
      -(w_r x * (ω * φ_i x)) + w_r x * inner ℝ (a x) (euclidGrad φ_r x) +
        inner ℝ (euclidGrad w_r x) (κ x • euclidGrad φ_r x) +
        w_i x * (ω * φ_r x) + w_i x * inner ℝ (a x) (euclidGrad φ_i x) +
        inner ℝ (euclidGrad w_i x) (κ x • euclidGrad φ_i x) := by
  rw [galerkinComplexIntegrand_def]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.add_im, Complex.mul_im,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_sum, inner_smul_right, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add, zero_sub]
  have hgrad :
      (κ x * ∑ j : Fin d,
        ((euclidGrad w_r x).ofLp j * (euclidGrad φ_r x).ofLp j -
          -(euclidGrad w_i x).ofLp j * (euclidGrad φ_i x).ofLp j)) =
      κ x * (∑ j : Fin d, (euclidGrad φ_r x).ofLp j * (euclidGrad w_r x).ofLp j) +
        κ x * (∑ j : Fin d, (euclidGrad φ_i x).ofLp j * (euclidGrad w_i x).ofLp j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hgrad]
  ring

/-- Complex-to-real splitting equivalence for `galerkinFormMD` (`gal`). -/
theorem re_integral_galerkinComplexIntegrand_eq_galerkinFormMD
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → ℝ) (w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : IntegrableOn (galerkinComplexIntegrand a ω κ w_r w_i φ_r φ_i) Ω)
    (h1 : IntegrableOn (fun x ↦ w_r x * (ω * φ_i x)) Ω)
    (h2 : IntegrableOn (fun x ↦ w_r x * inner ℝ (a x) (euclidGrad φ_r x)) Ω)
    (h3 : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_r x) (κ x • euclidGrad φ_r x)) Ω)
    (h4 : IntegrableOn (fun x ↦ w_i x * (ω * φ_r x)) Ω)
    (h5 : IntegrableOn (fun x ↦ w_i x * inner ℝ (a x) (euclidGrad φ_i x)) Ω)
    (h6 : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_i x) (κ x • euclidGrad φ_i x)) Ω) :
    (∫ x in Ω, galerkinComplexIntegrand a ω κ w_r w_i φ_r φ_i x).re =
      galerkinFormMD Ω a ω κ w_r w_i φ_r φ_i := by
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hC]
  simp_rw [Complex.reCLM_apply, re_galerkinComplexIntegrand_eq]
  have ha := integrableOn_fun_add (integrableOn_fun_neg h1) h2
  have hb := integrableOn_fun_add ha h3
  have hc := integrableOn_fun_add hb h4
  have hd := integrableOn_fun_add hc h5
  rw [integral_fun_add hd h6, integral_fun_add hc h5, integral_fun_add hb h4,
    integral_fun_add ha h3, integral_fun_add (integrableOn_fun_neg h1) h2, integral_fun_neg]
  rfl

/-- Real-imaginary right-hand side functional `F(w_r, w_i)` (`gal-RHS`). -/
def galerkinRHSMD (Ω Γ_h : Set (EuclideanSpace ℝ (Fin d)))
    (μ_h : Measure (EuclideanSpace ℝ (Fin d)))
    (q_r q_i h_r h_i w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  l2Inner Ω w_r q_r + l2Inner Ω w_i q_i +
    (∫ x in Γ_h, w_r x * h_r x ∂μ_h) + (∫ x in Γ_h, w_i x * h_i x ∂μ_h)

/-- Definitional unfolding of `galerkinRHSMD`. -/
theorem galerkinRHSMD_def (Ω Γ_h : Set (EuclideanSpace ℝ (Fin d)))
    (μ_h : Measure (EuclideanSpace ℝ (Fin d)))
    (q_r q_i h_r h_i w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ) :
    galerkinRHSMD Ω Γ_h μ_h q_r q_i h_r h_i w_r w_i =
      l2Inner Ω w_r q_r + l2Inner Ω w_i q_i +
        (∫ x in Γ_h, w_r x * h_r x ∂μ_h) + (∫ x in Γ_h, w_i x * h_i x ∂μ_h) := by rfl

/-- Complex pairing integrand `(w_r - i w_i)(f_r + i f_i)` for source and Neumann terms. -/
def galerkinComplexRHSIntegrand (w_r w_i f_r f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((w_r x : ℂ) - Complex.I * (w_i x : ℂ)) * ((f_r x : ℂ) + Complex.I * (f_i x : ℂ))

/-- Definitional unfolding of `galerkinComplexRHSIntegrand`. -/
theorem galerkinComplexRHSIntegrand_def (w_r w_i f_r f_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    galerkinComplexRHSIntegrand w_r w_i f_r f_i x =
      ((w_r x : ℂ) - Complex.I * (w_i x : ℂ)) * ((f_r x : ℂ) + Complex.I * (f_i x : ℂ)) := by rfl

/-- Complex-to-real splitting equivalence for `galerkinRHSMD` (`gal-RHS`). -/
theorem re_integral_complexRHSMD_eq_galerkinRHSMD
    (Ω Γ_h : Set (EuclideanSpace ℝ (Fin d))) (μ_h : Measure (EuclideanSpace ℝ (Fin d)))
    (q_r q_i h_r h_i w_r w_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : IntegrableOn (galerkinComplexRHSIntegrand w_r w_i q_r q_i) Ω)
    (hΓ : IntegrableOn (galerkinComplexRHSIntegrand w_r w_i h_r h_i) Γ_h μ_h)
    (h1 : IntegrableOn (fun x ↦ w_r x * q_r x) Ω)
    (h2 : IntegrableOn (fun x ↦ w_i x * q_i x) Ω)
    (h3 : IntegrableOn (fun x ↦ w_r x * h_r x) Γ_h μ_h)
    (h4 : IntegrableOn (fun x ↦ w_i x * h_i x) Γ_h μ_h) :
    (∫ x in Ω, galerkinComplexRHSIntegrand w_r w_i q_r q_i x).re +
        (∫ x in Γ_h, galerkinComplexRHSIntegrand w_r w_i h_r h_i x ∂μ_h).re =
      galerkinRHSMD Ω Γ_h μ_h q_r q_i h_r h_i w_r w_i := by
  have hre : ∀ f_r f_i : EuclideanSpace ℝ (Fin d) → ℝ, ∀ x,
      (galerkinComplexRHSIntegrand w_r w_i f_r f_i x).re = w_r x * f_r x + w_i x * f_i x := by
    intro f_r f_i x; rw [galerkinComplexRHSIntegrand_def]; simp [Complex.mul_re]
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hΩ,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hΓ]
  simp_rw [Complex.reCLM_apply, hre]
  rw [integral_fun_add h1 h2, integral_fun_add h3 h4, galerkinRHSMD_def, l2Inner_def, l2Inner_def]
  ring

/-- Equivalence between testing `galerkinFormMD = galerkinRHSMD` on all test pairs `(w_r, w_i)`
and satisfying the separate real and imaginary equations (`gal-bg`). -/
theorem galerkinWeakForm_iff_real_imag
    (Ω Γ_h : Set (EuclideanSpace ℝ (Fin d))) (μ_h : Measure (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ q_r q_i h_r h_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) :
    (∀ w_r ∈ V, ∀ w_i ∈ V, galerkinFormMD Ω a ω κ w_r w_i φ_r φ_i =
        galerkinRHSMD Ω Γ_h μ_h q_r q_i h_r h_i w_r w_i) ↔
    ((∀ w_r ∈ V, galerkinFormMD Ω a ω κ w_r 0 φ_r φ_i =
          galerkinRHSMD Ω Γ_h μ_h q_r q_i h_r h_i w_r 0) ∧
      (∀ w_i ∈ V, galerkinFormMD Ω a ω κ 0 w_i φ_r φ_i =
          galerkinRHSMD Ω Γ_h μ_h q_r q_i h_r h_i 0 w_i)) := by
  have hgrad0 : euclidGrad (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := funext euclidGrad_zero
  have hB_add : ∀ w_r w_i,
      galerkinFormMD Ω a ω κ w_r w_i φ_r φ_i =
        galerkinFormMD Ω a ω κ w_r 0 φ_r φ_i + galerkinFormMD Ω a ω κ 0 w_i φ_r φ_i := by
    intro w_r w_i
    simp only [galerkinFormMD_def, hgrad0, l2Inner_zero_left, l2VecInner_zero_left]
    ring
  have hF_add : ∀ w_r w_i,
      galerkinRHSMD Ω Γ_h μ_h q_r q_i h_r h_i w_r w_i =
        galerkinRHSMD Ω Γ_h μ_h q_r q_i h_r h_i w_r 0 +
          galerkinRHSMD Ω Γ_h μ_h q_r q_i h_r h_i 0 w_i := by
    intro w_r w_i
    simp only [galerkinRHSMD_def, l2Inner_zero_left, Pi.zero_apply, zero_mul, integral_zero]
    ring
  refine ⟨fun h ↦ ⟨fun w_r hwr ↦ h w_r hwr 0 V.zero_mem,
    fun w_i hwi ↦ h 0 V.zero_mem w_i hwi⟩, ?_⟩
  intro ⟨hr, hi⟩ w_r hwr w_i hwi
  rw [hB_add w_r w_i, hF_add w_r w_i, hr w_r hwr, hi w_i hwi]

end WeakForms

end Papers.arxiv_2305_12038

end
