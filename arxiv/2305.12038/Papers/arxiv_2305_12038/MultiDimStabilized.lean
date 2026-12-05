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

public import Papers.arxiv_2305_12038.MultiDim
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Multidimensional Stabilized Weak Forms and Metric Tensor Stabilization Parameters

Formalization of the stabilized bilinear forms and metric-tensor stabilization parameters from
Section 3 of Esmaily and Jia (`arXiv:2305.12038v1`), building on
`Papers.arxiv_2305_12038.MultiDim`:

1. Multidimensional SUPG (`supg-bs`, `supg`, `r_ri`), VMS/GLS (`vms-bv`, `vms`), and ASU
   (`asu-ba`, `asu1`, `asu`) bilinear forms;
2. Metric tensor `G = Jᵀ * J` (`G_def`), Frobenius inner product, multidimensional stabilization
   parameters (`tau_conv-md`, `tau_diff-md`, `tau_supg-md`), exact 1D reduction, `kappaASUMD`
   (`kasu-md`), `omegaHatLim` (`omegah-lim`), and `tauMax` (`tau_max`).

## Main declarations

* Stabilized weak forms: `supgFormMD`, `supgFormElementGen`, `vmsFormMD`, `vmsFormElementGen`,
  `asuFormMD`, `asuComplexIntegrand`.
* Metric tensor & parameters: `metricTensor`, `frobeniusInner`, `tauConvInvSqMD`, `tauDiffInvSqMD`,
  `tauMD`, `kappaASUMD`, `tauMax`, `omegaHat`, `omegaHatLim`.

## Source correspondence (`main.tex`, Section 3)

* , , : `supgFormMD`, `supgFormElementGen`,
  `supgFormElementGen_eq_supgFormMD`.
* , : `vmsFormMD`, `vmsFormElementGen`, `vmsFormMD_eq_gls`.
* , , , : `asuFormMD`,
  `asuComplexIntegrand`, `re_integral_asuComplexIntegrand_eq_asuFormMD`, `kappaASUMD`,
  `kappaASUMD_eq_of_tauDiffInvSqMD`.
* , , , :
  `metricTensor`, `frobeniusInner`, `tauConvInvSqMD`, `tauDiffInvSqMD`, `tauMD`,
  `tauConvInvSqMD_oneD`, `tauDiffInvSqMD_oneD`, `tauMD_oneD`.
* , : `omegaHatLim`, `tauMax`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2305_12038

private lemma integrableOn_fun_add {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f g : E → ℝ} (hf : IntegrableOn f Ω μ) (hg : IntegrableOn g Ω μ) :
    IntegrableOn (fun x ↦ f x + g x) Ω μ := hf.add hg

private lemma integrableOn_fun_sub {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f g : E → ℝ} (hf : IntegrableOn f Ω μ) (hg : IntegrableOn g Ω μ) :
    IntegrableOn (fun x ↦ f x - g x) Ω μ := hf.sub hg

private lemma integrableOn_fun_neg {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f : E → ℝ} (hf : IntegrableOn f Ω μ) : IntegrableOn (fun x ↦ -(f x)) Ω μ := hf.neg

private lemma integral_fun_add {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f g : E → ℝ} (hf : IntegrableOn f Ω μ) (hg : IntegrableOn g Ω μ) :
    (∫ x in Ω, (f x + g x) ∂μ) = (∫ x in Ω, f x ∂μ) + (∫ x in Ω, g x ∂μ) := integral_add hf hg

private lemma integral_fun_sub {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f g : E → ℝ} (hf : IntegrableOn f Ω μ) (hg : IntegrableOn g Ω μ) :
    (∫ x in Ω, (f x - g x) ∂μ) = (∫ x in Ω, f x ∂μ) - (∫ x in Ω, g x ∂μ) := integral_sub hf hg

private lemma integral_fun_neg {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f : E → ℝ} : (∫ x in Ω, -(f x) ∂μ) = -(∫ x in Ω, f x ∂μ) := integral_neg f

/-! ### 1. Multidimensional Stabilized Weak Forms (SUPG, VMS/GLS, ASU) -/

section StabilizedForms

variable {d : ℕ}

/-- Homogeneous linear-element SUPG bilinear form `B_S(w_r, w_i; φ_r, φ_i)` (`supg`). -/
def supgFormMD (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ : EuclideanSpace ℝ (Fin d) → ℝ) (w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  galerkinFormMD Ω a ω κ w_r w_i φ_r φ_i +
    l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_r x)) (resRealLin a ω φ_r φ_i) +
    l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_i x)) (resImagLin a ω φ_r φ_i)

/-- Definitional unfolding of `supgFormMD`. -/
theorem supgFormMD_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ : EuclideanSpace ℝ (Fin d) → ℝ) (w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) :
    supgFormMD Ω a ω κ τ w_r w_i φ_r φ_i = galerkinFormMD Ω a ω κ w_r w_i φ_r φ_i +
      l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_r x)) (resRealLin a ω φ_r φ_i) +
      l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_i x)) (resImagLin a ω φ_r φ_i) := by
  rfl

/-- Element-wise general SUPG form (`supg`, `r_ri`) with element interiors `elems`, diffusive flux
divergence `diff_r, diff_i`, and sources `q_r, q_i`. -/
def supgFormElementGen {K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (elems : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ diff_r diff_i q_r q_i w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  galerkinFormMD Ω a ω κ w_r w_i φ_r φ_i + ∑ e : Fin K,
    (l2Inner (elems e) (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_r x))
        (resRealGen a ω diff_r q_r φ_r φ_i) +
      l2Inner (elems e) (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_i x))
        (resImagGen a ω diff_i q_i φ_r φ_i))

/-- Definitional unfolding of `supgFormElementGen`. -/
theorem supgFormElementGen_def {K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (elems : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ diff_r diff_i q_r q_i w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) :
    supgFormElementGen Ω elems a ω κ τ diff_r diff_i q_r q_i w_r w_i φ_r φ_i =
      galerkinFormMD Ω a ω κ w_r w_i φ_r φ_i + ∑ e : Fin K,
        (l2Inner (elems e) (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_r x))
            (resRealGen a ω diff_r q_r φ_r φ_i) +
          l2Inner (elems e) (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_i x))
            (resImagGen a ω diff_i q_i φ_r φ_i)) := by rfl

/-- Reduction of `supgFormElementGen` to `supgFormMD` for linear elements (`diff = 0`, `q = 0`)
on a measurable disjoint partition of `Ω`. -/
theorem supgFormElementGen_eq_supgFormMD {K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (elems : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ e, MeasurableSet (elems e))
    (hdisj : Pairwise fun e₁ e₂ ↦ Disjoint (elems e₁) (elems e₂))
    (hcover : ⋃ e, elems e = Ω)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hr : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω φ_r φ_i x) Ω)
    (hi : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω φ_r φ_i x) Ω) :
    supgFormElementGen Ω elems a ω κ τ 0 0 0 0 w_r w_i φ_r φ_i =
      supgFormMD Ω a ω κ τ w_r w_i φ_r φ_i := by
  rw [supgFormElementGen_def, supgFormMD_def, Finset.sum_add_distrib]
  have hsub : ∀ e : Fin K, elems e ⊆ Ω := fun e ↦ hcover ▸ Set.subset_iUnion elems e
  have hsum_r : ∑ e : Fin K, l2Inner (elems e)
      (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_r x)) (resRealGen a ω 0 0 φ_r φ_i) =
      l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_r x)) (resRealLin a ω φ_r φ_i) := by
    simp only [l2Inner_def, resRealGen_zero_diff_zero_q]
    rw [← hcover]
    exact (integral_iUnion_fintype hmeas hdisj fun e ↦ hr.mono_set (hsub e)).symm
  have hsum_i : ∑ e : Fin K, l2Inner (elems e)
      (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_i x)) (resImagGen a ω 0 0 φ_r φ_i) =
      l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_i x)) (resImagLin a ω φ_r φ_i) := by
    simp only [l2Inner_def, resImagGen_zero_diff_zero_q]
    rw [← hcover]
    exact (integral_iUnion_fintype hmeas hdisj fun e ↦ hi.mono_set (hsub e)).symm
  rw [hsum_r, hsum_i]; ring

/-- Homogeneous linear-element VMS/GLS bilinear form `B_V(w_r, w_i; φ_r, φ_i)` (`vms`). -/
def vmsFormMD (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ : EuclideanSpace ℝ (Fin d) → ℝ) (w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  supgFormMD Ω a ω κ τ w_r w_i φ_r φ_i +
    l2Inner Ω (fun x ↦ τ x * ω * w_r x) (resImagLin a ω φ_r φ_i) -
    l2Inner Ω (fun x ↦ τ x * ω * w_i x) (resRealLin a ω φ_r φ_i)

/-- Definitional unfolding of `vmsFormMD`. -/
theorem vmsFormMD_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ : EuclideanSpace ℝ (Fin d) → ℝ) (w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) :
    vmsFormMD Ω a ω κ τ w_r w_i φ_r φ_i = supgFormMD Ω a ω κ τ w_r w_i φ_r φ_i +
      l2Inner Ω (fun x ↦ τ x * ω * w_r x) (resImagLin a ω φ_r φ_i) -
      l2Inner Ω (fun x ↦ τ x * ω * w_i x) (resRealLin a ω φ_r φ_i) := by rfl

/-- Element-wise general VMS/GLS form (`vms`, `r_ri`). -/
def vmsFormElementGen {K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (elems : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ diff_r diff_i q_r q_i w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  supgFormElementGen Ω elems a ω κ τ diff_r diff_i q_r q_i w_r w_i φ_r φ_i + ∑ e : Fin K,
    (l2Inner (elems e) (fun x ↦ τ x * ω * w_r x) (resImagGen a ω diff_i q_i φ_r φ_i) -
      l2Inner (elems e) (fun x ↦ τ x * ω * w_i x) (resRealGen a ω diff_r q_r φ_r φ_i))

/-- Definitional unfolding of `vmsFormElementGen`. -/
theorem vmsFormElementGen_def {K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (elems : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ diff_r diff_i q_r q_i w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) :
    vmsFormElementGen Ω elems a ω κ τ diff_r diff_i q_r q_i w_r w_i φ_r φ_i =
      supgFormElementGen Ω elems a ω κ τ diff_r diff_i q_r q_i w_r w_i φ_r φ_i + ∑ e : Fin K,
        (l2Inner (elems e) (fun x ↦ τ x * ω * w_r x) (resImagGen a ω diff_i q_i φ_r φ_i) -
          l2Inner (elems e) (fun x ↦ τ x * ω * w_i x) (resRealGen a ω diff_r q_r φ_r φ_i)) := by
  rfl

/-- Equivalence of `vmsFormMD` with the Galerkin/least-squares residual pairing (`lsq-base`,
`vms`) for linear elements. -/
theorem vmsFormMD_eq_gls (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ τ w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hr₁ : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω φ_r φ_i x) Ω)
    (hr₂ : IntegrableOn (fun x ↦ (τ x * ω * w_i x) * resRealLin a ω φ_r φ_i x) Ω)
    (hi₁ : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω φ_r φ_i x) Ω)
    (hi₂ : IntegrableOn (fun x ↦ (τ x * ω * w_r x) * resImagLin a ω φ_r φ_i x) Ω) :
    vmsFormMD Ω a ω κ τ w_r w_i φ_r φ_i = galerkinFormMD Ω a ω κ w_r w_i φ_r φ_i +
      l2Inner Ω (fun x ↦ τ x * resRealLin a ω w_r w_i x) (resRealLin a ω φ_r φ_i) +
      l2Inner Ω (fun x ↦ τ x * resImagLin a ω w_r w_i x) (resImagLin a ω φ_r φ_i) := by
  rw [vmsFormMD_def, supgFormMD_def]
  simp only [l2Inner_def]
  have hreal : (∫ x in Ω,
      (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a ω φ_r φ_i x) -
      (∫ x in Ω, (τ x * ω * w_i x) * resRealLin a ω φ_r φ_i x) =
      ∫ x in Ω, (τ x * resRealLin a ω w_r w_i x) * resRealLin a ω φ_r φ_i x := by
    rw [← integral_fun_sub hr₁ hr₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [resRealLin_def]; ring
  have himag : (∫ x in Ω,
      (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a ω φ_r φ_i x) +
      (∫ x in Ω, (τ x * ω * w_r x) * resImagLin a ω φ_r φ_i x) =
      ∫ x in Ω, (τ x * resImagLin a ω w_r w_i x) * resImagLin a ω φ_r φ_i x := by
    rw [← integral_fun_add hi₁ hi₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [resImagLin_def]; ring
  linarith

/-- Multidimensional real-imaginary ASU bilinear form `B_A(w_r, w_i; φ_r, φ_i)` (`asu`). -/
def asuFormMD (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  -l2Inner Ω w_r (fun x ↦ ωHat_r x * φ_i x) - l2Inner Ω w_r (fun x ↦ ωHat_i x * φ_r x) +
    l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad φ_r x)) +
    l2VecInner Ω (euclidGrad w_r) (fun x ↦ κ x • euclidGrad φ_r x) +
    l2Inner Ω w_i (fun x ↦ ωHat_r x * φ_r x) - l2Inner Ω w_i (fun x ↦ ωHat_i x * φ_i x) +
    l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad φ_i x)) +
    l2VecInner Ω (euclidGrad w_i) (fun x ↦ κ x • euclidGrad φ_i x) +
    l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_r x))
      (fun x ↦ inner ℝ (a x) (euclidGrad φ_r x)) +
    l2VecInner Ω (euclidGrad w_r) (fun x ↦ κ_r x • euclidGrad φ_r x) -
    l2VecInner Ω (euclidGrad w_r) (fun x ↦ κ_i x • euclidGrad φ_i x) +
    l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_i x))
      (fun x ↦ inner ℝ (a x) (euclidGrad φ_i x)) +
    l2VecInner Ω (euclidGrad w_i) (fun x ↦ κ_r x • euclidGrad φ_i x) +
    l2VecInner Ω (euclidGrad w_i) (fun x ↦ κ_i x • euclidGrad φ_r x)

/-- Definitional unfolding of `asuFormMD`. -/
theorem asuFormMD_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ) :
    asuFormMD Ω a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i =
      -l2Inner Ω w_r (fun x ↦ ωHat_r x * φ_i x) - l2Inner Ω w_r (fun x ↦ ωHat_i x * φ_r x) +
        l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad φ_r x)) +
        l2VecInner Ω (euclidGrad w_r) (fun x ↦ κ x • euclidGrad φ_r x) +
        l2Inner Ω w_i (fun x ↦ ωHat_r x * φ_r x) - l2Inner Ω w_i (fun x ↦ ωHat_i x * φ_i x) +
        l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad φ_i x)) +
        l2VecInner Ω (euclidGrad w_i) (fun x ↦ κ x • euclidGrad φ_i x) +
        l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_r x))
          (fun x ↦ inner ℝ (a x) (euclidGrad φ_r x)) +
        l2VecInner Ω (euclidGrad w_r) (fun x ↦ κ_r x • euclidGrad φ_r x) -
        l2VecInner Ω (euclidGrad w_r) (fun x ↦ κ_i x • euclidGrad φ_i x) +
        l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad w_i x))
          (fun x ↦ inner ℝ (a x) (euclidGrad φ_i x)) +
        l2VecInner Ω (euclidGrad w_i) (fun x ↦ κ_r x • euclidGrad φ_i x) +
        l2VecInner Ω (euclidGrad w_i) (fun x ↦ κ_i x • euclidGrad φ_r x) := by rfl

/-- Complex ASU integrand corresponding to `asu1` with `ω̂ = ω̂_r + i ω̂_i` and
`κ_ASU = κ_r + i κ_i`. -/
def asuComplexIntegrand (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((w_r x : ℂ) - Complex.I * (w_i x : ℂ)) *
    (Complex.I * ((ωHat_r x : ℂ) + Complex.I * (ωHat_i x : ℂ)) *
        ((φ_r x : ℂ) + Complex.I * (φ_i x : ℂ)) +
      ((inner ℝ (a x) (euclidGrad φ_r x) : ℂ) +
        Complex.I * (inner ℝ (a x) (euclidGrad φ_i x) : ℂ))) +
  (τ x : ℂ) * (((inner ℝ (a x) (euclidGrad w_r x) : ℂ) -
      Complex.I * (inner ℝ (a x) (euclidGrad w_i x) : ℂ)) *
    ((inner ℝ (a x) (euclidGrad φ_r x) : ℂ) +
      Complex.I * (inner ℝ (a x) (euclidGrad φ_i x) : ℂ))) +
  ((κ x : ℂ) + ((κ_r x : ℂ) + Complex.I * (κ_i x : ℂ))) * ∑ j : Fin d,
    (((euclidGrad w_r x).ofLp j : ℂ) - Complex.I * ((euclidGrad w_i x).ofLp j : ℂ)) *
      (((euclidGrad φ_r x).ofLp j : ℂ) + Complex.I * ((euclidGrad φ_i x).ofLp j : ℂ))

/-- Definitional unfolding of `asuComplexIntegrand`. -/
theorem asuComplexIntegrand_def (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    asuComplexIntegrand a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i x =
      ((w_r x : ℂ) - Complex.I * (w_i x : ℂ)) *
        (Complex.I * ((ωHat_r x : ℂ) + Complex.I * (ωHat_i x : ℂ)) *
            ((φ_r x : ℂ) + Complex.I * (φ_i x : ℂ)) +
          ((inner ℝ (a x) (euclidGrad φ_r x) : ℂ) +
            Complex.I * (inner ℝ (a x) (euclidGrad φ_i x) : ℂ))) +
      (τ x : ℂ) * (((inner ℝ (a x) (euclidGrad w_r x) : ℂ) -
          Complex.I * (inner ℝ (a x) (euclidGrad w_i x) : ℂ)) *
        ((inner ℝ (a x) (euclidGrad φ_r x) : ℂ) +
          Complex.I * (inner ℝ (a x) (euclidGrad φ_i x) : ℂ))) +
      ((κ x : ℂ) + ((κ_r x : ℂ) + Complex.I * (κ_i x : ℂ))) * ∑ j : Fin d,
        (((euclidGrad w_r x).ofLp j : ℂ) - Complex.I * ((euclidGrad w_i x).ofLp j : ℂ)) *
          (((euclidGrad φ_r x).ofLp j : ℂ) + Complex.I * ((euclidGrad φ_i x).ofLp j : ℂ)) := by
  rfl

/-- Pointwise real part of `asuComplexIntegrand` matches the integrand of `asuFormMD`. -/
theorem re_asuComplexIntegrand_eq
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (asuComplexIntegrand a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i x).re =
      -(w_r x * (ωHat_r x * φ_i x)) - w_r x * (ωHat_i x * φ_r x) +
        w_r x * inner ℝ (a x) (euclidGrad φ_r x) +
        inner ℝ (euclidGrad w_r x) (κ x • euclidGrad φ_r x) +
        w_i x * (ωHat_r x * φ_r x) - w_i x * (ωHat_i x * φ_i x) +
        w_i x * inner ℝ (a x) (euclidGrad φ_i x) +
        inner ℝ (euclidGrad w_i x) (κ x • euclidGrad φ_i x) +
        (τ x * inner ℝ (a x) (euclidGrad w_r x)) * inner ℝ (a x) (euclidGrad φ_r x) +
        inner ℝ (euclidGrad w_r x) (κ_r x • euclidGrad φ_r x) -
        inner ℝ (euclidGrad w_r x) (κ_i x • euclidGrad φ_i x) +
        (τ x * inner ℝ (a x) (euclidGrad w_i x)) * inner ℝ (a x) (euclidGrad φ_i x) +
        inner ℝ (euclidGrad w_i x) (κ_r x • euclidGrad φ_i x) +
        inner ℝ (euclidGrad w_i x) (κ_i x • euclidGrad φ_r x) := by
  rw [asuComplexIntegrand_def]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.add_im, Complex.mul_im,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_sum, Complex.im_sum, inner_smul_right, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  simp_rw [zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add, zero_sub]
  have hgrad :
      ((κ x + κ_r x) * ∑ j : Fin d,
          ((euclidGrad w_r x).ofLp j * (euclidGrad φ_r x).ofLp j -
            -(euclidGrad w_i x).ofLp j * (euclidGrad φ_i x).ofLp j) -
        κ_i x * ∑ j : Fin d,
          ((euclidGrad w_r x).ofLp j * (euclidGrad φ_i x).ofLp j +
            -(euclidGrad w_i x).ofLp j * (euclidGrad φ_r x).ofLp j)) =
      κ x * (∑ j : Fin d, (euclidGrad φ_r x).ofLp j * (euclidGrad w_r x).ofLp j) +
        κ x * (∑ j : Fin d, (euclidGrad φ_i x).ofLp j * (euclidGrad w_i x).ofLp j) +
        κ_r x * (∑ j : Fin d, (euclidGrad φ_r x).ofLp j * (euclidGrad w_r x).ofLp j) -
        κ_i x * (∑ j : Fin d, (euclidGrad φ_i x).ofLp j * (euclidGrad w_r x).ofLp j) +
        κ_r x * (∑ j : Fin d, (euclidGrad φ_i x).ofLp j * (euclidGrad w_i x).ofLp j) +
        κ_i x * (∑ j : Fin d, (euclidGrad φ_r x).ofLp j * (euclidGrad w_i x).ofLp j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hgrad]
  ring

/-- Complex-to-real splitting equivalence for ASU (`asu1` to `asu`). -/
theorem re_integral_asuComplexIntegrand_eq_asuFormMD
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : IntegrableOn (asuComplexIntegrand a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i) Ω)
    (h1 : IntegrableOn (fun x ↦ w_r x * (ωHat_r x * φ_i x)) Ω)
    (h2 : IntegrableOn (fun x ↦ w_r x * (ωHat_i x * φ_r x)) Ω)
    (h3 : IntegrableOn (fun x ↦ w_r x * inner ℝ (a x) (euclidGrad φ_r x)) Ω)
    (h4 : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_r x) (κ x • euclidGrad φ_r x)) Ω)
    (h5 : IntegrableOn (fun x ↦ w_i x * (ωHat_r x * φ_r x)) Ω)
    (h6 : IntegrableOn (fun x ↦ w_i x * (ωHat_i x * φ_i x)) Ω)
    (h7 : IntegrableOn (fun x ↦ w_i x * inner ℝ (a x) (euclidGrad φ_i x)) Ω)
    (h8 : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_i x) (κ x • euclidGrad φ_i x)) Ω)
    (h9 : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) *
        inner ℝ (a x) (euclidGrad φ_r x)) Ω)
    (h10 : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_r x) (κ_r x • euclidGrad φ_r x)) Ω)
    (h11 : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_r x) (κ_i x • euclidGrad φ_i x)) Ω)
    (h12 : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) *
        inner ℝ (a x) (euclidGrad φ_i x)) Ω)
    (h13 : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_i x) (κ_r x • euclidGrad φ_i x)) Ω)
    (h14 : IntegrableOn (fun x ↦ inner ℝ (euclidGrad w_i x) (κ_i x • euclidGrad φ_r x)) Ω) :
    (∫ x in Ω, asuComplexIntegrand a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i x).re =
      asuFormMD Ω a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i φ_r φ_i := by
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hC]
  simp_rw [Complex.reCLM_apply, re_asuComplexIntegrand_eq]
  have s2 := integrableOn_fun_sub (integrableOn_fun_neg h1) h2; have s3 :=
    integrableOn_fun_add s2 h3
  have s4 := integrableOn_fun_add s3 h4; have s5 := integrableOn_fun_add s4 h5
  have s6 := integrableOn_fun_sub s5 h6; have s7 := integrableOn_fun_add s6 h7
  have s8 := integrableOn_fun_add s7 h8; have s9 := integrableOn_fun_add s8 h9
  have s10 := integrableOn_fun_add s9 h10; have s11 := integrableOn_fun_sub s10 h11
  have s12 := integrableOn_fun_add s11 h12; have s13 := integrableOn_fun_add s12 h13
  rw [integral_fun_add s13 h14, integral_fun_add s12 h13, integral_fun_add s11 h12,
    integral_fun_sub s10 h11, integral_fun_add s9 h10, integral_fun_add s8 h9,
    integral_fun_add s7 h8, integral_fun_add s6 h7, integral_fun_sub s5 h6,
    integral_fun_add s4 h5, integral_fun_add s3 h4, integral_fun_add s2 h3,
    integral_fun_sub (integrableOn_fun_neg h1) h2, integral_fun_neg]
  simp only [asuFormMD_def, l2Inner_def, l2VecInner_def]

end StabilizedForms

/-! ### 2. Metric Tensor and Multidimensional Stabilization Parameters -/

section MetricAndTau

/-- Element coordinate mapping metric tensor `G = Jᵀ * J` (`G_def`), where `J = ∂ξ / ∂x`. -/
def metricTensor {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := Jᵀ * J

/-- Definitional unfolding of `metricTensor`. -/
theorem metricTensor_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    metricTensor J = Jᵀ * J := by rfl

/-- Symmetry of `metricTensor J`. -/
theorem metricTensor_isSymm {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    (metricTensor J).IsSymm := by
  rw [metricTensor_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `metricTensor J`. -/
theorem metricTensor_posSemidef {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    (metricTensor J).PosSemidef := by
  simpa only [metricTensor_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self J

/-- Positive definiteness of `metricTensor J` when `IsUnit J.det`. -/
theorem metricTensor_posDef {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ} (hJ : IsUnit J.det) :
    (metricTensor J).PosDef := by
  rw [metricTensor_def]
  have hinj : Function.Injective J.mulVec := by
    intro x y hxy; by_contra hne
    exact hJ.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨x - y, sub_ne_zero.mpr hne, by rw [Matrix.mulVec_sub, hxy, sub_self]⟩)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self J hinj

/-- Matrix Frobenius inner product `A : B = ∑ i, ∑ j, A i j * B i j`. -/
def frobeniusInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j

/-- Definitional unfolding of `frobeniusInner`. -/
theorem frobeniusInner_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := by rfl

/-- Symmetry of `frobeniusInner`. -/
theorem frobeniusInner_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = frobeniusInner B A := by simp only [frobeniusInner_def, mul_comm]

/-- Nonnegativity of `frobeniusInner G G`. -/
theorem frobeniusInner_self_nonneg {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusInner G G :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Trace identity `frobeniusInner A B = (Aᵀ * B).trace`. -/
theorem frobeniusInner_eq_trace_transpose_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = (Aᵀ * B).trace := by
  rw [frobeniusInner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Strict positivity of `frobeniusInner (metricTensor J) (metricTensor J)` for `0 < d` and
`IsUnit J.det`. -/
theorem frobeniusInner_metricTensor_pos {d : ℕ} (hd : 0 < d) {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : IsUnit J.det) : 0 < frobeniusInner (metricTensor J) (metricTensor J) := by
  let i0 : Fin d := ⟨0, hd⟩
  let e0 : Fin d → ℝ := fun i ↦ if i = i0 then 1 else 0
  have he0 : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrFun h i0
  have hdiag : 0 < metricTensor J i0 i0 := by
    simpa [e0, dotProduct, Matrix.mulVec] using (metricTensor_posDef hJ).dotProduct_mulVec_pos he0
  rw [frobeniusInner_def]
  refine lt_of_lt_of_le (sq_pos_of_pos hdiag) ?_
  calc
    metricTensor J i0 i0 ^ 2 = metricTensor J i0 i0 * metricTensor J i0 i0 := sq _
    _ ≤ ∑ j : Fin d, metricTensor J i0 j * metricTensor J i0 j :=
        Finset.single_le_sum (f := fun j ↦ metricTensor J i0 j * metricTensor J i0 j)
          (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i0)
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, metricTensor J i j * metricTensor J i j :=
        Finset.single_le_sum (f := fun i ↦ ∑ j : Fin d, metricTensor J i j * metricTensor J i j)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i0)

/-- Multidimensional inverse squared convective time scale `τ_conv⁻² = aᵀ G a` (`tau_conv-md`). -/
def tauConvInvSqMD {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (G : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  dotProduct a.ofLp (G *ᵥ a.ofLp)

/-- Definitional unfolding of `tauConvInvSqMD`. -/
theorem tauConvInvSqMD_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (G : Matrix (Fin d) (Fin d) ℝ) : tauConvInvSqMD a G = dotProduct a.ofLp (G *ᵥ a.ofLp) := by rfl

/-- Inverse squared diffusive time scale `τ_diff⁻² = 9 κ² (G : G)` (`tau_diff-md`). -/
def tauDiffInvSqMD {d : ℕ} (κ : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  9 * κ ^ 2 * frobeniusInner G G

/-- Definitional unfolding of `tauDiffInvSqMD`. -/
theorem tauDiffInvSqMD_def {d : ℕ} (κ : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) :
    tauDiffInvSqMD κ G = 9 * κ ^ 2 * frobeniusInner G G := by rfl

/-- Multidimensional SUPG parameter `τ = (τ_conv⁻² + τ_diff⁻²)⁻¹/²` (`tau_supg-md`). -/
def tauMD {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (κ : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (Real.sqrt (tauConvInvSqMD a G + tauDiffInvSqMD κ G))⁻¹

/-- Definitional unfolding of `tauMD`. -/
theorem tauMD_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (κ : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) :
    tauMD a κ G = (Real.sqrt (tauConvInvSqMD a G + tauDiffInvSqMD κ G))⁻¹ := by rfl

/-- Equivalence of `tauMD` with `(τ_conv⁻² + τ_diff⁻²) ^ (-(1 / 2 : ℝ))`. -/
theorem tauMD_eq_rpow {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (κ : ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (hnonneg : 0 ≤ tauConvInvSqMD a G + tauDiffInvSqMD κ G) :
    tauMD a κ G = (tauConvInvSqMD a G + tauDiffInvSqMD κ G) ^ (-(1 / 2 : ℝ)) := by
  rw [tauMD_def, Real.rpow_neg hnonneg, ← Real.sqrt_eq_rpow]

/-- Nonnegativity of `tauConvInvSqMD a G` when `G` is positive semidefinite. -/
theorem tauConvInvSqMD_nonneg_of_posSemidef {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosSemidef) : 0 ≤ tauConvInvSqMD a G := by
  simpa [tauConvInvSqMD_def, star_trivial] using hG.dotProduct_mulVec_nonneg a.ofLp

/-- Nonnegativity of `tauDiffInvSqMD κ G`. -/
theorem tauDiffInvSqMD_nonneg {d : ℕ} (κ : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ tauDiffInvSqMD κ G := mul_nonneg (by positivity) (frobeniusInner_self_nonneg G)

/-- Positivity of `tauDiffInvSqMD κ G` when `κ ≠ 0` and `0 < frobeniusInner G G`. -/
theorem tauDiffInvSqMD_pos {d : ℕ} {κ : ℝ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hκ : κ ≠ 0) (hG : 0 < frobeniusInner G G) : 0 < tauDiffInvSqMD κ G :=
  mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hκ)) hG

/-- Positivity of `tauMD a κ G` when `0 < κ`, `0 < frobeniusInner G G`, and `0 ≤ aᵀ G a`. -/
theorem tauMD_pos {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {κ : ℝ}
    {G : Matrix (Fin d) (Fin d) ℝ} (hκ : 0 < κ) (hGG : 0 < frobeniusInner G G)
    (haG : 0 ≤ tauConvInvSqMD a G) : 0 < tauMD a κ G :=
  inv_pos.mpr (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos haG (tauDiffInvSqMD_pos hκ.ne' hGG)))

/-- Positivity of `tauMD a κ (metricTensor J)` when `0 < d`, `0 < κ`, and `IsUnit J.det`. -/
theorem tauMD_pos_of_metricTensor {d : ℕ} (hd : 0 < d) (a : EuclideanSpace ℝ (Fin d))
    {κ : ℝ} {J : Matrix (Fin d) (Fin d) ℝ} (hκ : 0 < κ) (hJ : IsUnit J.det) :
    0 < tauMD a κ (metricTensor J) :=
  tauMD_pos a hκ (frobeniusInner_metricTensor_pos hd hJ)
    (tauConvInvSqMD_nonneg_of_posSemidef a (metricTensor_posSemidef J))

/-- Entry formula for the 1D metric tensor mapping parent `[-1, 1]` to element length `h`. -/
theorem metricTensor_oneD (h : ℝ) :
    metricTensor (Matrix.of (fun (_ _ : Fin 1) ↦ 2 / h)) =
      Matrix.of (fun (_ _ : Fin 1) ↦ 4 / h ^ 2) := by
  ext i j; rw [metricTensor_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]; ring

/-- Exact 1D reduction of `tauConvInvSqMD` to `(2 * a 0 / h) ^ 2`. -/
theorem tauConvInvSqMD_oneD (a : EuclideanSpace ℝ (Fin 1)) (h : ℝ) :
    tauConvInvSqMD a (metricTensor (Matrix.of (fun (_ _ : Fin 1) ↦ 2 / h))) =
      (2 * a.ofLp 0 / h) ^ 2 := by
  rw [metricTensor_oneD, tauConvInvSqMD_def, dotProduct]; simp [Matrix.mulVec, dotProduct]; ring

/-- Exact 1D reduction of `tauDiffInvSqMD` to `(12 * κ / h ^ 2) ^ 2`. -/
theorem tauDiffInvSqMD_oneD (κ h : ℝ) :
    tauDiffInvSqMD κ (metricTensor (Matrix.of (fun (_ _ : Fin 1) ↦ 2 / h))) =
      (12 * κ / h ^ 2) ^ 2 := by
  rw [metricTensor_oneD, tauDiffInvSqMD_def, frobeniusInner_def]; simp; ring

/-- Exact 1D reduction of `tauMD` to `((2 * a 0 / h) ^ 2 + (12 * κ / h ^ 2) ^ 2)⁻¹/²`. -/
theorem tauMD_oneD (a : EuclideanSpace ℝ (Fin 1)) (κ h : ℝ) :
    tauMD a κ (metricTensor (Matrix.of (fun (_ _ : Fin 1) ↦ 2 / h))) =
      (Real.sqrt ((2 * a.ofLp 0 / h) ^ 2 + (12 * κ / h ^ 2) ^ 2))⁻¹ := by
  rw [tauMD_def, tauConvInvSqMD_oneD, tauDiffInvSqMD_oneD]

/-- Multidimensional ASU diffusivity augmentation `κ_ASU = (2 i / 3) (G : G)⁻¹/² ω̂` (`kasu-md`). -/
def kappaASUMD {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ωHat : ℂ) : ℂ :=
  (2 * Complex.I / 3) * ((Real.sqrt (frobeniusInner G G))⁻¹ : ℂ) * ωHat

/-- Definitional unfolding of `kappaASUMD`. -/
theorem kappaASUMD_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ωHat : ℂ) :
    kappaASUMD G ωHat =
      (2 * Complex.I / 3) * ((Real.sqrt (frobeniusInner G G))⁻¹ : ℂ) * ωHat := by rfl

/-- Real part of `kappaASUMD G ωHat`. -/
theorem kappaASUMD_re {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ωHat : ℂ) :
    (kappaASUMD G ωHat).re = -(2 / 3 : ℝ) * (Real.sqrt (frobeniusInner G G))⁻¹ * ωHat.im := by
  rw [kappaASUMD_def]; simp [Complex.mul_re]

/-- Imaginary part of `kappaASUMD G ωHat`. -/
theorem kappaASUMD_im {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (ωHat : ℂ) :
    (kappaASUMD G ωHat).im = (2 / 3 : ℝ) * (Real.sqrt (frobeniusInner G G))⁻¹ * ωHat.re := by
  rw [kappaASUMD_def]; simp [Complex.mul_im]

/-- Equivalence of `kappaASUMD` with `2 i ω̂ τ_diff κ` (`kasu`) when `0 < κ` and `0 < G : G`. -/
theorem kappaASUMD_eq_of_tauDiffInvSqMD {d : ℕ} {κ : ℝ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hκ : 0 < κ) (hGG : 0 < frobeniusInner G G) (ωHat : ℂ) :
    kappaASUMD G ωHat =
      2 * Complex.I * ωHat * ((Real.sqrt (tauDiffInvSqMD κ G))⁻¹ : ℂ) * (κ : ℂ) := by
  have hsqrt : Real.sqrt (tauDiffInvSqMD κ G) = 3 * κ * Real.sqrt (frobeniusInner G G) := by
    rw [tauDiffInvSqMD_def, show 9 * κ ^ 2 * frobeniusInner G G =
        (3 * κ) ^ 2 * frobeniusInner G G by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [kappaASUMD_def, hsqrt]
  have hκ_c : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsq_c : (Real.sqrt (frobeniusInner G G) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hGG).ne'
  push_cast; field_simp [hκ_c, hsq_c]

/-- Empirical diffusive time-scale upper bound `τ_max = (π ω² τ_diff)⁻¹` (`tau_max`). -/
def tauMax (ω τ_diff : ℝ) : ℝ := (Real.pi * ω ^ 2 * τ_diff)⁻¹

/-- Definitional unfolding of `tauMax`. -/
theorem tauMax_def (ω τ_diff : ℝ) : tauMax ω τ_diff = (Real.pi * ω ^ 2 * τ_diff)⁻¹ := by rfl

/-- Positivity of `tauMax` for `ω ≠ 0` and `0 < τ_diff`. -/
theorem tauMax_pos {ω τ_diff : ℝ} (hω : ω ≠ 0) (hτ : 0 < τ_diff) : 0 < tauMax ω τ_diff :=
  inv_pos.mpr (mul_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero hω)) hτ)

/-- Reciprocal identity `(tauMax ω τ_diff)⁻¹ = π ω² τ_diff`. -/
theorem tauMax_inv (ω τ_diff : ℝ) : (tauMax ω τ_diff)⁻¹ = Real.pi * ω ^ 2 * τ_diff := by
  rw [tauMax_def, inv_inv]

/-- Approximate ASU modified frequency `ω̂ = ω exp(i ω τ)` (`omegah`). -/
def omegaHat (ω τ : ℝ) : ℂ := (ω : ℂ) * Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ))

/-- Definitional unfolding of `omegaHat`. -/
theorem omegaHat_def (ω τ : ℝ) :
    omegaHat ω τ = (ω : ℂ) * Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ)) := by rfl

/-- Real part of `omegaHat`. -/
theorem omegaHat_re (ω τ : ℝ) : (omegaHat ω τ).re = ω * Real.cos (ω * τ) := by
  rw [omegaHat_def, mul_comm Complex.I _, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `omegaHat`. -/
theorem omegaHat_im (ω τ : ℝ) : (omegaHat ω τ).im = ω * Real.sin (ω * τ) := by
  rw [omegaHat_def, mul_comm Complex.I _, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]

/-- Angle-limited ASU modified frequency `ω̂ = ω exp(i ω min(τ, τ_max))` (`omegah-lim`). -/
def omegaHatLim (ω τ τ_max : ℝ) : ℂ :=
  (ω : ℂ) * Complex.exp (Complex.I * ((ω * min τ τ_max : ℝ) : ℂ))

/-- Definitional unfolding of `omegaHatLim`. -/
theorem omegaHatLim_def (ω τ τ_max : ℝ) :
    omegaHatLim ω τ τ_max =
      (ω : ℂ) * Complex.exp (Complex.I * ((ω * min τ τ_max : ℝ) : ℂ)) := by rfl

/-- `omegaHatLim` equals `omegaHat` evaluated at `min τ τ_max`. -/
theorem omegaHatLim_eq_omegaHat (ω τ τ_max : ℝ) :
    omegaHatLim ω τ τ_max = omegaHat ω (min τ τ_max) := by rfl

/-- Real part of `omegaHatLim`. -/
theorem omegaHatLim_re (ω τ τ_max : ℝ) :
    (omegaHatLim ω τ τ_max).re = ω * Real.cos (ω * min τ τ_max) := omegaHat_re ω (min τ τ_max)

/-- Imaginary part of `omegaHatLim`. -/
theorem omegaHatLim_im (ω τ τ_max : ℝ) :
    (omegaHatLim ω τ τ_max).im = ω * Real.sin (ω * min τ τ_max) := omegaHat_im ω (min τ τ_max)

end MetricAndTau

end Papers.arxiv_2305_12038

end
