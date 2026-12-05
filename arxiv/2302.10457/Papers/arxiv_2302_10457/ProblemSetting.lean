module
/- Source paper attribution (adapted work):
   Adapted from: Dima Abou El Nasser El Yafi and Victor Péron, "Efficient Asymptotic Models for
   Axisymmetric Eddy Current Problems in Linear Ferromagnetic Materials", arXiv:2302.10457 (v1),
   https://arxiv.org/abs/2302.10457v1. Copyright (c) 2023 Dima Abou El Nasser El Yafi and Victor
   Péron, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2302_10457.Parameters

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Regularized Variational Formulation of the 3D Eddy Current Problem

This module formalizes Section 2.3 of `arXiv:2302.10457v1` (building on
`Papers.arxiv_2302_10457.Parameters` for the material parameters and 3D boundary value problem):
the homogeneous tangential-trace curl space $\mathbf{H}_0(\mathrm{curl}, \Omega)$, the
regularized variational space
$\mathbf{Y} = \{u \in \mathbf{H}_0(\mathrm{curl}, \Omega) \mid \mathrm{div}\,u^+ \in L^2(\Omega_0),
\, \mathrm{div}\,u^- \in L^2(\Omega_-), \, \int_\Sigma u^+ \cdot n_\Sigma\,\mathrm{d}S = 0\}$,
the squared graph norm $\|u\|_{\mathbf{Y}}^2$, the complex sesquilinear vector pairing
$u \cdot \overline{v}$, the regularized eddy-current sesquilinear form $a_R$, the variational
problem, the exact real/imaginary self-pairing identities, kernel characterization and variational
uniqueness inside the ferromagnetic conductor $\Omega_-$, and genuine three-dimensional smooth
partitioned cube witnesses.

## Main declarations

* Variational spaces and graph norm: `MemHCurlZero`,
  `MemVariationalSpaceY`, `memHCurl_neg`,
  `memHCurl_smul`, `memHCurl_add`,
  `memHCurlZero_zero`, `memHCurlZero_neg`,
  `memHCurlZero_smul`, `memHCurlZero_add`,
  `memVariationalSpaceY_zero`, `memVariationalSpaceY_neg`,
  `memVariationalSpaceY_smul`, `memVariationalSpaceY_add`,
  `memVariationalSpaceY_add_of_differentiable`,
  `memVariationalSpaceY_sub`, `normVariationalYSq`,
  `normVariationalYSq_nonneg`, `normVariationalYSq_zero`,
  `normVariationalYSq_smul`,
  `integrableOn_complexVecNormSq_of_memLp`,
  `normVariationalYSq_eq_zero_iff`.
* Sesquilinear dot product and form $a_R$: `sesquilinearDot`,
  `sesquilinearDot_eq_hermitianDot_swap`,
  `sesquilinearDot_conj_symm`, `sesquilinearDot_self`,
  `norm_sesquilinearDot_le`,
  `integrableOn_sesquilinearDot_of_memLp`,
  `sesquilinearFormAR`, `sesquilinearFormAR_smul_left`,
  `sesquilinearFormAR_smul_right`.
* Variational problem, energy identities, uniqueness, and 3D witnesses:
  `SatisfiesVariationalProblemAR`,
  `satisfiesVariationalProblemAR_zero`,
  `re_sesquilinearFormAR_self`, `im_sesquilinearFormAR_self`,
  `re_sesquilinearFormAR_self_nonneg`,
  `im_sesquilinearFormAR_self_nonpos`,
  `sesquilinearFormAR_self_eq_zero_imp`,
  `variationalProblemAR_sub_kernel`,
  `exists_memVariationalSpaceY_bubble`,
  `exists_satisfiesVariationalProblemAR_not_ae_zero`,
  `exists_not_satisfiesVariationalProblemAR`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.10457v1`), Section 2.3,
Eqs. (4)--(6) (`\label{VF A}`, `main.tex:136--162`):
* $\mathbf{H}_0(\mathrm{curl}, \Omega)$ and $\mathbf{Y}$ (Eqs. (4)--(5) and graph norm):
  `MemHCurlZero`, `MemVariationalSpaceY`, `normVariationalYSq`, `normVariationalYSq_eq_zero_iff`.
* Sesquilinear form $a_R$ and variational problem (Eq. (6)):
  `sesquilinearDot`, `sesquilinearFormAR`, `SatisfiesVariationalProblemAR`,
  `re_sesquilinearFormAR_self`, `im_sesquilinearFormAR_self`,
  `sesquilinearFormAR_self_eq_zero_imp`, `variationalProblemAR_sub_kernel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10457

open Electromagnetism

open Filter Matrix MeasureTheory
open scoped Matrix

/-! ### Variational Space $\mathbf{Y}$, Sesquilinear Form $a_R$, and Uniqueness -/

section VariationalFormulation

private lemma partialDerivC_smul_complex_all (c : ℂ) (f : Vec3R → ℂ) (x : Vec3R) (i : Fin 3) :
    partialDerivC i (fun y ↦ c * f y) x = c * partialDerivC i f x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact partialDerivC_smul_complex c hf i
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := by
        intro hdiff
        apply hf
        let L : ℂ →L[ℝ] ℂ := (c⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
        have hcomp : DifferentiableAt ℝ (fun y ↦ L (c * f y)) x := L.differentiableAt.comp x hdiff
        have heq : (fun y ↦ L (c * f y)) = f := by
          ext y; simp [L, inv_mul_cancel_left₀ hc]
        rwa [heq] at hcomp
      rw [partialDerivC_def, partialDerivC_def, fderiv_zero_of_not_differentiableAt hf,
        fderiv_zero_of_not_differentiableAt hcf]
      simp

private lemma curl3DC_smul_all (c : ℂ) (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC (c • u) x = c • curl3DC u x := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, curl3DC_apply_zero, Pi.smul_apply, smul_eq_mul,
      partialDerivC_smul_complex_all]; ring
  · simp only [Fin.mk_one, curl3DC_apply_one, Pi.smul_apply, smul_eq_mul,
      partialDerivC_smul_complex_all]; ring
  · simp only [Fin.reduceFinMk, curl3DC_apply_two, Pi.smul_apply, smul_eq_mul,
      partialDerivC_smul_complex_all]; ring

private lemma div3DC_neg_all (u : Vec3R → Vec3C) (x : Vec3R) :
    div3DC (-u) x = -div3DC u x := by
  simp [div3DC_def, partialDerivC_neg, Finset.sum_neg_distrib]

private lemma div3DC_smul_all (c : ℂ) (u : Vec3R → Vec3C) (x : Vec3R) :
    div3DC (c • u) x = c * div3DC u x := by
  simp only [div3DC_def, Pi.smul_apply, smul_eq_mul, partialDerivC_smul_complex_all,
    Finset.mul_sum]

/-- Homogeneous tangential-trace curl space
$\mathbf{H}_0(\mathrm{curl}, \Omega) = \{u \in \mathbf{H}(\mathrm{curl}, \Omega) \mid
u \times n_\Gamma = 0 \text{ on } \Gamma\}$. -/
def MemHCurlZero (Ω G : Set Vec3R) (nG : Vec3R → Vec3R) (u : Vec3R → Vec3C) : Prop :=
  MemHCurl Ω u ∧ ∀ x ∈ G, u x ⨯₃ realToComplexVec (nG x) = 0

lemma memHCurlZero_def (Ω G : Set Vec3R) (nG : Vec3R → Vec3R) (u : Vec3R → Vec3C) :
    MemHCurlZero Ω G nG u ↔
      MemHCurl Ω u ∧ ∀ x ∈ G, u x ⨯₃ realToComplexVec (nG x) = 0 := Iff.rfl

@[simp, grind =]
lemma memHCurlZero_iff {Ω G : Set Vec3R} {nG : Vec3R → Vec3R} {u : Vec3R → Vec3C} :
    MemHCurlZero Ω G nG u ↔
      MemHCurl Ω u ∧ ∀ x ∈ G, u x ⨯₃ realToComplexVec (nG x) = 0 := Iff.rfl

/-- The zero vector field belongs to $\mathbf{H}_0(\mathrm{curl}, \Omega)$. -/
theorem memHCurlZero_zero (Ω G : Set Vec3R) (nG : Vec3R → Vec3R) :
    MemHCurlZero Ω G nG 0 := ⟨memHCurl_zero Ω, fun _ _ ↦ by simp⟩

/-- Closure of `MemHCurl` under negation. -/
theorem memHCurl_neg {Ω : Set Vec3R} {u : Vec3R → Vec3C} (hu : MemHCurl Ω u) :
    MemHCurl Ω (-u) := by
  rw [memHCurl_iff] at hu ⊢
  refine ⟨hu.1.neg, ?_⟩
  rw [show curl3DC (-u) = -curl3DC u from funext (curl3DC_neg u)]
  exact hu.2.neg

/-- Closure of `MemHCurl` under complex scalar multiplication. -/
theorem memHCurl_smul {Ω : Set Vec3R} (c : ℂ) {u : Vec3R → Vec3C} (hu : MemHCurl Ω u) :
    MemHCurl Ω (c • u) := by
  rw [memHCurl_iff] at hu ⊢
  refine ⟨hu.1.const_smul c, ?_⟩
  rw [show curl3DC (c • u) = c • curl3DC u from funext (curl3DC_smul_all c u)]
  exact hu.2.const_smul c

/-- Closure of `MemHCurl` under addition for a.e.-differentiable vector fields on $\Omega$. -/
theorem memHCurl_add {Ω : Set Vec3R} {u v : Vec3R → Vec3C}
    (hu : MemHCurl Ω u) (hv : MemHCurl Ω v)
    (hu_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ u x)
    (hv_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ v x) :
    MemHCurl Ω (u + v) := by
  rw [memHCurl_iff] at hu hv ⊢
  refine ⟨hu.1.add hv.1, (hu.2.add hv.2).ae_eq ?_⟩
  filter_upwards [hu_diff, hv_diff] with x hux hvx
  exact (curl3DC_add hux hvx).symm

/-- Closure of `MemHCurlZero` under negation. -/
theorem memHCurlZero_neg {Ω G : Set Vec3R} {nG : Vec3R → Vec3R} {u : Vec3R → Vec3C}
    (hu : MemHCurlZero Ω G nG u) : MemHCurlZero Ω G nG (-u) :=
  ⟨memHCurl_neg hu.1, fun x hx ↦ by simp [hu.2 x hx]⟩

/-- Closure of `MemHCurlZero` under complex scalar multiplication. -/
theorem memHCurlZero_smul {Ω G : Set Vec3R} {nG : Vec3R → Vec3R} (c : ℂ) {u : Vec3R → Vec3C}
    (hu : MemHCurlZero Ω G nG u) : MemHCurlZero Ω G nG (c • u) :=
  ⟨memHCurl_smul c hu.1, fun x hx ↦ by simp [hu.2 x hx]⟩

/-- Closure of `MemHCurlZero` under addition for a.e.-differentiable vector fields on $\Omega$. -/
theorem memHCurlZero_add {Ω G : Set Vec3R} {nG : Vec3R → Vec3R} {u v : Vec3R → Vec3C}
    (hu : MemHCurlZero Ω G nG u) (hv : MemHCurlZero Ω G nG v)
    (hu_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ u x)
    (hv_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ v x) :
    MemHCurlZero Ω G nG (u + v) :=
  ⟨memHCurl_add hu.1 hv.1 hu_diff hv_diff, fun x hx ↦ by simp [hu.2 x hx, hv.2 x hx]⟩

/-- Regularized variational space
$\mathbf{Y} = \{u \in \mathbf{H}_0(\mathrm{curl}, \Omega) \mid \mathrm{div}\,u^+ \in L^2(\Omega_0),
\, \mathrm{div}\,u^- \in L^2(\Omega_-), \, \int_\Sigma u^+ \cdot n_\Sigma\,\mathrm{d}S = 0\}$. -/
def MemVariationalSpaceY (Ω Ω₀ Ωm G : Set Vec3R) (μS : Measure Vec3R) (nG nS : Vec3R → Vec3R)
    (u : Vec3R → Vec3C) : Prop :=
  MemHCurlZero Ω G nG u ∧
  MemLp (div3DC u) 2 (volume.restrict Ω₀) ∧
  MemLp (div3DC u) 2 (volume.restrict Ωm) ∧
  Integrable (fun x ↦ u x ⬝ᵥ realToComplexVec (nS x)) μS ∧
  ∫ x, u x ⬝ᵥ realToComplexVec (nS x) ∂μS = 0

lemma memVariationalSpaceY_def (Ω Ω₀ Ωm G : Set Vec3R) (μS : Measure Vec3R)
    (nG nS : Vec3R → Vec3R) (u : Vec3R → Vec3C) :
    MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS u ↔
      MemHCurlZero Ω G nG u ∧
      MemLp (div3DC u) 2 (volume.restrict Ω₀) ∧
      MemLp (div3DC u) 2 (volume.restrict Ωm) ∧
      Integrable (fun x ↦ u x ⬝ᵥ realToComplexVec (nS x)) μS ∧
      ∫ x, u x ⬝ᵥ realToComplexVec (nS x) ∂μS = 0 := Iff.rfl

@[simp, grind =]
lemma memVariationalSpaceY_iff {Ω Ω₀ Ωm G : Set Vec3R} {μS : Measure Vec3R}
    {nG nS : Vec3R → Vec3R} {u : Vec3R → Vec3C} :
    MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS u ↔
      MemHCurlZero Ω G nG u ∧
      MemLp (div3DC u) 2 (volume.restrict Ω₀) ∧
      MemLp (div3DC u) 2 (volume.restrict Ωm) ∧
      Integrable (fun x ↦ u x ⬝ᵥ realToComplexVec (nS x)) μS ∧
      ∫ x, u x ⬝ᵥ realToComplexVec (nS x) ∂μS = 0 := Iff.rfl

/-- The zero vector field belongs to the variational space $\mathbf{Y}$. -/
theorem memVariationalSpaceY_zero (Ω Ω₀ Ωm G : Set Vec3R) (μS : Measure Vec3R)
    (nG nS : Vec3R → Vec3R) : MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS 0 := by
  refine ⟨memHCurlZero_zero Ω G nG, ?_, ?_, by simp, by simp⟩
  · rw [show div3DC 0 = 0 from funext div3DC_zero]; exact MemLp.zero
  · rw [show div3DC 0 = 0 from funext div3DC_zero]; exact MemLp.zero

/-- Closure of `MemVariationalSpaceY` under negation. -/
theorem memVariationalSpaceY_neg {Ω Ω₀ Ωm G : Set Vec3R} {μS : Measure Vec3R}
    {nG nS : Vec3R → Vec3R} {u : Vec3R → Vec3C}
    (hu : MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS u) :
    MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS (-u) := by
  rcases hu with ⟨hcurl, hdiv₀, hdivm, hint, hzero⟩
  have hdiv_neg : div3DC (-u) = -div3DC u := funext (div3DC_neg_all u)
  refine ⟨memHCurlZero_neg hcurl, ?_, ?_, ?_, ?_⟩
  · rw [hdiv_neg]; exact hdiv₀.neg
  · rw [hdiv_neg]; exact hdivm.neg
  · simpa using hint.neg
  · simp [integral_neg, hzero]

/-- Closure of `MemVariationalSpaceY` under complex scalar multiplication. -/
theorem memVariationalSpaceY_smul {Ω Ω₀ Ωm G : Set Vec3R} {μS : Measure Vec3R}
    {nG nS : Vec3R → Vec3R} (c : ℂ) {u : Vec3R → Vec3C}
    (hu : MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS u) :
    MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS (c • u) := by
  rcases hu with ⟨hcurl, hdiv₀, hdivm, hint, hzero⟩
  have hdiv_smul : div3DC (c • u) = c • div3DC u := funext (div3DC_smul_all c u)
  refine ⟨memHCurlZero_smul c hcurl, ?_, ?_, ?_, ?_⟩
  · rw [hdiv_smul]; exact hdiv₀.const_smul c
  · rw [hdiv_smul]; exact hdivm.const_smul c
  · simpa [smul_dotProduct] using hint.const_mul c
  · simp [smul_dotProduct, integral_const_mul, hzero]

/-- Closure of `MemVariationalSpaceY` under addition for vector fields that are a.e. differentiable
on $\Omega$, $\Omega_0$, and $\Omega_-$. -/
theorem memVariationalSpaceY_add {Ω Ω₀ Ωm G : Set Vec3R} {μS : Measure Vec3R}
    {nG nS : Vec3R → Vec3R} {u v : Vec3R → Vec3C}
    (hu : MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS u)
    (hv : MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS v)
    (hu_Ω : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ u x)
    (hv_Ω : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ v x)
    (hu_Ω₀ : ∀ᵐ x ∂volume.restrict Ω₀, DifferentiableAt ℝ u x)
    (hv_Ω₀ : ∀ᵐ x ∂volume.restrict Ω₀, DifferentiableAt ℝ v x)
    (hu_Ωm : ∀ᵐ x ∂volume.restrict Ωm, DifferentiableAt ℝ u x)
    (hv_Ωm : ∀ᵐ x ∂volume.restrict Ωm, DifferentiableAt ℝ v x) :
    MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS (u + v) := by
  rcases hu with ⟨hcurl_u, hdiv₀_u, hdivm_u, hint_u, hzero_u⟩
  rcases hv with ⟨hcurl_v, hdiv₀_v, hdivm_v, hint_v, hzero_v⟩
  refine ⟨memHCurlZero_add hcurl_u hcurl_v hu_Ω hv_Ω,
    (hdiv₀_u.add hdiv₀_v).ae_eq ?_, (hdivm_u.add hdivm_v).ae_eq ?_, ?_, ?_⟩
  · filter_upwards [hu_Ω₀, hv_Ω₀] with x hux hvx
    exact (div3DC_add hux hvx).symm
  · filter_upwards [hu_Ωm, hv_Ωm] with x hux hvx
    exact (div3DC_add hux hvx).symm
  · simpa [add_dotProduct] using hint_u.fun_add hint_v
  · simp only [Pi.add_apply, add_dotProduct]
    rw [integral_add hint_u hint_v, hzero_u, hzero_v, add_zero]

/-- Closure of `MemVariationalSpaceY` under addition for globally differentiable vector fields. -/
theorem memVariationalSpaceY_add_of_differentiable {Ω Ω₀ Ωm G : Set Vec3R} {μS : Measure Vec3R}
    {nG nS : Vec3R → Vec3R} {u v : Vec3R → Vec3C}
    (hu : MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS u)
    (hv : MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS v)
    (hu_diff : Differentiable ℝ u) (hv_diff : Differentiable ℝ v) :
    MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS (u + v) :=
  memVariationalSpaceY_add hu hv
    (Eventually.of_forall hu_diff) (Eventually.of_forall hv_diff)
    (Eventually.of_forall hu_diff) (Eventually.of_forall hv_diff)
    (Eventually.of_forall hu_diff) (Eventually.of_forall hv_diff)

/-- Closure of `MemVariationalSpaceY` under subtraction for vector fields that are a.e.
differentiable on $\Omega$, $\Omega_0$, and $\Omega_-$. -/
theorem memVariationalSpaceY_sub {Ω Ω₀ Ωm G : Set Vec3R} {μS : Measure Vec3R}
    {nG nS : Vec3R → Vec3R} {u v : Vec3R → Vec3C}
    (hu : MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS u)
    (hv : MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS v)
    (hu_Ω : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ u x)
    (hv_Ω : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ v x)
    (hu_Ω₀ : ∀ᵐ x ∂volume.restrict Ω₀, DifferentiableAt ℝ u x)
    (hv_Ω₀ : ∀ᵐ x ∂volume.restrict Ω₀, DifferentiableAt ℝ v x)
    (hu_Ωm : ∀ᵐ x ∂volume.restrict Ωm, DifferentiableAt ℝ u x)
    (hv_Ωm : ∀ᵐ x ∂volume.restrict Ωm, DifferentiableAt ℝ v x) :
    MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS (u - v) := by
  rw [sub_eq_add_neg]
  exact memVariationalSpaceY_add hu (memVariationalSpaceY_neg hv)
    hu_Ω (hv_Ω.mono fun _ h ↦ h.neg)
    hu_Ω₀ (hv_Ω₀.mono fun _ h ↦ h.neg)
    hu_Ωm (hv_Ωm.mono fun _ h ↦ h.neg)

/-- Squared Hilbert graph norm on $\mathbf{Y}$:
$\|u\|_{\mathbf{Y}}^2 = \|u\|_{0,\Omega}^2 + \|\mathrm{curl}\,u\|_{0,\Omega}^2 +
\|\mathrm{div}\,u^+\|_{0,\Omega_0}^2 + \|\mathrm{div}\,u^-\|_{0,\Omega_-}^2$. -/
noncomputable def normVariationalYSq (Ω Ω₀ Ωm : Set Vec3R) (u : Vec3R → Vec3C) : ℝ :=
  (∫ x in Ω, complexVecNormSq (u x)) +
    (∫ x in Ω, complexVecNormSq (curl3DC u x)) +
    (∫ x in Ω₀, ‖div3DC u x‖ ^ 2) +
    (∫ x in Ωm, ‖div3DC u x‖ ^ 2)

lemma normVariationalYSq_def (Ω Ω₀ Ωm : Set Vec3R) (u : Vec3R → Vec3C) :
    normVariationalYSq Ω Ω₀ Ωm u =
      (∫ x in Ω, complexVecNormSq (u x)) +
        (∫ x in Ω, complexVecNormSq (curl3DC u x)) +
        (∫ x in Ω₀, ‖div3DC u x‖ ^ 2) +
        (∫ x in Ωm, ‖div3DC u x‖ ^ 2) := rfl

/-- Non-negativity $\|u\|_{\mathbf{Y}}^2 \ge 0$. -/
theorem normVariationalYSq_nonneg (Ω Ω₀ Ωm : Set Vec3R) (u : Vec3R → Vec3C) :
    0 ≤ normVariationalYSq Ω Ω₀ Ωm u := by
  rw [normVariationalYSq_def]
  have h1 : 0 ≤ ∫ x in Ω, complexVecNormSq (u x) :=
    integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
  have h2 : 0 ≤ ∫ x in Ω, complexVecNormSq (curl3DC u x) :=
    integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
  have h3 : 0 ≤ ∫ x in Ω₀, ‖div3DC u x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∫ x in Ωm, ‖div3DC u x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- The zero field has $\|0\|_{\mathbf{Y}}^2 = 0$. -/
@[simp]
theorem normVariationalYSq_zero (Ω Ω₀ Ωm : Set Vec3R) :
    normVariationalYSq Ω Ω₀ Ωm 0 = 0 := by simp [normVariationalYSq_def]

/-- Quadratic homogeneity $\|c u\|_{\mathbf{Y}}^2 = |c|^2 \|u\|_{\mathbf{Y}}^2$. -/
theorem normVariationalYSq_smul (Ω Ω₀ Ωm : Set Vec3R) (c : ℂ) (u : Vec3R → Vec3C) :
    normVariationalYSq Ω Ω₀ Ωm (c • u) = ‖c‖ ^ 2 * normVariationalYSq Ω Ω₀ Ωm u := by
  rw [normVariationalYSq_def, normVariationalYSq_def]
  have hcurl : curl3DC (c • u) = c • curl3DC u := funext (curl3DC_smul_all c u)
  have hdiv : div3DC (c • u) = c • div3DC u := funext (div3DC_smul_all c u)
  simp only [hcurl, hdiv, Pi.smul_apply, smul_eq_mul, complexVecNormSq_smul, norm_mul, mul_pow,
    integral_const_mul]
  ring

/-- Every $L^2$ complex vector field on $S$ has integrable squared Euclidean norm on $S$. -/
theorem integrableOn_complexVecNormSq_of_memLp {S : Set Vec3R} {u : Vec3R → Vec3C}
    (hu : MemLp u 2 (volume.restrict S)) :
    IntegrableOn (fun x ↦ complexVecNormSq (u x)) S volume := by
  have hfun : (fun x ↦ complexVecNormSq (u x)) = fun x ↦ ∑ i : Fin 3, ‖u x i‖ ^ 2 :=
    funext fun x ↦ complexVecNormSq_def (u x)
  rw [IntegrableOn, hfun]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hi : MemLp (fun x ↦ u x i) (2 : ℕ) (volume.restrict S) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) i).comp_memLp' hu
  exact hi.integrable_norm_pow (by decide)

/-- Under `IntegrableOn` of the four $L^2$-norm integrands, `normVariationalYSq` vanishes if and
only if $u = 0$ a.e. on $\Omega$, $\mathrm{curl}\,u = 0$ a.e. on $\Omega$,
$\mathrm{div}\,u = 0$ a.e. on $\Omega_0$, and $\mathrm{div}\,u = 0$ a.e. on $\Omega_-$. -/
theorem normVariationalYSq_eq_zero_iff {Ω Ω₀ Ωm : Set Vec3R} {u : Vec3R → Vec3C}
    (hu : IntegrableOn (fun x ↦ complexVecNormSq (u x)) Ω volume)
    (hcurl : IntegrableOn (fun x ↦ complexVecNormSq (curl3DC u x)) Ω volume)
    (hdiv₀ : IntegrableOn (fun x ↦ ‖div3DC u x‖ ^ 2) Ω₀ volume)
    (hdivm : IntegrableOn (fun x ↦ ‖div3DC u x‖ ^ 2) Ωm volume) :
    normVariationalYSq Ω Ω₀ Ωm u = 0 ↔
      (u =ᵐ[volume.restrict Ω] 0) ∧
      (curl3DC u =ᵐ[volume.restrict Ω] 0) ∧
      (div3DC u =ᵐ[volume.restrict Ω₀] 0) ∧
      (div3DC u =ᵐ[volume.restrict Ωm] 0) := by
  rw [normVariationalYSq_def]
  have h1_nn : 0 ≤ ∫ x in Ω, complexVecNormSq (u x) :=
    integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
  have h2_nn : 0 ≤ ∫ x in Ω, complexVecNormSq (curl3DC u x) :=
    integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
  have h3_nn : 0 ≤ ∫ x in Ω₀, ‖div3DC u x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h4_nn : 0 ≤ ∫ x in Ωm, ‖div3DC u x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h1_iff : (∫ x in Ω, complexVecNormSq (u x)) = 0 ↔ u =ᵐ[volume.restrict Ω] 0 := by
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ complexVecNormSq_nonneg _) hu]
    exact eventually_congr (Eventually.of_forall fun x ↦ complexVecNormSq_eq_zero_iff (u x))
  have h2_iff : (∫ x in Ω, complexVecNormSq (curl3DC u x)) = 0 ↔
      curl3DC u =ᵐ[volume.restrict Ω] 0 := by
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ complexVecNormSq_nonneg _) hcurl]
    exact eventually_congr
      (Eventually.of_forall fun x ↦ complexVecNormSq_eq_zero_iff (curl3DC u x))
  have h3_iff : (∫ x in Ω₀, ‖div3DC u x‖ ^ 2) = 0 ↔ div3DC u =ᵐ[volume.restrict Ω₀] 0 := by
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiv₀]
    exact eventually_congr (Eventually.of_forall fun x ↦ by simp)
  have h4_iff : (∫ x in Ωm, ‖div3DC u x‖ ^ 2) = 0 ↔ div3DC u =ᵐ[volume.restrict Ωm] 0 := by
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdivm]
    exact eventually_congr (Eventually.of_forall fun x ↦ by simp)
  constructor
  · intro hsum
    exact ⟨h1_iff.mp (by linarith), h2_iff.mp (by linarith),
      h3_iff.mp (by linarith), h4_iff.mp (by linarith)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [h1_iff.mpr h1, h2_iff.mpr h2, h3_iff.mpr h3, h4_iff.mpr h4]; ring

/-- Sesquilinear vector dot product $u \cdot \overline{v} = \sum_{i=0}^2 u_i \overline{v_i}$ on
$\mathbb{C}^3$, linear in the first argument and conjugate-linear in the second. -/
def sesquilinearDot (u v : Vec3C) : ℂ := ∑ i : Fin 3, u i * star (v i)
lemma sesquilinearDot_def (u v : Vec3C) :
    sesquilinearDot u v = ∑ i : Fin 3, u i * star (v i) := rfl
@[grind =]
lemma sesquilinearDot_apply (u v : Vec3C) :
    sesquilinearDot u v = ∑ i : Fin 3, u i * star (v i) := rfl

/-- Relation between `sesquilinearDot` (first-argument linear) and `hermitianDot`
(second-argument linear): $u \cdot \overline{v} = \langle v, u \rangle$. -/
theorem sesquilinearDot_eq_hermitianDot_swap (u v : Vec3C) :
    sesquilinearDot u v = hermitianDot v u := by
  rw [sesquilinearDot_def, hermitianDot_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

@[simp] lemma sesquilinearDot_zero_left (v : Vec3C) : sesquilinearDot 0 v = 0 := by
  simp [sesquilinearDot_def]
@[simp] lemma sesquilinearDot_zero_right (u : Vec3C) : sesquilinearDot u 0 = 0 := by
  simp [sesquilinearDot_def]
lemma sesquilinearDot_add_left (u₁ u₂ v : Vec3C) :
    sesquilinearDot (u₁ + u₂) v = sesquilinearDot u₁ v + sesquilinearDot u₂ v := by
  rw [sesquilinearDot_eq_hermitianDot_swap, sesquilinearDot_eq_hermitianDot_swap,
    sesquilinearDot_eq_hermitianDot_swap, hermitianDot_add_right]
lemma sesquilinearDot_add_right (u v₁ v₂ : Vec3C) :
    sesquilinearDot u (v₁ + v₂) = sesquilinearDot u v₁ + sesquilinearDot u v₂ := by
  rw [sesquilinearDot_eq_hermitianDot_swap, sesquilinearDot_eq_hermitianDot_swap,
    sesquilinearDot_eq_hermitianDot_swap, hermitianDot_add_left]
lemma sesquilinearDot_neg_left (u v : Vec3C) :
    sesquilinearDot (-u) v = -sesquilinearDot u v := by
  simp [sesquilinearDot_def, Finset.sum_neg_distrib]
lemma sesquilinearDot_neg_right (u v : Vec3C) :
    sesquilinearDot u (-v) = -sesquilinearDot u v := by
  simp [sesquilinearDot_def, Finset.sum_neg_distrib]
lemma sesquilinearDot_sub_left (u₁ u₂ v : Vec3C) :
    sesquilinearDot (u₁ - u₂) v = sesquilinearDot u₁ v - sesquilinearDot u₂ v := by
  rw [sub_eq_add_neg, sesquilinearDot_add_left, sesquilinearDot_neg_left, sub_eq_add_neg]
lemma sesquilinearDot_sub_right (u v₁ v₂ : Vec3C) :
    sesquilinearDot u (v₁ - v₂) = sesquilinearDot u v₁ - sesquilinearDot u v₂ := by
  rw [sub_eq_add_neg, sesquilinearDot_add_right, sesquilinearDot_neg_right, sub_eq_add_neg]
lemma sesquilinearDot_smul_left (c : ℂ) (u v : Vec3C) :
    sesquilinearDot (c • u) v = c * sesquilinearDot u v := by
  rw [sesquilinearDot_eq_hermitianDot_swap, sesquilinearDot_eq_hermitianDot_swap,
    hermitianDot_smul_right]
lemma sesquilinearDot_smul_right (c : ℂ) (u v : Vec3C) :
    sesquilinearDot u (c • v) = star c * sesquilinearDot u v := by
  rw [sesquilinearDot_eq_hermitianDot_swap, sesquilinearDot_eq_hermitianDot_swap,
    hermitianDot_smul_left]

/-- Conjugate symmetry $\overline{u \cdot \overline{v}} = v \cdot \overline{u}$. -/
theorem sesquilinearDot_conj_symm (u v : Vec3C) :
    star (sesquilinearDot u v) = sesquilinearDot v u := by
  rw [sesquilinearDot_eq_hermitianDot_swap, sesquilinearDot_eq_hermitianDot_swap,
    hermitianDot_conj_symm]

/-- Diagonal evaluation $u \cdot \overline{u} = \|u\|_2^2$ as a nonnegative real coerced to
$\mathbb{C}$. -/
theorem sesquilinearDot_self (u : Vec3C) :
    sesquilinearDot u u = (complexVecNormSq u : ℂ) := by
  rw [sesquilinearDot_eq_hermitianDot_swap, hermitianDot_self]

/-- Cauchy--Schwarz inequality $|u \cdot \overline{v}| \le \|u\|_2 \|v\|_2$ on $\mathbb{C}^3$. -/
theorem norm_sesquilinearDot_le (u v : Vec3C) :
    ‖sesquilinearDot u v‖ ≤ Real.sqrt (complexVecNormSq u) * Real.sqrt (complexVecNormSq v) := by
  rw [sesquilinearDot_eq_hermitianDot_swap, mul_comm]; exact norm_hermitianDot_le v u

/-- Any two $L^2$ complex vector fields on $S$ have an integrable pointwise sesquilinear pairing
$x \mapsto u(x) \cdot \overline{v(x)}$ on $S$. -/
theorem integrableOn_sesquilinearDot_of_memLp {S : Set Vec3R} {u v : Vec3R → Vec3C}
    (hu : MemLp u 2 (volume.restrict S)) (hv : MemLp v 2 (volume.restrict S)) :
    IntegrableOn (fun x ↦ sesquilinearDot (u x) (v x)) S volume := by
  rw [IntegrableOn]
  have hfun : (fun x ↦ sesquilinearDot (u x) (v x)) = fun x ↦ ∑ i : Fin 3, u x i * star (v x i) :=
    funext fun x ↦ sesquilinearDot_def (u x) (v x)
  rw [hfun]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hui : MemLp (fun x ↦ u x i) 2 (volume.restrict S) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) i).comp_memLp' hu
  have hvi : MemLp (fun x ↦ v x i) 2 (volume.restrict S) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) i).comp_memLp' hv
  have hv_conj : MemLp (fun x ↦ star (v x i)) 2 (volume.restrict S) :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hvi
  exact hui.integrable_mul hv_conj

/-- Regularized eddy-current sesquilinear form $a_R(u, v)$ on $\Omega_0$ and $\Omega_-$:
$$a_R(u, v) = \nu^2 \int_{\Omega_-} \mathrm{curl}\,u \cdot \overline{\mathrm{curl}\,v}\,\mathrm{d}x
  + \int_{\Omega_0} \mathrm{curl}\,u \cdot \overline{\mathrm{curl}\,v}\,\mathrm{d}x
  + \int_{\Omega_0} \mathrm{div}\,u \, \overline{\mathrm{div}\,v}\,\mathrm{d}x
  + \int_{\Omega_-} \mathrm{div}\,u \, \overline{\mathrm{div}\,v}\,\mathrm{d}x
  - i \omega \sigma \mu_0 \int_{\Omega_-} u \cdot \overline{v}\,\mathrm{d}x.$$ -/
noncomputable def sesquilinearFormAR (Ω₀ Ωm : Set Vec3R) (ν ω σ μ₀ : ℝ)
    (u v : Vec3R → Vec3C) : ℂ :=
  (ν : ℂ) ^ 2 * (∫ x in Ωm, sesquilinearDot (curl3DC u x) (curl3DC v x)) +
    (∫ x in Ω₀, sesquilinearDot (curl3DC u x) (curl3DC v x)) +
    (∫ x in Ω₀, div3DC u x * star (div3DC v x)) +
    (∫ x in Ωm, div3DC u x * star (div3DC v x)) -
    Complex.I * ((ω * σ * μ₀ : ℝ) : ℂ) * (∫ x in Ωm, sesquilinearDot (u x) (v x))

lemma sesquilinearFormAR_def (Ω₀ Ωm : Set Vec3R) (ν ω σ μ₀ : ℝ) (u v : Vec3R → Vec3C) :
    sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u v =
      (ν : ℂ) ^ 2 * (∫ x in Ωm, sesquilinearDot (curl3DC u x) (curl3DC v x)) +
        (∫ x in Ω₀, sesquilinearDot (curl3DC u x) (curl3DC v x)) +
        (∫ x in Ω₀, div3DC u x * star (div3DC v x)) +
        (∫ x in Ωm, div3DC u x * star (div3DC v x)) -
        Complex.I * ((ω * σ * μ₀ : ℝ) : ℂ) * (∫ x in Ωm, sesquilinearDot (u x) (v x)) := rfl

@[grind =]
lemma sesquilinearFormAR_apply (Ω₀ Ωm : Set Vec3R) (ν ω σ μ₀ : ℝ) (u v : Vec3R → Vec3C) :
    sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u v =
      (ν : ℂ) ^ 2 * (∫ x in Ωm, sesquilinearDot (curl3DC u x) (curl3DC v x)) +
        (∫ x in Ω₀, sesquilinearDot (curl3DC u x) (curl3DC v x)) +
        (∫ x in Ω₀, div3DC u x * star (div3DC v x)) +
        (∫ x in Ωm, div3DC u x * star (div3DC v x)) -
        Complex.I * ((ω * σ * μ₀ : ℝ) : ℂ) * (∫ x in Ωm, sesquilinearDot (u x) (v x)) := rfl

@[simp]
lemma sesquilinearFormAR_zero_left (Ω₀ Ωm : Set Vec3R) (ν ω σ μ₀ : ℝ) (v : Vec3R → Vec3C) :
    sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ 0 v = 0 := by simp [sesquilinearFormAR_def]

@[simp]
lemma sesquilinearFormAR_zero_right (Ω₀ Ωm : Set Vec3R) (ν ω σ μ₀ : ℝ) (u : Vec3R → Vec3C) :
    sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u 0 = 0 := by simp [sesquilinearFormAR_def]

/-- First-argument complex linearity of `sesquilinearFormAR`: $a_R(c u, v) = c\, a_R(u, v)$. -/
theorem sesquilinearFormAR_smul_left (Ω₀ Ωm : Set Vec3R) (ν ω σ μ₀ : ℝ) (c : ℂ)
    (u v : Vec3R → Vec3C) :
    sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ (c • u) v =
      c * sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u v := by
  rw [sesquilinearFormAR_def, sesquilinearFormAR_def]
  have hcurl : curl3DC (c • u) = c • curl3DC u := funext (curl3DC_smul_all c u)
  have hdiv : div3DC (c • u) = c • div3DC u := funext (div3DC_smul_all c u)
  simp only [hcurl, hdiv, Pi.smul_apply, smul_eq_mul, sesquilinearDot_smul_left, mul_assoc,
    integral_const_mul]
  ring

/-- Second-argument conjugate-linearity of `sesquilinearFormAR`:
$a_R(u, c v) = \overline{c}\, a_R(u, v)$. -/
theorem sesquilinearFormAR_smul_right (Ω₀ Ωm : Set Vec3R) (ν ω σ μ₀ : ℝ) (c : ℂ)
    (u v : Vec3R → Vec3C) :
    sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u (c • v) =
      star c * sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u v := by
  rw [sesquilinearFormAR_def, sesquilinearFormAR_def]
  have hcurl : curl3DC (c • v) = c • curl3DC v := funext (curl3DC_smul_all c v)
  have hdiv : div3DC (c • v) = c • div3DC v := funext (div3DC_smul_all c v)
  have hmul_star : ∀ z w : ℂ, z * star (c * w) = star c * (z * star w) := fun z w ↦ by
    rw [star_mul']; ring
  simp only [hcurl, hdiv, Pi.smul_apply, smul_eq_mul, sesquilinearDot_smul_right, hmul_star,
    integral_const_mul]
  ring

/-- Regularized variational problem: find $\mathcal{A} \in \mathbf{Y}$ such that for all
$v \in \mathbf{Y}$,
$a_R(\mathcal{A}, v) = \mu_0 \int_\Omega J_s \cdot \overline{v}\,\mathrm{d}x$. -/
def SatisfiesVariationalProblemAR (Ω Ω₀ Ωm G : Set Vec3R) (μS : Measure Vec3R)
    (nG nS : Vec3R → Vec3R) (ν ω σ μ₀ : ℝ) (Js A : Vec3R → Vec3C) : Prop :=
  MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS A ∧
    ∀ v : Vec3R → Vec3C, MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS v →
      sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ A v =
        (μ₀ : ℂ) * ∫ x in Ω, sesquilinearDot (Js x) (v x)

lemma satisfiesVariationalProblemAR_def (Ω Ω₀ Ωm G : Set Vec3R) (μS : Measure Vec3R)
    (nG nS : Vec3R → Vec3R) (ν ω σ μ₀ : ℝ) (Js A : Vec3R → Vec3C) :
    SatisfiesVariationalProblemAR Ω Ω₀ Ωm G μS nG nS ν ω σ μ₀ Js A ↔
      MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS A ∧
        ∀ v : Vec3R → Vec3C, MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS v →
          sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ A v =
            (μ₀ : ℂ) * ∫ x in Ω, sesquilinearDot (Js x) (v x) := Iff.rfl

@[simp, grind =]
lemma satisfiesVariationalProblemAR_iff {Ω Ω₀ Ωm G : Set Vec3R} {μS : Measure Vec3R}
    {nG nS : Vec3R → Vec3R} {ν ω σ μ₀ : ℝ} {Js A : Vec3R → Vec3C} :
    SatisfiesVariationalProblemAR Ω Ω₀ Ωm G μS nG nS ν ω σ μ₀ Js A ↔
      MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS A ∧
        ∀ v : Vec3R → Vec3C, MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS v →
          sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ A v =
            (μ₀ : ℂ) * ∫ x in Ω, sesquilinearDot (Js x) (v x) := Iff.rfl

/-- With zero source current $J_s = 0$, the zero field $\mathcal{A} = 0$ solves
`SatisfiesVariationalProblemAR`. -/
theorem satisfiesVariationalProblemAR_zero (Ω Ω₀ Ωm G : Set Vec3R) (μS : Measure Vec3R)
    (nG nS : Vec3R → Vec3R) (ν ω σ μ₀ : ℝ) :
    SatisfiesVariationalProblemAR Ω Ω₀ Ωm G μS nG nS ν ω σ μ₀ 0 0 :=
  ⟨memVariationalSpaceY_zero Ω Ω₀ Ωm G μS nG nS, fun _ _ ↦ by simp⟩

private lemma sesquilinearFormAR_self_eq (Ω₀ Ωm : Set Vec3R) (ν ω σ μ₀ : ℝ) (u : Vec3R → Vec3C) :
    sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u u =
      ((ν ^ 2 * (∫ x in Ωm, complexVecNormSq (curl3DC u x)) +
          (∫ x in Ω₀, complexVecNormSq (curl3DC u x)) +
          (∫ x in Ω₀, ‖div3DC u x‖ ^ 2) +
          (∫ x in Ωm, ‖div3DC u x‖ ^ 2) : ℝ) : ℂ) -
        Complex.I * ((ω * σ * μ₀ * (∫ x in Ωm, complexVecNormSq (u x)) : ℝ) : ℂ) := by
  have hmul_conj : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [sesquilinearFormAR_def]
  simp only [sesquilinearDot_self, hmul_conj]
  rw [integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal]
  push_cast; ring

/-- Exact real part of the diagonal sesquilinear pairing $a_R(u, u)$:
$$\mathrm{Re}\,a_R(u, u) = \nu^2 \|\mathrm{curl}\,u\|_{0,\Omega_-}^2 +
\|\mathrm{curl}\,u\|_{0,\Omega_0}^2 + \|\mathrm{div}\,u\|_{0,\Omega_0}^2 +
\|\mathrm{div}\,u\|_{0,\Omega_-}^2.$$ -/
theorem re_sesquilinearFormAR_self (Ω₀ Ωm : Set Vec3R) (ν ω σ μ₀ : ℝ) (u : Vec3R → Vec3C) :
    (sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u u).re =
      ν ^ 2 * (∫ x in Ωm, complexVecNormSq (curl3DC u x)) +
        (∫ x in Ω₀, complexVecNormSq (curl3DC u x)) +
        (∫ x in Ω₀, ‖div3DC u x‖ ^ 2) +
        (∫ x in Ωm, ‖div3DC u x‖ ^ 2) := by
  rw [sesquilinearFormAR_self_eq]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, mul_zero, sub_self, sub_zero]

/-- Exact imaginary part of the diagonal sesquilinear pairing $a_R(u, u)$:
$\mathrm{Im}\,a_R(u, u) = -\omega \sigma \mu_0 \|u\|_{0,\Omega_-}^2$. -/
theorem im_sesquilinearFormAR_self (Ω₀ Ωm : Set Vec3R) (ν ω σ μ₀ : ℝ) (u : Vec3R → Vec3C) :
    (sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u u).im =
      -(ω * σ * μ₀ * ∫ x in Ωm, complexVecNormSq (u x)) := by
  rw [sesquilinearFormAR_self_eq]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, one_mul, mul_zero, zero_add, zero_sub]

/-- Non-negativity $\mathrm{Re}\,a_R(u, u) \ge 0$ for all real parameters. -/
theorem re_sesquilinearFormAR_self_nonneg (Ω₀ Ωm : Set Vec3R) (ν ω σ μ₀ : ℝ)
    (u : Vec3R → Vec3C) : 0 ≤ (sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u u).re := by
  rw [re_sesquilinearFormAR_self]
  have h1 : 0 ≤ ∫ x in Ωm, complexVecNormSq (curl3DC u x) :=
    integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
  have h2 : 0 ≤ ∫ x in Ω₀, complexVecNormSq (curl3DC u x) :=
    integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
  have h3 : 0 ≤ ∫ x in Ω₀, ‖div3DC u x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∫ x in Ωm, ‖div3DC u x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hν : 0 ≤ ν ^ 2 := sq_nonneg ν
  nlinarith

/-- Non-positivity $\mathrm{Im}\,a_R(u, u) \le 0$ when $\omega, \sigma, \mu_0 \ge 0$. -/
theorem im_sesquilinearFormAR_self_nonpos (Ω₀ Ωm : Set Vec3R) (ν : ℝ) {ω σ μ₀ : ℝ}
    (hω : 0 ≤ ω) (hσ : 0 ≤ σ) (hμ₀ : 0 ≤ μ₀) (u : Vec3R → Vec3C) :
    (sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u u).im ≤ 0 := by
  rw [im_sesquilinearFormAR_self]
  have hint : 0 ≤ ∫ x in Ωm, complexVecNormSq (u x) :=
    integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
  have hprod : 0 ≤ ω * σ * μ₀ := mul_nonneg (mul_nonneg hω hσ) hμ₀
  linarith [mul_nonneg hprod hint]

/-- Coercivity / trivial-kernel theorem for $a_R$: when $\nu, \omega, \sigma, \mu_0 > 0$ and the
squared $L^2$ integrands are integrable, $a_R(u, u) = 0$ forces $u = 0$ a.e. in the ferromagnetic
conductor $\Omega_-$, together with $\mathrm{curl}\,u = 0$ and $\mathrm{div}\,u = 0$ a.e. in both
$\Omega_0$ and $\Omega_-$. -/
theorem sesquilinearFormAR_self_eq_zero_imp {Ω₀ Ωm : Set Vec3R} {ν ω σ μ₀ : ℝ}
    {u : Vec3R → Vec3C}
    (hν : 0 < ν) (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀)
    (hum : IntegrableOn (fun x ↦ complexVecNormSq (u x)) Ωm volume)
    (hcurl₀ : IntegrableOn (fun x ↦ complexVecNormSq (curl3DC u x)) Ω₀ volume)
    (hcurlm : IntegrableOn (fun x ↦ complexVecNormSq (curl3DC u x)) Ωm volume)
    (hdiv₀ : IntegrableOn (fun x ↦ ‖div3DC u x‖ ^ 2) Ω₀ volume)
    (hdivm : IntegrableOn (fun x ↦ ‖div3DC u x‖ ^ 2) Ωm volume)
    (hzero : sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u u = 0) :
    (u =ᵐ[volume.restrict Ωm] 0) ∧
    (curl3DC u =ᵐ[volume.restrict Ω₀] 0) ∧
    (curl3DC u =ᵐ[volume.restrict Ωm] 0) ∧
    (div3DC u =ᵐ[volume.restrict Ω₀] 0) ∧
    (div3DC u =ᵐ[volume.restrict Ωm] 0) := by
  have him : -(ω * σ * μ₀ * ∫ x in Ωm, complexVecNormSq (u x)) = 0 := by
    simpa [im_sesquilinearFormAR_self] using congr_arg Complex.im hzero
  have hre : ν ^ 2 * (∫ x in Ωm, complexVecNormSq (curl3DC u x)) +
      (∫ x in Ω₀, complexVecNormSq (curl3DC u x)) +
      (∫ x in Ω₀, ‖div3DC u x‖ ^ 2) +
      (∫ x in Ωm, ‖div3DC u x‖ ^ 2) = 0 := by
    simpa [re_sesquilinearFormAR_self] using congr_arg Complex.re hzero
  have hωσμ : 0 < ω * σ * μ₀ := by positivity
  have hν2 : 0 < ν ^ 2 := sq_pos_of_pos hν
  have hum_int0 : (∫ x in Ωm, complexVecNormSq (u x)) = 0 := by
    have hmul0 : ω * σ * μ₀ * ∫ x in Ωm, complexVecNormSq (u x) = 0 := neg_eq_zero.mp him
    exact (mul_eq_zero.mp hmul0).resolve_left hωσμ.ne'
  have hcm_nn : 0 ≤ ∫ x in Ωm, complexVecNormSq (curl3DC u x) :=
    integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
  have hc₀_nn : 0 ≤ ∫ x in Ω₀, complexVecNormSq (curl3DC u x) :=
    integral_nonneg fun _ ↦ complexVecNormSq_nonneg _
  have hd₀_nn : 0 ≤ ∫ x in Ω₀, ‖div3DC u x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hdm_nn : 0 ≤ ∫ x in Ωm, ‖div3DC u x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hcm_0 : (∫ x in Ωm, complexVecNormSq (curl3DC u x)) = 0 := by nlinarith
  have hc₀_0 : (∫ x in Ω₀, complexVecNormSq (curl3DC u x)) = 0 := by nlinarith
  have hd₀_0 : (∫ x in Ω₀, ‖div3DC u x‖ ^ 2) = 0 := by nlinarith
  have hdm_0 : (∫ x in Ωm, ‖div3DC u x‖ ^ 2) = 0 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ complexVecNormSq_nonneg _) hum).mp
      hum_int0).mono fun x hx ↦ (complexVecNormSq_eq_zero_iff (u x)).mp hx
  · exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ complexVecNormSq_nonneg _) hcurl₀).mp
      hc₀_0).mono fun x hx ↦ (complexVecNormSq_eq_zero_iff (curl3DC u x)).mp hx
  · exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ complexVecNormSq_nonneg _) hcurlm).mp
      hcm_0).mono fun x hx ↦ (complexVecNormSq_eq_zero_iff (curl3DC u x)).mp hx
  · exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiv₀).mp hd₀_0).mono
      fun x hx ↦ by simpa using hx
  · exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdivm).mp hdm_0).mono
      fun x hx ↦ by simpa using hx

private lemma curl_pairing_sub_eq {S Ω : Set Vec3R} {A₁ A₂ : Vec3R → Vec3C}
    (hS : S ⊆ Ω) (hc₁ : MemLp (curl3DC A₁) 2 (volume.restrict Ω))
    (hc₂ : MemLp (curl3DC A₂) 2 (volume.restrict Ω))
    (hcw : MemLp (curl3DC (A₁ - A₂)) 2 (volume.restrict Ω))
    (h1 : ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ A₁ x)
    (h2 : ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ A₂ x) :
    (∫ x in S, sesquilinearDot (curl3DC (A₁ - A₂) x) (curl3DC (A₁ - A₂) x)) =
      (∫ x in S, sesquilinearDot (curl3DC A₁ x) (curl3DC (A₁ - A₂) x)) -
        (∫ x in S, sesquilinearDot (curl3DC A₂ x) (curl3DC (A₁ - A₂) x)) := by
  have hae : (fun x ↦ sesquilinearDot (curl3DC (A₁ - A₂) x) (curl3DC (A₁ - A₂) x)) =ᵐ[
      volume.restrict S] fun x ↦ sesquilinearDot (curl3DC A₁ x) (curl3DC (A₁ - A₂) x) -
        sesquilinearDot (curl3DC A₂ x) (curl3DC (A₁ - A₂) x) := by
    filter_upwards [h1, h2] with x h1x h2x
    change sesquilinearDot (curl3DC (fun y ↦ A₁ y - A₂ y) x) (curl3DC (A₁ - A₂) x) = _
    rw [curl3DC_sub h1x h2x, ← sesquilinearDot_sub_left]
  rw [integral_congr_ae hae]
  exact integral_sub
    (integrableOn_sesquilinearDot_of_memLp (hc₁.mono_measure (Measure.restrict_mono hS le_rfl))
      (hcw.mono_measure (Measure.restrict_mono hS le_rfl)))
    (integrableOn_sesquilinearDot_of_memLp (hc₂.mono_measure (Measure.restrict_mono hS le_rfl))
      (hcw.mono_measure (Measure.restrict_mono hS le_rfl)))

private lemma div_pairing_sub_eq {S : Set Vec3R} {A₁ A₂ : Vec3R → Vec3C}
    (hd₁ : MemLp (div3DC A₁) 2 (volume.restrict S))
    (hd₂ : MemLp (div3DC A₂) 2 (volume.restrict S))
    (hdw : MemLp (div3DC (A₁ - A₂)) 2 (volume.restrict S))
    (h1 : ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ A₁ x)
    (h2 : ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ A₂ x) :
    (∫ x in S, div3DC (A₁ - A₂) x * star (div3DC (A₁ - A₂) x)) =
      (∫ x in S, div3DC A₁ x * star (div3DC (A₁ - A₂) x)) -
        (∫ x in S, div3DC A₂ x * star (div3DC (A₁ - A₂) x)) := by
  have hae : (fun x ↦ div3DC (A₁ - A₂) x * star (div3DC (A₁ - A₂) x)) =ᵐ[volume.restrict S]
      fun x ↦ div3DC A₁ x * star (div3DC (A₁ - A₂) x) -
        div3DC A₂ x * star (div3DC (A₁ - A₂) x) := by
    filter_upwards [h1, h2] with x h1x h2x
    have hfn : (fun y ↦ A₁ y - A₂ y) = fun y ↦ A₁ y + (-A₂) y := funext fun y ↦ sub_eq_add_neg _ _
    have hsub : div3DC (A₁ - A₂) x = div3DC A₁ x - div3DC A₂ x := by
      change div3DC (fun y ↦ A₁ y - A₂ y) x = _
      rw [hfn, div3DC_add h1x h2x.neg, div3DC_neg_all, sub_eq_add_neg]
    rw [hsub, sub_mul]
  have hd_conj : MemLp (fun x ↦ star (div3DC (A₁ - A₂) x)) 2 (volume.restrict S) :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hdw
  rw [integral_congr_ae hae]
  exact integral_sub (hd₁.integrable_mul hd_conj) (hd₂.integrable_mul hd_conj)

/-- Variational uniqueness theorem: if $\mathcal{A}_1, \mathcal{A}_2 \in \mathbf{Y}$ both solve
`SatisfiesVariationalProblemAR` on subdomains $\Omega_0, \Omega_- \subseteq \Omega$ with source
$J_s : \Omega \to \mathbb{C}^3$, $\nu, \omega, \sigma, \mu_0 > 0$, and a.e. differentiability on
$\Omega, \Omega_0, \Omega_-$, then $\mathcal{A}_1 = \mathcal{A}_2$ a.e. in the ferromagnetic
conductor $\Omega_-$ and their difference is curl-free and divergence-free a.e. in $\Omega_0$ and
$\Omega_-$ with zero mean normal flux on $\Sigma$ and zero tangential trace on $\Gamma$. -/
theorem variationalProblemAR_sub_kernel {Ω Ω₀ Ωm G : Set Vec3R} {μS : Measure Vec3R}
    {nG nS : Vec3R → Vec3R} {ν ω σ μ₀ : ℝ} {Js A₁ A₂ : Vec3R → Vec3C}
    (hΩ₀ : Ω₀ ⊆ Ω) (hΩm : Ωm ⊆ Ω)
    (hν : 0 < ν) (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀)
    (hA₁ : SatisfiesVariationalProblemAR Ω Ω₀ Ωm G μS nG nS ν ω σ μ₀ Js A₁)
    (hA₂ : SatisfiesVariationalProblemAR Ω Ω₀ Ωm G μS nG nS ν ω σ μ₀ Js A₂)
    (h1_Ω : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ A₁ x)
    (h2_Ω : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ A₂ x)
    (h1_Ω₀ : ∀ᵐ x ∂volume.restrict Ω₀, DifferentiableAt ℝ A₁ x)
    (h2_Ω₀ : ∀ᵐ x ∂volume.restrict Ω₀, DifferentiableAt ℝ A₂ x)
    (h1_Ωm : ∀ᵐ x ∂volume.restrict Ωm, DifferentiableAt ℝ A₁ x)
    (h2_Ωm : ∀ᵐ x ∂volume.restrict Ωm, DifferentiableAt ℝ A₂ x) :
    (A₁ =ᵐ[volume.restrict Ωm] A₂) ∧
    (curl3DC (A₁ - A₂) =ᵐ[volume.restrict Ω₀] 0) ∧
    (curl3DC (A₁ - A₂) =ᵐ[volume.restrict Ωm] 0) ∧
    (div3DC (A₁ - A₂) =ᵐ[volume.restrict Ω₀] 0) ∧
    (div3DC (A₁ - A₂) =ᵐ[volume.restrict Ωm] 0) ∧
    MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS (A₁ - A₂) := by
  have hwY : MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS (A₁ - A₂) :=
    memVariationalSpaceY_sub hA₁.1 hA₂.1 h1_Ω h2_Ω h1_Ω₀ h2_Ω₀ h1_Ωm h2_Ωm
  let w : Vec3R → Vec3C := A₁ - A₂
  have hw_curl_LP : MemLp (curl3DC w) 2 (volume.restrict Ω) := hwY.1.1.2
  have hw_LP : MemLp w 2 (volume.restrict Ω) := hwY.1.1.1
  have hsub_aR : sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ w w =
      sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ A₁ w - sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ A₂ w := by
    rw [sesquilinearFormAR_def, sesquilinearFormAR_def, sesquilinearFormAR_def,
      curl_pairing_sub_eq hΩ₀ hA₁.1.1.1.2 hA₂.1.1.1.2 hw_curl_LP h1_Ω₀ h2_Ω₀,
      curl_pairing_sub_eq hΩm hA₁.1.1.1.2 hA₂.1.1.1.2 hw_curl_LP h1_Ωm h2_Ωm,
      div_pairing_sub_eq hA₁.1.2.1 hA₂.1.2.1 hwY.2.1 h1_Ω₀ h2_Ω₀,
      div_pairing_sub_eq hA₁.1.2.2.1 hA₂.1.2.2.1 hwY.2.2.1 h1_Ωm h2_Ωm]
    have hu_sub_m : (∫ x in Ωm, sesquilinearDot (w x) (w x)) =
        (∫ x in Ωm, sesquilinearDot (A₁ x) (w x)) -
          (∫ x in Ωm, sesquilinearDot (A₂ x) (w x)) := by
      have hfun : (fun x ↦ sesquilinearDot (w x) (w x)) =
          fun x ↦ sesquilinearDot (A₁ x) (w x) - sesquilinearDot (A₂ x) (w x) :=
        funext fun x ↦ sesquilinearDot_sub_left (A₁ x) (A₂ x) (w x)
      rw [hfun]
      exact integral_sub
        (integrableOn_sesquilinearDot_of_memLp
          (hA₁.1.1.1.1.mono_measure (Measure.restrict_mono hΩm le_rfl))
          (hw_LP.mono_measure (Measure.restrict_mono hΩm le_rfl)))
        (integrableOn_sesquilinearDot_of_memLp
          (hA₂.1.1.1.1.mono_measure (Measure.restrict_mono hΩm le_rfl))
          (hw_LP.mono_measure (Measure.restrict_mono hΩm le_rfl)))
    rw [hu_sub_m]; ring
  have haR_zero : sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ w w = 0 := by
    rw [hsub_aR, hA₁.2 w hwY, hA₂.2 w hwY, sub_self]
  have hdiv₀_int : IntegrableOn (fun x ↦ ‖div3DC w x‖ ^ 2) Ω₀ volume := by
    have hd : MemLp (div3DC w) (2 : ℕ) (volume.restrict Ω₀) := by simpa using hwY.2.1
    exact hd.integrable_norm_pow (by decide)
  have hdivm_int : IntegrableOn (fun x ↦ ‖div3DC w x‖ ^ 2) Ωm volume := by
    have hd : MemLp (div3DC w) (2 : ℕ) (volume.restrict Ωm) := by simpa using hwY.2.2.1
    exact hd.integrable_norm_pow (by decide)
  obtain ⟨hwm, hc₀, hcm, hd₀, hdm⟩ := sesquilinearFormAR_self_eq_zero_imp hν hω hσ hμ₀
    (integrableOn_complexVecNormSq_of_memLp (hw_LP.mono_measure (Measure.restrict_mono hΩm le_rfl)))
    (integrableOn_complexVecNormSq_of_memLp
      (hw_curl_LP.mono_measure (Measure.restrict_mono hΩ₀ le_rfl)))
    (integrableOn_complexVecNormSq_of_memLp
      (hw_curl_LP.mono_measure (Measure.restrict_mono hΩm le_rfl)))
    hdiv₀_int hdivm_int haR_zero
  exact ⟨hwm.mono fun x hx ↦ sub_eq_zero.mp hx, hc₀, hcm, hd₀, hdm, hwY⟩

end VariationalFormulation

/-! ### Genuine Three-Dimensional Smooth Partitioned Cube Witnesses -/

section VariationalWitnesses

private noncomputable def cubeDomain : Set Vec3R := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1
private noncomputable def cubeBox : Set Vec3R := Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1
private noncomputable def cubeCond : Set Vec3R :=
  Set.univ.pi fun i : Fin 3 ↦ if i = 0 then Set.Ioo (0 : ℝ) (1 / 2) else Set.Ioo (0 : ℝ) 1
private noncomputable def cubeDiel : Set Vec3R :=
  Set.univ.pi fun i : Fin 3 ↦ if i = 0 then Set.Ioo (1 / 2 : ℝ) 1 else Set.Ioo (0 : ℝ) 1
private noncomputable def cubeSupp : Set Vec3R :=
  Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (1 / 8 : ℝ) (3 / 8)
private noncomputable def interfaceMeasure : Measure Vec3R :=
  Measure.dirac (![1 / 2, 1 / 2, 1 / 2] : Vec3R)

private noncomputable def bump1D (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * (t - 1 / 8)) * Real.smoothTransition (8 * (3 / 8 - t))

private noncomputable def smoothCubeBubble (x : Vec3R) : Vec3C :=
  ![0, 0, ((bump1D (x 0) * bump1D (x 1) * bump1D (x 2) : ℝ) : ℂ)]

private noncomputable def constShearY : Vec3R → Vec3C :=
  fun _ ↦ (![0, 1, 0] : Vec3C)

private lemma interfaceMeasure_ne_zero : interfaceMeasure ≠ 0 := by
  intro h0
  have happ := congr_arg (fun μ : Measure Vec3R ↦ μ Set.univ) h0
  simp [interfaceMeasure] at happ

private lemma bump1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) bump1D :=
  ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
  ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma bump1D_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 8) : bump1D t = 0 := by
  unfold bump1D
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma bump1D_eq_zero_of_ge {t : ℝ} (ht : 3 / 8 ≤ t) : bump1D t = 0 := by
  unfold bump1D
  have hle : 8 * (3 / 8 - t) ≤ 0 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

private lemma bump1D_quarter : bump1D (1 / 4) = 1 := by
  unfold bump1D
  have h1 : (8 : ℝ) * (1 / 4 - 1 / 8) = 1 := by norm_num
  have h2 : (8 : ℝ) * (3 / 8 - 1 / 4) = 1 := by norm_num
  rw [h1, h2, Real.smoothTransition.one, mul_one]

private lemma smoothCubeBubble_coord2_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3R ↦ bump1D (x 0) * bump1D (x 1) * bump1D (x 2)) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3R ↦ bump1D (x 0)) :=
    bump1D_contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3R ↦ bump1D (x 1)) :=
    bump1D_contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3R ↦ bump1D (x 2)) :=
    bump1D_contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
  exact (h0.mul h1).mul h2

private lemma smoothCubeBubble_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothCubeBubble := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact Complex.ofRealCLM.contDiff.comp smoothCubeBubble_coord2_contDiff

private lemma smoothCubeBubble_eq_zero_of_notMem {x : Vec3R} (hx : x ∉ cubeSupp) :
    smoothCubeBubble x = 0 := by
  have hex : ∃ i : Fin 3, x i ≤ 1 / 8 ∨ 3 / 8 ≤ x i := by
    by_contra h
    push Not at h
    exact hx fun i _ ↦ h i
  obtain ⟨i, hi⟩ := hex
  have hprod : bump1D (x 0) * bump1D (x 1) * bump1D (x 2) = 0 := by
    fin_cases i
    · have hi' : x 0 ≤ 1 / 8 ∨ 3 / 8 ≤ x 0 := hi
      rcases hi' with hle | hge
      · rw [bump1D_eq_zero_of_le hle, zero_mul, zero_mul]
      · rw [bump1D_eq_zero_of_ge hge, zero_mul, zero_mul]
    · have hi' : x 1 ≤ 1 / 8 ∨ 3 / 8 ≤ x 1 := hi
      rcases hi' with hle | hge
      · rw [bump1D_eq_zero_of_le hle, mul_zero, zero_mul]
      · rw [bump1D_eq_zero_of_ge hge, mul_zero, zero_mul]
    · have hi' : x 2 ≤ 1 / 8 ∨ 3 / 8 ≤ x 2 := hi
      rcases hi' with hle | hge
      · rw [bump1D_eq_zero_of_le hle, mul_zero]
      · rw [bump1D_eq_zero_of_ge hge, mul_zero]
  ext j
  fin_cases j <;> simp [smoothCubeBubble, hprod]

private lemma smoothCubeBubble_quarter :
    smoothCubeBubble (![1 / 4, 1 / 4, 1 / 4] : Vec3R) 2 = 1 := by
  change ((bump1D (1 / 4) * bump1D (1 / 4) * bump1D (1 / 4) : ℝ) : ℂ) = 1
  rw [bump1D_quarter]
  norm_num

private lemma continuous_partialDerivC_of_contDiff {f : Vec3R → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : Fin 3) :
    Continuous (partialDerivC k f) := by
  have heq : partialDerivC k f = fun x ↦ fderiv ℝ f x (stdBasisR k) :=
    funext fun x ↦ partialDerivC_def k f x
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℂ (stdBasisR k)).continuous.comp
    (hf.continuous_fderiv (by simp))

private lemma continuous_curl3DC_of_contDiff {u : Vec3R → Vec3C}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Continuous (curl3DC u) := by
  have hcomp : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3R ↦ u y j) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.comp hu
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous (fun x ↦ curl3DC u x 0)
    simp_rw [curl3DC_apply_zero]
    exact (continuous_partialDerivC_of_contDiff (hcomp 2) 1).sub
      (continuous_partialDerivC_of_contDiff (hcomp 1) 2)
  · change Continuous (fun x ↦ curl3DC u x 1)
    simp_rw [curl3DC_apply_one]
    exact (continuous_partialDerivC_of_contDiff (hcomp 0) 2).sub
      (continuous_partialDerivC_of_contDiff (hcomp 2) 0)
  · change Continuous (fun x ↦ curl3DC u x 2)
    simp_rw [curl3DC_apply_two]
    exact (continuous_partialDerivC_of_contDiff (hcomp 1) 0).sub
      (continuous_partialDerivC_of_contDiff (hcomp 0) 1)

private lemma continuous_div3DC_of_contDiff {u : Vec3R → Vec3C}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Continuous (div3DC u) := by
  have hcomp : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3R ↦ u y j) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.comp hu
  have heq : div3DC u = fun x ↦
      partialDerivC 0 (fun y ↦ u y 0) x +
      partialDerivC 1 (fun y ↦ u y 1) x +
      partialDerivC 2 (fun y ↦ u y 2) x := by
    ext x; simp [div3DC_def, Fin.sum_univ_three, add_assoc]
  rw [heq]
  exact ((continuous_partialDerivC_of_contDiff (hcomp 0) 0).add
    (continuous_partialDerivC_of_contDiff (hcomp 1) 1)).add
    (continuous_partialDerivC_of_contDiff (hcomp 2) 2)

private lemma cubeSupp_subset_cubeCond : cubeSupp ⊆ cubeCond := fun x hx i _ ↦ by
  have hi : x i ∈ Set.Ioo (1 / 8 : ℝ) (3 / 8) := hx i (Set.mem_univ i)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one,
    Fin.reduceFinMk, Set.mem_Ioo] at * <;> constructor <;> linarith [hi.1, hi.2]

private lemma memLp_two_cubeDomain_of_continuous {E : Type*} [NormedAddCommGroup E]
    (hvolΩ : volume cubeDomain = 1) {g : Vec3R → E} (hg : Continuous g) :
    MemLp g 2 (volume.restrict cubeDomain) := by
  have hfinΩ : IsFiniteMeasure (volume.restrict cubeDomain) := ⟨by simp [hvolΩ]⟩
  have hΩ_meas : MeasurableSet cubeDomain :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet
  have hbox_compact : IsCompact cubeBox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hbox_compact.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hΩ_meas] with x hx
  exact hC x fun i _ ↦ Set.Ioo_subset_Icc_self (hx i (Set.mem_univ i))

private lemma cubeDomains_facts :
    volume cubeDomain = 1 ∧ volume cubeDiel = ENNReal.ofReal (1 / 2) ∧
    volume cubeCond = ENNReal.ofReal (1 / 2) ∧ cubeDiel ⊆ cubeDomain ∧ cubeCond ⊆ cubeDomain ∧
    Disjoint cubeDiel cubeCond ∧
    MemVariationalSpaceY cubeDomain cubeDiel cubeCond (frontier cubeDomain) interfaceMeasure
      (fun _ ↦ stdBasisR 0) (fun _ ↦ -stdBasisR 0) smoothCubeBubble ∧
    ¬ (smoothCubeBubble =ᵐ[volume.restrict cubeCond] 0) ∧
    IntegrableOn (fun x ↦ complexVecNormSq (smoothCubeBubble x)) cubeDomain volume ∧
    IntegrableOn (fun x ↦ complexVecNormSq (smoothCubeBubble x)) cubeCond volume ∧
    IntegrableOn (fun x ↦ complexVecNormSq (curl3DC smoothCubeBubble x)) cubeDomain volume ∧
    IntegrableOn (fun x ↦ complexVecNormSq (curl3DC smoothCubeBubble x)) cubeDiel volume ∧
    IntegrableOn (fun x ↦ complexVecNormSq (curl3DC smoothCubeBubble x)) cubeCond volume ∧
    IntegrableOn (fun x ↦ ‖div3DC smoothCubeBubble x‖ ^ 2) cubeDiel volume ∧
    IntegrableOn (fun x ↦ ‖div3DC smoothCubeBubble x‖ ^ 2) cubeCond volume := by
  have hvolΩ : volume cubeDomain = 1 := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi _) = 1
    rw [Measure.pi_pi]; simp [Real.volume_Ioo]
  have hvol0 : volume cubeDiel = ENNReal.ofReal (1 / 2) := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi _) = _
    rw [Measure.pi_pi, Fin.prod_univ_three]
    simp only [Fin.isValue, ↓reduceIte, one_div, Real.volume_Ioo, one_ne_zero, sub_zero,
      ENNReal.ofReal_one, mul_one, Fin.reduceEq, Nat.ofNat_pos, ENNReal.ofReal_inv_of_pos,
      ENNReal.ofReal_ofNat]
    rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hvolm : volume cubeCond = ENNReal.ofReal (1 / 2) := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi _) = _
    rw [Measure.pi_pi, Fin.prod_univ_three]
    simp [Real.volume_Ioo]
  have hΩ_open : IsOpen cubeDomain := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hΩm_open : IsOpen cubeCond :=
    isOpen_set_pi Set.finite_univ fun i _ ↦ by by_cases h : i = 0 <;> simp [h, isOpen_Ioo]
  have hm_sub_Ω : cubeCond ⊆ cubeDomain := fun x hx i _ ↦ by
    have hi := hx i (Set.mem_univ i)
    by_cases h0 : i = 0
    · subst h0; simp only [↓reduceIte, Set.mem_Ioo] at hi; exact ⟨hi.1, by linarith [hi.2]⟩
    · simpa [h0] using hi
  have h0_sub_Ω : cubeDiel ⊆ cubeDomain := fun x hx i _ ↦ by
    have hi := hx i (Set.mem_univ i)
    by_cases h0 : i = 0
    · subst h0; simp only [↓reduceIte, Set.mem_Ioo] at hi; exact ⟨by linarith [hi.1], hi.2⟩
    · simpa [h0] using hi
  have hdisj : Disjoint cubeDiel cubeCond := Set.disjoint_left.mpr fun x hx0 hxm ↦ by
    have h1 : 1 / 2 < x 0 := (hx0 0 (Set.mem_univ 0)).1
    have h2 : x 0 < 1 / 2 := (hxm 0 (Set.mem_univ 0)).2
    linarith
  have hu_Lp : MemLp smoothCubeBubble 2 (volume.restrict cubeDomain) :=
    memLp_two_cubeDomain_of_continuous hvolΩ smoothCubeBubble_contDiff.continuous
  have hcurl_Lp : MemLp (curl3DC smoothCubeBubble) 2 (volume.restrict cubeDomain) :=
    memLp_two_cubeDomain_of_continuous hvolΩ
      (continuous_curl3DC_of_contDiff smoothCubeBubble_contDiff)
  have hdiv_Lp : MemLp (div3DC smoothCubeBubble) 2 (volume.restrict cubeDomain) :=
    memLp_two_cubeDomain_of_continuous hvolΩ
      (continuous_div3DC_of_contDiff smoothCubeBubble_contDiff)
  have hdiv0_Lp : MemLp (div3DC smoothCubeBubble) 2 (volume.restrict cubeDiel) :=
    hdiv_Lp.mono_measure (Measure.restrict_mono h0_sub_Ω le_rfl)
  have hdivm_Lp : MemLp (div3DC smoothCubeBubble) 2 (volume.restrict cubeCond) :=
    hdiv_Lp.mono_measure (Measure.restrict_mono hm_sub_Ω le_rfl)
  have hp_not_supp : (![1 / 2, 1 / 2, 1 / 2] : Vec3R) ∉ cubeSupp := by
    intro hmem
    have h0 : (1 / 2 : ℝ) < 3 / 8 := (hmem 0 (Set.mem_univ 0)).2
    linarith
  have huY : MemVariationalSpaceY cubeDomain cubeDiel cubeCond (frontier cubeDomain)
      interfaceMeasure (fun _ ↦ stdBasisR 0) (fun _ ↦ -stdBasisR 0) smoothCubeBubble := by
    refine ⟨⟨⟨hu_Lp, hcurl_Lp⟩, fun x hx ↦ ?_⟩, hdiv0_Lp, hdivm_Lp, ?_, ?_⟩
    · have hx_not_Ω : x ∉ cubeDomain := by
        rw [frontier, hΩ_open.interior_eq] at hx
        exact hx.2
      have hx_not_K : x ∉ cubeSupp := fun h ↦ hx_not_Ω (hm_sub_Ω (cubeSupp_subset_cubeCond h))
      simp [smoothCubeBubble_eq_zero_of_notMem hx_not_K]
    · exact integrable_dirac (by simp)
    · rw [interfaceMeasure, integral_dirac, smoothCubeBubble_eq_zero_of_notMem hp_not_supp]
      simp
  have hnot_ae : ¬ (smoothCubeBubble =ᵐ[volume.restrict cubeCond] 0) := by
    intro hae
    let p₀ : Vec3R := ![1 / 4, 1 / 4, 1 / 4]
    let S : Set Vec3R := {x : Vec3R | smoothCubeBubble x ≠ 0}
    have hS_open : IsOpen S :=
      (isClosed_singleton.preimage smoothCubeBubble_contDiff.continuous).isOpen_compl
    have hp₀_S : p₀ ∈ S := fun h0 ↦ by
      have h2 : smoothCubeBubble p₀ 2 = (0 : Vec3C) 2 := congr_fun h0 2
      rw [show p₀ = ![1 / 4, 1 / 4, 1 / 4] from rfl, smoothCubeBubble_quarter] at h2
      simp at h2
    have hp₀_m : p₀ ∈ cubeCond := fun i _ ↦ by
      fin_cases i <;> simp [p₀] <;> norm_num
    have hpos : 0 < volume (S ∩ cubeCond) :=
      (hS_open.inter hΩm_open).measure_pos volume ⟨p₀, hp₀_S, hp₀_m⟩
    have hzero : volume.restrict cubeCond S = 0 := by
      have hsub : {x : Vec3R | ¬ smoothCubeBubble x = 0} = S := rfl
      rw [← hsub, ← ae_iff]
      exact hae
    rw [Measure.restrict_apply hS_open.measurableSet] at hzero
    exact hpos.ne' hzero
  exact ⟨hvolΩ, hvol0, hvolm, h0_sub_Ω, hm_sub_Ω, hdisj, huY, hnot_ae,
    integrableOn_complexVecNormSq_of_memLp hu_Lp,
    integrableOn_complexVecNormSq_of_memLp
      (hu_Lp.mono_measure (Measure.restrict_mono hm_sub_Ω le_rfl)),
    integrableOn_complexVecNormSq_of_memLp hcurl_Lp,
    integrableOn_complexVecNormSq_of_memLp
      (hcurl_Lp.mono_measure (Measure.restrict_mono h0_sub_Ω le_rfl)),
    integrableOn_complexVecNormSq_of_memLp
      (hcurl_Lp.mono_measure (Measure.restrict_mono hm_sub_Ω le_rfl)),
    hdiv0_Lp.norm.integrable_sq, hdivm_Lp.norm.integrable_sq⟩

/-- Genuine three-dimensional $C^\infty$ smooth compactly-supported bubble witness in
`MemVariationalSpaceY` on the partitioned unit cube $\Omega = (0, 1)^3$ with positive-measure
subdomains $\Omega_0, \Omega_-$, nonzero interface measure $\mu_\Sigma \neq 0$, strictly positive
`normVariationalYSq`, and nonzero diagonal pairing `sesquilinearFormAR`. -/
theorem exists_memVariationalSpaceY_bubble :
    ∃ (Ω Ω₀ Ωm G : Set Vec3R) (μS : Measure Vec3R) (nG nS : Vec3R → Vec3R)
      (u : Vec3R → Vec3C),
      0 < volume Ω ∧ volume Ω < ⊤ ∧ 0 < volume Ω₀ ∧ 0 < volume Ωm ∧
      Ω₀ ⊆ Ω ∧ Ωm ⊆ Ω ∧ Disjoint Ω₀ Ωm ∧
      ContDiff ℝ (⊤ : ℕ∞) u ∧ μS ≠ 0 ∧
      MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS u ∧ ¬ (u =ᵐ[volume.restrict Ωm] 0) ∧
      0 < normVariationalYSq Ω Ω₀ Ωm u ∧
      ∀ {ν ω σ μ₀ : ℝ}, 0 < ν → 0 < ω → 0 < σ → 0 < μ₀ →
        sesquilinearFormAR Ω₀ Ωm ν ω σ μ₀ u u ≠ 0 := by
  obtain ⟨hvolΩ, hvol0, hvolm, h0_sub, hm_sub, hdisj, huY, hnot_ae, hintΩ, hintm,
    hcurlΩ, hcurl0, hcurlm, hdiv0, hdivm⟩ := cubeDomains_facts
  refine ⟨cubeDomain, cubeDiel, cubeCond, frontier cubeDomain, interfaceMeasure,
    fun _ ↦ stdBasisR 0, fun _ ↦ -stdBasisR 0, smoothCubeBubble, by simp [hvolΩ], by simp [hvolΩ],
    by simp [hvol0], by simp [hvolm], h0_sub, hm_sub, hdisj, smoothCubeBubble_contDiff,
    interfaceMeasure_ne_zero, huY, hnot_ae, ?_, ?_⟩
  · refine lt_of_le_of_ne (normVariationalYSq_nonneg cubeDomain cubeDiel cubeCond smoothCubeBubble)
      (Ne.symm fun h0 ↦ hnot_ae ?_)
    have haeΩ := ((normVariationalYSq_eq_zero_iff hintΩ hcurlΩ hdiv0 hdivm).mp h0).1
    exact ae_mono (Measure.restrict_mono hm_sub le_rfl) haeΩ
  · intro ν ω σ μ₀ hν hω hσ hμ₀ haR0
    exact hnot_ae (sesquilinearFormAR_self_eq_zero_imp hν hω hσ hμ₀ hintm
      hcurl0 hcurlm hdiv0 hdivm haR0).1

/-- Non-vacuity witness for `SatisfiesVariationalProblemAR` using a genuinely $C^\infty$ smooth
curl-free, divergence-free field and nonzero interface measure $\mu_\Sigma \neq 0$ with
non-a.e.-zero source and field on a finite-positive-measure three-dimensional partitioned cube. -/
theorem exists_satisfiesVariationalProblemAR_not_ae_zero {ν ω σ μ₀ : ℝ}
    (hω : ω ≠ 0) (hσ : σ ≠ 0) :
    ∃ (Ω Ω₀ Ωm G : Set Vec3R) (μS : Measure Vec3R) (nG nS : Vec3R → Vec3R)
      (Js A : Vec3R → Vec3C),
      0 < volume Ω ∧ volume Ω < ⊤ ∧ 0 < volume Ω₀ ∧ 0 < volume Ωm ∧
      ContDiff ℝ (⊤ : ℕ∞) A ∧ μS ≠ 0 ∧
      ¬ (Js =ᵐ[volume.restrict Ωm] 0) ∧
      ¬ (A =ᵐ[volume.restrict Ωm] 0) ∧
      SatisfiesVariationalProblemAR Ω Ω₀ Ωm G μS nG nS ν ω σ μ₀ Js A := by
  obtain ⟨hvolΩ, hvol0, hvolm, _, hm_sub, _, _, _, _, _, _, _, _, _, _⟩ := cubeDomains_facts
  let c : ℂ := -Complex.I * ((ω * σ : ℝ) : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero hω hσ))
  let Js : Vec3R → Vec3C := cubeCond.indicator fun _ ↦ c • (![0, 1, 0] : Vec3C)
  have hΩm_meas : MeasurableSet cubeCond :=
    MeasurableSet.univ_pi fun i ↦ by by_cases h : i = 0 <;> simp [h, measurableSet_Ioo]
  have hne_m : volume.restrict cubeCond ≠ 0 := fun h0 ↦ by
    have happ := congr_arg (fun μ : Measure Vec3R ↦ μ Set.univ) h0
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply, hvolm] at happ
    norm_num at happ
  have hneBot : (ae (volume.restrict cubeCond)).NeBot := ae_neBot.mpr hne_m
  have hA_not_ae : ¬ (constShearY =ᵐ[volume.restrict cubeCond] 0) := by
    intro h0
    obtain ⟨x, hx⟩ := h0.exists
    have hx1 := congr_fun hx 1
    simp [constShearY] at hx1
  have hJs_not_ae : ¬ (Js =ᵐ[volume.restrict cubeCond] 0) := by
    intro h0
    obtain ⟨x, hx0, hxm⟩ := (h0.and (ae_restrict_mem hΩm_meas)).exists
    have hx1 := congr_fun hx0 1
    simp [Js, Set.indicator_of_mem hxm, hc] at hx1
  have hA_curl : curl3DC constShearY = 0 := funext fun x ↦ curl3DC_const _ x
  have hA_div : div3DC constShearY = 0 := funext fun x ↦ div3DC_const _ x
  have hA_Lp : MemLp constShearY 2 (volume.restrict cubeDomain) :=
    memLp_two_cubeDomain_of_continuous hvolΩ continuous_const
  have hAY : MemVariationalSpaceY cubeDomain cubeDiel cubeCond (frontier cubeDomain)
      interfaceMeasure (fun _ ↦ stdBasisR 1) (fun _ ↦ -stdBasisR 0) constShearY := by
    have hz : (fun x : Vec3R ↦ constShearY x ⬝ᵥ realToComplexVec (-stdBasisR 0)) = 0 := by
      ext x
      simp [constShearY, dotProduct, Fin.sum_univ_three, realToComplexVec_apply, stdBasisR_apply]
    refine ⟨⟨⟨hA_Lp, by rw [hA_curl]; exact MemLp.zero⟩, fun x _ ↦ ?_⟩,
      by rw [hA_div]; exact MemLp.zero, by rw [hA_div]; exact MemLp.zero, ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [constShearY, cross_apply, realToComplexVec_apply, stdBasisR_apply]
    · rw [hz]; exact integrable_zero _ _ _
    · rw [hz]; simp
  refine ⟨cubeDomain, cubeDiel, cubeCond, frontier cubeDomain, interfaceMeasure,
    fun _ ↦ stdBasisR 1, fun _ ↦ -stdBasisR 0, Js, constShearY, by simp [hvolΩ], by simp [hvolΩ],
    by simp [hvol0], by simp [hvolm], contDiff_const, interfaceMeasure_ne_zero, hJs_not_ae,
    hA_not_ae, hAY, ?_⟩
  intro v _
  rw [sesquilinearFormAR_def, hA_curl, hA_div]
  simp only [Pi.zero_apply, sesquilinearDot_zero_left, zero_mul, integral_zero, mul_zero,
    add_zero, zero_sub]
  have hind : ∀ x : Vec3R,
      sesquilinearDot (Js x) (v x) =
        cubeCond.indicator (fun y ↦ c * sesquilinearDot (constShearY y) (v y)) x := by
    intro x
    by_cases hx : x ∈ cubeCond
    · simp only [Js, constShearY, Set.indicator_of_mem hx]
      exact sesquilinearDot_smul_left c (![0, 1, 0] : Vec3C) (v x)
    · simp [Js, hx]
  simp only [hind]
  rw [setIntegral_indicator hΩm_meas, Set.inter_comm, Set.inter_eq_self_of_subset_left hm_sub,
    integral_const_mul]
  dsimp [c]; push_cast; ring

/-- Non-tautology witness for `SatisfiesVariationalProblemAR`: for positive parameters and
$J_s = 0$, a non-a.e.-zero field in $\mathbf{Y}$ fails to solve `SatisfiesVariationalProblemAR`. -/
theorem exists_not_satisfiesVariationalProblemAR {ν ω σ μ₀ : ℝ}
    (hν : 0 < ν) (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) :
    ∃ (Ω Ω₀ Ωm G : Set Vec3R) (μS : Measure Vec3R) (nG nS : Vec3R → Vec3R)
      (A : Vec3R → Vec3C),
      0 < volume Ω ∧ MemVariationalSpaceY Ω Ω₀ Ωm G μS nG nS A ∧
      ¬ SatisfiesVariationalProblemAR Ω Ω₀ Ωm G μS nG nS ν ω σ μ₀ 0 A := by
  obtain ⟨Ω, Ω₀, Ωm, G, μS, nG, nS, A, hvolΩ, _, _, _, _, _, _, _, _, hAY, _, _, haR_ne⟩ :=
    exists_memVariationalSpaceY_bubble
  refine ⟨Ω, Ω₀, Ωm, G, μS, nG, nS, A, hvolΩ, hAY, fun hsol ↦ haR_ne hν hω hσ hμ₀ ?_⟩
  simpa using hsol.2 A hAY

end VariationalWitnesses

end Papers.arxiv_2302_10457
