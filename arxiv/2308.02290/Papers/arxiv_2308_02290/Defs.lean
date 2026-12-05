module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liam Burke, Stefan Güttel, "Krylov Subspace
   Recycling with Randomized Sketching for Matrix Functions", arXiv:2308.02290v2,
   https://arxiv.org/abs/2308.02290v2, DOI: https://doi.org/10.1137/23m1595904. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Recycled and Sketched Matrix-Function Approximants

This module establishes the shared mathematical definitions used throughout the formalization of
Burke and Güttel (2024), *Krylov Subspace Recycling with Randomized Sketching for Matrix Functions*
(`arXiv:2308.02290`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `holoMatrixFun`, `holoMatrixFun_def`, `holoMatrixFun_intertwine`, `holoMatrixFun_conj`,
  `holoMatrixFun_polynomial`, `holoMatrixFun_id`, `holoMatrixFun_eq_integral`:
  complex matrix functions via `TauCeti.holomorphicCalculusOn`, together with rectangular
  intertwining and similarity invariance.
- `stieltjesFun`, `stieltjesMatrixFun`, `stieltjesMatrixFun_mulVec`:
  Stieltjes scalar and matrix functions $f(z) = \int_{t_0}^{\infty} (z + t)^{-1}\,\mathrm{d}\mu(t)$.
- `bubnovGalerkinShiftedSol`, `bubnovGalerkinShiftedRes`, `obliqueProjector`,
  `bubnovGalerkinReduced`, `bubnovGalerkinApprox`, `augmentedFOMApprox`,
  `stieltjesAugmentedFOMApprox`: Bubnov--Galerkin and augmented FOM approximants.
- `sketchedFOMApprox`, `whitenedSketchedFOMApprox`, `sketchedGMRESTypeApprox`,
  `stabilizedSketchedFOMApprox`, `stabilizedSketchedGMRESTypeApprox`:
  sketched, whitened, and truncated-SVD-stabilized FOM and GMRES-type approximants.
- `stieltjesKappa`, `stieltjesRateC`, `stieltjesAlpha`, `stieltjesAlphaCont`:
  spectral condition-number and Chebyshev convergence-rate functions.

## Source correspondence

- `main.tex` (`arXiv:2308.02290`):
  - Section 2 (`\label{sec:subs}`), `\label{eq:afom}` (`main.tex:218`), `main.tex:222`,
    `\label{eq:fm}` (`main.tex:254`), `main.tex:257`: `bubnovGalerkinShiftedSol`,
    `bubnovGalerkinShiftedRes`, `obliqueProjector`, `bubnovGalerkinReduced`,
    `bubnovGalerkinApprox`.
  - Section 2.1, `\label{eq:afom2}` (`main.tex:275`): `augmentedFOMApprox`.
  - Section 2.2 (`main.tex:339`, `main.tex:344`, `main.tex:374`--`381`): `stieltjesFun`,
    `stieltjesMatrixFun`, `stieltjesAugmentedFOMApprox`, `stieltjesKappa`, `stieltjesRateC`,
    `stieltjesAlpha`.
  - Section 3 (`\label{sec:sketch}`), `\label{eq:afom2sketch}` (`main.tex:430`),
    `\label{eq:afom2sketchwhite}` (`main.tex:435`), `\label{eq:sgmres}` (`main.tex:444`):
    `sketchedFOMApprox`, `whitenedSketchedFOMApprox`, `sketchedGMRESTypeApprox`.
  - Section 4.1 (`\label{sec:stabilized_sRR}`), `\label{eq:afom2sketchwhitestab}` (`main.tex:515`),
    Remark (`main.tex:533`): `stabilizedSketchedFOMApprox`, `stabilizedSketchedGMRESTypeApprox`.
-/

public section

namespace Papers.arxiv_2308_02290

open Complex Matrix MeasureTheory TauCeti TauCeti.Contour TauCeti.HolomorphicFunctions
open TopologicalSpace
open scoped Matrix Real ComplexOrder

section HoloMatrixFun

open scoped Matrix.Norms.L2Operator in
/-- Holomorphic functional calculus applied to a square complex matrix `M : Matrix d d ℂ` on an
open neighborhood `U` of `spectrum ℂ M`, using the canonical `TauCeti.holomorphicCalculusOn`
endowed with the spectral `ℓ²` operator norm on `Matrix d d ℂ`. -/
noncomputable def holoMatrixFun {d : Type*} [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (M : Matrix d d ℂ) (hM : spectrum ℂ M ⊆ U) : Matrix d d ℂ :=
  TauCeti.holomorphicCalculusOn M U hM f

open scoped Matrix.Norms.L2Operator in
/-- Definitional expansion of `holoMatrixFun` under `Matrix.Norms.L2Operator`. -/
theorem holoMatrixFun_def {d : Type*} [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (M : Matrix d d ℂ) (hM : spectrum ℂ M ⊆ U) :
    holoMatrixFun U f M hM = TauCeti.holomorphicCalculusOn M U hM f := by rfl

open scoped Matrix.Norms.L2Operator in
/-- Contour integral representation of `holoMatrixFun` along any admissible cycle `Γ`. -/
theorem holoMatrixFun_eq_integral {d : Type*} [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (M : Matrix d d ℂ) (hM : spectrum ℂ M ⊆ U)
    (Γ : Cycle) (hΓ : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ M))
    (hn : Γ.IsNullHomologous (U : Set ℂ))
    (hw : ∀ z ∈ spectrum ℂ M, Cycle.windingNumber z Γ = 1) :
    holoMatrixFun U f M hM =
      (2 * π * I)⁻¹ • Cycle.integral (fun z ↦ extend f z • resolvent M z) Γ :=
  TauCeti.holomorphicCalculusOn_eq_integral M U hM f Γ hΓ hn hw

/-- `holoMatrixFun` agrees with polynomial evaluation `Polynomial.aeval`. -/
@[simp]
theorem holoMatrixFun_polynomial {d : Type*} [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (M : Matrix d d ℂ) (hM : spectrum ℂ M ⊆ U) (p : Polynomial ℂ) :
    holoMatrixFun U (of U (fun z ↦ p.eval z) p.differentiable.differentiableOn) M hM =
      Polynomial.aeval M p := by
  open scoped Matrix.Norms.L2Operator in
  exact TauCeti.holomorphicCalculusOn_polynomial M U hM p

/-- `holoMatrixFun` sends the coordinate function `id` to `M`. -/
@[simp]
theorem holoMatrixFun_id {d : Type*} [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (M : Matrix d d ℂ) (hM : spectrum ℂ M ⊆ U) :
    holoMatrixFun U (of U id differentiableOn_id) M hM = M := by
  open scoped Matrix.Norms.L2Operator in
  exact TauCeti.holomorphicCalculusOn_id M U hM

/-- `holoMatrixFun` preserves addition of holomorphic functions. -/
theorem holoMatrixFun_add {d : Type*} [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f g : holomorphicFunctions U)
    (M : Matrix d d ℂ) (hM : spectrum ℂ M ⊆ U) :
    holoMatrixFun U (f + g) M hM = holoMatrixFun U f M hM + holoMatrixFun U g M hM := by
  open scoped Matrix.Norms.L2Operator in
  exact map_add (TauCeti.holomorphicCalculusOn M U hM) f g

/-- `holoMatrixFun` preserves multiplication of holomorphic functions. -/
theorem holoMatrixFun_mul {d : Type*} [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f g : holomorphicFunctions U)
    (M : Matrix d d ℂ) (hM : spectrum ℂ M ⊆ U) :
    holoMatrixFun U (f * g) M hM = holoMatrixFun U f M hM * holoMatrixFun U g M hM := by
  open scoped Matrix.Norms.L2Operator in
  exact map_mul (TauCeti.holomorphicCalculusOn M U hM) f g

/-- `holoMatrixFun` is independent of the proof of `spectrum ℂ M ⊆ U`. -/
theorem holoMatrixFun_congr_matrix {d : Type*} [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    {M₁ M₂ : Matrix d d ℂ} (hEq : M₁ = M₂)
    (hM₁ : spectrum ℂ M₁ ⊆ U) (hM₂ : spectrum ℂ M₂ ⊆ U) :
    holoMatrixFun U f M₁ hM₁ = holoMatrixFun U f M₂ hM₂ := by
  subst hEq; rfl

/-- For an invertible matrix `R`, conjugation `R⁻¹ * M * R` has the same spectrum as `M`. -/
theorem spectrum_inv_mul_mul_eq {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) {R : Matrix d d ℂ} (hR : IsUnit R) :
    spectrum ℂ (R⁻¹ * M * R) = spectrum ℂ M := by
  have hdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR
  ext z
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hconj : z • (1 : Matrix d d ℂ) - R⁻¹ * M * R = R⁻¹ * (z • 1 - M) * R := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      nonsing_inv_mul R hdet]
  rw [hconj]
  have hRinv : IsUnit R⁻¹ := (Matrix.isUnit_iff_isUnit_det R⁻¹).mpr (by
    rw [det_nonsing_inv]; exact hdet.ringInverse)
  refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ (hRinv.mul h).mul hR⟩
  have h1 : IsUnit (R * (R⁻¹ * (z • (1 : Matrix d d ℂ) - M) * R) * R⁻¹) := (hR.mul h).mul hRinv
  have heq : R * (R⁻¹ * (z • (1 : Matrix d d ℂ) - M) * R) * R⁻¹ = z • 1 - M := by
    calc R * (R⁻¹ * (z • (1 : Matrix d d ℂ) - M) * R) * R⁻¹
        = (R * R⁻¹) * (z • 1 - M) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = z • 1 - M := by rw [mul_nonsing_inv R hdet, Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at h1

/-- For an invertible matrix `R`, conjugation `R * M * R⁻¹` has the same spectrum as `M`. -/
theorem spectrum_mul_mul_inv_eq {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) {R : Matrix d d ℂ} (hR : IsUnit R) :
    spectrum ℂ (R * M * R⁻¹) = spectrum ℂ M := by
  have hdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR
  have hRinv : IsUnit R⁻¹ := (Matrix.isUnit_iff_isUnit_det R⁻¹).mpr (by
    rw [det_nonsing_inv]; exact hdet.ringInverse)
  have hinv_inv : R⁻¹⁻¹ = R := Matrix.nonsing_inv_nonsing_inv R hdet
  simpa [hinv_inv] using spectrum_inv_mul_mul_eq M hRinv

/-- **Intertwining property of `holoMatrixFun`**: if `M₁ * T = T * M₂` for a rectangular complex
matrix `T : Matrix d₁ d₂ ℂ`, then `f(M₁) * T = T * f(M₂)` for every holomorphic function `f` on an
open neighborhood `U` of `spectrum ℂ M₁ ∪ spectrum ℂ M₂`. -/
theorem holoMatrixFun_intertwine {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    {M₁ : Matrix d₁ d₁ ℂ} {M₂ : Matrix d₂ d₂ ℂ} {T : Matrix d₁ d₂ ℂ}
    (hM₁ : spectrum ℂ M₁ ⊆ U) (hM₂ : spectrum ℂ M₂ ⊆ U)
    (hT : M₁ * T = T * M₂) :
    holoMatrixFun U f M₁ hM₁ * T = T * holoMatrixFun U f M₂ hM₂ := by
  open scoped Matrix.Norms.L2Operator in
  have hK_compact : IsCompact (spectrum ℂ M₁ ∪ spectrum ℂ M₂) :=
    (spectrum.isCompact M₁).union (spectrum.isCompact M₂)
  have hK_sub : spectrum ℂ M₁ ∪ spectrum ℂ M₂ ⊆ (U : Set ℂ) := Set.union_subset hM₁ hM₂
  obtain ⟨Γ, hΓ, hn, hw⟩ := hK_compact.exists_cycle_windingNumber_eq_one U.isOpen hK_sub
  have hΓ₁ : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ M₁) :=
    Cycle.isIn_iff.mpr fun z hz ↦
      ⟨(Cycle.isIn_iff.mp hΓ hz).1, fun h ↦ (Cycle.isIn_iff.mp hΓ hz).2 (Or.inl h)⟩
  have hΓ₂ : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ M₂) :=
    Cycle.isIn_iff.mpr fun z hz ↦
      ⟨(Cycle.isIn_iff.mp hΓ hz).1, fun h ↦ (Cycle.isIn_iff.mp hΓ hz).2 (Or.inr h)⟩
  have hw₁ : ∀ z ∈ spectrum ℂ M₁, Cycle.windingNumber z Γ = 1 :=
    fun z hz ↦ hw z (Or.inl hz)
  have hw₂ : ∀ z ∈ spectrum ℂ M₂, Cycle.windingNumber z Γ = 1 :=
    fun z hz ↦ hw z (Or.inr hz)
  rw [holoMatrixFun_eq_integral U f M₁ hM₁ Γ hΓ₁ hn hw₁,
    holoMatrixFun_eq_integral U f M₂ hM₂ Γ hΓ₂ hn hw₂,
    Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  let L₁ : Matrix d₁ d₁ ℂ →L[ℂ] Matrix d₁ d₂ ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X * T
        map_add' := fun X Y ↦ Matrix.add_mul X Y T
        map_smul' := fun c X ↦ Matrix.smul_mul c X T }
  let L₂ : Matrix d₂ d₂ ℂ →L[ℂ] Matrix d₁ d₂ ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Y ↦ T * Y
        map_add' := fun X Y ↦ Matrix.mul_add T X Y
        map_smul' := fun c X ↦ Matrix.mul_smul T c X }
  have hcont₁ : ContinuousOn (fun z ↦ extend f z • resolvent M₁ z) (Cycle.trace Γ) :=
    ((differentiableOn_extend f).continuousOn.mono
      (fun _ hz ↦ (Cycle.isIn_iff.mp hΓ₁ hz).1)).smul
      (Cycle.continuousOn_resolvent
        (Cycle.isIn_iff.mpr fun _ hz ↦ spectrum.notMem_iff.mp (Cycle.isIn_iff.mp hΓ₁ hz).2))
  have hcont₂ : ContinuousOn (fun z ↦ extend f z • resolvent M₂ z) (Cycle.trace Γ) :=
    ((differentiableOn_extend f).continuousOn.mono
      (fun _ hz ↦ (Cycle.isIn_iff.mp hΓ₂ hz).1)).smul
      (Cycle.continuousOn_resolvent
        (Cycle.isIn_iff.mpr fun _ hz ↦ spectrum.notMem_iff.mp (Cycle.isIn_iff.mp hΓ₂ hz).2))
  have hcomm₁ : L₁ (Cycle.integral (fun z ↦ extend f z • resolvent M₁ z) Γ) =
      Cycle.integral (fun z ↦ L₁ (extend f z • resolvent M₁ z)) Γ :=
    (Cycle.integral_comp_comm
      (fun γ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont₁ hγ) L₁).symm
  have hcomm₂ : L₂ (Cycle.integral (fun z ↦ extend f z • resolvent M₂ z) Γ) =
      Cycle.integral (fun z ↦ L₂ (extend f z • resolvent M₂ z)) Γ :=
    (Cycle.integral_comp_comm
      (fun γ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont₂ hγ) L₂).symm
  change L₁ (Cycle.integral (fun z ↦ extend f z • resolvent M₁ z) Γ) =
    L₂ (Cycle.integral (fun z ↦ extend f z • resolvent M₂ z) Γ)
  rw [hcomm₁, hcomm₂]
  apply Cycle.integral_congr
  intro z hz
  have hres₁ : z ∈ resolventSet ℂ M₁ :=
    spectrum.notMem_iff.mp (Cycle.isIn_iff.mp hΓ₁ hz).2
  have hres₂ : z ∈ resolventSet ℂ M₂ :=
    spectrum.notMem_iff.mp (Cycle.isIn_iff.mp hΓ₂ hz).2
  change (extend f z • resolvent M₁ z) * T = T * (extend f z • resolvent M₂ z)
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  have hmul₁ : resolvent M₁ z * (algebraMap ℂ (Matrix d₁ d₁ ℂ) z - M₁) = 1 :=
    Ring.inverse_mul_cancel _ hres₁
  have hmul₂ : (algebraMap ℂ (Matrix d₂ d₂ ℂ) z - M₂) * resolvent M₂ z = 1 :=
    Ring.mul_inverse_cancel _ hres₂
  have hshift : (algebraMap ℂ (Matrix d₁ d₁ ℂ) z - M₁) * T =
      T * (algebraMap ℂ (Matrix d₂ d₂ ℂ) z - M₂) := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hT]
  calc resolvent M₁ z * T
      = resolvent M₁ z * (T * (1 : Matrix d₂ d₂ ℂ)) := by rw [Matrix.mul_one]
    _ = resolvent M₁ z * (T * ((algebraMap ℂ (Matrix d₂ d₂ ℂ) z - M₂) * resolvent M₂ z)) := by
        rw [hmul₂]
    _ = resolvent M₁ z * ((T * (algebraMap ℂ (Matrix d₂ d₂ ℂ) z - M₂)) * resolvent M₂ z) := by
        rw [Matrix.mul_assoc]
    _ = resolvent M₁ z * (((algebraMap ℂ (Matrix d₁ d₁ ℂ) z - M₁) * T) * resolvent M₂ z) := by
        rw [← hshift]
    _ = (resolvent M₁ z * (algebraMap ℂ (Matrix d₁ d₁ ℂ) z - M₁)) * (T * resolvent M₂ z) := by
        simp only [Matrix.mul_assoc]
    _ = T * resolvent M₂ z := by rw [hmul₁, Matrix.one_mul]

/-- **Similarity invariance of `holoMatrixFun`**: for an invertible matrix `R`,
$f(R^{-1} M R) = R^{-1} f(M) R$. -/
theorem holoMatrixFun_conj {d : Type*} [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (M : Matrix d d ℂ) {R : Matrix d d ℂ} (hR : IsUnit R)
    (hM : spectrum ℂ M ⊆ U)
    (hMR : spectrum ℂ (R⁻¹ * M * R) ⊆ U := by rwa [spectrum_inv_mul_mul_eq M hR]) :
    holoMatrixFun U f (R⁻¹ * M * R) hMR = R⁻¹ * holoMatrixFun U f M hM * R := by
  have hdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR
  have hT : (R⁻¹ * M * R) * R⁻¹ = R⁻¹ * M := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv R hdet, Matrix.mul_one]
  have hint := holoMatrixFun_intertwine U f hMR hM hT
  calc holoMatrixFun U f (R⁻¹ * M * R) hMR
      = holoMatrixFun U f (R⁻¹ * M * R) hMR * (R⁻¹ * R) := by
          rw [nonsing_inv_mul R hdet, Matrix.mul_one]
    _ = (holoMatrixFun U f (R⁻¹ * M * R) hMR * R⁻¹) * R := (Matrix.mul_assoc _ R⁻¹ R).symm
    _ = (R⁻¹ * holoMatrixFun U f M hM) * R := by rw [hint]
    _ = R⁻¹ * holoMatrixFun U f M hM * R := rfl

/-- Similarity invariance in the form $f(R M R^{-1}) = R f(M) R^{-1}$ for invertible `R`. -/
theorem holoMatrixFun_conj' {d : Type*} [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (M : Matrix d d ℂ) {R : Matrix d d ℂ} (hR : IsUnit R)
    (hM : spectrum ℂ M ⊆ U)
    (hMR : spectrum ℂ (R * M * R⁻¹) ⊆ U := by rwa [spectrum_mul_mul_inv_eq M hR]) :
    holoMatrixFun U f (R * M * R⁻¹) hMR = R * holoMatrixFun U f M hM * R⁻¹ := by
  have hdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR
  have hT : (R * M * R⁻¹) * R = R * M := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul R hdet, Matrix.mul_one]
  have hint := holoMatrixFun_intertwine U f hMR hM hT
  calc holoMatrixFun U f (R * M * R⁻¹) hMR
      = holoMatrixFun U f (R * M * R⁻¹) hMR * (R * R⁻¹) := by
          rw [mul_nonsing_inv R hdet, Matrix.mul_one]
    _ = (holoMatrixFun U f (R * M * R⁻¹) hMR * R) * R⁻¹ := (Matrix.mul_assoc _ R R⁻¹).symm
    _ = (R * holoMatrixFun U f M hM) * R⁻¹ := by rw [hint]
    _ = R * holoMatrixFun U f M hM * R⁻¹ := rfl

end HoloMatrixFun

section StieltjesDefs

/-- Scalar Stieltjes function $f(z) = \int_{t_0}^{\infty} (z + t)^{-1}\,\mathrm{d}\mu(t)$. -/
noncomputable def stieltjesFun (μ : Measure ℝ) (t₀ : ℝ) (z : ℝ) : ℝ :=
  ∫ t in Set.Ici t₀, (z + t)⁻¹ ∂μ

/-- Definitional expansion of `stieltjesFun`. -/
theorem stieltjesFun_def (μ : Measure ℝ) (t₀ : ℝ) (z : ℝ) :
    stieltjesFun μ t₀ z = ∫ t in Set.Ici t₀, (z + t)⁻¹ ∂μ := by rfl

open scoped Matrix.Norms.L2Operator in
/-- Matrix Stieltjes function $f(M) = \int_{t_0}^{\infty} (M + t I)^{-1}\,\mathrm{d}\mu(t)$
defined as a Bochner integral in `Matrix d d ℂ` endowed with the `ℓ²` operator norm. -/
noncomputable def stieltjesMatrixFun {d : Type*} [Fintype d] [DecidableEq d]
    (μ : Measure ℝ) (t₀ : ℝ) (M : Matrix d d ℂ) : Matrix d d ℂ :=
  ∫ t in Set.Ici t₀, (M + (t : ℂ) • (1 : Matrix d d ℂ))⁻¹ ∂μ

open scoped Matrix.Norms.L2Operator in
/-- Definitional expansion of `stieltjesMatrixFun` under `Matrix.Norms.L2Operator`. -/
theorem stieltjesMatrixFun_def {d : Type*} [Fintype d] [DecidableEq d]
    (μ : Measure ℝ) (t₀ : ℝ) (M : Matrix d d ℂ) :
    stieltjesMatrixFun μ t₀ M =
      ∫ t in Set.Ici t₀, (M + (t : ℂ) • (1 : Matrix d d ℂ))⁻¹ ∂μ := by rfl

open scoped Matrix.Norms.L2Operator in
/-- Applying `stieltjesMatrixFun μ t₀ M` to a vector commutes with Bochner integration. -/
theorem stieltjesMatrixFun_mulVec {d : Type*} [Fintype d] [DecidableEq d]
    (μ : Measure ℝ) (t₀ : ℝ) (M : Matrix d d ℂ)
    (hint : IntegrableOn (fun t : ℝ ↦ (M + (t : ℂ) • (1 : Matrix d d ℂ))⁻¹) (Set.Ici t₀) μ)
    (v : EuclideanSpace ℂ d) :
    (stieltjesMatrixFun μ t₀ M).toEuclideanLin v =
      ∫ t in Set.Ici t₀, (M + (t : ℂ) • (1 : Matrix d d ℂ))⁻¹.toEuclideanLin v ∂μ := by
  let L : Matrix d d ℂ →L[ℝ] EuclideanSpace ℂ d :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X.toEuclideanLin v
        map_add' := fun X Y ↦ by simp
        map_smul' := fun r X ↦ by
          change ((r : ℂ) • X).toEuclideanLin v = r • X.toEuclideanLin v
          ext i
          change (((r : ℂ) • X) *ᵥ v.ofLp) i = (r : ℂ) * (X *ᵥ v.ofLp) i
          simp [Matrix.smul_mulVec] }
  simpa [L, stieltjesMatrixFun_def] using (L.integral_comp_comm hint).symm

open scoped Matrix.Norms.L2Operator in
/-- Left and right multiplication by matrices commutes with `stieltjesMatrixFun`. -/
theorem mul_stieltjesMatrixFun_mulVec {N d : Type*} [Fintype N]
    [Fintype d] [DecidableEq d]
    (μ : Measure ℝ) (t₀ : ℝ) (V : Matrix N d ℂ) (M : Matrix d d ℂ) (y : EuclideanSpace ℂ d)
    (hint : IntegrableOn (fun t : ℝ ↦ (M + (t : ℂ) • (1 : Matrix d d ℂ))⁻¹) (Set.Ici t₀) μ) :
    V.toEuclideanLin ((stieltjesMatrixFun μ t₀ M).toEuclideanLin y) =
      ∫ t in Set.Ici t₀,
        V.toEuclideanLin ((M + (t : ℂ) • (1 : Matrix d d ℂ))⁻¹.toEuclideanLin y) ∂μ := by
  classical
  let L : Matrix d d ℂ →L[ℝ] EuclideanSpace ℂ N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ V.toEuclideanLin (X.toEuclideanLin y)
        map_add' := fun X Y ↦ by simp
        map_smul' := fun r X ↦ by
          change V.toEuclideanLin (((r : ℂ) • X).toEuclideanLin y) =
            r • V.toEuclideanLin (X.toEuclideanLin y)
          have h : ((r : ℂ) • X).toEuclideanLin y = (r : ℂ) • X.toEuclideanLin y := by
            ext i
            change (((r : ℂ) • X) *ᵥ y.ofLp) i = (r : ℂ) * (X *ᵥ y.ofLp) i
            simp [Matrix.smul_mulVec]
          rw [h, map_smul]; rfl }
  simpa [L, stieltjesMatrixFun_def] using (L.integral_comp_comm hint).symm

end StieltjesDefs

section ApproximantDefs

/-- Bubnov--Galerkin shifted linear system approximant
$\mathbf{x}_m(\sigma) := \mathbf{V}_m [\mathbf{W}_m^* (\sigma I - A) \mathbf{V}_m]^{-1}
\mathbf{W}_m^* \mathbf{b}$ (`eq:afom`). -/
noncomputable def bubnovGalerkinShiftedSol {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ) :
    EuclideanSpace ℂ N :=
  (V * (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V)⁻¹ * Wᴴ).toEuclideanLin b

/-- Definitional expansion of `bubnovGalerkinShiftedSol`. -/
theorem bubnovGalerkinShiftedSol_def {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ) :
    bubnovGalerkinShiftedSol A V W b σ =
      (V * (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V)⁻¹ * Wᴴ).toEuclideanLin b := by rfl

/-- Residual $\mathbf{r}_m(\sigma) := \mathbf{b} - (\sigma I - A) \mathbf{x}_m(\sigma)$ of the
Bubnov--Galerkin shifted linear system approximant. -/
noncomputable def bubnovGalerkinShiftedRes {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ) :
    EuclideanSpace ℂ N :=
  b - (σ • (1 : Matrix N N ℂ) - A).toEuclideanLin (bubnovGalerkinShiftedSol A V W b σ)

/-- Definitional expansion of `bubnovGalerkinShiftedRes`. -/
theorem bubnovGalerkinShiftedRes_def {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ) :
    bubnovGalerkinShiftedRes A V W b σ =
      b - (σ • (1 : Matrix N N ℂ) - A).toEuclideanLin (bubnovGalerkinShiftedSol A V W b σ) := by
  rfl

/-- Oblique projector $\mathbf{V}_m (\mathbf{W}_m^* \mathbf{V}_m)^{-1} \mathbf{W}_m^*$ onto
$\mathrm{span}(\mathbf{V}_m)$ along $\mathrm{span}(\mathbf{W}_m)^{\perp}$. -/
noncomputable def obliqueProjector {N d : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    (V W : Matrix N d ℂ) : Matrix N N ℂ :=
  V * (Wᴴ * V)⁻¹ * Wᴴ

/-- Definitional expansion of `obliqueProjector`. -/
theorem obliqueProjector_def {N d : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    (V W : Matrix N d ℂ) :
    obliqueProjector V W = V * (Wᴴ * V)⁻¹ * Wᴴ := by rfl

/-- Reduced matrix $(\mathbf{W}_m^* \mathbf{V}_m)^{-1} \mathbf{W}_m^* A \mathbf{V}_m$ of the
Bubnov--Galerkin projection. -/
noncomputable def bubnovGalerkinReduced {N d : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) : Matrix d d ℂ :=
  (Wᴴ * V)⁻¹ * Wᴴ * A * V

/-- Definitional expansion of `bubnovGalerkinReduced`. -/
theorem bubnovGalerkinReduced_def {N d : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) :
    bubnovGalerkinReduced A V W = (Wᴴ * V)⁻¹ * Wᴴ * A * V := by rfl

/-- Closed-form Bubnov--Galerkin approximant
$\mathbf{f}_m := \mathbf{V}_m f\big((\mathbf{W}_m^* \mathbf{V}_m)^{-1} \mathbf{W}_m^* A
\mathbf{V}_m\big) (\mathbf{W}_m^* \mathbf{V}_m)^{-1} \mathbf{W}_m^* \mathbf{b}$ (`eq:fm`). -/
noncomputable def bubnovGalerkinApprox {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (bubnovGalerkinReduced A V W) ⊆ U) : EuclideanSpace ℂ N :=
  (V * holoMatrixFun U f (bubnovGalerkinReduced A V W) hspec * (Wᴴ * V)⁻¹ * Wᴴ).toEuclideanLin b

/-- Definitional expansion of `bubnovGalerkinApprox`. -/
theorem bubnovGalerkinApprox_def {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (bubnovGalerkinReduced A V W) ⊆ U) :
    bubnovGalerkinApprox U f A V W b hspec =
      (V * holoMatrixFun U f (bubnovGalerkinReduced A V W) hspec * (Wᴴ * V)⁻¹ * Wᴴ).toEuclideanLin
        b := by rfl

/-- Closed-form augmented FOM approximant
$\mathbf{f}_m := \mathbf{V}_m f(\mathbf{V}_m^\dagger A \mathbf{V}_m) \mathbf{V}_m^\dagger
\mathbf{b}$ (`eq:afom2`) for holomorphic matrix functions. -/
noncomputable def augmentedFOMApprox {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (V.pinv * A * V) ⊆ U) : EuclideanSpace ℂ N :=
  (V * holoMatrixFun U f (V.pinv * A * V) hspec * V.pinv).toEuclideanLin b

/-- Definitional expansion of `augmentedFOMApprox`. -/
theorem augmentedFOMApprox_def {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (V.pinv * A * V) ⊆ U) :
    augmentedFOMApprox U f A V b hspec =
      (V * holoMatrixFun U f (V.pinv * A * V) hspec * V.pinv).toEuclideanLin b := by rfl

/-- Closed-form augmented FOM approximant
$\mathbf{f}_m = \mathbf{V}_m f(\mathbf{V}_m^\dagger A \mathbf{V}_m) \mathbf{V}_m^\dagger
\mathbf{b}$ (`eq:afom2`) evaluated on a Stieltjes function $f(z) = \int_{t_0}^\infty (z + t)^{-1}
\,\mathrm{d}\mu(t)$. -/
noncomputable def stieltjesAugmentedFOMApprox {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (μ : Measure ℝ) (t₀ : ℝ)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (b : EuclideanSpace ℂ N) : EuclideanSpace ℂ N :=
  (V * stieltjesMatrixFun μ t₀ (V.pinv * A * V) * V.pinv).toEuclideanLin b

/-- Definitional expansion of `stieltjesAugmentedFOMApprox`. -/
theorem stieltjesAugmentedFOMApprox_def {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (μ : Measure ℝ) (t₀ : ℝ)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (b : EuclideanSpace ℂ N) :
    stieltjesAugmentedFOMApprox μ t₀ A V b =
      (V * stieltjesMatrixFun μ t₀ (V.pinv * A * V) * V.pinv).toEuclideanLin b := by rfl

/-- Shifted augmented FOM approximant
$\mathbf{x}_m(t) := \mathbf{V}_m (\mathbf{V}_m^\dagger A \mathbf{V}_m + t I)^{-1}
\mathbf{V}_m^\dagger \mathbf{b}$ for $t \ge 0$. -/
noncomputable def shiftedAugmentedFOMSol {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (t : ℝ) :
    EuclideanSpace ℂ N :=
  (V * (V.pinv * A * V + (t : ℂ) • (1 : Matrix d d ℂ))⁻¹ * V.pinv).toEuclideanLin b

/-- Definitional expansion of `shiftedAugmentedFOMSol`. -/
theorem shiftedAugmentedFOMSol_def {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (t : ℝ) :
    shiftedAugmentedFOMSol A V b t =
      (V * (V.pinv * A * V + (t : ℂ) • (1 : Matrix d d ℂ))⁻¹ * V.pinv).toEuclideanLin b := by rfl

/-- Sketched augmented FOM approximant
$\widehat{\mathbf{f}}_m := \mathbf{V}_m f\big((S\mathbf{V}_m)^\dagger (S A \mathbf{V}_m)\big)
(S\mathbf{V}_m)^\dagger S \mathbf{b}$ (`eq:afom2sketch`). -/
noncomputable def sketchedFOMApprox {N d s : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ ((S * V).pinv * (S * A * V)) ⊆ U) : EuclideanSpace ℂ N :=
  (V * holoMatrixFun U f ((S * V).pinv * (S * A * V)) hspec * (S * V).pinv * S).toEuclideanLin b

/-- Definitional expansion of `sketchedFOMApprox`. -/
theorem sketchedFOMApprox_def {N d s : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ ((S * V).pinv * (S * A * V)) ⊆ U) :
    sketchedFOMApprox U f A V S b hspec =
      (V * holoMatrixFun U f ((S * V).pinv * (S * A * V)) hspec * (S * V).pinv * S).toEuclideanLin
        b := by rfl

/-- Whitened sketched FOM approximant
$\widehat{\mathbf{f}}_m = \mathbf{V}_m \big(R_m^{-1} f(Q_m^* (S A \mathbf{V}_m) R_m^{-1})
Q_m^* S \mathbf{b}\big)$ (`eq:afom2sketchwhite`) using a thin QR factorization
$S \mathbf{V}_m = Q_m R_m$. -/
noncomputable def whitenedSketchedFOMApprox {N d s : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (Q : Matrix s d ℂ) (R : Matrix d d ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (Qᴴ * (S * A * V) * R⁻¹) ⊆ U) : EuclideanSpace ℂ N :=
  (V * (R⁻¹ * holoMatrixFun U f (Qᴴ * (S * A * V) * R⁻¹) hspec * Qᴴ * S)).toEuclideanLin b

/-- Definitional expansion of `whitenedSketchedFOMApprox`. -/
theorem whitenedSketchedFOMApprox_def {N d s : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (Q : Matrix s d ℂ) (R : Matrix d d ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (Qᴴ * (S * A * V) * R⁻¹) ⊆ U) :
    whitenedSketchedFOMApprox U f A V S Q R b hspec =
      (V * (R⁻¹ * holoMatrixFun U f (Qᴴ * (S * A * V) * R⁻¹) hspec * Qᴴ * S)).toEuclideanLin
        b := by rfl

/-- Sketched GMRES-type approximant
$\widetilde{\mathbf{f}}_m = \mathbf{V}_m f\big([(S\mathbf{W}_m)^* S\mathbf{V}_m]^{-1}
(S\mathbf{W}_m)^* S\mathbf{W}_m\big) [(S\mathbf{W}_m)^* S\mathbf{V}_m]^{-1}
(S\mathbf{W}_m)^* S\mathbf{b}$ (`eq:sgmres`) for $\mathbf{W}_m = A \mathbf{V}_m$. -/
noncomputable def sketchedGMRESTypeApprox {N d s : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (V W : Matrix N d ℂ) (S : Matrix s N ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) ⊆ U) :
    EuclideanSpace ℂ N :=
  (V * holoMatrixFun U f (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) hspec *
    ((S * W)ᴴ * (S * V))⁻¹ * (S * W)ᴴ * S).toEuclideanLin b

/-- Definitional expansion of `sketchedGMRESTypeApprox`. -/
theorem sketchedGMRESTypeApprox_def {N d s : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (V W : Matrix N d ℂ) (S : Matrix s N ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) ⊆ U) :
    sketchedGMRESTypeApprox U f V W S b hspec =
      (V * holoMatrixFun U f (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) hspec *
        ((S * W)ᴴ * (S * V))⁻¹ * (S * W)ᴴ * S).toEuclideanLin b := by rfl

/-- Stabilized sketched FOM approximant
$\widehat{\mathbf{f}}_m^{\mathrm{stab}} = \mathbf{V}_m \big(J_\ell \Sigma_\ell^{-1}
f(L_\ell^* (S A \mathbf{V}_m) J_\ell \Sigma_\ell^{-1}) L_\ell^* (S\mathbf{b})\big)$
(`eq:afom2sketchwhitestab`) using truncated SVD factors $(L_\ell, \Sigma_\ell, J_\ell)$. -/
noncomputable def stabilizedSketchedFOMApprox {N d s ℓ : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [Fintype s] [Fintype ℓ] [DecidableEq ℓ]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (L : Matrix s ℓ ℂ) (Sig : Matrix ℓ ℓ ℂ) (J : Matrix d ℓ ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (Lᴴ * (S * A * V) * J * Sig⁻¹) ⊆ U) : EuclideanSpace ℂ N :=
  (V * (J * Sig⁻¹ * holoMatrixFun U f (Lᴴ * (S * A * V) * J * Sig⁻¹) hspec * Lᴴ *
    S)).toEuclideanLin b

/-- Definitional expansion of `stabilizedSketchedFOMApprox`. -/
theorem stabilizedSketchedFOMApprox_def {N d s ℓ : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [Fintype s] [Fintype ℓ] [DecidableEq ℓ]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (L : Matrix s ℓ ℂ) (Sig : Matrix ℓ ℓ ℂ) (J : Matrix d ℓ ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (Lᴴ * (S * A * V) * J * Sig⁻¹) ⊆ U) :
    stabilizedSketchedFOMApprox U f A V S L Sig J b hspec =
      (V * (J * Sig⁻¹ * holoMatrixFun U f (Lᴴ * (S * A * V) * J * Sig⁻¹) hspec * Lᴴ *
        S)).toEuclideanLin b := by rfl

/-- Stabilized sketched GMRES-type approximant
$\widetilde{\mathbf{f}}_m^{\mathrm{stab}} = \mathbf{V}_m \big(J_\ell
f([L_\ell^* S \mathbf{V}_m J_\ell]^{-1} \Sigma_\ell) [L_\ell^* S \mathbf{V}_m J_\ell]^{-1}
L_\ell^* (S\mathbf{b})\big)$ from Remark 4.1 (`main.tex:533`). -/
noncomputable def stabilizedSketchedGMRESTypeApprox {N d s ℓ : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [Fintype s] [Fintype ℓ] [DecidableEq ℓ]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (L : Matrix s ℓ ℂ) (Sig : Matrix ℓ ℓ ℂ) (J : Matrix d ℓ ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ ((Lᴴ * S * V * J)⁻¹ * Sig) ⊆ U) : EuclideanSpace ℂ N :=
  (V * (J * holoMatrixFun U f ((Lᴴ * S * V * J)⁻¹ * Sig) hspec * (Lᴴ * S * V * J)⁻¹ * Lᴴ *
    S)).toEuclideanLin b

/-- Definitional expansion of `stabilizedSketchedGMRESTypeApprox`. -/
theorem stabilizedSketchedGMRESTypeApprox_def {N d s ℓ : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [Fintype s] [Fintype ℓ] [DecidableEq ℓ]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (L : Matrix s ℓ ℂ) (Sig : Matrix ℓ ℓ ℂ) (J : Matrix d ℓ ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ ((Lᴴ * S * V * J)⁻¹ * Sig) ⊆ U) :
    stabilizedSketchedGMRESTypeApprox U f V S L Sig J b hspec =
      (V * (J * holoMatrixFun U f ((Lᴴ * S * V * J)⁻¹ * Sig) hspec * (Lᴴ * S * V * J)⁻¹ * Lᴴ *
        S)).toEuclideanLin b := by rfl

end ApproximantDefs

section ConvergenceRateDefs

/-- Shifted condition number $\kappa(t) := (\lambda_{\max} + t) / (\lambda_{\min} + t)$. -/
noncomputable def stieltjesKappa (lamMin lamMax t : ℝ) : ℝ :=
  (lamMax + t) / (lamMin + t)

/-- Definitional expansion of `stieltjesKappa`. -/
theorem stieltjesKappa_def (lamMin lamMax t : ℝ) :
    stieltjesKappa lamMin lamMax t = (lamMax + t) / (lamMin + t) := by rfl

/-- Chebyshev contraction factor $c(t) := (\sqrt{\kappa(t)} - 1) / (\sqrt{\kappa(t)} + 1)$. -/
noncomputable def stieltjesRateC (lamMin lamMax t : ℝ) : ℝ :=
  (Real.sqrt (stieltjesKappa lamMin lamMax t) - 1) /
    (Real.sqrt (stieltjesKappa lamMin lamMax t) + 1)

/-- Definitional expansion of `stieltjesRateC`. -/
theorem stieltjesRateC_def (lamMin lamMax t : ℝ) :
    stieltjesRateC lamMin lamMax t =
      (Real.sqrt (stieltjesKappa lamMin lamMax t) - 1) /
        (Real.sqrt (stieltjesKappa lamMin lamMax t) + 1) := by rfl

/-- Convergence factor $\alpha_m(t) := 1 / \cosh(m \ln c(t))$ appearing in the main convergence
theorem (`main.tex:381`). -/
noncomputable def stieltjesAlpha (lamMin lamMax : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  1 / Real.cosh ((m : ℝ) * Real.log (stieltjesRateC lamMin lamMax t))

/-- Definitional expansion of `stieltjesAlpha`. -/
theorem stieltjesAlpha_def (lamMin lamMax : ℝ) (m : ℕ) (t : ℝ) :
    stieltjesAlpha lamMin lamMax m t =
      1 / Real.cosh ((m : ℝ) * Real.log (stieltjesRateC lamMin lamMax t)) := by rfl

/-- Continuous algebraic form $2 c(t)^m / (1 + c(t)^{2m})$ of $\alpha_m(t)$, which agrees with
`stieltjesAlpha` whenever $c(t) > 0$ and extends continuously to $c(t) = 0$. -/
noncomputable def stieltjesAlphaCont (lamMin lamMax : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  2 * stieltjesRateC lamMin lamMax t ^ m / (1 + stieltjesRateC lamMin lamMax t ^ (2 * m))

/-- Definitional expansion of `stieltjesAlphaCont`. -/
theorem stieltjesAlphaCont_def (lamMin lamMax : ℝ) (m : ℕ) (t : ℝ) :
    stieltjesAlphaCont lamMin lamMax m t =
      2 * stieltjesRateC lamMin lamMax t ^ m / (1 + stieltjesRateC lamMin lamMax t ^ (2 * m)) := by
  rfl

/-- For any `c > 0`, $1 / \cosh(m \ln c) = 2 c^m / (1 + c^{2m})$. -/
theorem inv_cosh_mul_log_eq {c : ℝ} (hc : 0 < c) (m : ℕ) :
    1 / Real.cosh ((m : ℝ) * Real.log c) = 2 * c ^ m / (1 + c ^ (2 * m)) := by
  have h1 : Real.exp ((m : ℝ) * Real.log c) = c ^ m := by
    rw [mul_comm, ← Real.rpow_def_of_pos hc, Real.rpow_natCast]
  have h2 : Real.exp (-((m : ℝ) * Real.log c)) = (c ^ m)⁻¹ := by
    rw [Real.exp_neg, h1]
  have hcm : 0 < c ^ m := pow_pos hc m
  rw [Real.cosh_eq, h1, h2]
  have h2m : c ^ (2 * m) = c ^ m * c ^ m := by rw [two_mul, pow_add]
  rw [h2m]
  field_simp [hcm.ne']
  ring

/-- Whenever $0 < \lambda_{\min} < \lambda_{\max}$ and $0 \le t$, `stieltjesAlpha` equals
`stieltjesAlphaCont`. -/
theorem stieltjesAlpha_eq_stieltjesAlphaCont {lamMin lamMax t : ℝ}
    (hmin : 0 < lamMin) (hlt : lamMin < lamMax) (ht : 0 ≤ t) (m : ℕ) :
    stieltjesAlpha lamMin lamMax m t = stieltjesAlphaCont lamMin lamMax m t := by
  have hden : 0 < lamMin + t := by linarith
  have hκ : 1 < stieltjesKappa lamMin lamMax t := by
    rw [stieltjesKappa_def, one_lt_div hden]; linarith
  have hsqrt : 1 < Real.sqrt (stieltjesKappa lamMin lamMax t) := by
    rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hc : 0 < stieltjesRateC lamMin lamMax t := by
    rw [stieltjesRateC_def]; exact div_pos (sub_pos.mpr hsqrt) (by positivity)
  exact inv_cosh_mul_log_eq hc m

end ConvergenceRateDefs

end Papers.arxiv_2308_02290
