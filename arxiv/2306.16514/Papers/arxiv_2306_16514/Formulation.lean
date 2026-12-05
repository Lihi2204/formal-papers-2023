module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Paulina Sepulveda-Salas, Maciej
   Paszyński, "Solver algorithm for stabilized space-time formulation of advection-dominated
   diffusion problem", arXiv:2306.16514, https://arxiv.org/abs/2306.16514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16514.Defs
import all Papers.arxiv_2306_16514.Defs
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Problem Formulations and Initial Data

Formalizes Sections 2 and 3 of `arXiv:2306.16514` (*Solver algorithm for stabilized space-time
formulation of advection-dominated diffusion problem*):

1. **Section 2 (`\label{Sec:formulation}`)**: classical `C²` equivalences between the scalar PDE
   `\eqref{eq:adv-diff-problem}`, the 3-component first-order system `\eqref{eq:first-order}`, and
   the 2-component reduced system `\eqref{eq:reduced}`; Sobolev weak-divergence identity for
   `HDivSpace.ofW1pVec ![σx, σy, φ]`; and equivalence between `\eqref{eq:strong}` and its `3 × 3`
   block matrix system.
2. **Section 3 (`\label{Sec:numericalform}`)**: compactly supported radial initial datum `u₀`
   (`\eqref{eq:init}`), bounds `0 ≤ u₀ ≤ 1`, global `C¹` smoothness across `r = 1`, and vanishing
   outside `‖x - c‖ < 1/10`, at `(0, 0)`, and on `∂((0, 1)²)`.

## Main declarations

* Section 2: `classicalAdvDiffResidual`, `classicalSpaceTimeDiv`, `classicalSpatialDiv`,
  `classicalSpaceTimeDiv_flux_eq_residual`, `classicalAdvDiff_iff_firstOrder`,
  `classicalFirstOrder_iff_reduced`, `classicalAdvDiff_iff_reduced`,
  `div_ofW1pVec_eq_sum_partials`, `solvesFirstOrderStrong_iff_blockMatrix3`.
* Section 3: `initProfileRadial`, `initConditionU0`, `initProfileRadial_nonneg`,
  `initProfileRadial_le_one`, `initProfileRadial_zero`, `initConditionU0_nonneg`,
  `initConditionU0_le_one`, `contDiff_initProfileRadial`,
  `initConditionU0_eq_zero_of_le_norm`, `initConditionU0_zero`,
  `initConditionU0_eq_zero_of_mem_frontier_unitSquare`.

## Source correspondence & formalization notes

* `camwa.tex` (`arXiv:2306.16514`), Sections 2–3
  (`\label{Sec:formulation}`, `\label{Sec:numericalform}`).
* Formalization notes (`README.md#formalization-notes`): sign of `L_x, L_y` in Section 2
  matrix form vs. `\eqref{eq:strong}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16514

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Section 2: Classical PDE-to-First-Order Equivalences and Discrete 3×3 System -/

section Section2Equivalences

/-- Classical scalar space-time advection-diffusion differential operator
`∂_t φ - ε (∂_xx φ + ∂_yy φ) + β_x ∂_x φ + β_y ∂_y φ` from `\eqref{eq:adv-diff-problem}`. -/
@[expose] def classicalAdvDiffResidual (ε : ℝ) (β : SpacePoint) (φ : SpaceTimePoint → ℝ)
    (p : SpaceTimePoint) : ℝ :=
  fderiv ℝ φ p (EuclideanSpace.single 2 1) -
    ε *
      (fderiv ℝ (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single 0 1)) p (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single 1 1)) p (EuclideanSpace.single 1 1)) +
    (β 0 * fderiv ℝ φ p (EuclideanSpace.single 0 1) +
      β 1 * fderiv ℝ φ p (EuclideanSpace.single 1 1))

@[simp, grind =]
theorem classicalAdvDiffResidual_apply (ε : ℝ) (β : SpacePoint) (φ : SpaceTimePoint → ℝ)
    (p : SpaceTimePoint) :
    classicalAdvDiffResidual ε β φ p =
      fderiv ℝ φ p (EuclideanSpace.single 2 1) -
        ε * (fderiv ℝ (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single 0 1)) p
              (EuclideanSpace.single 0 1) +
            fderiv ℝ (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single 1 1)) p
              (EuclideanSpace.single 1 1)) +
        (β 0 * fderiv ℝ φ p (EuclideanSpace.single 0 1) +
          β 1 * fderiv ℝ φ p (EuclideanSpace.single 1 1)) := rfl

/-- Classical space-time divergence `div_{x,t} σ̲ = ∂_x σ_0 + ∂_y σ_1 + ∂_t σ_2` on
`SpaceTimePoint`. -/
@[expose] def classicalSpaceTimeDiv (σ : SpaceTimePoint → SpaceTimePoint)
    (p : SpaceTimePoint) : ℝ :=
  ∑ j : Fin 3, fderiv ℝ (fun q ↦ σ q j) p (EuclideanSpace.single j 1)

@[simp, grind =]
theorem classicalSpaceTimeDiv_apply (σ : SpaceTimePoint → SpaceTimePoint) (p : SpaceTimePoint) :
    classicalSpaceTimeDiv σ p =
      ∑ j : Fin 3, fderiv ℝ (fun q ↦ σ q j) p (EuclideanSpace.single j 1) := rfl

/-- Classical spatial divergence `div_x σ = ∂_x σ_0 + ∂_y σ_1` for a spatial vector field
`σ : SpaceTimePoint → SpacePoint`. -/
@[expose] def classicalSpatialDiv (σ : SpaceTimePoint → SpacePoint) (p : SpaceTimePoint) : ℝ :=
  fderiv ℝ (fun q ↦ σ q 0) p (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun q ↦ σ q 1) p (EuclideanSpace.single 1 1)

@[simp, grind =]
theorem classicalSpatialDiv_apply (σ : SpaceTimePoint → SpacePoint) (p : SpaceTimePoint) :
    classicalSpatialDiv σ p =
      fderiv ℝ (fun q ↦ σ q 0) p (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun q ↦ σ q 1) p (EuclideanSpace.single 1 1) := rfl

private lemma differentiableAt_fderiv_single {φ : SpaceTimePoint → ℝ} (hφ : ContDiff ℝ 2 φ)
    (j : Fin 3) (p : SpaceTimePoint) :
    DifferentiableAt ℝ (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single j 1)) p := by
  have hf : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  exact (hf.differentiable (by simp) p).clm_apply (differentiableAt_const _)

/-- For any `C²` scalar field `φ`, the space-time divergence of the lifted flux
`σ̲(p) = (ℒ_x φ(p), ℒ_y φ(p), φ(p))` equals the classical advection-diffusion residual. -/
theorem classicalSpaceTimeDiv_flux_eq_residual (ε : ℝ) (β : SpacePoint)
    {φ : SpaceTimePoint → ℝ} (hφ : ContDiff ℝ 2 φ) (p : SpaceTimePoint) :
    classicalSpaceTimeDiv
        (fun q ↦
          WithLp.toLp 2
            ![classicalAdvDiffSpatial ε β φ q 0, classicalAdvDiffSpatial ε β φ q 1, φ q]) p =
      classicalAdvDiffResidual ε β φ p := by
  have hdiffφ : DifferentiableAt ℝ φ p := (hφ.differentiable (by simp)) p
  have hcomp (i : Fin 2) :
      fderiv ℝ
          (fun q ↦
            (WithLp.toLp 2 ![classicalAdvDiffSpatial ε β φ q 0,
              classicalAdvDiffSpatial ε β φ q 1, φ q]) i.castSucc)
          p (EuclideanSpace.single i.castSucc 1) =
        -ε * fderiv ℝ (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single i.castSucc 1)) p
            (EuclideanSpace.single i.castSucc 1) +
          β i * fderiv ℝ φ p (EuclideanSpace.single i.castSucc 1) := by
    have hfun :
        (fun q ↦
          (WithLp.toLp 2 ![classicalAdvDiffSpatial ε β φ q 0,
            classicalAdvDiffSpatial ε β φ q 1, φ q]) i.castSucc) =
        fun q ↦ -ε * fderiv ℝ φ q (EuclideanSpace.single i.castSucc 1) + β i * φ q := by
      ext q
      fin_cases i <;> simp [classicalAdvDiffSpatial_apply_zero, classicalAdvDiffSpatial_apply_one]
    rw [hfun]
    have hfd := (((differentiableAt_fderiv_single hφ i.castSucc p).hasFDerivAt.const_mul (-ε)).add
      (hdiffφ.hasFDerivAt.const_mul (β i))).fderiv
    change fderiv ℝ ((fun y ↦ -ε * fderiv ℝ φ y (EuclideanSpace.single i.castSucc 1)) +
        fun y ↦ β i * φ y) p (EuclideanSpace.single i.castSucc 1) = _
    rw [hfd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hcomp2 :
      fderiv ℝ
          (fun q ↦
            (WithLp.toLp 2
              ![classicalAdvDiffSpatial ε β φ q 0, classicalAdvDiffSpatial ε β φ q 1, φ q]) 2)
          p (EuclideanSpace.single 2 1) =
        fderiv ℝ φ p (EuclideanSpace.single 2 1) := rfl
  have hcomp0 := hcomp 0
  have hcomp1 := hcomp 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at hcomp0 hcomp1
  rw [classicalSpaceTimeDiv_apply, Fin.sum_univ_three, hcomp0, hcomp1, hcomp2,
    classicalAdvDiffResidual_apply]
  ring

/-- Equivalence between the scalar PDE `\eqref{eq:adv-diff-problem}` and the 3-component
first-order system `\eqref{eq:first-order}` for `C²` functions. -/
theorem classicalAdvDiff_iff_firstOrder (ε : ℝ) (β : SpacePoint) (f : SpaceTimePoint → ℝ)
    {φ : SpaceTimePoint → ℝ} (hφ : ContDiff ℝ 2 φ) (p : SpaceTimePoint) :
    classicalAdvDiffResidual ε β φ p = f p ↔
      ∃ σ : SpaceTimePoint → SpaceTimePoint,
        (∀ q, σ q = WithLp.toLp 2
          ![classicalAdvDiffSpatial ε β φ q 0, classicalAdvDiffSpatial ε β φ q 1, φ q]) ∧
        classicalSpaceTimeDiv σ p = f p := by
  refine ⟨fun hres ↦ ?_, ?_⟩
  · refine ⟨fun q ↦ WithLp.toLp 2
      ![classicalAdvDiffSpatial ε β φ q 0, classicalAdvDiffSpatial ε β φ q 1, φ q], fun _ ↦ rfl, ?_⟩
    rw [classicalSpaceTimeDiv_flux_eq_residual ε β hφ p, hres]
  · rintro ⟨σ, hσ, hdiv⟩
    have hfun : σ = fun q ↦ WithLp.toLp 2
        ![classicalAdvDiffSpatial ε β φ q 0, classicalAdvDiffSpatial ε β φ q 1, φ q] := funext hσ
    rw [hfun, classicalSpaceTimeDiv_flux_eq_residual ε β hφ p] at hdiv
    exact hdiv

/-- Equivalence between the 3-component first-order system `\eqref{eq:first-order}` and the
2-component reduced system `\eqref{eq:reduced}`. -/
theorem classicalFirstOrder_iff_reduced (ε : ℝ) (β : SpacePoint) (f : SpaceTimePoint → ℝ)
    (φ : SpaceTimePoint → ℝ) (p : SpaceTimePoint) :
    (∃ σ : SpaceTimePoint → SpaceTimePoint,
        (∀ q, σ q = WithLp.toLp 2
          ![classicalAdvDiffSpatial ε β φ q 0, classicalAdvDiffSpatial ε β φ q 1, φ q]) ∧
        classicalSpaceTimeDiv σ p = f p) ↔
      ∃ σx : SpaceTimePoint → SpacePoint,
        (∀ q, σx q = classicalAdvDiffSpatial ε β φ q) ∧
        fderiv ℝ φ p (EuclideanSpace.single 2 1) + classicalSpatialDiv σx p = f p := by
  let flux : SpaceTimePoint → SpaceTimePoint := fun q ↦
    WithLp.toLp 2 ![classicalAdvDiffSpatial ε β φ q 0, classicalAdvDiffSpatial ε β φ q 1, φ q]
  have h0 : (fun q ↦ flux q 0) = fun q ↦ classicalAdvDiffSpatial ε β φ q 0 := rfl
  have h1 : (fun q ↦ flux q 1) = fun q ↦ classicalAdvDiffSpatial ε β φ q 1 := rfl
  have h2 : (fun q ↦ flux q 2) = φ := rfl
  constructor
  · rintro ⟨σ, hσ, hdiv⟩
    refine ⟨classicalAdvDiffSpatial ε β φ, fun _ ↦ rfl, ?_⟩
    have hfun : σ = flux := funext hσ
    rw [hfun, classicalSpaceTimeDiv_apply, Fin.sum_univ_three, h0, h1, h2] at hdiv
    rw [classicalSpatialDiv_apply]; linarith
  · rintro ⟨σx, hσx, hred⟩
    refine ⟨flux, fun _ ↦ rfl, ?_⟩
    have hfun : σx = classicalAdvDiffSpatial ε β φ := funext hσx
    rw [hfun, classicalSpatialDiv_apply] at hred
    rw [classicalSpaceTimeDiv_apply, Fin.sum_univ_three, h0, h1, h2]; linarith

/-- Equivalence between the scalar PDE `\eqref{eq:adv-diff-problem}` and the 2-component reduced
system `\eqref{eq:reduced}` for `C²` functions. -/
theorem classicalAdvDiff_iff_reduced (ε : ℝ) (β : SpacePoint) (f : SpaceTimePoint → ℝ)
    {φ : SpaceTimePoint → ℝ} (hφ : ContDiff ℝ 2 φ) (p : SpaceTimePoint) :
    classicalAdvDiffResidual ε β φ p = f p ↔
      ∃ σx : SpaceTimePoint → SpacePoint,
        (∀ q, σx q = classicalAdvDiffSpatial ε β φ q) ∧
        fderiv ℝ φ p (EuclideanSpace.single 2 1) + classicalSpatialDiv σx p = f p :=
  (classicalAdvDiff_iff_firstOrder ε β f hφ p).trans (classicalFirstOrder_iff_reduced ε β f φ p)

/-- Sobolev lifting of the space-time divergence identity: for `φ, σ_x, σ_y ∈ W^{1,2}(Ω_T)`,
the weak space-time divergence of `(σ_x, σ_y, φ)` is `∂_t φ + ∂_x σ_x + ∂_y σ_y`. -/
theorem div_ofW1pVec_eq_sum_partials {ΩT : Opens SpaceTimePoint} (φ σx σy : W1p volume ΩT 2) :
    (HDivSpace.ofW1pVec ![σx, σy, φ]).div =
      w1pPartialL volume ΩT 2 φ + w1pPartialL volume ΩT 0 σx + w1pPartialL volume ΩT 1 σy := by
  rw [HDivSpace.div_ofW1pVec, w1pVecDiv_def, Fin.sum_univ_three]
  change w1pPartialL volume ΩT 0 σx + w1pPartialL volume ΩT 1 σy + w1pPartialL volume ΩT 2 φ = _
  abel

private lemma forall_mem_span_range_linearMap_eq_zero {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] (g : ι → E) (ℓ : E →ₗ[ℝ] ℝ) :
    (∀ x ∈ Submodule.span ℝ (Set.range g), ℓ x = 0) ↔ ∀ i : ι, ℓ (g i) = 0 := by
  change Submodule.span ℝ (Set.range g) ≤ LinearMap.ker ℓ ↔ _
  rw [Submodule.span_le, Set.range_subset_iff]
  rfl

/-- Equivalence between the discrete strong first-order variational system `\eqref{eq:strong}`
and its `3 × 3` block matrix form on `Uₕ = span{e_0, ..., e_{N-1}}` (with `-L_x, -L_y` matching
`\eqref{eq:strong}`). -/
theorem solvesFirstOrderStrong_iff_blockMatrix3 {ΩT : Opens SpaceTimePoint} {N : ℕ}
    (ε : ℝ) (β : SpacePoint)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (e : Fin N → W1p volume ΩT 2) (cφ cσx cσy : Fin N → ℝ) :
    let Uₕ : Submodule ℝ (Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :=
      Submodule.span ℝ (Set.range fun i ↦ W1p.value (e i))
    let φ_h : W1p volume ΩT 2 := ∑ j : Fin N, cφ j • e j
    let σx_h : W1p volume ΩT 2 := ∑ j : Fin N, cσx j • e j
    let σy_h : W1p volume ΩT 2 := ∑ j : Fin N, cσy j • e j
    let fh : Fin N → ℝ := fun i ↦ ⟪f, W1p.value (e i)⟫_ℝ
    SolvesFirstOrderStrong ε β f Uₕ Uₕ Uₕ φ_h σx_h σy_h ↔
      Matrix.fromBlocks3 (derivMatrix 2 e) (derivMatrix 0 e) (derivMatrix 1 e)
          (-advDiffMatrix ε (β 0) 0 le_rfl e) (massMatrix e) 0
          (-advDiffMatrix ε (β 1) 1 le_rfl e) 0 (massMatrix e) *ᵥ
        Matrix.vec3 cφ cσx cσy = Matrix.vec3 fh 0 0 := by
  intro Uₕ φ_h σx_h σy_h fh
  rw [Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_ext_iff]
  have hval_sum (c : Fin N → ℝ) :
      W1p.value (∑ j : Fin N, c j • e j) = ∑ j : Fin N, c j • W1p.value (e j) := by
    simp only [← W1p.valueL_apply, map_sum, map_smul]
  have h1 :
      (∀ ψ ∈ Uₕ,
          ⟪w1pPartialL volume ΩT 2 φ_h, ψ⟫_ℝ +
            ⟪w1pPartialL volume ΩT 0 σx_h, ψ⟫_ℝ +
            ⟪w1pPartialL volume ΩT 1 σy_h, ψ⟫_ℝ = ⟪f, ψ⟫_ℝ) ↔
        derivMatrix 2 e *ᵥ cφ + derivMatrix 0 e *ᵥ cσx + derivMatrix 1 e *ᵥ cσy = fh := by
    let ℓ₁ := (innerSL ℝ (w1pPartialL volume ΩT 2 φ_h + w1pPartialL volume ΩT 0 σx_h +
      w1pPartialL volume ΩT 1 σy_h - f)).toLinearMap
    have hℓ₁ (ψ : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
        ℓ₁ ψ = ⟪w1pPartialL volume ΩT 2 φ_h, ψ⟫_ℝ + ⟪w1pPartialL volume ΩT 0 σx_h, ψ⟫_ℝ +
          ⟪w1pPartialL volume ΩT 1 σy_h, ψ⟫_ℝ - ⟪f, ψ⟫_ℝ := by
      simp only [ℓ₁, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left,
        inner_add_left]
    refine ((forall₂_congr fun ψ _ ↦ by rw [hℓ₁ ψ, sub_eq_zero]).trans
      (forall_mem_span_range_linearMap_eq_zero _ ℓ₁)).trans ((forall_congr' fun i ↦ ?_).trans
        funext_iff.symm)
    rw [hℓ₁, sub_eq_zero]
    simp only [φ_h, σx_h, σy_h, fh, map_sum, map_smul, sum_inner, real_inner_smul_left,
      Pi.add_apply, Matrix.mulVec, dotProduct, derivMatrix_apply,
      mul_comm (cφ _), mul_comm (cσx _), mul_comm (cσy _)]
  have hcomp (βc : ℝ) (γ : Fin 3) (cσ : Fin N → ℝ) :
      (∀ τ ∈ Uₕ,
          ⟪W1p.value (∑ j : Fin N, cσ j • e j), τ⟫_ℝ - ⟪advDiffCompOp ε βc γ φ_h, τ⟫_ℝ = 0) ↔
        -advDiffMatrix ε βc γ le_rfl e *ᵥ cφ + massMatrix e *ᵥ cσ = 0 := by
    let ℓ :=
      (innerSL ℝ (W1p.value (∑ j : Fin N, cσ j • e j) - advDiffCompOp ε βc γ φ_h)).toLinearMap
    have hℓ (τ : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
        ℓ τ = ⟪W1p.value (∑ j : Fin N, cσ j • e j), τ⟫_ℝ - ⟪advDiffCompOp ε βc γ φ_h, τ⟫_ℝ := by
      simp only [ℓ, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left]
    refine ((forall₂_congr fun τ _ ↦ by rw [hℓ]).trans
      (forall_mem_span_range_linearMap_eq_zero _ ℓ)).trans ((forall_congr' fun i ↦ ?_).trans
        funext_iff.symm)
    rw [hℓ]
    simp only [φ_h, hval_sum, map_sum, map_smul, sum_inner, real_inner_smul_left,
      Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply,
      advDiffMatrix_apply, massMatrix_apply, Fin.castLE_rfl, id_eq,
      neg_mul, Finset.sum_neg_distrib, mul_comm (cφ _), mul_comm (cσ _)]
    refine iff_of_eq (congrArg (· = 0) ?_)
    ring
  have h2 :
      (∀ τx ∈ Uₕ, ⟪W1p.value σx_h, τx⟫_ℝ - ⟪advDiffOpX ε β φ_h, τx⟫_ℝ = 0) ↔
        -advDiffMatrix ε (β 0) 0 le_rfl e *ᵥ cφ + massMatrix e *ᵥ cσx + 0 *ᵥ cσy = 0 := by
    rw [Matrix.zero_mulVec, add_zero]; exact hcomp (β 0) 0 cσx
  have h3 :
      (∀ τy ∈ Uₕ, ⟪W1p.value σy_h, τy⟫_ℝ - ⟪advDiffOpY ε β φ_h, τy⟫_ℝ = 0) ↔
        -advDiffMatrix ε (β 1) 1 le_rfl e *ᵥ cφ + 0 *ᵥ cσx + massMatrix e *ᵥ cσy = 0 := by
    rw [Matrix.zero_mulVec, add_zero]; exact hcomp (β 1) 1 cσy
  exact and_congr h1 (and_congr h2 h3)

end Section2Equivalences

/-! ### 2. Section 3: Compactly Supported Radial Initial Condition `u₀` (`\eqref{eq:init}`) -/

section Section3InitialCondition

/-- Radial cutoff profile `ψ(r) = (1 - r²)²` for `r ≤ 1` and `0` for `r > 1` (`\eqref{eq:init}`).
-/
@[expose] def initProfileRadial (r : ℝ) : ℝ := if r ≤ 1 then (1 - r ^ 2) ^ 2 else 0

@[simp, grind =]
theorem initProfileRadial_apply (r : ℝ) :
    initProfileRadial r = if r ≤ 1 then (1 - r ^ 2) ^ 2 else 0 := rfl

/-- Initial state `u₀(x) = ψ(10 ‖x - (1/2, 1/2)‖)` from `\eqref{eq:init}`. -/
@[expose] def initConditionU0 (x : SpacePoint) : ℝ :=
  initProfileRadial (10 * ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖)

@[simp, grind =]
theorem initConditionU0_apply (x : SpacePoint) :
    initConditionU0 x = initProfileRadial (10 * ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖) := rfl

/-- Nonnegativity of `initProfileRadial`. -/
theorem initProfileRadial_nonneg (r : ℝ) : 0 ≤ initProfileRadial r := by
  rw [initProfileRadial_apply]; split_ifs <;> positivity

/-- Upper bound `initProfileRadial r ≤ 1` for all `r ≥ 0`. -/
theorem initProfileRadial_le_one {r : ℝ} (hr : 0 ≤ r) : initProfileRadial r ≤ 1 := by
  rw [initProfileRadial_apply]
  split_ifs with h1
  · have hsq : r ^ 2 ≤ 1 := by nlinarith
    have h0 : 0 ≤ 1 - r ^ 2 := by linarith
    have hle1 : 1 - r ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · exact zero_le_one

/-- Center value `initProfileRadial 0 = 1`. -/
theorem initProfileRadial_zero : initProfileRadial 0 = 1 := by simp [initProfileRadial_apply]

/-- Nonnegativity of `initConditionU0`. -/
theorem initConditionU0_nonneg (x : SpacePoint) : 0 ≤ initConditionU0 x :=
  initProfileRadial_nonneg _

/-- Upper bound `initConditionU0 x ≤ 1`. -/
theorem initConditionU0_le_one (x : SpacePoint) : initConditionU0 x ≤ 1 :=
  initProfileRadial_le_one (by positivity)

private lemma hasDerivAt_initProfileRadial (r : ℝ) :
    HasDerivAt initProfileRadial (if r ≤ 1 then -4 * r * (1 - r ^ 2) else 0) r := by
  have hpoly : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 2) (-4 * t * (1 - t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2) using 1
      · ext s; simp
      · simp only [id_eq]; ring
    convert h1.pow 2 using 1; ring
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt.le))]
    refine (hpoly r).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t (ht : t < 1)
    simp only [initProfileRadial_apply, ht.le, ↓reduceIte]
  · simp only [le_rfl, ↓reduceIte, one_pow, sub_self, mul_zero]
    have hleft : HasDerivWithinAt initProfileRadial 0 (Iic 1) 1 := by
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 2) 0 (Iic 1) 1 := by
        simpa using (hpoly 1).hasDerivWithinAt
      refine h1.congr (fun t (ht : t ≤ 1) ↦ ?_) (by simp [initProfileRadial_apply])
      simp [initProfileRadial_apply, ht]
    have hright : HasDerivWithinAt initProfileRadial 0 (Ici 1) 1 := by
      have h2 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici 1) 1 :=
        (hasDerivAt_const 1 (0 : ℝ)).hasDerivWithinAt
      refine h2.congr (fun t (ht : 1 ≤ t) ↦ ?_) (by simp [initProfileRadial_apply])
      rw [initProfileRadial_apply]
      split_ifs with hle
      · have hteq : t = 1 := le_antisymm hle ht
        subst hteq; norm_num
      · rfl
    have hunion := hleft.union hright
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hgt) h))]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with t (ht : 1 < t)
    simp [initProfileRadial_apply, not_le.mpr ht]

/-- Global `C¹` regularity of the radial initial profile `initProfileRadial` across `r = 1`. -/
theorem contDiff_initProfileRadial : ContDiff ℝ 1 initProfileRadial := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_initProfileRadial r).differentiableAt, ?_⟩
  have hderiv : deriv initProfileRadial = fun r : ℝ ↦ if r ≤ 1 then -4 * r * (1 - r ^ 2) else 0 :=
    funext fun r ↦ (hasDerivAt_initProfileRadial r).deriv
  rw [hderiv]
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
  intro r hr; subst hr; norm_num

/-- `initConditionU0` vanishes outside the open ball `B((1/2, 1/2), 1/10)`. -/
theorem initConditionU0_eq_zero_of_le_norm {x : SpacePoint}
    (hx : 1 / 10 ≤ ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖) : initConditionU0 x = 0 := by
  rw [initConditionU0_apply, initProfileRadial_apply]
  split_ifs with hle
  · have hr1 : 10 * ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ = 1 := by linarith
    rw [hr1]; norm_num
  · rfl

/-- Vanishing of `initConditionU0` at the corner `(0, 0)` (justifying the zero corner pin in
Section 3). -/
theorem initConditionU0_zero : initConditionU0 (WithLp.toLp 2 ![0, 0]) = 0 := by
  refine initConditionU0_eq_zero_of_le_norm ?_
  have hsq : (1 / 10 : ℝ) ^ 2 ≤
      ‖WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ) - WithLp.toLp 2 (![1 / 2, 1 / 2] : Fin 2 → ℝ)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply]; norm_num
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- `initConditionU0` vanishes identically on the boundary `∂((0, 1)²)` of the unit square. -/
theorem initConditionU0_eq_zero_of_mem_frontier_unitSquare {x : SpacePoint}
    (hx : x ∈ frontier {y : SpacePoint | ∀ i : Fin 2, 0 < y i ∧ y i < 1}) :
    initConditionU0 x = 0 := by
  let S : Set SpacePoint := {y : SpacePoint | ∀ i : Fin 2, 0 < y i ∧ y i < 1}
  have hS_open : IsOpen S := by
    have hEq :
        S =
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Ioo 0 1) ∩
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Ioo 0 1) := by
      ext y
      simp only [S, mem_ofPred_eq, Fin.forall_fin_two, mem_inter_iff, mem_preimage, mem_Ioo]
      rfl
    rw [hEq]
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hS_sub : S ⊆ {y : SpacePoint | ∀ i : Fin 2, 0 ≤ y i ∧ y i ≤ 1} := fun _ hy i ↦
    ⟨(hy i).1.le, (hy i).2.le⟩
  have hclosed : IsClosed {y : SpacePoint | ∀ i : Fin 2, 0 ≤ y i ∧ y i ≤ 1} := by
    have hEq :
        {y : SpacePoint | ∀ i : Fin 2, 0 ≤ y i ∧ y i ≤ 1} =
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Icc 0 1) ∩
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Icc 0 1) := by
      ext y
      simp only [mem_ofPred_eq, Fin.forall_fin_two, mem_inter_iff, mem_preimage, mem_Icc]
      rfl
    rw [hEq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hx_cl : ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1 := hclosed.closure_subset_iff.mpr hS_sub hx.1
  have hx_not_in : ¬ ∀ i : Fin 2, 0 < x i ∧ x i < 1 := fun hmem ↦
    hx.2 (hS_open.interior_eq.symm ▸ hmem)
  push Not at hx_not_in
  obtain ⟨i, hi⟩ := hx_not_in
  let c : SpacePoint := WithLp.toLp 2 (![1 / 2, 1 / 2] : Fin 2 → ℝ)
  have hcoord : 1 / 10 ≤ |x i - c i| := by
    have hci : c i = 1 / 2 := by fin_cases i <;> rfl
    rw [hci]
    rcases eq_or_lt_of_le (hx_cl i).1 with h0 | hpos
    · rw [← h0]; norm_num
    · have h1 : x i = 1 := le_antisymm (hx_cl i).2 (hi hpos)
      rw [h1]; norm_num
  refine initConditionU0_eq_zero_of_le_norm (hcoord.trans ?_)
  simpa only [c, Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using PiLp.norm_apply_le (x - c) i

end Section3InitialCondition
end Papers.arxiv_2306_16514
end
