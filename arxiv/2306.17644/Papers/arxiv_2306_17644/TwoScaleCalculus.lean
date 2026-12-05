module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Kelm, Carina Bringedal, Bernd
   Flemisch, "Upscaling and Effective Behavior for Two-Phase Porous-Medium Flow using a Diffuse
   Interface Model", arXiv:2306.17644, https://arxiv.org/abs/2306.17644. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17644.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Two-Scale Spatial Calculus and Asymptotic Expansion Algebra

Formalizes two-scale spatial differential calculus, shared linear/tensor operator rules, and
asymptotic polynomial expansion algebra for Kelm, Bringedal, and Flemisch (`arXiv:2306.17644`,
2023-06-30 preprint, Section 3.2 and Appendix C).

## Main declarations

- **Two-scale evaluation & chain rules**: `twoScaleEval`, `mixedLaplacian`,
  `hasFDerivAt_twoScale_fst`, `hasFDerivAt_twoScale_snd`, `differentiableAt_twoScaleEval`,
  `hasFDerivAt_twoScaleEval`, `partialDeriv_twoScaleEval`, `spatialGrad_twoScaleEval`,
  `spatialDiv_twoScaleEval`, `contDiffAt_partialDeriv_fst`, `contDiffAt_partialDeriv_snd`,
  `mixed_partialDeriv_comm`, `laplacian_twoScaleEval_decomp`, `laplacian_twoScaleEval`,
  `two_mul_mixedLaplacian_eq_spatialDiv_spatialGrad`, `divOuterProd_twoScaleEval`,
  `gradMatrix_twoScaleEval`, `symmGrad_twoScaleEval`.
- **Asymptotic expansion algebra**: `twoTermExpand`, `threeTermExpand`, `twoScaleField`,
  `dimlessLinearProp_twoTerm`, `dimlessLinearProp_twoTermExpand`,
  `doubleWellDeriv_threeTermExpand`, `doubleWellDeriv_twoTermExpand`,
  `sqrt_two_mul_doubleWell_twoTermExpand`, `hasDerivAt_twoTerm_add_sq_smul`.
- **Shared two-scale operator rules**: `twoScale_spatialGrad_add`,
  `twoScale_spatialGrad_const_smul`, `twoScale_spatialDiv_add`, `twoScale_spatialDiv_const_smul`,
  `spatialDiv_twoScale_poly3`, `twoScale_divMatrix_add`, `twoScale_divMatrix_const_smul`,
  `twoScale_divMatrix_congr_nhds`, `divMatrix_twoScaleEval`, `divMatrix_add_twoScale_smul`,
  `divMatrix_twoScale_poly5`, `normalDeriv_twoScaleEval`, `tangentialNormalDeriv_twoScaleEval`.

## Source correspondence

- `preprint_kelm_20230630.tex`:
  `\label{sec:homogenization}`,
  `\label{app:homogenization}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_17644

open Filter Function Laplacian TauCeti.PDE
open PaperLib.Analysis.PDE
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

local notation3 "ℝ^" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Two-Scale Spatial Calculus -/

section TwoScaleCalculus

/-- Evaluate a two-scale field `F(x, y)` along the oscillatory diagonal `y = ε⁻¹ • x`. -/
@[expose] def twoScaleEval {d : ℕ} {E : Type*} (ε : ℝ) (F : ℝ^d → ℝ^d → E) (x : ℝ^d) : E :=
  F x (ε⁻¹ • x)
theorem twoScaleEval_def {d : ℕ} {E : Type*} (ε : ℝ) (F : ℝ^d → ℝ^d → E) :
    twoScaleEval ε F = fun x ↦ F x (ε⁻¹ • x) := rfl
@[simp, grind =] theorem twoScaleEval_apply {d : ℕ} {E : Type*} (ε : ℝ) (F : ℝ^d → ℝ^d → E)
    (x : ℝ^d) : twoScaleEval ε F x = F x (ε⁻¹ • x) := rfl

/-- Mixed macro–micro Laplacian trace `∑ i, ∂_{x_i} ∂_{y_i} F(x, y)`. -/
@[expose] def mixedLaplacian {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ^d → ℝ^d → E) (x y : ℝ^d) : E :=
  ∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ F z w) y) x
theorem mixedLaplacian_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ^d → ℝ^d → E) : mixedLaplacian F =
      fun x y ↦ ∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ F z w) y) x := rfl
@[simp, grind =] theorem mixedLaplacian_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℝ^d → ℝ^d → E) (x y : ℝ^d) : mixedLaplacian F x y =
      ∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ F z w) y) x := rfl

section DifferentialRules
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma twoScaleDiag_hasFDerivAt (ε : ℝ) (x : ℝ^d) : HasFDerivAt
    (fun z : ℝ^d ↦ (z, ε⁻¹ • z))
    ((ContinuousLinearMap.id ℝ (ℝ^d)).prod (ε⁻¹ • ContinuousLinearMap.id ℝ (ℝ^d))) x :=
  (hasFDerivAt_id x).prodMk ((hasFDerivAt_id x).const_smul ε⁻¹)

/-- Partial Fréchet derivative of a two-scale field `F(x, y)` in its macroscopic argument `x`. -/
theorem hasFDerivAt_twoScale_fst {F : ℝ^d → ℝ^d → E} {x y : ℝ^d}
    (hF : DifferentiableAt ℝ (uncurry F) (x, y)) : HasFDerivAt (fun z ↦ F z y)
      ((fderiv ℝ (uncurry F) (x, y)).comp (ContinuousLinearMap.inl ℝ (ℝ^d) (ℝ^d))) x := by
  change HasFDerivAt (uncurry F ∘ fun z ↦ (z, y)) _ x
  exact hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)

/-- Partial Fréchet derivative of a two-scale field `F(x, y)` in its microscopic argument `y`. -/
theorem hasFDerivAt_twoScale_snd {F : ℝ^d → ℝ^d → E} {x y : ℝ^d}
    (hF : DifferentiableAt ℝ (uncurry F) (x, y)) : HasFDerivAt (fun w ↦ F x w)
      ((fderiv ℝ (uncurry F) (x, y)).comp (ContinuousLinearMap.inr ℝ (ℝ^d) (ℝ^d))) y := by
  change HasFDerivAt (uncurry F ∘ fun w ↦ (x, w)) _ y
  exact hF.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)

/-- Differentiability of `twoScaleEval ε F` at `x` from joint differentiability of `uncurry F` at
`(x, ε⁻¹ • x)`. -/
theorem differentiableAt_twoScaleEval {ε : ℝ} {F : ℝ^d → ℝ^d → E} {x : ℝ^d}
    (hF : DifferentiableAt ℝ (uncurry F) (x, ε⁻¹ • x)) :
    DifferentiableAt ℝ (twoScaleEval ε F) x := by
  change DifferentiableAt ℝ (uncurry F ∘ fun z ↦ (z, ε⁻¹ • z)) x
  exact (hF.hasFDerivAt.comp x (twoScaleDiag_hasFDerivAt ε x)).differentiableAt

/-- Two-scale Fréchet derivative chain rule: for `Function.uncurry F` differentiable at
`(x, ε⁻¹ • x)`, `HasFDerivAt (twoScaleEval ε F) (Dx + ε⁻¹ • Dy) x`. -/
theorem hasFDerivAt_twoScaleEval (ε : ℝ) {F : ℝ^d → ℝ^d → E} {x : ℝ^d}
    (hF : DifferentiableAt ℝ (uncurry F) (x, ε⁻¹ • x)) : HasFDerivAt (twoScaleEval ε F)
      (fderiv ℝ (fun z ↦ F z (ε⁻¹ • x)) x + ε⁻¹ • fderiv ℝ (fun y ↦ F x y) (ε⁻¹ • x)) x := by
  have hcomp : HasFDerivAt (twoScaleEval ε F) ((fderiv ℝ (uncurry F) (x, ε⁻¹ • x)).comp
      ((ContinuousLinearMap.id ℝ (ℝ^d)).prod (ε⁻¹ • ContinuousLinearMap.id ℝ (ℝ^d)))) x := by
    change HasFDerivAt (uncurry F ∘ fun z ↦ (z, ε⁻¹ • z)) _ x
    exact hF.hasFDerivAt.comp x (twoScaleDiag_hasFDerivAt ε x)
  refine hcomp.congr_fderiv ?_; ext v
  rw [add_apply, smul_apply, (hasFDerivAt_twoScale_fst hF).fderiv,
    (hasFDerivAt_twoScale_snd hF).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hv : ((ContinuousLinearMap.id ℝ (ℝ^d)).prod (ε⁻¹ • ContinuousLinearMap.id ℝ (ℝ^d))) v =
      ContinuousLinearMap.inl ℝ _ _ v + ε⁻¹ • ContinuousLinearMap.inr ℝ _ _ v := by ext <;> simp
  rw [hv, map_add, map_smul]

/-- Two-scale coordinate partial derivative chain rule. -/
theorem partialDeriv_twoScaleEval (ε : ℝ) {F : ℝ^d → ℝ^d → E} {x : ℝ^d} (i : Fin d)
    (hF : DifferentiableAt ℝ (uncurry F) (x, ε⁻¹ • x)) : partialDeriv i (twoScaleEval ε F) x =
      partialDeriv i (fun z ↦ F z (ε⁻¹ • x)) x +
        ε⁻¹ • partialDeriv i (fun y ↦ F x y) (ε⁻¹ • x) := by
  rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply,
    (hasFDerivAt_twoScaleEval ε hF).fderiv]; simp

/-- Two-scale spatial gradient chain rule. -/
theorem spatialGrad_twoScaleEval (ε : ℝ) {f : ℝ^d → ℝ^d → ℝ} {x : ℝ^d}
    (hf : DifferentiableAt ℝ (uncurry f) (x, ε⁻¹ • x)) : spatialGrad (twoScaleEval ε f) x =
      spatialGrad (fun z ↦ f z (ε⁻¹ • x)) x + ε⁻¹ • spatialGrad (fun y ↦ f x y) (ε⁻¹ • x) := by
  ext i; simp only [spatialGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simpa only [smul_eq_mul] using partialDeriv_twoScaleEval ε i hf

/-- Two-scale spatial divergence chain rule. -/
theorem spatialDiv_twoScaleEval (ε : ℝ) {v : ℝ^d → ℝ^d → ℝ^d} {x : ℝ^d}
    (hv : DifferentiableAt ℝ (uncurry v) (x, ε⁻¹ • x)) : spatialDiv (twoScaleEval ε v) x =
      spatialDiv (fun z ↦ v z (ε⁻¹ • x)) x + ε⁻¹ * spatialDiv (fun y ↦ v x y) (ε⁻¹ • x) := by
  simp only [spatialDiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : DifferentiableAt ℝ (uncurry fun a b ↦ v a b i) (x, ε⁻¹ • x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, ε⁻¹ • x) hv
  simpa only [twoScaleEval_def, smul_eq_mul] using partialDeriv_twoScaleEval ε i hvi

private lemma partialDeriv_fst_eventuallyEq {F : ℝ^d → ℝ^d → E} {x y : ℝ^d} (i : Fin d)
    (hF : ContDiffAt ℝ 2 (uncurry F) (x, y)) :
    (fun p : ℝ^d × ℝ^d ↦ partialDeriv i (fun u ↦ F u p.2) p.1) =ᶠ[𝓝 (x, y)]
      fun p ↦ fderiv ℝ (uncurry F) p (EuclideanSpace.single i 1, 0) := by
  filter_upwards [(hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)]
    with p hp; rw [partialDeriv_apply, (hasFDerivAt_twoScale_fst hp).fderiv]; rfl

private lemma partialDeriv_snd_eventuallyEq {F : ℝ^d → ℝ^d → E} {x y : ℝ^d} (i : Fin d)
    (hF : ContDiffAt ℝ 2 (uncurry F) (x, y)) :
    (fun p : ℝ^d × ℝ^d ↦ partialDeriv i (fun w ↦ F p.1 w) p.2) =ᶠ[𝓝 (x, y)]
      fun p ↦ fderiv ℝ (uncurry F) p (0, EuclideanSpace.single i 1) := by
  filter_upwards [(hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)]
    with p hp; rw [partialDeriv_apply, (hasFDerivAt_twoScale_snd hp).fderiv]; rfl

/-- Joint `C¹` regularity of the macroscopic partial derivative `∂_{x_i} F(x, y)` for a jointly
`C²` two-scale field `F`. -/
theorem contDiffAt_partialDeriv_fst {F : ℝ^d → ℝ^d → E} {x y : ℝ^d} (i : Fin d)
    (hF : ContDiffAt ℝ 2 (uncurry F) (x, y)) :
    ContDiffAt ℝ 1 (fun p : ℝ^d × ℝ^d ↦ partialDeriv i (fun u ↦ F u p.2) p.1) (x, y) :=
  ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (partialDeriv_fst_eventuallyEq i hF)

/-- Joint `C¹` regularity of the microscopic partial derivative `∂_{y_i} F(x, y)` for a jointly
`C²` two-scale field `F`. -/
theorem contDiffAt_partialDeriv_snd {F : ℝ^d → ℝ^d → E} {x y : ℝ^d} (i : Fin d)
    (hF : ContDiffAt ℝ 2 (uncurry F) (x, y)) :
    ContDiffAt ℝ 1 (fun p : ℝ^d × ℝ^d ↦ partialDeriv i (fun w ↦ F p.1 w) p.2) (x, y) :=
  ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (partialDeriv_snd_eventuallyEq i hF)

/-- Schwarz symmetry of mixed macro–micro partial derivatives
`∂_{y_i} ∂_{x_i} F = ∂_{x_i} ∂_{y_i} F` for a jointly `C²` two-scale field `F`. -/
theorem mixed_partialDeriv_comm {F : ℝ^d → ℝ^d → E} {x y : ℝ^d} (i : Fin d)
    (hF : ContDiffAt ℝ 2 (uncurry F) (x, y)) :
    partialDeriv i (fun w ↦ partialDeriv i (fun z ↦ F z w) x) y =
      partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ F z w) y) x := by
  have hf' := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq1 : (fun w ↦ partialDeriv i (fun z ↦ F z w) x) =ᶠ[𝓝 y]
      fun w ↦ fderiv ℝ (uncurry F) (x, w) (EuclideanSpace.single i 1, 0) :=
    (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun w ↦ (x, w)) y).eventually
      (partialDeriv_fst_eventuallyEq i hF)
  have heq2 : (fun z ↦ partialDeriv i (fun w ↦ F z w) y) =ᶠ[𝓝 x]
      fun z ↦ fderiv ℝ (uncurry F) (z, y) (0, EuclideanSpace.single i 1) :=
    (continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun z ↦ (z, y)) x).eventually
      (partialDeriv_snd_eventuallyEq i hF)
  rw [partialDeriv_congr_nhds i heq1, partialDeriv_congr_nhds i heq2, partialDeriv_apply,
    partialDeriv_apply]
  let e1 : ℝ^d × ℝ^d := (EuclideanSpace.single i 1, 0)
  let e2 : ℝ^d × ℝ^d := (0, EuclideanSpace.single i 1)
  have hd1 : HasFDerivAt (fun w ↦ ContinuousLinearMap.apply ℝ E e1
      (fderiv ℝ (uncurry F) (x, w))) _ y := (ContinuousLinearMap.apply ℝ E e1).hasFDerivAt.comp y
    (hf'.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y))
  have hd2 : HasFDerivAt (fun z ↦ ContinuousLinearMap.apply ℝ E e2
      (fderiv ℝ (uncurry F) (z, y))) _ x := (ContinuousLinearMap.apply ℝ E e2).hasFDerivAt.comp x
    (hf'.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y))
  change fderiv ℝ (fun w ↦ ContinuousLinearMap.apply ℝ E e1 (fderiv ℝ (uncurry F) (x, w))) y _ =
    fderiv ℝ (fun z ↦ ContinuousLinearMap.apply ℝ E e2 (fderiv ℝ (uncurry F) (z, y))) x _
  rw [hd1.fderiv, hd2.fderiv]; simp [e1, e2, (hF.isSymmSndFDerivAt (by simp)).eq]

/-- Explicit second-order two-scale Laplacian decomposition showing both mixed cross-derivative
sums `∑ i, (∂_{x_i} ∂_{y_i} F + ∂_{y_i} ∂_{x_i} F)`. -/
theorem laplacian_twoScaleEval_decomp (ε : ℝ) {F : ℝ^d → ℝ^d → E} {x : ℝ^d}
    (hF : ContDiffAt ℝ 2 (uncurry F) (x, ε⁻¹ • x)) :
    Δ (twoScaleEval ε F) x = Δ (fun z ↦ F z (ε⁻¹ • x)) x + ε⁻¹ • (∑ i : Fin d,
      (partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ F z w) (ε⁻¹ • x)) x +
       partialDeriv i (fun w ↦ partialDeriv i (fun z ↦ F z w) x) (ε⁻¹ • x))) +
      (ε ^ 2)⁻¹ • Δ (fun y ↦ F x y) (ε⁻¹ • x) := by
  have hdiag : ContDiffAt ℝ ∞ (fun z : ℝ^d ↦ (z, ε⁻¹ • z)) x :=
    contDiffAt_id.prodMk (contDiffAt_id.const_smul ε⁻¹)
  have hts : ContDiffAt ℝ 2 (twoScaleEval ε F) x := by
    change ContDiffAt ℝ 2 (uncurry F ∘ fun z ↦ (z, ε⁻¹ • z)) x
    exact hF.comp x (hdiag.of_le (by simp))
  have hfst : ContDiffAt ℝ 2 (fun z ↦ F z (ε⁻¹ • x)) x :=
    hF.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hsnd : ContDiffAt ℝ 2 (fun y ↦ F x y) (ε⁻¹ • x) :=
    hF.comp (ε⁻¹ • x) (contDiffAt_const.prodMk contDiffAt_id)
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hts,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hfst,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hsnd]
  have hterm : ∀ i : Fin d, partialDeriv i (partialDeriv i (twoScaleEval ε F)) x =
      partialDeriv i (partialDeriv i (fun z ↦ F z (ε⁻¹ • x))) x +
        ε⁻¹ • (partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ F z w) (ε⁻¹ • x)) x +
          partialDeriv i (fun w ↦ partialDeriv i (fun z ↦ F z w) x) (ε⁻¹ • x)) +
        (ε ^ 2)⁻¹ • partialDeriv i (partialDeriv i (fun y ↦ F x y)) (ε⁻¹ • x) := by
    intro i; let Gx : ℝ^d → ℝ^d → E := fun z w ↦ partialDeriv i (fun u ↦ F u w) z
    let Gy : ℝ^d → ℝ^d → E := fun z w ↦ partialDeriv i (fun v ↦ F z v) w
    have hGx := (contDiffAt_partialDeriv_fst i hF).differentiableAt one_ne_zero
    have hGy := (contDiffAt_partialDeriv_snd i hF).differentiableAt one_ne_zero
    have hev : partialDeriv i (twoScaleEval ε F) =ᶠ[𝓝 x]
        fun z ↦ twoScaleEval ε Gx z + ε⁻¹ • twoScaleEval ε Gy z := by
      filter_upwards [hdiag.continuousAt.eventually
        ((hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num))] with z hz
      exact partialDeriv_twoScaleEval ε i hz
    have hGxd := differentiableAt_twoScaleEval (F := Gx) hGx
    have hGyd := differentiableAt_twoScaleEval (F := Gy) hGy
    have hGyds : DifferentiableAt ℝ (fun z ↦ ε⁻¹ • twoScaleEval ε Gy z) x := hGyd.const_smul ε⁻¹
    rw [partialDeriv_congr_nhds i hev, partialDeriv_add i hGxd hGyds,
      partialDeriv_const_smul i ε⁻¹ hGyd,
      partialDeriv_twoScaleEval ε i (F := Gx) hGx, partialDeriv_twoScaleEval ε i (F := Gy) hGy]
    simp only [Gx, Gy, smul_add, smul_smul, show ε⁻¹ * ε⁻¹ = (ε ^ 2)⁻¹ by ring]; abel
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  simp only [Finset.sum_add_distrib, smul_add]

/-- Two-scale Laplacian chain rule for `C²` fields. -/
theorem laplacian_twoScaleEval (ε : ℝ) {F : ℝ^d → ℝ^d → E} {x : ℝ^d}
    (hF : ContDiffAt ℝ 2 (uncurry F) (x, ε⁻¹ • x)) :
    Δ (twoScaleEval ε F) x = Δ (fun z ↦ F z (ε⁻¹ • x)) x +
      (2 * ε⁻¹) • mixedLaplacian F x (ε⁻¹ • x) + (ε ^ 2)⁻¹ • Δ (fun y ↦ F x y) (ε⁻¹ • x) := by
  rw [laplacian_twoScaleEval_decomp ε hF, mixedLaplacian_apply]
  have hsum : (∑ i : Fin d, (partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ F z w) (ε⁻¹ • x)) x +
        partialDeriv i (fun w ↦ partialDeriv i (fun z ↦ F z w) x) (ε⁻¹ • x))) = (2 : ℝ) •
      ∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ F z w) (ε⁻¹ • x)) x := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mixed_partialDeriv_comm i hF, two_smul]
  rw [hsum, smul_smul, mul_comm ε⁻¹ 2]

/-- Identity connecting `2 * mixedLaplacian` to macro/micro gradient divergences. -/
theorem two_mul_mixedLaplacian_eq_spatialDiv_spatialGrad {f : ℝ^d → ℝ^d → ℝ} {x y : ℝ^d}
    (hf : ContDiffAt ℝ 2 (uncurry f) (x, y)) :
    2 * mixedLaplacian f x y = spatialDiv (fun z ↦ spatialGrad (fun w ↦ f z w) y) x +
      spatialDiv (fun w ↦ spatialGrad (fun z ↦ f z w) x) y := by
  rw [mixedLaplacian_apply, spatialDiv_apply, spatialDiv_apply, two_mul]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl) (Finset.sum_congr rfl fun i _ ↦ by
    simp only [spatialGrad_apply, mixed_partialDeriv_comm i hf])

/-- Two-scale conservative convection chain rule `div (u ⊗ v)`. -/
theorem divOuterProd_twoScaleEval (ε : ℝ) {u v : ℝ^d → ℝ^d → ℝ^d} {x : ℝ^d}
    (hu : DifferentiableAt ℝ (uncurry u) (x, ε⁻¹ • x))
    (hv : DifferentiableAt ℝ (uncurry v) (x, ε⁻¹ • x)) :
    divOuterProd (twoScaleEval ε u) (twoScaleEval ε v) x =
      divOuterProd (fun z ↦ u z (ε⁻¹ • x)) (fun z ↦ v z (ε⁻¹ • x)) x +
        ε⁻¹ • divOuterProd (fun y ↦ u x y) (fun y ↦ v x y) (ε⁻¹ • x) := by
  ext i; simp only [divOuterProd_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : DifferentiableAt ℝ (uncurry fun a b ↦ u a b i * v a b j) (x, ε⁻¹ • x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, ε⁻¹ • x) hu).fun_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp (x, ε⁻¹ • x) hv)
  simpa only [twoScaleEval_def, smul_eq_mul] using partialDeriv_twoScaleEval ε j hp

/-- Two-scale velocity-gradient matrix chain rule `gradMatrix (twoScaleEval ε v)`. -/
theorem gradMatrix_twoScaleEval (ε : ℝ) {v : ℝ^d → ℝ^d → ℝ^d} {x : ℝ^d}
    (hv : DifferentiableAt ℝ (uncurry v) (x, ε⁻¹ • x)) :
    gradMatrix (twoScaleEval ε v) x = gradMatrix (fun z ↦ v z (ε⁻¹ • x)) x +
      ε⁻¹ • gradMatrix (fun y ↦ v x y) (ε⁻¹ • x) := by
  ext i j; simp only [gradMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hvi : DifferentiableAt ℝ (uncurry fun a b ↦ v a b i) (x, ε⁻¹ • x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, ε⁻¹ • x) hv
  simpa only [twoScaleEval_def, smul_eq_mul] using partialDeriv_twoScaleEval ε j hvi

/-- Two-scale symmetric gradient chain rule for `symmGrad`. -/
theorem symmGrad_twoScaleEval (ε : ℝ) {v : ℝ^d → ℝ^d → ℝ^d} {x : ℝ^d}
    (hv : DifferentiableAt ℝ (uncurry v) (x, ε⁻¹ • x)) :
    symmGrad (twoScaleEval ε v) x = symmGrad (fun z ↦ v z (ε⁻¹ • x)) x +
      ε⁻¹ • symmGrad (fun y ↦ v x y) (ε⁻¹ • x) := by
  ext i j; simp only [symmGrad_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hvi : DifferentiableAt ℝ (uncurry fun a b ↦ v a b i) (x, ε⁻¹ • x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, ε⁻¹ • x) hv
  have hvj : DifferentiableAt ℝ (uncurry fun a b ↦ v a b j) (x, ε⁻¹ • x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp (x, ε⁻¹ • x) hv
  have h1 := partialDeriv_twoScaleEval ε j hvi; have h2 := partialDeriv_twoScaleEval ε i hvj
  change partialDeriv j (fun y ↦ twoScaleEval ε v y i) x = _ at h1
  change partialDeriv i (fun y ↦ twoScaleEval ε v y j) x = _ at h2
  simp only [smul_eq_mul] at h1 h2; rw [h1, h2]; ring
end DifferentialRules
end TwoScaleCalculus

/-! ### 2. Asymptotic Expansion Algebra -/

section AsymptoticAlgebra

/-- Two-term asymptotic expansion `ψ₀ + ε • ψ₁`. -/
@[expose] def twoTermExpand {α : Type*} [AddCommMonoid α] [Module ℝ α] (ε : ℝ) (ψ₀ ψ₁ : α) : α :=
  ψ₀ + ε • ψ₁
theorem twoTermExpand_def {α : Type*} [AddCommMonoid α] [Module ℝ α] (ε : ℝ) (ψ₀ ψ₁ : α) :
    twoTermExpand ε ψ₀ ψ₁ = ψ₀ + ε • ψ₁ := rfl
@[simp] theorem twoTermExpand_zero_eps {α : Type*} [AddCommMonoid α] [Module ℝ α] (ψ₀ ψ₁ : α) :
    twoTermExpand 0 ψ₀ ψ₁ = ψ₀ := by simp [twoTermExpand_def]
theorem twoTermExpand_real (ε a b : ℝ) : twoTermExpand ε a b = a + ε * b := rfl

/-- Three-term asymptotic expansion `ψ₀ + ε • ψ₁ + ε ^ 2 • ψ₂`. -/
@[expose] def threeTermExpand {α : Type*} [AddCommMonoid α] [Module ℝ α] (ε : ℝ) (ψ₀ ψ₁ ψ₂ : α) :
    α := ψ₀ + ε • ψ₁ + ε ^ 2 • ψ₂
theorem threeTermExpand_def {α : Type*} [AddCommMonoid α] [Module ℝ α] (ε : ℝ) (ψ₀ ψ₁ ψ₂ : α) :
    threeTermExpand ε ψ₀ ψ₁ ψ₂ = ψ₀ + ε • ψ₁ + ε ^ 2 • ψ₂ := rfl
theorem threeTermExpand_real (ε a b c : ℝ) : threeTermExpand ε a b c = a + ε * b + ε ^ 2 * c := rfl

/-- Two-scale field `ψ₀(t, x, ε⁻¹ • x) + ε • ψ₁(t, x, ε⁻¹ • x)`. -/
@[expose] def twoScaleField {d : ℕ} {α : Type*} [AddCommMonoid α] [Module ℝ α] (ε : ℝ)
    (ψ₀ ψ₁ : ℝ → ℝ^d → ℝ^d → α) (t : ℝ) (x : ℝ^d) : α :=
  twoScaleEval ε (fun z w ↦ twoTermExpand ε (ψ₀ t z w) (ψ₁ t z w)) x
theorem twoScaleField_def {d : ℕ} {α : Type*} [AddCommMonoid α] [Module ℝ α] (ε : ℝ)
    (ψ₀ ψ₁ : ℝ → ℝ^d → ℝ^d → α) (t : ℝ) (x : ℝ^d) : twoScaleField ε ψ₀ ψ₁ t x =
      twoScaleEval ε (fun z w ↦ twoTermExpand ε (ψ₀ t z w) (ψ₁ t z w)) x := rfl
@[simp, grind =] theorem twoScaleField_apply {d : ℕ} {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (ε : ℝ) (ψ₀ ψ₁ : ℝ → ℝ^d → ℝ^d → α) (t : ℝ) (x : ℝ^d) :
    twoScaleField ε ψ₀ ψ₁ t x = ψ₀ t x (ε⁻¹ • x) + ε • ψ₁ t x (ε⁻¹ • x) := rfl

/-- Exact polynomial expansion of `dimlessLinearProp` along `u₀ + ε * u₁ + ε ^ 2 * r`. -/
theorem dimlessLinearProp_twoTerm (ratio u₀ u₁ r ε : ℝ) :
    dimlessLinearProp ratio (u₀ + ε * u₁ + ε ^ 2 * r) =
      dimlessLinearProp ratio u₀ + ε * (u₁ * (ratio - 1)) + ε ^ 2 * (r * (ratio - 1)) := by
  simp only [dimlessLinearProp_def]; ring

/-- Exact polynomial expansion of `dimlessLinearProp` along `twoTermExpand ε u₀ u₁`. -/
theorem dimlessLinearProp_twoTermExpand (ratio u₀ u₁ ε : ℝ) :
    dimlessLinearProp ratio (twoTermExpand ε u₀ u₁) =
      dimlessLinearProp ratio u₀ + ε * (u₁ * (ratio - 1)) := by
  simpa [twoTermExpand_real] using dimlessLinearProp_twoTerm ratio u₀ u₁ 0 ε

/-- Exact $O(\varepsilon^2)$ Taylor decomposition of `doubleWellDeriv` along
`threeTermExpand ε u₀ u₁ r`. -/
theorem doubleWellDeriv_threeTermExpand (u₀ u₁ r ε : ℝ) :
    doubleWellDeriv (threeTermExpand ε u₀ u₁ r) =
      doubleWellDeriv u₀ + ε * (u₁ * doubleWellSecondDeriv u₀) +
        ε ^ 2 * (r * doubleWellSecondDeriv u₀ + 48 * (2 * u₀ - 1) * (u₁ + ε * r) ^ 2 +
          32 * ε * (u₁ + ε * r) ^ 3) := by
  simpa only [threeTermExpand_real] using doubleWellDeriv_taylor_poly u₀ u₁ r ε

/-- Exact polynomial expansion of `doubleWellDeriv` along `twoTermExpand ε u₀ u₁`. -/
theorem doubleWellDeriv_twoTermExpand (u₀ u₁ ε : ℝ) : doubleWellDeriv (twoTermExpand ε u₀ u₁) =
    doubleWellDeriv u₀ + ε * (u₁ * doubleWellSecondDeriv u₀) +
      ε ^ 2 * (48 * (2 * u₀ - 1) * u₁ ^ 2 + 32 * ε * u₁ ^ 3) := by
  simpa only [threeTermExpand_real, twoTermExpand_real, mul_zero, zero_mul, add_zero, zero_add]
    using doubleWellDeriv_threeTermExpand u₀ u₁ 0 ε

/-- Exact polynomial expansion of `√(2 P(u))` on `[0, 1]` along `twoTermExpand ε u₀ u₁`. -/
theorem sqrt_two_mul_doubleWell_twoTermExpand {u₀ u₁ ε : ℝ}
    (hu₀ : u₀ ∈ Set.Icc 0 1) (hu : twoTermExpand ε u₀ u₁ ∈ Set.Icc 0 1) :
    Real.sqrt (2 * doubleWell (twoTermExpand ε u₀ u₁)) = Real.sqrt (2 * doubleWell u₀) +
      ε * (4 * u₁ * (1 - 2 * u₀)) - ε ^ 2 * (4 * u₁ ^ 2) := by
  rw [sqrt_two_mul_doubleWell_eq hu, sqrt_two_mul_doubleWell_eq hu₀, twoTermExpand_real]; ring

/-- `HasDerivAt` coefficient extraction at `0` for `δ ↦ c₀ + δ • c₁ + δ ^ 2 • R δ` when `R`
is continuous at `0`. -/
theorem hasDerivAt_twoTerm_add_sq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c₀ c₁ : E) {R : ℝ → E} (hR : ContinuousAt R 0) :
    HasDerivAt (fun δ : ℝ ↦ c₀ + δ • c₁ + δ ^ 2 • R δ) c₁ 0 := by
  have h1 : HasDerivAt (fun δ : ℝ ↦ c₀ + δ • c₁) c₁ 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const c₁).const_add c₀
  have h2 : HasDerivAt (fun δ : ℝ ↦ δ ^ 2 • R δ) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : ContinuousAt (fun t : ℝ ↦ t • R t) 0 := continuousAt_id.smul hR
    have ht : Filter.Tendsto (fun t : ℝ ↦ t • R t) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, mul_zero, zero_smul, sub_zero, smul_smul, pow_two]
    rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  simpa only [add_zero] using h1.fun_add h2

end AsymptoticAlgebra

/-! ### 3. Shared Two-Scale Spatial and Tensor Operator Rules -/

section SharedOperatorRules
variable {d : ℕ}

/-- Pointwise additivity of `spatialGrad` at `x` for differentiable scalar fields. -/
theorem twoScale_spatialGrad_add {f g : ℝ^d → ℝ} {x : ℝ^d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun z ↦ f z + g z) x = spatialGrad f x + spatialGrad g x := by
  ext i; simp only [spatialGrad_apply, PiLp.add_apply]; exact partialDeriv_add i hf hg

/-- Pointwise scalar homogeneity of `spatialGrad` at `x` for a differentiable scalar field. -/
theorem twoScale_spatialGrad_const_smul {f : ℝ^d → ℝ} {x : ℝ^d} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) : spatialGrad (fun z ↦ c * f z) x = c • spatialGrad f x := by
  ext i; simp only [spatialGrad_apply, PiLp.smul_apply, smul_eq_mul]
  simpa only [smul_eq_mul] using partialDeriv_const_smul i c hf

/-- Pointwise additivity of `spatialDiv` at `x` for differentiable vector fields. -/
theorem twoScale_spatialDiv_add {u v : ℝ^d → ℝ^d} {x : ℝ^d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun z ↦ u z + v z) x = spatialDiv u x + spatialDiv v x := by
  simp only [spatialDiv_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui : DifferentiableAt ℝ (fun z ↦ u z i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  have hvi : DifferentiableAt ℝ (fun z ↦ v z i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv
  simpa only [PiLp.add_apply] using partialDeriv_add i hui hvi

/-- Pointwise scalar homogeneity of `spatialDiv` at `x` for a differentiable vector field. -/
theorem twoScale_spatialDiv_const_smul {u : ℝ^d → ℝ^d} {x : ℝ^d} (c : ℝ)
    (hu : DifferentiableAt ℝ u x) : spatialDiv (fun z ↦ c • u z) x = c * spatialDiv u x := by
  simp only [spatialDiv_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui : DifferentiableAt ℝ (fun z ↦ u z i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  simpa only [PiLp.smul_apply, smul_eq_mul] using partialDeriv_const_smul i c hui

/-- Two-scale divergence expansion of a three-term polynomial `F₀ + ε F₁ + ε² F₂` for `ε ≠ 0`. -/
theorem spatialDiv_twoScale_poly3 {ε : ℝ} (hε : ε ≠ 0) {F₀ F₁ F₂ : ℝ^d → ℝ^d → ℝ^d}
    {x : ℝ^d} (h0 : DifferentiableAt ℝ (uncurry F₀) (x, ε⁻¹ • x))
    (h1 : DifferentiableAt ℝ (uncurry F₁) (x, ε⁻¹ • x))
    (h2 : DifferentiableAt ℝ (uncurry F₂) (x, ε⁻¹ • x)) : let y := ε⁻¹ • x
    spatialDiv (fun z ↦ twoScaleEval ε F₀ z +
        (ε • twoScaleEval ε F₁ z + ε ^ 2 • twoScaleEval ε F₂ z)) x =
      ε⁻¹ * spatialDiv (F₀ x) y + (spatialDiv (fun z ↦ F₀ z y) x + spatialDiv (F₁ x) y) +
      ε * (spatialDiv (fun z ↦ F₁ z y) x + spatialDiv (F₂ x) y) +
      ε ^ 2 * spatialDiv (fun z ↦ F₂ z y) x := by
  intro y
  have hd0 := differentiableAt_twoScaleEval h0
  have hd1 := differentiableAt_twoScaleEval h1
  have hd2 := differentiableAt_twoScaleEval h2
  have hd1s : DifferentiableAt ℝ (fun z ↦ ε • twoScaleEval ε F₁ z) x := hd1.const_smul ε
  have hd2s : DifferentiableAt ℝ (fun z ↦ ε ^ 2 • twoScaleEval ε F₂ z) x := hd2.const_smul (ε ^ 2)
  rw [twoScale_spatialDiv_add hd0 (hd1s.fun_add hd2s), twoScale_spatialDiv_add hd1s hd2s,
    twoScale_spatialDiv_const_smul ε hd1, twoScale_spatialDiv_const_smul (ε ^ 2) hd2,
    spatialDiv_twoScaleEval ε h0, spatialDiv_twoScaleEval ε h1, spatialDiv_twoScaleEval ε h2]
  dsimp only [y]; field_simp; ring

/-- Entrywise additivity of matrix divergence `divMatrix` at `x`. -/
theorem twoScale_divMatrix_add {σ₁ σ₂ : ℝ^d → Matrix (Fin d) (Fin d) ℝ} {x : ℝ^d}
    (h1 : ∀ i j, DifferentiableAt ℝ (fun z ↦ σ₁ z i j) x)
    (h2 : ∀ i j, DifferentiableAt ℝ (fun z ↦ σ₂ z i j) x) :
    divMatrix (fun z ↦ σ₁ z + σ₂ z) x = divMatrix σ₁ x + divMatrix σ₂ x := by
  ext i; simp only [divMatrix_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [Matrix.add_apply] using partialDeriv_add j (h1 i j) (h2 i j)

/-- Entrywise scalar homogeneity of matrix divergence `divMatrix` at `x`. -/
theorem twoScale_divMatrix_const_smul {σ : ℝ^d → Matrix (Fin d) (Fin d) ℝ} {x : ℝ^d} (c : ℝ)
    (h : ∀ i j, DifferentiableAt ℝ (fun z ↦ σ z i j) x) :
    divMatrix (fun z ↦ c • σ z) x = c • divMatrix σ x := by
  ext i; simp only [divMatrix_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [Matrix.smul_apply, smul_eq_mul] using partialDeriv_const_smul j c (h i j)

/-- Local congruence of `divMatrix` for matrix fields agreeing on a neighborhood of `x`. -/
theorem twoScale_divMatrix_congr_nhds {σ₁ σ₂ : ℝ^d → Matrix (Fin d) (Fin d) ℝ} {x : ℝ^d}
    (h : σ₁ =ᶠ[𝓝 x] σ₂) : divMatrix σ₁ x = divMatrix σ₂ x := by
  ext i; simp only [divMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦
    partialDeriv_congr_nhds j (h.mono fun _ hz ↦ congrArg (fun M ↦ M i j) hz)

/-- Two-scale matrix divergence chain rule for `divMatrix (twoScaleEval ε σ)`. -/
theorem divMatrix_twoScaleEval (ε : ℝ) {σ : ℝ^d → ℝ^d → Matrix (Fin d) (Fin d) ℝ} {x : ℝ^d}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun p : ℝ^d × ℝ^d ↦ σ p.1 p.2 i j) (x, ε⁻¹ • x)) :
    divMatrix (twoScaleEval ε σ) x = divMatrix (fun z ↦ σ z (ε⁻¹ • x)) x +
      ε⁻¹ • divMatrix (fun y ↦ σ x y) (ε⁻¹ • x) := by
  ext i; simp only [divMatrix_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : DifferentiableAt ℝ (uncurry fun a b ↦ σ a b i j) (x, ε⁻¹ • x) := hσ i j
  simpa only [twoScaleEval_def, smul_eq_mul] using partialDeriv_twoScaleEval ε j hij

/-- Additivity of `divMatrix` with a scaled two-scale matrix field `σ + c • twoScaleEval ε κ`. -/
theorem divMatrix_add_twoScale_smul {ε c : ℝ} {σ : ℝ^d → Matrix (Fin d) (Fin d) ℝ}
    {κ : ℝ^d → ℝ^d → Matrix (Fin d) (Fin d) ℝ} {x : ℝ^d}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun z ↦ σ z i j) x)
    (hκ : ∀ i j, DifferentiableAt ℝ (fun p : ℝ^d × ℝ^d ↦ κ p.1 p.2 i j) (x, ε⁻¹ • x)) :
    divMatrix (fun z ↦ σ z + c • twoScaleEval ε κ z) x = divMatrix σ x +
      c • (divMatrix (fun z ↦ κ z (ε⁻¹ • x)) x + ε⁻¹ • divMatrix (κ x) (ε⁻¹ • x)) := by
  have hd : ∀ i j, DifferentiableAt ℝ (fun z ↦ twoScaleEval ε κ z i j) x := fun i j ↦
    differentiableAt_twoScaleEval (F := fun a b ↦ κ a b i j) (hκ i j)
  have hadd := twoScale_divMatrix_add (σ₁ := σ) (σ₂ := fun z ↦ c • twoScaleEval ε κ z)
    hσ (fun i j ↦ (hd i j).const_mul c)
  rw [hadd, twoScale_divMatrix_const_smul c hd, divMatrix_twoScaleEval ε hκ]

/-- Two-scale matrix divergence expansion of a five-term linear combination of two-scale tensors. -/
theorem divMatrix_twoScale_poly5 {ε c0 c1 c2 c3 c4 : ℝ}
    {κ₀ κ₁ κ₂ κ₃ κ₄ : ℝ^d → ℝ^d → Matrix (Fin d) (Fin d) ℝ} {x : ℝ^d}
    (h0 : ∀ i j, DifferentiableAt ℝ (fun p : ℝ^d × ℝ^d ↦ κ₀ p.1 p.2 i j) (x, ε⁻¹ • x))
    (h1 : ∀ i j, DifferentiableAt ℝ (fun p : ℝ^d × ℝ^d ↦ κ₁ p.1 p.2 i j) (x, ε⁻¹ • x))
    (h2 : ∀ i j, DifferentiableAt ℝ (fun p : ℝ^d × ℝ^d ↦ κ₂ p.1 p.2 i j) (x, ε⁻¹ • x))
    (h3 : ∀ i j, DifferentiableAt ℝ (fun p : ℝ^d × ℝ^d ↦ κ₃ p.1 p.2 i j) (x, ε⁻¹ • x))
    (h4 : ∀ i j, DifferentiableAt ℝ (fun p : ℝ^d × ℝ^d ↦ κ₄ p.1 p.2 i j) (x, ε⁻¹ • x)) :
    let y := ε⁻¹ • x
    divMatrix (fun z ↦ c0 • twoScaleEval ε κ₀ z + c1 • twoScaleEval ε κ₁ z +
        c2 • twoScaleEval ε κ₂ z + c3 • twoScaleEval ε κ₃ z + c4 • twoScaleEval ε κ₄ z) x =
      c0 • (divMatrix (fun z ↦ κ₀ z y) x + ε⁻¹ • divMatrix (κ₀ x) y) +
      c1 • (divMatrix (fun z ↦ κ₁ z y) x + ε⁻¹ • divMatrix (κ₁ x) y) +
      c2 • (divMatrix (fun z ↦ κ₂ z y) x + ε⁻¹ • divMatrix (κ₂ x) y) +
      c3 • (divMatrix (fun z ↦ κ₃ z y) x + ε⁻¹ • divMatrix (κ₃ x) y) +
      c4 • (divMatrix (fun z ↦ κ₄ z y) x + ε⁻¹ • divMatrix (κ₄ x) y) := by
  have hd : ∀ (c : ℝ) (κ : ℝ^d → ℝ^d → Matrix (Fin d) (Fin d) ℝ),
      (∀ i j, DifferentiableAt ℝ (fun p : ℝ^d × ℝ^d ↦ κ p.1 p.2 i j) (x, ε⁻¹ • x)) →
      ∀ i j, DifferentiableAt ℝ (fun z ↦ (c • twoScaleEval ε κ z) i j) x := fun c κ hk i j ↦
    (differentiableAt_twoScaleEval (F := fun a b ↦ κ a b i j) (hk i j)).const_mul c
  have h0d : ∀ i j, DifferentiableAt ℝ (fun z ↦ twoScaleEval ε κ₀ z i j) x := fun i j ↦
    differentiableAt_twoScaleEval (F := fun a b ↦ κ₀ a b i j) (h0 i j)
  have ha4 := divMatrix_add_twoScale_smul (c := c4) (σ := fun z ↦ c0 • twoScaleEval ε κ₀ z +
      c1 • twoScaleEval ε κ₁ z + c2 • twoScaleEval ε κ₂ z + c3 • twoScaleEval ε κ₃ z)
    (fun i j ↦ (((hd c0 κ₀ h0 i j).fun_add (hd c1 κ₁ h1 i j)).fun_add
      (hd c2 κ₂ h2 i j)).fun_add (hd c3 κ₃ h3 i j)) h4
  have ha3 := divMatrix_add_twoScale_smul (c := c3) (σ := fun z ↦ c0 • twoScaleEval ε κ₀ z +
      c1 • twoScaleEval ε κ₁ z + c2 • twoScaleEval ε κ₂ z)
    (fun i j ↦ ((hd c0 κ₀ h0 i j).fun_add (hd c1 κ₁ h1 i j)).fun_add (hd c2 κ₂ h2 i j)) h3
  have ha2 := divMatrix_add_twoScale_smul (c := c2)
    (σ := fun z ↦ c0 • twoScaleEval ε κ₀ z + c1 • twoScaleEval ε κ₁ z)
    (fun i j ↦ (hd c0 κ₀ h0 i j).fun_add (hd c1 κ₁ h1 i j)) h2
  have ha1 := divMatrix_add_twoScale_smul (c := c1) (σ := fun z ↦ c0 • twoScaleEval ε κ₀ z)
    (hd c0 κ₀ h0) h1
  rw [ha4, ha3, ha2, ha1, twoScale_divMatrix_const_smul c0 h0d, divMatrix_twoScaleEval ε h0]

/-- Two-scale normal derivative chain rule for scalar fields. -/
theorem normalDeriv_twoScaleEval (ε : ℝ) {f : ℝ^d → ℝ^d → ℝ} {n x : ℝ^d}
    (hf : DifferentiableAt ℝ (uncurry f) (x, ε⁻¹ • x)) :
    TauCeti.Manifold.normalDeriv (fun _ ↦ n) (twoScaleEval ε f) x =
      TauCeti.Manifold.normalDeriv (fun _ ↦ n) (fun z ↦ f z (ε⁻¹ • x)) x +
        ε⁻¹ * TauCeti.Manifold.normalDeriv (fun _ ↦ n) (fun y ↦ f x y) (ε⁻¹ • x) := by
  simp only [TauCeti.Manifold.normalDeriv_eq_inner_gradient, ← spatialGrad_eq_gradient,
    spatialGrad_twoScaleEval ε hf, inner_add_left, real_inner_smul_left]

/-- Two-scale tangential normal derivative chain rule for vector fields. -/
theorem tangentialNormalDeriv_twoScaleEval (ε : ℝ) {v : ℝ^d → ℝ^d → ℝ^d} {n x : ℝ^d}
    (hv : DifferentiableAt ℝ (uncurry v) (x, ε⁻¹ • x)) :
    tangentialNormalDeriv (twoScaleEval ε v) n x =
      tangentialNormalDeriv (fun z ↦ v z (ε⁻¹ • x)) n x +
        ε⁻¹ • tangentialNormalDeriv (fun y ↦ v x y) n (ε⁻¹ • x) := by
  rw [tangentialNormalDeriv_eq_tangentialVel_normalDerivVec (differentiableAt_twoScaleEval hv),
    tangentialNormalDeriv_eq_tangentialVel_normalDerivVec
      ((hasFDerivAt_twoScale_fst hv).differentiableAt),
    tangentialNormalDeriv_eq_tangentialVel_normalDerivVec
      ((hasFDerivAt_twoScale_snd hv).differentiableAt), normalDerivVec_def, normalDerivVec_def,
    normalDerivVec_def, (hasFDerivAt_twoScaleEval ε hv).fderiv, add_apply, smul_apply,
    tangentialVel_add, tangentialVel_smul]

end SharedOperatorRules

end Papers.arxiv_2306_17644
