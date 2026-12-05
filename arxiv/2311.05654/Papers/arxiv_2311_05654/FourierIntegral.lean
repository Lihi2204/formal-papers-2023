module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Toan Nguyen, "A short proof of
   Lagrange-Good formula using Dirac delta function", arXiv:2311.05654v1,
   https://arxiv.org/abs/2311.05654v1. Original paper copyright (c) 2023 Minh-Toan Nguyen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05654.ImplicitDiffeo

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Fourier Integral Representation and Uniform Decay Estimates

This module establishes the Fourier integral representation `I(x)` from Section 3 of Minh-Toan
Nguyen's *A short proof of Lagrange-Good formula using Dirac delta function* (`arXiv:2311.05654v1`):

- Multiplication of a class `\mathcal{C}` test function `φ` by coordinate products `∏_{j ∈ α} F_j`
  (`classCFunMulProd`).
- The inner Fourier integral `lagrangeInnerIntegral` and full derivative-weighted Fourier integral
  `lagrangeFourierDerivIntegral` / `lagrangeFourierIntegral`.
- Equality of `lagrangeRatio F φ x` and `lagrangeFourierIntegral F φ x` on the contraction
  neighborhood.
- Change of variables to `𝓕 (pullbackKernel F ψ x)` and uniform polynomial decay in `ξ` for
  `x ∈ closedBall 0 ε` via `TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset`.

## Main declarations

- `Papers.arxiv_2311_05654.classCFunMulProd`: `φ(u) * ∏_{j ∈ α} F_j(u)` as a `ClassCFun n`.
- `Papers.arxiv_2311_05654.lagrangeInnerIntegral`: the inner `u`-integral.
- `Papers.arxiv_2311_05654.lagrangeFourierDerivIntegral`: derivative-weighted `(ξ, u)`-integral.
- `Papers.arxiv_2311_05654.lagrangeFourierIntegral`: the Fourier integral `I(x)`.
- `Papers.arxiv_2311_05654.lagrangeRatio_eq_lagrangeFourierIntegral`: equality of the Jacobian
  ratio and Fourier integral `I(x)` in the contraction ball.
- `Papers.arxiv_2311_05654.continuous_lagrangeInnerIntegral`: continuity in `ξ`.
- `Papers.arxiv_2311_05654.exists_unif_bound_lagrangeInnerIntegral`: uniform rapid decay in `ξ`
  on `closedBall 0 (1 / (2 * (L + 1)))`.

## Source correspondence

- `lagrange-good.tex` (`arXiv:2311.05654v1`):
  - Section 3: Fourier representation `I(x)` and uniform integrability estimates.
-/

public section

namespace Papers.arxiv_2311_05654

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions FourierTransform Matrix.Norms.Operator NNReal Real
  RealInnerProductSpace Topology

/-! ### Coordinate products in class `C` -/

section ClassCMulProd

private theorem contDiff_list_prod_classCFun {n : ℕ} (F : Fin n → ClassCFun n)
    (α : List (Fin n)) :
    ContDiff ℝ ∞ (fun u : CoordinateSpace n ↦ List.prod (α.map fun j ↦ F j u)) := by
  induction α with
  | nil => simpa using contDiff_const
  | cons j js ih =>
    simpa only [List.map_cons, List.prod_cons] using (F j).contDiff.mul ih

private theorem analyticAt_list_prod_classCFun {n : ℕ} (F : Fin n → ClassCFun n)
    (α : List (Fin n)) :
    AnalyticAt ℝ (fun u : CoordinateSpace n ↦ List.prod (α.map fun j ↦ F j u)) 0 := by
  induction α with
  | nil => simpa using analyticAt_const
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhead : AnalyticAt ℝ (fun u : CoordinateSpace n ↦ F j u) 0 := (F j).analyticAt_zero
    exact hhead.mul ih

/-- Multiply `φ : ClassCFun n` by the coordinate product `∏_{j ∈ α} F_j`. -/
noncomputable def classCFunMulProd {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n)
    (α : List (Fin n)) : ClassCFun n :=
  { toTestFun :=
      ⟨fun u ↦ φ u * List.prod (α.map fun j ↦ F j u),
        φ.contDiff.mul (contDiff_list_prod_classCFun F α),
        φ.hasCompactSupport.mul_right,
        Set.subset_univ _⟩
    analyticAt_zero := φ.analyticAt_zero.mul (analyticAt_list_prod_classCFun F α) }

/-- Pointwise evaluation of `classCFunMulProd`. -/
@[simp, grind =]
theorem classCFunMulProd_apply {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n)
    (α : List (Fin n)) (u : CoordinateSpace n) :
    classCFunMulProd F φ α u = φ u * List.prod (α.map fun j ↦ F j u) :=
  (rfl)

/-- For the empty word `[]`, `classCFunMulProd` reduces to `φ`. -/
@[simp]
theorem classCFunMulProd_nil {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n) :
    classCFunMulProd F φ [] = φ := by
  ext u
  simp

/-- Prepending `j` multiplies `classCFunMulProd F φ α` by `F j`. -/
theorem classCFunMulProd_cons {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n)
    (j : Fin n) (α : List (Fin n)) (u : CoordinateSpace n) :
    classCFunMulProd F φ (j :: α) u = classCFunMulProd F φ α u * F j u := by
  simp only [classCFunMulProd_apply, List.map_cons, List.prod_cons]
  ring

/-- The topological support of `classCFunMulProd F φ α` is contained in `tsupport φ`. -/
theorem tsupport_classCFunMulProd_subset {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n)
    (α : List (Fin n)) :
    tsupport (classCFunMulProd F φ α : CoordinateSpace n → ℝ) ⊆
      tsupport (φ : CoordinateSpace n → ℝ) := by
  refine closure_mono fun u hu ↦ ?_
  rw [Function.mem_support] at hu ⊢
  intro h0
  apply hu
  simp [h0]

/-- Evaluating `classCFunMulProd F φ (wordOfFinsupp k)` recovers `φ(u) * ∏ j, F_j(u) ^ k_j`. -/
theorem classCFunMulProd_wordOfFinsupp_apply {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) (k : Fin n →₀ ℕ) (u : CoordinateSpace n) :
    classCFunMulProd F φ (wordOfFinsupp k) u = φ u * ∏ j : Fin n, F j u ^ k j := by
  rw [classCFunMulProd_apply, list_prod_wordOfFinsupp]

end ClassCMulProd

/-! ### Fourier integrals and Eq. (211) = Eq. (215) -/

section FourierIntegrals

/-- The inner spatial integral `∫ u, ψ(u) exp(-i ⟪ξ, u - diag(x) f(u)⟫) du`. -/
noncomputable def lagrangeInnerIntegral {n : ℕ} (F : Fin n → ClassCFun n)
    (ψ : ClassCFun n) (x ξ : CoordinateSpace n) : ℂ :=
  ∫ u : CoordinateSpace n,
    (ψ u : ℂ) * Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫))

/-- Definitional formula for `lagrangeInnerIntegral`. -/
theorem lagrangeInnerIntegral_def {n : ℕ} (F : Fin n → ClassCFun n)
    (ψ : ClassCFun n) (x ξ : CoordinateSpace n) :
    lagrangeInnerIntegral F ψ x ξ =
      ∫ u : CoordinateSpace n,
        (ψ u : ℂ) * Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫)) :=
  (rfl)

/-- The derivative-weighted Fourier integral obtained by differentiating the Fourier
representation `I(x)` along coordinate directions `α : List (Fin n)`. -/
noncomputable def lagrangeFourierDerivIntegral {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) (α : List (Fin n)) (x : CoordinateSpace n) : ℂ :=
  (((2 * π : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
    ∫ ξ : CoordinateSpace n,
      (List.prod (α.map fun j ↦ Complex.I * (ξ j : ℂ))) *
        lagrangeInnerIntegral F (classCFunMulProd F φ α) x ξ

/-- Definitional formula for `lagrangeFourierDerivIntegral`. -/
theorem lagrangeFourierDerivIntegral_def {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) (α : List (Fin n)) (x : CoordinateSpace n) :
    lagrangeFourierDerivIntegral F φ α x =
      (((2 * π : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
        ∫ ξ : CoordinateSpace n,
          (List.prod (α.map fun j ↦ Complex.I * (ξ j : ℂ))) *
            lagrangeInnerIntegral F (classCFunMulProd F φ α) x ξ :=
  (rfl)

/-- The Fourier representation `I(x)` of `φ(g(x)) / det(δ_{ij} - x_i ∂_j f_i(g(x)))`. -/
noncomputable def lagrangeFourierIntegral {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) (x : CoordinateSpace n) : ℂ :=
  lagrangeFourierDerivIntegral F φ [] x

/-- Definitional formula for `lagrangeFourierIntegral`. -/
theorem lagrangeFourierIntegral_def {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) (x : CoordinateSpace n) :
    lagrangeFourierIntegral F φ x =
      (((2 * π : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
        ∫ ξ : CoordinateSpace n, lagrangeInnerIntegral F φ x ξ := by
  rw [lagrangeFourierIntegral, lagrangeFourierDerivIntegral_def]
  simp

/-- Whenever `‖x‖ * L < 1`, the Jacobian ratio `lagrangeRatio` equals the Fourier
representation `lagrangeFourierIntegral`. -/
theorem lagrangeRatio_eq_lagrangeFourierIntegral {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) {L : ℝ≥0} (hL : LipschitzWith L (fVec F))
    {x : CoordinateSpace n} (hx : ‖x‖ * (L : ℝ) < 1) :
    ((lagrangeRatio F φ x : ℝ) : ℂ) = lagrangeFourierIntegral F φ x := by
  have hdiffeo := isContDiffDiffeomorph_lagrangeMap F hL hx
  set D := hdiffeo.toContDiffDiffeomorph
  have hD_coe : (D : CoordinateSpace n → CoordinateSpace n) = lagrangeMap F x :=
    hdiffeo.coe_toContDiffDiffeomorph
  have hzero : D (lagrangeAnalyticSol F x) = 0 := by
    rw [hdiffeo.toContDiffDiffeomorph_apply]
    exact lagrangeMap_lagrangeAnalyticSol F hdiffeo
  have hdet_pos : 0 < LinearMap.det (fderiv ℝ D (lagrangeAnalyticSol F x) :
      CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) := by
    have hfd : fderiv ℝ D (lagrangeAnalyticSol F x) =
        fderiv ℝ (lagrangeMap F x) (lagrangeAnalyticSol F x) := by
      congr 1
    rw [hfd]
    exact det_fderiv_lagrangeMap_pos F hL hx (lagrangeAnalyticSol F x)
  have hf := integral_fourier_diffeomorph_eq D φ.toTestFun hzero
  have hlhs : ((φ.toTestFun (lagrangeAnalyticSol F x) /
      |LinearMap.det (fderiv ℝ D (lagrangeAnalyticSol F x) :
        CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)| : ℝ) : ℂ) =
      ((lagrangeRatio F φ x : ℝ) : ℂ) := by
    rw [ClassCFun.coe_toTestFun, abs_of_pos hdet_pos, lagrangeRatio_def]
    congr 2
  rw [hlhs] at hf
  rw [hf, lagrangeFourierIntegral_def]
  congr 2 with ξ

end FourierIntegrals

/-! ### Change of variables and uniform Fourier decay -/

section UniformDecay

private noncomputable def lagrangeDet {n : ℕ} (F : Fin n → ClassCFun n)
    (x u : CoordinateSpace n) : ℝ :=
  LinearMap.det (fderiv ℝ (lagrangeMap F x) u : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)

private noncomputable def pullbackKernel {n : ℕ} (F : Fin n → ClassCFun n) (ψ : ClassCFun n)
    (x w : CoordinateSpace n) : ℂ :=
  ((ψ (lagrangeInv F x w) / lagrangeDet F x (lagrangeInv F x w) : ℝ) : ℂ)

private theorem contDiff_lagrangeDet {n : ℕ} (F : Fin n → ClassCFun n) :
    ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ lagrangeDet F p.1 p.2) := by
  have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦ lagrangeDet F p.1 p.2) =
      fun p ↦ Matrix.det (Matrix.of fun i j : Fin n ↦
        (if i = j then (1 : ℝ) else 0) - p.1 i * coordinateDeriv [j] (F i) p.2) := by
    ext p
    exact det_fderiv_lagrangeMap_eq F p.1 p.2
  rw [heq]
  let rowsToMatrix : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := (continuous_id : Continuous (fun M : Fin n → Fin n → ℝ ↦ M)).matrixOf }
  have hmat : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ fun i j : Fin n ↦
      (if i = j then (1 : ℝ) else 0) - p.1 i * coordinateDeriv [j] (F i) p.2) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_const.sub
      (((EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ).contDiff.comp contDiff_fst).mul
        (((F i).contDiff.coordinateDeriv [j]).comp contDiff_snd))
  exact Matrix.contDiff_det.comp (rowsToMatrix.contDiff.comp hmat)

private theorem contDiffOn_pullbackKernel {n : ℕ} (F : Fin n → ClassCFun n) (ψ : ClassCFun n)
    {L : ℝ≥0} (hL : LipschitzWith L (fVec F)) :
    ContDiffOn ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ pullbackKernel F ψ p.1 p.2)
      ({x : CoordinateSpace n | ‖x‖ * (L : ℝ) < 1} ×ˢ Set.univ) := by
  have hε : ∀ x ∈ {x : CoordinateSpace n | ‖x‖ * (L : ℝ) < 1},
      IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x) :=
    fun x hx ↦ isContDiffDiffeomorph_lagrangeMap F hL hx
  have hinv := contDiffOn_lagrangeInv_of_isOpen F
    (isOpen_lt (continuous_norm.mul continuous_const) continuous_const) hε
  have hnum : ContDiffOn ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      ψ (lagrangeInv F p.1 p.2)) ({x : CoordinateSpace n | ‖x‖ * (L : ℝ) < 1} ×ˢ Set.univ) :=
    ψ.contDiff.comp_contDiffOn hinv
  have hdet : ContDiffOn ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      lagrangeDet F p.1 (lagrangeInv F p.1 p.2))
      ({x : CoordinateSpace n | ‖x‖ * (L : ℝ) < 1} ×ˢ Set.univ) :=
    (contDiff_lagrangeDet F).comp_contDiffOn (contDiffOn_fst.prodMk hinv)
  have hne : ∀ p ∈ ({x : CoordinateSpace n | ‖x‖ * (L : ℝ) < 1} ×ˢ
      (Set.univ : Set (CoordinateSpace n))),
      lagrangeDet F p.1 (lagrangeInv F p.1 p.2) ≠ 0 :=
    fun p hp ↦ (det_fderiv_lagrangeMap_pos F hL hp.1 (lagrangeInv F p.1 p.2)).ne'
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hnum.div hdet hne)

private theorem lagrangeInnerIntegral_eq_fourier_pullbackKernel {n : ℕ}
    (F : Fin n → ClassCFun n) (ψ : ClassCFun n) {L : ℝ≥0} (hL : LipschitzWith L (fVec F))
    {x : CoordinateSpace n} (hx : ‖x‖ * (L : ℝ) < 1) (ξ : CoordinateSpace n) :
    lagrangeInnerIntegral F ψ x ξ = 𝓕 (pullbackKernel F ψ x) ((2 * π)⁻¹ • ξ) := by
  have hdiffeo := isContDiffDiffeomorph_lagrangeMap F hL hx
  set D := hdiffeo.toContDiffDiffeomorph
  have hf' : ∀ u ∈ (Set.univ : Set (CoordinateSpace n)),
      HasFDerivWithinAt D (fderiv ℝ D u) Set.univ u :=
    fun u _ ↦ (D.contDiff.differentiable (by simp) u).hasFDerivAt.hasFDerivWithinAt
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (CoordinateSpace n))
    MeasurableSet.univ hf' D.injective.injOn
    (fun w ↦ Complex.exp (-(Complex.I * ⟪ξ, w⟫)) * pullbackKernel F ψ x w)
  have himg_univ : (D : CoordinateSpace n → CoordinateSpace n) '' Set.univ = Set.univ :=
    Set.image_univ.trans D.surjective.range_eq
  rw [himg_univ, Measure.restrict_univ] at hcov
  have hfou : ∫ w : CoordinateSpace n, Complex.exp (-(Complex.I * ⟪ξ, w⟫)) *
      pullbackKernel F ψ x w = 𝓕 (pullbackKernel F ψ x) ((2 * π)⁻¹ • ξ) := by
    have h1 := TauCeti.integral_exp_smul_eq_fourier (pullbackKernel F ψ x) ξ
    simp only [smul_eq_mul] at h1
    convert h1 using 4 with w
    rw [real_inner_comm]
    ring_nf
  rw [← hfou, hcov, lagrangeInnerIntegral_def]
  congr 1 with u
  have hDu : D u = lagrangeMap F x u := hdiffeo.toContDiffDiffeomorph_apply u
  have hinv_u : lagrangeInv F x (D u) = u := by
    rw [hDu]
    exact lagrangeInv_lagrangeMap F hdiffeo u
  have hdet_pos : 0 < lagrangeDet F x u := by
    exact det_fderiv_lagrangeMap_pos F hL hx u
  have hdet_eq : (fderiv ℝ (D : CoordinateSpace n → CoordinateSpace n) u).det =
      lagrangeDet F x u := by
    have hfd : fderiv ℝ D u = fderiv ℝ (lagrangeMap F x) u := by
      congr 1
    rw [ContinuousLinearMap.det, hfd, lagrangeDet]
  rw [hdet_eq, abs_of_pos hdet_pos]
  dsimp [pullbackKernel]
  rw [hinv_u, hDu]
  push_cast
  have hdet_c : (lagrangeDet F x u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdet_pos.ne'
  field_simp [hdet_c]

/-- For fixed `x` with `‖x‖ * L < 1`, `lagrangeInnerIntegral F ψ x` is continuous in `ξ`. -/
theorem continuous_lagrangeInnerIntegral {n : ℕ} (F : Fin n → ClassCFun n)
    (ψ : ClassCFun n) {L : ℝ≥0} (hL : LipschitzWith L (fVec F))
    {x : CoordinateSpace n} (hx : ‖x‖ * (L : ℝ) < 1) :
    Continuous (fun ξ : CoordinateSpace n ↦ lagrangeInnerIntegral F ψ x ξ) := by
  have hdiffeo := isContDiffDiffeomorph_lagrangeMap F hL hx
  have hcont_k : Continuous (pullbackKernel F ψ x) := by
    have h1 := (contDiffOn_pullbackKernel F ψ hL).continuousOn
    have h2 : Continuous (fun w : CoordinateSpace n ↦ (x, w)) :=
      continuous_const.prodMk continuous_id
    refine h1.comp_continuous h2 fun w ↦ ⟨hx, trivial⟩
  have hsupp_k : HasCompactSupport (pullbackKernel F ψ x) := by
    have hsub : Function.support (pullbackKernel F ψ x) ⊆
        lagrangeMap F x '' tsupport (ψ : CoordinateSpace n → ℝ) := by
      intro w hw
      rw [Function.mem_support] at hw
      have hψ_ne : ψ (lagrangeInv F x w) ≠ 0 := fun h0 ↦ hw (by simp [pullbackKernel, h0])
      refine ⟨lagrangeInv F x w, subset_tsupport _ hψ_ne, lagrangeMap_lagrangeInv F hdiffeo w⟩
    exact HasCompactSupport.of_support_subset_isCompact
      (ψ.hasCompactSupport.isCompact.image hdiffeo.contDiff.continuous) hsub
  have hint : Integrable (pullbackKernel F ψ x) :=
    hcont_k.integrable_of_hasCompactSupport hsupp_k
  have heq : (fun ξ : CoordinateSpace n ↦ lagrangeInnerIntegral F ψ x ξ) =
      fun ξ ↦ 𝓕 (pullbackKernel F ψ x) ((2 * π)⁻¹ • ξ) :=
    funext (lagrangeInnerIntegral_eq_fourier_pullbackKernel F ψ hL hx)
  rw [heq]
  exact hint.continuous_fourier.comp (continuous_const_smul _)

/-- Uniform polynomial decay in `ξ` for `lagrangeInnerIntegral F ψ x ξ` on `closedBall 0 ε` where
`ε = 1 / (2 * ((L : ℝ) + 1))`. -/
theorem exists_unif_bound_lagrangeInnerIntegral {n : ℕ} (F : Fin n → ClassCFun n)
    (ψ : ClassCFun n) {L : ℝ≥0} (hL : LipschitzWith L (fVec F)) (N : ℕ) :
    ∃ C : ℝ, ∀ x ∈ closedBall (0 : CoordinateSpace n) (1 / (2 * ((L : ℝ) + 1))),
      ∀ ξ : CoordinateSpace n,
        (1 + ‖(2 * π)⁻¹ • ξ‖) ^ N * ‖lagrangeInnerIntegral F ψ x ξ‖ ≤ C := by
  set ε₀ : ℝ := 1 / ((L : ℝ) + 1)
  set ε : ℝ := 1 / (2 * ((L : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε_eq : ε = ε₀ / 2 := by dsimp [ε, ε₀]; field_simp
  have hε_lt : ε < ε₀ := by rw [hε_eq]; linarith
  have hsub_ball : closedBall (0 : CoordinateSpace n) ε ⊆ ball (0 : CoordinateSpace n) ε₀ := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_ball_zero_iff]
    exact hx.trans_lt hε_lt
  have hball_lt : ∀ x ∈ ball (0 : CoordinateSpace n) ε₀, ‖x‖ * (L : ℝ) < 1 := fun x hx ↦ by
    have h1 : ‖x‖ < ε₀ := mem_ball_zero_iff.mp hx
    calc ‖x‖ * (L : ℝ) ≤ ε₀ * (L : ℝ) := mul_le_mul_of_nonneg_right h1.le L.2
      _ = (L : ℝ) / ((L : ℝ) + 1) := by dsimp [ε₀]; ring
      _ < 1 := (div_lt_one (by positivity)).mpr (lt_add_one (L : ℝ))
  let b : ContDiffBump (0 : CoordinateSpace n) :=
    ⟨ε, 3 * ε / 2, by linarith, by linarith⟩
  let K_glob : CoordinateSpace n × CoordinateSpace n → ℂ :=
    fun p ↦ b p.1 • pullbackKernel F ψ p.1 p.2
  have hK_cont : ContDiff ℝ ∞ K_glob := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p.1 ∈ ball (0 : CoordinateSpace n) ε₀
    · have h_open : IsOpen
          (ball (0 : CoordinateSpace n) ε₀ ×ˢ (Set.univ : Set (CoordinateSpace n))) :=
        isOpen_ball.prod isOpen_univ
      have h_on : ContDiffOn ℝ ∞ K_glob
          (ball (0 : CoordinateSpace n) ε₀ ×ˢ (Set.univ : Set (CoordinateSpace n))) :=
        ((b.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst).contDiffOn.smul
          ((contDiffOn_pullbackKernel F ψ hL).mono
            (Set.prod_mono_left fun x hx ↦ hball_lt x hx))
      exact h_on.contDiffAt (h_open.mem_nhds ⟨hp, trivial⟩)
    · have hp_out : p.1 ∈ (closedBall (0 : CoordinateSpace n) b.rOut)ᶜ := by
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
        have hle : ε₀ ≤ ‖p.1‖ := by simpa [mem_ball_zero_iff] using hp
        have hrout : b.rOut < ε₀ := by
          have : b.rOut = 3 / 4 * ε₀ := by dsimp [b]; rw [hε_eq]; ring
          rw [this]
          linarith
        exact hrout.trans_le hle
      have h_ev : K_glob =ᶠ[𝓝 p] 0 := by
        have h_open : IsOpen ((closedBall (0 : CoordinateSpace n) b.rOut)ᶜ ×ˢ
            (Set.univ : Set (CoordinateSpace n))) :=
          (isClosed_closedBall.isOpen_compl).prod isOpen_univ
        filter_upwards [h_open.mem_nhds ⟨hp_out, trivial⟩] with q hq
        have hq' : dist q.1 0 > b.rOut := by simpa [mem_closedBall] using hq.1
        dsimp [K_glob]
        rw [b.zero_of_le_dist hq'.le]
        simp
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq h_ev
  obtain ⟨R_ψ, hR_ψ⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : CoordinateSpace n)
  have hf_bdd : ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ u : CoordinateSpace n, ‖fVec F u‖ ≤ M_f := by
    obtain ⟨Rf, hRf⟩ :=
      (hasCompactSupport_fVec F).isCompact.isBounded.subset_ball (0 : CoordinateSpace n)
    obtain ⟨u₀, -, hu₀⟩ := (isCompact_closedBall (0 : CoordinateSpace n) (max Rf 1)).exists_isMaxOn
      ⟨0, mem_closedBall_self (by positivity)⟩ (contDiff_fVec F).continuous.norm.continuousOn
    refine ⟨max ‖fVec F u₀‖ 0, le_max_right _ _, fun u ↦ ?_⟩
    by_cases hu : u ∈ closedBall (0 : CoordinateSpace n) (max Rf 1)
    · exact (hu₀ hu).trans (le_max_left _ _)
    · have hu_not : u ∉ tsupport (fVec F) := fun h ↦
        hu (ball_subset_closedBall (ball_subset_ball (le_max_left Rf 1) (hRf h)))
      rw [image_eq_zero_of_notMem_tsupport hu_not, norm_zero]
      exact le_max_right _ _
  obtain ⟨M_f, hM_f_nonneg, hM_f⟩ := hf_bdd
  set R_w : ℝ := max R_ψ 0 + ε * M_f
  have hRw_nonneg : 0 ≤ R_w := by positivity
  have h_supp : ∀ x ∈ closedBall (0 : CoordinateSpace n) ε,
      tsupport (pullbackKernel F ψ x) ⊆ closedBall (0 : CoordinateSpace n) R_w := by
    intro x hx
    refine closure_minimal (fun w hw ↦ ?_) isClosed_closedBall
    rw [Function.mem_support] at hw
    have hψ_ne : ψ (lagrangeInv F x w) ≠ 0 := fun h0 ↦ hw (by simp [pullbackKernel, h0])
    have hu_norm : ‖lagrangeInv F x w‖ ≤ max R_ψ 0 :=
      (mem_ball_zero_iff.mp (hR_ψ (subset_tsupport _ hψ_ne))).le.trans (le_max_left _ _)
    have hdiffeo := isContDiffDiffeomorph_lagrangeMap F hL (hball_lt x (hsub_ball hx))
    have hw_eq : w = lagrangeMap F x (lagrangeInv F x w) :=
      (lagrangeMap_lagrangeInv F hdiffeo w).symm
    rw [mem_closedBall_zero_iff]
    calc ‖w‖ = ‖lagrangeInv F x w - diagMul x (fVec F (lagrangeInv F x w))‖ := by
          conv_lhs => rw [hw_eq, lagrangeMap_def]
      _ ≤ ‖lagrangeInv F x w‖ + ‖diagMul x (fVec F (lagrangeInv F x w))‖ := norm_sub_le _ _
      _ ≤ max R_ψ 0 + ‖x‖ * ‖fVec F (lagrangeInv F x w)‖ :=
          add_le_add hu_norm (norm_diagMul_le _ _)
      _ ≤ max R_ψ 0 + ε * M_f := add_le_add le_rfl (mul_le_mul (mem_closedBall_zero_iff.mp hx)
          (hM_f _) (norm_nonneg _) hε_pos.le)
  have hC_unif : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ p ≤ N, ∀ x ∈ closedBall (0 : CoordinateSpace n) ε,
      ∀ w : CoordinateSpace n, ‖iteratedFDeriv ℝ p (pullbackKernel F ψ x) w‖ ≤ C₀ := by
    have hcompact : IsCompact (closedBall (0 : CoordinateSpace n) ε ×ˢ
        closedBall (0 : CoordinateSpace n) R_w) :=
      (isCompact_closedBall 0 ε).prod (isCompact_closedBall 0 R_w)
    have hne_cpt : (closedBall (0 : CoordinateSpace n) ε ×ˢ
        closedBall (0 : CoordinateSpace n) R_w).Nonempty :=
      ⟨(0, 0), mem_closedBall_self hε_pos.le, mem_closedBall_self hRw_nonneg⟩
    have hbound_p : ∀ p : ℕ, ∃ Cp : ℝ, 0 ≤ Cp ∧
        ∀ z ∈ closedBall (0 : CoordinateSpace n) ε ×ˢ closedBall (0 : CoordinateSpace n) R_w,
          ‖iteratedFDeriv ℝ p (fun w ↦ K_glob (z.1, w)) z.2‖ ≤ Cp := by
      intro p
      have hcont_p : Continuous (fun z : CoordinateSpace n × CoordinateSpace n ↦
          ‖iteratedFDeriv ℝ p (fun w ↦ K_glob (z.1, w)) z.2‖) :=
        (_root_.ContDiff.continuous_iteratedFDeriv_prod_right hK_cont p (by simp)).norm
      obtain ⟨z₀, -, hz₀⟩ := hcompact.exists_isMaxOn hne_cpt hcont_p.continuousOn
      exact ⟨max ‖iteratedFDeriv ℝ p (fun w ↦ K_glob (z₀.1, w)) z₀.2‖ 0, le_max_right _ _,
        fun z hz ↦ (hz₀ hz).trans (le_max_left _ _)⟩
    choose Cp hCp_nonneg hCp using hbound_p
    refine ⟨∑ p ∈ Finset.range (N + 1), Cp p,
      Finset.sum_nonneg fun p _ ↦ hCp_nonneg p, fun p hp x hx w ↦ ?_⟩
    have hK_eq : (fun w' ↦ K_glob (x, w')) = pullbackKernel F ψ x := by
      ext w'
      have hbx : b x = 1 := b.one_of_mem_closedBall hx
      dsimp [K_glob]
      rw [hbx]
      simp
    by_cases hw : w ∈ closedBall (0 : CoordinateSpace n) R_w
    · calc ‖iteratedFDeriv ℝ p (pullbackKernel F ψ x) w‖
          = ‖iteratedFDeriv ℝ p (fun w' ↦ K_glob (x, w')) w‖ := by rw [hK_eq]
        _ ≤ Cp p := hCp p (x, w) ⟨hx, hw⟩
        _ ≤ ∑ q ∈ Finset.range (N + 1), Cp q :=
            Finset.single_le_sum (fun q _ ↦ hCp_nonneg q)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
    · have hw_not : w ∉ tsupport (pullbackKernel F ψ x) := fun h ↦ hw (h_supp x hx h)
      have h_ev0 : pullbackKernel F ψ x =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hw_not
      have h0 : iteratedFDeriv ℝ p (pullbackKernel F ψ x) w = 0 := by
        rw [(h_ev0.iteratedFDeriv ℝ p).eq_of_nhds, iteratedFDeriv_zero]
        rfl
      rw [h0, norm_zero]
      exact Finset.sum_nonneg fun q _ ↦ hCp_nonneg q
  obtain ⟨C₀, _, hC₀⟩ := hC_unif
  refine ⟨2 ^ N * (C₀ * volume.real (closedBall (0 : CoordinateSpace n) R_w)),
    fun x hx ξ ↦ ?_⟩
  have hK_cont_x : ContDiff ℝ N (pullbackKernel F ψ x) := by
    have hK_eq : pullbackKernel F ψ x = fun w ↦ K_glob (x, w) := by
      ext w
      dsimp [K_glob]
      rw [b.one_of_mem_closedBall hx]
      simp
    rw [hK_eq]
    exact ((hK_cont.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id))
  rw [lagrangeInnerIntegral_eq_fourier_pullbackKernel F ψ hL (hball_lt x (hsub_ball hx)) ξ]
  exact TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hK_cont_x
    (isCompact_closedBall (0 : CoordinateSpace n) R_w).measure_lt_top.ne
    (h_supp x hx) (fun p hp w ↦ hC₀ p hp x hx w) ((2 * π)⁻¹ • ξ)

end UniformDecay

end Papers.arxiv_2311_05654
