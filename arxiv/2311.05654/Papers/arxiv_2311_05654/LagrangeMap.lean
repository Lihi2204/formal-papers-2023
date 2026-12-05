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

public import Papers.arxiv_2311_05654.DiracFourier

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Contraction Map `u ↦ u - diag(x) f(u)` and Global Diffeomorphism

This module sets up the vectorization `fVec F` of a family `F : Fin n → ClassCFun n`, the
diagonal multiplication `diagMul x u`, and the parametrized map
`lagrangeMap F x u = u - diag(x) f(u)` from Section 3 of Minh-Toan Nguyen's *A short proof of
Lagrange-Good formula using Dirac delta function* (`arXiv:2311.05654v1`), proving that for small
`x` it is a global `C^∞` diffeomorphism with strictly positive Jacobian determinant.

## Main declarations

- `Papers.arxiv_2311_05654.diagMul`: coordinatewise diagonal product `diag(x) u` on `ℝⁿ`.
- `Papers.arxiv_2311_05654.diagMulBilin`: continuous bilinear map realizing `diagMul`.
- `Papers.arxiv_2311_05654.fVec`: vectorization `(F 0 u, …, F (n - 1) u)` of
  `F : Fin n → ClassCFun n`.
- `Papers.arxiv_2311_05654.lagrangeMap`: the map `u ↦ u - diag(x) f(u)`.
- `Papers.arxiv_2311_05654.isContDiffDiffeomorph_lagrangeMap`: global `C^∞` diffeomorphism when
  `‖x‖ * L < 1` for a Lipschitz constant `L` of `fVec F`.
- `Papers.arxiv_2311_05654.det_fderiv_lagrangeMap_pos`: strict positivity `0 < det(DF_x(u))`.

## Source correspondence

- `lagrange-good.tex` (`arXiv:2311.05654v1`):
  - Section 3: contraction property of `u ↦ diag(x) f(u)` and Jacobian sign.
-/

public section

namespace Papers.arxiv_2311_05654

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff NNReal Topology

/-! ### Diagonal multiplication and vectorization of class `C` families -/

section DiagAndVec

/-- Coordinatewise diagonal product `diag(x) u` on `CoordinateSpace n`. -/
noncomputable def diagMul {n : ℕ} (x u : CoordinateSpace n) : CoordinateSpace n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ x i * u i

/-- Definitional formula for `diagMul`. -/
theorem diagMul_def {n : ℕ} (x u : CoordinateSpace n) :
    diagMul x u = (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ x i * u i :=
  (rfl)

/-- Evaluating the `i`-th coordinate of `diagMul x u`. -/
@[simp, grind =]
theorem diagMul_apply {n : ℕ} (x u : CoordinateSpace n) (i : Fin n) :
    diagMul x u i = x i * u i :=
  (rfl)

/-- `diagMul` with `0` on the left is `0`. -/
@[simp]
theorem diagMul_zero_left {n : ℕ} (u : CoordinateSpace n) : diagMul 0 u = 0 := by
  ext i
  simp

/-- `diagMul` with `0` on the right is `0`. -/
@[simp]
theorem diagMul_zero_right {n : ℕ} (x : CoordinateSpace n) : diagMul x 0 = 0 := by
  ext i
  simp

/-- Norm bound `‖diagMul x u‖ ≤ ‖x‖ * ‖u‖`. -/
theorem norm_diagMul_le {n : ℕ} (x u : CoordinateSpace n) :
    ‖diagMul x u‖ ≤ ‖x‖ * ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [EuclideanSpace.norm_sq_eq (x := diagMul x u), mul_pow]
  conv_rhs => rw [EuclideanSpace.norm_sq_eq (x := u), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [diagMul_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  have hxi : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs (x i)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) 2
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right hxi (sq_nonneg _)

/-- Smoothness of `(x, u) ↦ diagMul x u`. -/
theorem contDiff_diagMul {n : ℕ} :
    ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ diagMul p.1 p.2) := by
  have hpi : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      fun i : Fin n ↦ p.1 i * p.2 i) :=
    contDiff_pi.mpr fun i ↦
      (((EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ).contDiff).comp contDiff_fst).mul
        (((EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ).contDiff).comp contDiff_snd)
  have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦ diagMul p.1 p.2) =
      fun p ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ p.1 i * p.2 i) := by
    ext p i
    simp
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff).comp hpi

private noncomputable def diagMulCLM {n : ℕ} (x : CoordinateSpace n) :
    CoordinateSpace n →L[ℝ] CoordinateSpace n :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i ↦ x i • (EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ))

private theorem diagMulCLM_apply {n : ℕ} (x u : CoordinateSpace n) :
    diagMulCLM x u = diagMul x u := by
  ext i
  simp [diagMulCLM, diagMul_apply]

/-- Continuous bilinear map `(x, u) ↦ diagMul x u`. -/
noncomputable def diagMulBilin (n : ℕ) :
    CoordinateSpace n →L[ℝ] CoordinateSpace n →L[ℝ] CoordinateSpace n :=
  LinearMap.mkContinuous
    { toFun := diagMulCLM
      map_add' := fun x y ↦ by ext u i; simp [diagMulCLM_apply, add_mul]
      map_smul' := fun r x ↦ by ext u i; simp [diagMulCLM_apply, mul_assoc] }
    1 fun x ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      rw [one_mul]
      change ‖diagMulCLM x u‖ ≤ ‖x‖ * ‖u‖
      rw [diagMulCLM_apply]
      exact norm_diagMul_le x u

/-- Evaluating `diagMulBilin n x u` returns `diagMul x u`. -/
@[simp, grind =]
theorem diagMulBilin_apply {n : ℕ} (x u : CoordinateSpace n) :
    diagMulBilin n x u = diagMul x u :=
  diagMulCLM_apply x u

/-- Real-analyticity of `(x, u) ↦ diagMul x u` at any point. -/
theorem analyticAt_diagMul {n : ℕ} (p : CoordinateSpace n × CoordinateSpace n) :
    AnalyticAt ℝ (fun q : CoordinateSpace n × CoordinateSpace n ↦ diagMul q.1 q.2) p := by
  have hpi : AnalyticAt ℝ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      fun i : Fin n ↦ q.1 i * q.2 i) p :=
    AnalyticAt.pi fun i ↦
      (((EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ).analyticAt p.1).comp
        analyticAt_fst).mul
        (((EuclideanSpace.proj i : CoordinateSpace n →L[ℝ] ℝ).analyticAt p.2).comp
          analyticAt_snd)
  have heq : (fun q : CoordinateSpace n × CoordinateSpace n ↦ diagMul q.1 q.2) =
      fun q ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ q.1 i * q.2 i) := by
    ext q i
    simp
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.analyticAt _).comp hpi

/-- Vectorization `u ↦ (F 0 u, …, F (n - 1) u)` of a family `F : Fin n → ClassCFun n`. -/
noncomputable def fVec {n : ℕ} (F : Fin n → ClassCFun n) (u : CoordinateSpace n) :
    CoordinateSpace n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ F i u

/-- Definitional formula for `fVec`. -/
theorem fVec_def {n : ℕ} (F : Fin n → ClassCFun n) (u : CoordinateSpace n) :
    fVec F u = (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ F i u :=
  (rfl)

/-- Evaluating the `i`-th coordinate of `fVec F u`. -/
@[simp, grind =]
theorem fVec_apply {n : ℕ} (F : Fin n → ClassCFun n) (u : CoordinateSpace n) (i : Fin n) :
    fVec F u i = F i u :=
  (rfl)

/-- `fVec F` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_fVec {n : ℕ} (F : Fin n → ClassCFun n) : ContDiff ℝ ∞ (fVec F) := by
  have heq : fVec F = fun u ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ F i u) := by
    ext u i
    simp
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff).comp
    (contDiff_pi.mpr fun i ↦ (F i).contDiff)

/-- `fVec F` has compact support. -/
theorem hasCompactSupport_fVec {n : ℕ} (F : Fin n → ClassCFun n) :
    HasCompactSupport (fVec F) := by
  have hsub : Function.support (fVec F) ⊆
      ⋃ i : Fin n, tsupport ((F i : CoordinateSpace n → ℝ)) := by
    intro u hu
    rw [Function.mem_support] at hu
    by_contra hnot
    apply hu
    ext i
    have hi : u ∉ tsupport ((F i : CoordinateSpace n → ℝ)) :=
      fun h ↦ hnot (Set.mem_iUnion.mpr ⟨i, h⟩)
    rw [fVec_apply, PiLp.zero_apply]
    exact image_eq_zero_of_notMem_tsupport hi
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion fun i ↦ (F i).hasCompactSupport.isCompact) hsub

/-- `fVec F` is real-analytic at `0`. -/
theorem analyticAt_fVec_zero {n : ℕ} (F : Fin n → ClassCFun n) :
    AnalyticAt ℝ (fVec F) 0 := by
  have heq : fVec F = fun u ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ F i u) := by
    ext u i
    simp
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.analyticAt _).comp
    (AnalyticAt.pi fun i ↦ (F i).analyticAt_zero)

/-- Every `fVec F` is globally Lipschitz on `CoordinateSpace n`. -/
theorem exists_lipschitzWith_fVec {n : ℕ} (F : Fin n → ClassCFun n) :
    ∃ L : ℝ≥0, LipschitzWith L (fVec F) := by
  have hsupp : HasCompactSupport (fderiv ℝ (fVec F)) :=
    (hasCompactSupport_fVec F).fderiv (𝕜 := ℝ)
  have hcont : Continuous (fun u ↦ ‖fderiv ℝ (fVec F) u‖) :=
    ((contDiff_fVec F).continuous_fderiv (by simp)).norm
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : CoordinateSpace n)
  obtain ⟨u₀, -, hu₀⟩ := (isCompact_closedBall (0 : CoordinateSpace n) (max R 1)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by positivity)⟩ hcont.continuousOn
  let L : ℝ≥0 := ⟨max ‖fderiv ℝ (fVec F) u₀‖ 0, le_max_right _ _⟩
  refine ⟨L, lipschitzWith_of_nnNorm_fderiv_le ((contDiff_fVec F).differentiable (by simp))
    fun u ↦ ?_⟩
  change (‖fderiv ℝ (fVec F) u‖₊ : ℝ) ≤ (L : ℝ)
  rw [coe_nnNorm]
  by_cases hu : u ∈ closedBall (0 : CoordinateSpace n) (max R 1)
  · exact (hu₀ hu).trans (le_max_left _ _)
  · have hu_not : u ∉ tsupport (fderiv ℝ (fVec F)) := fun h ↦
      hu (ball_subset_closedBall (ball_subset_ball (le_max_left R 1) (hR h)))
    rw [image_eq_zero_of_notMem_tsupport hu_not, norm_zero]
    exact le_max_right _ _

end DiagAndVec

/-! ### Global diffeomorphism `u ↦ u - diag(x) f(u)` and positive Jacobian determinant -/

section LagrangeMap

/-- The parametrized map `u ↦ u - diag(x) f(u)`. -/
noncomputable def lagrangeMap {n : ℕ} (F : Fin n → ClassCFun n)
    (x u : CoordinateSpace n) : CoordinateSpace n :=
  u - diagMul x (fVec F u)

/-- Definitional formula for `lagrangeMap`. -/
theorem lagrangeMap_def {n : ℕ} (F : Fin n → ClassCFun n) (x u : CoordinateSpace n) :
    lagrangeMap F x u = u - diagMul x (fVec F u) :=
  (rfl)

/-- Evaluating the `i`-th coordinate of `lagrangeMap F x u`. -/
@[simp, grind =]
theorem lagrangeMap_apply {n : ℕ} (F : Fin n → ClassCFun n) (x u : CoordinateSpace n)
    (i : Fin n) :
    lagrangeMap F x u i = u i - x i * F i u := by
  rw [lagrangeMap_def, PiLp.sub_apply, diagMul_apply, fVec_apply]

/-- At `x = 0`, `lagrangeMap F 0` is the identity. -/
@[simp]
theorem lagrangeMap_zero_left {n : ℕ} (F : Fin n → ClassCFun n) (u : CoordinateSpace n) :
    lagrangeMap F 0 u = u := by
  ext i
  simp

/-- Joint smoothness of `(x, u) ↦ lagrangeMap F x u`. -/
theorem contDiff_lagrangeMap {n : ℕ} (F : Fin n → ClassCFun n) :
    ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ lagrangeMap F p.1 p.2) := by
  have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦ lagrangeMap F p.1 p.2) =
      fun p ↦ p.2 - diagMul p.1 (fVec F p.2) := by
    ext p i; simp [lagrangeMap_def]
  rw [heq]
  exact contDiff_snd.sub
    (contDiff_diagMul.comp (contDiff_fst.prodMk ((contDiff_fVec F).comp contDiff_snd)))

/-- Joint real-analyticity of `(x, u) ↦ lagrangeMap F x u` at `(0, 0)`. -/
theorem analyticAt_lagrangeMap_zero {n : ℕ} (F : Fin n → ClassCFun n) :
    AnalyticAt ℝ (fun p : CoordinateSpace n × CoordinateSpace n ↦ lagrangeMap F p.1 p.2)
      (0, 0) := by
  have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦ lagrangeMap F p.1 p.2) =
      fun p ↦ p.2 - diagMul p.1 (fVec F p.2) := by
    ext p i; simp [lagrangeMap_def]
  rw [heq]
  have hsnd : AnalyticAt ℝ (fun p : CoordinateSpace n × CoordinateSpace n ↦ p.2)
      ((0 : CoordinateSpace n), (0 : CoordinateSpace n)) :=
    analyticAt_snd
  have hfvec : AnalyticAt ℝ (fun p : CoordinateSpace n × CoordinateSpace n ↦ fVec F p.2)
      ((0 : CoordinateSpace n), (0 : CoordinateSpace n)) :=
    AnalyticAt.comp (g := fVec F) (f := Prod.snd) (analyticAt_fVec_zero F) hsnd
  have hcomp : AnalyticAt ℝ
      (fun p : CoordinateSpace n × CoordinateSpace n ↦ (p.1, fVec F p.2))
      ((0 : CoordinateSpace n), (0 : CoordinateSpace n)) :=
    analyticAt_fst.prod hfvec
  have hdiag : AnalyticAt ℝ (fun q : CoordinateSpace n × CoordinateSpace n ↦ diagMul q.1 q.2)
      (0, fVec F 0) :=
    analyticAt_diagMul (0, fVec F 0)
  exact hsnd.sub (AnalyticAt.comp (g := fun q : CoordinateSpace n × CoordinateSpace n ↦
    diagMul q.1 q.2) (f := fun p : CoordinateSpace n × CoordinateSpace n ↦ (p.1, fVec F p.2))
    hdiag hcomp)

/-- When `L` is a Lipschitz constant for `fVec F` and `‖x‖ * L < 1`, `lagrangeMap F x` is a global
`C^∞` diffeomorphism of `CoordinateSpace n`. -/
theorem isContDiffDiffeomorph_lagrangeMap {n : ℕ} (F : Fin n → ClassCFun n)
    {L : ℝ≥0} (hL : LipschitzWith L (fVec F)) {x : CoordinateSpace n}
    (hx : ‖x‖ * (L : ℝ) < 1) :
    IsContDiffDiffeomorph ℝ ∞ (lagrangeMap F x) := by
  let e := ContinuousLinearEquiv.refl ℝ (CoordinateSpace n)
  let g : CoordinateSpace n → CoordinateSpace n := fun u ↦ -diagMul x (fVec F u)
  have hg_lip : LipschitzWith (‖x‖₊ * L) g := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖g u₁ - g u₂‖
        = ‖diagMul x (fVec F u₂ - fVec F u₁)‖ := by
          congr 1; ext i; simp [g]; ring
      _ ≤ ‖x‖ * ‖fVec F u₂ - fVec F u₁‖ := norm_diagMul_le x _
      _ ≤ ‖x‖ * ((L : ℝ) * ‖u₂ - u₁‖) :=
          mul_le_mul_of_nonneg_left (hL.norm_sub_le u₂ u₁) (norm_nonneg _)
      _ = ↑(‖x‖₊ * L) * ‖u₁ - u₂‖ := by
          rw [norm_sub_rev u₂ u₁, NNReal.coe_mul, coe_nnNorm, mul_assoc]
  have hg_diff : ContDiff ℝ ∞ g :=
    (contDiff_diagMul.comp (contDiff_const.prodMk (contDiff_fVec F))).neg
  have he_norm : ‖(e.symm : CoordinateSpace n →L[ℝ] CoordinateSpace n)‖ ≤ 1 := by
    simpa [e] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := CoordinateSpace n)
  have hK : (↑(‖x‖₊ * L) : ℝ) *
      ‖(e.symm : CoordinateSpace n →L[ℝ] CoordinateSpace n)‖ < 1 := by
    calc (↑(‖x‖₊ * L) : ℝ) * ‖(e.symm : CoordinateSpace n →L[ℝ] CoordinateSpace n)‖
        ≤ (‖x‖ * (L : ℝ)) * 1 := by
          refine mul_le_mul ?_ he_norm (norm_nonneg _) (by positivity)
          rw [NNReal.coe_mul, coe_nnNorm]
      _ < 1 := by simpa using hx
  have hadd : (fun u ↦ e u + g u) = lagrangeMap F x := by
    ext u i
    simp [e, g, sub_eq_add_neg]
  exact hadd ▸ e.isContDiffDiffeomorph_add_lipschitz (by simp) hg_lip hg_diff hK

/-- Explicit formula for `fderiv ℝ (lagrangeMap F x) u`. -/
theorem fderiv_lagrangeMap {n : ℕ} (F : Fin n → ClassCFun n) (x u : CoordinateSpace n) :
    fderiv ℝ (lagrangeMap F x) u =
      ContinuousLinearMap.id ℝ (CoordinateSpace n) -
        (diagMulBilin n x).comp (fderiv ℝ (fVec F) u) := by
  have h_id : HasFDerivAt (fun v : CoordinateSpace n ↦ v)
      (ContinuousLinearMap.id ℝ (CoordinateSpace n)) u := hasFDerivAt_id u
  have h_fvec : HasFDerivAt (fVec F) (fderiv ℝ (fVec F) u) u :=
    ((contDiff_fVec F).differentiable (by simp) u).hasFDerivAt
  have h_diag : HasFDerivAt (fun v ↦ diagMul x (fVec F v))
      ((diagMulBilin n x).comp (fderiv ℝ (fVec F) u)) u := by
    have hcomp := (diagMulBilin n x).hasFDerivAt.comp u h_fvec
    simpa [Function.comp_def, diagMulBilin_apply] using hcomp
  have hmap : lagrangeMap F x = (fun v ↦ v) - fun v ↦ diagMul x (fVec F v) := by
    ext v i; simp [lagrangeMap_def]
  rw [hmap]
  exact (h_id.sub h_diag).fderiv

/-- The Jacobian determinant of `lagrangeMap F x` is strictly positive whenever `‖x‖ * L < 1`. -/
theorem det_fderiv_lagrangeMap_pos {n : ℕ} (F : Fin n → ClassCFun n)
    {L : ℝ≥0} (hL : LipschitzWith L (fVec F)) {x : CoordinateSpace n}
    (hx : ‖x‖ * (L : ℝ) < 1) (u : CoordinateSpace n) :
    0 < LinearMap.det (fderiv ℝ (lagrangeMap F x) u :
      CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) := by
  let A : CoordinateSpace n →L[ℝ] CoordinateSpace n :=
    (diagMulBilin n x).comp (fderiv ℝ (fVec F) u)
  let γ : ℝ → ℝ := fun t ↦ LinearMap.det
    ((ContinuousLinearMap.id ℝ (CoordinateSpace n) - t • A :
      CoordinateSpace n →L[ℝ] CoordinateSpace n) : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n)
  have hγ_eq : ∀ t : ℝ, γ t = LinearMap.det (fderiv ℝ (lagrangeMap F (t • x)) u :
      CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) := fun t ↦ by
    dsimp [γ, A]
    rw [fderiv_lagrangeMap]
    congr 2
    ext v i
    simp [diagMulBilin_apply]
  have hγ_cont : Continuous γ := by
    refine ContinuousLinearMap.continuous_det.comp ?_
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = 1 := by
    simp [γ]
  have hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0 := by
    intro t ht
    rw [hγ_eq t]
    have htx : ‖t • x‖ * (L : ℝ) < 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1, mul_assoc]
      calc t * (‖x‖ * (L : ℝ)) ≤ 1 * (‖x‖ * (L : ℝ)) :=
            mul_le_mul_of_nonneg_right ht.2 (by positivity)
        _ < 1 := by simpa using hx
    have hdiffeo := isContDiffDiffeomorph_lagrangeMap F hL htx
    obtain ⟨e, he⟩ := hdiffeo.isInvertible_fderiv (by simp) u
    rw [← he]
    have hmul : LinearMap.det ((e : CoordinateSpace n →L[ℝ] CoordinateSpace n) :
          CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) *
        LinearMap.det ((e.symm : CoordinateSpace n →L[ℝ] CoordinateSpace n) :
          CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : ((e : CoordinateSpace n →L[ℝ] CoordinateSpace n) :
            CoordinateSpace n →ₗ[ℝ] CoordinateSpace n).comp
          ((e.symm : CoordinateSpace n →L[ℝ] CoordinateSpace n) :
            CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) = LinearMap.id := by
        ext v; simp
      rw [hcomp, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one hmul
  have h1_ne : γ 1 ≠ 0 := hγ_ne 1 ⟨zero_le_one, le_rfl⟩
  by_contra hle
  push Not at hle
  have h1_le : γ 1 ≤ 0 := by
    rw [hγ_eq 1]
    simpa using hle
  have h1_lt : γ 1 < 0 := lt_of_le_of_ne h1_le h1_ne
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one
    hγ_cont.continuousOn ⟨h1_lt.le, by rw [hγ0]; exact zero_le_one⟩
  exact hγ_ne t ht htz

end LagrangeMap

end Papers.arxiv_2311_05654
