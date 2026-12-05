module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "An
   Inexact Projected Regularized Newton Method for Fused Zero-norms Regularization Problems",
   arXiv:2312.15718v1, https://arxiv.org/abs/2312.15718. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15718.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Smoothness, Hessians, and Regularized Hessian Approximations for PGiPN

Formalizes the first- and second-order smoothness properties (`\eqref{fact1}` and the descent
lemma on the box constraint set `Ω = boxSet l u`) and the regularized Hessian approximations
`\eqref{rnm_liu}`–`\eqref{rnm_old}` of Wu–Pan–Yang (`arXiv:2312.15718v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2312_15718.inner_toEuclideanLin_hessMat`,
  `Papers.arxiv_2312_15718.hessMat_isSymm_at`,
  `Papers.arxiv_2312_15718.hessMat_isSymm`,
  `Papers.arxiv_2312_15718.hessMat_comp_affine`,
  `Papers.arxiv_2312_15718.continuous_gradMap`,
  `Papers.arxiv_2312_15718.continuous_hessMat`,
  `Papers.arxiv_2312_15718.exists_lipschitzGrad_on_boxSet`,
  `Papers.arxiv_2312_15718.descent_on_convex`,
  `Papers.arxiv_2312_15718.descent_on_boxSet`.
- `Papers.arxiv_2312_15718.hessApprox1_cond`,
  `Papers.arxiv_2312_15718.hessApprox2_cond`,
  `Papers.arxiv_2312_15718.hessApprox3_cond`,
  `Papers.arxiv_2312_15718.hessApprox1_ge_hessApprox2`,
  `Papers.arxiv_2312_15718.hessApprox1_sub_hessMat_norm_ge`,
  `Papers.arxiv_2312_15718.hessApprox1_eq_hessApprox2_of_hess_h_posSemidef`,
  `Papers.arxiv_2312_15718.exists_hessMat_posSemidef_hessApprox1_ne_hessApprox2`,
  `Papers.arxiv_2312_15718.exists_norm_bound_hessApprox1`,
  `Papers.arxiv_2312_15718.exists_norm_bound_hessApprox2`,
  `Papers.arxiv_2312_15718.exists_norm_bound_hessApprox3`,
  `Papers.arxiv_2312_15718.exists_norm_bound_hessApprox123`.

## Source correspondence

Formalizes `\eqref{fact1}` (`main.tex:199-202`) and `\eqref{rnm_liu}`–`\eqref{rnm_old}`
(`main.tex:552-566`) from `arXiv:2312.15718v1`.

## Formalization Notes

In `main.tex:560`, it is claimed that `\nabla^2 f(x^k) \succeq 0` implies `G_k^1 = G_k^2` for
`f(x) = h(Ax - b)`. This fails when `\nabla^2 f(x^k) = A^\top \nabla^2 h(Ax^k - b) A \succeq 0`
while `\nabla^2 h(Ax^k - b) \not\succeq 0`. We formalize the explicit counterexample
`exists_hessMat_posSemidef_hessApprox1_ne_hessApprox2` and the sharp sufficient condition
`hessApprox1_eq_hessApprox2_of_hess_h_posSemidef`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_15718

/-! ### Smoothness, Symmetry, Chain Rule, and Descent Lemma on `boxSet` -/

section SmoothnessAndHessian

private noncomputable def dualSymmCLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : (H →L[ℝ] ℝ) →L[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem dualSymmCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    dualSymmCLM H ξ = (InnerProductSpace.toDual ℝ H).symm ξ := rfl

private theorem hasFDerivAt_gradMap_of_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H} (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (gradMap f) ((dualSymmCLM H).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    hf.hasFDerivAt_fderiv le_rfl
  have hcomp := (dualSymmCLM H).hasFDerivAt.comp x hfd
  have heq : ⇑(dualSymmCLM H) ∘ fderiv ℝ f = gradMap f :=
    funext fun y ↦ (gradMap_def f y).symm
  rwa [heq] at hcomp

/-- Inner-product pairing with the Hessian matrix `hessMat f x` equals the second Fréchet
derivative `fderiv ℝ (fderiv ℝ f) x`. -/
theorem inner_toEuclideanLin_hessMat {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin (hessMat f x) v, w⟫_ℝ = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [toEuclideanLin_hessMat]
  change ⟪fderiv ℝ (gradMap f) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ f) x v w
  rw [(hasFDerivAt_gradMap_of_contDiffAt hf).fderiv]
  simp only [ContinuousLinearMap.comp_apply, dualSymmCLM_apply]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ (fderiv ℝ f) x v)) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- At any point where `f` is `C²`, `hessMat f x` is symmetric. -/
theorem hessMat_isSymm_at {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (hessMat f x).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff]
  intro v w
  rw [inner_toEuclideanLin_hessMat hf v w, real_inner_comm, inner_toEuclideanLin_hessMat hf w v]
  have hev : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y :=
    (hf.eventually (by decide)).mono fun y hy ↦ (hy.differentiableAt (by norm_num)).hasFDerivAt
  exact second_derivative_symmetric_of_eventually_of_real hev (hf.hasFDerivAt_fderiv le_rfl) v w

/-- For `ContDiff ℝ 2 f`, the Hessian matrix `hessMat f x` is symmetric everywhere. -/
theorem hessMat_isSymm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    (hessMat f x).IsSymm :=
  hessMat_isSymm_at hf.contDiffAt

/-- Second-order chain rule for affine pullback `f(x) = h(Ax - b)`:
`∇²f(x) = Aᵀ * ∇²h(Ax - b) * A`. -/
theorem hessMat_comp_affine {m n : ℕ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (hh : ContDiff ℝ 2 h) (x : EuclideanSpace ℝ (Fin n)) :
    hessMat (fun z ↦ h (matMulLin A z - b)) x =
      Aᵀ * hessMat h (matMulLin A x - b) * A := by
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun z ↦ matMulLin A z - b
  have hφ_cd : ContDiff ℝ 2 φ := (matMulLin A).contDiff.sub contDiff_const
  have hφ_fd : ∀ z, fderiv ℝ φ z = matMulLin A := fun z ↦
    ((matMulLin A).hasFDerivAt.sub (hasFDerivAt_const b z)).congr_fderiv
      (by simp) |>.fderiv
  have hφ_fd2 : fderiv ℝ (fderiv ℝ φ) x = 0 := by
    have hconst : fderiv ℝ φ = fun _ ↦ matMulLin A := funext hφ_fd
    rw [hconst]
    exact fderiv_const_apply (matMulLin A)
  have hf_cd : ContDiff ℝ 2 (h ∘ φ) := hh.comp hφ_cd
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  change ⟪Matrix.toEuclideanLin (hessMat (h ∘ φ) x) v, w⟫_ℝ =
    ⟪Matrix.toEuclideanLin (Aᵀ * hessMat h (φ x) * A) v, w⟫_ℝ
  rw [inner_toEuclideanLin_hessMat hf_cd.contDiffAt v w,
    TauCeti.fderiv_fderiv_comp_apply hh.contDiffAt hφ_cd.contDiffAt v w, hφ_fd x, hφ_fd2]
  simp only [zero_apply, map_zero, add_zero]
  rw [← inner_toEuclideanLin_hessMat hh.contDiffAt (matMulLin A v) (matMulLin A w)]
  have hA : ∀ z, matMulLin A z = Matrix.toEuclideanLin A z := fun z ↦ by
    rw [matMulLin_def]; rfl
  have hAT : Aᵀ = Aᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial A).symm
  have hmul : Matrix.toEuclideanLin (Aᵀ * hessMat h (φ x) * A) v =
      Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin (hessMat h (φ x))
        (Matrix.toEuclideanLin A v)) := by
    change Matrix.toLpLin 2 2 (Aᵀ * hessMat h (φ x) * A) v = _
    simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hA v, hA w, hmul, hAT, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]

/-- For `ContDiff ℝ 1 f`, `gradMap f` is continuous. -/
theorem continuous_gradMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradMap f) := by
  have heq : gradMap f = fun y ↦ dualSymmCLM H (fderiv ℝ f y) := by
    ext1 y; exact gradMap_def f y
  rw [heq]
  exact (dualSymmCLM H).continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem toEuclideanCLM_symm_eq_toEuclideanLin_symm {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm T =
      Matrix.toEuclideanLin.symm (T : _ →ₗ[ℝ] _) := by
  apply Matrix.toEuclideanLin.injective
  rw [LinearEquiv.apply_symm_apply]
  refine LinearMap.ext fun v ↦ ?_
  change Matrix.toEuclideanLin ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm T) v = T v
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), StarAlgEquiv.apply_symm_apply]

/-- For `ContDiff ℝ 2 f`, `hessMat f` is continuous. -/
theorem continuous_hessMat {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (hessMat f) := by
  have hgrad_cd : ContDiff ℝ 1 (gradMap f) := by
    have heq : gradMap f = fun y ↦ dualSymmCLM (EuclideanSpace ℝ (Fin n)) (fderiv ℝ f y) := by
      ext1 y; exact gradMap_def f y
    rw [heq]
    exact (dualSymmCLM _).contDiff.comp (hf.fderiv_right (m := 1) le_rfl)
  have heq : hessMat f = fun x ↦
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ (gradMap f) x) := by
    ext1 x
    rw [hessMat_def, toEuclideanCLM_symm_eq_toEuclideanLin_symm]
  rw [heq]
  exact Matrix.continuous_toEuclideanCLM_symm.comp (hgrad_cd.continuous_fderiv one_ne_zero)

/-- Equation `\eqref{fact1}` (`main.tex:199-202`): for `ContDiff ℝ 2 f`, `gradMap f` is Lipschitz
continuous on the compact convex box `boxSet l u`. -/
theorem exists_lipschitzGrad_on_boxSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (l u : EuclideanSpace ℝ (Fin n)) :
    ∃ L₁ > (0 : ℝ), ∀ x ∈ boxSet l u, ∀ y ∈ boxSet l u,
      ‖gradMap f x - gradMap f y‖ ≤ L₁ * ‖x - y‖ := by
  by_cases hne : (boxSet l u).Nonempty
  · have hgrad_cd : ContDiff ℝ 1 (gradMap f) := by
      have heq : gradMap f = fun y ↦ dualSymmCLM (EuclideanSpace ℝ (Fin n)) (fderiv ℝ f y) := by
        ext1 y; exact gradMap_def f y
      rw [heq]
      exact (dualSymmCLM _).contDiff.comp (hf.fderiv_right (m := 1) le_rfl)
    have hcont : Continuous (fun x ↦ ‖fderiv ℝ (gradMap f) x‖) :=
      (hgrad_cd.continuous_fderiv one_ne_zero).norm
    obtain ⟨z₀, _, hz₀⟩ := (isCompact_boxSet l u).exists_isMaxOn hne hcont.continuousOn
    refine ⟨max ‖fderiv ℝ (gradMap f) z₀‖ 1, by positivity, fun x hx y hy ↦ ?_⟩
    exact (convex_boxSet l u).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hgrad_cd.differentiable one_ne_zero z))
      (fun z hz ↦ (hz₀ hz).trans (le_max_left _ _)) hy hx
  · refine ⟨1, zero_lt_one, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩

/-- Descent lemma on any convex set `S`: if `f` is differentiable with gradient `gradMap f` on `S`
and `gradMap f` is `L₁`-Lipschitz on `S`, then
`f y ≤ f x + ⟪gradMap f x, y - x⟫_ℝ + (L₁ / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ S`. -/
theorem descent_on_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hS : Convex ℝ S) {f : H → ℝ}
    (hf : ∀ z ∈ S, DifferentiableAt ℝ f z) {L₁ : ℝ}
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ‖gradMap f x - gradMap f y‖ ≤ L₁ * ‖x - y‖)
    {x y : H} (hx : x ∈ S) (hy : y ∈ S) :
    f y ≤ f x + ⟪gradMap f x, y - x⟫_ℝ + (L₁ / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → H := fun t ↦ x + t • (y - x)
  let g : ℝ → ℝ := fun t ↦ f (γ t) - f x - t * ⟪gradMap f x, y - x⟫_ℝ -
    (L₁ / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
    simpa only [γ] using hS.add_smul_sub_mem hx hy ht
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g
      (⟪gradMap f (γ t) - gradMap f x, y - x⟫_ℝ - L₁ * t * ‖y - x‖ ^ 2)
      (Set.Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hline : HasDerivAt γ (y - x) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hfγ : HasDerivAt (fun s ↦ f (γ s)) ⟪gradMap f (γ t), y - x⟫_ℝ t := by
      have hfd := (hasFDerivAt_gradMap (hf (γ t) (hγ_mem t ht))).comp_hasDerivAt t hline
      simpa only [Function.comp_def, innerSL_apply_apply ℝ] using hfd
    have hquad : HasDerivAt (fun s : ℝ ↦ (L₁ / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        (L₁ * t * ‖y - x‖ ^ 2) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul (L₁ / 2)).mul_const (‖y - x‖ ^ 2)
      convert hp using 1; ring
    have hsub := ((hfγ.sub_const (f x)).sub ((hasDerivAt_id t).mul_const
      ⟪gradMap f x, y - x⟫_ℝ)).sub hquad
    refine hsub.hasDerivWithinAt.congr_deriv ?_
    rw [inner_sub_left]; ring
  have hnonpos : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ⟪gradMap f (γ t) - gradMap f x, y - x⟫_ℝ - L₁ * t * ‖y - x‖ ^ 2 ≤ 0 := fun t ht ↦ by
    have hcs := real_inner_le_norm (gradMap f (γ t) - gradMap f x) (y - x)
    have hlip := hLip (γ t) (hγ_mem t (Ico_subset_Icc_self ht)) x hx
    have hsub : γ t - x = t • (y - x) := by dsimp only [γ]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    have hmul := mul_le_mul_of_nonneg_right (hcs.trans (mul_le_mul_of_nonneg_right hlip
      (norm_nonneg (y - x)))) (norm_nonneg (y - x))
    have hin : ⟪gradMap f (γ t) - gradMap f x, y - x⟫_ℝ ≤
        L₁ * (t * ‖y - x‖) * ‖y - x‖ :=
      hcs.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x)))
    linarith [show L₁ * (t * ‖y - x‖) * ‖y - x‖ = L₁ * t * ‖y - x‖ ^ 2 by ring]
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact hnonpos t ⟨ht.1.le, ht.2⟩)
  have hle := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hg1 : g 1 = f y - f x - ⟪gradMap f x, y - x⟫_ℝ - (L₁ / 2) * ‖y - x‖ ^ 2 := by
    simp [g, γ]
  linarith

/-- Descent lemma on `boxSet l u`: under `ContDiff ℝ 2 f` (or `C¹`) and `L₁`-Lipschitz `gradMap f`
on `boxSet l u`, `f y ≤ f x + ⟪gradMap f x, y - x⟫_ℝ + (L₁ / 2) * ‖y - x‖ ^ 2`. -/
theorem descent_on_boxSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {l u : EuclideanSpace ℝ (Fin n)} {L₁ : ℝ}
    (hLip : ∀ x ∈ boxSet l u, ∀ y ∈ boxSet l u, ‖gradMap f x - gradMap f y‖ ≤ L₁ * ‖x - y‖)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boxSet l u) (hy : y ∈ boxSet l u) :
    f y ≤ f x + ⟪gradMap f x, y - x⟫_ℝ + (L₁ / 2) * ‖y - x‖ ^ 2 :=
  descent_on_convex (convex_boxSet l u) (fun z _ ↦ hf.differentiable (by norm_num) z)
    hLip hx hy

end SmoothnessAndHessian

/-! ### Regularized Hessian Approximations `\eqref{rnm_liu}`–`\eqref{rnm_old}` -/

section HessianApproximations

/-- Every matrix satisfying `MatrixGeScalarId G c` is symmetric. -/
theorem MatrixGeScalarId.isSymm {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hG : MatrixGeScalarId G c) : G.IsSymm := by
  rw [matrixGeScalarId_def] at hG
  have hH : (G - c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  have h1 : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
    ext i j; simp [Matrix.one_apply, eq_comm]
  simpa using hH.add h1

/-- Quadratic-form lower bound from `MatrixGeScalarId G c`:
`c * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin G v⟫_ℝ`. -/
theorem MatrixGeScalarId.le_inner {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hG : MatrixGeScalarId G c) (v : EuclideanSpace ℝ (Fin n)) :
    c * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin G v⟫_ℝ := by
  rw [matrixGeScalarId_def] at hG
  have hq : 0 ≤ v.ofLp ⬝ᵥ (G - c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp := by
    simpa using hG.dotProduct_mulVec_nonneg v.ofLp
  have hid : v.ofLp ⬝ᵥ (c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp = c * ‖v‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hG_inner : ⟪v, Matrix.toEuclideanLin G v⟫_ℝ = v.ofLp ⬝ᵥ G *ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    exact dotProduct_comm _ _
  rw [Matrix.sub_mulVec, dotProduct_sub, hid] at hq
  linarith

/-- Transitivity of `MatrixGe`. -/
theorem MatrixGe.trans {n : ℕ} {G₁ G₂ G₃ : Matrix (Fin n) (Fin n) ℝ}
    (h12 : MatrixGe G₁ G₂) (h23 : MatrixGe G₂ G₃) : MatrixGe G₁ G₃ := by
  rw [matrixGe_def] at h12 h23 ⊢
  simpa using h12.add h23

/-- Adding a PSD matrix increases in `MatrixGe`. -/
theorem MatrixGe.of_add_posSemidef {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) :
    MatrixGe (G + H) G := by
  simpa [matrixGe_def] using hH

private theorem posSemidef_add_max_neg_minEig {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm) :
    (M + (max (-minEig M) 0) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr hM
  have hsymm : (M + (max (-minEig M) 0) • (1 : Matrix (Fin m) (Fin m) ℝ)).IsSymm := by
    ext i j; simp [hM.apply i j, Matrix.one_apply, eq_comm]
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm,
    fun x ↦ ?_⟩
  rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, minEig_of_isSymm hM]
  have hmin := hH.minEigenvalue_mul_dotProduct_le x
  have hmax : -hH.minEigenvalue ≤ max (-hH.minEigenvalue) 0 := le_max_left _ _
  have hxx : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
  nlinarith

private theorem posPartMat_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (_hM : M.IsSymm) :
    (posPartMat M).PosSemidef := by
  rw [posPartMat_def, ← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg (R := ℝ) (a := M) fun (t : ℝ) _ ↦ le_max_right t 0

private theorem posPartMat_sub_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) : (posPartMat M - M).PosSemidef := by
  have hsa : IsSelfAdjoint M := (Matrix.isHermitian_iff_isSymm.mpr hM).isSelfAdjoint
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ M) :=
    fun g ↦ M.finite_real_spectrum.continuousOn g
  have heq : posPartMat M - M = cfc (fun t : ℝ ↦ max t 0 - t) M := by
    rw [posPartMat_def]
    conv_lhs => rhs; rw [← cfc_id' ℝ M hsa]
    rw [← cfc_sub (fun t : ℝ ↦ max t 0) (fun x : ℝ ↦ x) M (hcont _) (hcont _)]
  rw [← Matrix.nonneg_iff_posSemidef, heq]
  exact cfc_nonneg (R := ℝ) (a := M) fun (t : ℝ) _ ↦ sub_nonneg.mpr (le_max_left t 0)

private theorem add_max_neg_minEig_sub_posPartMat_posSemidef {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm) :
    ((M + (max (-minEig M) 0) • (1 : Matrix (Fin m) (Fin m) ℝ)) - posPartMat M).PosSemidef := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr hM
  have hsa : IsSelfAdjoint M := hH.isSelfAdjoint
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ M) :=
    fun g ↦ M.finite_real_spectrum.continuousOn g
  let c : ℝ := max (-minEig M) 0
  have hM_id : M = cfc (fun x : ℝ ↦ x) M := (cfc_id' ℝ M hsa).symm
  have hc : c • (1 : Matrix (Fin m) (Fin m) ℝ) = cfc (fun _ : ℝ ↦ c) M := by
    rw [cfc_const c M hsa, Algebra.algebraMap_eq_smul_one]
  have hid : M + c • (1 : Matrix (Fin m) (Fin m) ℝ) - posPartMat M =
      cfc (fun t : ℝ ↦ t + c - max t 0) M := by
    rw [posPartMat_def, hc]
    conv_lhs =>
      lhs; lhs; rw [hM_id]
    rw [← cfc_add M (fun x : ℝ ↦ x) (fun _ : ℝ ↦ c) (hcont _) (hcont _),
      ← cfc_sub (fun t : ℝ ↦ t + c) (fun t : ℝ ↦ max t 0) M (hcont _) (hcont _)]
  rw [← Matrix.nonneg_iff_posSemidef, hid]
  refine cfc_nonneg (R := ℝ) (a := M) fun (t : ℝ) ht ↦ ?_
  rw [hH.spectrum_real_eq_range_eigenvalues] at ht
  rcases ht with ⟨i, rfl⟩
  have hmin : minEig M ≤ hH.eigenvalues i := by
    rw [minEig_of_isSymm hM]; exact hH.minEigenvalue_le_eigenvalues i
  have hc1 : -minEig M ≤ c := le_max_left _ _
  have hc2 : 0 ≤ c := le_max_right _ _
  exact sub_nonneg.mpr (max_le (by linarith) (by linarith))

private theorem posPartMat_eq_self_of_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) : posPartMat M = M := by
  have hH := hM.isHermitian
  have hspec : ∀ t ∈ spectrum ℝ M, max t 0 = t := fun t ht ↦ by
    rw [hH.spectrum_real_eq_range_eigenvalues] at ht
    rcases ht with ⟨i, rfl⟩
    exact max_eq_left (hM.eigenvalues_nonneg i)
  rw [posPartMat_def, cfc_congr hspec, cfc_id' ℝ M hH.isSelfAdjoint]

private theorem posSemidef_transpose_mul_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) :
    (Aᵀ * M * A).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosSemidef.conjTranspose_mul_mul_same hM A

/-- Regularized Hessian choice `G_k^1` `\eqref{rnm_liu}` (`main.tex:553`) satisfies both
`MatrixGeScalarId` and `MatrixGe G_k^1 (hessMat f xk)`. -/
theorem hessApprox1_cond {m n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hh : ContDiff ℝ 2 h)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 1 ≤ b₂) (σ μBar : ℝ)
    (xk xBark : EuclideanSpace ℝ (Fin n)) :
    let G := hessApprox1 h A b f b₁ b₂ σ μBar xk xBark
    MatrixGeScalarId G (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) ∧ MatrixGe G (hessMat f xk) := by
  subst hf_eq
  dsimp only
  let H : Matrix (Fin m) (Fin m) ℝ := hessMat h (matMulLin A xk - b)
  have hH_symm : H.IsSymm := hessMat_isSymm hh _
  let lamNeg : ℝ := max (-minEig H) 0
  have hlamNeg : 0 ≤ lamNeg := le_max_right _ _
  have hhess : hessMat (fun x ↦ h (matMulLin A x - b)) xk = Aᵀ * H * A :=
    hessMat_comp_affine A b hh xk
  have hshift : (H + (b₂ * lamNeg) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
    have h1 := posSemidef_add_max_neg_minEig hH_symm
    have h2 : (((b₂ - 1) * lamNeg) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hb₂) hlamNeg)
    have heq : H + (b₂ * lamNeg) • (1 : Matrix (Fin m) (Fin m) ℝ) =
        (H + lamNeg • (1 : Matrix (Fin m) (Fin m) ℝ)) +
          ((b₂ - 1) * lamNeg) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; simp; ring
    rw [heq]
    exact h1.add h2
  have hATA : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hreg : ((b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (mul_nonneg hb₁ (Real.rpow_nonneg (norm_nonneg _) _))
  refine ⟨?_, ?_⟩
  · rw [matrixGeScalarId_def, hessApprox1_def, add_sub_cancel_right, hhess]
    have heq : Aᵀ * H * A + (b₂ * lamNeg) • (Aᵀ * A) =
        Aᵀ * (H + (b₂ * lamNeg) • (1 : Matrix (Fin m) (Fin m) ℝ)) * A := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [heq]
    exact posSemidef_transpose_mul_mul A hshift
  · rw [matrixGe_def, hessApprox1_def, add_assoc, add_sub_cancel_left]
    exact (hATA.smul (mul_nonneg (by linarith) hlamNeg)).add hreg

/-- Regularized Hessian choice `G_k^2` `\eqref{rnm_new}` (`main.tex:557`) satisfies both
`MatrixGeScalarId` and `MatrixGe G_k^2 (hessMat f xk)`. -/
theorem hessApprox2_cond {m n : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hh : ContDiff ℝ 2 h)
    {b₁ : ℝ} (hb₁ : 0 ≤ b₁) (σ μBar : ℝ) (xk xBark : EuclideanSpace ℝ (Fin n)) :
    let G := hessApprox2 h A b b₁ σ μBar xk xBark
    MatrixGeScalarId G (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) ∧ MatrixGe G (hessMat f xk) := by
  subst hf_eq
  dsimp only
  let H : Matrix (Fin m) (Fin m) ℝ := hessMat h (matMulLin A xk - b)
  have hH_symm : H.IsSymm := hessMat_isSymm hh _
  have hreg : ((b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (mul_nonneg hb₁ (Real.rpow_nonneg (norm_nonneg _) _))
  refine ⟨?_, ?_⟩
  · rw [matrixGeScalarId_def, hessApprox2_def, add_sub_cancel_right]
    exact posSemidef_transpose_mul_mul A (posPartMat_posSemidef hH_symm)
  · rw [matrixGe_def, hessApprox2_def, hessMat_comp_affine A b hh xk]
    have heq : Aᵀ * posPartMat H * A +
          (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          Aᵀ * H * A =
        Aᵀ * (posPartMat H - H) * A +
          (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [add_sub_right_comm, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [heq]
    exact (posSemidef_transpose_mul_mul A (posPartMat_sub_posSemidef hH_symm)).add hreg

/-- Regularized Hessian choice `G_k^3` `\eqref{rnm_old}` (`main.tex:562`) satisfies both
`MatrixGeScalarId` and `MatrixGe G_k^3 (hessMat f xk)`. -/
theorem hessApprox3_cond {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (σ μBar : ℝ) (xk xBark : EuclideanSpace ℝ (Fin n)) :
    let G := hessApprox3 f b₁ b₂ σ μBar xk xBark
    MatrixGeScalarId G (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) ∧ MatrixGe G (hessMat f xk) := by
  dsimp only
  let H : Matrix (Fin n) (Fin n) ℝ := hessMat f xk
  have hH_symm : H.IsSymm := hessMat_isSymm hf xk
  let lamNeg : ℝ := max (-minEig H) 0
  have hlamNeg : 0 ≤ lamNeg := le_max_right _ _
  refine ⟨?_, ?_⟩
  · rw [matrixGeScalarId_def, hessApprox3_def]
    have heq : H + (b₂ * lamNeg + b₁ * ‖μBar • (xk - xBark)‖ ^ σ) •
          (1 : Matrix (Fin n) (Fin n) ℝ) -
          (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (H + lamNeg • (1 : Matrix (Fin n) (Fin n) ℝ)) +
          ((b₂ - 1) * lamNeg) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp; ring
    rw [heq]
    exact (posSemidef_add_max_neg_minEig hH_symm).add
      (Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hb₂) hlamNeg))
  · rw [matrixGe_def, hessApprox3_def, add_sub_cancel_left]
    exact Matrix.PosSemidef.one.smul
      (add_nonneg (mul_nonneg (by linarith) hlamNeg)
        (mul_nonneg hb₁ (Real.rpow_nonneg (norm_nonneg _) _)))

/-- Unconditional Loewner domination `G_k^1 ⪰ G_k^2` for `1 ≤ b₂`. -/
theorem hessApprox1_ge_hessApprox2 {m n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hh : ContDiff ℝ 2 h)
    (b₁ : ℝ) {b₂ : ℝ} (hb₂ : 1 ≤ b₂) (σ μBar : ℝ)
    (xk xBark : EuclideanSpace ℝ (Fin n)) :
    MatrixGe (hessApprox1 h A b f b₁ b₂ σ μBar xk xBark)
      (hessApprox2 h A b b₁ σ μBar xk xBark) := by
  subst hf_eq
  let H : Matrix (Fin m) (Fin m) ℝ := hessMat h (matMulLin A xk - b)
  have hH_symm : H.IsSymm := hessMat_isSymm hh _
  let lamNeg : ℝ := max (-minEig H) 0
  have hlamNeg : 0 ≤ lamNeg := le_max_right _ _
  rw [matrixGe_def, hessApprox1_def, hessApprox2_def, hessMat_comp_affine A b hh xk]
  have hdiff : (Aᵀ * H * A + (b₂ * lamNeg) • (Aᵀ * A) +
        (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ)) -
        (Aᵀ * posPartMat H * A +
          (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Aᵀ * ((H + lamNeg • (1 : Matrix (Fin m) (Fin m) ℝ)) - posPartMat H) * A +
        ((b₂ - 1) * lamNeg) • (Aᵀ * A) := by
    rw [add_sub_add_right_eq_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    ext i j; simp; ring
  rw [hdiff]
  have hATA : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact (posSemidef_transpose_mul_mul A
    (add_max_neg_minEig_sub_posPartMat_posSemidef hH_symm)).add
    (hATA.smul (mul_nonneg (sub_nonneg.mpr hb₂) hlamNeg))

private theorem l2_opNorm_le_of_posSemidef_le {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM₂ : M₂.PosSemidef) (hdiff : (M₁ - M₂).PosSemidef) :
    ‖M₂‖ ≤ ‖M₁‖ := by
  by_cases hn : Nonempty (Fin n)
  · have hM₁ : M₁.PosSemidef := by simpa using hM₂.add hdiff
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let i₀ : Fin n := e ⟨0, Fintype.card_pos⟩
    let v : EuclideanSpace ℝ (Fin n) := hM₂.isHermitian.eigenvectorBasis i₀
    have hv : ‖v‖ = 1 := hM₂.isHermitian.eigenvectorBasis.norm_eq_one i₀
    have heig : hM₂.isHermitian.eigenvalues i₀ = ‖M₂‖ := by
      rw [hM₂.l2_opNorm_eq_maxEigenvalue, Matrix.IsHermitian.maxEigenvalue_def]
      dsimp only [i₀]
      rw [hM₂.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]
    have hM₂v : M₂.toEuclideanLin v = ‖M₂‖ • v := by
      apply WithLp.ofLp_injective 2
      change M₂ *ᵥ v.ofLp = (‖M₂‖ • v).ofLp
      simpa [heig] using hM₂.isHermitian.mulVec_eigenvectorBasis i₀
    have hinner2 : ⟪v, M₂.toEuclideanLin v⟫_ℝ = ‖M₂‖ := by
      rw [hM₂v, inner_smul_right, real_inner_self_eq_norm_sq, hv]; norm_num
    have hle_inner : ⟪v, M₂.toEuclideanLin v⟫_ℝ ≤ ⟪v, M₁.toEuclideanLin v⟫_ℝ := by
      have hq : 0 ≤ v.ofLp ⬝ᵥ (M₁ - M₂) *ᵥ v.ofLp := by
        simpa using hdiff.dotProduct_mulVec_nonneg v.ofLp
      rw [Matrix.sub_mulVec, dotProduct_sub] at hq
      have hi : ∀ M : Matrix (Fin n) (Fin n) ℝ,
          ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := fun M ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
        exact dotProduct_comm _ _
      rw [hi M₁, hi M₂]; linarith
    have hinner1 : ⟪v, M₁.toEuclideanLin v⟫_ℝ ≤ ‖M₁‖ := by
      simpa [hM₁.l2_opNorm_eq_maxEigenvalue, hv] using
        hM₁.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq v
    linarith
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have h0 : M₁ = 0 := Matrix.ext fun i _ ↦ (IsEmpty.false i).elim
    have h0' : M₂ = 0 := Matrix.ext fun i _ ↦ (IsEmpty.false i).elim
    rw [h0, h0']

/-- `G_k^2` is at least as close to `∇²f(x^k)` in spectral norm as `G_k^1` (`main.tex:560`). -/
theorem hessApprox1_sub_hessMat_norm_ge {m n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hh : ContDiff ℝ 2 h)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 1 ≤ b₂) (σ μBar : ℝ)
    (xk xBark : EuclideanSpace ℝ (Fin n)) :
    ‖hessApprox2 h A b b₁ σ μBar xk xBark - hessMat f xk‖ ≤
      ‖hessApprox1 h A b f b₁ b₂ σ μBar xk xBark - hessMat f xk‖ := by
  have h2 := (hessApprox2_cond A b hf_eq hh hb₁ σ μBar xk xBark).2
  have hge := hessApprox1_ge_hessApprox2 A b hf_eq hh b₁ hb₂ σ μBar xk xBark
  rw [matrixGe_def] at h2 hge
  have hdiff : ((hessApprox1 h A b f b₁ b₂ σ μBar xk xBark - hessMat f xk) -
      (hessApprox2 h A b b₁ σ μBar xk xBark - hessMat f xk)).PosSemidef := by
    simpa [sub_sub_sub_cancel_right] using hge
  exact l2_opNorm_le_of_posSemidef_le h2 hdiff

/-- Sharp repair of `main.tex:560`: when `∇²h(Ax^k - b) ⪰ 0`, `G_k^1 = G_k^2`. -/
theorem hessApprox1_eq_hessApprox2_of_hess_h_posSemidef {m n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hh : ContDiff ℝ 2 h)
    {xk : EuclideanSpace ℝ (Fin n)}
    (hpos : (hessMat h (matMulLin A xk - b)).PosSemidef)
    (b₁ b₂ σ μBar : ℝ) (xBark : EuclideanSpace ℝ (Fin n)) :
    hessApprox1 h A b f b₁ b₂ σ μBar xk xBark =
      hessApprox2 h A b b₁ σ μBar xk xBark := by
  subst hf_eq
  let H := hessMat h (matMulLin A xk - b)
  have hH_symm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian
  have hmin : 0 ≤ minEig H := by
    rw [minEig_of_isSymm hH_symm]
    exact (Matrix.IsHermitian.posSemidef_iff_minEigenvalue_nonneg _).mp hpos
  have hmax : max (-minEig H) 0 = 0 := max_eq_right (by linarith)
  rw [hessApprox1_def, hessApprox2_def, hessMat_comp_affine A b hh xk, hmax, mul_zero, zero_smul,
    add_zero, posPartMat_eq_self_of_posSemidef hpos]

/-- **Case-1 counterexample (`main.tex:560`)**: for `n = 1, m = 2, A = (1, 1)ᵀ, b = 0`, and
separable quadratic `h(y₁, y₂) = ½ y₁² - ¼ y₂²`, `(hessMat f xk).PosSemidef` holds at every
point `xk`, yet `hessApprox1 ≠ hessApprox2` for every `b₂ ≥ 1`. -/
theorem exists_hessMat_posSemidef_hessApprox1_ne_hessApprox2 :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)),
      let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ h (matMulLin A x - b)
      (∀ y, h y = (1 / 2 : ℝ) * (y 0) ^ 2 - (1 / 4 : ℝ) * (y 1) ^ 2) ∧
      ContDiff ℝ 2 h ∧ ContDiff ℝ 2 f ∧
      (∀ xk, (hessMat f xk).PosSemidef) ∧
      (∀ (b₁ b₂ σ μBar : ℝ) (xk xBark : EuclideanSpace ℝ (Fin 1)), 1 ≤ b₂ →
        hessApprox1 h A b f b₁ b₂ σ μBar xk xBark ≠
          hessApprox2 h A b b₁ σ μBar xk xBark) := by
  let h : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2 - (1 / 4 : ℝ) * (y 1) ^ 2
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ h (matMulLin A x - b)
  have hh_cd : ContDiff ℝ 2 h := by
    have h0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)
    have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * (y 1) ^ 2) :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact h0.sub h1
  have hf_cd : ContDiff ℝ 2 f :=
    hh_cd.comp ((matMulLin A).contDiff.sub contDiff_const)
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), -(1 / 2)]
  have hhess_h : ∀ y, hessMat h y = D := fun y ↦ by
    have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2),
        gradMap h z = WithLp.toLp 2 ![z 0, -(1 / 2 : ℝ) * z 1] := fun z ↦ by
      apply ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradMap]
      have hd0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 0) ^ 2)
          (z 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
        have hp := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := z)).pow 2).const_mul (1 / 2 : ℝ)
        refine hp.congr_fderiv ?_
        ext w; simp; ring
      have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * (w 1) ^ 2)
          (((1 / 2 : ℝ) * z 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
        have hp := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := z)).pow 2).const_mul (1 / 4 : ℝ)
        refine hp.congr_fderiv ?_
        ext w; simp; ring
      have hf_fd : fderiv ℝ h z =
          z 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
          ((1 / 2 : ℝ) * z 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
        (hd0.sub hd1).fderiv
      rw [hf_fd]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    have hgrad_eq : gradMap h = fun z ↦ (Matrix.toEuclideanLin D : _ →ₗ[ℝ] _) z := by
      ext z i
      rw [hgrad z]
      fin_cases i <;> simp [D, Matrix.mulVec_diagonal]
    apply Matrix.toEuclideanLin.injective
    have hclm_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (Matrix.toEuclideanLin D : _ →ₗ[ℝ] _) z) =
        ⇑(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) D) :=
      funext fun z ↦ (Matrix.toEuclideanCLM_apply (𝕜 := ℝ) D z).symm
    have hd_lin : HasFDerivAt (⇑(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) D))
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) D) y :=
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) D).hasFDerivAt
    rw [toEuclideanLin_hessMat, hgrad_eq, hclm_eq, hd_lin.fderiv]
    refine LinearMap.ext fun z ↦ ?_
    exact Matrix.toEuclideanCLM_apply (𝕜 := ℝ) D z
  have hD_symm : D.IsSymm := Matrix.isSymm_diagonal _
  have hminD : minEig D ≤ -(1 / 2 : ℝ) := by
    rw [minEig_of_isSymm hD_symm]
    let x₁ : Fin 2 → ℝ := ![0, 1]
    have hle := (Matrix.isHermitian_iff_isSymm.mpr hD_symm).minEigenvalue_mul_dotProduct_le x₁
    have hx₁1 : x₁ ⬝ᵥ x₁ = 1 := by simp [x₁, dotProduct, Fin.sum_univ_two]
    have hx₁D : x₁ ⬝ᵥ D *ᵥ x₁ = -(1 / 2 : ℝ) := by
      simp [x₁, D, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
    rw [hx₁1, mul_one, hx₁D] at hle
    exact hle
  have hhess_f : ∀ xk, hessMat f xk = !![(1 / 2 : ℝ)] := fun xk ↦ by
    change hessMat (fun z ↦ h (matMulLin A z - b)) xk = _
    rw [hessMat_comp_affine A b hh_cd xk, hhess_h]
    ext i j; fin_cases i; fin_cases j
    simp [A, D, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]; norm_num
  refine ⟨h, A, b, fun _ ↦ rfl, hh_cd, hf_cd, fun xk ↦ ?_, fun b₁ b₂ σ μBar xk xBark hb₂ hne ↦ ?_⟩
  · rw [hhess_f xk]
    refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
    · have hmv : x 0 * (!![(1 / 2 : ℝ)] *ᵥ x) 0 = (1 / 2 : ℝ) * (x 0) ^ 2 := by
        simp [Matrix.mulVec, dotProduct]; ring
      rw [star_trivial, dotProduct, Fin.sum_univ_one, hmv]
      positivity
  · let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hAe0 : Matrix.toEuclideanLin A e₀ =
        EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;>
        simp [e₀, A, Matrix.mulVec, dotProduct, EuclideanSpace.single]
    have hDe0 : Matrix.toEuclideanLin D (EuclideanSpace.single (0 : Fin 2) 1) =
        (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext i; fin_cases i <;>
        simp [D, Matrix.mulVec_diagonal, EuclideanSpace.single]
    have hDe1 : Matrix.toEuclideanLin D (EuclideanSpace.single (1 : Fin 2) 1) =
        (-(1 / 2 : ℝ)) • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;>
        simp [D, Matrix.mulVec_diagonal, EuclideanSpace.single]
    have hc0 : Matrix.toEuclideanLin (cfc (fun t : ℝ ↦ max t 0) D)
        (EuclideanSpace.single (0 : Fin 2) 1) = EuclideanSpace.single (0 : Fin 2) 1 := by
      let hH := Matrix.isHermitian_iff_isSymm.mpr hD_symm
      have h := hH.toEuclideanLin_cfc_apply_of_apply_eq_smul
        (fun t : ℝ ↦ max t 0) (μ := (1 : ℝ)) hDe0
      simpa using h
    have hc1 : Matrix.toEuclideanLin (cfc (fun t : ℝ ↦ max t 0) D)
        (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
      let hH := Matrix.isHermitian_iff_isSymm.mpr hD_symm
      have h := hH.toEuclideanLin_cfc_apply_of_apply_eq_smul
        (fun t : ℝ ↦ max t 0) (μ := -(1 / 2 : ℝ)) hDe1
      have hmax0 : max (-(1 / 2 : ℝ)) 0 = 0 := by norm_num
      simpa [hmax0] using h
    have hpos_eval : ⟪e₀, Matrix.toEuclideanLin (Aᵀ * posPartMat D * A) e₀⟫_ℝ = 1 := by
      have hconj := Matrix.inner_toEuclideanLin_toEuclideanLin A (posPartMat D) e₀
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hconj
      rw [← hconj, hAe0, map_add, posPartMat_def, hc0, hc1, add_zero]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single]
    have h1_eval : ⟪e₀, Matrix.toEuclideanLin (hessApprox1 h A b f b₁ b₂ σ μBar xk xBark) e₀⟫_ℝ =
        1 / 2 + b₂ * max (-minEig D) 0 * 2 + b₁ * ‖μBar • (xk - xBark)‖ ^ σ := by
      rw [hessApprox1_def, hhess_f xk, hhess_h, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, inner_add_right, inner_add_right, map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_right, inner_smul_right]
      have haa : Aᵀ * A = !![(2 : ℝ)] := by
        ext i j; fin_cases i; fin_cases j
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      have hee0 : ⟪e₀, e₀⟫_ℝ = 1 := by
        simp [e₀, PiLp.norm_single]
      have hhf : ⟪e₀, Matrix.toEuclideanLin !![(1 / 2 : ℝ)] e₀⟫_ℝ = 1 / 2 := by
        simp [e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec]
      have hATA : ⟪e₀, Matrix.toEuclideanLin (Aᵀ * A) e₀⟫_ℝ = 2 := by
        rw [haa]
        simp [e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec]
      have hI : ⟪e₀, Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) e₀⟫_ℝ = 1 := by
        simpa [Matrix.toEuclideanLin] using hee0
      rw [hhf, hATA, hI]
      ring
    have h2_eval : ⟪e₀, Matrix.toEuclideanLin (hessApprox2 h A b b₁ σ μBar xk xBark) e₀⟫_ℝ =
        1 + b₁ * ‖μBar • (xk - xBark)‖ ^ σ := by
      rw [hessApprox2_def, hhess_h, map_add, LinearMap.add_apply, inner_add_right, hpos_eval,
        map_smul, LinearMap.smul_apply, inner_smul_right]
      have hI : ⟪e₀, Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) e₀⟫_ℝ = 1 := by
        simp [e₀, Matrix.toEuclideanLin, PiLp.norm_single]
      rw [hI, mul_one]
    have hcongr := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ ⟪e₀, M.toEuclideanLin e₀⟫_ℝ) hne
    rw [h1_eval, h2_eval] at hcongr
    have hmax_ge : (1 / 2 : ℝ) ≤ max (-minEig D) 0 := le_trans (by linarith) (le_max_left _ _)
    nlinarith

private theorem l2_opNorm_posPartMat_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) : ‖posPartMat M‖ ≤ ‖M‖ := by
  by_cases hm : Nonempty (Fin m)
  · have hP := posPartMat_posSemidef hM
    have hH := Matrix.isHermitian_iff_isSymm.mpr hM
    have hsa : IsSelfAdjoint M := hH.isSelfAdjoint
    have hnormM : ‖M‖ • (1 : Matrix (Fin m) (Fin m) ℝ) = cfc (fun _ : ℝ ↦ ‖M‖) M := by
      rw [cfc_const ‖M‖ M hsa, Algebra.algebraMap_eq_smul_one]
    have hdiff : (‖M‖ • (1 : Matrix (Fin m) (Fin m) ℝ) - posPartMat M).PosSemidef := by
      have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ M) :=
        fun g ↦ M.finite_real_spectrum.continuousOn g
      rw [← Matrix.nonneg_iff_posSemidef, hnormM, posPartMat_def,
        ← cfc_sub (fun _ : ℝ ↦ ‖M‖) (fun t : ℝ ↦ max t 0) M (hcont _) (hcont _)]
      refine cfc_nonneg (R := ℝ) (a := M) fun (t : ℝ) ht ↦ ?_
      rw [hH.spectrum_real_eq_range_eigenvalues] at ht
      rcases ht with ⟨i, rfl⟩
      have hle : |hH.eigenvalues i| ≤ ‖M‖ := by
        rw [hH.l2_opNorm_eq_norm_eigenvalues]
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i
      linarith [max_le (le_trans (le_abs_self _) hle) (norm_nonneg M)]
    have hle := l2_opNorm_le_of_posSemidef_le hP hdiff
    exact hle.trans ((norm_smul ‖M‖ (1 : Matrix (Fin m) (Fin m) ℝ)).le.trans
      (by rw [Real.norm_of_nonneg (norm_nonneg M)]; exact
        mul_le_of_le_one_right (norm_nonneg M) Matrix.l2_opNorm_one_le))
  · have : IsEmpty (Fin m) := not_nonempty_iff.mp hm
    have h0 : M = 0 := Matrix.ext fun i _ ↦ (IsEmpty.false i).elim
    have h0' : posPartMat M = 0 := Matrix.ext fun i _ ↦ (IsEmpty.false i).elim
    rw [h0', h0]

private theorem exists_norm_bound_reg_term (n : ℕ) (b₁ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (μMin μMax : ℝ) (l u : EuclideanSpace ℝ (Fin n)) :
    ∃ C > (0 : ℝ), ∀ xk ∈ boxSet l u, ∀ xBark ∈ boxSet l u,
      ∀ μBar ∈ Set.Icc μMin μMax,
        ‖(b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ C := by
  by_cases hne : (boxSet l u).Nonempty
  · obtain ⟨R₀, hR₀⟩ := (isCompact_boxSet l u).isBounded.exists_norm_le
    let R : ℝ := max R₀ 0
    have hR0 : 0 ≤ R := le_max_right R₀ 0
    let Mμ : ℝ := max |μMin| |μMax|
    have hMμ0 : 0 ≤ Mμ := le_trans (abs_nonneg μMin) (le_max_left _ _)
    let D : ℝ := Mμ * (2 * R)
    let C : ℝ := max (|b₁| * D ^ σ) 1
    refine ⟨C, by positivity, fun xk hxk xBark hxBark μBar hμBar ↦ ?_⟩
    have hxkR : ‖xk‖ ≤ R := (hR₀ xk hxk).trans (le_max_left _ _)
    have hxBarkR : ‖xBark‖ ≤ R := (hR₀ xBark hxBark).trans (le_max_left _ _)
    have hμ_abs : |μBar| ≤ Mμ := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le μMin, le_max_left |μMin| |μMax|, hμBar.1],
        by linarith [le_abs_self μMax, le_max_right |μMin| |μMax|, hμBar.2]⟩
    have hnorm_vec : ‖μBar • (xk - xBark)‖ ≤ D := by
      rw [norm_smul, Real.norm_eq_abs]
      have hsub : ‖xk - xBark‖ ≤ 2 * R := by
        calc ‖xk - xBark‖ ≤ ‖xk‖ + ‖xBark‖ := norm_sub_le xk xBark
          _ ≤ R + R := add_le_add hxkR hxBarkR
          _ = 2 * R := by ring
      exact mul_le_mul hμ_abs hsub (norm_nonneg _) hMμ0
    have hrpow : ‖μBar • (xk - xBark)‖ ^ σ ≤ D ^ σ :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm_vec hσ
    calc ‖(b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ)‖
        = |b₁ * ‖μBar • (xk - xBark)‖ ^ σ| * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |b₁ * ‖μBar • (xk - xBark)‖ ^ σ| * 1 :=
          mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (abs_nonneg _)
      _ = |b₁| * ‖μBar • (xk - xBark)‖ ^ σ := by
          rw [mul_one, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      _ ≤ |b₁| * D ^ σ := mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)
      _ ≤ C := le_max_left _ _
  · refine ⟨1, zero_lt_one, fun xk hxk ↦ False.elim (hne ⟨xk, hxk⟩)⟩

private theorem exists_norm_bound_hessMat {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (l u : EuclideanSpace ℝ (Fin n)) :
    ∃ C > (0 : ℝ), ∀ xk ∈ boxSet l u, ‖hessMat f xk‖ ≤ C := by
  by_cases hne : (boxSet l u).Nonempty
  · have hcont : Continuous (fun x ↦ ‖hessMat f x‖) := (continuous_hessMat hf).norm
    obtain ⟨z₀, _, hz₀⟩ := (isCompact_boxSet l u).exists_isMaxOn hne hcont.continuousOn
    exact ⟨max ‖hessMat f z₀‖ 1, by positivity, fun x hx ↦ (hz₀ hx).trans (le_max_left _ _)⟩
  · exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩

private theorem exists_norm_bound_hessMat_affine {m n : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (hh : ContDiff ℝ 2 h) (l u : EuclideanSpace ℝ (Fin n)) :
    ∃ C > (0 : ℝ), ∀ xk ∈ boxSet l u, ‖hessMat h (matMulLin A xk - b)‖ ≤ C := by
  by_cases hne : (boxSet l u).Nonempty
  · have hcont : Continuous (fun x ↦ ‖hessMat h (matMulLin A x - b)‖) :=
      ((continuous_hessMat hh).comp ((matMulLin A).continuous.sub continuous_const)).norm
    obtain ⟨z₀, _, hz₀⟩ := (isCompact_boxSet l u).exists_isMaxOn hne hcont.continuousOn
    exact ⟨max ‖hessMat h (matMulLin A z₀ - b)‖ 1, by positivity,
      fun x hx ↦ (hz₀ hx).trans (le_max_left _ _)⟩
  · exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩

/-- Uniform spectral-norm bound on `boxSet l u × boxSet l u × [μMin, μMax]` for `G_k^1`. -/
theorem exists_norm_bound_hessApprox1 {m n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (b₁ b₂ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (μMin μMax : ℝ) (l u : EuclideanSpace ℝ (Fin n)) :
    ∃ cBar > (0 : ℝ), ∀ xk ∈ boxSet l u, ∀ xBark ∈ boxSet l u,
      ∀ μBar ∈ Set.Icc μMin μMax,
        ‖hessApprox1 h A b f b₁ b₂ σ μBar xk xBark‖ ≤ cBar := by
  obtain ⟨Cf, hCf, hCf_bd⟩ := exists_norm_bound_hessMat hf l u
  obtain ⟨Ch, hCh, hCh_bd⟩ := exists_norm_bound_hessMat_affine A b hh l u
  obtain ⟨Cr, hCr, hCr_bd⟩ := exists_norm_bound_reg_term n b₁ hσ μMin μMax l u
  refine ⟨Cf + |b₂| * Ch * ‖Aᵀ * A‖ + Cr, by positivity,
    fun xk hxk xBark hxBark μBar hμBar ↦ ?_⟩
  rw [hessApprox1_def]
  have h1 := norm_add_le (hessMat f xk +
    (b₂ * max (-minEig (hessMat h (matMulLin A xk - b))) 0) • (Aᵀ * A))
    ((b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have h2 := norm_add_le (hessMat f xk)
    ((b₂ * max (-minEig (hessMat h (matMulLin A xk - b))) 0) • (Aᵀ * A))
  have hH_symm : (hessMat h (matMulLin A xk - b)).IsSymm := hessMat_isSymm hh _
  have hmin_abs : |minEig (hessMat h (matMulLin A xk - b))| ≤
      ‖hessMat h (matMulLin A xk - b)‖ := by
    let hH := Matrix.isHermitian_iff_isSymm.mpr hH_symm
    rw [minEig_of_isSymm hH_symm, hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    exact le_max_left _ _
  have hmax_le : max (-minEig (hessMat h (matMulLin A xk - b))) 0 ≤ Ch :=
    max_le ((neg_le_abs _).trans (hmin_abs.trans (hCh_bd xk hxk))) hCh.le
  have hmid : ‖(b₂ * max (-minEig (hessMat h (matMulLin A xk - b))) 0) • (Aᵀ * A)‖ ≤
      |b₂| * Ch * ‖Aᵀ * A‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (le_max_right (-minEig (hessMat h (matMulLin A xk - b))) 0)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (abs_nonneg _))
      (norm_nonneg _)
  linarith [hCf_bd xk hxk, hCr_bd xk hxk xBark hxBark μBar hμBar]

/-- Uniform spectral-norm bound on `boxSet l u × boxSet l u × [μMin, μMax]` for `G_k^2`. -/
theorem exists_norm_bound_hessApprox2 {m n : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (hh : ContDiff ℝ 2 h) (b₁ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (μMin μMax : ℝ) (l u : EuclideanSpace ℝ (Fin n)) :
    ∃ cBar > (0 : ℝ), ∀ xk ∈ boxSet l u, ∀ xBark ∈ boxSet l u,
      ∀ μBar ∈ Set.Icc μMin μMax,
        ‖hessApprox2 h A b b₁ σ μBar xk xBark‖ ≤ cBar := by
  obtain ⟨Ch, hCh, hCh_bd⟩ := exists_norm_bound_hessMat_affine A b hh l u
  obtain ⟨Cr, hCr, hCr_bd⟩ := exists_norm_bound_reg_term n b₁ hσ μMin μMax l u
  refine ⟨‖Aᵀ‖ * Ch * ‖A‖ + Cr, by positivity, fun xk hxk xBark hxBark μBar hμBar ↦ ?_⟩
  rw [hessApprox2_def]
  have h1 := norm_add_le (Aᵀ * posPartMat (hessMat h (matMulLin A xk - b)) * A)
    ((b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hpos : ‖posPartMat (hessMat h (matMulLin A xk - b))‖ ≤ Ch :=
    (l2_opNorm_posPartMat_le (hessMat_isSymm hh _)).trans (hCh_bd xk hxk)
  have hmul : ‖Aᵀ * posPartMat (hessMat h (matMulLin A xk - b)) * A‖ ≤ ‖Aᵀ‖ * Ch * ‖A‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hpos (norm_nonneg _)))
      (norm_nonneg _))
  linarith [hCr_bd xk hxk xBark hxBark μBar hμBar]

/-- Uniform spectral-norm bound on `boxSet l u × boxSet l u × [μMin, μMax]` for `G_k^3`. -/
theorem exists_norm_bound_hessApprox3 {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (b₁ b₂ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (μMin μMax : ℝ) (l u : EuclideanSpace ℝ (Fin n)) :
    ∃ cBar > (0 : ℝ), ∀ xk ∈ boxSet l u, ∀ xBark ∈ boxSet l u,
      ∀ μBar ∈ Set.Icc μMin μMax,
        ‖hessApprox3 f b₁ b₂ σ μBar xk xBark‖ ≤ cBar := by
  obtain ⟨Cf, hCf, hCf_bd⟩ := exists_norm_bound_hessMat hf l u
  obtain ⟨Cr, hCr, hCr_bd⟩ := exists_norm_bound_reg_term n b₁ hσ μMin μMax l u
  refine ⟨Cf + |b₂| * Cf + Cr, by positivity, fun xk hxk xBark hxBark μBar hμBar ↦ ?_⟩
  rw [hessApprox3_def]
  have hH_symm : (hessMat f xk).IsSymm := hessMat_isSymm hf xk
  have hmin_abs : |minEig (hessMat f xk)| ≤ ‖hessMat f xk‖ := by
    let hH := Matrix.isHermitian_iff_isSymm.mpr hH_symm
    rw [minEig_of_isSymm hH_symm, hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    exact le_max_left _ _
  have hmax_le : max (-minEig (hessMat f xk)) 0 ≤ Cf :=
    max_le ((neg_le_abs _).trans (hmin_abs.trans (hCf_bd xk hxk))) hCf.le
  have hsplit : (b₂ * max (-minEig (hessMat f xk)) 0 + b₁ * ‖μBar • (xk - xBark)‖ ^ σ) •
      (1 : Matrix (Fin n) (Fin n) ℝ) =
      (b₂ * max (-minEig (hessMat f xk)) 0) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    add_smul _ _ _
  have h1 := norm_add_le (hessMat f xk)
    ((b₂ * max (-minEig (hessMat f xk)) 0 + b₁ * ‖μBar • (xk - xBark)‖ ^ σ) •
      (1 : Matrix (Fin n) (Fin n) ℝ))
  rw [hsplit] at h1
  have h2 := norm_add_le ((b₂ * max (-minEig (hessMat f xk)) 0) • (1 : Matrix (Fin n) (Fin n) ℝ))
    ((b₁ * ‖μBar • (xk - xBark)‖ ^ σ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hmid : ‖(b₂ * max (-minEig (hessMat f xk)) 0) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤
      |b₂| * Cf := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (le_max_right (-minEig (hessMat f xk)) 0)]
    exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by positivity)).trans
      (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hmax_le (abs_nonneg _))
  rw [hsplit]
  linarith [hCf_bd xk hxk, hCr_bd xk hxk xBark hxBark μBar hμBar]

/-- Combined uniform spectral-norm bound for all three Hessian approximations `G_k^1, G_k^2, G_k^3`
on `boxSet l u × boxSet l u × [μMin, μMax]`. -/
theorem exists_norm_bound_hessApprox123 {m n : ℕ} [NeZero m] [NeZero n]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (b₁ b₂ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (μMin μMax : ℝ) (l u : EuclideanSpace ℝ (Fin n)) :
    ∃ cBar > (0 : ℝ), ∀ xk ∈ boxSet l u, ∀ xBark ∈ boxSet l u,
      ∀ μBar ∈ Set.Icc μMin μMax,
        ‖hessApprox1 h A b f b₁ b₂ σ μBar xk xBark‖ ≤ cBar ∧
        ‖hessApprox2 h A b b₁ σ μBar xk xBark‖ ≤ cBar ∧
        ‖hessApprox3 f b₁ b₂ σ μBar xk xBark‖ ≤ cBar := by
  obtain ⟨c1, hc1, h1⟩ := exists_norm_bound_hessApprox1 A b hf hh b₁ b₂ hσ μMin μMax l u
  obtain ⟨c2, hc2, h2⟩ := exists_norm_bound_hessApprox2 A b hh b₁ hσ μMin μMax l u
  obtain ⟨c3, hc3, h3⟩ := exists_norm_bound_hessApprox3 hf b₁ b₂ hσ μMin μMax l u
  refine ⟨max c1 (max c2 c3), lt_of_lt_of_le hc1 (le_max_left _ _),
    fun xk hxk xBark hxBark μBar hμBar ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (h1 xk hxk xBark hxBark μBar hμBar).trans (le_max_left _ _)
  · exact (h2 xk hxk xBark hxBark μBar hμBar).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 xk hxk xBark hxBark μBar hμBar).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end HessianApproximations

end Papers.arxiv_2312_15718
