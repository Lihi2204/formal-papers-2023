module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias J. Ehrhardt and Lindon Roberts, "Analyzing Inexact Hypergradients for Bilevel Learning",
arXiv:2301.04764 (revised2), https://arxiv.org/abs/2301.04764. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2301_04764.Background

import PaperLib.Optimization.FirstOrder.ConvexGradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Unified Hypergradient Computation via Quadratic Subproblems

Formalization of Section 3 of Matthias J. Ehrhardt and Lindon Roberts,
*Analyzing Inexact Hypergradients for Bilevel Learning* (`arXiv:2301.04764`, revised2).

## Main declarations

- **Quadratic linear-system subproblem (`Papers.«arxiv-2301.04764»`)**:
  - `quadSubproblem`, `quadSubproblem_def`, `quadSubproblem_zero`,
    `contDiff_quadSubproblem`, `hasFDerivAt_quadSubproblem_of_isSymm`,
    `hasGradientAt_quadSubproblem_of_isSymm`, `gradient_quadSubproblem_of_isSymm`,
    `gradient_quadSubproblem_zero_of_isSymm`, `hasFDerivAt_gradient_quadSubproblem_of_isSymm`,
    `hessYY_quadSubproblem_of_isSymm`.
  - Under `LowerSmoothStrongConvex`: `lowerSmoothStrongConvex_quadSubproblem`,
    `strongConvexOn_quadSubproblem`, `hasLipschitzGrad_quadSubproblem`,
    `gradient_quadSubproblem_hessYY_inv`, `isMinOn_quadSubproblem_iff_eq`,
    `existsUnique_isMinOn_quadSubproblem`,
    `mu_mul_norm_sub_le_norm_gradient_quadSubproblem`,
    `norm_gradient_quadSubproblem_le_L_mul_norm_sub`,
    `norm_sub_le_norm_gradient_quadSubproblem_div`.
- **Gradient descent and heavy-ball iterates on `quadSubproblem` (`Papers.«arxiv-2301.04764»`)**:
  - `quadGdStep`, `quadGdStep_def`, `quadGdIter`, `quadGdIter_zero`, `quadGdIter_succ`,
    `quadGdIter_def`, `quadGdIter_eq_lowerGdIter`.
  - `quadHbStep`, `quadHbStep_def`, `quadHbStep_fst`, `quadHbStep_snd`, `quadHbState`,
    `quadHbState_zero`, `quadHbState_succ`, `quadHbState_def`, `quadHbIter`, `quadHbIter_def`,
    `quadHbIter_zero`, `quadHbIter_succ`, `quadHbIter_zero_momentum`, `quadHbIter_eq_lowerHbIter`.
- **Equivalence of IAD and IFT (`Papers.«arxiv-2301.04764»`)**:
  - `quadGdIter_eq_smul_sum_iadGdState_of_isSymm`,
    `iadGdState_snd_eq_neg_gradient_of_isSymm`, `iadGdEstimate_eq_neg_smul_sum`,
    `iadGdEstimate_eq_iftEstimate_of_isSymm`, `iadGdEstimate_eq_iftEstimate_lowerGdIter`.
  - `quadHbIter_eq_smul_sum_iadHbState_of_isSymm`, `iadHbEstimate_eq_neg_smul_sum`,
    `iadHbEstimate_eq_iftEstimate_of_isSymm`, `iadHbEstimate_eq_iftEstimate_lowerHbIter`.
- **Non-vacuity witness (`Papers.«arxiv-2301.04764»`)**:
  - `unified_algorithm_anisotropic_witness`.

## Source correspondence

From `main_arxiv_revised2.tex`, Section `\label{sec_unified_alg}`:
- Quadratic subproblem $\Phi(q) = \frac{1}{2} q^T A(y) q - \nabla f(y)^T q$:
  `quadSubproblem`, `gradient_quadSubproblem_of_isSymm`, `strongConvexOn_quadSubproblem`,
  `hasLipschitzGrad_quadSubproblem`, `isMinOn_quadSubproblem_iff_eq`.
- `\label{eq_gd_inexact_ad:new}`, `\label{thm:gd_inexact_ad:new}`:
  `quadGdStep`, `quadGdIter`, `quadGdIter_eq_smul_sum_iadGdState_of_isSymm`,
  `iadGdState_snd_eq_neg_gradient_of_isSymm`, `iadGdEstimate_eq_iftEstimate_of_isSymm`,
  `iadGdEstimate_eq_iftEstimate_lowerGdIter`.
- `\label{eq_hb_inexact_ad:new}`, `\label{thm:hb_inexact_ad:new}`:
  `quadHbStep`, `quadHbState`, `quadHbIter`, `quadHbIter_eq_smul_sum_iadHbState_of_isSymm`,
  `iadHbEstimate_eq_iftEstimate_of_isSymm`, `iadHbEstimate_eq_iftEstimate_lowerHbIter`.
- `\label{alg:ift}`: unified IFT perspective via `iftEstimate` at `quadGdIter` and `quadHbIter`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_04764

/-! ### Quadratic Linear-System Subproblem -/

section QuadraticSubproblem

variable {d n : ℕ}

/-- Quadratic subproblem $\Phi(q) := \frac{1}{2} \langle q, A(y, \theta) q \rangle -
\langle \nabla f(y), q \rangle$ whose unique minimizer solves $A(y, \theta) q = \nabla f(y)$. -/
def quadSubproblem (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / 2 * ⟪q, (hessYY g θ y).toEuclideanLin q⟫_ℝ - ⟪gradient f y, q⟫_ℝ

/-- Definitional formula for `quadSubproblem`. -/
theorem quadSubproblem_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y q : EuclideanSpace ℝ (Fin d)) :
    quadSubproblem f g θ y q =
      1 / 2 * ⟪q, (hessYY g θ y).toEuclideanLin q⟫_ℝ - ⟪gradient f y, q⟫_ℝ := rfl

@[simp, grind =] theorem quadSubproblem_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    quadSubproblem f g θ y 0 = 0 := by
  simp [quadSubproblem_def]

private lemma hasFDerivAt_quadForm {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (b q : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z ↦ 1 / 2 * ⟪z, M.toEuclideanLin z⟫_ℝ - ⟪b, z⟫_ℝ)
      (innerSL ℝ (M.toEuclideanLin q - b)) q := by
  let L := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M
  have hL : ∀ z, L z = M.toEuclideanLin z := Matrix.toEuclideanCLM_apply M
  have hinner : HasFDerivAt (fun z ↦ ⟪z, L z⟫_ℝ)
      (fderivInnerCLM ℝ (q, L q) ∘SL (ContinuousLinearMap.id ℝ _).prod L) q :=
    (hasFDerivAt_id q).inner ℝ L.hasFDerivAt
  have hquad : HasFDerivAt (fun z ↦ 1 / 2 * ⟪z, M.toEuclideanLin z⟫_ℝ - ⟪b, z⟫_ℝ)
      ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (q, L q) ∘SL (ContinuousLinearMap.id ℝ _).prod L) -
        innerSL ℝ b) q := by
    have h1 := (hinner.const_smul (1 / 2 : ℝ)).sub (innerSL ℝ b).hasFDerivAt
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    simp [hL, smul_eq_mul]
  refine hquad.congr_fderiv ?_
  ext v
  have hcomm : ⟪q, M.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin q, v⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    conv_rhs => rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, smul_eq_mul, hL, hcomm, real_inner_comm v (M.toEuclideanLin q),
    inner_sub_left]
  ring

/-- `quadSubproblem f g θ y` is $C^2$ (in fact $C^\infty$) everywhere on $\mathbb{R}^d$. -/
theorem contDiff_quadSubproblem (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (quadSubproblem f g θ y) := by
  have heq : quadSubproblem f g θ y = fun q ↦
      1 / 2 * ⟪q, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ y) q⟫_ℝ -
        innerSL ℝ (gradient f y) q := by
    ext q
    simp [quadSubproblem_def, innerSL_apply_apply]
  rw [heq]
  have hinner : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) ↦
      ⟪q, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ y) q⟫_ℝ) :=
    contDiff_id.inner ℝ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ y)).contDiff
  exact (contDiff_const.mul hinner).sub
    (innerSL ℝ (gradient f y)).contDiff

/-- When `hessYY g θ y` is symmetric, the Fréchet derivative of `quadSubproblem f g θ y` at `q`
is `innerSL ℝ ((hessYY g θ y).toEuclideanLin q - gradient f y)`. -/
theorem hasFDerivAt_quadSubproblem_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (q : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quadSubproblem f g θ y)
      (innerSL ℝ ((hessYY g θ y).toEuclideanLin q - gradient f y)) q := by
  have heq : quadSubproblem f g θ y =
      fun z ↦ 1 / 2 * ⟪z, (hessYY g θ y).toEuclideanLin z⟫_ℝ - ⟪gradient f y, z⟫_ℝ :=
    funext fun z ↦ quadSubproblem_def f g θ y z
  rw [heq]
  exact hasFDerivAt_quadForm hSymm (gradient f y) q

/-- When `hessYY g θ y` is symmetric, `quadSubproblem f g θ y` has gradient
`(hessYY g θ y).toEuclideanLin q - gradient f y` at `q`. -/
theorem hasGradientAt_quadSubproblem_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (q : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadSubproblem f g θ y)
      ((hessYY g θ y).toEuclideanLin q - gradient f y) q :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (hasFDerivAt_quadSubproblem_of_isSymm f hSymm q)

/-- Gradient formula $\nabla \Phi(q) = A(y, \theta) q - \nabla f(y)$ when `hessYY g θ y` is
symmetric. -/
theorem gradient_quadSubproblem_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (q : EuclideanSpace ℝ (Fin d)) :
    gradient (quadSubproblem f g θ y) q = (hessYY g θ y).toEuclideanLin q - gradient f y :=
  (hasGradientAt_quadSubproblem_of_isSymm f hSymm q).gradient

/-- At `q = 0`, $\nabla \Phi(0) = -\nabla f(y)$ when `hessYY g θ y` is symmetric. -/
theorem gradient_quadSubproblem_zero_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) :
    gradient (quadSubproblem f g θ y) 0 = -gradient f y := by
  rw [gradient_quadSubproblem_of_isSymm f hSymm 0, map_zero, zero_sub]

/-- When `hessYY g θ y` is symmetric, the gradient map `gradient (quadSubproblem f g θ y)` has
constant Fréchet derivative `Matrix.toEuclideanCLM (hessYY g θ y)`. -/
theorem hasFDerivAt_gradient_quadSubproblem_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (q : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gradient (quadSubproblem f g θ y))
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ y)) q := by
  have hgrad : gradient (quadSubproblem f g θ y) = fun z ↦
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ y) z - gradient f y := by
    ext z
    rw [gradient_quadSubproblem_of_isSymm f hSymm z, Matrix.toEuclideanCLM_apply]
  rw [hgrad]
  exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ y)).hasFDerivAt.sub_const _

/-- When `hessYY g θ y` is symmetric, the Hessian `hessYY` of `quadSubproblem f g θ y` with
respect to its argument equals `hessYY g θ y` everywhere. -/
theorem hessYY_quadSubproblem_of_isSymm {m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (θ' : EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin d)) :
    hessYY (fun z (_ : EuclideanSpace ℝ (Fin m)) ↦ quadSubproblem f g θ y z) θ' q =
      hessYY g θ y := by
  have hgrad : gradY (fun z (_ : EuclideanSpace ℝ (Fin m)) ↦ quadSubproblem f g θ y z) θ' =
      gradient (quadSubproblem f g θ y) := funext fun z ↦ gradY_def _ _ _
  rw [hessYY_def, hgrad, (hasFDerivAt_gradient_quadSubproblem_of_isSymm f hSymm q).fderiv,
    StarAlgEquiv.symm_apply_apply]

/-- Under `LowerSmoothStrongConvex g θ μ L`, the quadratic subproblem `quadSubproblem f g θ y`
inherits `LowerSmoothStrongConvex` with the same parameters `μ` and `L`. -/
theorem lowerSmoothStrongConvex_quadSubproblem (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (h : LowerSmoothStrongConvex g θ μ L) (y : EuclideanSpace ℝ (Fin d)) :
    LowerSmoothStrongConvex (fun z (_ : EuclideanSpace ℝ (Fin n)) ↦ quadSubproblem f g θ y z)
      θ μ L := by
  rw [lowerSmoothStrongConvex_iff]
  refine ⟨h.mu_pos, h.mu_le_L, contDiff_quadSubproblem f g θ y, fun q ↦ ?_⟩
  rw [hessYY_quadSubproblem_of_isSymm f (h.isSymm_hessYY y) θ q]
  exact ⟨h.hess_lower y, h.hess_upper y⟩

/-- Under `LowerSmoothStrongConvex g θ μ L`, `quadSubproblem f g θ y` is globally `μ`-strongly
convex on `Set.univ`. -/
theorem strongConvexOn_quadSubproblem (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (h : LowerSmoothStrongConvex g θ μ L) (y : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ μ (quadSubproblem f g θ y) :=
  (lowerSmoothStrongConvex_quadSubproblem f h y).strongConvexOn

/-- Under `LowerSmoothStrongConvex g θ μ L`, `quadSubproblem f g θ y` has `L`-Lipschitz gradient
(`TauCeti.HasLipschitzGrad`). -/
theorem hasLipschitzGrad_quadSubproblem (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (h : LowerSmoothStrongConvex g θ μ L) (y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad L (quadSubproblem f g θ y) (gradient (quadSubproblem f g θ y)) := by
  have hsm := (lowerSmoothStrongConvex_quadSubproblem f h y).hasLipschitzGrad
  have hgrad : gradY (fun z (_ : EuclideanSpace ℝ (Fin n)) ↦ quadSubproblem f g θ y z) θ =
      gradient (quadSubproblem f g θ y) := funext fun z ↦ gradY_def _ _ _
  rwa [hgrad] at hsm

/-- At `q* = (hessYY g θ y)⁻¹.toEuclideanLin (gradient f y)`, `gradient (quadSubproblem f g θ y)`
vanishes. -/
theorem gradient_quadSubproblem_hessYY_inv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (h : LowerSmoothStrongConvex g θ μ L) (y : EuclideanSpace ℝ (Fin d)) :
    gradient (quadSubproblem f g θ y) ((hessYY g θ y)⁻¹.toEuclideanLin (gradient f y)) = 0 := by
  have hdet : IsUnit (hessYY g θ y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (h.isUnit_hessYY y)
  rw [gradient_quadSubproblem_of_isSymm f (h.isSymm_hessYY y),
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdet,
    Matrix.toLpLin_one, LinearMap.id_apply, sub_self]

/-- Characterization of the global minimizer of `quadSubproblem f g θ y`: `q` minimizes
`quadSubproblem f g θ y` on `Set.univ` if and only if
`q = (hessYY g θ y)⁻¹.toEuclideanLin (gradient f y)`. -/
theorem isMinOn_quadSubproblem_iff_eq (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (h : LowerSmoothStrongConvex g θ μ L) (y q : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (quadSubproblem f g θ y) Set.univ q ↔
      q = (hessYY g θ y)⁻¹.toEuclideanLin (gradient f y) := by
  have hconv : ConvexOn ℝ Set.univ (quadSubproblem f g θ y) :=
    strongConvexOn_zero.mp ((strongConvexOn_quadSubproblem f h y).mono h.mu_pos.le)
  have hgrad := hasGradientAt_quadSubproblem_of_isSymm f (h.isSymm_hessYY y)
  rw [isMinOn_iff_gradient_eq_zero_of_convexOn hconv hgrad q, sub_eq_zero]
  have hdet : IsUnit (hessYY g θ y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (h.isUnit_hessYY y)
  constructor
  · intro hq
    have hmul := congrArg (hessYY g θ y)⁻¹.toEuclideanLin hq
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdet,
      Matrix.toLpLin_one, LinearMap.id_apply] at hmul
    exact hmul
  · rintro rfl
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdet,
      Matrix.toLpLin_one, LinearMap.id_apply]

/-- Existence and uniqueness of the global minimizer of `quadSubproblem f g θ y`. -/
theorem existsUnique_isMinOn_quadSubproblem (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (h : LowerSmoothStrongConvex g θ μ L) (y : EuclideanSpace ℝ (Fin d)) :
    ∃! q, IsMinOn (quadSubproblem f g θ y) Set.univ q := by
  refine ⟨(hessYY g θ y)⁻¹.toEuclideanLin (gradient f y),
    (isMinOn_quadSubproblem_iff_eq f h y _).mpr rfl, fun q hq ↦ ?_⟩
  exact (isMinOn_quadSubproblem_iff_eq f h y q).mp hq

/-- Lower residual sandwich bound:
$\mu \|q - A(y,\theta)^{-1}\nabla f(y)\| \le \|\nabla \Phi(q)\|$. -/
theorem mu_mul_norm_sub_le_norm_gradient_quadSubproblem (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (h : LowerSmoothStrongConvex g θ μ L) (y q : EuclideanSpace ℝ (Fin d)) :
    μ * ‖q - (hessYY g θ y)⁻¹.toEuclideanLin (gradient f y)‖ ≤
      ‖gradient (quadSubproblem f g θ y) q‖ := by
  rw [gradient_quadSubproblem_of_isSymm f (h.isSymm_hessYY y) q]
  exact mul_norm_sub_le_norm_of_strongConvexOn_of_isMinOn (strongConvexOn_quadSubproblem f h y)
    (hasGradientAt_quadSubproblem_of_isSymm f (h.isSymm_hessYY y))
    ((isMinOn_quadSubproblem_iff_eq f h y _).mpr rfl) q

/-- Upper residual sandwich bound:
$\|\nabla \Phi(q)\| \le L \|q - A(y,\theta)^{-1}\nabla f(y)\|$. -/
theorem norm_gradient_quadSubproblem_le_L_mul_norm_sub (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (h : LowerSmoothStrongConvex g θ μ L) (y q : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (quadSubproblem f g θ y) q‖ ≤
      L * ‖q - (hessYY g θ y)⁻¹.toEuclideanLin (gradient f y)‖ := by
  have hlip := (hasLipschitzGrad_quadSubproblem f h y).lipschitz q
    ((hessYY g θ y)⁻¹.toEuclideanLin (gradient f y))
  rwa [gradient_quadSubproblem_hessYY_inv f h y, sub_zero] at hlip

/-- Division form of the lower residual bound:
$\|q - A(y,\theta)^{-1}\nabla f(y)\| \le \|\nabla \Phi(q)\| / \mu$. -/
theorem norm_sub_le_norm_gradient_quadSubproblem_div (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (h : LowerSmoothStrongConvex g θ μ L) (y q : EuclideanSpace ℝ (Fin d)) :
    ‖q - (hessYY g θ y)⁻¹.toEuclideanLin (gradient f y)‖ ≤
      ‖gradient (quadSubproblem f g θ y) q‖ / μ :=
  (le_div_iff₀ h.mu_pos).mpr (by
    simpa [mul_comm] using mu_mul_norm_sub_le_norm_gradient_quadSubproblem f h y q)

end QuadraticSubproblem

/-! ### Gradient Descent and Heavy-Ball Iterates for `quadSubproblem` -/

section QuadIterations

variable {d n : ℕ}

/-- Single gradient-descent step $q \mapsto q - \alpha \nabla \Phi(q)$ on `quadSubproblem`. -/
def quadGdStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  q - α • gradient (quadSubproblem f g θ y) q

/-- Definitional formula for `quadGdStep`. -/
theorem quadGdStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    quadGdStep f g θ y α q = q - α • gradient (quadSubproblem f g θ y) q := rfl

/-- Gradient-descent iterate sequence $q^{(k)}$ on `quadSubproblem` initialized at $q^{(0)} = 0$.
-/
def quadGdIter (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | k + 1 => quadGdStep f g θ y α (quadGdIter f g θ y α k)

@[simp, grind =] theorem quadGdIter_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    quadGdIter f g θ y α 0 = 0 := rfl

@[simp, grind =] theorem quadGdIter_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : ℕ) :
    quadGdIter f g θ y α (k + 1) = quadGdStep f g θ y α (quadGdIter f g θ y α k) := rfl

/-- Recursive characterization of `quadGdIter`. -/
theorem quadGdIter_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : ℕ) :
    quadGdIter f g θ y α k =
      Nat.casesOn k 0 (fun m ↦ quadGdStep f g θ y α (quadGdIter f g θ y α m)) := by
  cases k <;> rfl

/-- `quadGdIter` coincides with `lowerGdIter` applied to the subproblem `quadSubproblem f g θ y`
initialized at `0`. -/
theorem quadGdIter_eq_lowerGdIter (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : ℕ) :
    quadGdIter f g θ y α k =
      lowerGdIter (fun z (_ : EuclideanSpace ℝ (Fin n)) ↦ quadSubproblem f g θ y z) θ α 0 k := by
  induction k with
  | zero => rw [quadGdIter_zero, lowerGdIter_zero]
  | succ k ih =>
    rw [quadGdIter_succ, quadGdStep_def, ih, lowerGdIter_succ, lowerGdStep_def, gradY_def]

/-- Single heavy-ball step on `(q⁽ᵏ⁾, q⁽ᵏ⁻¹⁾)` for `quadSubproblem`. -/
def quadHbStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (s.1 - α • gradient (quadSubproblem f g θ y) s.1 + β • (s.1 - s.2), s.1)

/-- Definitional formula for `quadHbStep`. -/
theorem quadHbStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    quadHbStep f g θ y α β s =
      (s.1 - α • gradient (quadSubproblem f g θ y) s.1 + β • (s.1 - s.2), s.1) := rfl

@[simp, grind =] theorem quadHbStep_fst (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (quadHbStep f g θ y α β s).1 =
      s.1 - α • gradient (quadSubproblem f g θ y) s.1 + β • (s.1 - s.2) := rfl

@[simp, grind =] theorem quadHbStep_snd (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (quadHbStep f g θ y α β s).2 = s.1 := rfl

/-- Heavy-ball state sequence `(q⁽ᵏ⁾, q⁽ᵏ⁻¹⁾)` on `quadSubproblem` initialized at `(0, 0)`. -/
def quadHbState (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (0, 0)
  | k + 1 => quadHbStep f g θ y α β (quadHbState f g θ y α β k)

@[simp, grind =] theorem quadHbState_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) :
    quadHbState f g θ y α β 0 = (0, 0) := rfl

@[simp, grind =] theorem quadHbState_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    quadHbState f g θ y α β (k + 1) =
      quadHbStep f g θ y α β (quadHbState f g θ y α β k) := rfl

/-- Recursive characterization of `quadHbState`. -/
theorem quadHbState_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    quadHbState f g θ y α β k = Nat.casesOn k (0, 0)
      (fun m ↦ quadHbStep f g θ y α β (quadHbState f g θ y α β m)) := by
  cases k <;> rfl

/-- Heavy-ball iterate sequence $q^{(k)}$ on `quadSubproblem` initialized at
$q^{(0)} = q^{(-1)} = 0$. -/
def quadHbIter (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (quadHbState f g θ y α β k).1

/-- Definitional formula for `quadHbIter`. -/
theorem quadHbIter_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    quadHbIter f g θ y α β k = (quadHbState f g θ y α β k).1 := rfl

@[simp, grind =] theorem quadHbIter_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) :
    quadHbIter f g θ y α β 0 = 0 := rfl

@[simp, grind =] theorem quadHbIter_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    quadHbIter f g θ y α β (k + 1) =
      quadHbIter f g θ y α β k -
        α • gradient (quadSubproblem f g θ y) (quadHbIter f g θ y α β k) +
        β • (quadHbIter f g θ y α β k - (quadHbState f g θ y α β k).2) := rfl

/-- With momentum `β = 0`, `quadHbIter` reduces to `quadGdIter`. -/
@[simp, grind =] theorem quadHbIter_zero_momentum (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : ℕ) :
    quadHbIter f g θ y α 0 k = quadGdIter f g θ y α k := by
  induction k with
  | zero => simp
  | succ k ih => simp [quadHbIter_succ, quadGdStep_def, ih]

/-- `quadHbIter` coincides with `lowerHbIter` applied to the subproblem `quadSubproblem f g θ y`
initialized at `0, 0`. -/
theorem quadHbIter_eq_lowerHbIter (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    quadHbIter f g θ y α β k = lowerHbIter
      (fun z (_ : EuclideanSpace ℝ (Fin n)) ↦ quadSubproblem f g θ y z) θ α β 0 0 k := by
  have hst : ∀ m, quadHbState f g θ y α β m = lowerHbState
      (fun z (_ : EuclideanSpace ℝ (Fin n)) ↦ quadSubproblem f g θ y z) θ α β 0 0 m := by
    intro m
    induction m with
    | zero => rw [quadHbState_zero, lowerHbState_zero]
    | succ m ih =>
      rw [quadHbState_succ, lowerHbState_succ, ih, quadHbStep_def, lowerHbStep_def, gradY_def]
  rw [quadHbIter_def, lowerHbIter_def, hst k]

end QuadIterations

/-! ### Equivalence of Inexact AD and IFT with Quadratic Subproblem Solvers -/

section UnifiedEquivalence

variable {d n : ℕ}

private lemma gd_pair_invariant_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (α : ℝ) (K : ℕ) :
    quadGdIter f g θ y α K = α • ∑ k ∈ Finset.range K, (iadGdState f g θ y α k).2 ∧
      (iadGdState f g θ y α K).2 =
        -gradient (quadSubproblem f g θ y) (quadGdIter f g θ y α K) := by
  induction K with
  | zero =>
    simp [gradient_quadSubproblem_zero_of_isSymm f hSymm]
  | succ K ih =>
    rcases ih with ⟨ih_q, ih_grad⟩
    have hq_succ : quadGdIter f g θ y α (K + 1) =
        α • ∑ k ∈ Finset.range (K + 1), (iadGdState f g θ y α k).2 := by
      rw [quadGdIter_succ, quadGdStep_def, sub_eq_add_neg, ← smul_neg, ← ih_grad, ih_q,
        Finset.sum_range_succ, smul_add]
    refine ⟨hq_succ, ?_⟩
    rw [iadGdState_succ, iadGdStep_snd, ih_grad,
      gradient_quadSubproblem_of_isSymm f hSymm (quadGdIter f g θ y α (K + 1)),
      quadGdIter_succ, quadGdStep_def,
      gradient_quadSubproblem_of_isSymm f hSymm (quadGdIter f g θ y α K)]
    simp only [map_sub, map_smul, map_neg, smul_sub, smul_neg]
    abel

/-- Relation between gradient descent on `quadSubproblem` and the adjoint iterates of IAD+GD:
$q^{(K)} = \alpha \sum_{k=0}^{K-1} \tilde{x}^{(k)}$ whenever `hessYY g θ y` is symmetric. -/
theorem quadGdIter_eq_smul_sum_iadGdState_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (α : ℝ) (K : ℕ) :
    quadGdIter f g θ y α K = α • ∑ k ∈ Finset.range K, (iadGdState f g θ y α k).2 :=
  (gd_pair_invariant_of_isSymm f hSymm α K).1

/-- The IAD+GD adjoint state satisfies
$\tilde{x}^{(K)} = -\nabla \Phi(q^{(K)})$ whenever `hessYY g θ y` is symmetric. -/
theorem iadGdState_snd_eq_neg_gradient_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (α : ℝ) (K : ℕ) :
    (iadGdState f g θ y α K).2 =
      -gradient (quadSubproblem f g θ y) (quadGdIter f g θ y α K) :=
  (gd_pair_invariant_of_isSymm f hSymm α K).2

/-- Closed-form sum representation of `iadGdEstimate`:
$h^{(K)} = -B(y, \theta)^T \bigl(\alpha \sum_{k=0}^{K-1} \tilde{x}^{(k)}\bigr)$. -/
theorem iadGdEstimate_eq_neg_smul_sum (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (K : ℕ) :
    iadGdEstimate f g θ y α K =
      -((jacYTheta g θ y)ᵀ.toEuclideanLin
        (α • ∑ k ∈ Finset.range K, (iadGdState f g θ y α k).2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [iadGdEstimate_succ, ih, Finset.sum_range_succ, smul_add, map_add, map_smul, map_smul,
      neg_add]
    abel

/-- Equivalence between IAD+GD and IFT+GD: whenever `hessYY g θ y` is symmetric,
`iadGdEstimate f g θ y α K = iftEstimate g θ y (quadGdIter f g θ y α K)` for every `d, n, K`
and step size `α`. -/
theorem iadGdEstimate_eq_iftEstimate_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (α : ℝ) (K : ℕ) :
    iadGdEstimate f g θ y α K = iftEstimate g θ y (quadGdIter f g θ y α K) := by
  rw [iadGdEstimate_eq_neg_smul_sum, ← quadGdIter_eq_smul_sum_iadGdState_of_isSymm f hSymm α K,
    iftEstimate_def]

/-- Equivalence theorem for IAD+GD evaluated at the `K`-step lower-level gradient-descent
iterate $x^{(K)} = \mathrm{lowerGdIter}\ g\ \theta\ \alpha\ y_0\ K$ under
`LowerSmoothStrongConvex g θ μ L`. -/
theorem iadGdEstimate_eq_iftEstimate_lowerGdIter (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (h : LowerSmoothStrongConvex g θ μ L) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    iadGdEstimate f g θ (lowerGdIter g θ α y₀ K) α K =
      iftEstimate g θ (lowerGdIter g θ α y₀ K)
        (quadGdIter f g θ (lowerGdIter g θ α y₀ K) α K) :=
  iadGdEstimate_eq_iftEstimate_of_isSymm f (h.isSymm_hessYY _) α K

private lemma iadHbState_snd_fst_eq (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    (iadHbState f g θ y α β k).2.1 = gradient f y -
      α • (hessYY g θ y).toEuclideanLin
        (∑ j ∈ Finset.range k, (iadHbState f g θ y α β j).2.1) +
      β • (iadHbState f g θ y α β k).2.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (iadHbState f g θ y α β (k + 1)).2.1
        = (iadHbState f g θ y α β k).2.1 -
            α • (hessYY g θ y).toEuclideanLin (iadHbState f g θ y α β k).2.1 +
            β • ((iadHbState f g θ y α β k).2.1 - (iadHbState f g θ y α β k).2.2) := by
              rw [iadHbState_succ, iadHbStep_snd_fst]
      _ = ((gradient f y - α • (hessYY g θ y).toEuclideanLin
              (∑ j ∈ Finset.range k, (iadHbState f g θ y α β j).2.1) +
              β • (iadHbState f g θ y α β k).2.2) -
            α • (hessYY g θ y).toEuclideanLin (iadHbState f g θ y α β k).2.1) +
            (β • (iadHbState f g θ y α β k).2.1 - β • (iadHbState f g θ y α β k).2.2) := by
              nth_rw 1 [ih]
              rw [smul_sub]
      _ = gradient f y - α • (hessYY g θ y).toEuclideanLin
            (∑ j ∈ Finset.range (k + 1), (iadHbState f g θ y α β j).2.1) +
            β • (iadHbState f g θ y α β (k + 1)).2.2 := by
              rw [Finset.sum_range_succ, map_add, smul_add, iadHbState_succ, iadHbStep_snd_snd]
              abel

private lemma hb_pair_invariant_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (α β : ℝ) (K : ℕ) :
    quadHbIter f g θ y α β K =
      α • ∑ k ∈ Finset.range K, (iadHbState f g θ y α β k).2.1 ∧
    quadHbIter f g θ y α β K - (quadHbState f g θ y α β K).2 =
      α • (iadHbState f g θ y α β K).2.2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rcases ih with ⟨ih_q, ih_diff⟩
    have hstep : quadHbIter f g θ y α β (K + 1) - quadHbIter f g θ y α β K =
        α • (iadHbState f g θ y α β K).2.1 := by
      calc quadHbIter f g θ y α β (K + 1) - quadHbIter f g θ y α β K
          = -(α • gradient (quadSubproblem f g θ y) (quadHbIter f g θ y α β K)) +
              β • (quadHbIter f g θ y α β K - (quadHbState f g θ y α β K).2) := by
                rw [quadHbIter_succ]; abel
        _ = α • (gradient f y - (hessYY g θ y).toEuclideanLin (quadHbIter f g θ y α β K)) +
              β • (α • (iadHbState f g θ y α β K).2.2) := by
                rw [gradient_quadSubproblem_of_isSymm f hSymm, ih_diff, ← smul_neg, neg_sub]
        _ = α • (gradient f y - α • (hessYY g θ y).toEuclideanLin
                (∑ j ∈ Finset.range K, (iadHbState f g θ y α β j).2.1) +
                β • (iadHbState f g θ y α β K).2.2) := by
                rw [ih_q, map_smul, smul_comm β α, smul_add, smul_sub]
        _ = α • (iadHbState f g θ y α β K).2.1 := by
                rw [← iadHbState_snd_fst_eq]
    have hq_succ : quadHbIter f g θ y α β (K + 1) =
        α • ∑ k ∈ Finset.range (K + 1), (iadHbState f g θ y α β k).2.1 := by
      calc quadHbIter f g θ y α β (K + 1)
          = quadHbIter f g θ y α β K +
              (quadHbIter f g θ y α β (K + 1) - quadHbIter f g θ y α β K) := by abel
        _ = α • ∑ k ∈ Finset.range K, (iadHbState f g θ y α β k).2.1 +
              α • (iadHbState f g θ y α β K).2.1 := by rw [hstep, ih_q]
        _ = α • ∑ k ∈ Finset.range (K + 1), (iadHbState f g θ y α β k).2.1 := by
              rw [Finset.sum_range_succ, smul_add]
    refine ⟨hq_succ, ?_⟩
    rw [quadHbState_succ, quadHbStep_snd, ← quadHbIter_def, hstep,
      iadHbState_succ, iadHbStep_snd_snd]

/-- Relation between heavy-ball iterates on `quadSubproblem` and the adjoint iterates of IAD+HB:
$q^{(K)} = \alpha \sum_{k=0}^{K-1} \tilde{x}^{(k)}$ whenever `hessYY g θ y` is symmetric. -/
theorem quadHbIter_eq_smul_sum_iadHbState_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (α β : ℝ) (K : ℕ) :
    quadHbIter f g θ y α β K = α • ∑ k ∈ Finset.range K, (iadHbState f g θ y α β k).2.1 :=
  (hb_pair_invariant_of_isSymm f hSymm α β K).1

/-- Closed-form sum representation of `iadHbEstimate`:
$h^{(K)} = -B(y, \theta)^T \bigl(\alpha \sum_{k=0}^{K-1} \tilde{x}^{(k)}\bigr)$. -/
theorem iadHbEstimate_eq_neg_smul_sum (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (K : ℕ) :
    iadHbEstimate f g θ y α β K =
      -((jacYTheta g θ y)ᵀ.toEuclideanLin
        (α • ∑ k ∈ Finset.range K, (iadHbState f g θ y α β k).2.1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [iadHbEstimate_succ, ih, Finset.sum_range_succ, smul_add, map_add, map_smul, map_smul,
      neg_add]
    abel

/-- Equivalence between IAD+HB and IFT+HB: whenever `hessYY g θ y` is symmetric,
`iadHbEstimate f g θ y α β K = iftEstimate g θ y (quadHbIter f g θ y α β K)` for every `d, n, K`
and parameters `α, β`. -/
theorem iadHbEstimate_eq_iftEstimate_of_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin d)}
    (hSymm : (hessYY g θ y).IsSymm) (α β : ℝ) (K : ℕ) :
    iadHbEstimate f g θ y α β K = iftEstimate g θ y (quadHbIter f g θ y α β K) := by
  rw [iadHbEstimate_eq_neg_smul_sum,
    ← quadHbIter_eq_smul_sum_iadHbState_of_isSymm f hSymm α β K, iftEstimate_def]

/-- Equivalence theorem for IAD+HB evaluated at the `K`-step lower-level heavy-ball iterate
$x^{(K)} = \mathrm{lowerHbIter}\ g\ \theta\ \alpha\ \beta\ y_0\ y_{-1}\ K$ under
`LowerSmoothStrongConvex g θ μ L`. -/
theorem iadHbEstimate_eq_iftEstimate_lowerHbIter (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (h : LowerSmoothStrongConvex g θ μ L) (α β : ℝ)
    (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    iadHbEstimate f g θ (lowerHbIter g θ α β y₀ yNeg1 K) α β K =
      iftEstimate g θ (lowerHbIter g θ α β y₀ yNeg1 K)
        (quadHbIter f g θ (lowerHbIter g θ α β y₀ yNeg1 K) α β K) :=
  iadHbEstimate_eq_iftEstimate_of_isSymm f (h.isSymm_hessYY _) α β K

end UnifiedEquivalence

/-! ### Non-Vacuity Witness on `Fin 2` -/

section Witness

private lemma witness_matrix_toEuclideanLin (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A = Matrix.of fun i j ↦ if i = j then 2 else 1) (v : EuclideanSpace ℝ (Fin 2)) :
    (A.toEuclideanLin v) 0 = 2 * v 0 + v 1 ∧ (A.toEuclideanLin v) 1 = v 0 + 2 * v 1 := by
  subst hA
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Concrete non-diagonal anisotropic witness on `EuclideanSpace ℝ (Fin 2)`:
with symmetric matrix $A$ having diagonal entries $2$ and off-diagonal entries $1$
(eigenvalues $1$ and $3$),
$g(y, \theta) = \frac{1}{2} \langle y, A y \rangle - \langle \theta, y \rangle$,
$f(y) = \frac{1}{2} \|y\|^2$, $\theta = e_0$, $\alpha = 1 / 2$, $\beta = 1 / 4$, and $K = 2$,
`LowerSmoothStrongConvex g θ 1 3` holds, `hessYY g θ xGd` is non-diagonal, and both
`iadGdEstimate = iftEstimate` and `iadHbEstimate = iftEstimate` hold at nonzero, distinct values.
-/
theorem unified_algorithm_anisotropic_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y t ↦ 1 / 2 * ⟪y, A.toEuclideanLin y⟫_ℝ - ⟪t, y⟫_ℝ
    let θ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let xGd := lowerGdIter g θ (1 / 2) 0 2
    let xHb := lowerHbIter g θ (1 / 2) (1 / 4) 0 0 2
    LowerSmoothStrongConvex g θ 1 3 ∧
      hessYY g θ xGd 0 1 = 1 ∧
      StrongConvexOn Set.univ 1 (quadSubproblem f g θ xGd) ∧
      TauCeti.HasLipschitzGrad 3 (quadSubproblem f g θ xGd)
        (gradient (quadSubproblem f g θ xGd)) ∧
      iadGdEstimate f g θ xGd (1 / 2) 2 =
        iftEstimate g θ xGd (quadGdIter f g θ xGd (1 / 2) 2) ∧
      iadGdEstimate f g θ xGd (1 / 2) 2 ≠ 0 ∧
      iadHbEstimate f g θ xHb (1 / 2) (1 / 4) 2 =
        iftEstimate g θ xHb (quadHbIter f g θ xHb (1 / 2) (1 / 4) 2) ∧
      iadHbEstimate f g θ xHb (1 / 2) (1 / 4) 2 ≠ 0 ∧
      iadHbEstimate f g θ xHb (1 / 2) (1 / 4) 2 ≠
        iadGdEstimate f g θ xGd (1 / 2) 2 := by
  intro A f g θ xGd xHb
  have hSymmA : A.IsSymm := by
    ext i j
    simp [A, eq_comm]
  have hHermA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymmA
  have hgradY : ∀ t y : EuclideanSpace ℝ (Fin 2), gradY g t y = A.toEuclideanLin y - t :=
    fun t y ↦ by
      rw [gradY_def]
      exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_quadForm hSymmA t y)).gradient
  have hhess : ∀ t y : EuclideanSpace ℝ (Fin 2), hessYY g t y = A := fun t y ↦ by
    have hd : HasFDerivAt (gradY g t)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A) y := by
      rw [show gradY g t = fun z ↦
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A z - t from
        funext fun z ↦ by rw [hgradY t z, Matrix.toEuclideanCLM_apply]]
      exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A).hasFDerivAt.sub_const t
    rw [hessYY_def, hd.fderiv, StarAlgEquiv.symm_apply_apply]
  have hlinA : ∀ v : EuclideanSpace ℝ (Fin 2),
      (A.toEuclideanLin v) 0 = 2 * v 0 + v 1 ∧ (A.toEuclideanLin v) 1 = v 0 + 2 * v 1 :=
    witness_matrix_toEuclideanLin A rfl
  have hloewner : ∀ y, (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ hessYY g θ y ∧
      hessYY g θ y ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun y ↦ by
    rw [hhess θ y]
    have hHerm3 : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
        Matrix.transpose_one]
    refine ⟨?_, ?_⟩
    · rw [one_smul, Matrix.le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hHermA.sub Matrix.isHermitian_one)
        fun v ↦ ?_
      have hv0 := (hlinA (WithLp.toLp 2 v)).1
      have hv1 := (hlinA (WithLp.toLp 2 v)).2
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, star_trivial,
        dotProduct, Fin.sum_univ_two]
      rw [show (A *ᵥ v) 0 = (A.toEuclideanLin (WithLp.toLp 2 v)) 0 from rfl,
        show (A *ᵥ v) 1 = (A.toEuclideanLin (WithLp.toLp 2 v)) 1 from rfl, hv0, hv1]
      nlinarith [sq_nonneg (v 0 + v 1)]
    · rw [Matrix.le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hHerm3.sub hHermA) fun v ↦ ?_
      have hv0 := (hlinA (WithLp.toLp 2 v)).1
      have hv1 := (hlinA (WithLp.toLp 2 v)).2
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, star_trivial, dotProduct, Fin.sum_univ_two]
      rw [show (A *ᵥ v) 0 = (A.toEuclideanLin (WithLp.toLp 2 v)) 0 from rfl,
        show (A *ᵥ v) 1 = (A.toEuclideanLin (WithLp.toLp 2 v)) 1 from rfl, hv0, hv1]
      nlinarith [sq_nonneg (v 0 - v 1)]
  have hcont : ContDiff ℝ 2 (fun y ↦ g y θ) := by
    have heq : (fun y ↦ g y θ) = fun y ↦
        1 / 2 * ⟪y, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A y⟫_ℝ - innerSL ℝ θ y := by
      ext y
      simp [g, Matrix.toEuclideanCLM_apply, innerSL_apply_apply]
    rw [heq]
    exact (contDiff_const.mul (contDiff_id.inner ℝ
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A).contDiff)).sub (innerSL ℝ θ).contDiff
  have hL : LowerSmoothStrongConvex g θ 1 3 :=
    lowerSmoothStrongConvex_iff.mpr ⟨zero_lt_one, by norm_num, hcont, hloewner⟩
  have hhess01 : hessYY g θ xGd 0 1 = 1 := by
    rw [hhess θ xGd]
    simp [A]
  have hsc := strongConvexOn_quadSubproblem f hL xGd
  have hlg := hasLipschitzGrad_quadSubproblem f hL xGd
  have hgd_eq := iadGdEstimate_eq_iftEstimate_lowerGdIter f hL (1 / 2) 0 2
  have hhb_eq := iadHbEstimate_eq_iftEstimate_lowerHbIter f hL (1 / 2) (1 / 4) 0 0 2
  have hgradf : ∀ y : EuclideanSpace ℝ (Fin 2), gradient f y = y := fun y ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      ((TauCeti.hasLipschitzGrad_half_norm_sq : TauCeti.HasLipschitzGrad 1 f id).2.1 y)).gradient
  have hjac : ∀ y : EuclideanSpace ℝ (Fin 2), jacYTheta g θ y = -1 := fun y ↦ by
    have hd : HasFDerivAt (fun s ↦ gradY g s y) (-ContinuousLinearMap.id ℝ _) θ := by
      rw [show (fun s ↦ gradY g s y) = fun s ↦ A.toEuclideanLin y - s from
        funext fun s ↦ hgradY s y]
      refine ((hasFDerivAt_const (A.toEuclideanLin y) θ).sub
        (hasFDerivAt_id (𝕜 := ℝ) θ)).congr_fderiv ?_
      ext v
      simp
    ext j k
    rw [jacYTheta_apply, hd.fderiv, neg_apply, ContinuousLinearMap.id_apply,
      PiLp.neg_apply, Matrix.neg_apply, Matrix.one_apply]
    by_cases hjk : j = k
    · subst hjk; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hjk]
  have hxGd_eval : xGd 0 = 1 / 2 ∧ xGd 1 = -(1 / 4) := by
    have hθ0 : θ 0 = 1 := by simp [θ, EuclideanSpace.single]
    have hθ1 : θ 1 = 0 := by simp [θ, EuclideanSpace.single]
    have h1 : lowerGdIter g θ (1 / 2) 0 1 0 = 1 / 2 ∧
        lowerGdIter g θ (1 / 2) 0 1 1 = 0 := by
      rw [lowerGdIter_succ, lowerGdIter_zero, lowerGdStep_def, hgradY]
      simp [hθ0, hθ1]
    rw [show xGd = lowerGdIter g θ (1 / 2) 0 2 from rfl, lowerGdIter_succ, lowerGdStep_def,
      hgradY]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hlinA, h1.1, h1.2, hθ0, hθ1]
    constructor <;> norm_num
  have hgd_eval : iadGdEstimate f g θ xGd (1 / 2) 2 0 = 5 / 16 ∧
      iadGdEstimate f g θ xGd (1 / 2) 2 1 = -(1 / 4) := by
    have hjacT : ∀ w : EuclideanSpace ℝ (Fin 2),
        (jacYTheta g θ xGd)ᵀ.toEuclideanLin w = -w := fun w ↦ by
      rw [hjac xGd, Matrix.transpose_neg, Matrix.transpose_one, map_neg,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.neg_apply, LinearMap.id_apply]
    have hx0_eval : (iadGdState f g θ xGd (1 / 2) 0).2 0 = 1 / 2 ∧
        (iadGdState f g θ xGd (1 / 2) 0).2 1 = -(1 / 4) := by
      rw [iadGdState_zero, hgradf]
      exact hxGd_eval
    have hx1_eval : (iadGdState f g θ xGd (1 / 2) 1).2 0 = 1 / 8 ∧
        (iadGdState f g θ xGd (1 / 2) 1).2 1 = -(1 / 4) := by
      rw [iadGdState_succ, iadGdStep_snd, hhess]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hlinA, hx0_eval.1, hx0_eval.2]
      constructor <;> norm_num
    rw [iadGdEstimate_succ, iadGdEstimate_succ, iadGdEstimate_zero, zero_sub, hjacT, hjacT]
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      hx0_eval.1, hx0_eval.2, hx1_eval.1, hx1_eval.2]
    constructor <;> norm_num
  have hgd_ne : iadGdEstimate f g θ xGd (1 / 2) 2 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hgd_eval.1, PiLp.zero_apply] at h00
    norm_num at h00
  have hxHb_eval : xHb 0 = 5 / 8 ∧ xHb 1 = -(1 / 4) := by
    have hθ0 : θ 0 = 1 := by simp [θ, EuclideanSpace.single]
    have hθ1 : θ 1 = 0 := by simp [θ, EuclideanSpace.single]
    have hs1 : (lowerHbState g θ (1 / 2) (1 / 4) 0 0 1).1 0 = 1 / 2 ∧
        (lowerHbState g θ (1 / 2) (1 / 4) 0 0 1).1 1 = 0 ∧
        (lowerHbState g θ (1 / 2) (1 / 4) 0 0 1).2 0 = 0 ∧
        (lowerHbState g θ (1 / 2) (1 / 4) 0 0 1).2 1 = 0 := by
      rw [lowerHbState_succ, lowerHbState_zero, lowerHbStep_def, hgradY]
      simp [hθ0, hθ1]
    rw [show xHb = lowerHbIter g θ (1 / 2) (1 / 4) 0 0 2 from rfl, lowerHbIter_succ,
      lowerHbIter_def, hgradY]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hlinA,
      hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2, hθ0, hθ1]
    constructor <;> norm_num
  have hhb_eval : iadHbEstimate f g θ xHb (1 / 2) (1 / 4) 2 0 = 29 / 64 ∧
      iadHbEstimate f g θ xHb (1 / 2) (1 / 4) 2 1 = -(5 / 16) := by
    have hjacT : ∀ w : EuclideanSpace ℝ (Fin 2),
        (jacYTheta g θ xHb)ᵀ.toEuclideanLin w = -w := fun w ↦ by
      rw [hjac xHb, Matrix.transpose_neg, Matrix.transpose_one, map_neg,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.neg_apply, LinearMap.id_apply]
    have hs0_eval : (iadHbState f g θ xHb (1 / 2) (1 / 4) 0).2.1 0 = 5 / 8 ∧
        (iadHbState f g θ xHb (1 / 2) (1 / 4) 0).2.1 1 = -(1 / 4) := by
      rw [iadHbState_zero, hgradf]
      exact hxHb_eval
    have hs1_eval : (iadHbState f g θ xHb (1 / 2) (1 / 4) 1).2.1 0 = 9 / 32 ∧
        (iadHbState f g θ xHb (1 / 2) (1 / 4) 1).2.1 1 = -(3 / 8) := by
      rw [iadHbState_succ, iadHbStep_snd_fst, iadHbState_zero, hhess, hgradf]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, hlinA, hxHb_eval.1, hxHb_eval.2]
      constructor <;> norm_num
    rw [iadHbEstimate_succ, iadHbEstimate_succ, iadHbEstimate_zero, zero_sub, hjacT, hjacT]
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      hs0_eval.1, hs0_eval.2, hs1_eval.1, hs1_eval.2]
    constructor <;> norm_num
  have hhb_ne : iadHbEstimate f g θ xHb (1 / 2) (1 / 4) 2 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hhb_eval.1, PiLp.zero_apply] at h00
    norm_num at h00
  have hhb_ne_gd :
      iadHbEstimate f g θ xHb (1 / 2) (1 / 4) 2 ≠ iadGdEstimate f g θ xGd (1 / 2) 2 := by
    intro heq
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [hhb_eval.1, hgd_eval.1] at h00
    norm_num at h00
  exact ⟨hL, hhess01, hsc, hlg, hgd_eq, hgd_ne, hhb_eq, hhb_ne, hhb_ne_gd⟩

end Witness

end Papers.arxiv_2301_04764

end
