/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alyaseen, Nikolay Atanasov, Jorge
   Cortes, "Continuity and Boundedness of Minimum-Norm CBF-Safe Controllers", arXiv:2306.07398v1,
   https://arxiv.org/abs/2306.07398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2306_07398.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# First-Order Linearization Vectors, Test Matrix, and Derivative Bridges

First-order linearization vectors, test matrix, and exact Hessian-symmetry Fréchet and gradient
derivative bridges for Section 5 of `arXiv:2306.07398v1`.

## Main declarations

* `Papers.arxiv_2306_07398.cbfBetaDrift`, `Papers.arxiv_2306_07398.cbfBetaInput`,
  `Papers.arxiv_2306_07398.cbfBetaGMap`, `Papers.arxiv_2306_07398.cbfBetaGCLM`,
  `Papers.arxiv_2306_07398.cbfTestMatrix`, `Papers.arxiv_2306_07398.cbfLinearTest`,
  `Papers.arxiv_2306_07398.cbfTestMatrix_mulVec_iff`: first-order linearization vectors
  $\beta_f(x)$ and $\beta_{g_i}(x)$, directional map $v \mapsto (v^T \beta_G(x))^T$, test matrix
  $A(x) \in \mathbb{R}^{(m + 2) \times n}$, and linear test $A(x) v = [c_1, c_2, \mathbf{0}]^T$.
* `Papers.arxiv_2306_07398.differentiableAt_gradient_of_contDiffOn`,
  `Papers.arxiv_2306_07398.cbfDiscontSet_boundary_values`,
  `Papers.arxiv_2306_07398.hasFDerivAt_cbfDriftMargin`,
  `Papers.arxiv_2306_07398.hasGradientAt_cbfDriftMargin`,
  `Papers.arxiv_2306_07398.hasGradientAt_gradG_coord`,
  `Papers.arxiv_2306_07398.hasFDerivAt_gradG`,
  `Papers.arxiv_2306_07398.continuousAt_cbfBetaDrift_of_contDiffAt`,
  `Papers.arxiv_2306_07398.continuousAt_cbfBetaGMap_of_contDiffAt`: boundary vanishing identities,
  exact Fréchet/gradient derivatives via Hessian symmetry for $C^2$ barrier functions, and local
  continuity of the linearization maps under $C^1$ system data.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.07398v1`, Section 5):
* `\label{eq:mimoLinearTest}` and geometric surface interpretation (`main.tex:1197-1230,
  1501-1518`):
  `Papers.arxiv_2306_07398.cbfBetaDrift`, `Papers.arxiv_2306_07398.cbfBetaInput`,
  `Papers.arxiv_2306_07398.cbfBetaGMap`, `Papers.arxiv_2306_07398.cbfBetaGCLM`,
  `Papers.arxiv_2306_07398.cbfTestMatrix`, `Papers.arxiv_2306_07398.cbfLinearTest`,
  `Papers.arxiv_2306_07398.cbfTestMatrix_mulVec_iff`,
  `Papers.arxiv_2306_07398.hasFDerivAt_cbfDriftMargin`,
  `Papers.arxiv_2306_07398.hasGradientAt_cbfDriftMargin`,
  `Papers.arxiv_2306_07398.hasGradientAt_gradG_coord`,
  `Papers.arxiv_2306_07398.hasFDerivAt_gradG`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07398

open Bornology Filter InnerProductSpace Metric Set
open scoped InnerProductSpace NNReal Topology

/-! ### 1. First-order linearization vectors and linear test matrix -/

section LinearTestDefs

variable {n m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)

/-- First-order drift-margin linearization vector
$\beta_f(x) = H_h(x) f(x) + (J_f^T(x) + \alpha'(h(x)) I_n) \nabla h(x)^T \in \mathbb{R}^n$. -/
def cbfBetaDrift (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (gradient h) x (f x) + (fderiv ℝ f x).adjoint (gradient h x) +
    deriv α (h x) • gradient h x

/-- First-order input-gain linearization vector
$\beta_{g_i}(x) = H_h(x) g_i(x) + J_{g_i}^T(x) \nabla h(x)^T \in \mathbb{R}^n$. -/
def cbfBetaInput (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (gradient h) x (g i x) + (fderiv ℝ (g i) x).adjoint (gradient h x)

/-- Transposed directional action $(v^T \beta_G(x))^T \in \mathbb{R}^m$ whose `i`-th coordinate is
`⟪cbfBetaInput g h i x, v⟫_ℝ`. -/
def cbfBetaGMap (x v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ ⟪cbfBetaInput g h i x, v⟫_ℝ

/-- The `(m + 2) × n` linear-test matrix
$A(x) = [\nabla h(x)^T, \beta_f(x), \beta_G(x)]^T$. -/
def cbfTestMatrix (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin (m + 2)) (Fin n) ℝ :=
  Matrix.of fun r j ↦
    Fin.cases (gradient h x j)
      (Fin.cases (cbfBetaDrift f h α x j) fun i ↦ cbfBetaInput g h i x j) r

/-- The first-order linear test system $A(x) v = [c_1, c_2, \mathbf{0}]^T$:
`⟪gradient h x, v⟫_ℝ = c₁`, `⟪cbfBetaDrift f h α x, v⟫_ℝ = c₂`, and `cbfBetaGMap g h x v = 0`. -/
def cbfLinearTest (x v : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) : Prop :=
  ⟪gradient h x, v⟫_ℝ = c₁ ∧ ⟪cbfBetaDrift f h α x, v⟫_ℝ = c₂ ∧ cbfBetaGMap g h x v = 0

/-- Continuous linear map packaging `cbfBetaGMap g h x : EuclideanSpace ℝ (Fin n) →L[ℝ]
EuclideanSpace ℝ (Fin m)`. -/
def cbfBetaGCLM (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin m ↦ innerSL ℝ (cbfBetaInput g h i x))

/-- Definitional unfolding of `cbfBetaDrift`. -/
theorem cbfBetaDrift_def (x : EuclideanSpace ℝ (Fin n)) :
    cbfBetaDrift f h α x =
      fderiv ℝ (gradient h) x (f x) + (fderiv ℝ f x).adjoint (gradient h x) +
        deriv α (h x) • gradient h x := by
  rfl

/-- Evaluation formula for `cbfBetaDrift`. -/
@[simp, grind =]
theorem cbfBetaDrift_apply (x : EuclideanSpace ℝ (Fin n)) :
    cbfBetaDrift f h α x =
      fderiv ℝ (gradient h) x (f x) + (fderiv ℝ f x).adjoint (gradient h x) +
        deriv α (h x) • gradient h x := by
  rfl

/-- Definitional unfolding of `cbfBetaInput`. -/
theorem cbfBetaInput_def (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    cbfBetaInput g h i x =
      fderiv ℝ (gradient h) x (g i x) + (fderiv ℝ (g i) x).adjoint (gradient h x) := by
  rfl

/-- Evaluation formula for `cbfBetaInput`. -/
@[simp, grind =]
theorem cbfBetaInput_apply (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    cbfBetaInput g h i x =
      fderiv ℝ (gradient h) x (g i x) + (fderiv ℝ (g i) x).adjoint (gradient h x) := by
  rfl

/-- Definitional unfolding of `cbfBetaGMap`. -/
theorem cbfBetaGMap_def (x v : EuclideanSpace ℝ (Fin n)) :
    cbfBetaGMap g h x v = WithLp.toLp 2 fun i ↦ ⟪cbfBetaInput g h i x, v⟫_ℝ := by
  rfl

/-- Coordinate evaluation of `cbfBetaGMap`. -/
@[simp, grind =]
theorem cbfBetaGMap_apply (x v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    cbfBetaGMap g h x v i = ⟪cbfBetaInput g h i x, v⟫_ℝ := by
  rfl

/-- Coordinatewise characterization of `cbfBetaGMap g h x v = 0`. -/
@[simp, grind =]
theorem cbfBetaGMap_eq_zero_iff {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x v : EuclideanSpace ℝ (Fin n)} :
    cbfBetaGMap g h x v = 0 ↔ ∀ i : Fin m, ⟪cbfBetaInput g h i x, v⟫_ℝ = 0 := by
  rw [PiLp.ext_iff]
  simp only [cbfBetaGMap_apply, PiLp.zero_apply]

/-- Definitional unfolding of `cbfTestMatrix`. -/
theorem cbfTestMatrix_def (x : EuclideanSpace ℝ (Fin n)) :
    cbfTestMatrix f g h α x =
      Matrix.of fun r j ↦
        Fin.cases (gradient h x j)
          (Fin.cases (cbfBetaDrift f h α x j) fun i ↦ cbfBetaInput g h i x j) r := by
  rfl

/-- Zeroth row of `cbfTestMatrix` equals `gradient h x`. -/
@[simp, grind =]
theorem cbfTestMatrix_zero (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    cbfTestMatrix f g h α x 0 j = gradient h x j := by
  rfl

/-- First row of `cbfTestMatrix` equals `cbfBetaDrift f h α x`. -/
@[simp, grind =]
theorem cbfTestMatrix_one (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    cbfTestMatrix f g h α x 1 j = cbfBetaDrift f h α x j := by
  have h1 : (1 : Fin (m + 2)) = Fin.succ (0 : Fin (m + 1)) := by
    ext
    simp [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
  rw [h1, cbfTestMatrix_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]

/-- Row `i.succ.succ` of `cbfTestMatrix` equals `cbfBetaInput g h i x`. -/
@[simp, grind =]
theorem cbfTestMatrix_succ_succ (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    cbfTestMatrix f g h α x i.succ.succ j = cbfBetaInput g h i x j := by
  rfl

/-- Definitional unfolding of `cbfLinearTest`. -/
theorem cbfLinearTest_def (x v : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) :
    cbfLinearTest f g h α x v c₁ c₂ =
      (⟪gradient h x, v⟫_ℝ = c₁ ∧ ⟪cbfBetaDrift f h α x, v⟫_ℝ = c₂ ∧
        cbfBetaGMap g h x v = 0) := by
  rfl

/-- Equivalence characterization of `cbfLinearTest`. -/
@[simp, grind =]
theorem cbfLinearTest_iff (x v : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) :
    cbfLinearTest f g h α x v c₁ c₂ ↔
      ⟪gradient h x, v⟫_ℝ = c₁ ∧ ⟪cbfBetaDrift f h α x, v⟫_ℝ = c₂ ∧
        cbfBetaGMap g h x v = 0 := by
  rfl

/-- Definitional unfolding of `cbfBetaGCLM`. -/
theorem cbfBetaGCLM_def (x : EuclideanSpace ℝ (Fin n)) :
    cbfBetaGCLM g h x =
      (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin m ↦ innerSL ℝ (cbfBetaInput g h i x)) := by
  rfl

/-- Applying `cbfBetaGCLM g h x` to `v` agrees with `cbfBetaGMap g h x v`. -/
@[simp, grind =]
theorem cbfBetaGCLM_apply (x v : EuclideanSpace ℝ (Fin n)) :
    cbfBetaGCLM g h x v = cbfBetaGMap g h x v := by
  ext i
  rfl

private lemma dotProduct_ofLp_eq_inner (u v : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℝ := by
  rw [dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Matrix-vector equivalence for the first-order linear test: multiplying `cbfTestMatrix f g h α x`
by `v.ofLp` produces the vector `[c₁, c₂, 0, ..., 0]` if and only if
`cbfLinearTest f g h α x v c₁ c₂` holds. -/
theorem cbfTestMatrix_mulVec_iff (x v : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) :
    Matrix.mulVec (cbfTestMatrix f g h α x) v.ofLp =
        Fin.cases c₁ (Fin.cases c₂ fun _ : Fin m ↦ (0 : ℝ)) ↔
      cbfLinearTest f g h α x v c₁ c₂ := by
  rw [funext_iff, cbfLinearTest_iff, cbfBetaGMap_eq_zero_iff]
  constructor
  · intro hmul
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · have h0 := hmul 0
      rw [Matrix.mulVec, Fin.cases_zero] at h0
      rw [← dotProduct_ofLp_eq_inner]
      exact h0
    · have h1 := hmul (Fin.succ 0)
      rw [Matrix.mulVec, Fin.cases_succ, Fin.cases_zero] at h1
      rw [← dotProduct_ofLp_eq_inner]
      exact h1
    · have hi := hmul i.succ.succ
      rw [Matrix.mulVec, Fin.cases_succ, Fin.cases_succ] at hi
      rw [← dotProduct_ofLp_eq_inner]
      exact hi
  · rintro ⟨h0, h1, hi⟩ r
    refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ ?_) r
    · rw [Matrix.mulVec, Fin.cases_zero, ← h0, ← dotProduct_ofLp_eq_inner]
      rfl
    · rw [Matrix.mulVec, Fin.cases_succ, Fin.cases_zero, ← h1, ← dotProduct_ofLp_eq_inner]
      rfl
    · rw [Matrix.mulVec, Fin.cases_succ, Fin.cases_succ, ← hi i, ← dotProduct_ofLp_eq_inner]
      rfl

end LinearTestDefs

/-! ### 2. Boundary vanishing, Fréchet/gradient derivative bridges, and continuity -/

section DerivativeBridges

variable {n m : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}

/-- If `h` is twice continuously differentiable (`C²`) on an open set `X`, then `gradient h` is
differentiable at every point `x ∈ X`. -/
theorem differentiableAt_gradient_of_contDiffOn (hX : IsOpen X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hh : ContDiffOn ℝ 2 h X) :
    DifferentiableAt ℝ (gradient h) x := by
  have hhAt : ContDiffAt ℝ 2 h x := (hh x hx).contDiffAt (hX.mem_nhds hx)
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hhAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.differentiableAt.comp x hfderiv

/-- At any boundary discontinuity point `xBar ∈ cbfDiscontSet X f g h ∩ X` of a Control Barrier
Function, the barrier value `h xBar`, the drift margin `cbfDriftMargin f h α xBar`, and the
control-gain covector `gradG g h xBar` all vanish. -/
theorem cbfDiscontSet_boundary_values {s : Set ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hcbf : IsCBFOn X f g h s α D)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ cbfDiscontSet X f g h)
    (hxBar_X : xBar ∈ X) :
    h xBar = 0 ∧ cbfDriftMargin f h α xBar = 0 ∧ gradG g h xBar = 0 := by
  obtain ⟨hxfr, hf0, hG0⟩ := mem_cbfDiscontSet_iff.mp hxBar
  have hcont : ContinuousAt h xBar :=
    hcbf.contDiffOn.continuousOn.continuousAt (hcbf.isOpen_domain.mem_nhds hxBar_X)
  have hh0 : h xBar = 0 :=
    apply_eq_zero_of_mem_frontier_cbfSafeSet hcbf.isOpen_domain hxBar_X hxfr hcont
  refine ⟨hh0, ?_, hG0⟩
  rw [cbfDriftMargin_apply, hf0, hh0, hcbf.isExtendedClassKOn.map_zero, add_zero]

private lemma inner_fderiv_gradient_symm (hX : IsOpen X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hh : ContDiffOn ℝ 2 h X)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (gradient h) x v, u⟫_ℝ = ⟪fderiv ℝ (gradient h) x u, v⟫_ℝ := by
  have hhAt : ContDiffAt ℝ 2 h x := (hh x hx).contDiffAt (hX.mem_nhds hx)
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hhAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  let Φ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have hdual_comp : gradient h = Φ.toContinuousLinearMap ∘ fderiv ℝ h := funext fun _ ↦ rfl
  have hfgrad : fderiv ℝ (gradient h) x =
      Φ.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ h) x) := by
    rw [hdual_comp]
    exact (Φ.toContinuousLinearMap.hasFDerivAt.comp x hfderiv.hasFDerivAt).fderiv
  have hinner_eq : ∀ a b : EuclideanSpace ℝ (Fin n),
      ⟪fderiv ℝ (gradient h) x a, b⟫_ℝ = fderiv ℝ (fderiv ℝ h) x a b := by
    intro a b
    rw [hfgrad, ContinuousLinearMap.comp_apply]
    change ⟪Φ (fderiv ℝ (fderiv ℝ h) x a), b⟫_ℝ = fderiv ℝ (fderiv ℝ h) x a b
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]
  rw [hinner_eq v u, hinner_eq u v]
  exact (hhAt.isSymmSndFDerivAt (by simp)).eq v u

private lemma hasFDerivAt_inner_gradient (hX : IsOpen X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hh : ContDiffOn ℝ 2 h X)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) :
    HasFDerivAt (fun y ↦ ⟪gradient h y, φ y⟫_ℝ)
      (innerSL ℝ (fderiv ℝ (gradient h) x (φ x) + (fderiv ℝ φ x).adjoint (gradient h x))) x := by
  have hraw :=
    (differentiableAt_gradient_of_contDiffOn hX hx hh).hasFDerivAt.inner ℝ hφ.hasFDerivAt
  have hclm : fderivInnerCLM ℝ (gradient h x, φ x) ∘SL
      (fderiv ℝ (gradient h) x).prod (fderiv ℝ φ x) =
      innerSL ℝ (fderiv ℝ (gradient h) x (φ x) + (fderiv ℝ φ x).adjoint (gradient h x)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, innerSL_apply_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left]
    rw [inner_fderiv_gradient_symm hX hx hh (φ x) v, add_comm]
  rwa [hclm] at hraw

/-- Exact Fréchet derivative of `cbfDriftMargin f h α` at a point `x ∈ X` where `h ∈ C²(X)`, `f` is
differentiable at `x`, and `α` is differentiable at `h x`. -/
theorem hasFDerivAt_cbfDriftMargin (hX : IsOpen X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hh : ContDiffOn ℝ 2 h X)
    (hf : DifferentiableAt ℝ f x) (hα : DifferentiableAt ℝ α (h x)) :
    HasFDerivAt (cbfDriftMargin f h α) (innerSL ℝ (cbfBetaDrift f h α x)) x := by
  have hh_diff : DifferentiableAt ℝ h x :=
    ((hh x hx).contDiffAt (hX.mem_nhds hx)).differentiableAt two_ne_zero
  have h1 := hasFDerivAt_inner_gradient hX hx hh hf
  have h2 : HasFDerivAt (fun y ↦ α (h y)) (deriv α (h x) • innerSL ℝ (gradient h x)) x := by
    have hcomp := hα.hasDerivAt.comp_hasFDerivAt x hh_diff.hasFDerivAt
    have hclm : deriv α (h x) • fderiv ℝ h x = deriv α (h x) • innerSL ℝ (gradient h x) := by
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_gradient_left]
    rwa [hclm] at hcomp
  have hsum := h1.add h2
  have hfn : ((fun y ↦ ⟪gradient h y, f y⟫_ℝ) + fun y ↦ α (h y)) = cbfDriftMargin f h α :=
    funext fun y ↦ (cbfDriftMargin_apply f h α y).symm
  have hclm : innerSL ℝ (fderiv ℝ (gradient h) x (f x) + (fderiv ℝ f x).adjoint (gradient h x)) +
      deriv α (h x) • innerSL ℝ (gradient h x) = innerSL ℝ (cbfBetaDrift f h α x) := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, cbfBetaDrift_apply,
      inner_add_left, real_inner_smul_left]
  rwa [hfn, hclm] at hsum

/-- Exact gradient of `cbfDriftMargin f h α` at a point `x ∈ X` where `h ∈ C²(X)`, `f` is
differentiable at `x`, and `α` is differentiable at `h x`. -/
theorem hasGradientAt_cbfDriftMargin (hX : IsOpen X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hh : ContDiffOn ℝ 2 h X)
    (hf : DifferentiableAt ℝ f x) (hα : DifferentiableAt ℝ α (h x)) :
    HasGradientAt (cbfDriftMargin f h α) (cbfBetaDrift f h α x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
      (cbfBetaDrift f h α x) = innerSL ℝ (cbfBetaDrift f h α x) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hdual]
  exact hasFDerivAt_cbfDriftMargin hX hx hh hf hα

/-- Exact gradient of the `i`-th coordinate `y ↦ gradG g h y i` at `x ∈ X` where `h ∈ C²(X)` and
`g i` is differentiable at `x`. -/
theorem hasGradientAt_gradG_coord (hX : IsOpen X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hh : ContDiffOn ℝ 2 h X)
    {i : Fin m} (hg : DifferentiableAt ℝ (g i) x) :
    HasGradientAt (fun y ↦ gradG g h y i) (cbfBetaInput g h i x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
      (cbfBetaInput g h i x) = innerSL ℝ (cbfBetaInput g h i x) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hdual]
  have hfd := hasFDerivAt_inner_gradient hX hx hh hg
  have hfn : (fun y ↦ ⟪gradient h y, g i y⟫_ℝ) = (fun y ↦ gradG g h y i) :=
    funext fun y ↦ (gradG_apply g h y i).symm
  rwa [hfn, ← cbfBetaInput_def] at hfd

/-- Exact Fréchet derivative of `gradG g h` at `x ∈ X` where `h ∈ C²(X)` and each column `g i` is
differentiable at `x`: its derivative is `cbfBetaGCLM g h x`, mapping `v` to `cbfBetaGMap g h x v`.
-/
theorem hasFDerivAt_gradG (hX : IsOpen X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hh : ContDiffOn ℝ 2 h X)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (g i) x) :
    HasFDerivAt (gradG g h) (cbfBetaGCLM g h x) x := by
  have hpi : HasFDerivAt (fun y (i : Fin m) ↦ ⟪gradient h y, g i y⟫_ℝ)
      (ContinuousLinearMap.pi fun i : Fin m ↦ innerSL ℝ (cbfBetaInput g h i x)) x :=
    hasFDerivAt_pi.mpr fun i ↦ by
      simpa only [← cbfBetaInput_def] using hasFDerivAt_inner_gradient hX hx hh (hg i)
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp := e.hasFDerivAt.comp x hpi
  have hfn : (e ∘ fun y (i : Fin m) ↦ ⟪gradient h y, g i y⟫_ℝ) = gradG g h := by
    ext y i
    simp [e, gradG_apply]
  rwa [hfn, ← cbfBetaGCLM_def] at hcomp

/-- Continuity of `cbfBetaDrift f h α` at `xBar ∈ X` when `X` is open, `h ∈ C²(X)`, `f` is `C¹` at
`xBar`, and `α` is `C¹` at `h xBar`. -/
theorem continuousAt_cbfBetaDrift_of_contDiffAt (hX : IsOpen X)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar_X : xBar ∈ X) (hh : ContDiffOn ℝ 2 h X)
    (hf : ContDiffAt ℝ 1 f xBar) (hα : ContDiffAt ℝ 1 α (h xBar)) :
    ContinuousAt (cbfBetaDrift f h α) xBar := by
  have hhAt : ContDiffAt ℝ 2 h xBar := (hh xBar hxBar_X).contDiffAt (hX.mem_nhds hxBar_X)
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient h) xBar :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp
      xBar (hhAt.fderiv_right (m := 1) (by norm_num))
  have hfgrad_cont := (hgrad_c1.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hadj_cont : ContinuousAt (fun x ↦ (fderiv ℝ f x).adjoint) xBar :=
    (ContinuousLinearMap.adjoint : (_ →L[ℝ] _) ≃ₗᵢ⋆[ℝ] _).continuous.continuousAt.comp
      (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hdα_cont : ContinuousAt (deriv α) (h xBar) :=
    (hα.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have hEq : cbfBetaDrift f h α = fun x ↦ fderiv ℝ (gradient h) x (f x) +
      (fderiv ℝ f x).adjoint (gradient h x) + deriv α (h x) • gradient h x :=
    funext fun x ↦ cbfBetaDrift_apply f h α x
  rw [hEq]
  exact ((hfgrad_cont.clm_apply hf.continuousAt).add
    (hadj_cont.clm_apply hgrad_c1.continuousAt)).add
    ((hdα_cont.comp hhAt.continuousAt).smul hgrad_c1.continuousAt)

/-- Continuity of `x ↦ cbfBetaGMap g h x v` at `xBar ∈ X` when `X` is open, `h ∈ C²(X)`, and each
input column `g i` is `C¹` at `xBar`. -/
theorem continuousAt_cbfBetaGMap_of_contDiffAt (hX : IsOpen X)
    {xBar v : EuclideanSpace ℝ (Fin n)} (hxBar_X : xBar ∈ X) (hh : ContDiffOn ℝ 2 h X)
    (hg : ∀ i : Fin m, ContDiffAt ℝ 1 (g i) xBar) :
    ContinuousAt (fun x ↦ cbfBetaGMap g h x v) xBar := by
  have hhAt : ContDiffAt ℝ 2 h xBar := (hh xBar hxBar_X).contDiffAt (hX.mem_nhds hxBar_X)
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient h) xBar :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp
      xBar (hhAt.fderiv_right (m := 1) (by norm_num))
  have hfgrad_cont := (hgrad_c1.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hpi : ContinuousAt (fun x (i : Fin m) ↦ ⟪cbfBetaInput g h i x, v⟫_ℝ) xBar := by
    refine continuousAt_pi.mpr fun i ↦ ?_
    have hadj_cont : ContinuousAt (fun x ↦ (fderiv ℝ (g i) x).adjoint) xBar :=
      (ContinuousLinearMap.adjoint : (_ →L[ℝ] _) ≃ₗᵢ⋆[ℝ] _).continuous.continuousAt.comp
        ((hg i).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hβ_cont : ContinuousAt (cbfBetaInput g h i) xBar := by
      refine ((hfgrad_cont.clm_apply (hg i).continuousAt).add
        (hadj_cont.clm_apply hgrad_c1.continuousAt)).congr (Eventually.of_forall fun x ↦ ?_)
      exact (cbfBetaInput_apply g h i x).symm
    exact hβ_cont.inner continuousAt_const
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.continuousAt.comp hpi

end DerivativeBridges

end Papers.arxiv_2306_07398

end
