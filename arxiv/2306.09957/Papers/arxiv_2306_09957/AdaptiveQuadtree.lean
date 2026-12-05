module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Blomquist, Scott R. West, Adam L.
   Binswanger, Maxime Theillard, "Stable nodal projection method on octree grids",
   arXiv:2306.09957 (v1), https://arxiv.org/abs/2306.09957v1, DOI:
   https://doi.org/10.1016/j.jcp.2023.112695. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2306_09957.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Graded 2D Quadtree Stencil Exactness and Operator Factorizations

Formalization of Sections 3.3.1–3.3.4 (Eqs. 469–532) from Matthew Blomquist, Scott R. West,
Adam L. Binswanger, and Maxime Theillard, *Stable nodal projection method on octree grids*
(`arXiv:2306.09957`, `main.tex`):

1. **Min–Gibou third-order ghost-node interpolation (`GhostNodeInterp`)**:
   exact reproduction of constants (`ghostNodeInterp_const`), affine functions
   (`ghostNodeInterp_affine`), and all bivariate quadratic polynomials (`ghostNodeInterp_quadratic`,
   `ghostNodeInterp_quadratic_vertical`).
2. **Pointwise nodal differential stencils (`NodalStencils`)**:
   quadratic exactness of `stencilLaplacian`, `stencilGradX`, and `stencilGradY` (including with
   Min–Gibou ghost-node substitution); affine exactness and quadratic failure of `stencilDiv` on
   non-uniform neighborhoods (`stencilDiv_affine`, `stencilDiv_sq_ne_zero`,
   `stencilDiv_not_exact_witness`), contrasted with quadratic exactness when `l = r` and `b = t`
   (`stencilDiv_quadratic_of_eq`).
3. **Adaptive 2D quadtree operator actions, stochasticity, nullspace, and factorizations**:
   matrix-vector actions, row-stochasticity of staggered/nodal interpolations, constant-nullspace
   laws, exact matrix factorizations `nodalLaplacianMat_eq`, `nodalDivMat_eq`, `nodalGradMat_eq`,
   and `restrictEdgeOp_mul_ghostEdge`, and failure of negative-transpose symmetry on non-uniform
   edges (`staggeredDivMat_transpose_ne_neg_grad_of_ne`).

## Main declarations

* `Papers.arxiv_2306_09957.ghostNodeInterp_const`,
  `Papers.arxiv_2306_09957.ghostNodeInterp_affine`,
  `Papers.arxiv_2306_09957.ghostNodeInterp_quadratic`,
  `Papers.arxiv_2306_09957.ghostNodeInterp_quadratic_vertical`.
* `Papers.arxiv_2306_09957.stencilLaplacian_quadratic`,
  `Papers.arxiv_2306_09957.stencilGradX_quadratic`,
  `Papers.arxiv_2306_09957.stencilGradY_quadratic`,
  `Papers.arxiv_2306_09957.stencilLaplacian_ghostRight_quadratic`,
  `Papers.arxiv_2306_09957.stencilGradX_ghostRight_quadratic`,
  `Papers.arxiv_2306_09957.stencilDiv_affine`,
  `Papers.arxiv_2306_09957.stencilDiv_quadratic_of_eq`,
  `Papers.arxiv_2306_09957.stencilDiv_sq_ne_zero`,
  `Papers.arxiv_2306_09957.stencilDiv_not_exact_witness`.
* `Papers.arxiv_2306_09957.AdaptiveGrid2D.nodalLaplacianMat_eq`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.nodalDivMat_eq`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.nodalGradMat_eq`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.restrictEdgeOp_mul_ghostEdge`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.one_sub_nodalGradMat_mul_inv_mul_nodalDivMat`,
  `Papers.arxiv_2306_09957.AdaptiveGrid2D.staggeredDivMat_transpose_ne_neg_grad_of_ne`.
-/

public section

namespace Papers.arxiv_2306_09957

noncomputable section

open scoped Matrix

/-! ### 1. Min–Gibou Third-Order Ghost-Node Interpolation -/

section GhostNodeInterp

/-- `ghostNodeInterp` reproduces constant values whenever `r_t + r_b ≠ 0`. -/
theorem ghostNodeInterp_const {r_t r_b t b c : ℝ} (hr : r_t + r_b ≠ 0) :
    ghostNodeInterp r_t r_b t b c c c c c = c := by
  simp only [ghostNodeInterp_def, sub_self, zero_div, mul_zero, sub_zero]
  field_simp
  ring

/-- `ghostNodeInterp` is exact on all affine functions `p x y = a₀ + a₁ * x + a₂ * y` whenever
`r_t + r_b ≠ 0`, `t ≠ 0`, and `b ≠ 0`. -/
theorem ghostNodeInterp_affine {a₀ a₁ a₂ x₀ y₀ r r_t r_b t b : ℝ}
    (hr : r_t + r_b ≠ 0) (ht : t ≠ 0) (hb : b ≠ 0) :
    let p : ℝ → ℝ → ℝ := fun x y ↦ a₀ + a₁ * x + a₂ * y
    ghostNodeInterp r_t r_b t b (p (x₀ + r) (y₀ + r_t)) (p (x₀ + r) (y₀ - r_b))
      (p x₀ (y₀ + t)) (p x₀ y₀) (p x₀ (y₀ - b)) = p (x₀ + r) y₀ := by
  intro p
  simp only [ghostNodeInterp_def, p]
  have ht' : (a₀ + a₁ * x₀ + a₂ * (y₀ + t) - (a₀ + a₁ * x₀ + a₂ * y₀)) / t = a₂ := by
    have hnum : a₀ + a₁ * x₀ + a₂ * (y₀ + t) - (a₀ + a₁ * x₀ + a₂ * y₀) = a₂ * t := by ring
    rw [hnum, mul_div_cancel_right₀ _ ht]
  have hb' : (a₀ + a₁ * x₀ + a₂ * y₀ - (a₀ + a₁ * x₀ + a₂ * (y₀ - b))) / b = a₂ := by
    have hnum : a₀ + a₁ * x₀ + a₂ * y₀ - (a₀ + a₁ * x₀ + a₂ * (y₀ - b)) = a₂ * b := by ring
    rw [hnum, mul_div_cancel_right₀ _ hb]
  rw [ht', hb', sub_self, mul_zero, sub_zero]
  field_simp
  ring

/-- `ghostNodeInterp` is exact on all bivariate polynomials of total degree at most `2` whenever
`r_t + r_b ≠ 0`, `t + b ≠ 0`, `t ≠ 0`, and `b ≠ 0`. -/
theorem ghostNodeInterp_quadratic {a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ x₀ y₀ r r_t r_b t b : ℝ}
    (hr : r_t + r_b ≠ 0) (htb : t + b ≠ 0) (ht : t ≠ 0) (hb : b ≠ 0) :
    let p : ℝ → ℝ → ℝ :=
      fun x y ↦ a₀ + a₁ * x + a₂ * y + a₁₁ * x ^ 2 + a₁₂ * x * y + a₂₂ * y ^ 2
    ghostNodeInterp r_t r_b t b (p (x₀ + r) (y₀ + r_t)) (p (x₀ + r) (y₀ - r_b))
      (p x₀ (y₀ + t)) (p x₀ y₀) (p x₀ (y₀ - b)) = p (x₀ + r) y₀ := by
  intro p
  simp only [ghostNodeInterp_def, p]
  field_simp
  ring

/-- Vertical orientation of `ghostNodeInterp_quadratic`: interpolating a ghost node at
`(x₀, y₀ + s)` horizontally between `(x₀ + s_r, y₀ + s)` and `(x₀ - s_l, y₀ + s)` using the
horizontal second difference at `(x₀ + r, y₀), (x₀, y₀), (x₀ - l, y₀)` is exact on all bivariate
quadratics. -/
theorem ghostNodeInterp_quadratic_vertical {a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ x₀ y₀ s s_r s_l r l : ℝ}
    (hs : s_r + s_l ≠ 0) (hrl : r + l ≠ 0) (hr : r ≠ 0) (hl : l ≠ 0) :
    let p : ℝ → ℝ → ℝ :=
      fun x y ↦ a₀ + a₁ * x + a₂ * y + a₁₁ * x ^ 2 + a₁₂ * x * y + a₂₂ * y ^ 2
    ghostNodeInterp s_r s_l r l (p (x₀ + s_r) (y₀ + s)) (p (x₀ - s_l) (y₀ + s))
      (p (x₀ + r) y₀) (p x₀ y₀) (p (x₀ - l) y₀) = p x₀ (y₀ + s) := by
  intro p
  have h := ghostNodeInterp_quadratic (a₀ := a₀) (a₁ := a₂) (a₂ := a₁)
    (a₁₁ := a₂₂) (a₁₂ := a₁₂) (a₂₂ := a₁₁) (x₀ := y₀) (y₀ := x₀) (r := s)
    (r_t := s_r) (r_b := s_l) (t := r) (b := l) hs hrl hr hl
  simpa [p, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using h

end GhostNodeInterp

/-! ### 2. Pointwise Nodal Differential Stencils -/

section NodalStencils

/-- `stencilLaplacian` is exact (`= 2 * a₁₁ + 2 * a₂₂`) on all bivariate quadratic polynomials for
positive neighbor distances `l`, `r`, `b`, `t`. -/
theorem stencilLaplacian_quadratic {a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ x₀ y₀ l r b t : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hb : 0 < b) (ht : 0 < t) :
    let p : ℝ → ℝ → ℝ :=
      fun x y ↦ a₀ + a₁ * x + a₂ * y + a₁₁ * x ^ 2 + a₁₂ * x * y + a₂₂ * y ^ 2
    stencilLaplacian l r b t (p (x₀ - l) y₀) (p (x₀ + r) y₀)
      (p x₀ (y₀ - b)) (p x₀ (y₀ + t)) (p x₀ y₀) = 2 * a₁₁ + 2 * a₂₂ := by
  intro p
  have hl' : l ≠ 0 := hl.ne'
  have hr' : r ≠ 0 := hr.ne'
  have hrl : r + l ≠ 0 := (add_pos hr hl).ne'
  have hb' : b ≠ 0 := hb.ne'
  have ht' : t ≠ 0 := ht.ne'
  have htb : t + b ≠ 0 := (add_pos ht hb).ne'
  simp only [stencilLaplacian_def, p]
  field_simp
  ring

/-- `stencilGradX` is exact (`= ∂ₓ p(x₀, y₀)`) on all bivariate quadratic polynomials for positive
distances `l`, `r`. -/
theorem stencilGradX_quadratic {a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ x₀ y₀ l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) :
    let p : ℝ → ℝ → ℝ :=
      fun x y ↦ a₀ + a₁ * x + a₂ * y + a₁₁ * x ^ 2 + a₁₂ * x * y + a₂₂ * y ^ 2
    stencilGradX l r (p (x₀ - l) y₀) (p (x₀ + r) y₀) (p x₀ y₀) =
      a₁ + 2 * a₁₁ * x₀ + a₁₂ * y₀ := by
  intro p
  have hl' : l ≠ 0 := hl.ne'
  have hr' : r ≠ 0 := hr.ne'
  have hrl : r + l ≠ 0 := (add_pos hr hl).ne'
  simp only [stencilGradX_def, p]
  field_simp
  ring

/-- `stencilGradY` is exact (`= ∂ᵧ p(x₀, y₀)`) on all bivariate quadratic polynomials for positive
distances `b`, `t`. -/
theorem stencilGradY_quadratic {a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ x₀ y₀ b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) :
    let p : ℝ → ℝ → ℝ :=
      fun x y ↦ a₀ + a₁ * x + a₂ * y + a₁₁ * x ^ 2 + a₁₂ * x * y + a₂₂ * y ^ 2
    stencilGradY b t (p x₀ (y₀ - b)) (p x₀ (y₀ + t)) (p x₀ y₀) =
      a₂ + a₁₂ * x₀ + 2 * a₂₂ * y₀ := by
  intro p
  have hb' : b ≠ 0 := hb.ne'
  have ht' : t ≠ 0 := ht.ne'
  have htb : t + b ≠ 0 := (add_pos ht hb).ne'
  simp only [stencilGradY_def, p]
  field_simp
  ring

/-- Composing `stencilLaplacian` with Min–Gibou right-ghost interpolation `ghostNodeInterp` remains
exact on all bivariate quadratic polynomials. -/
theorem stencilLaplacian_ghostRight_quadratic
    {a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ x₀ y₀ l r b t r_t r_b : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hb : 0 < b) (ht : 0 < t) (hrt : 0 < r_t) (hrb : 0 < r_b) :
    let p : ℝ → ℝ → ℝ :=
      fun x y ↦ a₀ + a₁ * x + a₂ * y + a₁₁ * x ^ 2 + a₁₂ * x * y + a₂₂ * y ^ 2
    let φ_r := ghostNodeInterp r_t r_b t b (p (x₀ + r) (y₀ + r_t)) (p (x₀ + r) (y₀ - r_b))
      (p x₀ (y₀ + t)) (p x₀ y₀) (p x₀ (y₀ - b))
    stencilLaplacian l r b t (p (x₀ - l) y₀) φ_r (p x₀ (y₀ - b)) (p x₀ (y₀ + t)) (p x₀ y₀) =
      2 * a₁₁ + 2 * a₂₂ := by
  intro p φ_r
  have hghost : φ_r = p (x₀ + r) y₀ :=
    ghostNodeInterp_quadratic (add_pos hrt hrb).ne' (add_pos ht hb).ne' ht.ne' hb.ne'
  rw [hghost]
  exact stencilLaplacian_quadratic hl hr hb ht

/-- Composing `stencilGradX` with Min–Gibou right-ghost interpolation `ghostNodeInterp` remains
exact on all bivariate quadratic polynomials. -/
theorem stencilGradX_ghostRight_quadratic
    {a₀ a₁ a₂ a₁₁ a₁₂ a₂₂ x₀ y₀ l r b t r_t r_b : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hb : 0 < b) (ht : 0 < t) (hrt : 0 < r_t) (hrb : 0 < r_b) :
    let p : ℝ → ℝ → ℝ :=
      fun x y ↦ a₀ + a₁ * x + a₂ * y + a₁₁ * x ^ 2 + a₁₂ * x * y + a₂₂ * y ^ 2
    let φ_r := ghostNodeInterp r_t r_b t b (p (x₀ + r) (y₀ + r_t)) (p (x₀ + r) (y₀ - r_b))
      (p x₀ (y₀ + t)) (p x₀ y₀) (p x₀ (y₀ - b))
    stencilGradX l r (p (x₀ - l) y₀) φ_r (p x₀ y₀) = a₁ + 2 * a₁₁ * x₀ + a₁₂ * y₀ := by
  intro p φ_r
  have hghost : φ_r = p (x₀ + r) y₀ :=
    ghostNodeInterp_quadratic (add_pos hrt hrb).ne' (add_pos ht hb).ne' ht.ne' hb.ne'
  rw [hghost]
  exact stencilGradX_quadratic hl hr

/-- `stencilDiv` is exact on all affine velocity fields `(u, v)` for positive distances `l`, `r`,
`b`, `t`. -/
theorem stencilDiv_affine {u₀ u₁ u₂ v₀ v₁ v₂ x₀ y₀ l r b t : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hb : 0 < b) (ht : 0 < t) :
    let u : ℝ → ℝ → ℝ := fun x y ↦ u₀ + u₁ * x + u₂ * y
    let v : ℝ → ℝ → ℝ := fun x y ↦ v₀ + v₁ * x + v₂ * y
    stencilDiv l r b t (u (x₀ - l) y₀) (u (x₀ + r) y₀) (v x₀ (y₀ - b)) (v x₀ (y₀ + t)) =
      u₁ + v₂ := by
  intro u v
  have hrl : r + l ≠ 0 := (add_pos hr hl).ne'
  have htb : t + b ≠ 0 := (add_pos ht hb).ne'
  simp only [stencilDiv_def, u, v]
  field_simp
  ring

/-- On locally uniform axis spacings (`l = r` and `b = t`), `stencilDiv` recovers quadratic
exactness on all bivariate quadratic velocity fields. -/
theorem stencilDiv_quadratic_of_eq
    {u₀ u₁ u₂ u₁₁ u₁₂ u₂₂ v₀ v₁ v₂ v₁₁ v₁₂ v₂₂ x₀ y₀ l r b t : ℝ}
    (hl : 0 < l) (hb : 0 < b) (hlr : l = r) (hbt : b = t) :
    let u : ℝ → ℝ → ℝ :=
      fun x y ↦ u₀ + u₁ * x + u₂ * y + u₁₁ * x ^ 2 + u₁₂ * x * y + u₂₂ * y ^ 2
    let v : ℝ → ℝ → ℝ :=
      fun x y ↦ v₀ + v₁ * x + v₂ * y + v₁₁ * x ^ 2 + v₁₂ * x * y + v₂₂ * y ^ 2
    stencilDiv l r b t (u (x₀ - l) y₀) (u (x₀ + r) y₀) (v x₀ (y₀ - b)) (v x₀ (y₀ + t)) =
      (u₁ + 2 * u₁₁ * x₀ + u₁₂ * y₀) + (v₂ + v₁₂ * x₀ + 2 * v₂₂ * y₀) := by
  intro u v
  subst hlr hbt
  have hl2 : l + l ≠ 0 := (add_pos hl hl).ne'
  have hb2 : b + b ≠ 0 := (add_pos hb hb).ne'
  simp only [stencilDiv_def, u, v]
  field_simp
  ring

/-- When `l ≠ r` (with `0 < l` and `0 < r`), `stencilDiv` fails to vanish on `u(x, y) = x ^ 2`,
`v(x, y) = 0` at `(0, 0)`, confirming first-order truncation error on non-uniform edges. -/
theorem stencilDiv_sq_ne_zero {l r b t : ℝ} (hl : 0 < l) (hr : 0 < r) (hne : l ≠ r) :
    let u : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 2
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    stencilDiv l r b t (u (-l) 0) (u r 0) (v 0 (-b)) (v 0 t) = r - l ∧
      stencilDiv l r b t (u (-l) 0) (u r 0) (v 0 (-b)) (v 0 t) ≠ 0 := by
  intro u v
  have hrl : r + l ≠ 0 := (add_pos hr hl).ne'
  have hval : stencilDiv l r b t (u (-l) 0) (u r 0) (v 0 (-b)) (v 0 t) = r - l := by
    simp only [stencilDiv_def, u, v]
    field_simp
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact sub_ne_zero.mpr hne.symm

/-- Concrete asymmetric-spacing witness (`l = 1 / 2`, `r = 1`, `b = t = 1 / 2`) showing `stencilDiv`
is not exact on `u(x, y) = x ^ 2`, `v(x, y) = 0` at `(0, 0)`. -/
theorem stencilDiv_not_exact_witness :
    stencilDiv (1 / 2) 1 (1 / 2) (1 / 2) ((-1 / 2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) 0 0 = 1 / 2 ∧
      stencilDiv (1 / 2) 1 (1 / 2) (1 / 2) ((-1 / 2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) 0 0 ≠ 0 := by
  norm_num [stencilDiv_def]

end NodalStencils

/-! ### 3. 2D Adaptive Quadtree Operator Actions and Exact Matrix Factorizations -/

section AdaptiveGrid

namespace AdaptiveGrid2D

section MatrixVectorActions

variable {Node GhostedNode Edge GhostedEdge : Type*}
  (G : AdaptiveGrid2D Node GhostedNode Edge GhostedEdge)

private lemma sum_const_mul_mul {α : Type*} [Fintype α] (a b : ℝ) (f g : α → ℝ) :
    (∑ x : α, a * (f x * b) * g x) = a * b * ∑ x : α, f x * g x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

private lemma sum_mul_const_mul {α : Type*} [Fintype α] (a : ℝ) (f g : α → ℝ) :
    (∑ x : α, f x * a * g x) = a * ∑ x : α, f x * g x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Applying `ghostNodeOp` to `φ` recovers `φ i` at every real node `embedNode i`. -/
theorem ghostNodeOp_mulVec_embedNode [Fintype Node] (φ : Node → ℝ) (i : Node) :
    (G.ghostNodeOp *ᵥ φ) (G.embedNode i) = φ i := by
  classical
  simp [Matrix.mulVec, dotProduct]

/-- Applying `staggeredGradMat` to a ghosted scalar field `φg` gives the central difference
`(φg(n_+) - φg(n_-)) / h_e` on each ghosted edge `e`. -/
theorem staggeredGradMat_mulVec [Fintype GhostedNode] [DecidableEq GhostedNode]
    (φg : GhostedNode → ℝ) (e : GhostedEdge) :
    (G.staggeredGradMat *ᵥ φg) e =
      (φg (G.posEndpoint e) - φg (G.negEndpoint e)) / G.edgeLen e := by
  simp only [Matrix.mulVec, dotProduct, staggeredGradMat_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Applying `staggeredDivMat` to a ghosted edge vector `w` gives the weighted finite-difference
divergence at each real node `i`. -/
theorem staggeredDivMat_mulVec [Fintype GhostedEdge] [DecidableEq GhostedEdge]
    (w : GhostedEdge → ℝ) (i : Node) :
    (G.staggeredDivMat *ᵥ w) i =
      2 / (G.rightDist i + G.leftDist i) * (w (G.rightEdge i) - w (G.leftEdge i)) +
        2 / (G.topDist i + G.bottomDist i) * (w (G.topEdge i) - w (G.bottomEdge i)) := by
  simp only [Matrix.mulVec, dotProduct, staggeredDivMat_apply, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Applying `interpGhostedNodeToEdge` averages the matching velocity component across the two
endpoints of each ghosted edge `e`. -/
theorem interpGhostedNodeToEdge_mulVec [Fintype GhostedNode] [DecidableEq GhostedNode]
    (uv : Fin 2 × GhostedNode → ℝ) (e : GhostedEdge) :
    (G.interpGhostedNodeToEdge *ᵥ uv) e =
      (uv (G.edgeAxis e, G.negEndpoint e) + uv (G.edgeAxis e, G.posEndpoint e)) / 2 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    interpGhostedNodeToEdge_apply, Fin.isValue]
  by_cases hax : G.edgeAxis e = 0
  · simp only [hax, ↓reduceIte, one_ne_zero, zero_mul, Finset.sum_const_zero, add_zero, add_mul,
      Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq', Finset.mem_univ]
    ring
  · have hax1 : G.edgeAxis e = 1 := by omega
    simp only [hax1, zero_ne_one, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, add_mul,
      Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq', Finset.mem_univ]
    ring

/-- Applying `interpGhostedEdgeToNode` extracts the distance-weighted $x$-interpolation at node
`i`. -/
theorem interpGhostedEdgeToNode_mulVec_x [Fintype GhostedEdge] [DecidableEq GhostedEdge]
    (w : GhostedEdge → ℝ) (i : Node) :
    (G.interpGhostedEdgeToNode *ᵥ w) (0, i) =
      G.rightDist i / (G.rightDist i + G.leftDist i) * w (G.leftEdge i) +
        G.leftDist i / (G.rightDist i + G.leftDist i) * w (G.rightEdge i) := by
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- Applying `interpGhostedEdgeToNode` extracts the distance-weighted $y$-interpolation at node
`i`. -/
theorem interpGhostedEdgeToNode_mulVec_y [Fintype GhostedEdge] [DecidableEq GhostedEdge]
    (w : GhostedEdge → ℝ) (i : Node) :
    (G.interpGhostedEdgeToNode *ᵥ w) (1, i) =
      G.topDist i / (G.topDist i + G.bottomDist i) * w (G.bottomEdge i) +
        G.bottomDist i / (G.topDist i + G.bottomDist i) * w (G.topEdge i) := by
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- Applying `restrictEdgeOp` restricts a ghosted edge vector to real edges via `embedEdge`. -/
theorem restrictEdgeOp_mulVec [Fintype GhostedEdge] [DecidableEq GhostedEdge]
    (w : GhostedEdge → ℝ) (e : Edge) :
    (G.restrictEdgeOp *ᵥ w) e = w (G.embedEdge e) := by
  simp [Matrix.mulVec, dotProduct]

/-- Applying `nodalLaplacianMat` to `φ` agrees pointwise with `stencilLaplacian` evaluated on
the ghost-extended field `G.ghostNodeOp *ᵥ φ`. -/
theorem nodalLaplacianMat_mulVec [Fintype Node] [DecidableEq Node] (φ : Node → ℝ) (i : Node) :
    (G.nodalLaplacianMat *ᵥ φ) i =
      stencilLaplacian (G.leftDist i) (G.rightDist i) (G.bottomDist i) (G.topDist i)
        ((G.ghostNodeOp *ᵥ φ) (G.leftNode i)) ((G.ghostNodeOp *ᵥ φ) (G.rightNode i))
        ((G.ghostNodeOp *ᵥ φ) (G.bottomNode i)) ((G.ghostNodeOp *ᵥ φ) (G.topNode i)) (φ i) := by
  simp only [Matrix.mulVec, dotProduct, nodalLaplacianMat_apply, stencilLaplacian_def,
    ghostNodeOp_apply, leftNode_def, rightNode_def, bottomNode_def, topNode_def, div_eq_mul_inv]
  simp only [add_mul, mul_sub, sub_mul, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_const_mul_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Applying `nodalDivMat` to `uv` agrees pointwise with `stencilDiv` evaluated on the
ghost-extended velocity components. -/
theorem nodalDivMat_mulVec [Fintype Node] (uv : Fin 2 × Node → ℝ) (i : Node) :
    (G.nodalDivMat *ᵥ uv) i =
      stencilDiv (G.leftDist i) (G.rightDist i) (G.bottomDist i) (G.topDist i)
        ((G.ghostNodeOp *ᵥ fun m ↦ uv (0, m)) (G.leftNode i))
        ((G.ghostNodeOp *ᵥ fun m ↦ uv (0, m)) (G.rightNode i))
        ((G.ghostNodeOp *ᵥ fun m ↦ uv (1, m)) (G.bottomNode i))
        ((G.ghostNodeOp *ᵥ fun m ↦ uv (1, m)) (G.topNode i)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    nodalDivMat_apply, one_ne_zero, ↓reduceIte, stencilDiv_def, ghostNodeOp_apply,
    leftNode_def, rightNode_def, bottomNode_def, topNode_def, div_eq_mul_inv]
  simp only [sub_mul, Finset.sum_sub_distrib, sum_mul_const_mul]
  ring

/-- Applying `nodalGradMat` to `φ` in component `0` agrees pointwise with `stencilGradX`
evaluated on `G.ghostNodeOp *ᵥ φ`. -/
theorem nodalGradMat_mulVec_x [Fintype Node] [DecidableEq Node] (φ : Node → ℝ) (i : Node) :
    (G.nodalGradMat *ᵥ φ) (0, i) =
      stencilGradX (G.leftDist i) (G.rightDist i)
        ((G.ghostNodeOp *ᵥ φ) (G.leftNode i)) ((G.ghostNodeOp *ᵥ φ) (G.rightNode i)) (φ i) := by
  simp only [Matrix.mulVec, dotProduct, nodalGradMat_apply, ↓reduceIte, stencilGradX_def,
    ghostNodeOp_apply, leftNode_def, rightNode_def, div_eq_mul_inv]
  simp only [add_mul, mul_sub, sub_mul, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_const_mul_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Applying `nodalGradMat` to `φ` in component `1` agrees pointwise with `stencilGradY`
evaluated on `G.ghostNodeOp *ᵥ φ`. -/
theorem nodalGradMat_mulVec_y [Fintype Node] [DecidableEq Node] (φ : Node → ℝ) (i : Node) :
    (G.nodalGradMat *ᵥ φ) (1, i) =
      stencilGradY (G.bottomDist i) (G.topDist i)
        ((G.ghostNodeOp *ᵥ φ) (G.bottomNode i)) ((G.ghostNodeOp *ᵥ φ) (G.topNode i)) (φ i) := by
  simp only [Matrix.mulVec, dotProduct, nodalGradMat_apply, one_ne_zero, ↓reduceIte,
    stencilGradY_def, ghostNodeOp_apply, bottomNode_def, topNode_def, div_eq_mul_inv]
  simp only [add_mul, mul_sub, sub_mul, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_const_mul_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  ring

end MatrixVectorActions

section StochasticAndNullspace

variable {Node GhostedNode Edge GhostedEdge : Type*}
  (G : AdaptiveGrid2D Node GhostedNode Edge GhostedEdge)

/-- Every entry of `interpGhostedNodeToEdge` is nonnegative. -/
theorem interpGhostedNodeToEdge_nonneg [DecidableEq GhostedNode]
    (e : GhostedEdge) (cn : Fin 2 × GhostedNode) :
    0 ≤ G.interpGhostedNodeToEdge e cn := by
  rcases cn with ⟨c, ng⟩
  simp only [interpGhostedNodeToEdge_apply]
  split_ifs <;> norm_num

/-- Every row of `interpGhostedNodeToEdge` sums to `1` (row-stochasticity). -/
theorem interpGhostedNodeToEdge_row_sum [Fintype GhostedNode] [DecidableEq GhostedNode]
    (e : GhostedEdge) :
    (∑ cn : Fin 2 × GhostedNode, G.interpGhostedNodeToEdge e cn) = 1 := by
  have h : (G.interpGhostedNodeToEdge *ᵥ (1 : Fin 2 × GhostedNode → ℝ)) e = 1 := by
    rw [G.interpGhostedNodeToEdge_mulVec]; norm_num
  simpa [Matrix.mulVec, dotProduct] using h

/-- Every entry of `interpGhostedEdgeToNode` is nonnegative. -/
theorem interpGhostedEdgeToNode_nonneg [DecidableEq GhostedEdge]
    (ci : Fin 2 × Node) (e : GhostedEdge) :
    0 ≤ G.interpGhostedEdgeToNode ci e := by
  rcases ci with ⟨c, i⟩
  have hl := G.leftDist_pos i
  have hr := G.rightDist_pos i
  have hb := G.bottomDist_pos i
  have ht := G.topDist_pos i
  simp only [interpGhostedEdgeToNode_apply]
  split_ifs <;> positivity

/-- Every row of `interpGhostedEdgeToNode` sums to `1` (row-stochasticity). -/
theorem interpGhostedEdgeToNode_row_sum [Fintype GhostedEdge] [DecidableEq GhostedEdge]
    (ci : Fin 2 × Node) :
    (∑ e : GhostedEdge, G.interpGhostedEdgeToNode ci e) = 1 := by
  rcases ci with ⟨c, i⟩
  have h : (G.interpGhostedEdgeToNode *ᵥ fun _ ↦ (1 : ℝ)) (c, i) = 1 := by
    fin_cases c <;> dsimp
    · rw [G.interpGhostedEdgeToNode_mulVec_x]
      have hl := G.leftDist_pos i
      have hr := G.rightDist_pos i
      have hrl : G.rightDist i + G.leftDist i ≠ 0 := (add_pos hr hl).ne'
      field_simp
    · rw [G.interpGhostedEdgeToNode_mulVec_y]
      have hb := G.bottomDist_pos i
      have ht := G.topDist_pos i
      have htb : G.topDist i + G.bottomDist i ≠ 0 := (add_pos ht hb).ne'
      field_simp
  simpa [Matrix.mulVec, dotProduct] using h

/-- Any constant vector on `GhostedNode` lies in the kernel of `staggeredGradMat`. -/
theorem staggeredGradMat_mulVec_const [Fintype GhostedNode] [DecidableEq GhostedNode] (c : ℝ) :
    G.staggeredGradMat *ᵥ (fun _ ↦ c) = 0 := by
  ext e; rw [G.staggeredGradMat_mulVec]; simp

/-- When `ghostNodeWeight` preserves constants (`∑ m, ghostNodeWeight ng m = 1`), any constant
scalar field lies in the kernel of `nodalLaplacianMat`. -/
theorem nodalLaplacianMat_mulVec_const [Fintype Node] [DecidableEq Node]
    (hsum : ∀ ng, (∑ m : Node, G.ghostNodeWeight ng m) = 1) (c : ℝ) :
    G.nodalLaplacianMat *ᵥ (fun _ ↦ c) = 0 := by
  ext i; rw [G.nodalLaplacianMat_mulVec]
  have hconst : ∀ ng, (G.ghostNodeOp *ᵥ (fun _ ↦ c)) ng = c := fun ng ↦ by
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hsum ng]
  simp [hconst, stencilLaplacian_def]

/-- When `ghostNodeWeight` preserves constants, any constant velocity field lies in the kernel of
`nodalDivMat`. -/
theorem nodalDivMat_mulVec_const [Fintype Node]
    (hsum : ∀ ng, (∑ m : Node, G.ghostNodeWeight ng m) = 1) (u₀ v₀ : ℝ) :
    G.nodalDivMat *ᵥ (fun p : Fin 2 × Node ↦ if p.1 = 0 then u₀ else v₀) = 0 := by
  ext i; rw [G.nodalDivMat_mulVec]
  have hu : ∀ ng, (G.ghostNodeOp *ᵥ fun _ : Node ↦ u₀) ng = u₀ := fun ng ↦ by
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hsum ng]
  have hv : ∀ ng, (G.ghostNodeOp *ᵥ fun _ : Node ↦ v₀) ng = v₀ := fun ng ↦ by
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hsum ng]
  simp [hu, hv, stencilDiv_def]

/-- When `ghostNodeWeight` preserves constants, any constant scalar field lies in the kernel of
`nodalGradMat`. -/
theorem nodalGradMat_mulVec_const [Fintype Node] [DecidableEq Node]
    (hsum : ∀ ng, (∑ m : Node, G.ghostNodeWeight ng m) = 1) (c : ℝ) :
    G.nodalGradMat *ᵥ (fun _ ↦ c) = 0 := by
  have hconst : ∀ ng, (G.ghostNodeOp *ᵥ (fun _ ↦ c)) ng = c := fun ng ↦ by
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hsum ng]
  ext ⟨p, i⟩
  fin_cases p <;> dsimp
  · rw [G.nodalGradMat_mulVec_x]; simp [hconst, stencilGradX_def]
  · rw [G.nodalGradMat_mulVec_y]; simp [hconst, stencilGradY_def]

end StochasticAndNullspace

section Factorizations

variable {Node GhostedNode Edge GhostedEdge : Type*}
  (G : AdaptiveGrid2D Node GhostedNode Edge GhostedEdge)

private lemma staggeredDiv_mul_staggeredGrad_apply [DecidableEq GhostedNode]
    [Fintype GhostedEdge] [DecidableEq GhostedEdge] (i : Node) (ng : GhostedNode) :
    (G.staggeredDivMat * G.staggeredGradMat) i ng =
      2 / (G.rightDist i + G.leftDist i) *
          ((if ng = G.rightNode i then 1 / G.rightDist i else 0) -
            (if ng = G.embedNode i then 1 / G.rightDist i else 0)) -
        2 / (G.rightDist i + G.leftDist i) *
          ((if ng = G.embedNode i then 1 / G.leftDist i else 0) -
            (if ng = G.leftNode i then 1 / G.leftDist i else 0)) +
        2 / (G.topDist i + G.bottomDist i) *
          ((if ng = G.topNode i then 1 / G.topDist i else 0) -
            (if ng = G.embedNode i then 1 / G.topDist i else 0)) -
        2 / (G.topDist i + G.bottomDist i) *
          ((if ng = G.embedNode i then 1 / G.bottomDist i else 0) -
            (if ng = G.bottomNode i then 1 / G.bottomDist i else 0)) := by
  simp only [Matrix.mul_apply, staggeredDivMat_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    staggeredGradMat_apply, G.rightEdge_neg, G.leftEdge_pos, G.topEdge_neg, G.bottomEdge_pos,
    rightNode_def, leftNode_def, topNode_def, bottomNode_def, rightDist_def, leftDist_def,
    topDist_def, bottomDist_def]

/-- Exact nodal Laplacian factorization `L_N = D * G * I_N^{\tilde{N}}`. -/
theorem nodalLaplacianMat_eq [DecidableEq Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [Fintype GhostedEdge] [DecidableEq GhostedEdge] :
    G.nodalLaplacianMat = G.staggeredDivMat * G.staggeredGradMat * G.ghostNodeOp := by
  ext i m
  rw [Matrix.mul_apply]
  simp only [nodalLaplacianMat_apply, staggeredDiv_mul_staggeredGrad_apply, ghostNodeOp_apply,
    sub_mul, add_mul, mul_sub, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ghostNodeWeight_embedNode]
  split_ifs <;> ring

private lemma staggeredDiv_mul_interpNodeToEdge_apply [DecidableEq GhostedNode]
    [Fintype GhostedEdge] [DecidableEq GhostedEdge] (i : Node) (c : Fin 2)
    (ng : GhostedNode) :
    (G.staggeredDivMat * G.interpGhostedNodeToEdge) i (c, ng) =
      if c = 0 then
        (if ng = G.posEndpoint (G.rightEdge i) then 1 / (G.rightDist i + G.leftDist i) else 0) -
          (if ng = G.negEndpoint (G.leftEdge i) then 1 / (G.rightDist i + G.leftDist i) else 0)
      else
        (if ng = G.posEndpoint (G.topEdge i) then 1 / (G.topDist i + G.bottomDist i) else 0) -
          (if ng = G.negEndpoint (G.bottomEdge i) then 1 / (G.topDist i + G.bottomDist i) else 0)
    := by
  simp only [Matrix.mul_apply, staggeredDivMat_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    interpGhostedNodeToEdge_apply, G.rightEdge_axis, G.leftEdge_axis, G.topEdge_axis,
    G.bottomEdge_axis, G.rightEdge_neg, G.leftEdge_pos, G.topEdge_neg, G.bottomEdge_pos]
  fin_cases c <;> dsimp
  · split_ifs <;> ring
  · split_ifs <;> ring

/-- Exact nodal divergence factorization
`D_N = D * I_{\tilde{N}}^{\tilde{E}} * I_{N,\mathrm{vec}}^{\tilde{N}}`. -/
theorem nodalDivMat_eq [Fintype GhostedNode] [DecidableEq GhostedNode]
    [Fintype GhostedEdge] [DecidableEq GhostedEdge] :
    G.nodalDivMat = G.staggeredDivMat * G.interpGhostedNodeToEdge * G.ghostNodeVecOp := by
  ext i ⟨c, m⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [nodalDivMat_apply, staggeredDiv_mul_interpNodeToEdge_apply, ghostNodeVecOp_apply]
  fin_cases c <;> dsimp
  · simp only [↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, leftNode_def, rightNode_def]
    ring
  · simp only [↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, bottomNode_def, topNode_def]
    ring

private lemma interpEdgeToNode_mul_staggeredGrad_apply [DecidableEq GhostedNode]
    [Fintype GhostedEdge] [DecidableEq GhostedEdge] (c : Fin 2) (i : Node)
    (ng : GhostedNode) :
    (G.interpGhostedEdgeToNode * G.staggeredGradMat) (c, i) ng =
      if c = 0 then
        G.rightDist i / (G.rightDist i + G.leftDist i) *
            ((if ng = G.embedNode i then 1 / G.leftDist i else 0) -
              (if ng = G.leftNode i then 1 / G.leftDist i else 0)) +
          G.leftDist i / (G.rightDist i + G.leftDist i) *
            ((if ng = G.rightNode i then 1 / G.rightDist i else 0) -
              (if ng = G.embedNode i then 1 / G.rightDist i else 0))
      else
        G.topDist i / (G.topDist i + G.bottomDist i) *
            ((if ng = G.embedNode i then 1 / G.bottomDist i else 0) -
              (if ng = G.bottomNode i then 1 / G.bottomDist i else 0)) +
          G.bottomDist i / (G.topDist i + G.bottomDist i) *
            ((if ng = G.topNode i then 1 / G.topDist i else 0) -
              (if ng = G.embedNode i then 1 / G.topDist i else 0)) := by
  simp only [Matrix.mul_apply, interpGhostedEdgeToNode_apply]
  fin_cases c <;> dsimp
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, staggeredGradMat_apply, G.leftEdge_pos, G.rightEdge_neg,
      leftNode_def, rightNode_def, leftDist_def, rightDist_def]
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, staggeredGradMat_apply, G.bottomEdge_pos, G.topEdge_neg,
      bottomNode_def, topNode_def, bottomDist_def, topDist_def]

/-- Exact nodal gradient factorization `G_N = I_{\tilde{E}}^N * G * I_N^{\tilde{N}}`. -/
theorem nodalGradMat_eq [DecidableEq Node] [Fintype GhostedNode] [DecidableEq GhostedNode]
    [Fintype GhostedEdge] [DecidableEq GhostedEdge] :
    G.nodalGradMat = G.interpGhostedEdgeToNode * G.staggeredGradMat * G.ghostNodeOp := by
  ext ⟨c, i⟩ m
  rw [Matrix.mul_apply]
  simp only [nodalGradMat_apply, interpEdgeToNode_mul_staggeredGrad_apply, ghostNodeOp_apply]
  fin_cases c <;> dsimp
  · simp only [add_mul, mul_sub, sub_mul, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ghostNodeWeight_embedNode]
    split_ifs <;> ring
  · simp only [add_mul, mul_sub, sub_mul, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ghostNodeWeight_embedNode]
    split_ifs <;> ring

/-- Un-ghosting (`I_{\tilde{E}}^E`) composed with any edge-extension matrix `ghostEdgeOp` that
preserves real edges recovers the identity matrix `1` on `Edge`. -/
theorem restrictEdgeOp_mul_ghostEdge [DecidableEq Edge] [Fintype GhostedEdge]
    [DecidableEq GhostedEdge] (ghostEdgeOp : Matrix GhostedEdge Edge ℝ)
    (hpres : ∀ e₁ e₂ : Edge, ghostEdgeOp (G.embedEdge e₁) e₂ = if e₁ = e₂ then 1 else 0) :
    G.restrictEdgeOp * ghostEdgeOp = 1 := by
  ext e₁ e₂
  simp [Matrix.mul_apply, hpres e₁ e₂, Matrix.one_apply]

/-- Rewriting the collocated projection expression `I - G_N * L_N⁻¹ * D_N` via the staggered
operator factorizations. -/
theorem one_sub_nodalGradMat_mul_inv_mul_nodalDivMat [Fintype Node] [DecidableEq Node]
    [Fintype GhostedNode] [DecidableEq GhostedNode] [Fintype GhostedEdge]
    [DecidableEq GhostedEdge] :
    (1 : Matrix (Fin 2 × Node) (Fin 2 × Node) ℝ) -
        G.nodalGradMat * G.nodalLaplacianMat⁻¹ * G.nodalDivMat =
      1 -
        (G.interpGhostedEdgeToNode * G.staggeredGradMat * G.ghostNodeOp) *
          (G.staggeredDivMat * G.staggeredGradMat * G.ghostNodeOp)⁻¹ *
          (G.staggeredDivMat * G.interpGhostedNodeToEdge * G.ghostNodeVecOp) := by
  rw [G.nodalGradMat_eq, G.nodalLaplacianMat_eq, G.nodalDivMat_eq]

/-- Whenever a node `i` has unequal left and right spacing (`leftDist i ≠ rightDist i`),
negative-transpose symmetry fails: `Dᵀ ≠ -G|_{N}`. -/
theorem staggeredDivMat_transpose_ne_neg_grad_of_ne [DecidableEq GhostedNode]
    [DecidableEq GhostedEdge] {i : Node} (hne : G.leftDist i ≠ G.rightDist i) :
    G.staggeredDivMatᵀ ≠ -(G.staggeredGradMat.submatrix id G.embedNode) := by
  intro heq
  have hcol := congrFun (congrFun heq (G.rightEdge i)) i
  have hpos : G.embedNode i ≠ G.posEndpoint (G.rightEdge i) := by
    intro h; exact G.endpoints_ne (G.rightEdge i) ((G.rightEdge_neg i).trans h)
  have h1 := (G.leftEdge_ne_rightEdge i).symm
  have h2 : G.rightEdge i ≠ G.topEdge i := by
    intro h; have h0 := G.rightEdge_axis i; rw [h, G.topEdge_axis i] at h0
    exact absurd h0 (by decide)
  have h3 : G.rightEdge i ≠ G.bottomEdge i := by
    intro h; have h0 := G.rightEdge_axis i; rw [h, G.bottomEdge_axis i] at h0
    exact absurd h0 (by decide)
  have hdiv : G.staggeredDivMatᵀ (G.rightEdge i) i = 2 / (G.rightDist i + G.leftDist i) := by
    simp [Matrix.transpose_apply, staggeredDivMat_apply, h1, h2, h3]
  have hgrad : (-(G.staggeredGradMat.submatrix id G.embedNode)) (G.rightEdge i) i =
      1 / G.rightDist i := by
    simp [Matrix.neg_apply, Matrix.submatrix_apply, staggeredGradMat_apply, hpos, G.rightEdge_neg,
      rightDist_def]
  rw [hdiv, hgrad] at hcol
  have hl := G.leftDist_pos i; have hr := G.rightDist_pos i
  have hrl : G.rightDist i + G.leftDist i ≠ 0 := (add_pos hr hl).ne'
  have hr' : G.rightDist i ≠ 0 := hr.ne'
  field_simp at hcol; exact hne (by linarith)

end Factorizations

end AdaptiveGrid2D

end AdaptiveGrid

end

end Papers.arxiv_2306_09957
